module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bumsu Park, Chanho Park, Youngmok Park,
   Namyoon Lee, "PrismQuant: Rate-Distortion-Optimal Vector Quantization for Gaussian-Mixture
   Sources", arXiv:2605.15507 (v1), https://arxiv.org/abs/2605.15507v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15507.Defs
public import Papers.arxiv_2605_15507.MixtureSource
public import Papers.arxiv_2605_15507.TransformAndEM
public import Papers.arxiv_2605_15507.MAPError
public import Papers.arxiv_2605_15507.Waterfilling
public import Papers.arxiv_2605_15507.GaussianRD
public import Papers.arxiv_2605_15507.PrismQuantAchievability
public import TauCeti.Probability.Distributions.Mixture.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Rate–Distortion Theory and Operational Optimality for Gaussian-Mixture Sources

Paper-facing synthesis module for `arXiv:2605.15507v1` (Sections 3–5), proved under standard Lean
axioms inside `namespace Papers.arxiv_2605_15507`:

1. **Sections 3–5 headline theorems**:
   - Lemma 1:
     `exists_multivariateGaussianMixturePDFReal_l1_approx_of_continuous` for continuous integrable
     probability densities.
   - Figure 2 (`\label{fig:label_huffman_vq}`, `Fig6.pdf`):
     `normalizedLabelRate_two_dyadicFourPrior` for the 4-component dyadic prior
     $(1/2, 1/4, 1/8, 1/8)$ in dimension $n = 2$ ($7/8$ bits/dim).
   - Theorem 1: `theorem_water_single_global_level` bundling
     global water-level parameterization on $\mu \ge 0$ and monotonicity in $\mu$.
   - Theorem 2: `theorem_converse_operationalEuclideanRD` showing
     $R_{\mathrm{cond}}(D) \le R^\star(D)$ for genuine operational Euclidean block codes.
   - Theorem 3: `theorem_achievability_prismQuantOperationalRD` and
     `prismQuant_operational_rd_sandwich_bounds` for two-stage label-aware PrismQuant coding.
2. **Corollary 1**:
   - `operational_rd_sandwich_bounds` (in `ℝ≥0∞` for all $D \in \mathbb{R}$) and
     `operational_rd_sandwich_bounds_toReal` (for $D > 0$ where all quantities are finite).
   - Sub-exponential asymptotic optimality `tendsto_operational_rd_gap_zero_of_subexponential`,
     polynomial growth `tendsto_logb_pow_div_atTop_zero`, stretched-exponential growth
     `tendsto_rpow_div_atTop_zero` / `tendsto_logb_ceil_two_rpow_div_atTop_zero`, strict weakness
     versus fixed $K$ (`subexponential_strictly_weaker_than_fixed`), and $H(C) = 0$ exactness
     (`operationalEuclideanRD_mix_eq_condERDFunction_of_priorEntropyBits_eq_zero`,
     `prismQuantOperationalRD_eq_condERDFunction_of_priorEntropyBits_eq_zero`).
3. **Intended-domain joint-hypothesis witnesses**:
   - Non-uniform 2-component, 2-dimensional Gaussian mixture `witness_nondegenerate_mixture_rd` and
     degenerate zero-entropy witness `witness_zero_entropy_mixture_rd`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_15507

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Set
open PaperLib.InformationTheory
open TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Sections 3–5 Headline Wrappers (`\label{lem:univ}`,
  `\label{thm:water}`–`\label{thm:ach}`) -/

section Headlines

/-- Universality of Gaussian mixtures in $L^1$ for continuous integrable densities
(`\label{lem:univ}`, Lemma 1): any continuous, nonnegative, integrable density $p$ on
$\mathbb{R}^d$ integrating to $1$ can be approximated within arbitrary $\varepsilon > 0$ in
$L^1$ norm by a finite multivariate Gaussian mixture with positive-definite covariances. -/
theorem exists_multivariateGaussianMixturePDFReal_l1_approx_of_continuous
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : EuclideanSpace ℝ ι → ℝ} (hp_cont : Continuous p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hp_mass : ∫ x, p x = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (_ : 0 < K) (w : StdSimplex ℝ≥0 (Fin K))
      (μ : Fin K → EuclideanSpace ℝ ι) (R : Fin K → Matrix ι ι ℝ),
      (∀ c, (R c).PosDef) ∧
        ∫ x, |p x - multivariateGaussianMixturePDFReal w μ R x| < ε :=
  exists_multivariateGaussianMixturePDFReal_l1_approx
    ⟨hp_nonneg, ⟨hp_cont.aestronglyMeasurable, hp_int.hasFiniteIntegral⟩, hp_mass⟩ hε

/-- Normalized label rate and binary Huffman codeword rate for the 4-component dyadic prior
$(1/2, 1/4, 1/8, 1/8)$ in dimension $n = 2$ (`\label{fig:label_huffman_vq}`, `Fig6.pdf`):
$R_{\mathrm{lbl}} = H(\pi) / 2 = 7/8 = 0.875$ bits/dim. -/
theorem normalizedLabelRate_two_dyadicFourPrior :
    normalizedLabelRate 2 dyadicFourPrior = 7 / 8 ∧
      expectedCodeLength (priorPMF dyadicFourPrior)
          (fun c ↦ (dyadicFourHuffmanCode c).length) / (2 : ℝ) = 7 / 8 := by
  rw [normalizedLabelRate_def, expectedCodeLength_dyadicFourHuffmanCode,
    priorEntropyBits_dyadicFourPrior]
  norm_num

/-- **Theorem 1: Single global reverse-waterfilling level**: for positive eigenvalues
$\lambda_{c,i} > 0$, every distortion threshold $D \ge 0$ is parameterized by a single global water
level $\mu \ge 0$ attaining $D(\mu) \le D$ (with equality when $D \le \bar{\lambda}$) and
$R_{\mathrm{cond}}(D) = R_{\mathrm{cond}}(\mu)$; moreover $D(\mu)$ is non-decreasing and
$R_{\mathrm{cond}}(\mu)$ is non-increasing on $\mu \ge 0$. -/
theorem theorem_water_single_global_level {κ ι : Type*} [Fintype κ] [Nonempty κ]
    [Fintype ι] [Nonempty ι] (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ}
    (hlam : ∀ c i, 0 < lam c i) :
    (∀ {D : ℝ}, 0 ≤ D → ∃ μ ≥ 0, globalWaterfillingDistortion p lam μ ≤ D ∧
      condERDFunction p lam D = globalEWaterfillingRate p lam μ ∧
      (D ≤ jointModeDistortion p lam → globalWaterfillingDistortion p lam μ = D)) ∧
    (∀ {μ₁ μ₂ : ℝ}, μ₁ ≤ μ₂ →
      globalWaterfillingDistortion p lam μ₁ ≤ globalWaterfillingDistortion p lam μ₂) ∧
    (∀ {μ₁ μ₂ : ℝ}, 0 ≤ μ₁ → μ₁ ≤ μ₂ →
      globalEWaterfillingRate p lam μ₂ ≤ globalEWaterfillingRate p lam μ₁) :=
  ⟨fun hD ↦ exists_globalWaterfilling_for_condERDFunction p hlam hD,
   fun hμ ↦ globalWaterfillingDistortion_mono p lam hμ,
   fun hμ₁ hμ ↦ globalEWaterfillingRate_anti p hlam hμ₁ hμ⟩

/-- **Theorem 2: Genie-aided operational converse**: for every Gaussian-mixture source with
positive-definite component
covariances and every distortion threshold $D \in \mathbb{R}$,
$R_{\mathrm{cond}}(D) \le R^\star(D)$. -/
theorem theorem_converse_operationalEuclideanRD {κ ι : Type*}
    [Fintype κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) (D : ℝ) :
    condERDFunction p (fun c ↦ kltEigenvalues (hR c).isHermitian) D ≤
      operationalEuclideanRD (multivariateGaussianMixtureMeasure p μ R) D :=
  condERDFunction_le_operationalEuclideanRD_mix p μ hR D

/-- **Theorem 3: Label-aware operational achievability**:
for every Gaussian-mixture source with positive-definite component covariances and every distortion
threshold $D \in \mathbb{R}$, $R_{\mathrm{PQ}}(D) \le R_{\mathrm{cond}}(D) + H(C) / n$. -/
theorem theorem_achievability_prismQuantOperationalRD {κ ι : Type*}
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ]
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) (D : ℝ) :
    prismQuantOperationalRD p μ R D ≤
      condERDFunction p (fun c ↦ kltEigenvalues (hR c).isHermitian) D +
        ENNReal.ofReal (normalizedLabelRate (Fintype.card ι) p) :=
  prismQuantOperationalRD_le_condERDFunction_add_labelRate p μ hR D

/-- Two-stage PrismQuant operational converse–achievability sandwich: for every $D \in \mathbb{R}$,
$R_{\mathrm{cond}}(D) \le R_{\mathrm{PQ}}(D) \le R_{\mathrm{cond}}(D) + H(C)/n \le
R_{\mathrm{cond}}(D) + (\log_2 |\kappa|)/n$. -/
theorem prismQuant_operational_rd_sandwich_bounds {κ ι : Type*}
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ]
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) (D : ℝ) :
    condERDFunction p (fun c ↦ kltEigenvalues (hR c).isHermitian) D ≤
        prismQuantOperationalRD p μ R D ∧
      prismQuantOperationalRD p μ R D ≤
        condERDFunction p (fun c ↦ kltEigenvalues (hR c).isHermitian) D +
          ENNReal.ofReal (normalizedLabelRate (Fintype.card ι) p) ∧
      condERDFunction p (fun c ↦ kltEigenvalues (hR c).isHermitian) D +
          ENNReal.ofReal (normalizedLabelRate (Fintype.card ι) p) ≤
        condERDFunction p (fun c ↦ kltEigenvalues (hR c).isHermitian) D +
          ENNReal.ofReal (Real.logb 2 (Fintype.card κ) / (Fintype.card ι : ℝ)) := by
  refine ⟨prismQuantOperationalRD_ge_condERDFunction p μ hR D,
    prismQuantOperationalRD_le_condERDFunction_add_labelRate p μ hR D, ?_⟩
  gcongr
  rw [normalizedLabelRate_def]
  exact div_le_div_of_nonneg_right (priorEntropyBits_le_logb_card p) (Nat.cast_nonneg _)

end Headlines

/-! ### 2. Corollary 1 -/

section CorollarySandwich

private lemma kltEigenvalues_pos_syn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) : 0 < kltEigenvalues hS.isHermitian i :=
  kltEigenvalues_def hS.isHermitian ▸ hS.eigenvalues_pos i

private lemma condRDFunction_nonneg_syn {κ ι : Type*} [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (D : ℝ) : 0 ≤ condRDFunction p lam D := by
  rw [condRDFunction_def]
  refine Real.sInf_nonneg (Set.forall_mem_image.2 fun D_c _ ↦ Finset.sum_nonneg fun c _ ↦ ?_)
  refine mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [componentRDFunction_def]
  exact Real.sInf_nonneg (Set.forall_mem_image.2 fun d _ ↦ by
    rw [componentModeRateSum_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ modeRate_nonneg _ _))

/-- Finiteness of `condERDFunction` for every strictly positive distortion target $D > 0$. -/
theorem condERDFunction_lt_top_of_pos {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i)
    {D : ℝ} (hD : 0 < D) : condERDFunction p lam D < ⊤ := by
  rw [condERDFunction_eq_ofReal_condRDFunction p hlam hD]
  exact ENNReal.ofReal_lt_top

/-- Identification of `(condERDFunction p lam D).toReal` with `condRDFunction p lam D` for $D > 0$.
-/
theorem toReal_condERDFunction_of_pos {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i)
    {D : ℝ} (hD : 0 < D) : (condERDFunction p lam D).toReal = condRDFunction p lam D := by
  rw [condERDFunction_eq_ofReal_condRDFunction p hlam hD,
    ENNReal.toReal_ofReal (condRDFunction_nonneg_syn p lam D)]

/-- Finiteness of `operationalEuclideanRD` for a Gaussian-mixture source at every $D > 0$. -/
theorem operationalEuclideanRD_mix_lt_top_of_pos {κ ι : Type*}
    [Fintype κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) {D : ℝ} (hD : 0 < D) :
    operationalEuclideanRD (multivariateGaussianMixtureMeasure p μ R) D < ⊤ := by
  have hle := operationalEuclideanRD_mix_le_condERDFunction_add_labelRate p μ hR D
  have hcond := condERDFunction_lt_top_of_pos p (fun c i ↦ kltEigenvalues_pos_syn (hR c) i) hD
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hcond, ENNReal.ofReal_lt_top⟩)

/-- **Corollary 1: Operational converse–achievability sandwich in `ℝ≥0∞`**: for every
Gaussian-mixture source with
positive-definite covariances and every distortion threshold $D \in \mathbb{R}$,
$R_{\mathrm{cond}}(D) \le R^\star(D) \le R_{\mathrm{cond}}(D) + H(C)/n \le
R_{\mathrm{cond}}(D) + (\log_2 |\kappa|)/n$. -/
theorem operational_rd_sandwich_bounds {κ ι : Type*}
    [Fintype κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) (D : ℝ) :
    condERDFunction p (fun c ↦ kltEigenvalues (hR c).isHermitian) D ≤
        operationalEuclideanRD (multivariateGaussianMixtureMeasure p μ R) D ∧
      operationalEuclideanRD (multivariateGaussianMixtureMeasure p μ R) D ≤
        condERDFunction p (fun c ↦ kltEigenvalues (hR c).isHermitian) D +
          ENNReal.ofReal (normalizedLabelRate (Fintype.card ι) p) ∧
      condERDFunction p (fun c ↦ kltEigenvalues (hR c).isHermitian) D +
          ENNReal.ofReal (normalizedLabelRate (Fintype.card ι) p) ≤
        condERDFunction p (fun c ↦ kltEigenvalues (hR c).isHermitian) D +
          ENNReal.ofReal (Real.logb 2 (Fintype.card κ) / (Fintype.card ι : ℝ)) := by
  refine ⟨condERDFunction_le_operationalEuclideanRD_mix p μ hR D,
    operationalEuclideanRD_mix_le_condERDFunction_add_labelRate p μ hR D, ?_⟩
  gcongr
  rw [normalizedLabelRate_def]
  exact div_le_div_of_nonneg_right (priorEntropyBits_le_logb_card p) (Nat.cast_nonneg _)

/-- **Corollary 1: Real-valued operational sandwich for $D > 0$**: when $D > 0$, both
$R_{\mathrm{cond}}(D)$ and $R^\star(D)$ are finite
(`< ⊤`) and satisfy $R_{\mathrm{cond}}(D) \le R^\star(D).\mathrm{toReal} \le
R_{\mathrm{cond}}(D) + H(C)/n \le R_{\mathrm{cond}}(D) + (\log_2 |\kappa|)/n$. -/
theorem operational_rd_sandwich_bounds_toReal {κ ι : Type*}
    [Fintype κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) {D : ℝ} (hD : 0 < D) :
    let lam := fun c ↦ kltEigenvalues (hR c).isHermitian
    condERDFunction p lam D < ⊤ ∧
      operationalEuclideanRD (multivariateGaussianMixtureMeasure p μ R) D < ⊤ ∧
      condRDFunction p lam D ≤
        (operationalEuclideanRD (multivariateGaussianMixtureMeasure p μ R) D).toReal ∧
      (operationalEuclideanRD (multivariateGaussianMixtureMeasure p μ R) D).toReal ≤
        condRDFunction p lam D + normalizedLabelRate (Fintype.card ι) p ∧
      condRDFunction p lam D + normalizedLabelRate (Fintype.card ι) p ≤
        condRDFunction p lam D + Real.logb 2 (Fintype.card κ) / (Fintype.card ι : ℝ) := by
  intro lam
  have hlam : ∀ c i, 0 < lam c i := fun c i ↦ kltEigenvalues_pos_syn (hR c) i
  have hcond_lt := condERDFunction_lt_top_of_pos p hlam hD
  have hop_lt := operationalEuclideanRD_mix_lt_top_of_pos p μ hR hD
  obtain ⟨h1, h2, _⟩ := operational_rd_sandwich_bounds p μ hR D
  have htoReal : (condERDFunction p lam D).toReal = condRDFunction p lam D :=
    toReal_condERDFunction_of_pos p hlam hD
  have hlow : condRDFunction p lam D ≤
      (operationalEuclideanRD (multivariateGaussianMixtureMeasure p μ R) D).toReal :=
    htoReal ▸ ENNReal.toReal_mono hop_lt.ne h1
  have hlbl_nn : 0 ≤ normalizedLabelRate (Fintype.card ι) p :=
    normalizedLabelRate_nonneg (Fintype.card ι) p
  have hhigh : (operationalEuclideanRD (multivariateGaussianMixtureMeasure p μ R) D).toReal ≤
      condRDFunction p lam D + normalizedLabelRate (Fintype.card ι) p := by
    have hfin : condERDFunction p lam D +
        ENNReal.ofReal (normalizedLabelRate (Fintype.card ι) p) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hcond_lt.ne, ENNReal.ofReal_ne_top⟩
    have hle := ENNReal.toReal_mono hfin h2
    rwa [ENNReal.toReal_add hcond_lt.ne ENNReal.ofReal_ne_top, htoReal,
      ENNReal.toReal_ofReal hlbl_nn] at hle
  have hlog_le : condRDFunction p lam D + normalizedLabelRate (Fintype.card ι) p ≤
      condRDFunction p lam D + Real.logb 2 (Fintype.card κ) / (Fintype.card ι : ℝ) := by
    rw [normalizedLabelRate_def]
    exact add_le_add_right
      (div_le_div_of_nonneg_right (priorEntropyBits_le_logb_card p) (Nat.cast_nonneg _)) _
  exact ⟨hcond_lt, hop_lt, hlow, hhigh, hlog_le⟩

/-- **Corollary 1: Sub-exponential asymptotic optimality**: if $(\log_2 K_n) / (n + 1) \to 0$ as
$n \to \infty$, then for any sequence
of distortion targets $D_n \in \mathbb{R}$ the operational gap
$R^\star(D_n) - R_{\mathrm{cond}}(D_n)$ converges to $0$ in $\mathbb{R}_{\ge 0}^\infty$, and for
strictly positive $D_n > 0$ the real-valued difference converges to $0$. -/
theorem tendsto_operational_rd_gap_zero_of_subexponential
    {K : ℕ → ℕ}
    (p : ∀ n, StdSimplex ℝ≥0 (Fin (K n)))
    (μ : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin (n + 1)))
    {R : ∀ n, Fin (K n) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : ∀ n c, (R n c).PosDef)
    (D : ℕ → ℝ)
    (hsubexp :
      Tendsto (fun n : ℕ ↦ Real.logb 2 (K n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
        operationalEuclideanRD (multivariateGaussianMixtureMeasure (p n) (μ n) (R n)) (D n) -
          condERDFunction (p n) (fun c ↦ kltEigenvalues (hR n c).isHermitian) (D n))
        atTop (𝓝 0) ∧
      ((∀ n, 0 < D n) →
        Tendsto (fun n : ℕ ↦
          (operationalEuclideanRD (multivariateGaussianMixtureMeasure (p n) (μ n) (R n))
              (D n)).toReal -
            (condERDFunction (p n)
              (fun c ↦ kltEigenvalues (hR n c).isHermitian) (D n)).toReal)
          atTop (𝓝 0)) := by
  constructor
  · have htend_enn : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (Real.logb 2 (K n : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsubexp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_enn
      (fun _ ↦ zero_le) fun n ↦ ?_
    obtain ⟨_, h2, h3⟩ := operational_rd_sandwich_bounds (p n) (μ n) (hR n) (D n)
    have hle := h2.trans h3
    simp only [Fintype.card_fin] at hle
    exact tsub_le_iff_right.mpr (by simpa [add_comm] using hle)
  · intro hD
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsubexp
      (fun n ↦ ?_) (fun n ↦ ?_)
    · obtain ⟨_, _, hlow, _, _⟩ :=
        operational_rd_sandwich_bounds_toReal (p n) (μ n) (hR n) (hD n)
      rw [toReal_condERDFunction_of_pos (p n)
        (fun c i ↦ kltEigenvalues_pos_syn (hR n c) i) (hD n)]
      linarith
    · obtain ⟨_, _, _, hhigh, hlog⟩ :=
        operational_rd_sandwich_bounds_toReal (p n) (μ n) (hR n) (hD n)
      rw [toReal_condERDFunction_of_pos (p n)
        (fun c i ↦ kltEigenvalues_pos_syn (hR n c) i) (hD n)]
      simp only [Fintype.card_fin] at hhigh hlog
      linarith

/-- Polynomial mixture-order growth $K_n = (n + 1)^k$ satisfies $\frac{\log_2((n + 1)^k)}{n + 1}
\to 0$. -/
theorem tendsto_logb_pow_div_atTop_zero (k : ℕ) :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (((n + 1 : ℕ) ^ k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hcomp := (hlog.comp hnat).const_mul ((k : ℝ) / Real.log 2)
  rw [mul_zero] at hcomp
  refine hcomp.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Nat.cast_pow, Real.logb, Real.log_pow]
  ring

/-- Stretched-exponential exponent ratio $(n + 1)^\alpha / (n + 1) \to 0$ for $\alpha < 1$. -/
theorem tendsto_rpow_div_atTop_zero {α : ℝ} (hα : α < 1) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ α) / (n + 1 : ℝ)) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ (-(1 - α))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (sub_pos.mpr hα)
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [Nat.cast_add, Nat.cast_one] using h1
  refine (hrpow.comp hnat).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  rw [← Real.rpow_sub_one hpos.ne', show -(1 - α) = α - 1 by ring]

/-- Stretched-exponential mixture-order growth $K_n = \lceil 2^{(n + 1)^\alpha} \rceil$
($0 \le \alpha < 1$) satisfies $\frac{\log_2 K_n}{n + 1} \to 0$. -/
theorem tendsto_logb_ceil_two_rpow_div_atTop_zero {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    Tendsto (fun n : ℕ ↦
      Real.logb 2 (Nat.ceil ((2 : ℝ) ^ ((n + 1 : ℝ) ^ α)) : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦
      1 / ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℝ) ^ α) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using h1.add (tendsto_rpow_div_atTop_zero hα₁)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n ↦ ?_) (fun n ↦ ?_)
  · have hx_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n + 1 : ℝ) ^ α) :=
      Real.one_le_rpow (by norm_num) (Real.rpow_nonneg (by positivity) _)
    have hceil_ge1 : (1 : ℝ) ≤ (Nat.ceil ((2 : ℝ) ^ ((n + 1 : ℝ) ^ α)) : ℝ) :=
      hx_ge1.trans (Nat.le_ceil _)
    exact div_nonneg (Real.logb_nonneg one_lt_two hceil_ge1) (Nat.cast_nonneg _)
  · have hpow_ge1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ α :=
      Real.one_le_rpow (by linarith) hα₀
    have hx_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n + 1 : ℝ) ^ α) :=
      (Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow_ge1)
    have hceil_lt : (Nat.ceil ((2 : ℝ) ^ ((n + 1 : ℝ) ^ α)) : ℝ) <
        (2 : ℝ) ^ ((n + 1 : ℝ) ^ α) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_pos_of_pos (by norm_num) _).le
    have hceil_le : (Nat.ceil ((2 : ℝ) ^ ((n + 1 : ℝ) ^ α)) : ℝ) ≤
        2 * (2 : ℝ) ^ ((n + 1 : ℝ) ^ α) := by linarith
    have hceil_pos : (0 : ℝ) < (Nat.ceil ((2 : ℝ) ^ ((n + 1 : ℝ) ^ α)) : ℝ) :=
      lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
    have hlog_le : Real.logb 2 (Nat.ceil ((2 : ℝ) ^ ((n + 1 : ℝ) ^ α)) : ℝ) ≤
        1 + (n + 1 : ℝ) ^ α := by
      have h1 := (Real.logb_le_logb one_lt_two hceil_pos
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))).mpr hceil_le
      rw [Real.logb_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.logb_self_eq_one one_lt_two, Real.logb_rpow zero_lt_two one_lt_two.ne'] at h1
      exact h1
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    simpa [Nat.cast_add, Nat.cast_one, add_div] using div_le_div_of_nonneg_right hlog_le hn_pos.le

/-- Sub-exponential mixture-order growth $(\log_2 K_n) / n \to 0$ is strictly weaker than fixed
mixture order $K_n = K_0$: every constant $K_0$ satisfies
$(\log_2 K_0)/(n + 1) \to 0$, and there exists $K_n \to \infty$ with
$(\log_2 K_n)/(n + 1) \to 0$. -/
theorem subexponential_strictly_weaker_than_fixed :
    (∀ K₀ : ℕ, Tendsto (fun n : ℕ ↦ Real.logb 2 (K₀ : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0)) ∧
    (∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧
      Tendsto (fun n : ℕ ↦ Real.logb 2 (K n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0)) := by
  refine ⟨fun K₀ ↦ ?_, fun n ↦ n + 1, tendsto_add_atTop_nat 1, ?_⟩
  · have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (Real.logb 2 (K₀ : ℝ))
  · simpa using tendsto_logb_pow_div_atTop_zero 1

/-- Exactness of the operational converse–achievability sandwich when $H(C) = 0$: $R^\star(D) =
R_{\mathrm{cond}}(D)$ for all dimensions $n$ and all
distortion thresholds $D \in \mathbb{R}$. -/
theorem operationalEuclideanRD_mix_eq_condERDFunction_of_priorEntropyBits_eq_zero
    {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) (D : ℝ) (h0 : priorEntropyBits p = 0) :
    operationalEuclideanRD (multivariateGaussianMixtureMeasure p μ R) D =
      condERDFunction p (fun c ↦ kltEigenvalues (hR c).isHermitian) D := by
  obtain ⟨hlow, hhigh, _⟩ := operational_rd_sandwich_bounds p μ hR D
  rw [normalizedLabelRate_def, h0, zero_div, ENNReal.ofReal_zero, add_zero] at hhigh
  exact le_antisymm hhigh hlow

/-- Exactness of two-stage PrismQuant operational rate–distortion when $H(C) = 0$:
$R_{\mathrm{PQ}}(D) = R_{\mathrm{cond}}(D)$ for all dimensions $n$ and
all distortion thresholds $D \in \mathbb{R}$. -/
theorem prismQuantOperationalRD_eq_condERDFunction_of_priorEntropyBits_eq_zero
    {κ ι : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ]
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) {R : κ → Matrix ι ι ℝ}
    (hR : ∀ c, (R c).PosDef) (D : ℝ) (h0 : priorEntropyBits p = 0) :
    prismQuantOperationalRD p μ R D =
      condERDFunction p (fun c ↦ kltEigenvalues (hR c).isHermitian) D := by
  obtain ⟨hlow, hhigh, _⟩ := prismQuant_operational_rd_sandwich_bounds p μ hR D
  rw [normalizedLabelRate_def, h0, zero_div, ENNReal.ofReal_zero, add_zero] at hhigh
  exact le_antisymm hhigh hlow

end CorollarySandwich

/-! ### 3. Concrete Intended-Domain Joint-Hypothesis Witnesses -/

section Witnesses

/-- Non-uniform 2-component prior $(1/3, 2/3) \in \mathrm{StdSimplex}\,\mathbb{R}_{\ge 0}\,
(\mathrm{Fin}\,2)$. -/
def witnessMixturePrior : StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![(1 / 3 : ℝ≥0), 2 / 3]
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    ext
    simp only [Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero, Matrix.cons_val_one,
      NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    norm_num

/-- Component weights of `witnessMixturePrior`. -/
@[simp, grind =]
theorem witnessMixturePrior_weights (c : Fin 2) :
    witnessMixturePrior.weights c = if c = 0 then (1 / 3 : ℝ≥0) else 2 / 3 := by
  fin_cases c <;> rfl

/-- Deterministic 2-component prior $(1, 0) \in \mathrm{StdSimplex}\,\mathbb{R}_{\ge 0}\,
(\mathrm{Fin}\,2)$ attaining $H(C) = 0$. -/
def deterministicTwoPrior : StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![(1 : ℝ≥0), 0]
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp

/-- Component weights of `deterministicTwoPrior`. -/
@[simp, grind =]
theorem deterministicTwoPrior_weights (c : Fin 2) :
    deterministicTwoPrior.weights c = if c = 0 then (1 : ℝ≥0) else 0 := by
  fin_cases c <;> rfl

/-- Distinct 2-dimensional component mean vectors $\mu_0 = (0, 0)$ and $\mu_1 = (2, 0)$. -/
def witnessMeans : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![2, 0]]

/-- Component mean evaluation of `witnessMeans`. -/
@[simp, grind =]
theorem witnessMeans_apply (c : Fin 2) :
    witnessMeans c = if c = 0 then WithLp.toLp 2 ![0, 0] else WithLp.toLp 2 ![2, 0] := by
  fin_cases c <;> rfl

/-- Distinct 2-dimensional positive-definite diagonal covariances $\mathrm{diag}(4, 1)$ and
$\mathrm{diag}(1, 2)$. -/
def witnessCovs : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.diagonal ![4, 1], Matrix.diagonal ![1, 2]]

/-- Component covariance evaluation of `witnessCovs`. -/
@[simp, grind =]
theorem witnessCovs_apply (c : Fin 2) :
    witnessCovs c = if c = 0 then Matrix.diagonal ![4, 1] else Matrix.diagonal ![1, 2] := by
  fin_cases c <;> rfl

/-- Every component covariance in `witnessCovs` is strictly positive definite. -/
theorem witnessCovs_posDef (c : Fin 2) : (witnessCovs c).PosDef := by
  fin_cases c <;> exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma prod_kltEigenvalues_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∏ i : ι, kltEigenvalues hS.isHermitian i = S.det := by
  have hdiag := congrArg Matrix.det (kltMatrix_transpose_mul_cov_mul hS.isHermitian)
  rw [Matrix.det_diagonal, Matrix.det_mul, Matrix.det_mul] at hdiag
  have hsq : (kltMatrix hS.isHermitian)ᵀ.det * (kltMatrix hS.isHermitian).det = 1 := by
    rw [← Matrix.det_mul, kltMatrix_transpose_mul_self hS.isHermitian, Matrix.det_one]
  rw [mul_assoc, mul_comm S.det _, ← mul_assoc, hsq, one_mul] at hdiag
  exact hdiag.symm

private lemma condRDFunction_fin2_one_ge_of_det {κ : Type*} [Fintype κ]
    (p : StdSimplex ℝ≥0 κ) {R : κ → Matrix (Fin 2) (Fin 2) ℝ}
    (hR : ∀ c, (R c).PosDef) :
    (4 * Real.log 2)⁻¹ * ∑ c : κ, (p.weights c : ℝ) * Real.log (R c).det ≤
      condRDFunction p (fun c ↦ kltEigenvalues (hR c).isHermitian) 1 := by
  set lam : κ → Fin 2 → ℝ := fun c ↦ kltEigenvalues (hR c).isHermitian
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hconst_mem : (fun _ : κ ↦ (1 : ℝ)) ∈ condFeasibleComponentBudgets p 1 :=
    mem_condFeasibleComponentBudgets_iff.mpr ⟨fun _ ↦ zero_lt_one, by
      simp [p.sum_coe_weights]⟩
  rw [condRDFunction_def]
  refine le_csInf ⟨_, ⟨fun _ ↦ 1, hconst_mem, rfl⟩⟩ (Set.forall_mem_image.2 fun D_c hD_c ↦ ?_)
  obtain ⟨hD_pos, hD_sum⟩ := mem_condFeasibleComponentBudgets_iff.mp hD_c
  have hcomp_lb : ∀ c : κ,
      (4 * Real.log 2)⁻¹ * (Real.log (R c).det - 2 * Real.log (D_c c)) ≤
        componentRDFunction (lam c) (D_c c) := fun c ↦ by
    have hconst_d : (fun _ : Fin 2 ↦ D_c c) ∈ componentFeasibleModeDistortions (D_c c) :=
      mem_componentFeasibleModeDistortions_iff.mpr ⟨fun _ ↦ hD_pos c, by
        rw [componentModeDistortionSum_def, Fin.sum_univ_two]
        simp only [Fintype.card_fin, Nat.cast_ofNat]
        linarith⟩
    rw [componentRDFunction_def]
    refine le_csInf ⟨_, ⟨fun _ ↦ D_c c, hconst_d, rfl⟩⟩
      (Set.forall_mem_image.2 fun d hd ↦ ?_)
    obtain ⟨hd_pos, hd_sum⟩ := mem_componentFeasibleModeDistortions_iff.mp hd
    rw [componentModeDistortionSum_def, Fin.sum_univ_two] at hd_sum
    have hprod_le : d 0 * d 1 ≤ (D_c c) ^ 2 := by
      have hsq : 4 * (d 0 * d 1) ≤ (d 0 + d 1) ^ 2 := by nlinarith [sq_nonneg (d 0 - d 1)]
      have hsum_le : (d 0 + d 1) ^ 2 ≤ (2 * D_c c) ^ 2 :=
        pow_le_pow_left₀ (add_pos (hd_pos 0) (hd_pos 1)).le (by norm_num at hd_sum; linarith) 2
      linarith
    have hdet_eq : lam c 0 * lam c 1 = (R c).det := by
      simpa [Fin.prod_univ_two] using prod_kltEigenvalues_eq_det (hR c)
    have hmode_ge (i : Fin 2) :
        (2 * Real.log 2)⁻¹ * Real.log (lam c i / d i) ≤ modeRate (lam c i) (d i) := by
      rw [modeRate_def, Real.logb]
      have := le_max_right (0 : ℝ) (Real.log (lam c i / d i) / Real.log 2)
      linarith [show 2⁻¹ * (Real.log (lam c i / d i) / Real.log 2) =
        (2 * Real.log 2)⁻¹ * Real.log (lam c i / d i) by ring]
    have hlog_prod : Real.log (R c).det - 2 * Real.log (D_c c) ≤
        Real.log (lam c 0 / d 0) + Real.log (lam c 1 / d 1) := by
      have hlam0 := kltEigenvalues_pos_syn (hR c) 0
      have hlam1 := kltEigenvalues_pos_syn (hR c) 1
      rw [← Real.log_mul (div_pos hlam0 (hd_pos 0)).ne' (div_pos hlam1 (hd_pos 1)).ne',
        div_mul_div_comm, hdet_eq,
        show (2 : ℝ) * Real.log (D_c c) = Real.log ((D_c c) ^ 2) by
          rw [Real.log_pow]; norm_num,
        ← Real.log_div (hR c).det_pos.ne' (pow_pos (hD_pos c) 2).ne']
      exact Real.log_le_log (div_pos (hR c).det_pos (pow_pos (hD_pos c) 2))
        (div_le_div_of_nonneg_left (hR c).det_pos.le (mul_pos (hd_pos 0) (hd_pos 1)) hprod_le)
    rw [componentModeRateSum_def, Fin.sum_univ_two]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hsum_rates := add_le_add (hmode_ge 0) (hmode_ge 1)
    have hmul_le := mul_le_mul_of_nonneg_left hlog_prod (by positivity : 0 ≤ (4 * Real.log 2)⁻¹)
    linarith [show (2 : ℝ)⁻¹ * ((2 * Real.log 2)⁻¹ * Real.log (lam c 0 / d 0) +
        (2 * Real.log 2)⁻¹ * Real.log (lam c 1 / d 1)) =
      (4 * Real.log 2)⁻¹ * (Real.log (lam c 0 / d 0) + Real.log (lam c 1 / d 1)) by ring]
  have hlog_sum : ∑ c : κ, (p.weights c : ℝ) * Real.log (D_c c) ≤ 0 := by
    have h1 : ∑ c : κ, (p.weights c : ℝ) * Real.log (D_c c) ≤
        ∑ c : κ, (p.weights c : ℝ) * (D_c c - 1) :=
      Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (hD_pos c)) (NNReal.coe_nonneg _)
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, p.sum_coe_weights] at h1
    linarith
  calc (4 * Real.log 2)⁻¹ * ∑ c : κ, (p.weights c : ℝ) * Real.log (R c).det
      ≤ (4 * Real.log 2)⁻¹ * (∑ c : κ, (p.weights c : ℝ) * Real.log (R c).det -
          2 * ∑ c : κ, (p.weights c : ℝ) * Real.log (D_c c)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ∑ c : κ, (p.weights c : ℝ) *
          ((4 * Real.log 2)⁻¹ * (Real.log (R c).det - 2 * Real.log (D_c c))) := by
        simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c c) :=
        Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hcomp_lb c) (NNReal.coe_nonneg _)

/-- **Non-degenerate intended-domain joint-hypothesis witness** on the non-uniform 2-component,
2-dimensional Gaussian mixture with weights $(1/3, 2/3)$, distinct means $(0, 0)$ and $(2, 0)$,
distinct positive-definite covariances $\mathrm{diag}(4, 1)$ and $\mathrm{diag}(1, 2)$, and
distortion threshold $D = 1 > 0$. -/
theorem witness_nondegenerate_mixture_rd :
    let lam := fun c ↦ kltEigenvalues (witnessCovs_posDef c).isHermitian
    0 < priorEntropyBits witnessMixturePrior ∧
      (∀ c, (witnessCovs c).PosDef) ∧
      0 < condERDFunction witnessMixturePrior lam 1 ∧
      condERDFunction witnessMixturePrior lam 1 < ⊤ ∧
      operationalEuclideanRD
        (multivariateGaussianMixtureMeasure witnessMixturePrior witnessMeans witnessCovs) 1 < ⊤ ∧
      (condERDFunction witnessMixturePrior lam 1 ≤
          operationalEuclideanRD
            (multivariateGaussianMixtureMeasure witnessMixturePrior witnessMeans witnessCovs) 1 ∧
        operationalEuclideanRD
            (multivariateGaussianMixtureMeasure witnessMixturePrior witnessMeans witnessCovs) 1 ≤
          condERDFunction witnessMixturePrior lam 1 +
            ENNReal.ofReal (normalizedLabelRate 2 witnessMixturePrior) ∧
        condERDFunction witnessMixturePrior lam 1 +
            ENNReal.ofReal (normalizedLabelRate 2 witnessMixturePrior) ≤
          condERDFunction witnessMixturePrior lam 1 +
            ENNReal.ofReal (Real.logb 2 2 / (2 : ℝ))) ∧
      0 < gaussianBhattacharyyaDist (witnessMeans 0) (witnessMeans 1)
        (witnessCovs 0) (witnessCovs 1) := by
  intro lam
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hH_pos : 0 < priorEntropyBits witnessMixturePrior := by
    rw [priorEntropyBits_def, Fin.sum_univ_two]
    simp only [witnessMixturePrior_weights, Fin.isValue, ↓reduceIte, one_ne_zero]
    push_cast
    have hlog13 : Real.logb 2 (1 / 3) < 0 :=
      Real.logb_neg one_lt_two (by norm_num) (by norm_num)
    have hlog23 : Real.logb 2 (2 / 3) < 0 :=
      Real.logb_neg one_lt_two (by norm_num) (by norm_num)
    nlinarith
  have hdet0 : (witnessCovs 0).det = 4 := by simp [witnessCovs]
  have hdet1 : (witnessCovs 1).det = 2 := by simp [witnessCovs]
  have hcond_ge : (1 / 3 : ℝ) ≤ condRDFunction witnessMixturePrior lam 1 := by
    have hlb := condRDFunction_fin2_one_ge_of_det witnessMixturePrior witnessCovs_posDef
    rw [Fin.sum_univ_two] at hlb
    simp only [witnessMixturePrior_weights, Fin.isValue, ↓reduceIte, one_ne_zero,
      hdet0, hdet1] at hlb
    push_cast at hlb
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [hlog4] at hlb
    have heq : (4 * Real.log 2)⁻¹ * ((1 / 3 : ℝ) * (2 * Real.log 2) + (2 / 3 : ℝ) * Real.log 2) =
        1 / 3 := by
      field_simp [hlog2.ne']; ring
    exact heq ▸ hlb
  have hcond_pos : 0 < condERDFunction witnessMixturePrior lam 1 := by
    rw [condERDFunction_eq_ofReal_condRDFunction witnessMixturePrior
      (fun c i ↦ kltEigenvalues_pos_syn (witnessCovs_posDef c) i) zero_lt_one,
      ENNReal.ofReal_pos]
    linarith
  have hcond_lt : condERDFunction witnessMixturePrior lam 1 < ⊤ :=
    condERDFunction_lt_top_of_pos witnessMixturePrior
      (fun c i ↦ kltEigenvalues_pos_syn (witnessCovs_posDef c) i) zero_lt_one
  have hop_lt : operationalEuclideanRD
      (multivariateGaussianMixtureMeasure witnessMixturePrior witnessMeans witnessCovs) 1 < ⊤ :=
    operationalEuclideanRD_mix_lt_top_of_pos witnessMixturePrior witnessMeans witnessCovs_posDef
      zero_lt_one
  have hsand := operational_rd_sandwich_bounds witnessMixturePrior witnessMeans witnessCovs_posDef 1
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hsand
  have hbhat_pos : 0 < gaussianBhattacharyyaDist (witnessMeans 0) (witnessMeans 1)
      (witnessCovs 0) (witnessCovs 1) := by
    have hSmix : gaussianMixtureCov (1 / 2) (witnessCovs 0) (witnessCovs 1) =
        Matrix.diagonal ![(5 / 2 : ℝ), 3 / 2] := by
      rw [gaussianMixtureCov_def]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hinv : (gaussianMixtureCov (1 / 2) (witnessCovs 0) (witnessCovs 1))⁻¹ =
        Matrix.diagonal ![(2 / 5 : ℝ), 2 / 3] := by
      rw [hSmix]
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hquad : ⟪witnessMeans 0 - witnessMeans 1,
        (gaussianMixtureCov (1 / 2) (witnessCovs 0) (witnessCovs 1))⁻¹.toEuclideanLin
          (witnessMeans 0 - witnessMeans 1)⟫ = 8 / 5 := by
      rw [hinv]
      simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, witnessMeans_apply, Fin.isValue,
        ↓reduceIte, one_ne_zero]
      norm_num
    have hdet_mix :
        (gaussianMixtureCov (1 / 2) (witnessCovs 0) (witnessCovs 1)).det = 15 / 4 := by
      rw [hSmix, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
    have hsqrt_lt : Real.sqrt ((witnessCovs 0).det * (witnessCovs 1).det) < 15 / 4 := by
      rw [hdet0, hdet1]
      refine (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (4 * 2 : ℝ) < (15 / 4) ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    have hlog_pos : 0 < Real.log
        ((gaussianMixtureCov (1 / 2) (witnessCovs 0) (witnessCovs 1)).det /
          Real.sqrt ((witnessCovs 0).det * (witnessCovs 1).det)) := by
      rw [hdet_mix]
      exact Real.log_pos ((one_lt_div (by rw [hdet0, hdet1]; positivity)).mpr hsqrt_lt)
    rw [gaussianBhattacharyyaDist_def, hquad]
    linarith
  exact ⟨hH_pos, witnessCovs_posDef, hcond_pos, hcond_lt, hop_lt, hsand, hbhat_pos⟩

/-- **Zero-entropy intended-domain joint-hypothesis witness** on the deterministic 2-component
mixture prior $(1, 0)$ with `witnessMeans` and `witnessCovs` at $D = 1$: $H(C) = 0$ yields exact
equality $R^\star(1) = R_{\mathrm{cond}}(1) \in (0, \infty)$. -/
theorem witness_zero_entropy_mixture_rd :
    let lam := fun c ↦ kltEigenvalues (witnessCovs_posDef c).isHermitian
    priorEntropyBits deterministicTwoPrior = 0 ∧
      operationalEuclideanRD
          (multivariateGaussianMixtureMeasure deterministicTwoPrior witnessMeans witnessCovs) 1 =
        condERDFunction deterministicTwoPrior lam 1 ∧
      0 < condERDFunction deterministicTwoPrior lam 1 ∧
      condERDFunction deterministicTwoPrior lam 1 < ⊤ := by
  intro lam
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hH0 : priorEntropyBits deterministicTwoPrior = 0 := by
    rw [priorEntropyBits_def, Fin.sum_univ_two]
    simp [deterministicTwoPrior_weights]
  have heq : operationalEuclideanRD
      (multivariateGaussianMixtureMeasure deterministicTwoPrior witnessMeans witnessCovs) 1 =
      condERDFunction deterministicTwoPrior lam 1 :=
    operationalEuclideanRD_mix_eq_condERDFunction_of_priorEntropyBits_eq_zero
      deterministicTwoPrior witnessMeans witnessCovs_posDef 1 hH0
  have hdet0 : (witnessCovs 0).det = 4 := by simp [witnessCovs]
  have hcond_ge : (1 / 2 : ℝ) ≤ condRDFunction deterministicTwoPrior lam 1 := by
    have hlb := condRDFunction_fin2_one_ge_of_det deterministicTwoPrior witnessCovs_posDef
    rw [Fin.sum_univ_two] at hlb
    simp only [deterministicTwoPrior_weights, Fin.isValue, ↓reduceIte, one_ne_zero,
      NNReal.coe_one, one_mul, NNReal.coe_zero, zero_mul, add_zero, hdet0] at hlb
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [hlog4] at hlb
    have heq' : (4 * Real.log 2)⁻¹ * (2 * Real.log 2) = 1 / 2 := by
      field_simp [hlog2.ne']; ring
    exact heq' ▸ hlb
  have hcond_pos : 0 < condERDFunction deterministicTwoPrior lam 1 := by
    rw [condERDFunction_eq_ofReal_condRDFunction deterministicTwoPrior
      (fun c i ↦ kltEigenvalues_pos_syn (witnessCovs_posDef c) i) zero_lt_one,
      ENNReal.ofReal_pos]
    linarith
  have hcond_lt : condERDFunction deterministicTwoPrior lam 1 < ⊤ :=
    condERDFunction_lt_top_of_pos deterministicTwoPrior
      (fun c i ↦ kltEigenvalues_pos_syn (witnessCovs_posDef c) i) zero_lt_one
  exact ⟨hH0, heq, hcond_pos, hcond_lt⟩

end Witnesses

end Papers.arxiv_2605_15507

end
