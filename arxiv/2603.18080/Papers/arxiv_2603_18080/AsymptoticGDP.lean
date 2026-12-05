module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.ScoreCLT
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Local Asymptotic Normality and Asymptotic Gaussian Differential Privacy

This module formalizes the local asymptotic normality (LAN) and asymptotic Gaussian differential
privacy (GDP) conclusions of Section 6, Theorem 6.2(iii) in Alex Shvets, *"Growing Alphabets in
Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
Equivariant Design"* (`arXiv:2603.18080v2`), under standard Lean axioms:

1. **Binary experiment Le Cam deficiency and distance**:
   - One-sided Le Cam deficiency `binaryLeCamDeficiency` over Markov randomization kernels
     $K : \alpha \rightsquigarrow \beta$ and symmetric Le Cam distance `binaryLeCamDist`, with
     nonnegativity, symmetry, reflexivity, and normalized total-variation upper bounds
     (`binaryLeCamDeficiency_le_half_tvDist`, `binaryLeCamDist_le_max_half_tvDist`).
2. **Quadratic log-likelihood expansions (LAN)**:
   - Null log-likelihood-ratio central limit theorem
     `tendstoInDistribution_canonicalLogLR_null`:
     $(\Lambda_{n_k, d_k} + I_{0, d_k} / (2 n_k)) / \sqrt{I_{0, d_k} / n_k} \Rightarrow
     \mathcal{N}(0, 1)$ under $P_{n_k, d_k}$ whenever $n_k I_{0, d_k} \to \infty$.
   - Alternative log-likelihood-ratio central limit theorem
     `tendstoInDistribution_canonicalLogLR_alt`:
     $(\Lambda_{n_k, d_k} - I_{0, d_k} / (2 n_k)) / \sqrt{I_{0, d_k} / n_k} \Rightarrow
     \mathcal{N}(0, 1)$ under $Q_{n_k, d_k}$ whenever $n_k I_{0, d_k} \to \infty$.
3. **Asymptotic GDP in Le Cam distance and privacy-curve convergence**:
   - Centered likelihood-ratio variance identity `sum_nullHistDist_mul_centered_sq`:
     $\mathbb{E}_{P_{n,d}}[U_{n,d}^2] = I_{0,d}(a, b) / n$.
   - Convergence of $(P_{n_k, d_k}, Q_{n_k, d_k})$ to the Gaussian shift experiment
     $\mathcal{G}_{\mu_{n_k, d_k}} = (\mathcal{N}(-\mu_{n_k, d_k}^2 / 2, \mu_{n_k, d_k}^2),
     \mathcal{N}(\mu_{n_k, d_k}^2 / 2, \mu_{n_k, d_k}^2))$ in Le Cam distance
     (`tendsto_binaryLeCamDist_gaussianShift`).
   - Pointwise convergence of the exact one-sided privacy curve to
     $\delta_{\mathrm{GDP}(\mu_{n_k, d_k})}(\varepsilon)$ for every fixed $\varepsilon \ge 0$
     (`tendsto_abs_oneSidedPrivacyCurve_sub_gdpPrivacyCurve`).

## Main declarations

- `Papers.arxiv_2603_18080.binaryLeCamDeficiency`,
  `Papers.arxiv_2603_18080.binaryLeCamDist`,
  `Papers.arxiv_2603_18080.binaryLeCamDist_le_max_half_tvDist`
- `Papers.arxiv_2603_18080.sum_nullHistDist_mul_centered_sq`
- `Papers.arxiv_2603_18080.tendstoInDistribution_canonicalLogLR_null`,
  `Papers.arxiv_2603_18080.tendstoInDistribution_canonicalLogLR_alt`
- `Papers.arxiv_2603_18080.tendsto_binaryLeCamDist_gaussianShift`,
  `Papers.arxiv_2603_18080.tendsto_abs_oneSidedPrivacyCurve_sub_gdpPrivacyCurve`

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`):
  Section 6, Theorem 6.2(iii) (`\label{thm:dichotomy}`, lines 1106–1135 and
  1485–1580).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2603_18080

/-! ### Binary Experiment Le Cam Deficiency and Distance -/

section BinaryLeCamDefs

/-- The one-sided Le Cam deficiency $\delta((P_1, Q_1), (P_2, Q_2))$ between binary statistical
experiments $(P_1, Q_1)$ on $(\alpha, m_\alpha)$ and $(P_2, Q_2)$ on $(\beta, m_\beta)$, defined
as the infimum over all Markov randomization kernels $K : \alpha \rightsquigarrow \beta$ of
$\max\{\tfrac{1}{2}\|K \circ P_1 - P_2\|_{\mathrm{TV}},\,
\tfrac{1}{2}\|K \circ Q_1 - Q_2\|_{\mathrm{TV}}\}$ (using Mathlib's factor-2 `tvDist`). -/
noncomputable def binaryLeCamDeficiency {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (P₁ Q₁ : Measure α) (P₂ Q₂ : Measure β) : ℝ :=
  sInf (Set.range fun K : {K : Kernel α β // IsMarkovKernel K} ↦
    max ((1 / 2 : ℝ) * tvDist (K.1 ∘ₘ P₁) P₂) ((1 / 2 : ℝ) * tvDist (K.1 ∘ₘ Q₁) Q₂))

/-- Unfolding formula for `binaryLeCamDeficiency`. -/
lemma binaryLeCamDeficiency_def {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (P₁ Q₁ : Measure α) (P₂ Q₂ : Measure β) :
    binaryLeCamDeficiency P₁ Q₁ P₂ Q₂ =
      sInf (Set.range fun K : {K : Kernel α β // IsMarkovKernel K} ↦
        max ((1 / 2 : ℝ) * tvDist (K.1 ∘ₘ P₁) P₂) ((1 / 2 : ℝ) * tvDist (K.1 ∘ₘ Q₁) Q₂)) := by
  rfl

/-- The symmetric Le Cam distance
$\Delta((P_1, Q_1), (P_2, Q_2)) := \max\{\delta((P_1, Q_1), (P_2, Q_2)),\,
\delta((P_2, Q_2), (P_1, Q_1))\}$
between two binary statistical experiments. -/
noncomputable def binaryLeCamDist {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (P₁ Q₁ : Measure α) (P₂ Q₂ : Measure β) : ℝ :=
  max (binaryLeCamDeficiency P₁ Q₁ P₂ Q₂) (binaryLeCamDeficiency P₂ Q₂ P₁ Q₁)

/-- Unfolding formula for `binaryLeCamDist`. -/
lemma binaryLeCamDist_def {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (P₁ Q₁ : Measure α) (P₂ Q₂ : Measure β) :
    binaryLeCamDist P₁ Q₁ P₂ Q₂ =
      max (binaryLeCamDeficiency P₁ Q₁ P₂ Q₂) (binaryLeCamDeficiency P₂ Q₂ P₁ Q₁) := by
  rfl

/-- Nonnegativity of `binaryLeCamDeficiency`. -/
lemma binaryLeCamDeficiency_nonneg {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (P₁ Q₁ : Measure α) (P₂ Q₂ : Measure β) :
    0 ≤ binaryLeCamDeficiency P₁ Q₁ P₂ Q₂ := by
  rw [binaryLeCamDeficiency_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨K, rfl⟩
  exact le_max_of_le_left (mul_nonneg (by positivity) tvDist_nonneg)

/-- Nonnegativity of `binaryLeCamDist`. -/
lemma binaryLeCamDist_nonneg {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (P₁ Q₁ : Measure α) (P₂ Q₂ : Measure β) :
    0 ≤ binaryLeCamDist P₁ Q₁ P₂ Q₂ := by
  rw [binaryLeCamDist_def]
  exact le_max_of_le_left (binaryLeCamDeficiency_nonneg P₁ Q₁ P₂ Q₂)

/-- Symmetry of `binaryLeCamDist`. -/
lemma binaryLeCamDist_comm {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (P₁ Q₁ : Measure α) (P₂ Q₂ : Measure β) :
    binaryLeCamDist P₁ Q₁ P₂ Q₂ = binaryLeCamDist P₂ Q₂ P₁ Q₁ := by
  rw [binaryLeCamDist_def, binaryLeCamDist_def, max_comm]

/-- Reflexivity of `binaryLeCamDeficiency`. -/
@[simp, grind =]
lemma binaryLeCamDeficiency_self {α : Type*} [MeasurableSpace α] (P Q : Measure α) :
    binaryLeCamDeficiency P Q P Q = 0 := by
  refine le_antisymm ?_ (binaryLeCamDeficiency_nonneg P Q P Q)
  rw [binaryLeCamDeficiency_def]
  have hbdd : BddBelow (Set.range fun K : {K : Kernel α α // IsMarkovKernel K} ↦
      max ((1 / 2 : ℝ) * tvDist (K.1 ∘ₘ P) P) ((1 / 2 : ℝ) * tvDist (K.1 ∘ₘ Q) Q)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨K, rfl⟩
    exact le_max_of_le_left (mul_nonneg (by positivity) tvDist_nonneg)
  refine csInf_le hbdd ⟨⟨Kernel.id, inferInstance⟩, ?_⟩
  simp [tvDist_self]

/-- Reflexivity of `binaryLeCamDist`. -/
@[simp, grind =]
lemma binaryLeCamDist_self {α : Type*} [MeasurableSpace α] (P Q : Measure α) :
    binaryLeCamDist P Q P Q = 0 := by
  rw [binaryLeCamDist_def, binaryLeCamDeficiency_self, max_self]

/-- Bounding `binaryLeCamDeficiency` by the normalized total-variation distance of the target
experiment via the constant Markov kernel `Kernel.const α P₂`. -/
lemma binaryLeCamDeficiency_le_half_tvDist {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (P₁ Q₁ : Measure α) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure Q₁] (P₂ Q₂ : Measure β) [IsProbabilityMeasure P₂] :
    binaryLeCamDeficiency P₁ Q₁ P₂ Q₂ ≤ (1 / 2 : ℝ) * tvDist P₂ Q₂ := by
  rw [binaryLeCamDeficiency_def]
  have hbdd : BddBelow (Set.range fun K : {K : Kernel α β // IsMarkovKernel K} ↦
      max ((1 / 2 : ℝ) * tvDist (K.1 ∘ₘ P₁) P₂) ((1 / 2 : ℝ) * tvDist (K.1 ∘ₘ Q₁) Q₂)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨K, rfl⟩
    exact le_max_of_le_left (mul_nonneg (by positivity) tvDist_nonneg)
  refine csInf_le hbdd ⟨⟨Kernel.const α P₂, inferInstance⟩, ?_⟩
  have hP : (Kernel.const α P₂) ∘ₘ P₁ = P₂ := by simp
  have hQ : (Kernel.const α P₂) ∘ₘ Q₁ = P₂ := by simp
  dsimp only
  rw [hP, hQ, tvDist_self, mul_zero,
    max_eq_right (mul_nonneg (by positivity) tvDist_nonneg)]

/-- Bounding `binaryLeCamDist` between two binary experiments by the maximum of their internal
normalized total-variation distances. -/
theorem binaryLeCamDist_le_max_half_tvDist {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (P₁ Q₁ : Measure α) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure Q₁] (P₂ Q₂ : Measure β) [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₂] :
    binaryLeCamDist P₁ Q₁ P₂ Q₂ ≤
      max ((1 / 2 : ℝ) * tvDist P₁ Q₁) ((1 / 2 : ℝ) * tvDist P₂ Q₂) := by
  rw [binaryLeCamDist_def, max_comm]
  exact max_le_max (binaryLeCamDeficiency_le_half_tvDist P₂ Q₂ P₁ Q₁)
    (binaryLeCamDeficiency_le_half_tvDist P₁ Q₁ P₂ Q₂)

end BinaryLeCamDefs

/-! ### Part (iii): Local Asymptotic Normality (LAN) and Asymptotic GDP -/

section PartThreeLANAndGDP

variable {X Y : Type*}

private lemma bddAbove_range_abs_measureReal_sub_stdNormalCdf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → ℝ) :
    BddAbove (Set.range fun t : ℝ ↦ |P.real {ω | W ω ≤ t} - stdNormalCdf t|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hP0 : 0 ≤ P.real {ω | W ω ≤ t} := measureReal_nonneg
  have hP1 : P.real {ω | W ω ≤ t} ≤ 1 :=
    (measureReal_mono (μ := P) (Set.subset_univ _)).trans_eq probReal_univ
  have hC0 : 0 ≤ stdNormalCdf t := by
    rw [stdNormalCdf_def]
    exact cdf_nonneg _ _
  have hC1 : stdNormalCdf t ≤ 1 := by
    rw [stdNormalCdf_def]
    exact cdf_le_one _ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma gaussian_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W) (M : ℝ) :
    P.real {ω | M < |W ω|} ≤
      2 * stdNormalCdf (-M) + 2 * kolmogorovDistToStdNormal P W := by
  have hsub : {ω | M < |W ω|} ⊆ {ω | W ω ≤ -M} ∪ {ω | M < W ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases lt_abs.mp hω with h1 | h2
    · exact Or.inr h1
    · exact Or.inl (by linarith)
  have h1 : P.real {ω | W ω ≤ -M} ≤ stdNormalCdf (-M) + kolmogorovDistToStdNormal P W := by
    have hle : |P.real {ω | W ω ≤ -M} - stdNormalCdf (-M)| ≤ kolmogorovDistToStdNormal P W := by
      rw [kolmogorovDistToStdNormal_def]
      exact le_csSup (bddAbove_range_abs_measureReal_sub_stdNormalCdf P W) ⟨-M, rfl⟩
    linarith [(abs_le.mp hle).2]
  have h2 : P.real {ω | M < W ω} ≤ stdNormalCdf (-M) + kolmogorovDistToStdNormal P W := by
    have hcompl : {ω | M < W ω} = {ω | W ω ≤ M}ᶜ := by
      ext ω
      simp [not_le]
    have hmeas : MeasurableSet {ω | W ω ≤ M} := measurableSet_le hW measurable_const
    have hprob_compl : P.real {ω | W ω ≤ M}ᶜ = 1 - P.real {ω | W ω ≤ M} := by
      rw [measureReal_compl hmeas]
      simp
    rw [hcompl, hprob_compl]
    have hle : |P.real {ω | W ω ≤ M} - stdNormalCdf M| ≤ kolmogorovDistToStdNormal P W := by
      rw [kolmogorovDistToStdNormal_def]
      exact le_csSup (bddAbove_range_abs_measureReal_sub_stdNormalCdf P W) ⟨M, rfl⟩
    have hsym : 1 - stdNormalCdf M = stdNormalCdf (-M) := by
      rw [stdNormalCdf_def, stdNormalCdf_def, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    linarith [(abs_le.mp hle).1]
  calc
    P.real {ω | M < |W ω|}
        ≤ P.real ({ω | W ω ≤ -M} ∪ {ω | M < W ω}) := measureReal_mono hsub
    _ ≤ P.real {ω | W ω ≤ -M} + P.real {ω | M < W ω} := measureReal_union_le _ _
    _ ≤ 2 * stdNormalCdf (-M) + 2 * kolmogorovDistToStdNormal P W := by linarith

private lemma tendsto_stdNormalCdf_neg_atTop :
    Tendsto (fun M : ℝ ↦ stdNormalCdf (-M)) atTop (𝓝 0) := by
  simp_rw [stdNormalCdf_def, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  have htop : Tendsto (fun M : ℝ ↦ cdf (gaussianReal 0 1) M) atTop (𝓝 1) :=
    tendsto_cdf_atTop (gaussianReal 0 1)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htop

private lemma tendsto_measureReal_abs_mul_ge_zero
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {W : ∀ k, Ω k → ℝ} (hW : ∀ k, Measurable (W k))
    (hkd : Tendsto (fun k ↦ kolmogorovDistToStdNormal (P k) (W k)) atTop (𝓝 0))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) {p : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (P k).real {ω | ε ≤ |a k| * |W k ω| ^ p}) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨M, _, hM_cdf⟩ : ∃ M : ℝ, 1 < M ∧ 2 * stdNormalCdf (-M) < δ / 2 := by
    obtain ⟨M₀, hM₀⟩ :=
      (Metric.tendsto_atTop.mp tendsto_stdNormalCdf_neg_atTop) (δ / 4) (by positivity)
    refine ⟨max M₀ 2, by linarith [le_max_right M₀ 2], ?_⟩
    have hle_M0 : stdNormalCdf (-max M₀ 2) ≤ stdNormalCdf (-M₀) := by
      rw [stdNormalCdf_def, stdNormalCdf_def]
      exact monotone_cdf (gaussianReal 0 1) (neg_le_neg (le_max_left M₀ 2))
    have hlt := hM₀ M₀ le_rfl
    rw [Real.dist_eq, sub_zero] at hlt
    linarith [(abs_lt.mp hlt).2]
  have hM_pos : 0 < M := by linarith
  have hMp_pos : 0 < M ^ p := pow_pos hM_pos p
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hkd) (δ / 4) (by positivity)
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp ha) (ε / M ^ p) (by positivity)
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have ha_lt : |a k| < ε / M ^ p := by
    simpa [Real.dist_eq] using hK₂ k ((le_max_right K₁ K₂).trans hk)
  have hsub : {ω | ε ≤ |a k| * |W k ω| ^ p} ⊆ {ω | M < |W k ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hleW
    rw [not_lt] at hleW
    have hpow_le : |W k ω| ^ p ≤ M ^ p := pow_le_pow_left₀ (abs_nonneg _) hleW p
    have hmul : |a k| * |W k ω| ^ p < (ε / M ^ p) * M ^ p := by
      rcases eq_or_lt_of_le (pow_nonneg (abs_nonneg (W k ω)) p) with h0 | hposW
      · rw [← h0, mul_zero]; positivity
      · exact (mul_lt_mul_of_pos_right ha_lt hposW).trans_le
          (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    rw [div_mul_cancel₀ _ hMp_pos.ne'] at hmul
    linarith
  have htail := gaussian_tail_bound (P := P k) (hW k) M
  have hkd_lt : kolmogorovDistToStdNormal (P k) (W k) < δ / 4 := by
    have hdist := hK₁ k ((le_max_left K₁ K₂).trans hk)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (abs_lt.mp hdist).2
  have hmono : (P k).real {ω | ε ≤ |a k| * |W k ω| ^ p} ≤ (P k).real {ω | M < |W k ω|} :=
    measureReal_mono hsub
  linarith

/-- **Local asymptotic normality under the null hypothesis** (Theorem 6.2(iii), Equation
`\label{eq:LAN-null}`): along any sequence $(n_k, d_k)$ with
$n_k I_{0, d_k}(a_{d_k}, b_{d_k}) \to \infty$,
$$\frac{\Lambda_{n_k, d_k}^{a_{d_k} b_{d_k}} + I_{0, d_k}(a_{d_k}, b_{d_k}) / (2 n_k)}
{\sqrt{I_{0, d_k}(a_{d_k}, b_{d_k}) / n_k}} \Longrightarrow \mathcal{N}(0, 1)$$
under $P_{n_k, d_k}$. -/
theorem tendstoInDistribution_canonicalLogLR_null
    {X Y : ℕ → Type*} [∀ d, Fintype (Y d)] [∀ d, DecidableEq (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d))
    (a b : ∀ d, X d) (n d : ℕ → ℕ)
    (hnI : Tendsto (fun k ↦ (n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k)))
      atTop atTop) :
    @TendstoInDistribution ℕ ℝ ℝ
      (fun k ↦ (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k))))
      (fun _ ↦ ⊤) _ _ _ _
      (fun k N ↦ (canonicalLogLR (W (d k)) (a (d k)) (b (d k)) N.1 +
        pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) / (2 * (n k : ℝ))) /
        canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)))
      atTop id
      (fun k ↦ nullHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k))
      (fun k ↦ isProbabilityMeasure_nullHistMeasure
        (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k))
      (gaussianReal 0 1) inferInstance := by
  let Ωk : ℕ → Type _ := fun k ↦ (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k)))
  let _ : ∀ k, MeasurableSpace (Ωk k) := fun _ ↦ ⊤
  let P : ∀ k, @Measure (Ωk k) ⊤ :=
    fun k ↦ nullHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k)
  let _ : ∀ k, IsProbabilityMeasure (P k) :=
    fun k ↦ isProbabilityMeasure_nullHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k)
  let S : ∀ k, Ωk k → ℝ :=
    fun k N ↦ canonicalStdScore (W (d k)) (a (d k)) (b (d k)) (n k) N.1
  let Ylan : ∀ k, Ωk k → ℝ :=
    fun k N ↦ (canonicalLogLR (W (d k)) (a (d k)) (b (d k)) N.1 +
      pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) / (2 * (n k : ℝ))) /
      canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k))
  have hS_clt := tendstoInDistribution_canonicalStdScore_null hW hpos a b n d hnI
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hS_clt
    (fun k ↦ (measurable_of_finite _).aemeasurable) fun ε hε ↦ ?_
  obtain ⟨_, hmu_zero⟩ :=
    tendsto_natCast_and_canonicalGaussianScale_of_tendsto_mul_pairwiseChiSq hW hpos a b n d hnI
  have hkd_zero : Tendsto (fun k ↦ kolmogorovDistToStdNormal (P k) (S k)) atTop (𝓝 0) := by
    have h := hS_clt
    rw [tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
      (m := 0) (v := 1) one_ne_zero
      (fun k ↦ (measurable_of_finite _).aemeasurable)
      ⟨aemeasurable_id, Measure.map_id⟩] at h
    simpa only [kolmogorovDistToStdNormal_def, stdNormalCdf_def] using h
  let μseq : ℕ → ℝ := fun k ↦ canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k))
  have hmu2_zero : Tendsto (fun k ↦ μseq k ^ 2) atTop (𝓝 0) := by
    simpa using hmu_zero.pow 2
  have ht1 := tendsto_measureReal_abs_mul_ge_zero (P := P) (W := S) (p := 1)
    (fun _ ↦ measurable_of_finite _) hkd_zero hmu_zero
    (by positivity : (0 : ℝ) < 1 / 2)
  have ht2 := tendsto_measureReal_abs_mul_ge_zero (P := P) (W := S) (p := 3)
    (fun _ ↦ measurable_of_finite _) hkd_zero hmu2_zero
    (by positivity : 0 < ε / 3)
  have ht3 := tendsto_measureReal_abs_mul_ge_zero (P := P) (W := S) (p := 2)
    (fun _ ↦ measurable_of_finite _) hkd_zero hmu_zero
    (by positivity : 0 < (2 / 3 : ℝ) * ε)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using (ht1.add ht2).add ht3)
  filter_upwards [hnI.eventually (eventually_gt_atTop (0 : ℝ)),
    hmu_zero.eventually (gt_mem_nhds (by positivity : 0 < (2 / 3 : ℝ) * ε))] with k hk hmu_lt
  have hn_pos : (0 : ℝ) < n k := by
    by_contra h0
    have hn0 : n k = 0 := by exact_mod_cast le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
    simp [hn0] at hk
  have hchi_pos : 0 < pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) :=
    pos_of_mul_pos_right hk hn_pos.le
  set μ : ℝ := μseq k
  have hμ_pos : 0 < μ := by
    rw [show μ = canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) from rfl,
      canonicalGaussianScale_def]
    exact Real.sqrt_pos.mpr (div_pos hchi_pos hn_pos)
  have hμ_sq : μ ^ 2 = pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) / (n k : ℝ) := by
    rw [show μ = canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) from rfl,
      canonicalGaussianScale_def]
    exact Real.sq_sqrt (div_nonneg hchi_pos.le hn_pos.le)
  have hsub :
      {N : Ωk k | ε ≤ dist (Ylan k N) (S k N)} ⊆
      ({N | (1 / 2 : ℝ) ≤ |μ| * |S k N| ^ 1} ∪
        {N | ε / 3 ≤ |μ ^ 2| * |S k N| ^ 3}) ∪
        {N | (2 / 3 : ℝ) * ε ≤ |μ| * |S k N| ^ 2} := by
    intro N hN
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hN ⊢
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    set U : ℝ := canonicalCenteredLR (W (d k)) (a (d k)) (b (d k)) N.1
    have hU_eq : U = μ * S k N := by
      dsimp only [S, μ, μseq]
      rw [canonicalStdScore_def]
      exact (mul_div_cancel₀ _ hμ_pos.ne').symm
    have habsU : |U| < 1 / 2 := by
      rw [hU_eq, abs_mul]
      simpa using h1
    have hrem := abs_log_one_add_sub_add_sq_div_two_le (abs_le.mp habsU.le)
    have hdiff : Ylan k N - S k N =
        (Real.log (1 + U) - U + U ^ 2 / 2) / μ - (μ / 2) * S k N ^ 2 + μ / 2 := by
      dsimp only [Ylan, S]
      rw [canonicalLogLR_def, canonicalStdScore_def]
      have hLR : canonicalLR (W (d k)) (a (d k)) (b (d k)) N.1 = 1 + U := by
        dsimp only [U]
        rw [canonicalCenteredLR_def]
        ring
      have hμ_def : canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) = μ := rfl
      have hU_def : canonicalCenteredLR (W (d k)) (a (d k)) (b (d k)) N.1 = U := rfl
      have hchi_half :
          pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) / (2 * (n k : ℝ)) = μ ^ 2 / 2 := by
        rw [hμ_sq]; ring
      rw [hLR, hμ_def, hU_def, hchi_half, hU_eq]
      field_simp [hμ_pos.ne']
      ring
    have hcube_lt : |Real.log (1 + U) - U + U ^ 2 / 2| / μ < ε / 3 := by
      rw [div_lt_iff₀ hμ_pos]
      have hU3 : |U| ^ 3 = μ * (|μ ^ 2| * |S k N| ^ 3) := by
        rw [hU_eq, abs_mul, abs_of_pos hμ_pos, abs_of_pos (sq_pos_of_pos hμ_pos)]
        ring
      have hmul_lt : μ * (|μ ^ 2| * |S k N| ^ 3) < μ * (ε / 3) :=
        mul_lt_mul_of_pos_left h2 hμ_pos
      linarith [hrem]
    have hsq_lt : |(μ / 2) * S k N ^ 2| < ε / 3 := by
      rw [abs_mul, abs_of_pos (half_pos hμ_pos), abs_sq]
      rw [abs_of_pos hμ_pos, sq_abs] at h3
      linarith
    have hmu_half_lt : |μ / 2| < ε / 3 := by
      rw [abs_of_pos (half_pos hμ_pos)]
      have hlt : μ < (2 / 3 : ℝ) * ε := by simpa [abs_of_pos hμ_pos] using hmu_lt
      linarith
    have htri : |Ylan k N - S k N| ≤
        |Real.log (1 + U) - U + U ^ 2 / 2| / μ + |(μ / 2) * S k N ^ 2| + |μ / 2| := by
      rw [hdiff]
      calc
        |(Real.log (1 + U) - U + U ^ 2 / 2) / μ - (μ / 2) * S k N ^ 2 + μ / 2|
            ≤ |(Real.log (1 + U) - U + U ^ 2 / 2) / μ - (μ / 2) * S k N ^ 2| + |μ / 2| :=
              abs_add_le _ _
        _ ≤ |(Real.log (1 + U) - U + U ^ 2 / 2) / μ| + |(μ / 2) * S k N ^ 2| + |μ / 2| :=
              add_le_add (abs_sub _ _) le_rfl
        _ = |Real.log (1 + U) - U + U ^ 2 / 2| / μ + |(μ / 2) * S k N ^ 2| + |μ / 2| := by
              rw [abs_div, abs_of_pos hμ_pos]
    linarith
  exact (measureReal_mono (μ := P k) hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))

/-- **Local asymptotic normality under the alternative hypothesis** (Theorem 6.2(iii), Equation
`\label{eq:LAN-alt}`): along any sequence $(n_k, d_k)$ with
$n_k I_{0, d_k}(a_{d_k}, b_{d_k}) \to \infty$,
$$\frac{\Lambda_{n_k, d_k}^{a_{d_k} b_{d_k}} - I_{0, d_k}(a_{d_k}, b_{d_k}) / (2 n_k)}
{\sqrt{I_{0, d_k}(a_{d_k}, b_{d_k}) / n_k}} \Longrightarrow \mathcal{N}(0, 1)$$
under $Q_{n_k, d_k}$. -/
theorem tendstoInDistribution_canonicalLogLR_alt
    {X Y : ℕ → Type*} [∀ d, Fintype (Y d)] [∀ d, DecidableEq (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d))
    (a b : ∀ d, X d) (n d : ℕ → ℕ) (i₀ : ∀ k, Fin (n k))
    (hnI : Tendsto (fun k ↦ (n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k)))
      atTop atTop) :
    @TendstoInDistribution ℕ ℝ ℝ
      (fun k ↦ (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k))))
      (fun _ ↦ ⊤) _ _ _ _
      (fun k N ↦ (canonicalLogLR (W (d k)) (a (d k)) (b (d k)) N.1 -
        pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) / (2 * (n k : ℝ))) /
        canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)))
      atTop id
      (fun k ↦ altHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k))
      (fun k ↦ isProbabilityMeasure_altHistMeasure
        (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k))
      (gaussianReal 0 1) inferInstance := by
  let Ωk : ℕ → Type _ := fun k ↦ (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k)))
  let _ : ∀ k, MeasurableSpace (Ωk k) := fun _ ↦ ⊤
  let Q : ∀ k, @Measure (Ωk k) ⊤ :=
    fun k ↦ altHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k)
  let _ : ∀ k, IsProbabilityMeasure (Q k) :=
    fun k ↦ isProbabilityMeasure_altHistMeasure
      (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k)
  let Z : ∀ k, Ωk k → ℝ :=
    fun k N ↦ canonicalStdScore (W (d k)) (a (d k)) (b (d k)) (n k) N.1 -
      canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k))
  let Ylan : ∀ k, Ωk k → ℝ :=
    fun k N ↦ (canonicalLogLR (W (d k)) (a (d k)) (b (d k)) N.1 -
      pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) / (2 * (n k : ℝ))) /
      canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k))
  have hZ_clt := tendstoInDistribution_canonicalStdScore_sub_alt hW hpos a b n d i₀ hnI
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hZ_clt
    (fun k ↦ (measurable_of_finite _).aemeasurable) fun ε hε ↦ ?_
  obtain ⟨_, hmu_zero⟩ :=
    tendsto_natCast_and_canonicalGaussianScale_of_tendsto_mul_pairwiseChiSq hW hpos a b n d hnI
  have hkd_zero : Tendsto (fun k ↦ kolmogorovDistToStdNormal (Q k) (Z k)) atTop (𝓝 0) := by
    have h := hZ_clt
    rw [tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
      (m := 0) (v := 1) one_ne_zero
      (fun k ↦ (measurable_of_finite _).aemeasurable)
      ⟨aemeasurable_id, Measure.map_id⟩] at h
    simpa only [kolmogorovDistToStdNormal_def, stdNormalCdf_def] using h
  let μseq : ℕ → ℝ := fun k ↦ canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k))
  have hmu2_zero : Tendsto (fun k ↦ μseq k ^ 2) atTop (𝓝 0) := by
    simpa using hmu_zero.pow 2
  have ht1 := tendsto_measureReal_abs_mul_ge_zero (P := Q) (W := Z) (p := 1)
    (fun _ ↦ measurable_of_finite _) hkd_zero hmu_zero
    (by positivity : (0 : ℝ) < 1 / 4)
  have ht2 := tendsto_measureReal_abs_mul_ge_zero (P := Q) (W := Z) (p := 3)
    (fun _ ↦ measurable_of_finite _) hkd_zero hmu2_zero
    (by positivity : 0 < ε / 32)
  have ht3 := tendsto_measureReal_abs_mul_ge_zero (P := Q) (W := Z) (p := 2)
    (fun _ ↦ measurable_of_finite _) hkd_zero hmu_zero
    (by positivity : 0 < ε / 2)
  have ht4 := tendsto_measureReal_abs_mul_ge_zero (P := Q) (W := Z) (p := 1)
    (fun _ ↦ measurable_of_finite _) hkd_zero hmu2_zero
    (by positivity : 0 < ε / 4)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using ((ht1.add ht2).add ht3).add ht4)
  have hmu_small :
      ∀ᶠ k in atTop, μseq k < min (1 / 2) (min ((ε / 32) ^ (1 / 5 : ℝ)) (ε / 4)) := by
    have hpos_rhs : 0 < min (1 / 2 : ℝ) (min ((ε / 32) ^ (1 / 5 : ℝ)) (ε / 4)) := by
      refine lt_min (by positivity) (lt_min ?_ (by positivity))
      exact Real.rpow_pos_of_pos (by positivity) _
    filter_upwards [hmu_zero.eventually (gt_mem_nhds hpos_rhs)] with k hk
    exact hk
  filter_upwards [hnI.eventually (eventually_gt_atTop (0 : ℝ)), hmu_small] with k hk hmu_lt
  have hn_pos : (0 : ℝ) < n k := by
    by_contra h0
    have hn0 : n k = 0 := by exact_mod_cast le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
    simp [hn0] at hk
  have hchi_pos : 0 < pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) :=
    pos_of_mul_pos_right hk hn_pos.le
  set μ : ℝ := μseq k
  have hμ_pos : 0 < μ := by
    rw [show μ = canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) from rfl,
      canonicalGaussianScale_def]
    exact Real.sqrt_pos.mpr (div_pos hchi_pos hn_pos)
  have hμ_sq : μ ^ 2 = pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) / (n k : ℝ) := by
    rw [show μ = canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) from rfl,
      canonicalGaussianScale_def]
    exact Real.sq_sqrt (div_nonneg hchi_pos.le hn_pos.le)
  have hμ_lt_half : μ < 1 / 2 := hmu_lt.trans_le (min_le_left _ _)
  have hμ_sq_lt_quarter : μ ^ 2 < 1 / 4 := by nlinarith
  have hμ_rpow : μ < (ε / 32) ^ (1 / 5 : ℝ) :=
    hmu_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hμ5_lt : μ ^ 5 < ε / 32 := by
    have hpow := Real.rpow_lt_rpow hμ_pos.le hμ_rpow (by positivity : (0 : ℝ) < 5)
    rw [← Real.rpow_mul (by positivity : 0 ≤ ε / 32)] at hpow
    norm_num at hpow
    exact_mod_cast hpow
  have hμ_lt_eps4 : μ < ε / 4 :=
    hmu_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hμ3_lt : μ ^ 3 < ε / 8 := by
    calc
      μ ^ 3 = μ ^ 2 * μ := by ring
      _ < (1 / 4) * (ε / 4) := mul_lt_mul'' hμ_sq_lt_quarter hμ_lt_eps4 (by positivity) hμ_pos.le
      _ < ε / 8 := by linarith
  have hsub :
      {N : Ωk k | ε ≤ dist (Ylan k N) (Z k N)} ⊆
      (({N | (1 / 4 : ℝ) ≤ |μ| * |Z k N| ^ 1} ∪
          {N | ε / 32 ≤ |μ ^ 2| * |Z k N| ^ 3}) ∪
          {N | ε / 2 ≤ |μ| * |Z k N| ^ 2}) ∪
          {N | ε / 4 ≤ |μ ^ 2| * |Z k N| ^ 1} := by
    intro N hN
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hN ⊢
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
    set U : ℝ := canonicalCenteredLR (W (d k)) (a (d k)) (b (d k)) N.1
    have hU_eq : U = μ * Z k N + μ ^ 2 := by
      dsimp only [Z, μ, μseq]
      rw [canonicalStdScore_def, mul_sub, mul_div_cancel₀ _ hμ_pos.ne']
      ring
    have habs_muZ : |μ * Z k N| < 1 / 4 := by
      rw [abs_mul]
      simpa using h1
    have habsU : |U| < 1 / 2 := by
      rw [hU_eq]
      calc
        |μ * Z k N + μ ^ 2| ≤ |μ * Z k N| + |μ ^ 2| := abs_add_le _ _
        _ = |μ * Z k N| + μ ^ 2 := by rw [abs_of_pos (sq_pos_of_pos hμ_pos)]
        _ < 1 / 4 + 1 / 4 := add_lt_add habs_muZ hμ_sq_lt_quarter
        _ = 1 / 2 := by norm_num
    have hrem := abs_log_one_add_sub_add_sq_div_two_le (abs_le.mp habsU.le)
    have hdiff : Ylan k N - Z k N =
        (Real.log (1 + U) - U + U ^ 2 / 2) / μ -
          (μ / 2) * Z k N ^ 2 - μ ^ 2 * Z k N - μ ^ 3 / 2 + μ / 2 := by
      dsimp only [Ylan]
      rw [canonicalLogLR_def]
      have hLR : canonicalLR (W (d k)) (a (d k)) (b (d k)) N.1 = 1 + U := by
        dsimp only [U]
        rw [canonicalCenteredLR_def]
        ring
      have hμ_def : canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) = μ := rfl
      have hchi_half :
          pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) / (2 * (n k : ℝ)) = μ ^ 2 / 2 := by
        rw [hμ_sq]; ring
      rw [hLR, hμ_def, hchi_half, hU_eq]
      field_simp [hμ_pos.ne']
      ring
    have hcube_ineq : |U| ^ 3 ≤ 4 * (|μ * Z k N| ^ 3 + (μ ^ 2) ^ 3) := by
      rw [hU_eq]
      have hsum_le : |μ * Z k N + μ ^ 2| ≤ |μ * Z k N| + μ ^ 2 :=
        (abs_add_le (μ * Z k N) (μ ^ 2)).trans_eq (by rw [abs_of_nonneg (sq_nonneg μ)])
      have hp3 : |μ * Z k N + μ ^ 2| ^ 3 ≤ (|μ * Z k N| + μ ^ 2) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hsum_le 3
      have halg : (|μ * Z k N| + μ ^ 2) ^ 3 ≤ 4 * (|μ * Z k N| ^ 3 + (μ ^ 2) ^ 3) := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ 3 * (|μ * Z k N| + μ ^ 2))
          (sq_nonneg (|μ * Z k N| - μ ^ 2))]
      exact hp3.trans halg
    have hcube_div_lt : |Real.log (1 + U) - U + U ^ 2 / 2| / μ < ε / 4 := by
      rw [div_lt_iff₀ hμ_pos]
      have hp1 : |μ * Z k N| ^ 3 = μ * (|μ ^ 2| * |Z k N| ^ 3) := by
        rw [abs_mul, abs_of_pos hμ_pos, abs_of_pos (sq_pos_of_pos hμ_pos)]
        ring
      have hp2 : (μ ^ 2) ^ 3 = μ * μ ^ 5 := by ring
      have hlt1 : μ * (|μ ^ 2| * |Z k N| ^ 3) < μ * (ε / 32) :=
        mul_lt_mul_of_pos_left h2 hμ_pos
      have hlt2 : μ * μ ^ 5 < μ * (ε / 32) :=
        mul_lt_mul_of_pos_left hμ5_lt hμ_pos
      linarith [hrem, hcube_ineq]
    have hsq_lt : |(μ / 2) * Z k N ^ 2| < ε / 4 := by
      rw [abs_mul, abs_of_pos (half_pos hμ_pos), abs_sq]
      rw [abs_of_pos hμ_pos, sq_abs] at h3
      linarith
    have hlin_lt : |μ ^ 2 * Z k N| < ε / 4 := by
      rw [abs_mul]
      simpa using h4
    have hmu3_half_lt : |μ ^ 3 / 2| < ε / 16 := by
      rw [abs_of_pos (by positivity)]
      linarith
    have hmu_half_lt : |μ / 2| < ε / 8 := by
      rw [abs_of_pos (half_pos hμ_pos)]
      linarith
    have htri : |Ylan k N - Z k N| ≤
        |Real.log (1 + U) - U + U ^ 2 / 2| / μ +
          |(μ / 2) * Z k N ^ 2| + |μ ^ 2 * Z k N| + |μ ^ 3 / 2| + |μ / 2| := by
      rw [hdiff]
      calc
        |(Real.log (1 + U) - U + U ^ 2 / 2) / μ -
            (μ / 2) * Z k N ^ 2 - μ ^ 2 * Z k N - μ ^ 3 / 2 + μ / 2|
            ≤ |(Real.log (1 + U) - U + U ^ 2 / 2) / μ -
                (μ / 2) * Z k N ^ 2 - μ ^ 2 * Z k N - μ ^ 3 / 2| + |μ / 2| :=
              abs_add_le _ _
        _ ≤ |(Real.log (1 + U) - U + U ^ 2 / 2) / μ -
              (μ / 2) * Z k N ^ 2 - μ ^ 2 * Z k N| + |μ ^ 3 / 2| + |μ / 2| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ |(Real.log (1 + U) - U + U ^ 2 / 2) / μ - (μ / 2) * Z k N ^ 2| +
              |μ ^ 2 * Z k N| + |μ ^ 3 / 2| + |μ / 2| :=
            add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
        _ ≤ |(Real.log (1 + U) - U + U ^ 2 / 2) / μ| + |(μ / 2) * Z k N ^ 2| +
              |μ ^ 2 * Z k N| + |μ ^ 3 / 2| + |μ / 2| :=
            add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl
        _ = |Real.log (1 + U) - U + U ^ 2 / 2| / μ + |(μ / 2) * Z k N ^ 2| +
              |μ ^ 2 * Z k N| + |μ ^ 3 / 2| + |μ / 2| := by
            rw [abs_div, abs_of_pos hμ_pos]
    linarith
  exact (measureReal_mono (μ := Q k) hsub).trans
    ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))

/-- Second moment of the centered canonical likelihood ratio under the null shuffled law:
$\mathbb{E}_{P_{n,d}^{ab}}[U_{n,d}^{ab}(N)^2] = I_0(W, a, b) / n$. -/
theorem sum_nullHistDist_mul_centered_sq [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    (a b : X) {n : ℕ} (hn : 1 ≤ n) :
    ∑ N : ValidHist (Y := Y) n, nullHistDist W a n N * (canonicalCenteredLR W a b N) ^ 2 =
      pairwiseChiSq W a b / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean0 : ∑ z : Y, W a z * (pairwiseLR W a b z - 1) = 0 := by
    calc
      ∑ z : Y, W a z * (pairwiseLR W a b z - 1)
          = (∑ z : Y, W a z * pairwiseLR W a b z) - ∑ z : Y, W a z := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun z _ ↦ by ring
      _ = 1 - 1 := by rw [sum_mul_pairwiseLR hW hpos a b, hW.sum_eq_one a]
      _ = 0 := sub_self 1
  have htuple :
      ∑ N : ValidHist (Y := Y) n, nullHistDist W a n N * (canonicalCenteredLR W a b N) ^ 2 =
        (1 / (n : ℝ)) ^ 2 * ∑ y : Fin n → Y,
          nullTupleDist W a n y * (∑ i : Fin n, (pairwiseLR W a b (y i) - 1)) ^ 2 := by
    simp only [nullHistDist_def, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := tupleToHist) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [← (Finset.mem_filter.mp hy).2, canonicalCenteredLR_tupleToHist W a b hn y]
    ring
  have hexpand :
      ∑ y : Fin n → Y,
          nullTupleDist W a n y * (∑ i : Fin n, (pairwiseLR W a b (y i) - 1)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ∑ y : Fin n → Y,
          nullTupleDist W a n y *
            ((pairwiseLR W a b (y i) - 1) * (pairwiseLR W a b (y j) - 1)) := by
    have hsq : ∀ y : Fin n → Y,
        nullTupleDist W a n y * (∑ i : Fin n, (pairwiseLR W a b (y i) - 1)) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n,
            nullTupleDist W a n y *
              ((pairwiseLR W a b (y i) - 1) * (pairwiseLR W a b (y j) - 1)) := by
      intro y
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    simp_rw [hsq]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have hinner : ∀ i j : Fin n,
      ∑ y : Fin n → Y,
          nullTupleDist W a n y *
            ((pairwiseLR W a b (y i) - 1) * (pairwiseLR W a b (y j) - 1)) =
        if i = j then pairwiseChiSq W a b else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      let g : Fin n → Y → ℝ := fun k z ↦
        if k = i then W a z * (pairwiseLR W a b z - 1) ^ 2 else W a z
      have hprod : ∀ y : Fin n → Y,
          nullTupleDist W a n y *
              ((pairwiseLR W a b (y i) - 1) * (pairwiseLR W a b (y i) - 1)) =
            ∏ k : Fin n, g k (y k) := by
        intro y
        rw [nullTupleDist_def,
          ← Finset.mul_prod_erase Finset.univ (fun k ↦ W a (y k)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun k ↦ g k (y k)) (Finset.mem_univ i)]
        have hgi : g i (y i) = W a (y i) * (pairwiseLR W a b (y i) - 1) ^ 2 := by simp [g]
        have hrest : ∏ k ∈ Finset.univ.erase i, g k (y k) =
            ∏ k ∈ Finset.univ.erase i, W a (y k) :=
          Finset.prod_congr rfl fun k hk ↦ by simp [g, (Finset.mem_erase.mp hk).1]
        rw [hgi, hrest]
        ring
      simp_rw [hprod]
      rw [← Fintype.prod_sum,
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ ∑ z : Y, g k z) (Finset.mem_univ i)]
      have hsum_i : ∑ z : Y, g i z = pairwiseChiSq W a b := by
        simp only [g, ↓reduceIte, pairwiseChiSq_eq_sum_mul_sq_sub_one hpos a b]
      have hsum_rest : ∏ k ∈ Finset.univ.erase i, ∑ z : Y, g k z = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          simp only [g, (Finset.mem_erase.mp hk).1, ↓reduceIte, hW.sum_eq_one a]
      rw [hsum_i, hsum_rest, mul_one]
    · simp only [hij, ↓reduceIte]
      let g : Fin n → Y → ℝ := fun k z ↦
        if k = i then W a z * (pairwiseLR W a b z - 1)
        else if k = j then W a z * (pairwiseLR W a b z - 1)
        else W a z
      have hprod : ∀ y : Fin n → Y,
          nullTupleDist W a n y *
              ((pairwiseLR W a b (y i) - 1) * (pairwiseLR W a b (y j) - 1)) =
            ∏ k : Fin n, g k (y k) := by
        intro y
        have hj_mem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [nullTupleDist_def,
          ← Finset.mul_prod_erase Finset.univ (fun k ↦ W a (y k)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ W a (y k)) hj_mem,
          ← Finset.mul_prod_erase Finset.univ (fun k ↦ g k (y k)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ g k (y k)) hj_mem]
        have hgi : g i (y i) = W a (y i) * (pairwiseLR W a b (y i) - 1) := by simp [g]
        have hgj : g j (y j) = W a (y j) * (pairwiseLR W a b (y j) - 1) := by
          simp [g, Ne.symm hij]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, g k (y k) =
            ∏ k ∈ (Finset.univ.erase i).erase j, W a (y k) :=
          Finset.prod_congr rfl fun k hk ↦ by
            have hkj := (Finset.mem_erase.mp hk).1
            have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [g, hki, hkj]
        rw [hgi, hgj, hrest]
        ring
      simp_rw [hprod]
      rw [← Fintype.prod_sum]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simpa only [g, ↓reduceIte] using hmean0
  rw [htuple, hexpand]
  simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]

private lemma half_tvDist_nullHistMeasure_altHistMeasure_le [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    (a b : X) {n : ℕ} (i₀ : Fin n) :
    (1 / 2 : ℝ) * @tvDist (Finset.univ : Finset (ValidHist (Y := Y) n)) ⊤
        (nullHistMeasure hW a n) (altHistMeasure hW a b i₀) ≤
      canonicalGaussianScale W n a b := by
  let _ : MeasurableSpace (Finset.univ : Finset (ValidHist (Y := Y) n)) := ⊤
  let _ : MeasurableSingletonClass (Finset.univ : Finset (ValidHist (Y := Y) n)) :=
    ⟨fun _ ↦ trivial⟩
  let P := nullHistMeasure hW a n
  let Q := altHistMeasure hW a b i₀
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_nullHistMeasure hW a n
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_altHistMeasure hW a b i₀
  have hn_ge1 : 1 ≤ n := Fin.pos i₀
  have htv_eq : (1 / 2 : ℝ) * tvDist P Q =
      ∑ N : ValidHist (Y := Y) n,
        nullHistDist W a n N * max (canonicalCenteredLR W a b N) 0 := by
    have hp := InformationTheory.probTvDist_eq_sum_pos_part P Q
    rw [ProbabilityTheory.probTvDist_def] at hp
    rw [hp, ← Finset.sum_coe_sort (Finset.univ : Finset (ValidHist (Y := Y) n))
      (fun N ↦ nullHistDist W a n N * max (canonicalCenteredLR W a b N) 0)]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    have hP_s : P.real {N} = nullHistDist W a n N.1 := by
      dsimp only [P]
      rw [measureReal_def, nullHistMeasure_def, finsetWeightMeasure_apply_singleton,
        ENNReal.toReal_ofReal ((isProbDist_nullHistDist hW a n).nonneg N.1)]
    have hQ_s : Q.real {N} = altHistDist W a b i₀ N.1 := by
      dsimp only [Q]
      rw [measureReal_def, altHistMeasure_def, finsetWeightMeasure_apply_singleton,
        ENNReal.toReal_ofReal ((isProbDist_altHistDist hW a b i₀).nonneg N.1)]
    rw [hP_s, hQ_s, altHistDist_eq_canonicalLR_mul_nullHistDist hpos a b i₀ N.1, max_comm]
    have hfactor : canonicalLR W a b N.1 * nullHistDist W a n N.1 - nullHistDist W a n N.1 =
        nullHistDist W a n N.1 * canonicalCenteredLR W a b N.1 := by
      rw [canonicalCenteredLR_def]; ring
    rw [hfactor, ← mul_zero (nullHistDist W a n N.1),
      mul_max_of_nonneg _ _ ((isProbDist_nullHistDist hW a n).nonneg N.1)]
    simp
  rw [htv_eq]
  set μ : ℝ := canonicalGaussianScale W n a b
  have hμ_nn : 0 ≤ μ := by
    rw [show μ = canonicalGaussianScale W n a b from rfl, canonicalGaussianScale_def]
    exact Real.sqrt_nonneg _
  have hμ_sq : μ ^ 2 = pairwiseChiSq W a b / (n : ℝ) := by
    rw [show μ = canonicalGaussianScale W n a b from rfl, canonicalGaussianScale_def]
    exact Real.sq_sqrt (div_nonneg (pairwiseChiSq_nonneg hW a b) (Nat.cast_nonneg n))
  rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
  · have hsum_sq := sum_nullHistDist_mul_centered_sq hW hpos a b hn_ge1
    rw [← hμ_sq, ← hμ0] at hsum_sq
    norm_num at hsum_sq
    have hterm_zero : ∀ N : ValidHist (Y := Y) n,
        nullHistDist W a n N * max (canonicalCenteredLR W a b N) 0 = 0 := by
      intro N
      have hsingle : nullHistDist W a n N * (canonicalCenteredLR W a b N) ^ 2 ≤ 0 := by
        rw [← hsum_sq]
        exact Finset.single_le_sum
          (fun N' _ ↦ mul_nonneg ((isProbDist_nullHistDist hW a n).nonneg N') (sq_nonneg _))
          (Finset.mem_univ N)
      have hzero : nullHistDist W a n N * (canonicalCenteredLR W a b N) ^ 2 = 0 :=
        le_antisymm hsingle
          (mul_nonneg ((isProbDist_nullHistDist hW a n).nonneg N) (sq_nonneg _))
      rcases mul_eq_zero.mp hzero with hP0 | hU0
      · simp [hP0]
      · simp [sq_eq_zero_iff.mp hU0]
    rw [Finset.sum_eq_zero fun N _ ↦ hterm_zero N, ← hμ0]
  · have hpt : ∀ u : ℝ, max u 0 ≤ (u ^ 2 + μ ^ 2) / (2 * μ) := by
      intro u
      refine max_le ?_ (by positivity)
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (u - μ)]
    calc
      ∑ N : ValidHist (Y := Y) n, nullHistDist W a n N * max (canonicalCenteredLR W a b N) 0
          ≤ ∑ N : ValidHist (Y := Y) n,
              nullHistDist W a n N * ((canonicalCenteredLR W a b N ^ 2 + μ ^ 2) / (2 * μ)) :=
            Finset.sum_le_sum fun N _ ↦
              mul_le_mul_of_nonneg_left (hpt _) ((isProbDist_nullHistDist hW a n).nonneg N)
      _ = ((∑ N : ValidHist (Y := Y) n,
            nullHistDist W a n N * canonicalCenteredLR W a b N ^ 2) +
            μ ^ 2 * ∑ N : ValidHist (Y := Y) n, nullHistDist W a n N) / (2 * μ) := by
          rw [Finset.sum_congr rfl fun N _ ↦ (mul_div_assoc _ _ _).symm, ← Finset.sum_div]
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun N _ ↦ by ring
      _ = (μ ^ 2 + μ ^ 2 * 1) / (2 * μ) := by
          rw [sum_nullHistDist_mul_centered_sq hW hpos a b hn_ge1, ← hμ_sq,
            (isProbDist_nullHistDist hW a n).sum_eq_one]
      _ = μ := by field_simp [hμ_pos.ne']; ring

private lemma half_tvDist_gaussianShift_le {μ : ℝ} (hμ : 0 ≤ μ) :
    (1 / 2 : ℝ) * tvDist
      (gaussianReal (-μ ^ 2 / 2) ⟨μ ^ 2, sq_nonneg μ⟩)
      (gaussianReal (μ ^ 2 / 2) ⟨μ ^ 2, sq_nonneg μ⟩) ≤ μ / 2 := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp [tvDist_self]
  · set v : ℝ≥0 := ⟨μ ^ 2, sq_nonneg μ⟩
    have hv_ne : v ≠ 0 := by
      intro h0
      have : (v : ℝ) = 0 := congr_arg NNReal.toReal h0
      change μ ^ 2 = 0 at this
      exact hμ_pos.ne' (sq_eq_zero_iff.mp this)
    have hfin := InformationTheory.klDiv_gaussianReal_ne_top
      (m₁ := -μ ^ 2 / 2) (m₂ := μ ^ 2 / 2) hv_ne hv_ne
    have hpinsker := InformationTheory.probTvDist_le_sqrt_half_klDiv hfin
    rw [ProbabilityTheory.probTvDist_def,
      InformationTheory.toReal_klDiv_gaussianReal_same_var (-μ ^ 2 / 2) (μ ^ 2 / 2) hv_ne]
      at hpinsker
    have hkl_val : ((-μ ^ 2 / 2 - μ ^ 2 / 2) ^ 2 / (2 * (v : ℝ))) / 2 = (μ / 2) ^ 2 := by
      change ((-μ ^ 2 / 2 - μ ^ 2 / 2) ^ 2 / (2 * μ ^ 2)) / 2 = (μ / 2) ^ 2
      field_simp [hμ_pos.ne']
      ring
    rw [hkl_val, Real.sqrt_sq (by positivity)] at hpinsker
    exact hpinsker

/-- **Asymptotic Gaussian differential privacy in Le Cam distance** (Theorem 6.2(iii)): along any
sequence $(n_k, d_k)$ with $n_k I_{0, d_k}(a_{d_k}, b_{d_k}) \to \infty$, setting
$\mu_{n_k, d_k} = \sqrt{I_{0, d_k}(a_{d_k}, b_{d_k}) / n_k}$, the Le Cam distance between the
canonical shuffle experiment $(P_{n_k, d_k}, Q_{n_k, d_k})$ and the Gaussian shift experiment
$\mathcal{G}_{\mu_{n_k, d_k}} = (\mathcal{N}(-\mu_{n_k, d_k}^2 / 2, \mu_{n_k, d_k}^2),
\mathcal{N}(\mu_{n_k, d_k}^2 / 2, \mu_{n_k, d_k}^2))$ tends to $0$. -/
theorem tendsto_binaryLeCamDist_gaussianShift
    {X Y : ℕ → Type*} [∀ d, Fintype (Y d)] [∀ d, DecidableEq (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d))
    (a b : ∀ d, X d) (n d : ℕ → ℕ) (i₀ : ∀ k, Fin (n k))
    (hnI : Tendsto (fun k ↦ (n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k)))
      atTop atTop) :
    Tendsto (fun k ↦
      let μ := canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k))
      @binaryLeCamDist (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k))) ℝ ⊤ inferInstance
        (nullHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k))
        (altHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k))
        (gaussianReal (-μ ^ 2 / 2) ⟨μ ^ 2, sq_nonneg μ⟩)
        (gaussianReal (μ ^ 2 / 2) ⟨μ ^ 2, sq_nonneg μ⟩)) atTop (𝓝 0) := by
  obtain ⟨_, hmu_zero⟩ :=
    tendsto_natCast_and_canonicalGaussianScale_of_tendsto_mul_pairwiseChiSq hW hpos a b n d hnI
  refine squeeze_zero
    (fun k ↦ @binaryLeCamDist_nonneg _ _ ⊤ inferInstance _ _ _ _)
    (fun k ↦ ?_) hmu_zero
  let _ : MeasurableSpace (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k))) := ⊤
  let _ : IsProbabilityMeasure
      (nullHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k)) :=
    isProbabilityMeasure_nullHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k)
  let _ : IsProbabilityMeasure
      (altHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k)) :=
    isProbabilityMeasure_altHistMeasure
      (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k)
  set μ := canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k))
  have hμ_nn : 0 ≤ μ := by
    rw [show μ = canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) from rfl,
      canonicalGaussianScale_def]
    exact Real.sqrt_nonneg _
  let _ : IsProbabilityMeasure (gaussianReal (-μ ^ 2 / 2) ⟨μ ^ 2, sq_nonneg μ⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal (μ ^ 2 / 2) ⟨μ ^ 2, sq_nonneg μ⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hle := binaryLeCamDist_le_max_half_tvDist
    (nullHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k))
    (altHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k))
    (gaussianReal (-μ ^ 2 / 2) ⟨μ ^ 2, sq_nonneg μ⟩)
    (gaussianReal (μ ^ 2 / 2) ⟨μ ^ 2, sq_nonneg μ⟩)
  have h1 := half_tvDist_nullHistMeasure_altHistMeasure_le
    (hW (d k)).isDiscreteMarkovKernel (hpos (d k)) (a (d k)) (b (d k)) (i₀ k)
  have h2 := half_tvDist_gaussianShift_le hμ_nn
  exact hle.trans (max_le h1 (h2.trans (by linarith)))

/-- **Pointwise convergence of the exact one-sided privacy curve to GDP** (Theorem 6.2(iii)):
along any sequence $(n_k, d_k)$ with $n_k I_{0, d_k}(a_{d_k}, b_{d_k}) \to \infty$, for every
fixed $\varepsilon \ge 0$,
$|\delta_{Q_{n_k, d_k} \| P_{n_k, d_k}}(\varepsilon) -
\delta_{\mathrm{GDP}(\mu_{n_k, d_k})}(\varepsilon)| \to 0$. -/
theorem tendsto_abs_oneSidedPrivacyCurve_sub_gdpPrivacyCurve
    {X Y : ℕ → Type*} [∀ d, Fintype (Y d)] [∀ d, DecidableEq (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d))
    (a b : ∀ d, X d) (n d : ℕ → ℕ) (i₀ : ∀ k, Fin (n k))
    (hnI : Tendsto (fun k ↦ (n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k)))
      atTop atTop)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Tendsto (fun k ↦
      |oneSidedPrivacyCurve
          (nullHistDist (W (d k)) (a (d k)) (n k))
          (altHistDist (W (d k)) (a (d k)) (b (d k)) (i₀ k)) ε -
        gdpPrivacyCurve
          (canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k))) ε|)
      atTop (𝓝 0) := by
  obtain ⟨_, hmu_zero⟩ :=
    tendsto_natCast_and_canonicalGaussianScale_of_tendsto_mul_pairwiseChiSq hW hpos a b n d hnI
  have hdelta_le_mu : ∀ k,
      0 ≤ oneSidedPrivacyCurve (nullHistDist (W (d k)) (a (d k)) (n k))
          (altHistDist (W (d k)) (a (d k)) (b (d k)) (i₀ k)) ε ∧
        oneSidedPrivacyCurve (nullHistDist (W (d k)) (a (d k)) (n k))
            (altHistDist (W (d k)) (a (d k)) (b (d k)) (i₀ k)) ε ≤
          canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) := by
    intro k
    have hNull := isProbDist_nullHistDist (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k)
    rw [oneSidedPrivacyCurve_eq_sum_mul_posPart hNull.nonneg _
      (altHistDist_eq_canonicalLR_mul_nullHistDist (hpos (d k)) (a (d k)) (b (d k)) (i₀ k)) ε]
    refine ⟨Finset.sum_nonneg fun N _ ↦ mul_nonneg (hNull.nonneg N) (le_max_right _ _), ?_⟩
    have hexp_ge1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
    have hmono : ∑ N : ValidHist (Y := Y (d k)) (n k),
        nullHistDist (W (d k)) (a (d k)) (n k) N *
          max (canonicalLR (W (d k)) (a (d k)) (b (d k)) N - Real.exp ε) 0 ≤
      ∑ N : ValidHist (Y := Y (d k)) (n k),
        nullHistDist (W (d k)) (a (d k)) (n k) N *
          max (canonicalCenteredLR (W (d k)) (a (d k)) (b (d k)) N) 0 :=
      Finset.sum_le_sum fun N _ ↦ mul_le_mul_of_nonneg_left
        (max_le_max_right 0 (by rw [canonicalCenteredLR_def]; linarith)) (hNull.nonneg N)
    refine hmono.trans ?_
    have htv := half_tvDist_nullHistMeasure_altHistMeasure_le
      (hW (d k)).isDiscreteMarkovKernel (hpos (d k)) (a (d k)) (b (d k)) (i₀ k)
    let _ : MeasurableSpace (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k))) := ⊤
    let _ : MeasurableSingletonClass
        (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k))) := ⟨fun _ ↦ trivial⟩
    let Pk := nullHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k)
    let Qk := altHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k)
    let _ : IsProbabilityMeasure Pk :=
      isProbabilityMeasure_nullHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k)
    let _ : IsProbabilityMeasure Qk :=
      isProbabilityMeasure_altHistMeasure
        (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k)
    have hp := InformationTheory.probTvDist_eq_sum_pos_part Pk Qk
    rw [ProbabilityTheory.probTvDist_def] at hp
    have heq_sum :
        ∑ N : ValidHist (Y := Y (d k)) (n k),
            nullHistDist (W (d k)) (a (d k)) (n k) N *
              max (canonicalCenteredLR (W (d k)) (a (d k)) (b (d k)) N) 0 =
          (1 / 2 : ℝ) * tvDist Pk Qk := by
      rw [hp, ← Finset.sum_coe_sort (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k)))
        (fun N ↦ nullHistDist (W (d k)) (a (d k)) (n k) N *
          max (canonicalCenteredLR (W (d k)) (a (d k)) (b (d k)) N) 0)]
      refine Finset.sum_congr rfl fun N _ ↦ ?_
      have hP_s : Pk.real {N} = nullHistDist (W (d k)) (a (d k)) (n k) N.1 := by
        dsimp only [Pk]
        rw [measureReal_def, nullHistMeasure_def, finsetWeightMeasure_apply_singleton,
          ENNReal.toReal_ofReal (hNull.nonneg N.1)]
      have hQ_s : Qk.real {N} = altHistDist (W (d k)) (a (d k)) (b (d k)) (i₀ k) N.1 := by
        dsimp only [Qk]
        rw [measureReal_def, altHistMeasure_def, finsetWeightMeasure_apply_singleton,
          ENNReal.toReal_ofReal
            ((isProbDist_altHistDist (hW (d k)).isDiscreteMarkovKernel
              (a (d k)) (b (d k)) (i₀ k)).nonneg N.1)]
      rw [hP_s, hQ_s, altHistDist_eq_canonicalLR_mul_nullHistDist
        (hpos (d k)) (a (d k)) (b (d k)) (i₀ k) N.1, max_comm]
      have hfactor : canonicalLR (W (d k)) (a (d k)) (b (d k)) N.1 *
            nullHistDist (W (d k)) (a (d k)) (n k) N.1 -
            nullHistDist (W (d k)) (a (d k)) (n k) N.1 =
          nullHistDist (W (d k)) (a (d k)) (n k) N.1 *
            canonicalCenteredLR (W (d k)) (a (d k)) (b (d k)) N.1 := by
        rw [canonicalCenteredLR_def]; ring
      rw [hfactor, ← mul_zero (nullHistDist (W (d k)) (a (d k)) (n k) N.1),
        mul_max_of_nonneg _ _ (hNull.nonneg N.1)]
      simp
    exact heq_sum.trans_le htv
  have hdelta_zero : Tendsto (fun k ↦
      oneSidedPrivacyCurve (nullHistDist (W (d k)) (a (d k)) (n k))
        (altHistDist (W (d k)) (a (d k)) (b (d k)) (i₀ k)) ε) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hdelta_le_mu k).1) (fun k ↦ (hdelta_le_mu k).2) hmu_zero
  have hgdp_zero : Tendsto (fun k ↦
      gdpPrivacyCurve (canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k))) ε)
      atTop (𝓝 0) := by
    rcases eq_or_lt_of_le hε with rfl | hε_pos
    · have hcont : Continuous (fun μ : ℝ ↦ gdpPrivacyCurve μ 0) := by
        have hfun : (fun μ : ℝ ↦ gdpPrivacyCurve μ 0) =
            fun μ : ℝ ↦ cdf (gaussianReal 0 1) (μ / 2) - cdf (gaussianReal 0 1) (-μ / 2) := by
          ext μ
          simp [gdpPrivacyCurve_def, stdNormalCdf_def]
          ring_nf
        rw [hfun]
        have hc : Continuous (cdf (gaussianReal 0 1)) :=
          (ProbabilityTheory.lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
        exact (hc.comp (continuous_id.div_const 2)).sub (hc.comp (continuous_neg.div_const 2))
      have h0 : gdpPrivacyCurve 0 0 = 0 := by simp [gdpPrivacyCurve_def]
      have ht0 : Tendsto (fun μ : ℝ ↦ gdpPrivacyCurve μ 0) (𝓝 0) (𝓝 0) :=
        by simpa [h0] using hcont.tendsto 0
      exact ht0.comp hmu_zero
    · have hpos_mu : ∀ᶠ k in atTop,
          0 < canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) := by
        filter_upwards [hnI.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
        have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (Fin.pos (i₀ k))
        have hchi_pos : 0 < pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) :=
          pos_of_mul_pos_right hk hn_pos.le
        rw [canonicalGaussianScale_def]
        exact Real.sqrt_pos.mpr (div_pos hchi_pos hn_pos)
      have hinv_top : Tendsto (fun k ↦
          (canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)))⁻¹) atTop atTop :=
        tendsto_inv_nhdsGT_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmu_zero hpos_mu)
      have hdiv_bot : Tendsto (fun k ↦
          -ε / canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k))) atTop atBot := by
        simp_rw [div_eq_mul_inv]
        exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hε_pos) hinv_top
      have hbot1 : Tendsto (fun k ↦
          -ε / canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) +
            canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) / 2) atTop atBot :=
        Filter.Tendsto.atBot_add hdiv_bot (by simpa using hmu_zero.div_const 2)
      have hbot2 : Tendsto (fun k ↦
          -ε / canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) -
            canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) / 2) atTop atBot := by
        simp_rw [sub_eq_add_neg]
        exact Filter.Tendsto.atBot_add hdiv_bot (by simpa using (hmu_zero.div_const 2).neg)
      have ht1 : Tendsto (fun k ↦ stdNormalCdf
          (-ε / canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) +
            canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) / 2)) atTop (𝓝 0) :=
        (tendsto_cdf_atBot (gaussianReal 0 1)).comp hbot1
      have ht2 : Tendsto (fun k ↦ stdNormalCdf
          (-ε / canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) -
            canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)) / 2)) atTop (𝓝 0) :=
        (tendsto_cdf_atBot (gaussianReal 0 1)).comp hbot2
      simpa [gdpPrivacyCurve_def] using ht1.sub (ht2.const_mul (Real.exp ε))
  simpa using (hdelta_zero.sub hgdp_zero).abs

end PartThreeLANAndGDP

end Papers.arxiv_2603_18080
