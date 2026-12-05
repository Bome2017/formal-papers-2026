module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Guo Lu, Li Song,
   Feng Yang, Meixia Tao, Wenjun Zhang, "Joint Source-Channel-Generation Coding: From
   Distortion-oriented Reconstruction to Semantic-consistent Generation", arXiv:2601.12808 (v1),
   https://arxiv.org/abs/2601.12808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2601_12808.ManifoldCovering
public import Papers.arxiv_2601_12808.SystemModel
public import Papers.arxiv_2601_12808.VariationalTraining

/-!
# Theoretical Lower Bound on Maximum Semantic Inconsistency in JSCGC

Formalizes Definitions 1–3, Theorem 1, Corollary 1, and Remark 2 of Section III.C of Wu et al.,
*Joint Source-Channel-Generation Coding: From Distortion-oriented Reconstruction to
Semantic-consistent Generation* (`arXiv:2601.12808v1`), building on Assumption 1 and Lemma 1 in
`Papers.arxiv_2601_12808.ManifoldCovering`, unconditionally under standard Lean axioms:

1. **Definitions 1–3** (Eqs. 16–17): `semanticErrorProb`, `semanticSuccessProb`,
   `zeroErrorRadii` / `minSemanticInconsistency`, `vanishingErrorRadii` /
   `seqMinSemanticInconsistency`, `semanticInconsistencyBound`, and
   `sharpSemanticInconsistencyBound`.
2. **Theorem 1 and Eq. (18) repair** (`\label{thm:min_info_bound}`, `\label{delta_bound}`,
   Eqs. 18–22): discrete Fano derivation (Eqs. 19–22), measure-theoretic converse via
   `binaryKL_measureReal_le_klDiv` + Markov DPI (single-scheme, sequence $P_{e,n} \to 0$, and
   direct specializations to any `AhlforsDataManifold` with `M.uniformMeasure` and
   `M.ballMassConst`), establishing $\delta^* \ge C^{1/d} 2^{-I/d} > C^{1/d} 2^{-(I + 1)/d}$, plus
   an explicit $[0, 1] \times \{0\} \subseteq \mathbb{R}^2$ counterexample refuting literal
   Eq. (18) equality while attaining $\delta^* = 1 / 4$.
3. **Corollary 1 and Remark 2** (`\label{cor:optimality}`, `\label{change}`): strict monotonicity,
   dimension scaling, `IsJSCGCOptimal` minimization, variational upper bounds, and an
   intended-domain witness on `coordUnitCubeManifold` in $\mathbb{R}^4$ ($d = 2$).

## Source correspondence

- `JSCGC-arxiv.tex`, lines 215–232 (Definitions 1–3, Eqs. 16–17): `semanticErrorProb`,
  `semanticSuccessProb`, `zeroErrorRadii`, `minSemanticInconsistency`, `vanishingErrorRadii`,
  `seqMinSemanticInconsistency`, `semanticInconsistencyBound`, `sharpSemanticInconsistencyBound`.
- Lines 238–265 (`\label{thm:min_info_bound}`, `\label{delta_bound}`, Theorem 1, Eqs. 18–22):
  `fano_inequality_bits`, `one_sub_mutualInfoBits_add_one_div_logb_le_error`,
  `one_sub_mutualInfoBits_add_one_div_logb_le_semanticErrorProb`,
  `ball_count_le_two_rpow_mutualInfo_add_one_iff`,
  `semanticInconsistencyBound_le_iff_kolmogorovBallCount_le`,
  `semanticErrorProb_binaryKL_lower_bound`,
  `sharpSemanticInconsistencyBound_le_minSemanticInconsistency`,
  `semanticInconsistencyBound_lt_minSemanticInconsistency`,
  `sharpSemanticInconsistencyBound_le_seqMinSemanticInconsistency`,
  `semanticInconsistencyBound_lt_seqMinSemanticInconsistency`,
  `sharpSemanticInconsistencyBound_le_minSemanticInconsistency_of_ahlfors`,
  `semanticInconsistencyBound_lt_minSemanticInconsistency_of_ahlfors`,
  `sharpSemanticInconsistencyBound_le_seqMinSemanticInconsistency_of_ahlfors`,
  `semanticInconsistencyBound_lt_seqMinSemanticInconsistency_of_ahlfors`,
  `not_minSemanticInconsistency_eq_semanticInconsistencyBound_unitInterval`.
- Lines 266–274 (`\label{cor:optimality}`, `\label{change}`, Corollary 1, Remark 2):
  `strictAnti_semanticInconsistencyBound`, `strictAnti_sharpSemanticInconsistencyBound`,
  `semanticInconsistencyBound_add_mul_dim`, `sharpSemanticInconsistencyBound_add_mul_dim`,
  `isJSCGCOptimal_minimizes_semanticInconsistencyBound`,
  `isJSCGCOptimal_minimizes_sharpSemanticInconsistencyBound`,
  `semanticInconsistencyBound_le_of_variational_bound`,
  `sharpSemanticInconsistencyBound_le_of_variational_bound`,
  `exists_intended_domain_jscgc_semantic_bound_witness`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2601_12808

/-! ### 1. Definitions 1–3: Genuine semantic error probability and $\delta^*$ -/

section SemanticInconsistencyDefs

variable {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]

/-- **Semantic inconsistency error probability** (Definition 1, Eq. 16):
$P_e(\epsilon) = P(\hat{\mathbf{x}} \notin \mathcal{B}(\mathbf{x}, \epsilon))$. -/
def semanticErrorProb (X XHat : Ω → E) (P : Measure Ω) (ε : ℝ) : ℝ :=
  P.real {ω | XHat ω ∉ Metric.ball (X ω) ε}

/-- Definitional unfolding of `semanticErrorProb`. -/
lemma semanticErrorProb_def (X XHat : Ω → E) (P : Measure Ω) (ε : ℝ) :
    semanticErrorProb X XHat P ε = P.real {ω | XHat ω ∉ Metric.ball (X ω) ε} := by rfl

/-- **Semantic consistency success probability** (Definition 2):
$P(\hat{\mathbf{x}} \in \mathcal{B}(\mathbf{x}, \delta))$. -/
def semanticSuccessProb (X XHat : Ω → E) (P : Measure Ω) (δ : ℝ) : ℝ :=
  P.real {ω | XHat ω ∈ Metric.ball (X ω) δ}

/-- Definitional unfolding of `semanticSuccessProb`. -/
lemma semanticSuccessProb_def (X XHat : Ω → E) (P : Measure Ω) (δ : ℝ) :
    semanticSuccessProb X XHat P δ = P.real {ω | XHat ω ∈ Metric.ball (X ω) δ} := by rfl

/-- `semanticErrorProb` lies in $[0, 1]$ under any probability measure. -/
theorem semanticErrorProb_mem_Icc (X XHat : Ω → E) (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℝ) :
    semanticErrorProb X XHat P ε ∈ Set.Icc 0 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

/-- Increasing the semantic radius cannot increase `semanticErrorProb`. -/
theorem semanticErrorProb_anti (X XHat : Ω → E) (P : Measure Ω) [IsFiniteMeasure P]
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    semanticErrorProb X XHat P δ₂ ≤ semanticErrorProb X XHat P δ₁ := by
  rw [semanticErrorProb_def, semanticErrorProb_def]
  exact measureReal_mono fun ω hω hmem ↦ hω (Metric.ball_subset_ball hδ hmem)

/-- `semanticSuccessProb` equals $1 - P_e(\delta)$ when the ball event is measurable. -/
theorem semanticSuccessProb_eq_one_sub_semanticErrorProb (X XHat : Ω → E) (P : Measure Ω)
    [IsProbabilityMeasure P] (δ : ℝ)
    (hmeas : MeasurableSet {ω | XHat ω ∈ Metric.ball (X ω) δ}) :
    semanticSuccessProb X XHat P δ = 1 - semanticErrorProb X XHat P δ := by
  rw [semanticSuccessProb_def, semanticErrorProb_def]
  have hcompl : {ω | XHat ω ∉ Metric.ball (X ω) δ} = {ω | XHat ω ∈ Metric.ball (X ω) δ}ᶜ := rfl
  rw [hcompl, measureReal_compl hmeas, probReal_univ]; ring

/-- **Zero-error semantic inconsistency radii** (Definition 3, single-scheme form):
$\{r > 0 \mid P(\hat{\mathbf{x}} \notin \mathcal{B}(\mathbf{x}, r)) = 0\}$. -/
def zeroErrorRadii (X XHat : Ω → E) (P : Measure Ω) : Set ℝ :=
  {r : ℝ | 0 < r ∧ semanticErrorProb X XHat P r = 0}

/-- Membership characterization for `zeroErrorRadii`. -/
@[simp, grind =]
theorem mem_zeroErrorRadii_iff (X XHat : Ω → E) (P : Measure Ω) (r : ℝ) :
    r ∈ zeroErrorRadii X XHat P ↔ 0 < r ∧ semanticErrorProb X XHat P r = 0 := by rfl

/-- **Minimum semantic inconsistency $\delta^*$** (Definition 3, Eq. 17, single-scheme form). -/
def minSemanticInconsistency (X XHat : Ω → E) (P : Measure Ω) : ℝ :=
  sInf (zeroErrorRadii X XHat P)

/-- Definitional unfolding of `minSemanticInconsistency`. -/
lemma minSemanticInconsistency_def (X XHat : Ω → E) (P : Measure Ω) :
    minSemanticInconsistency X XHat P = sInf (zeroErrorRadii X XHat P) := by rfl

/-- **Vanishing-error semantic inconsistency radii** (Definition 3, sequence form):
$\{r > 0 \mid P_{e,n}(r) \to 0\}$. -/
def vanishingErrorRadii (X XHat : ℕ → Ω → E) (P : ℕ → Measure Ω) : Set ℝ :=
  {r : ℝ | 0 < r ∧
    Tendsto (fun n ↦ semanticErrorProb (X n) (XHat n) (P n) r) atTop (nhds 0)}

/-- Membership characterization for `vanishingErrorRadii`. -/
@[simp, grind =]
theorem mem_vanishingErrorRadii_iff (X XHat : ℕ → Ω → E) (P : ℕ → Measure Ω) (r : ℝ) :
    r ∈ vanishingErrorRadii X XHat P ↔
      0 < r ∧ Tendsto (fun n ↦ semanticErrorProb (X n) (XHat n) (P n) r) atTop (nhds 0) := by rfl

/-- **Sequence minimum semantic inconsistency $\delta^*$** (Definition 3, Eq. 17, $P_e \to 0$). -/
def seqMinSemanticInconsistency (X XHat : ℕ → Ω → E) (P : ℕ → Measure Ω) : ℝ :=
  sInf (vanishingErrorRadii X XHat P)

/-- Definitional unfolding of `seqMinSemanticInconsistency`. -/
lemma seqMinSemanticInconsistency_def (X XHat : ℕ → Ω → E) (P : ℕ → Measure Ω) :
    seqMinSemanticInconsistency X XHat P = sInf (vanishingErrorRadii X XHat P) := by rfl

/-- Paper's **relaxed bound** $C^{1/d} 2^{-(I + 1)/d}$ (`\label{thm:min_info_bound}`, Eq. 18). -/
def semanticInconsistencyBound (C d I : ℝ) : ℝ :=
  C ^ (1 / d) * (2 : ℝ) ^ (-(I + 1) / d)

/-- Definitional unfolding of `semanticInconsistencyBound`. -/
lemma semanticInconsistencyBound_def (C d I : ℝ) :
    semanticInconsistencyBound C d I = C ^ (1 / d) * (2 : ℝ) ^ (-(I + 1) / d) := by rfl

/-- Positivity of `semanticInconsistencyBound` for $C > 0$. -/
theorem semanticInconsistencyBound_pos {C : ℝ} (hC : 0 < C) (d I : ℝ) :
    0 < semanticInconsistencyBound C d I :=
  mul_pos (rpow_pos_of_pos hC (1 / d)) (rpow_pos_of_pos two_pos (-(I + 1) / d))

/-- **Sharp lower bound** $C^{1/d} 2^{-I/d}$, removing the spurious $+1$ bit from Eq. (18). -/
def sharpSemanticInconsistencyBound (C d I : ℝ) : ℝ :=
  C ^ (1 / d) * (2 : ℝ) ^ (-I / d)

/-- Definitional unfolding of `sharpSemanticInconsistencyBound`. -/
lemma sharpSemanticInconsistencyBound_def (C d I : ℝ) :
    sharpSemanticInconsistencyBound C d I = C ^ (1 / d) * (2 : ℝ) ^ (-I / d) := by rfl

/-- Positivity of `sharpSemanticInconsistencyBound` for $C > 0$. -/
theorem sharpSemanticInconsistencyBound_pos {C : ℝ} (hC : 0 < C) (d I : ℝ) :
    0 < sharpSemanticInconsistencyBound C d I :=
  mul_pos (rpow_pos_of_pos hC (1 / d)) (rpow_pos_of_pos two_pos (-I / d))

/-- For all $C > 0$, $d > 0$, and $I \in \mathbb{R}$,
`semanticInconsistencyBound C d I < sharpSemanticInconsistencyBound C d I`. -/
theorem semanticInconsistencyBound_lt_sharpSemanticInconsistencyBound {C d : ℝ}
    (hC : 0 < C) (hd : 0 < d) (I : ℝ) :
    semanticInconsistencyBound C d I < sharpSemanticInconsistencyBound C d I := by
  rw [semanticInconsistencyBound_def, sharpSemanticInconsistencyBound_def]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (div_lt_div_of_pos_right (by linarith) hd))
    (rpow_pos_of_pos hC (1 / d))

end SemanticInconsistencyDefs

/-! ### 2. Theorem 1: Discrete Fano derivation, measure-theoretic converse, and Eq. (18) repair -/

section TheoremOneDiscrete

variable {Ω α β : Type*} [MeasurableSpace Ω]
  [Fintype α] [Finite β]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

/-- **Base-2 Fano classification inequality** (Theorem 1, Eq. 19). -/
theorem fano_inequality_bits (hcard : 2 ≤ Fintype.card α) {U : Ω → α} {YHat : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hYHat : AEMeasurable YHat P) {gHat : β → α} (hg : Measurable gHat) :
    shannonEntropyBits U P - mutualInfoBits U YHat P ≤
      Real.binEntropy (P.real {ω | gHat (YHat ω) ≠ U ω}) / Real.log 2 +
        P.real {ω | gHat (YHat ω) ≠ U ω} * Real.logb 2 ((Fintype.card α : ℝ) - 1) := by
  let _ : Fintype β := Fintype.ofFinite β
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiff : shannonEntropyBits U P - mutualInfoBits U YHat P = condEntropyBits U YHat P := by
    linarith [mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits hU hYHat]
  rw [hdiff, condEntropyBits_def, Real.logb, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right
    (condEntropyRVReal_le_binEntropy_add_mul_log hcard hU hYHat hg) hlog2.le

/-- **Relaxed Fano error lower bound** (Theorem 1, Eq. 20). -/
theorem one_sub_mutualInfoBits_add_one_div_logb_le_error (hcard : 2 ≤ Fintype.card α)
    {U : Ω → α} {YHat : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hYHat : AEMeasurable YHat P)
    (hunif : ∀ u : α, (P.map U) {u} = (Fintype.card α : ℝ≥0∞)⁻¹)
    {gHat : β → α} (hg : Measurable gHat) :
    1 - (mutualInfoBits U YHat P + 1) / Real.logb 2 (Fintype.card α) ≤
      P.real {ω | gHat (YHat ω) ≠ U ω} := by
  let _ : Fintype β := Fintype.ofFinite β
  set Pe := P.real {ω | gHat (YHat ω) ≠ U ω}
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK2 : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hcard
  have hlogK_pos : 0 < Real.logb 2 (Fintype.card α) :=
    Real.logb_pos (by norm_num) (by linarith)
  have hfano := fano_inequality_bits hcard hU hYHat hg
  rw [shannonEntropyBits_eq_logb_card hU hunif] at hfano
  have hbin_le : Real.binEntropy Pe / Real.log 2 ≤ 1 :=
    (div_le_one hlog2).mpr (Real.binEntropy_le_log_two (p := Pe))
  have hlog_mono : Real.logb 2 ((Fintype.card α : ℝ) - 1) ≤ Real.logb 2 (Fintype.card α) := by
    rw [Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) hlog2.le
  have hPe_mul := mul_le_mul_of_nonneg_left hlog_mono (measureReal_nonneg (μ := P)
    (s := {ω | gHat (YHat ω) ≠ U ω}))
  rw [sub_le_comm, le_div_iff₀ hlogK_pos]; linarith

/-- **Geometric Fano lower bound on `semanticErrorProb`** (Eq. 20 on disjoint semantic balls). -/
theorem one_sub_mutualInfoBits_add_one_div_logb_le_semanticErrorProb {m : ℕ}
    (hcard : 2 ≤ Fintype.card α) {c : α → EuclideanSpace ℝ (Fin m)} {δ : ℝ}
    (hdisj : Pairwise fun u₁ u₂ ↦ Disjoint (Metric.ball (c u₁) δ) (Metric.ball (c u₂) δ))
    {U : Ω → α} {YHat : Ω → β} {XHat : Ω → EuclideanSpace ℝ (Fin m)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hYHat : AEMeasurable YHat P)
    (hunif : ∀ u : α, (P.map U) {u} = (Fintype.card α : ℝ≥0∞)⁻¹)
    {gHat : β → α} (hg : Measurable gHat)
    (hgen : ∀ ω, XHat ω ∈ Metric.ball (c (gHat (YHat ω))) δ) :
    1 - (mutualInfoBits U YHat P + 1) / Real.logb 2 (Fintype.card α) ≤
      semanticErrorProb (c ∘ U) XHat P δ := by
  refine (one_sub_mutualInfoBits_add_one_div_logb_le_error hcard hU hYHat hunif hg).trans ?_
  rw [semanticErrorProb_def]
  exact measureReal_mono fun ω hne hmem ↦ Set.disjoint_left.mp (hdisj hne) (hgen ω) hmem

/-- **Ball-count equivalence for the relaxed Fano bound** (Eqs. 20–21). -/
theorem ball_count_le_two_rpow_mutualInfo_add_one_iff {K I : ℝ} (hK : 1 < K) :
    1 - (I + 1) / Real.logb 2 K ≤ 0 ↔ K ≤ (2 : ℝ) ^ (I + 1) := by
  rw [sub_nonpos, le_div_iff₀ (Real.logb_pos (by norm_num) hK), one_mul,
    ← Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2),
    Real.rpow_logb two_pos (by norm_num) (zero_lt_one.trans hK)]

/-- **Radius equivalence for the sharp bound**:
$C^{1/d} 2^{-I/d} \le \delta \iff C \delta^{-d} \le 2^I$. -/
theorem sharpSemanticInconsistencyBound_le_iff_kolmogorovBallCount_le {C d I δ : ℝ}
    (hC : 0 < C) (hd : 0 < d) (hδ : 0 < δ) :
    sharpSemanticInconsistencyBound C d I ≤ δ ↔
      kolmogorovBallCount C d δ ≤ (2 : ℝ) ^ I := by
  have hpow : (sharpSemanticInconsistencyBound C d I) ^ d = C * (2 : ℝ) ^ (-I) := by
    rw [sharpSemanticInconsistencyBound_def,
      mul_rpow (rpow_nonneg hC.le _) (rpow_nonneg two_pos.le _),
      ← rpow_mul hC.le, ← rpow_mul two_pos.le, one_div_mul_cancel hd.ne',
      div_mul_cancel₀ _ hd.ne', rpow_one]
  rw [← rpow_le_rpow_iff (sharpSemanticInconsistencyBound_pos hC d I).le hδ.le hd, hpow,
    kolmogorovBallCount_def, rpow_neg hδ.le, rpow_neg two_pos.le, ← div_eq_mul_inv,
    ← div_eq_mul_inv, div_le_iff₀ (rpow_pos_of_pos two_pos I), mul_comm,
    ← div_le_iff₀ (rpow_pos_of_pos hδ d)]

/-- **Radius equivalence for the relaxed bound** (`\label{delta_bound}`, Eqs. 21–22):
$C^{1/d} 2^{-(I + 1)/d} \le \delta \iff C \delta^{-d} \le 2^{I + 1}$. -/
theorem semanticInconsistencyBound_le_iff_kolmogorovBallCount_le {C d I δ : ℝ}
    (hC : 0 < C) (hd : 0 < d) (hδ : 0 < δ) :
    semanticInconsistencyBound C d I ≤ δ ↔
      kolmogorovBallCount C d δ ≤ (2 : ℝ) ^ (I + 1) := by
  simpa only [semanticInconsistencyBound_def, sharpSemanticInconsistencyBound_def] using
    sharpSemanticInconsistencyBound_le_iff_kolmogorovBallCount_le (I := I + 1) hC hd hδ

end TheoremOneDiscrete

section TheoremOneMeasureTheoretic

private lemma measurableSet_ballEvent {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (r : ℝ) :
    MeasurableSet {p : E × E | p.2 ∈ Metric.ball p.1 r} :=
  (isOpen_Iio.preimage (continuous_dist.comp (continuous_snd.prodMk continuous_fst))).measurableSet

private lemma isProb_map {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → E} (hf : AEMeasurable f P) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by simp [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]⟩

private lemma prod_measureReal_ballEvent_le {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X XHat : Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hXHat : Measurable XHat)
    {C d r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hball : ∀ xHat : E, (P.map X).real (Metric.ball xHat r) ≤ C⁻¹ * r ^ d) :
    ((P.map X).prod (P.map XHat)).real {p : E × E | p.2 ∈ Metric.ball p.1 r} ≤ C⁻¹ * r ^ d := by
  have _ : IsProbabilityMeasure (P.map X) := isProb_map hX.aemeasurable
  have _ : IsProbabilityMeasure (P.map XHat) := isProb_map hXHat.aemeasurable
  have hpos : 0 ≤ C⁻¹ * r ^ d := mul_nonneg (inv_nonneg.mpr hC.le) (rpow_nonneg hr.le d)
  have hprod_le : ((P.map X).prod (P.map XHat)) {p : E × E | p.2 ∈ Metric.ball p.1 r} ≤
      ENNReal.ofReal (C⁻¹ * r ^ d) := by
    rw [Measure.prod_apply_symm (measurableSet_ballEvent r)]
    have hpt : ∀ y : E,
        (P.map X) ((fun x ↦ (x, y)) ⁻¹' {p : E × E | p.2 ∈ Metric.ball p.1 r}) ≤
          ENNReal.ofReal (C⁻¹ * r ^ d) := fun y ↦ by
      have hset : (fun x ↦ (x, y)) ⁻¹' {p : E × E | p.2 ∈ Metric.ball p.1 r} =
          Metric.ball y r := by ext x; simp [Metric.mem_ball, dist_comm]
      rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top (P.map X) _)]
      exact ENNReal.ofReal_le_ofReal (hball y)
    calc ∫⁻ y, (P.map X) ((fun x ↦ (x, y)) ⁻¹' {p : E × E | p.2 ∈ Metric.ball p.1 r})
            ∂(P.map XHat)
        ≤ ∫⁻ _y, ENNReal.ofReal (C⁻¹ * r ^ d) ∂(P.map XHat) := lintegral_mono hpt
      _ = ENNReal.ofReal (C⁻¹ * r ^ d) := by rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le).trans_eq (ENNReal.toReal_ofReal hpos)

private lemma klDiv_map_prod_le_mutualInfoRV {Ω β E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {X : Ω → E} {YHat : Ω → β} {XHat : Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hYHat : AEMeasurable YHat P) (hXHat : Measurable XHat)
    (hmarkov : condMutualInfoRV X XHat YHat P = 0) :
    klDiv (P.map fun ω ↦ (X ω, XHat ω)) ((P.map X).prod (P.map XHat)) ≤ mutualInfoRV X YHat P := by
  have hfst : (P.map fun ω ↦ (X ω, XHat ω)).fst = P.map X := by
    rw [Measure.fst, Measure.map_map measurable_fst (hX.prodMk hXHat)]; rfl
  have hsnd : (P.map fun ω ↦ (X ω, XHat ω)).snd = P.map XHat := by
    rw [Measure.snd, Measure.map_map measurable_snd (hX.prodMk hXHat)]; rfl
  rw [← hfst, ← hsnd, ← mutualInfo_def, ← mutualInfoRV_def]
  exact mutualInfoRV_generated_le_received_of_condMutualInfoRV_eq_zero
    hX.aemeasurable hYHat hXHat.aemeasurable hmarkov

private lemma neg_log_le_iff_sharpBound_le {C d I r : ℝ} (hC : 0 < C) (hd : 0 < d) (hr : 0 < r)
    (hlog : -Real.log (C⁻¹ * r ^ d) ≤ I * Real.log 2) :
    sharpSemanticInconsistencyBound C d I ≤ r := by
  have hinv : (C⁻¹ * r ^ d)⁻¹ = kolmogorovBallCount C d r := by
    rw [mul_inv, inv_inv, kolmogorovBallCount_def, rpow_neg hr.le]
  have hK_le : kolmogorovBallCount C d r ≤ (2 : ℝ) ^ I := by
    rw [← Real.log_le_log_iff (kolmogorovBallCount_pos hC hr d) (rpow_pos_of_pos two_pos I),
      Real.log_rpow two_pos, ← hinv, Real.log_inv]
    exact hlog
  exact (sharpSemanticInconsistencyBound_le_iff_kolmogorovBallCount_le hC hd hr).mpr hK_le

section ConverseTheorems

variable {Ω β E : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
  [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [StandardBorelSpace E] [Nonempty E]

/-- **Binary-KL converse lower bound on semantic error probability** (Theorem 1, general
measure-theoretic form): along any stochastic Markov chain $\mathbf{X} \to \hat{\mathbf{Y}} \to
\hat{\mathbf{X}}$ satisfying the ball-mass bound $C^{-1} r^d < 1$,
$(1 - P_e(r))(-\log(C^{-1} r^d)) - h_{\mathrm{bin}}(P_e(r)) \le I_2(\mathbf{X}; \hat{\mathbf{Y}})
\log 2$. -/
theorem semanticErrorProb_binaryKL_lower_bound
    {X : Ω → E} {YHat : Ω → β} {XHat : Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hYHat : AEMeasurable YHat P) (hXHat : Measurable XHat)
    (hmarkov : condMutualInfoRV X XHat YHat P = 0) (hfin : mutualInfoRV X YHat P ≠ ⊤)
    {C d r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hball : ∀ xHat : E, (P.map X).real (Metric.ball xHat r) ≤ C⁻¹ * r ^ d)
    (hsmall : C⁻¹ * r ^ d < 1) :
    (1 - semanticErrorProb X XHat P r) * (-Real.log (C⁻¹ * r ^ d)) -
        Real.binEntropy (semanticErrorProb X XHat P r) ≤
      mutualInfoBits X YHat P * Real.log 2 := by
  let ρ : Measure (E × E) := P.map fun ω ↦ (X ω, XHat ω)
  let σ : Measure (E × E) := (P.map X).prod (P.map XHat)
  have _ : IsProbabilityMeasure (P.map X) := isProb_map hX.aemeasurable
  have _ : IsProbabilityMeasure (P.map XHat) := isProb_map hXHat.aemeasurable
  have _ : IsProbabilityMeasure ρ := isProb_map (hX.prodMk hXHat).aemeasurable
  have hEr : MeasurableSet {p : E × E | p.2 ∈ Metric.ball p.1 r} := measurableSet_ballEvent r
  have hdpi : klDiv ρ σ ≤ mutualInfoRV X YHat P :=
    klDiv_map_prod_le_mutualInfoRV hX hYHat hXHat hmarkov
  have hbkl_le : binaryKL ⟨ρ.real {p : E × E | p.2 ∈ Metric.ball p.1 r}, by simp⟩
      ⟨σ.real {p : E × E | p.2 ∈ Metric.ball p.1 r}, by simp⟩ ≤ mutualInfoRV X YHat P :=
    (binaryKL_measureReal_le_klDiv ρ σ hEr).trans hdpi
  have hbkl_fin := ne_top_of_le_ne_top hfin hbkl_le
  have hρ_eq : ρ.real {p : E × E | p.2 ∈ Metric.ball p.1 r} = 1 - semanticErrorProb X XHat P r := by
    rw [← semanticSuccessProb_eq_one_sub_semanticErrorProb X XHat P r
        (hEr.preimage (hX.prodMk hXHat)),
      semanticSuccessProb_def, Measure.real, Measure.real,
      Measure.map_apply (hX.prodMk hXHat) hEr]; rfl
  have hσ_le : σ.real {p : E × E | p.2 ∈ Metric.ball p.1 r} ≤ C⁻¹ * r ^ d :=
    prod_measureReal_ballEvent_le hX hXHat hC hr hball
  set Pe := semanticErrorProb X XHat P r
  have hPe_mem : Pe ∈ Set.Icc 0 1 := semanticErrorProb_mem_Icc X XHat P r
  rw [mutualInfoBits_def, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  by_cases hPe1 : Pe = 1
  · rw [hPe1, sub_self, zero_mul, Real.binEntropy_one, sub_zero]; exact ENNReal.toReal_nonneg
  have h1Pe_pos : 0 < 1 - Pe := sub_pos.mpr (lt_of_le_of_ne hPe_mem.2 hPe1)
  set q : ℝ := σ.real {p : E × E | p.2 ∈ Metric.ball p.1 r}
  have hq_lt1 : q < 1 := hσ_le.trans_lt hsmall
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq_unit : (⟨q, by simp [q]⟩ : unitInterval) = 0 :=
      Subtype.ext (le_antisymm (not_lt.mp hq0) measureReal_nonneg)
    have hp_ne0 : (⟨ρ.real {p : E × E | p.2 ∈ Metric.ball p.1 r}, by simp⟩ : unitInterval) ≠ 0 := by
      intro h0
      have hv : ρ.real {p : E × E | p.2 ∈ Metric.ball p.1 r} = 0 := congrArg Subtype.val h0
      linarith
    rw [hq_unit, binaryKL_zero_right, ite_eq_right_iff.mpr fun h ↦ absurd h hp_ne0] at hbkl_fin
    exact hbkl_fin rfl
  have hbkl_eq := binaryKL_of_pos_of_lt_one
    ⟨ρ.real {p : E × E | p.2 ∈ Metric.ball p.1 r}, by simp⟩ (q := ⟨q, by simp [q]⟩) hq_pos hq_lt1
  have hterm1 : (1 - Pe) * Real.log ((1 - Pe) / q) =
      (1 - Pe) * Real.log (1 - Pe) + (1 - Pe) * (-Real.log q) := by
    rw [Real.log_div h1Pe_pos.ne' hq_pos.ne']; ring
  have hterm2 : Pe * Real.log (Pe / (1 - q)) = Pe * Real.log Pe + Pe * (-Real.log (1 - q)) := by
    by_cases hPe0 : Pe = 0
    · simp [hPe0]
    · rw [Real.log_div hPe0 (sub_pos.mpr hq_lt1).ne']; ring
  have hbin : Real.binEntropy Pe = -(Pe * Real.log Pe) - (1 - Pe) * Real.log (1 - Pe) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]; ring
  have h2_nn : 0 ≤ Pe * (-Real.log (1 - q)) :=
    mul_nonneg hPe_mem.1 (neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr hq_lt1).le (by linarith)))
  have h1_le : (1 - Pe) * (-Real.log (C⁻¹ * r ^ d)) ≤ (1 - Pe) * (-Real.log q) :=
    mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log hq_pos hσ_le)) h1Pe_pos.le
  have htoReal : (1 - Pe) * (-Real.log (C⁻¹ * r ^ d)) - Real.binEntropy Pe ≤
      (binaryKL ⟨ρ.real {p : E × E | p.2 ∈ Metric.ball p.1 r}, by simp⟩
        ⟨q, by simp [q]⟩).toReal := by
    rw [hbkl_eq]; simp only [hρ_eq]
    refine le_trans ?_ (le_max_left _ 0)
    rw [show 1 - (1 - Pe) = Pe by ring, hterm1, hterm2, hbin]; linarith
  exact htoReal.trans (ENNReal.toReal_mono hfin hbkl_le)

/-- **Sharp Theorem 1 (single-scheme zero-error converse)** (`\label{thm:min_info_bound}`,
Eq. 18): $C^{1/d} 2^{-I_2(\mathbf{X}; \hat{\mathbf{Y}})/d} \le \delta^*$. -/
theorem sharpSemanticInconsistencyBound_le_minSemanticInconsistency
    {X : Ω → E} {YHat : Ω → β} {XHat : Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hYHat : AEMeasurable YHat P) (hXHat : Measurable XHat)
    (hmarkov : condMutualInfoRV X XHat YHat P = 0) (hfin : mutualInfoRV X YHat P ≠ ⊤)
    {C d : ℝ} (hC : 0 < C) (hd : 0 < d)
    (hball : ∀ (xHat : E) (r : ℝ), 0 < r → (P.map X).real (Metric.ball xHat r) ≤ C⁻¹ * r ^ d)
    (hne : (zeroErrorRadii X XHat P).Nonempty) :
    sharpSemanticInconsistencyBound C d (mutualInfoBits X YHat P) ≤
      minSemanticInconsistency X XHat P := by
  rw [minSemanticInconsistency_def]
  refine le_csInf hne fun r ⟨hr, hPe0⟩ ↦ ?_
  let ρ : Measure (E × E) := P.map fun ω ↦ (X ω, XHat ω)
  let σ : Measure (E × E) := (P.map X).prod (P.map XHat)
  have _ : IsProbabilityMeasure (P.map X) := isProb_map hX.aemeasurable
  have _ : IsProbabilityMeasure (P.map XHat) := isProb_map hXHat.aemeasurable
  have _ : IsProbabilityMeasure ρ := isProb_map (hX.prodMk hXHat).aemeasurable
  have hEr : MeasurableSet {p : E × E | p.2 ∈ Metric.ball p.1 r} := measurableSet_ballEvent r
  have hdpi : klDiv ρ σ ≤ mutualInfoRV X YHat P :=
    klDiv_map_prod_le_mutualInfoRV hX hYHat hXHat hmarkov
  have hρ_one : ρ.real {p : E × E | p.2 ∈ Metric.ball p.1 r} = 1 := by
    have h1 := semanticSuccessProb_eq_one_sub_semanticErrorProb X XHat P r
      (hEr.preimage (hX.prodMk hXHat))
    rw [hPe0, sub_zero, semanticSuccessProb_def] at h1
    rw [Measure.real, Measure.map_apply (hX.prodMk hXHat) hEr]; exact h1
  obtain ⟨hσ_pos, hneg_log⟩ :=
    measureReal_pos_and_neg_log_le_toReal_klDiv hEr (ne_top_of_le_ne_top hfin hdpi) hρ_one
  have hlog_le : -Real.log (C⁻¹ * r ^ d) ≤ mutualInfoBits X YHat P * Real.log 2 := by
    calc -Real.log (C⁻¹ * r ^ d)
        ≤ -Real.log (σ.real {p : E × E | p.2 ∈ Metric.ball p.1 r}) :=
          neg_le_neg (Real.log_le_log hσ_pos
            (prod_measureReal_ballEvent_le hX hXHat hC hr (fun xHat ↦ hball xHat r hr)))
      _ ≤ (klDiv ρ σ).toReal := hneg_log
      _ ≤ (mutualInfoRV X YHat P).toReal := ENNReal.toReal_mono hfin hdpi
      _ = mutualInfoBits X YHat P * Real.log 2 := by
          rw [mutualInfoBits_def, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  exact neg_log_le_iff_sharpBound_le hC hd hr hlog_le

/-- **Strict relaxed Theorem 1 (single-scheme zero-error converse)** (`\label{delta_bound}`,
Eq. 22). -/
theorem semanticInconsistencyBound_lt_minSemanticInconsistency
    {X : Ω → E} {YHat : Ω → β} {XHat : Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hYHat : AEMeasurable YHat P) (hXHat : Measurable XHat)
    (hmarkov : condMutualInfoRV X XHat YHat P = 0) (hfin : mutualInfoRV X YHat P ≠ ⊤)
    {C d : ℝ} (hC : 0 < C) (hd : 0 < d)
    (hball : ∀ (xHat : E) (r : ℝ), 0 < r → (P.map X).real (Metric.ball xHat r) ≤ C⁻¹ * r ^ d)
    (hne : (zeroErrorRadii X XHat P).Nonempty) :
    semanticInconsistencyBound C d (mutualInfoBits X YHat P) <
      minSemanticInconsistency X XHat P :=
  (semanticInconsistencyBound_lt_sharpSemanticInconsistencyBound hC hd _).trans_le
    (sharpSemanticInconsistencyBound_le_minSemanticInconsistency hX hYHat hXHat hmarkov hfin
      hC hd hball hne)

/-- **Sharp Theorem 1 (sequence $P_{e,n}(r) \to 0$ converse)** (`\label{thm:min_info_bound}`,
Definition 3, Eq. 17): $C^{1/d} 2^{-I/d} \le \delta^*$. -/
theorem sharpSemanticInconsistencyBound_le_seqMinSemanticInconsistency
    {X XHat : ℕ → Ω → E} {YHat : ℕ → Ω → β} {P : ℕ → Measure Ω}
    [∀ n, IsProbabilityMeasure (P n)]
    (hX : ∀ n, Measurable (X n)) (hYHat : ∀ n, AEMeasurable (YHat n) (P n))
    (hXHat : ∀ n, Measurable (XHat n))
    (hmarkov : ∀ n, condMutualInfoRV (X n) (XHat n) (YHat n) (P n) = 0)
    (hfin : ∀ n, mutualInfoRV (X n) (YHat n) (P n) ≠ ⊤)
    {C d I : ℝ} (hC : 0 < C) (hd : 0 < d)
    (hI : ∀ n, mutualInfoBits (X n) (YHat n) (P n) ≤ I)
    (hball : ∀ (n : ℕ) (xHat : E) (r : ℝ), 0 < r →
      ((P n).map (X n)).real (Metric.ball xHat r) ≤ C⁻¹ * r ^ d)
    (hne : (vanishingErrorRadii X XHat P).Nonempty) :
    sharpSemanticInconsistencyBound C d I ≤ seqMinSemanticInconsistency X XHat P := by
  have hI_nn : 0 ≤ I := (mutualInfoBits_nonneg (X 0) (YHat 0) (P 0)).trans (hI 0)
  rw [seqMinSemanticInconsistency_def]
  refine le_csInf hne fun r ⟨hr, htend⟩ ↦ ?_
  by_cases hsmall : C⁻¹ * r ^ d < 1
  · have hbound : ∀ n : ℕ,
        (1 - semanticErrorProb (X n) (XHat n) (P n) r) * (-Real.log (C⁻¹ * r ^ d)) -
          Real.binEntropy (semanticErrorProb (X n) (XHat n) (P n) r) ≤ I * Real.log 2 := fun n ↦
      (semanticErrorProb_binaryKL_lower_bound (hX n) (hYHat n) (hXHat n) (hmarkov n)
        (hfin n) hC hr (fun xHat ↦ hball n xHat r hr) hsmall).trans
        (mul_le_mul_of_nonneg_right (hI n) (Real.log_pos (by norm_num)).le)
    have hlim : Tendsto (fun n ↦
        (1 - semanticErrorProb (X n) (XHat n) (P n) r) * (-Real.log (C⁻¹ * r ^ d)) -
          Real.binEntropy (semanticErrorProb (X n) (XHat n) (P n) r))
        atTop (nhds (-Real.log (C⁻¹ * r ^ d))) := by
      simpa [Real.binEntropy_zero] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub htend).mul_const (-Real.log (C⁻¹ * r ^ d))).sub
          ((Real.binEntropy_continuous.tendsto 0).comp htend)
    exact neg_log_le_iff_sharpBound_le hC hd hr
      (le_of_tendsto hlim (Filter.Eventually.of_forall hbound))
  · have hK_le1 : kolmogorovBallCount C d r ≤ 1 := by
      rw [kolmogorovBallCount_def, rpow_neg hr.le, show C * (r ^ d)⁻¹ = (C⁻¹ * r ^ d)⁻¹ by
        rw [mul_inv, inv_inv]]
      exact inv_le_one_of_one_le₀ (not_lt.mp hsmall)
    exact (sharpSemanticInconsistencyBound_le_iff_kolmogorovBallCount_le hC hd hr).mpr
      (hK_le1.trans (Real.one_le_rpow (by norm_num) hI_nn))

/-- **Strict relaxed Theorem 1 (sequence $P_{e,n}(r) \to 0$ converse)** (`\label{delta_bound}`,
Eq. 22). -/
theorem semanticInconsistencyBound_lt_seqMinSemanticInconsistency
    {X XHat : ℕ → Ω → E} {YHat : ℕ → Ω → β} {P : ℕ → Measure Ω}
    [∀ n, IsProbabilityMeasure (P n)]
    (hX : ∀ n, Measurable (X n)) (hYHat : ∀ n, AEMeasurable (YHat n) (P n))
    (hXHat : ∀ n, Measurable (XHat n))
    (hmarkov : ∀ n, condMutualInfoRV (X n) (XHat n) (YHat n) (P n) = 0)
    (hfin : ∀ n, mutualInfoRV (X n) (YHat n) (P n) ≠ ⊤)
    {C d I : ℝ} (hC : 0 < C) (hd : 0 < d)
    (hI : ∀ n, mutualInfoBits (X n) (YHat n) (P n) ≤ I)
    (hball : ∀ (n : ℕ) (xHat : E) (r : ℝ), 0 < r →
      ((P n).map (X n)).real (Metric.ball xHat r) ≤ C⁻¹ * r ^ d)
    (hne : (vanishingErrorRadii X XHat P).Nonempty) :
    semanticInconsistencyBound C d I < seqMinSemanticInconsistency X XHat P :=
  (semanticInconsistencyBound_lt_sharpSemanticInconsistencyBound hC hd I).trans_le
    (sharpSemanticInconsistencyBound_le_seqMinSemanticInconsistency hX hYHat hXHat hmarkov hfin
      hC hd hI hball hne)

end ConverseTheorems

section AhlforsTheoremOne

variable {Ω β : Type*} {m d : ℕ} [MeasurableSpace Ω] [MeasurableSpace β]
  (M : AhlforsDataManifold m d)

section SingleScheme

variable {X : Ω → EuclideanSpace ℝ (Fin m)} {YHat : Ω → β} {XHat : Ω → EuclideanSpace ℝ (Fin m)}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Sharp Theorem 1 on an `AhlforsDataManifold` (single-scheme zero-error converse)**
(`\label{thm:min_info_bound}`, Eq. 18): for any source distributed as `M.uniformMeasure`,
the canonical geometric constant `M.ballMassConst` (depending solely on `M`) satisfies
$C_{\mathcal{M}}^{1/d} 2^{-I_2(\mathbf{X}; \hat{\mathbf{Y}})/d} \le \delta^*$. -/
theorem sharpSemanticInconsistencyBound_le_minSemanticInconsistency_of_ahlfors
    (hX : Measurable X) (hYHat : AEMeasurable YHat P) (hXHat : Measurable XHat)
    (hmarkov : condMutualInfoRV X XHat YHat P = 0) (hfin : mutualInfoRV X YHat P ≠ ⊤)
    (hlaw : P.map X = M.uniformMeasure) (hne : (zeroErrorRadii X XHat P).Nonempty) :
    sharpSemanticInconsistencyBound M.ballMassConst (d : ℝ) (mutualInfoBits X YHat P) ≤
      minSemanticInconsistency X XHat P :=
  sharpSemanticInconsistencyBound_le_minSemanticInconsistency hX hYHat hXHat hmarkov hfin
    M.ballMassConst_pos (Nat.cast_pos.mpr M.dim_pos)
    (fun xHat r hr ↦ by rw [hlaw]; exact M.uniformMeasure_ball_le xHat r hr) hne

/-- **Strict relaxed Theorem 1 on an `AhlforsDataManifold` (single-scheme zero-error converse)**
(`\label{delta_bound}`, Eq. 22). -/
theorem semanticInconsistencyBound_lt_minSemanticInconsistency_of_ahlfors
    (hX : Measurable X) (hYHat : AEMeasurable YHat P) (hXHat : Measurable XHat)
    (hmarkov : condMutualInfoRV X XHat YHat P = 0) (hfin : mutualInfoRV X YHat P ≠ ⊤)
    (hlaw : P.map X = M.uniformMeasure) (hne : (zeroErrorRadii X XHat P).Nonempty) :
    semanticInconsistencyBound M.ballMassConst (d : ℝ) (mutualInfoBits X YHat P) <
      minSemanticInconsistency X XHat P :=
  (semanticInconsistencyBound_lt_sharpSemanticInconsistencyBound M.ballMassConst_pos
      (Nat.cast_pos.mpr M.dim_pos) _).trans_le
    (sharpSemanticInconsistencyBound_le_minSemanticInconsistency_of_ahlfors M hX hYHat hXHat
      hmarkov hfin hlaw hne)

end SingleScheme

section SequenceScheme

variable {X XHat : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {YHat : ℕ → Ω → β} {P : ℕ → Measure Ω}
  [∀ n, IsProbabilityMeasure (P n)]

/-- **Sharp Theorem 1 on an `AhlforsDataManifold` (sequence $P_{e,n}(r) \to 0$ converse)**
(`\label{thm:min_info_bound}`, Definition 3, Eq. 17). -/
theorem sharpSemanticInconsistencyBound_le_seqMinSemanticInconsistency_of_ahlfors
    (hX : ∀ n, Measurable (X n)) (hYHat : ∀ n, AEMeasurable (YHat n) (P n))
    (hXHat : ∀ n, Measurable (XHat n))
    (hmarkov : ∀ n, condMutualInfoRV (X n) (XHat n) (YHat n) (P n) = 0)
    (hfin : ∀ n, mutualInfoRV (X n) (YHat n) (P n) ≠ ⊤)
    {I : ℝ} (hI : ∀ n, mutualInfoBits (X n) (YHat n) (P n) ≤ I)
    (hlaw : ∀ n, (P n).map (X n) = M.uniformMeasure)
    (hne : (vanishingErrorRadii X XHat P).Nonempty) :
    sharpSemanticInconsistencyBound M.ballMassConst (d : ℝ) I ≤
      seqMinSemanticInconsistency X XHat P :=
  sharpSemanticInconsistencyBound_le_seqMinSemanticInconsistency hX hYHat hXHat hmarkov hfin
    M.ballMassConst_pos (Nat.cast_pos.mpr M.dim_pos) hI
    (fun n xHat r hr ↦ by rw [hlaw n]; exact M.uniformMeasure_ball_le xHat r hr) hne

/-- **Strict relaxed Theorem 1 on an `AhlforsDataManifold` (sequence $P_{e,n}(r) \to 0$
converse)** (`\label{delta_bound}`, Eq. 22). -/
theorem semanticInconsistencyBound_lt_seqMinSemanticInconsistency_of_ahlfors
    (hX : ∀ n, Measurable (X n)) (hYHat : ∀ n, AEMeasurable (YHat n) (P n))
    (hXHat : ∀ n, Measurable (XHat n))
    (hmarkov : ∀ n, condMutualInfoRV (X n) (XHat n) (YHat n) (P n) = 0)
    (hfin : ∀ n, mutualInfoRV (X n) (YHat n) (P n) ≠ ⊤)
    {I : ℝ} (hI : ∀ n, mutualInfoBits (X n) (YHat n) (P n) ≤ I)
    (hlaw : ∀ n, (P n).map (X n) = M.uniformMeasure)
    (hne : (vanishingErrorRadii X XHat P).Nonempty) :
    semanticInconsistencyBound M.ballMassConst (d : ℝ) I <
      seqMinSemanticInconsistency X XHat P :=
  (semanticInconsistencyBound_lt_sharpSemanticInconsistencyBound M.ballMassConst_pos
      (Nat.cast_pos.mpr M.dim_pos) I).trans_le
    (sharpSemanticInconsistencyBound_le_seqMinSemanticInconsistency_of_ahlfors M hX hYHat hXHat
      hmarkov hfin hI hlaw hne)

end SequenceScheme

end AhlforsTheoremOne

/-- **Counterexample refuting literal equality in Theorem 1 Eq. (18)**
(`JSCGC-arxiv.tex:243`, `\label{thm:min_info_bound}`): on $[0, 1] \times \{0\} \subseteq
\mathbb{R}^2$ ($C = 1/2, d = 1$) with uniform source $X$, 1-bit channel $\hat{Y}$, and midpoint
generator $\hat{X}$, $I_2(X; \hat{Y}) = 1$ bit and $\delta^* = 1 / 4 = C^{1/d} 2^{-I/d} \neq
1 / 8 = C^{1/d} 2^{-(I + 1)/d}$. -/
theorem not_minSemanticInconsistency_eq_semanticInconsistencyBound_unitInterval :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (X XHat : ℝ → EuclideanSpace ℝ (Fin 2)) (YHat : ℝ → Bool),
      Measurable X ∧ Measurable YHat ∧ Measurable XHat ∧
      (∀ (xHat : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
        (P.map X).real (Metric.ball xHat r) ≤ (1 / 2 : ℝ)⁻¹ * r ^ (1 : ℝ)) ∧
      condMutualInfoRV X XHat YHat P = 0 ∧
      mutualInfoBits X YHat P = 1 ∧
      minSemanticInconsistency X XHat P = 1 / 4 ∧
      sharpSemanticInconsistencyBound (1 / 2) 1 (mutualInfoBits X YHat P) = 1 / 4 ∧
      semanticInconsistencyBound (1 / 2) 1 (mutualInfoBits X YHat P) = 1 / 8 ∧
      minSemanticInconsistency X XHat P ≠
        semanticInconsistencyBound (1 / 2) 1 (mutualInfoBits X YHat P) := by
  let P : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  let X : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i.1 = 0 then t else 0
  let YHat : ℝ → Bool := fun t ↦ decide ((1 / 2 : ℝ) ≤ t)
  let gGen : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then X (3 / 4) else X (1 / 4)
  let XHat : ℝ → EuclideanSpace ℝ (Fin 2) := gGen ∘ YHat
  have hX_dist : ∀ s t : ℝ, dist (X s) (X t) = |s - t| := fun s t ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [X, Real.dist_eq, Real.sqrt_sq_eq_abs]
  have hX_meas : Measurable X :=
    (Isometry.of_dist_eq fun s t ↦ by rw [hX_dist, Real.dist_eq]).continuous.measurable
  let fEnc : EuclideanSpace ℝ (Fin 2) → Bool := fun v ↦ decide ((1 / 2 : ℝ) ≤ v.ofLp 0)
  have hcoord0 : Measurable fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0 :=
    ((continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)).measurable
  have hfEnc_meas : Measurable fEnc := measurable_to_countable fun v ↦ by
    cases hv : fEnc v
    · rw [show fEnc ⁻¹' {false} = (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) ⁻¹'
          Set.Iio (1 / 2 : ℝ) by ext w; simp [fEnc]]
      exact isOpen_Iio.measurableSet.preimage hcoord0
    · rw [show fEnc ⁻¹' {true} = (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) ⁻¹'
          Set.Ici (1 / 2 : ℝ) by ext w; simp [fEnc]]
      exact isClosed_Ici.measurableSet.preimage hcoord0
  have hYHat_eq : YHat = fEnc ∘ X := by ext t; simp [YHat, fEnc, X]
  have hYHat_meas : Measurable YHat := hYHat_eq ▸ hfEnc_meas.comp hX_meas
  have hXHat_meas : Measurable XHat := Measurable.of_discrete.comp hYHat_meas
  have hball : ∀ (xHat : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
      (P.map X).real (Metric.ball xHat r) ≤ (1 / 2 : ℝ)⁻¹ * r ^ (1 : ℝ) := fun xHat r hr ↦ by
    have hsub : X ⁻¹' Metric.ball xHat r ⊆ Set.Ioo (xHat.ofLp 0 - r) (xHat.ofLp 0 + r) := by
      intro t ht
      rw [mem_preimage, Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two] at ht
      have hle : |t - xHat.ofLp 0| ≤
          Real.sqrt (dist ((X t).ofLp 0) (xHat.ofLp 0) ^ 2 +
            dist ((X t).ofLp 1) (xHat.ofLp 1) ^ 2) :=
        Real.le_sqrt_of_sq_le <| by
          rw [sq_abs]
          have hd0 : dist ((X t).ofLp 0) (xHat.ofLp 0) ^ 2 = (t - xHat.ofLp 0) ^ 2 := by
            simp [X, Real.dist_eq]
          linarith [sq_nonneg (dist ((X t).ofLp 1) (xHat.ofLp 1))]
      have h0 := abs_sub_lt_iff.mp (hle.trans_lt ht); exact ⟨by linarith, by linarith⟩
    have hle_vol : (P.map X) (Metric.ball xHat r) ≤ ENNReal.ofReal (2 * r) := by
      rw [Measure.map_apply hX_meas Metric.isOpen_ball.measurableSet]
      calc P (X ⁻¹' Metric.ball xHat r)
          ≤ volume (X ⁻¹' Metric.ball xHat r) := Measure.restrict_le_self _
        _ ≤ volume (Set.Ioo (xHat.ofLp 0 - r) (xHat.ofLp 0 + r)) := measure_mono hsub
        _ = ENNReal.ofReal (2 * r) := by rw [Real.volume_Ioo]; congr 1; ring
    rw [show (1 / 2 : ℝ)⁻¹ * r ^ (1 : ℝ) = 2 * r by rw [rpow_one]; norm_num]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_vol).trans_eq
      (ENNReal.toReal_ofReal (by linarith))
  have hmarkov : condMutualInfoRV X XHat YHat P = 0 := by
    rw [condMutualInfoRV_comm hX_meas.aemeasurable hXHat_meas.aemeasurable hYHat_meas.aemeasurable]
    exact condMutualInfoRV_comp_eq_zero hYHat_meas.aemeasurable Measurable.of_discrete
      hX_meas.aemeasurable
  have hYHat_law : P.map YHat = uniformBoolMeasure := Measure.ext_of_singleton fun b ↦ by
    rw [Measure.map_apply hYHat_meas (measurableSet_singleton b), uniformBoolMeasure_singleton,
      Measure.restrict_apply (hYHat_meas (measurableSet_singleton b))]
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    cases b
    · rw [show YHat ⁻¹' {false} ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 / 2) by
        ext t; simp only [YHat, mem_inter_iff, mem_preimage, mem_singleton_iff,
          decide_eq_false_iff_not, not_le, mem_Icc, mem_Ico]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩,
        Real.volume_Ico, sub_zero, hhalf]
    · rw [show YHat ⁻¹' {true} ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (1 / 2 : ℝ) 1 by
        ext t; simp only [YHat, mem_inter_iff, mem_preimage, mem_singleton_iff,
          decide_eq_true_eq, mem_Icc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩,
        Real.volume_Icc, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hhalf]
  have hmi_rv : mutualInfoRV X YHat P = ENNReal.ofReal (Real.log 2) := by
    have : IsProbabilityMeasure P := hP_prob
    have hle1 : mutualInfoRV X YHat P ≤ mutualInfoRV YHat YHat P :=
      mutualInfoRV_comp_left_le_self hYHat_meas.aemeasurable measurable_id hX_meas.aemeasurable
    have hle2 : mutualInfoRV YHat YHat P ≤ mutualInfoRV X YHat P := by
      simpa only [← hYHat_eq, Function.id_comp] using
        mutualInfoRV_comp_le hX_meas.aemeasurable hYHat_meas.aemeasurable hfEnc_meas measurable_id
    have hdiag : P.map (fun t ↦ (YHat t, YHat t)) = diagonalBoolMeasure := by
      rw [diagonalBoolMeasure_def, ← hYHat_law,
        Measure.map_map (by fun_prop : Measurable fun b : Bool ↦ (b, b)) hYHat_meas]; rfl
    rw [le_antisymm hle1 hle2, mutualInfoRV_def, hdiag, mutualInfo_diagonalBoolMeasure]
  have hmi_bits : mutualInfoBits X YHat P = 1 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [mutualInfoBits_def, hmi_rv, ENNReal.toReal_ofReal hlog2.le, div_self hlog2.ne']
  have hsharp_val :
      sharpSemanticInconsistencyBound (1 / 2) 1 (mutualInfoBits X YHat P) = 1 / 4 := by
    rw [hmi_bits, sharpSemanticInconsistencyBound_def]; norm_num [rpow_neg]
  have hrel_val : semanticInconsistencyBound (1 / 2) 1 (mutualInfoBits X YHat P) = 1 / 8 := by
    rw [hmi_bits, semanticInconsistencyBound_def]; norm_num [rpow_neg]
  have hmem_quarter : (1 / 4 : ℝ) ∈ zeroErrorRadii X XHat P := by
    refine ⟨by norm_num, ?_⟩
    rw [semanticErrorProb_def, Measure.real]
    have hsub : {t | XHat t ∉ Metric.ball (X t) (1 / 4 : ℝ)} ∩ Set.Icc (0 : ℝ) 1 ⊆
        ({0, 1 / 2, 1} : Set ℝ) := by
      intro t ⟨ht_out, ht0, ht1⟩
      rw [mem_ofPred_eq, Metric.mem_ball, not_lt] at ht_out
      simp only [mem_insert_iff, mem_singleton_iff]
      by_cases hhalf : (1 / 2 : ℝ) ≤ t
      · have hXHat : XHat t = X (3 / 4) := by
          simp only [XHat, gGen, YHat, Function.comp_apply, decide_eq_true hhalf, ite_true]
        rw [hXHat, hX_dist, le_abs] at ht_out
        rcases ht_out with h | h <;> [exact Or.inr (Or.inl (by linarith));
          exact Or.inr (Or.inr (by linarith))]
      · have hXHat : XHat t = X (1 / 4) := by
          simp only [XHat, gGen, YHat, Function.comp_apply, decide_eq_false hhalf,
            Bool.false_eq_true, ite_false]
        rw [hXHat, hX_dist, le_abs] at ht_out
        rcases ht_out with h | h <;> [exact Or.inl (by linarith); linarith]
    have hmeas_out : MeasurableSet {t | XHat t ∉ Metric.ball (X t) (1 / 4 : ℝ)} :=
      ((measurableSet_ballEvent (E := EuclideanSpace ℝ (Fin 2)) (1 / 4 : ℝ)).preimage
        (hX_meas.prodMk hXHat_meas)).compl
    dsimp only [P]
    rw [Measure.restrict_apply hmeas_out,
      measure_mono_null hsub (Set.Finite.measure_zero (by simp) volume), ENNReal.toReal_zero]
  have hdelta_eq : minSemanticInconsistency X XHat P = 1 / 4 := le_antisymm
    (by rw [minSemanticInconsistency_def]; exact csInf_le ⟨0, fun r hr ↦ hr.1.le⟩ hmem_quarter)
    (hsharp_val ▸ sharpSemanticInconsistencyBound_le_minSemanticInconsistency hX_meas
      hYHat_meas.aemeasurable hXHat_meas hmarkov (by rw [hmi_rv]; exact ENNReal.ofReal_ne_top)
      (by norm_num) zero_lt_one hball ⟨1 / 4, hmem_quarter⟩)
  refine ⟨P, hP_prob, X, XHat, YHat, hX_meas, hYHat_meas, hXHat_meas, hball, hmarkov, hmi_bits,
    hdelta_eq, hsharp_val, hrel_val, by rw [hdelta_eq, hrel_val]; norm_num⟩

end TheoremOneMeasureTheoretic

/-! ### 3. Corollary 1 and Remark 2: Optimality of JSCGC and intrinsic-dimension trade-off -/

section OptimalityAndScaling

/-- Strict decrease of `semanticInconsistencyBound` with mutual information (Remark 2). -/
theorem strictAnti_semanticInconsistencyBound {C d : ℝ} (hC : 0 < C) (hd : 0 < d) :
    StrictAnti (semanticInconsistencyBound C d) := fun _ _ hlt ↦ by
  rw [semanticInconsistencyBound_def, semanticInconsistencyBound_def]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (div_lt_div_of_pos_right (neg_lt_neg (add_lt_add_left hlt 1)) hd))
    (rpow_pos_of_pos hC (1 / d))

/-- Antitone form of `strictAnti_semanticInconsistencyBound`. -/
theorem antitone_semanticInconsistencyBound {C d : ℝ} (hC : 0 < C) (hd : 0 < d) :
    Antitone (semanticInconsistencyBound C d) :=
  (strictAnti_semanticInconsistencyBound hC hd).antitone

/-- Strict decrease of `sharpSemanticInconsistencyBound` with mutual information (Remark 2). -/
theorem strictAnti_sharpSemanticInconsistencyBound {C d : ℝ} (hC : 0 < C) (hd : 0 < d) :
    StrictAnti (sharpSemanticInconsistencyBound C d) := fun _ _ hlt ↦ by
  rw [sharpSemanticInconsistencyBound_def, sharpSemanticInconsistencyBound_def]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (div_lt_div_of_pos_right (neg_lt_neg hlt) hd))
    (rpow_pos_of_pos hC (1 / d))

/-- Antitone form of `strictAnti_sharpSemanticInconsistencyBound`. -/
theorem antitone_sharpSemanticInconsistencyBound {C d : ℝ} (hC : 0 < C) (hd : 0 < d) :
    Antitone (sharpSemanticInconsistencyBound C d) :=
  (strictAnti_sharpSemanticInconsistencyBound hC hd).antitone

/-- Dimension scaling for `semanticInconsistencyBound` (line 266):
$\delta_{\mathrm{Fano}}(C, d, I + \alpha d) = 2^{-\alpha} \delta_{\mathrm{Fano}}(C, d, I)$. -/
theorem semanticInconsistencyBound_add_mul_dim {C d : ℝ} (hd : d ≠ 0) (I α : ℝ) :
    semanticInconsistencyBound C d (I + α * d) =
      (2 : ℝ) ^ (-α) * semanticInconsistencyBound C d I := by
  rw [semanticInconsistencyBound_def, semanticInconsistencyBound_def, ← mul_left_comm,
    ← rpow_add two_pos]
  congr 2; field_simp [hd]; ring

/-- Dimension scaling for `sharpSemanticInconsistencyBound` (line 266):
$\delta_{\mathrm{sharp}}(C, d, I + \alpha d) = 2^{-\alpha} \delta_{\mathrm{sharp}}(C, d, I)$. -/
theorem sharpSemanticInconsistencyBound_add_mul_dim {C d : ℝ} (hd : d ≠ 0) (I α : ℝ) :
    sharpSemanticInconsistencyBound C d (I + α * d) =
      (2 : ℝ) ^ (-α) * sharpSemanticInconsistencyBound C d I := by
  rw [sharpSemanticInconsistencyBound_def, sharpSemanticInconsistencyBound_def, ← mul_left_comm,
    ← rpow_add two_pos]
  congr 2; field_simp [hd]; ring

section FiniteEntropyComparison

variable {Ω α β₁ β₂ : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β₁] [Fintype β₂]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β₁] [MeasurableSingletonClass β₁]
  [MeasurableSpace β₂] [MeasurableSingletonClass β₂]

/-- Conditional-entropy comparison for `semanticInconsistencyBound` (Corollary 1). -/
theorem semanticInconsistencyBound_le_iff_condEntropyBits_le {C d : ℝ} (hC : 0 < C) (hd : 0 < d)
    {X : Ω → α} {YHat₁ : Ω → β₁} {YHat₂ : Ω → β₂} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY₁ : AEMeasurable YHat₁ P) (hY₂ : AEMeasurable YHat₂ P) :
    semanticInconsistencyBound C d (mutualInfoBits X YHat₁ P) ≤
        semanticInconsistencyBound C d (mutualInfoBits X YHat₂ P) ↔
      condEntropyBits X YHat₁ P ≤ condEntropyBits X YHat₂ P := by
  rw [(strictAnti_semanticInconsistencyBound hC hd).le_iff_ge,
    mutualInfoBits_le_iff_condEntropyBits_le hX hY₂ hY₁]

/-- Conditional-entropy comparison for `sharpSemanticInconsistencyBound` (Corollary 1). -/
theorem sharpSemanticInconsistencyBound_le_iff_condEntropyBits_le {C d : ℝ} (hC : 0 < C)
    (hd : 0 < d) {X : Ω → α} {YHat₁ : Ω → β₁} {YHat₂ : Ω → β₂} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY₁ : AEMeasurable YHat₁ P)
    (hY₂ : AEMeasurable YHat₂ P) :
    sharpSemanticInconsistencyBound C d (mutualInfoBits X YHat₁ P) ≤
        sharpSemanticInconsistencyBound C d (mutualInfoBits X YHat₂ P) ↔
      condEntropyBits X YHat₁ P ≤ condEntropyBits X YHat₂ P := by
  rw [(strictAnti_sharpSemanticInconsistencyBound hC hd).le_iff_ge,
    mutualInfoBits_le_iff_condEntropyBits_le hX hY₂ hY₁]

end FiniteEntropyComparison

section OptimalMinimization

variable {Θ Φ Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- **Corollary 1 (relaxed bound)** (`\label{cor:optimality}`): Markov-kernel `IsJSCGCOptimal`
minimizes `semanticInconsistencyBound` over `perceptualFeasibleSet`. -/
theorem isJSCGCOptimal_minimizes_semanticInconsistencyBound {C d : ℝ} (hC : 0 < C) (hd : 0 < d)
    {d_p : Measure α → Measure α → ℝ} {X : Ω → α} {YHat : Φ → Ω → β} {G : Θ → Kernel β α}
    {P : Measure Ω} {ζ : ℝ} {θ_opt : Θ} {ϕ_opt : Φ}
    (hopt : IsJSCGCOptimal d_p X YHat G P ζ θ_opt ϕ_opt)
    (hfin : mutualInfoRV X (YHat ϕ_opt) P ≠ ⊤)
    {θ : Θ} {ϕ : Φ} (hfeas : (θ, ϕ) ∈ perceptualFeasibleSet d_p X YHat G P ζ) :
    semanticInconsistencyBound C d (mutualInfoBits X (YHat ϕ_opt) P) ≤
      semanticInconsistencyBound C d (mutualInfoBits X (YHat ϕ) P) := by
  have hle_rv : mutualInfoRV X (YHat ϕ) P ≤ mutualInfoRV X (YHat ϕ_opt) P :=
    ((isJSCGCOptimal_def d_p X YHat G P ζ θ_opt ϕ_opt).mp hopt).2 θ ϕ hfeas
  have hle_bits : mutualInfoBits X (YHat ϕ) P ≤ mutualInfoBits X (YHat ϕ_opt) P := by
    rw [mutualInfoBits_def, mutualInfoBits_def]
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin hle_rv)
      (Real.log_pos (by norm_num)).le
  exact antitone_semanticInconsistencyBound hC hd hle_bits

/-- **Corollary 1 (sharp bound)** (`\label{cor:optimality}`): Markov-kernel `IsJSCGCOptimal`
minimizes `sharpSemanticInconsistencyBound` over `perceptualFeasibleSet`. -/
theorem isJSCGCOptimal_minimizes_sharpSemanticInconsistencyBound {C d : ℝ} (hC : 0 < C)
    (hd : 0 < d) {d_p : Measure α → Measure α → ℝ} {X : Ω → α} {YHat : Φ → Ω → β}
    {G : Θ → Kernel β α} {P : Measure Ω} {ζ : ℝ} {θ_opt : Θ} {ϕ_opt : Φ}
    (hopt : IsJSCGCOptimal d_p X YHat G P ζ θ_opt ϕ_opt)
    (hfin : mutualInfoRV X (YHat ϕ_opt) P ≠ ⊤)
    {θ : Θ} {ϕ : Φ} (hfeas : (θ, ϕ) ∈ perceptualFeasibleSet d_p X YHat G P ζ) :
    sharpSemanticInconsistencyBound C d (mutualInfoBits X (YHat ϕ_opt) P) ≤
      sharpSemanticInconsistencyBound C d (mutualInfoBits X (YHat ϕ) P) := by
  have hle_rv : mutualInfoRV X (YHat ϕ) P ≤ mutualInfoRV X (YHat ϕ_opt) P :=
    ((isJSCGCOptimal_def d_p X YHat G P ζ θ_opt ϕ_opt).mp hopt).2 θ ϕ hfeas
  have hle_bits : mutualInfoBits X (YHat ϕ) P ≤ mutualInfoBits X (YHat ϕ_opt) P := by
    rw [mutualInfoBits_def, mutualInfoBits_def]
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin hle_rv)
      (Real.log_pos (by norm_num)).le
  exact antitone_sharpSemanticInconsistencyBound hC hd hle_bits

end OptimalMinimization

section VariationalBounds

variable {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

/-- Variational upper bound on `semanticInconsistencyBound` (`\label{cor:optimality}`). -/
theorem semanticInconsistencyBound_le_of_variational_bound {C d B : ℝ} (hC : 0 < C) (hd : 0 < d)
    {X : Ω → α} {YHat : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hYHat : AEMeasurable YHat P)
    (hvar : condEntropyBits X YHat P ≤ B) :
    semanticInconsistencyBound C d (mutualInfoBits X YHat P) ≤
      semanticInconsistencyBound C d (shannonEntropyBits X P - B) := by
  refine antitone_semanticInconsistencyBound hC hd ?_
  rw [mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits hX hYHat]; linarith

/-- Variational upper bound on `sharpSemanticInconsistencyBound` (`\label{cor:optimality}`). -/
theorem sharpSemanticInconsistencyBound_le_of_variational_bound {C d B : ℝ} (hC : 0 < C)
    (hd : 0 < d) {X : Ω → α} {YHat : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hYHat : AEMeasurable YHat P)
    (hvar : condEntropyBits X YHat P ≤ B) :
    sharpSemanticInconsistencyBound C d (mutualInfoBits X YHat P) ≤
      sharpSemanticInconsistencyBound C d (shannonEntropyBits X P - B) := by
  refine antitone_sharpSemanticInconsistencyBound hC hd ?_
  rw [mutualInfoBits_eq_shannonEntropyBits_sub_condEntropyBits hX hYHat]; linarith

end VariationalBounds

/-- **Intended-domain geometric and Ahlfors witness** on `coordUnitCubeManifold` in
`EuclideanSpace ℝ (Fin 4)` ($d = 2 < 4$): verifies exact `Metric.coveringNumber` and
`Metric.packingNumber` Kolmogorov limits $\to 2$, four disjoint semantic balls on $\mathcal{M}$,
and strict Corollary 1 reduction under Markov-kernel `IsJSCGCOptimal`. -/
theorem exists_intended_domain_jscgc_semantic_bound_witness :
    ∃ (M : AhlforsDataManifold 4 2)
      (c : Fin 4 → EuclideanSpace ℝ (Fin 4))
      (P : Measure (Bool × Bool)) (X : Bool × Bool → Bool)
      (YHat : Bool → Bool × Bool → Bool) (G : Bool → Kernel Bool Bool)
      (d_p : Measure Bool → Measure Bool → ℝ),
      IsProbabilityMeasure P ∧
      (∀ θ, IsMarkovKernel (G θ)) ∧
      Tendsto (kolmogorovCapacityRatio fun ε ↦
        ((Metric.coveringNumber (Real.toNNReal ε) M.manifold).toNat : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) ∧
      Tendsto (kolmogorovCapacityRatio fun ε ↦
        ((Metric.packingNumber (Real.toNNReal ε) M.manifold).toNat : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) ∧
      (∀ u : Fin 4, c u ∈ M.manifold) ∧
      Pairwise (fun u₁ u₂ ↦ Disjoint (Metric.ball (c u₁) (1 / 2 : ℝ))
        (Metric.ball (c u₂) (1 / 2 : ℝ))) ∧
      IsJSCGCOptimal d_p X YHat G P 0 true true ∧
      (true, false) ∈ perceptualFeasibleSet d_p X YHat G P 0 ∧
      sharpSemanticInconsistencyBound M.lowerCoveringConst 2 (mutualInfoBits X (YHat true) P) <
        sharpSemanticInconsistencyBound M.lowerCoveringConst 2 (mutualInfoBits X (YHat false) P) ∧
      semanticInconsistencyBound M.lowerCoveringConst 2 (mutualInfoBits X (YHat true) P) <
        semanticInconsistencyBound M.lowerCoveringConst 2 (mutualInfoBits X (YHat false) P) := by
  let M : AhlforsDataManifold 4 2 := coordUnitCubeManifold (by decide) (by decide)
  let uCoord : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun u ↦
    WithLp.toLp 2 fun j : Fin 2 ↦
      if j.1 = 0 then (if u.1 % 2 = 0 then 0 else 1) else (if u.1 / 2 = 0 then 0 else 1)
  let c : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun u ↦ coordEmbed (by decide) (uCoord u)
  have hc_mem : ∀ u : Fin 4, c u ∈ M.manifold := fun u ↦ by
    rw [coordUnitCubeManifold_manifold]
    refine ⟨uCoord u, fun j ↦ ?_, rfl⟩
    change (if j.1 = 0 then (if u.1 % 2 = 0 then (0 : ℝ) else 1)
      else (if u.1 / 2 = 0 then 0 else 1)) ∈ Set.Icc (0 : ℝ) 1
    split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hdisj : Pairwise (fun u₁ u₂ ↦ Disjoint (Metric.ball (c u₁) (1 / 2 : ℝ))
      (Metric.ball (c u₂) (1 / 2 : ℝ))) := fun u₁ u₂ hne ↦ Metric.ball_disjoint_ball <| by
    have hdist_ge : (1 : ℝ) ≤ dist (c u₁) (c u₂) := by
      rw [(isometry_coordEmbed (by decide : 2 < 4)).dist_eq, EuclideanSpace.dist_eq]
      refine Real.le_sqrt_of_sq_le ?_
      rw [Fin.sum_univ_two]
      fin_cases u₁ <;> fin_cases u₂ <;> first | exact absurd rfl hne |
        simp [uCoord, Real.dist_eq]
    linarith
  obtain ⟨P, X, YHat, G, d_p, hP, hG, hopt, _, hfeas, _, hmi_lt⟩ :=
    exists_perceptually_constrained_jscgc_optimal
  refine ⟨M, c, P, X, YHat, G, d_p, hP, hG,
    tendsto_kolmogorovCapacityRatio_coveringNumber M.ahlfors M.measure_pos M.measure_ne_top,
    tendsto_kolmogorovCapacityRatio_packingNumber M.ahlfors M.measure_pos M.measure_ne_top,
    hc_mem, hdisj, hopt, hfeas,
    strictAnti_sharpSemanticInconsistencyBound M.lowerCoveringConst_pos two_pos hmi_lt,
    strictAnti_semanticInconsistencyBound M.lowerCoveringConst_pos two_pos hmi_lt⟩

end OptimalityAndScaling

end Papers.arxiv_2601_12808

end
