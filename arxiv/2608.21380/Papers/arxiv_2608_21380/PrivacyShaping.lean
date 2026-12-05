module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oguzhan Baser, Mirac Sozen, Kaan Kale,
   Sandeep Chinchali, Sriram Vishwanath, "RoboShape: Information-Theoretic Point Cloud
   Representations for Privacy-Aware Robot Perception", arXiv:2608.21380 (v1),
   https://arxiv.org/abs/2608.21380. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2608_21380.DonskerVaradhan

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.ProbabilityMassFunction.Finite
import PaperLib.InformationTheory.KullbackLeibler.SubSigma

/-!
# Privacy Shaping, Batch Label Shuffling, Voxel Independence, and Subspace Disentanglement

This module establishes the information-theoretic guarantees, mini-batch marginal estimation
identities, cross-scene voxel tensorization laws, multi-objective Pareto bounds, and concrete
three-layer ReLU neural projection disentanglement theorems for 3D point cloud privacy shaping,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_21380.mutualInfo_le_shannonEntropy_snd`,
  `Papers.arxiv_2608_21380.mutualInfoRV_le_shannonEntropyRV_right`,
  `Papers.arxiv_2608_21380.mutualInfoRV_le_ofReal_log_card`,
  `Papers.arxiv_2608_21380.mutualInfoRV_ne_top_of_finite_label`: unconditional finite-label
  upper bounds $I(X; L) \le H(L) \le \log |\mathcal{L}| < \infty$ for arbitrary continuous feature
  spaces paired with finite semantic label alphabets.
* `Papers.arxiv_2608_21380.mutualInfoRV_comp_proj_le`,
  `Papers.arxiv_2608_21380.FeedforwardProj.mutualInfoRV_eval_comp_le`,
  `Papers.arxiv_2608_21380.toReal_mutualInfoRV_comp_proj_le`,
  `Papers.arxiv_2608_21380.toReal_mutualInfoRV_comp_proj_le_of_finite_label`: data processing
  monotonicity of utility and privacy mutual information under measurable projections and
  three-layer ReLU `FeedforwardProj` networks.
* `Papers.arxiv_2608_21380.dvMIClassBound_le_mutualInfoRV_le_orig`,
  `Papers.arxiv_2608_21380.dvMIClassBound_integrable_eq_mutualInfoRV`,
  `Papers.arxiv_2608_21380.indepFun_of_dvMIClassBound_eq_zero`,
  `Papers.arxiv_2608_21380.dvMIObj_le_zero_of_indepFun`,
  `Papers.arxiv_2608_21380.DVCriticNet.dvMIObj_le_zero_of_indepFun`: three-term variational-DPI
  sandwich $\hat{I}_{\mathcal{F}}(\phi(X); S) \le I(\phi(X); S) \le I(X; S)$, minimax equivalence
  between vanishing Donsker--Varadhan supremum and statistical independence, and non-positivity of
  every admissible critic and almost-everywhere norm-bounded `concatEuclidean` `DVCriticNet` under
  zero leakage.
* `Papers.arxiv_2608_21380.exists_derangement_fin`,
  `Papers.arxiv_2608_21380.map_shuffledPair_eq_prod`,
  `Papers.arxiv_2608_21380.integral_empPartFun_shuffled_eq`: existence of fixed-point-free batch
  permutations for $n \ge 2$, exact product-marginal pushforward law of in-batch shuffled pairs
  $(Z(\omega_i), Y(\omega_{\sigma(i)}))$, and exact unbiasedness of the shuffled empirical
  partition function.
* `Papers.arxiv_2608_21380.mutualInfoRV_pi_eq_sum`,
  `Papers.arxiv_2608_21380.mutualInfoRV_pi_const_div_card_eq`,
  `Papers.arxiv_2608_21380.sum_dvMIClassBound_div_card_eq`,
  `Papers.arxiv_2608_21380.sum_dvMIObj_div_card_eq`: additive tensorization of joint voxel-batch
  mutual information across independent voxels and pooled identically distributed mini-batch
  averaging identities.
* `Papers.arxiv_2608_21380.utilityPrivacyObjective_eq_coe_of_finite_labels`,
  `Papers.arxiv_2608_21380.utilityPrivacyObjective_le_orig_utility`,
  `Papers.arxiv_2608_21380.utilityPrivacyObjective_eq_orig_utility_iff`,
  `Papers.arxiv_2608_21380.roboShapeObjective_mono_weights`,
  `Papers.arxiv_2608_21380.roboShapeObjective_zero_rate_global_max`: extended-real (`EReal`)
  finite-label real coercion bridge, global upper bound across arbitrary discrete or continuous
  label spaces, exact attainment characterization via lossless utility and sensitive independence
  (penalizing infinite leakage by $-\infty$), weight monotonicity, and uniform Pareto optimality
  across $(0, \lambda, \mu)$.
* `Papers.arxiv_2608_21380.subspaceProjNet`,
  `Papers.arxiv_2608_21380.subspaceProjNet_disentangles`,
  `Papers.arxiv_2608_21380.subspaceProjNet_maximizes_utilityPrivacyObjective`,
  `Papers.arxiv_2608_21380.subspaceProjNet_strictly_beats_infinite_privacy_leakage`,
  `Papers.arxiv_2608_21380.exists_roboShape_voxel_disentanglement_witness`: explicit
  $172{,}480$-parameter `FeedforwardProj sonataDim 256 128 roboShapeDim` ReLU network achieving
  $100\%$ task mutual information retention and exact zero sensitive leakage on linearly separable
  embedding subspaces, strict superiority over any competitor with infinite privacy leakage, and an
  explicit non-degenerate 512-dimensional voxel witness strictly outperforming the unmodified
  identity encoder.

## Source correspondence

* , , , and  in
  `example.tex`: data processing inequalities for utility and
  privacy (`mutualInfoRV_comp_proj_le`, `toReal_mutualInfoRV_comp_proj_le`), three-term DV-to-DPI
  chain (`dvMIClassBound_le_mutualInfoRV_le_orig`), and bilevel minimax zero-leakage
  characterization (`indepFun_of_dvMIClassBound_eq_zero`, `dvMIObj_le_zero_of_indepFun`,
  `DVCriticNet.dvMIObj_le_zero_of_indepFun`).
*  and  in `example.tex`:
  in-batch label shuffling marginal construction (`exists_derangement_fin`,
  `map_shuffledPair_eq_prod`, `integral_empPartFun_shuffled_eq`) and cross-scene voxel-level
  independence decomposition (`mutualInfoRV_pi_eq_sum`, `sum_dvMIClassBound_div_card_eq`,
  `sum_dvMIObj_div_card_eq`).
* , , and  in
  `example.tex`: multi-objective rate-utility-privacy trade-off
  (`utilityPrivacyObjective_eq_coe_of_finite_labels`, `utilityPrivacyObjective_le_orig_utility`,
  `utilityPrivacyObjective_eq_orig_utility_iff`, `roboShapeObjective_mono_weights`,
  `roboShapeObjective_zero_rate_global_max`) and separable-subspace disentanglement by the
  $512 \to 256 \to 128 \to 64$ ReLU MLP (`subspaceProjNet`, `subspaceProjNet_disentangles`,
  `subspaceProjNet_maximizes_utilityPrivacyObjective`,
  `subspaceProjNet_strictly_beats_infinite_privacy_leakage`,
  `exists_roboShape_voxel_disentanglement_witness`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real InformationTheory Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2608_21380

/-! ### 1. Data Processing, Finite-Label Mutual Information Bounds, and Minimax Privacy -/

section DataProcessingAndMinimax

private lemma klDiv_le_ofReal_log_of_le_smul {α : Type*} [MeasurableSpace α]
    {ρ ν : Measure α} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {c : ℝ≥0} (hc : 0 < c) (hle : ρ ≤ c • ν) :
    klDiv ρ ν ≤ ENNReal.ofReal (log c) := by
  rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨B, hB⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  have hf_ρ : Integrable f ρ :=
    .of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  have hexp_bdd : ∀ x, ‖exp (f x)‖ ≤ exp B := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.2 (le_of_abs_le (hB x))
  have hef_ρ : Integrable (fun x ↦ exp (f x)) ρ :=
    .of_bound hf.exp.aestronglyMeasurable (exp B) (Filter.Eventually.of_forall hexp_bdd)
  have hef_ν : Integrable (fun x ↦ exp (f x)) ν :=
    .of_bound hf.exp.aestronglyMeasurable (exp B) (Filter.Eventually.of_forall hexp_bdd)
  have hlow : ∀ x, exp (-B) ≤ exp (f x) := fun x ↦ exp_le_exp.2 (abs_le.1 (hB x)).1
  have hpos_ρ : 0 < ∫ x, exp (f x) ∂ρ := by
    calc (0 : ℝ) < exp (-B) := exp_pos (-B)
      _ = ∫ _x, exp (-B) ∂ρ := by simp
      _ ≤ ∫ x, exp (f x) ∂ρ := integral_mono (integrable_const _) hef_ρ hlow
  have hpos_ν : 0 < ∫ x, exp (f x) ∂ν := by
    calc (0 : ℝ) < exp (-B) := exp_pos (-B)
      _ = ∫ _x, exp (-B) ∂ν := by simp
      _ ≤ ∫ x, exp (f x) ∂ν := integral_mono (integrable_const _) hef_ν hlow
  have hjensen : ∫ x, f x ∂ρ ≤ log (∫ x, exp (f x) ∂ρ) := by
    have h0 := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_ρ hef_ρ
    rw [klDiv_self, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h0
    linarith
  have hmono : ∫ x, exp (f x) ∂ρ ≤ (c : ℝ) * ∫ x, exp (f x) ∂ν := by
    calc ∫ x, exp (f x) ∂ρ
        ≤ ∫ x, exp (f x) ∂(c • ν) :=
          integral_mono_measure hle (Filter.Eventually.of_forall fun x ↦ (exp_pos (f x)).le)
            hef_ν.smul_measure_nnreal
      _ = (c : ℝ) * ∫ x, exp (f x) ∂ν := by
          rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have hlog : log (∫ x, exp (f x) ∂ρ) ≤ log c + log (∫ x, exp (f x) ∂ν) :=
    (log_le_log hpos_ρ hmono).trans_eq (log_mul (NNReal.coe_pos.2 hc).ne' hpos_ν.ne')
  linarith

private lemma le_card_smul_fst_prod_uniform {χ ℒ : Type*} [MeasurableSpace χ]
    [MeasurableSpace ℒ] [Fintype ℒ] [MeasurableSingletonClass ℒ] [Nonempty ℒ]
    (ρ : Measure (χ × ℒ)) :
    ρ ≤ (Fintype.card ℒ : ℝ≥0) • (ρ.fst.prod (PMF.uniformFintype ℒ).toMeasure) := by
  let ν₂ : Measure ℒ := (PMF.uniformFintype ℒ).toMeasure
  rw [Measure.le_iff]
  intro s hs
  let fiber : ℒ → Set (χ × ℒ) := fun ℓ ↦ ((fun x : χ ↦ (x, ℓ)) ⁻¹' s) ×ˢ {ℓ}
  have hmeas_pre : ∀ ℓ : ℒ, MeasurableSet ((fun x : χ ↦ (x, ℓ)) ⁻¹' s) :=
    fun ℓ ↦ hs.preimage (measurable_id.prodMk measurable_const)
  have hmeas_fib : ∀ ℓ : ℒ, MeasurableSet (fiber ℓ) :=
    fun ℓ ↦ (hmeas_pre ℓ).prod (measurableSet_singleton ℓ)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ℒ)) fiber := by
    intro ℓ₁ _ ℓ₂ _ hne
    refine Set.disjoint_left.2 fun ⟨x, y⟩ h₁ h₂ ↦ hne ?_
    exact (Set.mem_singleton_iff.1 h₁.2).symm.trans (Set.mem_singleton_iff.1 h₂.2)
  have hunion : (⋃ ℓ ∈ (Finset.univ : Finset ℒ), fiber ℓ) = s := by
    ext ⟨x, y⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, fiber, Set.mem_prod,
      Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨ℓ, _, hxs, hy⟩ ↦ hy.symm ▸ hxs, fun hxy ↦ ⟨y, trivial, hxy, rfl⟩⟩
  have hcard_ne : (Fintype.card ℒ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← hunion, measure_biUnion_finset hdisj (fun ℓ _ ↦ hmeas_fib ℓ),
    measure_biUnion_finset hdisj (fun ℓ _ ↦ hmeas_fib ℓ)]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have hle_fst : ρ (fiber ℓ) ≤ ρ.fst ((fun x : χ ↦ (x, ℓ)) ⁻¹' s) := by
    rw [Measure.fst_apply (hmeas_pre ℓ)]
    exact measure_mono fun ⟨x, y⟩ h ↦ h.1
  have hrhs : ((Fintype.card ℒ : ℝ≥0) • (ρ.fst.prod ν₂)) (fiber ℓ) =
      ρ.fst ((fun x : χ ↦ (x, ℓ)) ⁻¹' s) := by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_natCast,
      Measure.prod_prod, (PMF.uniformFintype ℒ).toMeasure_apply_singleton ℓ
        (measurableSet_singleton ℓ), PMF.uniformFintype_apply, ← mul_assoc,
      mul_comm (Fintype.card ℒ : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel hcard_ne (ENNReal.natCast_ne_top _), mul_one]
  exact hle_fst.trans_eq hrhs.symm

private lemma klDiv_fst_prod_uniform_le_log_card {χ ℒ : Type*} [MeasurableSpace χ]
    [MeasurableSpace ℒ] [Fintype ℒ] [MeasurableSingletonClass ℒ] [Nonempty ℒ]
    (ρ : Measure (χ × ℒ)) [IsProbabilityMeasure ρ] :
    klDiv ρ (ρ.fst.prod (PMF.uniformFintype ℒ).toMeasure) ≤
      ENNReal.ofReal (log (Fintype.card ℒ)) := by
  have hc : (0 : ℝ≥0) < Fintype.card ℒ := Nat.cast_pos.2 Fintype.card_pos
  simpa only [NNReal.coe_natCast] using
    klDiv_le_ofReal_log_of_le_smul hc (le_card_smul_fst_prod_uniform ρ)

/-- For any joint probability measure $\rho$ on $\chi \times \mathcal{L}$ whose second coordinate
takes values in a finite measurable singleton space $\mathcal{L}$ (with $\chi$ an arbitrary
measurable space), the mutual information $I(\rho)$ never exceeds the discrete Shannon entropy
$H(\rho_2)$ of the second marginal. -/
theorem mutualInfo_le_shannonEntropy_snd {χ ℒ : Type*} [MeasurableSpace χ]
    [MeasurableSpace ℒ] [Finite ℒ] [MeasurableSingletonClass ℒ]
    (ρ : Measure (χ × ℒ)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ ≤ shannonEntropy ρ.snd := by
  let _ : Fintype ℒ := Fintype.ofFinite ℒ
  have hne : Nonempty ℒ := by
    by_contra hemp
    have : IsEmpty (χ × ℒ) := ⟨fun z ↦ hemp ⟨z.2⟩⟩
    have h0 : ρ Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.2 this, measure_empty]
    exact one_ne_zero (measure_univ (μ := ρ) ▸ h0)
  have hbound : mutualInfo ρ + klDiv ρ.snd (PMF.uniformFintype ℒ).toMeasure ≤
      ENNReal.ofReal (log (Fintype.card ℒ)) := by
    rw [← klDiv_fst_prod_eq_mutualInfo_add ρ (PMF.uniformFintype ℒ).toMeasure]
    exact klDiv_fst_prod_uniform_le_log_card ρ
  let p := ρ.snd.toPMF
  have hp_meas : p.toMeasure = ρ.snd := ρ.snd.toPMF_toMeasure
  have hcross : pmfCrossEntropy p (PMF.uniformFintype ℒ) =
      ENNReal.ofReal (log (Fintype.card ℒ)) := by
    rw [pmfCrossEntropy_fintype (by simp)]
    congr 1
    have hterm : ∀ ℓ : ℒ, -(p ℓ).toReal * log (PMF.uniformFintype ℒ ℓ).toReal =
        (p ℓ).toReal * log (Fintype.card ℒ) := fun ℓ ↦ by
      rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, log_inv]
      ring
    simp_rw [hterm, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
  have hdecomp : ENNReal.ofReal (log (Fintype.card ℒ)) =
      shannonEntropy ρ.snd + klDiv ρ.snd (PMF.uniformFintype ℒ).toMeasure := by
    rw [← hcross, pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv, ← shannonEntropy_toMeasure,
      hp_meas]
  have hkl_fin : klDiv ρ.snd (PMF.uniformFintype ℒ).toMeasure ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hbound)
  rw [hdecomp] at hbound
  exact (ENNReal.add_le_add_iff_right hkl_fin).1 hbound

/-- For an almost-everywhere measurable feature $X : \Omega \to \chi$ into an arbitrary measurable
space and an almost-everywhere measurable label $L : \Omega \to \mathcal{L}$ into a finite
measurable singleton space under a probability measure $P$, the mutual information $I_P(X; L)$ is
bounded above by the discrete Shannon entropy $H_P(L)$. -/
theorem mutualInfoRV_le_shannonEntropyRV_right {Ω χ ℒ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ℒ] [Finite ℒ] [MeasurableSingletonClass ℒ]
    {X : Ω → χ} {L : Ω → ℒ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hL : AEMeasurable L P) :
    mutualInfoRV X L P ≤ shannonEntropyRV L P := by
  rw [mutualInfoRV_def, shannonEntropyRV_def, ← Measure.snd_map_prodMk₀ hX hL]
  exact mutualInfo_le_shannonEntropy_snd _

/-- For any feature map $X : \Omega \to \chi$ into an arbitrary measurable space and any discrete
label $L : \Omega \to \mathcal{L}$ taking values in a finite measurable singleton space under a
probability measure $P$, the mutual information $I_P(X; L)$ is at most $\log |\mathcal{L}|$. -/
theorem mutualInfoRV_le_ofReal_log_card {Ω χ ℒ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ℒ] [Fintype ℒ] [MeasurableSingletonClass ℒ]
    (X : Ω → χ) (L : Ω → ℒ) (P : Measure Ω) [IsProbabilityMeasure P] :
    mutualInfoRV X L P ≤ ENNReal.ofReal (log (Fintype.card ℒ)) := by
  have hne : Nonempty ℒ := by
    by_contra hemp
    have : IsEmpty Ω := ⟨fun ω ↦ hemp ⟨L ω⟩⟩
    have h0 : P Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.2 this, measure_empty]
    exact one_ne_zero (measure_univ (μ := P) ▸ h0)
  rw [mutualInfoRV_def]
  exact (le_self_add (b := klDiv (P.map fun ω ↦ (X ω, L ω)).snd
    (PMF.uniformFintype ℒ).toMeasure)).trans
    ((klDiv_fst_prod_eq_mutualInfo_add _ _).symm.trans_le
      (klDiv_fst_prod_uniform_le_log_card _))

/-- Mutual information $I_P(X; L)$ between an arbitrary feature map $X : \Omega \to \chi$ and a
label $L : \Omega \to \mathcal{L}$ valued in a finite measurable singleton space is always
finite. -/
theorem mutualInfoRV_ne_top_of_finite_label {Ω χ ℒ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ℒ] [Finite ℒ] [MeasurableSingletonClass ℒ]
    (X : Ω → χ) (L : Ω → ℒ) (P : Measure Ω) [IsProbabilityMeasure P] :
    mutualInfoRV X L P ≠ ∞ := by
  let _ : Fintype ℒ := Fintype.ofFinite ℒ
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mutualInfoRV_le_ofReal_log_card X L P)

/-- **Data processing inequality for deterministic feature projections**: applying any measurable
projection $\phi : \chi \to \zeta$ to $X$ cannot increase mutual information with any target random
variable $Y$, so $I_P(\phi(X); Y) \le I_P(X; Y)$. -/
theorem mutualInfoRV_comp_proj_le {Ω χ ζ 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ζ] [MeasurableSpace 𝒴]
    {X : Ω → χ} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    {ϕ : χ → ζ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hϕ : Measurable ϕ) :
    mutualInfoRV (ϕ ∘ X) Y P ≤ mutualInfoRV X Y P := by
  simpa only [Function.id_comp] using mutualInfoRV_comp_le hX hY hϕ measurable_id

/-- **Data processing inequality for `FeedforwardProj` networks**: passing embeddings $X$ through
any three-layer ReLU projection network `net` cannot increase mutual information with any target
random variable $Y$. -/
theorem FeedforwardProj.mutualInfoRV_eval_comp_le {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] {d₀ d₁ d₂ d₃ : ℕ} (net : FeedforwardProj d₀ d₁ d₂ d₃)
    {X : Ω → EuclideanSpace ℝ (Fin d₀)} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoRV (net.eval ∘ X) Y P ≤ mutualInfoRV X Y P :=
  mutualInfoRV_comp_proj_le hX hY net.measurable_eval

/-- Real-valued data processing inequality for finite-mutual-information targets: whenever
$I_P(X; Y) < \infty$, $(I_P(\phi(X); Y))_{\mathbb{R}} \le (I_P(X; Y))_{\mathbb{R}}$. -/
theorem toReal_mutualInfoRV_comp_proj_le {Ω χ ζ 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ζ] [MeasurableSpace 𝒴]
    {X : Ω → χ} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    {ϕ : χ → ζ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hϕ : Measurable ϕ)
    (hfin : mutualInfoRV X Y P ≠ ∞) :
    (mutualInfoRV (ϕ ∘ X) Y P).toReal ≤ (mutualInfoRV X Y P).toReal :=
  ENNReal.toReal_mono hfin (mutualInfoRV_comp_proj_le hX hY hϕ)

/-- Unconditional real-valued data processing inequality for finite semantic label spaces:
$(I_P(\phi(X); L))_{\mathbb{R}} \le (I_P(X; L))_{\mathbb{R}}$ without any finiteness hypothesis on
the continuous feature space $\chi$. -/
theorem toReal_mutualInfoRV_comp_proj_le_of_finite_label {Ω χ ζ ℒ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ζ] [MeasurableSpace ℒ] [Finite ℒ]
    [MeasurableSingletonClass ℒ] {X : Ω → χ} {L : Ω → ℒ} {P : Measure Ω}
    [IsProbabilityMeasure P] {ϕ : χ → ζ} (hX : AEMeasurable X P) (hL : AEMeasurable L P)
    (hϕ : Measurable ϕ) :
    (mutualInfoRV (ϕ ∘ X) L P).toReal ≤ (mutualInfoRV X L P).toReal :=
  toReal_mutualInfoRV_comp_proj_le hX hL hϕ (mutualInfoRV_ne_top_of_finite_label X L P)

/-- **Three-term variational-DPI privacy chain**: for any measurable projection $\phi : \chi \to
\zeta$ and any admissible critic class $\mathcal{F}$, the restricted Donsker--Varadhan estimate
satisfies $\hat{I}_{\mathcal{F}}(\phi(X); S) \le I_P(\phi(X); S) \le I_P(X; S)$. -/
theorem dvMIClassBound_le_mutualInfoRV_le_orig {Ω χ ζ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ζ] [MeasurableSpace 𝒮]
    {X : Ω → χ} {S : Ω → 𝒮} {P : Measure Ω} [IsProbabilityMeasure P] {ϕ : χ → ζ}
    {ℱ : Set (ζ × 𝒮 → ℝ)} (hX : AEMeasurable X P) (hS : AEMeasurable S P) (hϕ : Measurable ϕ)
    (hℱ : ∀ F ∈ ℱ, Integrable F (P.map fun ω ↦ (ϕ (X ω), S ω)) ∧
      Integrable (fun z ↦ exp (F z)) ((P.map (ϕ ∘ X)).prod (P.map S))) :
    dvMIClassBound (ϕ ∘ X) S P ℱ ≤ mutualInfoRV (ϕ ∘ X) S P ∧
      mutualInfoRV (ϕ ∘ X) S P ≤ mutualInfoRV X S P :=
  ⟨dvMIClassBound_le_mutualInfoRV (hϕ.comp_aemeasurable hX) hS hℱ,
    mutualInfoRV_comp_proj_le hX hS hϕ⟩

/-- Over the full admissible critic class of functions integrable under the joint law whose
exponential is integrable under the product of marginals, `dvMIClassBound` recovers `mutualInfoRV`
identically. -/
theorem dvMIClassBound_integrable_eq_mutualInfoRV {Ω ζ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ζ] [MeasurableSpace 𝒮] {Z : Ω → ζ} {S : Ω → 𝒮} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) (hS : AEMeasurable S P) :
    dvMIClassBound Z S P
      {F | Integrable F (P.map fun ω ↦ (Z ω, S ω)) ∧
        Integrable (fun z ↦ exp (F z)) ((P.map Z).prod (P.map S))} =
      mutualInfoRV Z S P := by
  refine le_antisymm (dvMIClassBound_le_mutualInfoRV hZ hS fun _ hF ↦ hF) ?_
  rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hZ hS,
    Measure.snd_map_prodMk₀ hZ hS,
    klDiv_eq_iSup_integrable_integral_sub_log_integral_exp, dvMIClassBound_def, dvClassBound_def]
  refine iSup₂_le fun F hF₁ ↦ iSup_le fun hF₂ ↦ ?_
  rw [← dvObjective_def]
  exact le_iSup
    (fun G : {F | Integrable F (P.map fun ω ↦ (Z ω, S ω)) ∧
      Integrable (fun z ↦ exp (F z)) ((P.map Z).prod (P.map S))} ↦
      ENNReal.ofReal (dvObjective (P.map fun ω ↦ (Z ω, S ω)) ((P.map Z).prod (P.map S)) G.1))
    ⟨F, hF₁, hF₂⟩

/-- **Zero-leakage minimax independence characterization**: whenever the critic class $\mathcal{F}$
is rich enough that $\hat{I}_{\mathcal{F}}(Z; S) = I_P(Z; S)$, the Donsker--Varadhan supremum
vanishes if and only if $Z$ and $S$ are statistically independent under $P$. -/
theorem indepFun_of_dvMIClassBound_eq_zero {Ω ζ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ζ] [MeasurableSpace 𝒮] {Z : Ω → ζ} {S : Ω → 𝒮} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Set (ζ × 𝒮 → ℝ)}
    (hZ : AEMeasurable Z P) (hS : AEMeasurable S P)
    (htight : dvMIClassBound Z S P ℱ = mutualInfoRV Z S P) :
    dvMIClassBound Z S P ℱ = 0 ↔ Z ⟂ᵢ[P] S := by
  rw [htight, mutualInfoRV_eq_zero_iff_indepFun hZ hS]

/-- **Adversary non-positivity under independence**: whenever $\phi(X)$ is independent of $S$ under
$P$, no admissible critic $F$ can extract a positive population Donsker--Varadhan objective:
$\mathrm{dvMIObj}(\phi(X), S, P, F) \le 0$. -/
theorem dvMIObj_le_zero_of_indepFun {Ω χ ζ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ζ] [MeasurableSpace 𝒮]
    {X : Ω → χ} {S : Ω → 𝒮} {P : Measure Ω} [IsProbabilityMeasure P] {ϕ : χ → ζ}
    {F : ζ × 𝒮 → ℝ} (hX : AEMeasurable X P) (hS : AEMeasurable S P) (hϕ : Measurable ϕ)
    (hind : (ϕ ∘ X) ⟂ᵢ[P] S)
    (hFJ : Integrable F (P.map fun ω ↦ (ϕ (X ω), S ω)))
    (hFM : Integrable (fun z ↦ exp (F z)) ((P.map (ϕ ∘ X)).prod (P.map S))) :
    dvMIObj (ϕ ∘ X) S P F ≤ 0 := by
  have hZ : AEMeasurable (ϕ ∘ X) P := hϕ.comp_aemeasurable hX
  have hlaw : P.map (fun ω ↦ (ϕ (X ω), S ω)) = (P.map (ϕ ∘ X)).prod (P.map S) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ hS).1 hind
  have hle := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hFJ hFM
  rw [hlaw, klDiv_self, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  rw [dvMIObj_def, dvObjective_def]
  change ∫ x, F x ∂(P.map fun ω ↦ (ϕ (X ω), S ω)) -
      log (∫ x, exp (F x) ∂((P.map (ϕ ∘ X)).prod (P.map S))) ≤ 0
  rw [hlaw]
  exact hle

/-- Under statistical independence $(\phi \circ X) \perp_P S$, the nonnegative clipped variational
signal `ENNReal.ofReal (dvMIObj (ϕ ∘ X) S P F)` vanishes identically for every admissible critic
$F$. -/
theorem ofReal_dvMIObj_eq_zero_of_indepFun {Ω χ ζ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ζ] [MeasurableSpace 𝒮]
    {X : Ω → χ} {S : Ω → 𝒮} {P : Measure Ω} [IsProbabilityMeasure P] {ϕ : χ → ζ}
    {F : ζ × 𝒮 → ℝ} (hX : AEMeasurable X P) (hS : AEMeasurable S P) (hϕ : Measurable ϕ)
    (hind : (ϕ ∘ X) ⟂ᵢ[P] S)
    (hFJ : Integrable F (P.map fun ω ↦ (ϕ (X ω), S ω)))
    (hFM : Integrable (fun z ↦ exp (F z)) ((P.map (ϕ ∘ X)).prod (P.map S))) :
    ENNReal.ofReal (dvMIObj (ϕ ∘ X) S P F) = 0 :=
  ENNReal.ofReal_eq_zero.2 (dvMIObj_le_zero_of_indepFun hX hS hϕ hind hFJ hFM)

/-- **Zero-signal guarantee against every two-hidden-layer ReLU `DVCriticNet`**: whenever
$(\phi \circ X) \perp_P S$ and the Euclidean representations $\phi(X)$ and $S$ are
almost-everywhere norm-bounded under $P$, every neural critic
`critic : DVCriticNet (d₁ + d₂) h₁ h₂` evaluated on the joint vector `concatEuclidean` satisfies
`dvMIObj (ϕ ∘ X) S P (fun z ↦ critic.eval (concatEuclidean z.1 z.2)) ≤ 0`. -/
theorem DVCriticNet.dvMIObj_le_zero_of_indepFun {Ω χ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] {d₁ d₂ h₁ h₂ : ℕ} (critic : DVCriticNet (d₁ + d₂) h₁ h₂)
    {X : Ω → χ} {S : Ω → EuclideanSpace ℝ (Fin d₂)} {P : Measure Ω}
    [IsProbabilityMeasure P] {ϕ : χ → EuclideanSpace ℝ (Fin d₁)}
    (hX : AEMeasurable X P) (hS : AEMeasurable S P) (hϕ : Measurable ϕ)
    (hbdd : ∃ R : ℝ, (∀ᵐ ω ∂P, ‖ϕ (X ω)‖ ≤ R) ∧ (∀ᵐ ω ∂P, ‖S ω‖ ≤ R))
    (hind : (ϕ ∘ X) ⟂ᵢ[P] S) :
    dvMIObj (ϕ ∘ X) S P (fun z ↦ critic.eval (concatEuclidean z.1 z.2)) ≤ 0 := by
  obtain ⟨hFJ, _, hFM⟩ :=
    critic.integrable_eval_concatEuclidean (hϕ.comp_aemeasurable hX) hS hbdd
  exact Papers.arxiv_2608_21380.dvMIObj_le_zero_of_indepFun hX hS hϕ hind hFJ hFM

end DataProcessingAndMinimax

/-! ### 2. Mini-Batch Label Shuffling via Derangements and Voxel-Level Independence -/

section BatchShufflingAndVoxelIndependence

/-- Every mini-batch size $n \ge 2$ admits a fixed-point-free permutation (derangement)
$\sigma \in \mathfrak{S}_n$ satisfying $\sigma(i) \ne i$ for all $i \in \{0, \dots, n - 1\}$,
realized explicitly by cyclic modular shift by $1$. -/
theorem exists_derangement_fin {n : ℕ} (hn : 2 ≤ n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, σ i ≠ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let σ : Equiv.Perm (Fin (m + 2)) :=
    { toFun := fun i ↦ i + 1
      invFun := fun i ↦ i - 1
      left_inv := fun i ↦ add_sub_cancel_right i 1
      right_inv := fun i ↦ sub_add_cancel i 1 }
  refine ⟨σ, fun i hfix ↦ ?_⟩
  have h1 : (1 : Fin (m + 2)) = 0 := by
    simpa only [σ, Equiv.coe_fn_mk, add_eq_left] using hfix
  exact absurd (congrArg Fin.val h1) (by simp)

private lemma map_pair_pi_eq_prod {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (i j : Fin n) (hij : j ≠ i) :
    (Measure.pi fun _ : Fin n ↦ P).map (fun ωs ↦ (ωs i, ωs j)) = P.prod P := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have hmeas : Measurable (fun ωs : Fin n → Ω ↦ (ωs i, ωs j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  rw [Measure.map_apply hmeas (hs.prod ht)]
  let rect : Fin n → Set Ω := fun k ↦ if k = i then s else if k = j then t else Set.univ
  have hpre : (fun ωs : Fin n → Ω ↦ (ωs i, ωs j)) ⁻¹' (s ×ˢ t) = Set.univ.pi rect := by
    ext ωs
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, rect]
    refine ⟨fun ⟨hsi, htj⟩ k ↦ ?_, fun hall ↦ ?_⟩
    · by_cases hki : k = i
      · subst hki; simp [hsi]
      · by_cases hkj : k = j
        · subst hkj; simp [hij, htj]
        · simp [hki, hkj]
    · have hi := hall i
      have hj := hall j
      simp only [↓reduceIte, hij] at hi hj
      exact ⟨hi, hj⟩
  rw [hpre, Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩)]
  have hrest : ∏ x ∈ (Finset.univ.erase i).erase j, P (rect x) = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
    have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
    simp [rect, hki, hkj]
  rw [hrest, one_mul]
  simp only [rect, ↓reduceIte, hij]
  exact mul_comm (P t) (P s)

/-- **Exact product-marginal law of in-batch shuffled pairs**: under an independent identically
distributed batch measure $\bigotimes_{k=0}^{n-1} P$, for any batch slot $i$ and any permutation
$\sigma$ with $\sigma(i) \ne i$, the shuffled feature-label pair
$(Z(\omega_i), Y(\omega_{\sigma(i)}))$ has pushforward law $(Z_\# P) \otimes (Y_\# P)$. -/
theorem map_shuffledPair_eq_prod {Ω ζ 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ]
    [MeasurableSpace 𝒴] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ζ} {Y : Ω → 𝒴}
    {n : ℕ} (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) (i : Fin n)
    (σ : Equiv.Perm (Fin n)) (hσ : σ i ≠ i) :
    (Measure.pi fun _ : Fin n ↦ P).map (fun ωs ↦ (Z (ωs i), Y (ωs (σ i)))) =
      (P.map Z).prod (P.map Y) := by
  let Q : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  let Z' : Ω → ζ := hZ.mk Z
  let Y' : Ω → 𝒴 := hY.mk Y
  have hZZ' : ∀ᵐ ωs ∂Q, Z (ωs i) = Z' (ωs i) := by
    have hae_map : Z =ᵐ[Q.map (Function.eval i)] Z' := by
      rw [(measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq]
      exact hZ.ae_eq_mk
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hae_map
  have hYY' : ∀ᵐ ωs ∂Q, Y (ωs (σ i)) = Y' (ωs (σ i)) := by
    have hae_map : Y =ᵐ[Q.map (Function.eval (σ i))] Y' := by
      rw [(measurePreserving_eval (fun _ : Fin n ↦ P) (σ i)).map_eq]
      exact hY.ae_eq_mk
    exact ae_of_ae_map (measurable_pi_apply (σ i)).aemeasurable hae_map
  have hae : (fun ωs : Fin n → Ω ↦ (Z (ωs i), Y (ωs (σ i)))) =ᵐ[Q]
      fun ωs ↦ (Z' (ωs i), Y' (ωs (σ i))) := by
    filter_upwards [hZZ', hYY'] with ωs h₁ h₂
    rw [h₁, h₂]
  have hcomp : (fun ωs : Fin n → Ω ↦ (Z' (ωs i), Y' (ωs (σ i)))) =
      Prod.map Z' Y' ∘ fun ωs ↦ (ωs i, ωs (σ i)) := rfl
  rw [Measure.map_congr hae, Measure.map_congr hZ.ae_eq_mk, Measure.map_congr hY.ae_eq_mk,
    hcomp, ← Measure.map_map (hZ.measurable_mk.prodMap hY.measurable_mk)
      ((measurable_pi_apply i).prodMk (measurable_pi_apply (σ i))),
    map_pair_pi_eq_prod P i (σ i) hσ,
    Measure.map_prod_map P P hZ.measurable_mk hY.measurable_mk]

/-- **Exact unbiasedness of the shuffled mini-batch partition function**: for any nonempty batch
size $n > 0$, any fixed-point-free batch permutation $\sigma$, and any critic $F$ with
$e^F \in L^1((Z_\# P) \otimes (Y_\# P))$, the expected empirical partition function over in-batch
label-shuffled pairs equals the exact population marginal integral
$\int e^{F(u)}\,d((Z_\# P) \otimes (Y_\# P))(u)$. -/
theorem integral_empPartFun_shuffled_eq {Ω ζ 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ζ] [MeasurableSpace 𝒴] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ζ} {Y : Ω → 𝒴} {F : ζ × 𝒴 → ℝ} {n : ℕ} (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i : Fin n, σ i ≠ i)
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P)
    (hexp : Integrable (fun u ↦ exp (F u)) ((P.map Z).prod (P.map Y))) :
    ∫ ωs, empPartFun F (fun i ↦ (Z (ωs i), Y (ωs (σ i)))) ∂(Measure.pi fun _ : Fin n ↦ P) =
      ∫ u, exp (F u) ∂((P.map Z).prod (P.map Y)) := by
  let Q : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  let pair : Fin n → (Fin n → Ω) → ζ × 𝒴 := fun i ωs ↦ (Z (ωs i), Y (ωs (σ i)))
  have hpair_meas : ∀ i : Fin n, AEMeasurable (pair i) Q := fun i ↦ by
    have hZ_i : AEMeasurable Z (Q.map (Function.eval i)) := by
      rw [(measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq]
      exact hZ
    have hY_σ : AEMeasurable Y (Q.map (Function.eval (σ i))) := by
      rw [(measurePreserving_eval (fun _ : Fin n ↦ P) (σ i)).map_eq]
      exact hY
    exact (hZ_i.comp_aemeasurable' (measurable_pi_apply i).aemeasurable).prodMk
      (hY_σ.comp_aemeasurable' (measurable_pi_apply (σ i)).aemeasurable)
  have hlaw : ∀ i : Fin n, Q.map (pair i) = (P.map Z).prod (P.map Y) :=
    fun i ↦ map_shuffledPair_eq_prod hZ hY i σ (hσ i)
  have hint_i : ∀ i : Fin n, Integrable (fun ωs ↦ exp (F (pair i ωs))) Q := fun i ↦ by
    have haesm : AEStronglyMeasurable (fun u ↦ exp (F u)) (Q.map (pair i)) := by
      rw [hlaw i]
      exact hexp.aestronglyMeasurable
    have hexp_i : Integrable (fun u ↦ exp (F u)) (Q.map (pair i)) := by
      rw [hlaw i]
      exact hexp
    exact (integrable_map_measure haesm (hpair_meas i)).1 hexp_i
  have heval_i : ∀ i : Fin n,
      ∫ ωs, exp (F (pair i ωs)) ∂Q = ∫ u, exp (F u) ∂((P.map Z).prod (P.map Y)) := fun i ↦ by
    have haesm : AEStronglyMeasurable (fun u ↦ exp (F u)) (Q.map (pair i)) := by
      rw [hlaw i]
      exact hexp.aestronglyMeasurable
    rw [← hlaw i]
    exact (integral_map (hpair_meas i) haesm).symm
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp_rw [empPartFun_def]
  rw [integral_div]
  change (∫ ωs, ∑ i : Fin n, exp (F (pair i ωs)) ∂Q) / (n : ℝ) = _
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  simp_rw [heval_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hn0]

private def piProdEquiv {ι : Type*} (ζ ℒ : ι → Type*) [∀ k, MeasurableSpace (ζ k)]
    [∀ k, MeasurableSpace (ℒ k)] :
    ((∀ k : ι, ζ k) × (∀ k : ι, ℒ k)) ≃ᵐ (∀ k : ι, ζ k × ℒ k) where
  toFun p k := (p.1 k, p.2 k)
  invFun f := (fun k ↦ (f k).1, fun k ↦ (f k).2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable fun p : (∀ k : ι, ζ k) × (∀ k : ι, ℒ k) ↦ fun k ↦ (p.1 k, p.2 k)
    fun_prop
  measurable_invFun := by
    change Measurable fun f : ∀ k : ι, ζ k × ℒ k ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2)
    fun_prop

private lemma map_piProdEquiv_prod_pi {ι : Type*} [Fintype ι] {ζ ℒ : ι → Type*}
    [∀ k, MeasurableSpace (ζ k)] [∀ k, MeasurableSpace (ℒ k)]
    (μ : ∀ k, Measure (ζ k)) (ν : ∀ k, Measure (ℒ k))
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (piProdEquiv ζ ℒ) =
      Measure.pi fun k ↦ (μ k).prod (ν k) := by
  symm
  refine Measure.pi_eq_generateFrom
    (C := fun k ↦ Set.image2 (· ×ˢ ·) {s : Set (ζ k) | MeasurableSet s}
      {t : Set (ℒ k) | MeasurableSet t})
    (fun _ ↦ generateFrom_prod) (fun _ ↦ isPiSystem_prod)
    (fun k ↦ (μ k).toFiniteSpanningSetsIn.prod (ν k).toFiniteSpanningSetsIn) ?_
  intro s hs
  choose A hA B hB hAB using hs
  have hpre : (piProdEquiv ζ ℒ) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi A) ×ˢ (Set.univ.pi B) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    simp_rw [← hAB]
    simp [piProdEquiv, forall_and]
  have hmeas_s : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.univ_pi fun k ↦ hAB k ▸ (hA k).prod (hB k)
  rw [Measure.map_apply (piProdEquiv ζ ℒ).measurable hmeas_s, hpre, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← hAB k, Measure.prod_prod]

private lemma klDiv_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- **Exact additive tensorization of joint voxel-batch mutual information**: across a finite batch
$\iota$ of independent voxels with laws $(P_k)_{k \in \iota}$, embeddings $Z_k$, and semantic
labels $L_k$, the joint mutual information between the batch embedding tuple and batch label tuple
equals the sum of the per-voxel mutual informations $\sum_{k \in \iota} I_{P_k}(Z_k; L_k)$. -/
theorem mutualInfoRV_pi_eq_sum {ι : Type*} [Fintype ι] {Ω ζ ℒ : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] [∀ k, MeasurableSpace (ζ k)] [∀ k, MeasurableSpace (ℒ k)]
    (P : ∀ k : ι, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    {Z : ∀ k : ι, Ω k → ζ k} {L : ∀ k : ι, Ω k → ℒ k}
    (hZ : ∀ k : ι, AEMeasurable (Z k) (P k)) (hL : ∀ k : ι, AEMeasurable (L k) (P k)) :
    mutualInfoRV (fun ω k ↦ Z k (ω k)) (fun ω k ↦ L k (ω k)) (Measure.pi P) =
      ∑ k : ι, mutualInfoRV (Z k) (L k) (P k) := by
  let e := piProdEquiv ζ ℒ
  let Z_tup : (∀ k, Ω k) → ∀ k, ζ k := fun ω k ↦ Z k (ω k)
  let L_tup : (∀ k, Ω k) → ∀ k, ℒ k := fun ω k ↦ L k (ω k)
  have hZ_tup : AEMeasurable Z_tup (Measure.pi P) := .of_eval fun k ↦ by
    have hk : AEMeasurable (Z k) ((Measure.pi P).map (Function.eval k)) := by
      rw [(measurePreserving_eval P k).map_eq]; exact hZ k
    exact hk.comp_aemeasurable' (measurable_pi_apply k).aemeasurable
  have hL_tup : AEMeasurable L_tup (Measure.pi P) := .of_eval fun k ↦ by
    have hk : AEMeasurable (L k) ((Measure.pi P).map (Function.eval k)) := by
      rw [(measurePreserving_eval P k).map_eq]; exact hL k
    exact hk.comp_aemeasurable' (measurable_pi_apply k).aemeasurable
  let ρ := (Measure.pi P).map fun ω ↦ (Z_tup ω, L_tup ω)
  let ρ_k : ∀ k : ι, Measure (ζ k × ℒ k) := fun k ↦ (P k).map fun ω_k ↦ (Z k ω_k, L k ω_k)
  have hρ_map : ρ.map e = Measure.pi ρ_k := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable (hZ_tup.prodMk hL_tup)]
    exact Measure.pi_map_pi fun k ↦ (hZ k).prodMk (hL k)
  have hfst : ρ.fst = Measure.pi fun k ↦ (P k).map (Z k) := by
    rw [Measure.fst_map_prodMk₀ hZ_tup hL_tup]
    exact Measure.pi_map_pi hZ
  have hsnd : ρ.snd = Measure.pi fun k ↦ (P k).map (L k) := by
    rw [Measure.snd_map_prodMk₀ hZ_tup hL_tup]
    exact Measure.pi_map_pi hL
  have hprod_map : (ρ.fst.prod ρ.snd).map e =
      Measure.pi fun k ↦ (ρ_k k).fst.prod (ρ_k k).snd := by
    rw [hfst, hsnd, map_piProdEquiv_prod_pi]
    congr 1
    funext k
    rw [Measure.fst_map_prodMk₀ (hZ k) (hL k), Measure.snd_map_prodMk₀ (hZ k) (hL k)]
  rw [mutualInfoRV_def]
  change mutualInfo ρ = _
  rw [mutualInfo_def, ← klDiv_map_equiv ρ (ρ.fst.prod ρ.snd) e, hρ_map, hprod_map,
    klDiv_pi_eq_multiInfo_add_sum (Measure.pi ρ_k) (fun k ↦ (ρ_k k).fst.prod (ρ_k k).snd),
    multiInfo_pi, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(measurePreserving_eval ρ_k k).map_eq, ← mutualInfo_def, ← mutualInfoRV_def]

/-- **Pooled identically distributed batch mutual information normalization**: when a nonempty
finite batch $\iota$ of voxels is drawn independently from a common voxel distribution $P_0$,
normalizing the joint batch mutual information by $|\iota|$ recovers the single-voxel mutual
information $I_{P_0}(\phi(X); L)$. -/
theorem mutualInfoRV_pi_const_div_card_eq {ι Ω χ ζ ℒ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] [MeasurableSpace χ] [MeasurableSpace ζ] [MeasurableSpace ℒ]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {X : Ω → χ} {L : Ω → ℒ} {ϕ : χ → ζ}
    (hX : AEMeasurable X P₀) (hL : AEMeasurable L P₀) (hϕ : Measurable ϕ) :
    mutualInfoRV (fun (ω : ι → Ω) (k : ι) ↦ ϕ (X (ω k))) (fun ω k ↦ L (ω k))
      (Measure.pi fun _ : ι ↦ P₀) / (Fintype.card ι : ℝ≥0∞) =
      mutualInfoRV (ϕ ∘ X) L P₀ := by
  have hZ : AEMeasurable (ϕ ∘ X) P₀ := hϕ.comp_aemeasurable hX
  have hsum := mutualInfoRV_pi_eq_sum (fun _ : ι ↦ P₀)
    (Z := fun _ ↦ ϕ ∘ X) (L := fun _ ↦ L) (fun _ ↦ hZ) (fun _ ↦ hL)
  change mutualInfoRV (fun ω k ↦ (ϕ ∘ X) (ω k)) (fun ω k ↦ L (ω k))
      (Measure.pi fun _ : ι ↦ P₀) / (Fintype.card ι : ℝ≥0∞) = _
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv, mul_right_comm,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]

/-- **Pooled mini-batch critic-class averaging identity**: averaging per-voxel Donsker--Varadhan
suprema across a nonempty identically distributed voxel batch $\iota$ recovers the common
single-voxel bound $\hat{I}_{\mathcal{F}}(\phi(X); L)$. -/
theorem sum_dvMIClassBound_div_card_eq {ι Ω χ ζ ℒ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] [MeasurableSpace ζ] [MeasurableSpace ℒ]
    (X : Ω → χ) (L : Ω → ℒ) (P₀ : Measure Ω) (ϕ : χ → ζ) (ℱ : Set (ζ × ℒ → ℝ)) :
    (∑ _k : ι, dvMIClassBound (ϕ ∘ X) L P₀ ℱ) / (Fintype.card ι : ℝ≥0∞) =
      dvMIClassBound (ϕ ∘ X) L P₀ ℱ := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv, mul_right_comm,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]

/-- **Pooled mini-batch population DV objective averaging identity**: averaging per-voxel
Donsker--Varadhan critic evaluations across a nonempty identically distributed voxel batch $\iota$
equals the single-voxel population objective $\mathrm{dvMIObj}(\phi(X), L, P_0, F)$. -/
theorem sum_dvMIObj_div_card_eq {ι Ω χ ζ ℒ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] [MeasurableSpace ζ] [MeasurableSpace ℒ]
    (X : Ω → χ) (L : Ω → ℒ) (P₀ : Measure Ω) (ϕ : χ → ζ) (F : ζ × ℒ → ℝ) :
    (∑ _k : ι, dvMIObj (ϕ ∘ X) L P₀ F) / (Fintype.card ι : ℝ) =
      dvMIObj (ϕ ∘ X) L P₀ F := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

end BatchShufflingAndVoxelIndependence

/-! ### 3. Rate-Utility-Privacy Pareto Optimality and ReLU MLP Subspace Disentanglement -/

section ParetoAndSubspaceDisentanglement

private lemma ereal_mul_ennreal_mono_left {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (x : ℝ≥0∞) :
    (c₁ : EReal) * (x : EReal) ≤ (c₂ : EReal) * (x : EReal) := by
  cases x with
  | top =>
    rcases lt_trichotomy c₁ 0 with hc₁ | rfl | hc₁
    · rw [EReal.coe_ennreal_top, EReal.coe_mul_top_of_neg hc₁]
      exact bot_le
    · rw [EReal.coe_ennreal_top, EReal.coe_zero, zero_mul]
      rcases hc.eq_or_lt with rfl | hc₂
      · rw [EReal.coe_zero, zero_mul]
      · rw [EReal.coe_mul_top_of_pos hc₂]
        exact le_top
    · rw [EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hc₁,
        EReal.coe_mul_top_of_pos (hc₁.trans_le hc)]
  | coe r =>
    rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_right hc r.coe_nonneg

private lemma ereal_mul_ennreal_mono_right {c : ℝ} (hc : 0 ≤ c) {x y : ℝ≥0∞} (hxy : x ≤ y) :
    (c : EReal) * (x : EReal) ≤ (c : EReal) * (y : EReal) := by
  let c' : ℝ≥0 := ⟨c, hc⟩
  have hc_eq : (c : EReal) = ((c' : ℝ≥0∞) : EReal) :=
    (EReal.coe_nnreal_eq_coe_real c').symm
  rw [hc_eq, ← EReal.coe_ennreal_mul, ← EReal.coe_ennreal_mul,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  gcongr

/-- For finite semantic label alphabets $\mathcal{L}$ and $\mathcal{S}$ under a probability measure
$P$, both mutual information terms are finite and `utilityPrivacyObjective` equals the real
coercion of $\lambda\,(I_P(\phi(X); L))_{\mathbb{R}} - \mu\,(I_P(\phi(X); S))_{\mathbb{R}}$. -/
theorem utilityPrivacyObjective_eq_coe_of_finite_labels {Ω χ ζ ℒ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ζ] [MeasurableSpace ℒ] [MeasurableSpace 𝒮]
    [Finite ℒ] [MeasurableSingletonClass ℒ] [Finite 𝒮] [MeasurableSingletonClass 𝒮]
    (lam μ : ℝ) (X : Ω → χ) (L : Ω → ℒ) (S : Ω → 𝒮) (P : Measure Ω) [IsProbabilityMeasure P]
    (ϕ : χ → ζ) :
    utilityPrivacyObjective lam μ X L S P ϕ =
      ((lam * (mutualInfoRV (ϕ ∘ X) L P).toReal -
        μ * (mutualInfoRV (ϕ ∘ X) S P).toReal : ℝ) : EReal) :=
  utilityPrivacyObjective_eq_coe_of_ne_top
    (mutualInfoRV_ne_top_of_finite_label (ϕ ∘ X) L P)
    (mutualInfoRV_ne_top_of_finite_label (ϕ ∘ X) S P)

/-- **Global upper bound on `utilityPrivacyObjective`**: for nonnegative trade-off weights
$\lambda, \mu \ge 0$ and arbitrary measurable spaces $\mathcal{L}, \mathcal{S}$ (discrete or
continuous), no measurable projection $\phi : \chi \to \zeta$ can exceed $\lambda\,I_P(X; L)$ in
$[-\infty, +\infty]$. -/
theorem utilityPrivacyObjective_le_orig_utility {Ω χ ζ ℒ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ζ] [MeasurableSpace ℒ] [MeasurableSpace 𝒮]
    {lam μ : ℝ} {X : Ω → χ} {L : Ω → ℒ} {S : Ω → 𝒮}
    {P : Measure Ω} [IsProbabilityMeasure P] {ϕ : χ → ζ}
    (hX : AEMeasurable X P) (hL : AEMeasurable L P) (hϕ : Measurable ϕ)
    (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    utilityPrivacyObjective lam μ X L S P ϕ ≤
      (lam : EReal) * (mutualInfoRV X L P : EReal) := by
  rw [utilityPrivacyObjective_def, ← sub_zero ((lam : EReal) * (mutualInfoRV X L P : EReal))]
  refine EReal.sub_le_sub
    (ereal_mul_ennreal_mono_right hlam (mutualInfoRV_comp_proj_le hX hL hϕ)) ?_
  exact EReal.mul_nonneg (EReal.coe_nonneg.2 hμ) (EReal.coe_ennreal_nonneg _)

/-- **Exact attainment of the utility-privacy Pareto upper bound**: for strictly positive weights
$\lambda > 0$ and $\mu > 0$, any finite public label alphabet $\mathcal{L}$, and any measurable
sensitive attribute space $\mathcal{S}$ (discrete or continuous), a measurable projection $\phi$
attains $\lambda\,I_P(X; L)$ if and only if $\phi(X)$ retains all task mutual information
$I_P(\phi(X); L) = I_P(X; L)$ while achieving exact statistical independence $\phi(X) \perp_P S$
(with any infinite sensitive leakage $I_P(\phi(X); S) = \infty$ mapped to $-\infty$). -/
theorem utilityPrivacyObjective_eq_orig_utility_iff {Ω χ ζ ℒ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ζ] [MeasurableSpace ℒ] [MeasurableSpace 𝒮]
    [Finite ℒ] [MeasurableSingletonClass ℒ]
    {lam μ : ℝ} {X : Ω → χ} {L : Ω → ℒ} {S : Ω → 𝒮} {P : Measure Ω} [IsProbabilityMeasure P]
    {ϕ : χ → ζ} (hX : AEMeasurable X P) (hL : AEMeasurable L P) (hS : AEMeasurable S P)
    (hϕ : Measurable ϕ) (hlam : 0 < lam) (hμ : 0 < μ) :
    utilityPrivacyObjective lam μ X L S P ϕ =
        (lam : EReal) * (mutualInfoRV X L P : EReal) ↔
      mutualInfoRV (ϕ ∘ X) L P = mutualInfoRV X L P ∧ (ϕ ∘ X) ⟂ᵢ[P] S := by
  have hZ : AEMeasurable (ϕ ∘ X) P := hϕ.comp_aemeasurable hX
  have hXL_fin : mutualInfoRV X L P ≠ ∞ := mutualInfoRV_ne_top_of_finite_label X L P
  have hZL_fin : mutualInfoRV (ϕ ∘ X) L P ≠ ∞ :=
    mutualInfoRV_ne_top_of_finite_label (ϕ ∘ X) L P
  have hrhs : (lam : EReal) * (mutualInfoRV X L P : EReal) =
      ((lam * (mutualInfoRV X L P).toReal : ℝ) : EReal) := by
    rw [← EReal.coe_ennreal_toReal hXL_fin, EReal.coe_mul]
  refine ⟨fun heq ↦ ?_, fun ⟨hutil, hind⟩ ↦ ?_⟩
  · by_cases hS_top : mutualInfoRV (ϕ ∘ X) S P = ∞
    · rw [utilityPrivacyObjective_eq_bot_of_privacy_top hZL_fin hμ hS_top, hrhs] at heq
      exact absurd heq.symm (EReal.coe_ne_bot _)
    · rw [utilityPrivacyObjective_eq_coe_of_ne_top hZL_fin hS_top, hrhs,
        EReal.coe_eq_coe_iff] at heq
      have hdpi : (mutualInfoRV (ϕ ∘ X) L P).toReal ≤ (mutualInfoRV X L P).toReal :=
        toReal_mutualInfoRV_comp_proj_le_of_finite_label hX hL hϕ
      have hS_nn : 0 ≤ (mutualInfoRV (ϕ ∘ X) S P).toReal := ENNReal.toReal_nonneg
      have hgap_util :
          0 ≤ lam * ((mutualInfoRV X L P).toReal - (mutualInfoRV (ϕ ∘ X) L P).toReal) :=
        mul_nonneg hlam.le (sub_nonneg.2 hdpi)
      have hgap_priv : 0 ≤ μ * (mutualInfoRV (ϕ ∘ X) S P).toReal := mul_nonneg hμ.le hS_nn
      have hutil_toReal : (mutualInfoRV (ϕ ∘ X) L P).toReal = (mutualInfoRV X L P).toReal := by
        have h0 :
            lam * ((mutualInfoRV X L P).toReal - (mutualInfoRV (ϕ ∘ X) L P).toReal) = 0 := by
          linarith
        rcases mul_eq_zero.1 h0 with hlam0 | hsub0
        · exact absurd hlam0 hlam.ne'
        · linarith
      have hpriv_toReal : (mutualInfoRV (ϕ ∘ X) S P).toReal = 0 := by
        have h0 : μ * (mutualInfoRV (ϕ ∘ X) S P).toReal = 0 := by linarith
        exact (mul_eq_zero.1 h0).resolve_left hμ.ne'
      have hutil_eq : mutualInfoRV (ϕ ∘ X) L P = mutualInfoRV X L P :=
        EReal.coe_ennreal_injective (by
          rw [← EReal.coe_ennreal_toReal hZL_fin, ← EReal.coe_ennreal_toReal hXL_fin, hutil_toReal])
      have hpriv_zero : mutualInfoRV (ϕ ∘ X) S P = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).1 hpriv_toReal).resolve_right hS_top
      exact ⟨hutil_eq, (mutualInfoRV_eq_zero_iff_indepFun hZ hS).1 hpriv_zero⟩
  · have hpriv_zero : mutualInfoRV (ϕ ∘ X) S P = 0 :=
      (mutualInfoRV_eq_zero_iff_indepFun hZ hS).2 hind
    rw [utilityPrivacyObjective_def, hutil, hpriv_zero, EReal.coe_ennreal_zero, mul_zero,
      sub_zero]

/-- **Pareto weight monotonicity of `roboShapeObjective`**: increasing the compression-rate weight
$\gamma_1 \le \gamma_2$ and task-utility weight $\lambda_1 \le \lambda_2$ while decreasing the
privacy penalty $\mu_2 \le \mu_1$ monotonically increases `roboShapeObjective` in `EReal` (under
`EReal`'s convention `⊤ - ⊤ = ⊥` if both positive rate/utility and privacy terms are simultaneously
`+∞`; whenever $\mathcal{S}$ is a finite measurable singleton space under a probability measure $P$,
$I_P(\phi(X); S) < \infty$ so no $\infty - \infty$ indeterminacy arises). -/
theorem roboShapeObjective_mono_weights {Ω χ ζ ℒ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ζ] [MeasurableSpace ℒ] [MeasurableSpace 𝒮]
    {γ₁ γ₂ lam₁ lam₂ μ₁ μ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (hlam : lam₁ ≤ lam₂) (hμ : μ₂ ≤ μ₁)
    (X : Ω → χ) (L : Ω → ℒ) (S : Ω → 𝒮) (P : Measure Ω) (ϕ : χ → ζ) :
    roboShapeObjective γ₁ lam₁ μ₁ X L S P ϕ ≤ roboShapeObjective γ₂ lam₂ μ₂ X L S P ϕ := by
  rw [roboShapeObjective_def, roboShapeObjective_def]
  exact EReal.sub_le_sub
    (add_le_add (ereal_mul_ennreal_mono_left hγ _) (ereal_mul_ennreal_mono_left hlam _))
    (ereal_mul_ennreal_mono_left hμ _)

/-- **Uniform Pareto optimality across the rate-agnostic trade-off cone**: for arbitrary measurable
spaces $\mathcal{L}$ and $\mathcal{S}$ (discrete or continuous), any projection $\phi_0$ that
preserves full task mutual information $I_P(\phi_0(X); L) = I_P(X; L)$ and achieves
$\phi_0(X) \perp_P S$ simultaneously maximizes `roboShapeObjective 0 lam μ X L S P` over every
measurable competitor $\psi : \chi \to \zeta'$ across all nonnegative hyperparameter pairs
$\lambda, \mu \ge 0$, attaining objective value $\lambda\,I_P(X; L)$ independent of $\mu$. -/
theorem roboShapeObjective_zero_rate_global_max {Ω χ ζ ζ' ℒ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] [MeasurableSpace ζ] [MeasurableSpace ζ'] [MeasurableSpace ℒ]
    [MeasurableSpace 𝒮]
    {lam μ : ℝ} {X : Ω → χ} {L : Ω → ℒ} {S : Ω → 𝒮} {P : Measure Ω} [IsProbabilityMeasure P]
    {ϕ₀ : χ → ζ} {ψ : χ → ζ'}
    (hX : AEMeasurable X P) (hL : AEMeasurable L P) (hS : AEMeasurable S P)
    (hϕ₀ : Measurable ϕ₀) (hψ : Measurable ψ)
    (hutil : mutualInfoRV (ϕ₀ ∘ X) L P = mutualInfoRV X L P) (hind : (ϕ₀ ∘ X) ⟂ᵢ[P] S)
    (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    roboShapeObjective 0 lam μ X L S P ϕ₀ = (lam : EReal) * (mutualInfoRV X L P : EReal) ∧
      roboShapeObjective 0 lam μ X L S P ψ ≤ roboShapeObjective 0 lam μ X L S P ϕ₀ := by
  have hpriv₀ : mutualInfoRV (ϕ₀ ∘ X) S P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun (hϕ₀.comp_aemeasurable hX) hS).2 hind
  have hval : roboShapeObjective 0 lam μ X L S P ϕ₀ =
      (lam : EReal) * (mutualInfoRV X L P : EReal) := by
    rw [roboShapeObjective_zero_rate, utilityPrivacyObjective_def, hutil, hpriv₀,
      EReal.coe_ennreal_zero, mul_zero, sub_zero]
  refine ⟨hval, ?_⟩
  rw [roboShapeObjective_zero_rate, hval]
  exact utilityPrivacyObjective_le_orig_utility hX hL hψ hlam hμ

/-- Explicit $172{,}480$-parameter three-layer ReLU projection network
`FeedforwardProj sonataDim 256 128 roboShapeDim` ($512 \to 256 \to 128 \to 64$) realizing an
arbitrary linear subspace projection matrix $W \in \mathbb{R}^{64 \times 512}$ via positive and
negative ReLU channel splitting (`FeedforwardProj.ofAffine`). -/
noncomputable def subspaceProjNet
    (W : Matrix (Fin roboShapeDim) (Fin sonataDim) ℝ) :
    FeedforwardProj sonataDim 256 128 roboShapeDim :=
  FeedforwardProj.ofAffine ⟨W, 0⟩ (by rw [roboShapeDim_def]; omega) (by rw [roboShapeDim_def])

/-- Definitional unfolding of `subspaceProjNet` via `FeedforwardProj.ofAffine`. -/
theorem subspaceProjNet_def (W : Matrix (Fin roboShapeDim) (Fin sonataDim) ℝ) :
    subspaceProjNet W =
      FeedforwardProj.ofAffine ⟨W, 0⟩ (by rw [roboShapeDim_def]; omega)
        (by rw [roboShapeDim_def]) :=
  (rfl)

/-- Forward evaluation of `subspaceProjNet W` applies the exact linear map $x \mapsto W x$ on all of
`EuclideanSpace ℝ (Fin sonataDim)`. -/
@[simp, grind =]
theorem subspaceProjNet_eval (W : Matrix (Fin roboShapeDim) (Fin sonataDim) ℝ)
    (x : EuclideanSpace ℝ (Fin sonataDim)) :
    (subspaceProjNet W).eval x = WithLp.toLp 2 (W *ᵥ x.ofLp) := by
  rw [subspaceProjNet_def, FeedforwardProj.eval_ofAffine, AffineLayer.eval_def, add_zero]

private lemma mutualInfoRV_pair_indep_eq {Ω α β ℒ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace ℒ]
    {U : Ω → α} {V : Ω → β} {L : Ω → ℒ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hL : AEMeasurable L P)
    (hUVL : (fun ω ↦ (U ω, L ω)) ⟂ᵢ[P] V) :
    mutualInfoRV (fun ω ↦ (U ω, V ω)) L P = mutualInfoRV U L P := by
  let e₁ : ((α × ℒ) × β) ≃ᵐ (α × (ℒ × β)) := MeasurableEquiv.prodAssoc
  let e₂ : (α × (ℒ × β)) ≃ᵐ (α × (β × ℒ)) :=
    (MeasurableEquiv.refl α).prodCongr MeasurableEquiv.prodComm
  let e₃ : (α × (β × ℒ)) ≃ᵐ ((α × β) × ℒ) := MeasurableEquiv.prodAssoc.symm
  let e : ((α × ℒ) × β) ≃ᵐ ((α × β) × ℒ) := (e₁.trans e₂).trans e₃
  have hUL : AEMeasurable (fun ω ↦ (U ω, L ω)) P := hU.prodMk hL
  have hUV_indep : U ⟂ᵢ[P] V := hUVL.comp measurable_fst measurable_id
  let ρ_UL := P.map fun ω ↦ (U ω, L ω)
  let μ_U := P.map U
  let μ_V := P.map V
  let μ_L := P.map L
  have hjoint_ULV : P.map (fun ω ↦ ((U ω, L ω), V ω)) = ρ_UL.prod μ_V :=
    (indepFun_iff_map_prod_eq_prod_map_map hUL hV).1 hUVL
  have hjoint_UV : P.map (fun ω ↦ (U ω, V ω)) = μ_U.prod μ_V :=
    (indepFun_iff_map_prod_eq_prod_map_map hU hV).1 hUV_indep
  have hjoint_map : P.map (fun ω ↦ ((U ω, V ω), L ω)) = (ρ_UL.prod μ_V).map e := by
    rw [← hjoint_ULV, AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      (hUL.prodMk hV)]
    rfl
  have hprod_map : ((μ_U.prod μ_V).prod μ_L) = ((μ_U.prod μ_L).prod μ_V).map e := by
    have he_comp : (e : ((α × ℒ) × β) → ((α × β) × ℒ)) = e₃ ∘ e₂ ∘ e₁ := rfl
    have he₂_eq : (e₂ : (α × (ℒ × β)) → (α × (β × ℒ))) = Prod.map id Prod.swap := rfl
    rw [he_comp, ← Measure.map_map e₃.measurable (e₂.measurable.comp e₁.measurable),
      ← Measure.map_map e₂.measurable e₁.measurable, Measure.prodAssoc_prod,
      he₂_eq, ← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id,
      Measure.prod_swap]
    have hassoc : ((μ_U.prod μ_V).prod μ_L).map MeasurableEquiv.prodAssoc =
        μ_U.prod (μ_V.prod μ_L) := Measure.prodAssoc_prod
    rw [← hassoc]
    exact (MeasurableEquiv.map_symm_map MeasurableEquiv.prodAssoc).symm
  have hUV : AEMeasurable (fun ω ↦ (U ω, V ω)) P := hU.prodMk hV
  rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hUV hL,
    Measure.snd_map_prodMk₀ hUV hL, hjoint_UV, hjoint_map, hprod_map,
    klDiv_map_equiv (ρ_UL.prod μ_V) ((μ_U.prod μ_L).prod μ_V) e,
    Measure.klDiv_prod_left, measure_univ, one_mul, mutualInfoRV_def, mutualInfo_def,
    Measure.fst_map_prodMk₀ hU hL, Measure.snd_map_prodMk₀ hU hL]

private lemma measurable_linearAdd {d₀ d₁ d₂ : ℕ}
    (A₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (A₂ : Matrix (Fin d₀) (Fin d₂) ℝ) :
    Measurable fun uv : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      WithLp.toLp 2 (A₁ *ᵥ uv.1.ofLp + A₂ *ᵥ uv.2.ofLp) := by
  let l₁ : EuclideanSpace ℝ (Fin d₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin d₀) :=
    (WithLp.linearEquiv 2 ℝ (Fin d₀ → ℝ)).symm.toLinearMap.comp
      (A₁.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin d₁ → ℝ)).toLinearMap)
  let l₂ : EuclideanSpace ℝ (Fin d₂) →ₗ[ℝ] EuclideanSpace ℝ (Fin d₀) :=
    (WithLp.linearEquiv 2 ℝ (Fin d₀ → ℝ)).symm.toLinearMap.comp
      (A₂.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin d₂ → ℝ)).toLinearMap)
  exact ((l₁.toContinuousLinearMap.continuous.comp continuous_fst).add
    (l₂.toContinuousLinearMap.continuous.comp continuous_snd)).measurable

/-- **Separable-subspace disentanglement by the $512 \to 256 \to 128 \to 64$ ReLU MLP**: when a
512-dimensional voxel embedding decomposes as $X(\omega) = A_{\mathrm{task}} U(\omega) +
A_{\mathrm{priv}} V(\omega)$ into linearly separable task and private subspaces
($W A_{\mathrm{task}} = I_{64}$ and $W A_{\mathrm{priv}} = 0$) with $(U, L) \perp_P V$ and
$U \perp_P S$, the explicit $172{,}480$-parameter ReLU network `subspaceProjNet W` recovers $U$
identically, retains $100\%$ of task mutual information $I_P(\phi_\Theta(X); L) = I_P(X; L)$, and
achieves exact zero sensitive leakage $\phi_\Theta(X) \perp_P S$ ($I_P(\phi_\Theta(X); S) = 0$). -/
theorem subspaceProjNet_disentangles {Ω ℒ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ℒ] [MeasurableSpace 𝒮] {dPriv : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin sonataDim)}
    {U : Ω → EuclideanSpace ℝ (Fin roboShapeDim)}
    {V : Ω → EuclideanSpace ℝ (Fin dPriv)}
    {L : Ω → ℒ} {S : Ω → 𝒮}
    {A_task : Matrix (Fin sonataDim) (Fin roboShapeDim) ℝ}
    {A_priv : Matrix (Fin sonataDim) (Fin dPriv) ℝ}
    {W : Matrix (Fin roboShapeDim) (Fin sonataDim) ℝ}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hL : AEMeasurable L P) (hS : AEMeasurable S P)
    (hX_decomp : ∀ ω, X ω = WithLp.toLp 2 (A_task *ᵥ (U ω).ofLp + A_priv *ᵥ (V ω).ofLp))
    (hW_task : W * A_task = 1) (hW_priv : W * A_priv = 0)
    (hUVL : (fun ω ↦ (U ω, L ω)) ⟂ᵢ[P] V) (hUS : U ⟂ᵢ[P] S) :
    ((subspaceProjNet W).eval ∘ X = U) ∧
      mutualInfoRV ((subspaceProjNet W).eval ∘ X) L P = mutualInfoRV X L P ∧
      ((subspaceProjNet W).eval ∘ X) ⟂ᵢ[P] S ∧
      mutualInfoRV ((subspaceProjNet W).eval ∘ X) S P = 0 := by
  have hcomp_eq : (subspaceProjNet W).eval ∘ X = U := by
    funext ω
    ext k
    simp only [Function.comp_apply, subspaceProjNet_eval, hX_decomp ω, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, hW_task, hW_priv, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
  let mix : EuclideanSpace ℝ (Fin roboShapeDim) × EuclideanSpace ℝ (Fin dPriv) →
      EuclideanSpace ℝ (Fin sonataDim) :=
    fun uv ↦ WithLp.toLp 2 (A_task *ᵥ uv.1.ofLp + A_priv *ᵥ uv.2.ofLp)
  have hmix_meas : Measurable mix := measurable_linearAdd A_task A_priv
  have hX_mix : X = mix ∘ fun ω ↦ (U ω, V ω) := funext hX_decomp
  have hX_meas : AEMeasurable X P := hX_mix ▸ hmix_meas.comp_aemeasurable (hU.prodMk hV)
  have hmi_le : mutualInfoRV U L P ≤ mutualInfoRV X L P := by
    rw [← hcomp_eq]
    exact (subspaceProjNet W).mutualInfoRV_eval_comp_le hX_meas hL
  have hmi_ge : mutualInfoRV X L P ≤ mutualInfoRV U L P := by
    calc mutualInfoRV X L P
        = mutualInfoRV (mix ∘ fun ω ↦ (U ω, V ω)) L P := by rw [← hX_mix]
      _ ≤ mutualInfoRV (fun ω ↦ (U ω, V ω)) L P :=
          mutualInfoRV_comp_proj_le (hU.prodMk hV) hL hmix_meas
      _ = mutualInfoRV U L P := mutualInfoRV_pair_indep_eq hU hV hL hUVL
  have hind_net : ((subspaceProjNet W).eval ∘ X) ⟂ᵢ[P] S := hcomp_eq.symm ▸ hUS
  exact ⟨hcomp_eq, hcomp_eq ▸ le_antisymm hmi_le hmi_ge, hind_net,
    (mutualInfoRV_eq_zero_iff_indepFun (hcomp_eq ▸ hU) hS).2 hind_net⟩

/-- **Global optimality of `subspaceProjNet W` over all measurable representations**: under the
separable-subspace conditions of `subspaceProjNet_disentangles` for arbitrary measurable label and
sensitive-attribute spaces $\mathcal{L}, \mathcal{S}$ (discrete or continuous), `subspaceProjNet W`
globally maximizes `utilityPrivacyObjective lam μ X L S P` (`roboShapeObjective 0 lam μ X L S P`)
over every measurable mapping $\psi : \mathbb{R}^{512} \to \zeta$ into any measurable space $\zeta$
for all $\lambda, \mu \ge 0$. -/
theorem subspaceProjNet_maximizes_utilityPrivacyObjective {Ω ζ ℒ 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ζ] [MeasurableSpace ℒ] [MeasurableSpace 𝒮] {dPriv : ℕ} {lam μ : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin sonataDim)}
    {U : Ω → EuclideanSpace ℝ (Fin roboShapeDim)}
    {V : Ω → EuclideanSpace ℝ (Fin dPriv)}
    {L : Ω → ℒ} {S : Ω → 𝒮}
    {A_task : Matrix (Fin sonataDim) (Fin roboShapeDim) ℝ}
    {A_priv : Matrix (Fin sonataDim) (Fin dPriv) ℝ}
    {W : Matrix (Fin roboShapeDim) (Fin sonataDim) ℝ}
    {ψ : EuclideanSpace ℝ (Fin sonataDim) → ζ}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hL : AEMeasurable L P) (hS : AEMeasurable S P)
    (hX_decomp : ∀ ω, X ω = WithLp.toLp 2 (A_task *ᵥ (U ω).ofLp + A_priv *ᵥ (V ω).ofLp))
    (hW_task : W * A_task = 1) (hW_priv : W * A_priv = 0)
    (hUVL : (fun ω ↦ (U ω, L ω)) ⟂ᵢ[P] V) (hUS : U ⟂ᵢ[P] S)
    (hψ : Measurable ψ) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    utilityPrivacyObjective lam μ X L S P ψ ≤
      utilityPrivacyObjective lam μ X L S P (subspaceProjNet W).eval := by
  obtain ⟨_, hutil, hind, _⟩ :=
    subspaceProjNet_disentangles hU hV hL hS hX_decomp hW_task hW_priv hUVL hUS
  have hX : AEMeasurable X P :=
    (funext hX_decomp :
      X = (fun uv : EuclideanSpace ℝ (Fin roboShapeDim) × EuclideanSpace ℝ (Fin dPriv) ↦
        WithLp.toLp 2 (A_task *ᵥ uv.1.ofLp + A_priv *ᵥ uv.2.ofLp)) ∘ fun ω ↦ (U ω, V ω)) ▸
      (measurable_linearAdd A_task A_priv).comp_aemeasurable (hU.prodMk hV)
  have hmax := roboShapeObjective_zero_rate_global_max hX hL hS (subspaceProjNet W).measurable_eval
    hψ hutil hind hlam hμ
  simpa only [roboShapeObjective_zero_rate] using hmax.2

/-- **Strict superiority of `subspaceProjNet W` over infinite-leakage representations**: under the
separable-subspace conditions of `subspaceProjNet_disentangles` with finite task mutual information
$I_P(X; L) < \infty$ and positive privacy weight $\mu > 0$, any measurable representation $\psi$
with infinite sensitive leakage $I_P(\psi(X); S) = \infty$ (such as $\psi = \mathrm{id}$ on a
continuous sensitive attribute) receives objective value $-\infty$ (`⊥`) and is strictly dominated
by `subspaceProjNet W` for every $\lambda \in \mathbb{R}$. -/
theorem subspaceProjNet_strictly_beats_infinite_privacy_leakage {Ω ζ ℒ 𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ζ] [MeasurableSpace ℒ] [MeasurableSpace 𝒮]
    {dPriv : ℕ} (lam : ℝ) {μ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin sonataDim)}
    {U : Ω → EuclideanSpace ℝ (Fin roboShapeDim)}
    {V : Ω → EuclideanSpace ℝ (Fin dPriv)}
    {L : Ω → ℒ} {S : Ω → 𝒮}
    {A_task : Matrix (Fin sonataDim) (Fin roboShapeDim) ℝ}
    {A_priv : Matrix (Fin sonataDim) (Fin dPriv) ℝ}
    {W : Matrix (Fin roboShapeDim) (Fin sonataDim) ℝ}
    {ψ : EuclideanSpace ℝ (Fin sonataDim) → ζ}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hL : AEMeasurable L P) (hS : AEMeasurable S P)
    (hX_decomp : ∀ ω, X ω = WithLp.toLp 2 (A_task *ᵥ (U ω).ofLp + A_priv *ᵥ (V ω).ofLp))
    (hW_task : W * A_task = 1) (hW_priv : W * A_priv = 0)
    (hUVL : (fun ω ↦ (U ω, L ω)) ⟂ᵢ[P] V) (hUS : U ⟂ᵢ[P] S)
    (hψ : Measurable ψ) (hXL_fin : mutualInfoRV X L P ≠ ∞) (hμ : 0 < μ)
    (hS_top : mutualInfoRV (ψ ∘ X) S P = ∞) :
    utilityPrivacyObjective lam μ X L S P ψ = ⊥ ∧
      utilityPrivacyObjective lam μ X L S P ψ <
        utilityPrivacyObjective lam μ X L S P (subspaceProjNet W).eval := by
  obtain ⟨_, hutil, _, hpriv_net⟩ :=
    subspaceProjNet_disentangles hU hV hL hS hX_decomp hW_task hW_priv hUVL hUS
  have hX : AEMeasurable X P :=
    (funext hX_decomp :
      X = (fun uv : EuclideanSpace ℝ (Fin roboShapeDim) × EuclideanSpace ℝ (Fin dPriv) ↦
        WithLp.toLp 2 (A_task *ᵥ uv.1.ofLp + A_priv *ᵥ uv.2.ofLp)) ∘ fun ω ↦ (U ω, V ω)) ▸
      (measurable_linearAdd A_task A_priv).comp_aemeasurable (hU.prodMk hV)
  have hψL_fin : mutualInfoRV (ψ ∘ X) L P ≠ ∞ :=
    ne_top_of_le_ne_top hXL_fin (mutualInfoRV_comp_proj_le hX hL hψ)
  have hbot : utilityPrivacyObjective lam μ X L S P ψ = ⊥ :=
    utilityPrivacyObjective_eq_bot_of_privacy_top hψL_fin hμ hS_top
  have hnet_coe : utilityPrivacyObjective lam μ X L S P (subspaceProjNet W).eval =
      ((lam * (mutualInfoRV ((subspaceProjNet W).eval ∘ X) L P).toReal -
        μ * (mutualInfoRV ((subspaceProjNet W).eval ∘ X) S P).toReal : ℝ) : EReal) :=
    utilityPrivacyObjective_eq_coe_of_ne_top (hutil.symm ▸ hXL_fin) (by simp [hpriv_net])
  refine ⟨hbot, ?_⟩
  rw [hbot, hnet_coe]
  exact EReal.bot_lt_coe _

/-- **Intended-domain joint non-vacuity witness on 512-dimensional voxel embeddings**: there exist
a probability space $(\Omega, P)$, a 512-dimensional voxel embedding
$X : \Omega \to \mathbb{R}^{512}$, a public furniture label $L : \Omega \to \mathrm{Bool}$, a
sensitive room-type label $S : \Omega \to \mathrm{Bool}$, and an explicit $172{,}480$-parameter
`net : FeedforwardProj sonataDim 256 128 roboShapeDim` such that:
1. Prior to projection, $I_P(X; L) = \log 2 > 0$ and $I_P(X; S) = \log 2 > 0$ (the unmodified
   512-dimensional embedding reveals both public object class and private room type completely);
2. After applying `net`, $(I_P(\mathrm{net}(X); L))_{\mathbb{R}} = \log 2 > 0$ ($100\%$ task utility
   retention) while $I_P(\mathrm{net}(X); S) = 0$ and $\mathrm{net}(X) \perp_P S$ (zero sensitive
   leakage);
3. For every $\lambda \in \mathbb{R}$ and every positive privacy weight $\mu > 0$, `net` strictly
   outperforms the unmodified identity encoder on `utilityPrivacyObjective`. -/
theorem exists_roboShape_voxel_disentanglement_witness :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (X : Bool × Bool → EuclideanSpace ℝ (Fin sonataDim))
      (L S : Bool × Bool → Bool)
      (net : FeedforwardProj sonataDim 256 128 roboShapeDim),
      Measurable X ∧ Measurable L ∧ Measurable S ∧
      mutualInfoRV X L P = ENNReal.ofReal (log 2) ∧
      0 < (mutualInfoRV X L P).toReal ∧
      mutualInfoRV X S P = ENNReal.ofReal (log 2) ∧
      0 < (mutualInfoRV X S P).toReal ∧
      mutualInfoRV (net.eval ∘ X) L P = ENNReal.ofReal (log 2) ∧
      (mutualInfoRV (net.eval ∘ X) L P).toReal = log 2 ∧
      mutualInfoRV (net.eval ∘ X) S P = 0 ∧
      (net.eval ∘ X) ⟂ᵢ[P] S ∧
      ∀ (lam : ℝ) {μ : ℝ}, 0 < μ →
        utilityPrivacyObjective lam μ X L S P id <
          utilityPrivacyObjective lam μ X L S P net.eval := by
  let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let L : Bool × Bool → Bool := Prod.fst
  let S : Bool × Bool → Bool := Prod.snd
  let U : Bool × Bool → EuclideanSpace ℝ (Fin roboShapeDim) := fun ω ↦
    WithLp.toLp 2 fun k ↦ if k.1 = 0 ∧ ω.1 = true then 1 else 0
  let V : Bool × Bool → EuclideanSpace ℝ (Fin 1) := fun ω ↦
    WithLp.toLp 2 fun _ ↦ if ω.2 = true then 1 else 0
  let A_task : Matrix (Fin sonataDim) (Fin roboShapeDim) ℝ :=
    fun i j ↦ if i.1 = j.1 then 1 else 0
  let A_priv : Matrix (Fin sonataDim) (Fin 1) ℝ :=
    fun i _ ↦ if i.1 = roboShapeDim then 1 else 0
  let W : Matrix (Fin roboShapeDim) (Fin sonataDim) ℝ :=
    fun j i ↦ if i.1 = j.1 then 1 else 0
  let X : Bool × Bool → EuclideanSpace ℝ (Fin sonataDim) := fun ω ↦
    WithLp.toLp 2 (A_task *ᵥ (U ω).ofLp + A_priv *ᵥ (V ω).ofLp)
  let net : FeedforwardProj sonataDim 256 128 roboShapeDim := subspaceProjNet W
  have hX_meas : Measurable X := Measurable.of_discrete
  have hL_meas : Measurable L := measurable_fst
  have hS_meas : Measurable S := measurable_snd
  have hU_meas : Measurable U := Measurable.of_discrete
  have hV_meas : Measurable V := Measurable.of_discrete
  have hrs_lt : roboShapeDim < sonataDim := by rw [roboShapeDim_def, sonataDim_def]; omega
  have hs_pos : 0 < sonataDim := by rw [sonataDim_def]; omega
  have hr_pos : 0 < roboShapeDim := by rw [roboShapeDim_def]; omega
  have hW_task : W * A_task = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hj_lt : j.1 < sonataDim := lt_trans j.2 hrs_lt
    let i₀ : Fin sonataDim := ⟨j.1, hj_lt⟩
    rw [Finset.sum_eq_single i₀]
    · simp [W, A_task, i₀, Fin.ext_iff, eq_comm]
    · intro i _ hne
      have hij : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
      simp [W, hij]
    · intro hi₀
      exact absurd (Finset.mem_univ i₀) hi₀
  have hW_priv : W * A_priv = 0 := by
    ext j r
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hij : i.1 = j.1
    · have hjr : j.1 ≠ roboShapeDim := ne_of_lt j.2
      simp [W, A_priv, hij, hjr]
    · simp [W, hij]
  have hind_LS : L ⟂ᵢ[P] S := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hL_meas.aemeasurable hS_meas.aemeasurable]
    have hid : P.map (fun ω ↦ (L ω, S ω)) = P := Measure.map_id
    have hPL : P.map L = uniformBoolMeasure := by
      change P.fst = _
      rw [Measure.fst_prod]
    have hPS : P.map S = uniformBoolMeasure := by
      change P.snd = _
      rw [Measure.snd_prod]
    rw [hid, hPL, hPS]
  let fUL : Bool → EuclideanSpace ℝ (Fin roboShapeDim) × Bool := fun b ↦
    (WithLp.toLp 2 (fun k ↦ if k.1 = 0 ∧ b = true then 1 else 0), b)
  let fV : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦
    WithLp.toLp 2 fun _ ↦ if b = true then 1 else 0
  have hUVL : (fun ω ↦ (U ω, L ω)) ⟂ᵢ[P] V := by
    change (fUL ∘ L) ⟂ᵢ[P] (fV ∘ S)
    exact hind_LS.comp Measurable.of_discrete Measurable.of_discrete
  have hUS : U ⟂ᵢ[P] S := by
    change ((Prod.fst ∘ fUL) ∘ L) ⟂ᵢ[P] (id ∘ S)
    exact hind_LS.comp Measurable.of_discrete measurable_id
  obtain ⟨_, hmi_net_eq, hind_net, hmi_net_S⟩ :=
    subspaceProjNet_disentangles hU_meas.aemeasurable hV_meas.aemeasurable
      hL_meas.aemeasurable hS_meas.aemeasurable (fun _ ↦ rfl) hW_task hW_priv hUVL hUS
  have hmi_LL : mutualInfoRV L L P = ENNReal.ofReal (log 2) := by
    have hmap : P.map (fun ω ↦ (L ω, L ω)) = diagonalBoolMeasure := by
      have hcomp : (fun ω : Bool × Bool ↦ (L ω, L ω)) = (fun b : Bool ↦ (b, b)) ∘ L := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) hL_meas]
      have hPL : P.map L = uniformBoolMeasure := Measure.fst_prod
      rw [hPL, diagonalBoolMeasure_def]
    rw [mutualInfoRV_def, hmap, mutualInfo_diagonalBoolMeasure]
  have hmi_SS : mutualInfoRV S S P = ENNReal.ofReal (log 2) := by
    have hmap : P.map (fun ω ↦ (S ω, S ω)) = diagonalBoolMeasure := by
      have hcomp : (fun ω : Bool × Bool ↦ (S ω, S ω)) = (fun b : Bool ↦ (b, b)) ∘ S := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) hS_meas]
      have hPS : P.map S = uniformBoolMeasure := Measure.snd_prod
      rw [hPS, diagonalBoolMeasure_def]
    rw [mutualInfoRV_def, hmap, mutualInfo_diagonalBoolMeasure]
  let decL : EuclideanSpace ℝ (Fin sonataDim) → Bool := fun x ↦
    if (0 : ℝ) < x.ofLp ⟨0, hs_pos⟩ then true else false
  have hdecL_meas : Measurable decL := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_Ioi.preimage
      ((measurable_pi_apply _).comp (WithLp.measurable_ofLp 2 _))
  have hdecL_X : decL ∘ X = L := by
    funext ⟨b₁, b₂⟩
    have hx0 : (X (b₁, b₂)).ofLp ⟨0, hs_pos⟩ = if b₁ = true then 1 else 0 := by
      simp only [X, Pi.add_apply, Matrix.mulVec, dotProduct, A_task, A_priv, U, V]
      have hpriv0 : (∑ _j : Fin 1, (if (0 : ℕ) = roboShapeDim then (1 : ℝ) else 0) *
          (if b₂ = true then 1 else 0)) = 0 := by
        rw [roboShapeDim_def]
        simp
      rw [hpriv0, add_zero, Finset.sum_eq_single ⟨0, hr_pos⟩]
      · simp
      · intro j _ hne
        have hj0 : (0 : ℕ) ≠ j.1 := fun h ↦ hne (Fin.ext h.symm)
        simp [hj0]
      · intro h0
        exact absurd (Finset.mem_univ _) h0
    cases b₁ <;> simp [Function.comp_apply, decL, hx0, L]
  have hmi_XL : mutualInfoRV X L P = ENNReal.ofReal (log 2) := by
    refine le_antisymm ?_ ?_
    · simpa only [Fintype.card_bool, Nat.cast_ofNat] using mutualInfoRV_le_ofReal_log_card X L P
    · rw [← hmi_LL]
      nth_rw 1 [← hdecL_X]
      exact mutualInfoRV_comp_proj_le hX_meas.aemeasurable hL_meas.aemeasurable hdecL_meas
  let decS : EuclideanSpace ℝ (Fin sonataDim) → Bool := fun x ↦
    if (0 : ℝ) < x.ofLp ⟨roboShapeDim, hrs_lt⟩ then true else false
  have hdecS_meas : Measurable decS := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_Ioi.preimage
      ((measurable_pi_apply _).comp (WithLp.measurable_ofLp 2 _))
  have hdecS_X : decS ∘ X = S := by
    funext ⟨b₁, b₂⟩
    have hx64 : (X (b₁, b₂)).ofLp ⟨roboShapeDim, hrs_lt⟩ = if b₂ = true then 1 else 0 := by
      simp only [X, Pi.add_apply, Matrix.mulVec, dotProduct, A_task, A_priv, U, V]
      have htask0 : (∑ j : Fin roboShapeDim,
          (if roboShapeDim = j.1 then (1 : ℝ) else 0) *
            (if j.1 = 0 ∧ b₁ = true then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj : roboShapeDim ≠ j.1 := ne_of_gt j.2
        simp [hj]
      rw [htask0, zero_add]
      simp
    cases b₂ <;> simp [Function.comp_apply, decS, hx64, S]
  have hmi_XS : mutualInfoRV X S P = ENNReal.ofReal (log 2) := by
    refine le_antisymm ?_ ?_
    · simpa only [Fintype.card_bool, Nat.cast_ofNat] using mutualInfoRV_le_ofReal_log_card X S P
    · rw [← hmi_SS]
      nth_rw 1 [← hdecS_X]
      exact mutualInfoRV_comp_proj_le hX_meas.aemeasurable hS_meas.aemeasurable hdecS_meas
  have hlog2_pos : 0 < log 2 := log_pos one_lt_two
  have htoReal_log2 : (ENNReal.ofReal (log 2)).toReal = log 2 :=
    ENNReal.toReal_ofReal hlog2_pos.le
  refine ⟨P, inferInstance, X, L, S, net, hX_meas, hL_meas, hS_meas, hmi_XL, ?_, hmi_XS, ?_,
    hmi_net_eq.trans hmi_XL, ?_, hmi_net_S, hind_net, ?_⟩
  · rw [hmi_XL, htoReal_log2]; exact hlog2_pos
  · rw [hmi_XS, htoReal_log2]; exact hlog2_pos
  · rw [hmi_net_eq, hmi_XL, htoReal_log2]
  · intro lam μ hμ
    rw [utilityPrivacyObjective_eq_coe_of_finite_labels,
      utilityPrivacyObjective_eq_coe_of_finite_labels, EReal.coe_lt_coe_iff, Function.id_comp,
      hmi_XL, hmi_XS, hmi_net_eq.trans hmi_XL, hmi_net_S, htoReal_log2, ENNReal.toReal_zero,
      mul_zero, sub_zero]
    linarith [mul_pos hμ hlog2_pos]

end ParetoAndSubspaceDisentanglement

end Papers.arxiv_2608_21380
