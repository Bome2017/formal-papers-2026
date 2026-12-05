module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2609_28336.Basic
public import Papers.arxiv_2609_28336.ConfidenceIntervals
public import Papers.arxiv_2609_28336.SampleStats


import Papers.arxiv_2609_28336.Auxiliary
import Papers.arxiv_2609_28336.ExtremeValues
import Papers.arxiv_2609_28336.RStarDkw

/-!
# Warm-Up Confidence Interval Family and Adaptive Selectors

This module formalizes the warm-up confidence interval family, simultaneous coverage, and adaptive
threshold selectors from Section 2.2.1 and Appendix B (`sec:proofs-for-warmup`) of Ma, Verchand,
Gao, and Samworth (`arXiv:2609.28336v1`):

- `qWarmup`, `ciWarmup`: warm-up quantile level and confidence interval family (`eq:GST-warmup`).
- `ciWarmupInter`, `ciWarmupInter_set_eq`, `ciWarmupInter_length_le`: exact rational-grid
  intersection realizing $\bigcap_{t \ge 0} \widehat{\mathrm{CI}}^{(1)}(t)$ (`main.tex:549`).
- `prop_all_param_known_a`: simultaneous coverage $\ge 1 - \alpha$ (`prop:all-param-known`(a)).
- `gaussianQInv`, `tGridWarmup`, `tHatWarmup`, `ciWarmupAdaptive`, `ciWarmupAdaptive_length_le`:
  deterministic finite-grid $\sigma / \sqrt{n}$-approximate length-minimizing selector
  (`eq:hat-t` repair).
- `QnMinus_le_Zmax`, `Zmin_le_QnPlus`, `Qn_eq_coe_toReal_of_nonempty`,
  `Qn_eq_top_bot_of_not_nonempty`: finite-sample bounds for empirical quantiles.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

/-! ### Section 1: Warm-Up Family and Exact Intersection Confidence Interval -/

/-- Quantile level $q_t = 1 - \Phi(t) + \sqrt{\log(4/\alpha)/(2n)}$ in `eq:GST-warmup`. -/
def qWarmup (n : ℕ) (α t : ℝ) : ℝ :=
  gaussianQ t + Real.sqrt (Real.log (4 / α) / (2 * n))

lemma qWarmup_def (n : ℕ) (α t : ℝ) :
    qWarmup n α t = gaussianQ t + Real.sqrt (Real.log (4 / α) / (2 * n)) := by
  unfold qWarmup; rfl

/-- Positivity of the warm-up quantile level `qWarmup n α t`. -/
lemma zero_lt_qWarmup (n : ℕ) (α t : ℝ) : 0 < qWarmup n α t := by
  rw [qWarmup_def]; exact add_pos_of_pos_of_nonneg (gaussianQ_pos t) (Real.sqrt_nonneg _)
private lemma continuous_qWarmup (n : ℕ) (α : ℝ) : Continuous (qWarmup n α) := by
  rw [show qWarmup n α = fun t ↦ gaussianQ t + Real.sqrt (Real.log (4 / α) / (2 * n)) from
    funext (qWarmup_def n α)]
  exact continuous_gaussianQ.add continuous_const
private lemma antitone_qWarmup (n : ℕ) (α : ℝ) : Antitone (qWarmup n α) := fun _ _ h ↦ by
  rw [qWarmup_def, qWarmup_def]; linarith [antitone_gaussianQ h]

private lemma ereal_add_coe_le_coe_iff (x : EReal) (c r : ℝ) :
    x + (c : EReal) ≤ (r : EReal) ↔ x ≤ ((r - c : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot => simp
  | coe a =>
    rw [← EReal.coe_add a c, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact le_sub_iff_add_le.symm
  | top => simp [-EReal.coe_sub]

private lemma ereal_sub_coe_le_coe_iff (x : EReal) (c r : ℝ) :
    x - (c : EReal) ≤ (r : EReal) ↔ x ≤ ((r + c : ℝ) : EReal) := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, ereal_add_coe_le_coe_iff, sub_neg_eq_add]

private lemma coe_le_ereal_add_coe_iff (x : EReal) (c r : ℝ) :
    (r : EReal) ≤ x + (c : EReal) ↔ ((r - c : ℝ) : EReal) ≤ x := by
  induction x using EReal.rec with
  | bot => simp [-EReal.coe_sub]
  | coe a =>
    rw [← EReal.coe_add a c, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, add_comm a c]
    exact (sub_le_iff_le_add' (a := r) (b := c) (c := a)).symm
  | top => simp

private lemma measurable_ereal_of_forall_le {Ω : Type*} [MeasurableSpace Ω] {f : Ω → EReal}
    (h : ∀ r : ℝ, MeasurableSet {ω | f ω ≤ (r : EReal)}) : Measurable f := by
  rw [BorelSpace.measurable_eq (α := EReal), borel_eq_generateFrom_Iic EReal]
  refine measurable_generateFrom ?_; rintro _ ⟨t, rfl⟩
  change MeasurableSet {ω | f ω ≤ t}
  induction t using EReal.rec with
  | bot =>
    have heq : {ω | f ω ≤ ⊥} = ⋂ q : ℚ, {ω | f ω ≤ ((q : ℝ) : EReal)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, le_bot_iff]
      refine ⟨fun hb q ↦ hb ▸ bot_le, fun hq ↦ ?_⟩
      cases hfw : f ω using EReal.rec with
      | bot => rfl
      | coe r => obtain ⟨q, hql⟩ := exists_rat_lt r; have hqr := hq q
                 rw [hfw, EReal.coe_le_coe_iff] at hqr; linarith
      | top => exact absurd (hfw ▸ hq 0) (not_le.mpr (EReal.coe_lt_top _))
    exact heq ▸ MeasurableSet.iInter fun q ↦ h q
  | coe r => exact h r
  | top => exact (show {ω | f ω ≤ ⊤} = Set.univ by ext; simp) ▸ MeasurableSet.univ

private lemma measurable_ereal_add_coe {Ω : Type*} [MeasurableSpace Ω] {f : Ω → EReal}
    (hf : Measurable f) (c : ℝ) : Measurable (fun ω ↦ f ω + (c : EReal)) :=
  measurable_ereal_of_forall_le fun r ↦ by
    rw [show {ω | f ω + (c : EReal) ≤ (r : EReal)} = {ω | f ω ≤ ((r - c : ℝ) : EReal)} from
      Set.ext fun ω ↦ ereal_add_coe_le_coe_iff (f ω) c r]
    exact hf measurableSet_Iic

private lemma measurable_ereal_sub_coe {Ω : Type*} [MeasurableSpace Ω] {f : Ω → EReal}
    (hf : Measurable f) (c : ℝ) : Measurable (fun ω ↦ f ω - (c : EReal)) := by
  simpa only [sub_eq_add_neg, EReal.coe_neg] using measurable_ereal_add_coe hf (-c)

/-- Warm-up confidence interval $\widehat{\mathrm{CI}}^{(1)}_{n,\sigma,\alpha}(t)$
(`eq:GST-warmup`). -/
def ciWarmup (n : ℕ) (σ α t : ℝ) : ConfidenceInterval n where
  lower z := QnPlus z (qWarmup n α t) - ((σ * t : ℝ) : EReal)
  upper z := QnMinus z (qWarmup n α t) + ((σ * t : ℝ) : EReal)
  measurable_lower := measurable_ereal_sub_coe (measurable_QnPlus (zero_lt_qWarmup n α t).le) _
  measurable_upper := measurable_ereal_add_coe (measurable_QnMinus (zero_lt_qWarmup n α t)) _

@[simp] lemma ciWarmup_lower (n : ℕ) (σ α t : ℝ) (z : Fin n → RStar) :
    (ciWarmup n σ α t).lower z = QnPlus z (qWarmup n α t) - ((σ * t : ℝ) : EReal) := by
  unfold ciWarmup; rfl

@[simp] lemma ciWarmup_upper (n : ℕ) (σ α t : ℝ) (z : Fin n → RStar) :
    (ciWarmup n σ α t).upper z = QnMinus z (qWarmup n α t) + ((σ * t : ℝ) : EReal) := by
  unfold ciWarmup; rfl

lemma ciWarmup_def (n : ℕ) (σ α t : ℝ) (z : Fin n → RStar) :
    (ciWarmup n σ α t).set z =
      intervalSet (QnPlus z (qWarmup n α t) - ((σ * t : ℝ) : EReal))
        (QnMinus z (qWarmup n α t) + ((σ * t : ℝ) : EReal)) := by
  rw [ConfidenceInterval.set_def, ciWarmup_lower, ciWarmup_upper]

/-- Monotonicity of `ciWarmup` in the scale parameter `σ` for `t ≥ 0`. -/
lemma ciWarmup_set_mono_sigma {n : ℕ} {σ₁ σ₂ α t : ℝ} (hσ : σ₁ ≤ σ₂) (ht : 0 ≤ t)
    (z : Fin n → RStar) : (ciWarmup n σ₁ α t).set z ⊆ (ciWarmup n σ₂ α t).set z := fun x hx ↦ by
  rw [ConfidenceInterval.mem_set_iff, ciWarmup_lower, ciWarmup_upper,
    ereal_sub_coe_le_coe_iff, coe_le_ereal_add_coe_iff] at hx ⊢
  have hmul : σ₁ * t ≤ σ₂ * t := mul_le_mul_of_nonneg_right hσ ht
  exact ⟨hx.1.trans (EReal.coe_le_coe_iff.mpr (by linarith)),
    (EReal.coe_le_coe_iff.mpr (by linarith)).trans hx.2⟩

private lemma empSurv_eq_pHat_of_lt_Zmin {n : ℕ} {z : Fin n → RStar} {r : ℝ}
    (hr : (r : EReal) < Zmin z) : empSurv z r = pHat z := by
  rcases (coe_lt_Zmin_iff z r).mp hr with ⟨_, hlt⟩
  have hcdf0 : empCdf z r = 0 := by
    rw [empCdf_def, Finset.filter_eq_empty_iff.mpr fun i _ ⟨hir, hle⟩ ↦
      by linarith [hlt i (mem_obsSet.mpr hir)]]; simp
  linarith [empCdf_add_empSurv z r]

private lemma QnPlus_anti {n : ℕ} (z : Fin n → RStar) {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hle : p₁ ≤ p₂) :
    QnPlus z p₂ ≤ QnPlus z p₁ := by
  by_contra hlt; obtain ⟨r, hr1, hr2⟩ := EReal.exists_rat_btwn_of_lt (not_le.mp hlt)
  refine not_lt.mpr hr1.le ((coe_lt_QnPlus_iff hp₁ (r : ℝ)).mpr ?_)
  rcases (coe_lt_QnPlus_iff (hp₁.trans hle) (r : ℝ)).mp hr2 with ⟨hp2_lt, hsurv⟩ | ⟨_, hzmin⟩
  · exact Or.inl ⟨hle.trans_lt hp2_lt, hle.trans_lt hsurv⟩
  · exact if hp1_lt : p₁ < pHat z then Or.inl ⟨hp1_lt, by rwa [empSurv_eq_pHat_of_lt_Zmin hzmin]⟩
    else Or.inr ⟨not_lt.mp hp1_lt, hzmin⟩

/-- Exact intersection confidence interval $\bigcap_{t \ge 0} \widehat{\mathrm{CI}}^{(1)}(t)$,
constructed measurably over nonnegative rationals (`main.tex:549`). -/
def ciWarmupInter (n : ℕ) (σ α : ℝ) : ConfidenceInterval n where
  lower z := ⨆ q : {q : ℚ // 0 ≤ q}, (ciWarmup n σ α (q.1 : ℝ)).lower z
  upper z := ⨅ q : {q : ℚ // 0 ≤ q}, (ciWarmup n σ α (q.1 : ℝ)).upper z
  measurable_lower := Measurable.iSup fun q ↦ (ciWarmup n σ α (q.1 : ℝ)).measurable_lower
  measurable_upper := Measurable.iInf fun q ↦ (ciWarmup n σ α (q.1 : ℝ)).measurable_upper

@[simp] lemma ciWarmupInter_lower (n : ℕ) (σ α : ℝ) (z : Fin n → RStar) :
    (ciWarmupInter n σ α).lower z =
      ⨆ q : {q : ℚ // 0 ≤ q}, (ciWarmup n σ α (q.1 : ℝ)).lower z := by
  unfold ciWarmupInter; rfl

@[simp] lemma ciWarmupInter_upper (n : ℕ) (σ α : ℝ) (z : Fin n → RStar) :
    (ciWarmupInter n σ α).upper z =
      ⨅ q : {q : ℚ // 0 ≤ q}, (ciWarmup n σ α (q.1 : ℝ)).upper z := by
  unfold ciWarmupInter; rfl

lemma ciWarmupInter_def (n : ℕ) (σ α : ℝ) (z : Fin n → RStar) :
    (ciWarmupInter n σ α).set z =
      intervalSet (⨆ q : {q : ℚ // 0 ≤ q}, (ciWarmup n σ α (q.1 : ℝ)).lower z)
        (⨅ q : {q : ℚ // 0 ≤ q}, (ciWarmup n σ α (q.1 : ℝ)).upper z) := by
  rw [ConfidenceInterval.set_def, ciWarmupInter_lower, ciWarmupInter_upper]

/-- Right-continuity of `QnMinus z ∘ qWarmup n α` and antitonicity of `QnPlus z` identify
`ciWarmupInter` with the uncountable intersection over all real `t ≥ 0`. -/
theorem ciWarmupInter_set_eq (n : ℕ) (σ α : ℝ) (z : Fin n → RStar) :
    (ciWarmupInter n σ α).set z = ⋂ (t : ℝ) (_ : 0 ≤ t), (ciWarmup n σ α t).set z := by
  ext x; simp only [ConfidenceInterval.mem_set_iff, ciWarmupInter_lower, ciWarmupInter_upper,
    iSup_le_iff, le_iInf_iff, Subtype.forall, Set.mem_iInter]
  refine ⟨fun h t₀ ht₀ ↦ ?_, fun h ↦
    ⟨fun q hq ↦ (h q (by exact_mod_cast hq)).1, fun q hq ↦ (h q (by exact_mod_cast hq)).2⟩⟩
  obtain ⟨u, _, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto t₀
  choose q hq1 hq2 using fun k ↦ exists_rat_btwn (hu_gt k)
  have hq_ge : ∀ k, 0 ≤ q k := fun k ↦ by exact_mod_cast ht₀.trans (hq1 k).le
  have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝 t₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
      (fun k ↦ (hq1 k).le) (fun k ↦ (hq2 k).le)
  constructor
  · rw [ciWarmup_lower, ereal_sub_coe_le_coe_iff]
    refine ge_of_tendsto (continuous_coe_real_ereal.continuousAt.tendsto.comp
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hq_lim))) (Eventually.of_forall fun k ↦ ?_)
    exact (QnPlus_anti z (zero_lt_qWarmup n α _).le (antitone_qWarmup n α (hq1 k).le)).trans
      ((ereal_sub_coe_le_coe_iff _ _ _).mp (ciWarmup_lower n σ α (q k) z ▸ h.1 (q k) (hq_ge k)))
  · rw [ciWarmup_upper, coe_le_ereal_add_coe_iff]
    by_contra hlt; obtain ⟨r, hr1, hr2⟩ := EReal.exists_rat_btwn_of_lt (not_le.mp hlt)
    have hlin : ∀ᶠ k in atTop, (r : ℝ) < x - σ * (q k : ℝ) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hq_lim)).eventually
        (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mp hr2))
    have hbad : ∀ k, (qWarmup n α (q k : ℝ) ≤ pHat z ∧ qWarmup n α (q k : ℝ) ≤ empCdf z r) ∨
        (pHat z < qWarmup n α (q k : ℝ) ∧ Zmax z ≤ ((r : ℝ) : EReal)) →
        (x : EReal) - ((σ * (q k : ℝ) : ℝ) : EReal) ≤ ((r : ℝ) : EReal) := fun k hk ↦
      ((coe_le_ereal_add_coe_iff _ _ _).mp
        (ciWarmup_upper n σ α _ z ▸ h.2 _ (hq_ge k))).trans
        ((QnMinus_le_coe_iff (zero_lt_qWarmup n α _) (r : ℝ)).mpr hk)
    rcases (QnMinus_le_coe_iff (zero_lt_qWarmup n α t₀) (r : ℝ)).mp hr1.le with
      ⟨hp_hat, hp_cdf⟩ | ⟨hp_gt, hzmax⟩
    · obtain ⟨k, hk⟩ := hlin.exists; have hanti := antitone_qWarmup n α (hq1 k).le
      exact not_lt.mpr (hbad k (Or.inl ⟨hanti.trans hp_hat, hanti.trans hp_cdf⟩))
        (EReal.coe_lt_coe_iff.mpr hk)
    · have hq_gt : ∀ᶠ k in atTop, pHat z < qWarmup n α (q k : ℝ) :=
        ((continuous_qWarmup n α).continuousAt.tendsto.comp hq_lim).eventually (Ioi_mem_nhds hp_gt)
      obtain ⟨k, hk1, hk2⟩ := (hlin.and hq_gt).exists
      exact not_lt.mpr (hbad k (Or.inr ⟨hk2, hzmax⟩)) (EReal.coe_lt_coe_iff.mpr hk1)

lemma ciWarmupInter_length_le (n : ℕ) (σ α : ℝ) {t : ℝ} (ht : 0 ≤ t) (z : Fin n → RStar) :
    (ciWarmupInter n σ α).length z ≤ (ciWarmup n σ α t).length z := by
  rw [ConfidenceInterval.length_def, ConfidenceInterval.length_def, intervalLength_def,
    intervalLength_def, ← ConfidenceInterval.set_def, ← ConfidenceInterval.set_def]
  exact Metric.ediam_mono (ciWarmupInter_set_eq n σ α z ▸ fun x hx ↦ Set.mem_iInter₂.mp hx t ht)

private lemma prob_ge_one_sub_of_compl_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {G B : Set Ω} (hG : MeasurableSet G) {γ : ℝ} (hγ : 0 ≤ γ)
    (hsub : Gᶜ ⊆ B) (hB : μ B ≤ ENNReal.ofReal γ) : ENNReal.ofReal (1 - γ) ≤ μ G := by
  have hc : μ Gᶜ ≤ ENNReal.ofReal γ := (measure_mono hsub).trans hB
  rw [prob_compl_eq_one_sub hG] at hc; rw [ENNReal.ofReal_sub 1 hγ, ENNReal.ofReal_one]
  exact tsub_le_iff_right.mpr ((tsub_le_iff_right.mp hc).trans_eq (add_comm _ _))

private lemma compl_prob_le_of_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {G : Set Ω} (hG : MeasurableSet G) {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hG_prob : ENNReal.ofReal (1 - γ) ≤ μ G) : μ Gᶜ ≤ ENNReal.ofReal γ := by
  rw [prob_compl_eq_one_sub hG, tsub_le_iff_right]
  calc 1 = ENNReal.ofReal (1 - γ + γ) := by rw [sub_add_cancel, ENNReal.ofReal_one]
    _ = ENNReal.ofReal (1 - γ) + ENNReal.ofReal γ := ENNReal.ofReal_add (by linarith) hγ
    _ ≤ μ G + ENNReal.ofReal γ := add_le_add hG_prob le_rfl
    _ = ENNReal.ofReal γ + μ G := add_comm _ _

private lemma union_prob_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {A B : Set Ω} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : μ A ≤ ENNReal.ofReal a) (hB : μ B ≤ ENNReal.ofReal b) :
    μ (A ∪ B) ≤ ENNReal.ofReal (a + b) :=
  (measure_union_le A B).trans ((add_le_add hA hB).trans_eq (ENNReal.ofReal_add ha hb).symm)

private lemma measure_le_ofReal_of_measureReal_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : Set Ω} {r : ℝ} (hr : μ.real S ≤ r) : μ S ≤ ENNReal.ofReal r :=
  ENNReal.ofReal_toReal (measure_ne_top μ S) ▸ measureReal_def μ S ▸ ENNReal.ofReal_le_ofReal hr

private lemma exp_dkw_warmup {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 < β) (hβ4 : β ≤ 4) :
    Real.exp (-2 * (n : ℝ) * Real.sqrt (Real.log (4 / β) / (2 * n)) ^ 2) = β / 4 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnn : 0 ≤ Real.log (4 / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ0]; linarith)
  rw [Real.sq_sqrt (by positivity), show -2 * (n : ℝ) * (Real.log (4 / β) / (2 * n)) =
    -Real.log (4 / β) by field_simp [hn0], Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- Part (a) of Proposition `prop:all-param-known` (`main.tex:982`): simultaneous coverage
`≥ 1 - α` of `ciWarmup n σ α t` over all `t ≥ 0`. -/
theorem prop_all_param_known_a {n : ℕ} (hn : 1 ≤ n) {θ σ α ε : ℝ} (hσ : 0 < σ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 - 4 * Real.logb 2 (8 / α) / n)
    {M : Measure RStar} (hM : M ∈ realisableModel (normalDist θ σ) 0 ε) :
    ENNReal.ofReal (1 - α) ≤
      (Measure.pi fun _ : Fin n ↦ M) {z | ∀ t : ℝ, 0 ≤ t → θ ∈ (ciWarmup n σ α t).set z} := by
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  let μ := Measure.pi fun _ : Fin n ↦ M; let δ := Real.sqrt (Real.log (4 / α) / (2 * n))
  have hlogb : 0 ≤ Real.logb 2 (8 / α) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hα0).mpr (by linarith))
  have hM_ub := (mem_realisableModel_iff_measure (normalDist θ σ) le_rfl hε0
    (by linarith [show 0 ≤ 4 * Real.logb 2 (8 / α) / n by positivity])).mp hM |>.2
  have hM_cdf : ∀ s : ℝ, M.real (RStar.ofReal '' Set.Iic s) ≤ 1 - gaussianQ ((s - θ) / σ) :=
    fun s ↦ by
      have h := (hM_ub (Set.Iic s) measurableSet_Iic).2
      simp only [sub_zero, ENNReal.ofReal_one, one_mul] at h
      exact (ENNReal.toReal_mono (measure_ne_top _ _) h).trans_eq (normalDist_real_Iic θ hσ s)
  have hM_surv : ∀ s : ℝ, M.real (RStar.ofReal '' Set.Ioi s) ≤ gaussianQ ((s - θ) / σ) :=
    fun s ↦ by
      have h := (hM_ub (Set.Ioi s) measurableSet_Ioi).2
      simp only [sub_zero, ENNReal.ofReal_one, one_mul] at h
      exact (ENNReal.toReal_mono (measure_ne_top _ _) h).trans_eq (normalDist_real_Ioi θ hσ s)
  let G : Set (Fin n → RStar) := {z | ∀ t : ℝ, 0 ≤ t → θ ∈ (ciWarmup n σ α t).set z}
  have hG_meas : MeasurableSet G := by
    rw [show G = {z | θ ∈ (ciWarmupInter n σ α).set z} by
      ext z; simp only [G, Set.mem_ofPred_eq, ciWarmupInter_set_eq, Set.mem_iInter]]
    exact (ciWarmupInter n σ α).measurableSet_mem θ
  have hcompl_sub : Gᶜ ⊆
      ({z | ∃ s, δ ≤ empCdf z s - M.real (RStar.ofReal '' Set.Iic s)} ∪ {z | Zmax z ≤ (θ : EReal)})
      ∪ ({z | ∃ s, δ ≤ empSurv z s - M.real (RStar.ofReal '' Set.Ioi s)} ∪
        {z | (θ : EReal) ≤ Zmin z}) := fun z hz ↦ by
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hz
    obtain ⟨t, ht0, hnot⟩ := hz
    rw [ConfidenceInterval.mem_set_iff, ciWarmup_lower, ciWarmup_upper,
      ereal_sub_coe_le_coe_iff, coe_le_ereal_add_coe_iff, not_and_or] at hnot
    rcases hnot with hlo | hhi
    · right; rcases subset_union_Zmin_of_QnPlus (θ := θ) (qWarmup n α) (fun s ↦ θ + σ * s)
        (fun s _ ↦ (zero_lt_qWarmup n α s).le) (fun s hs ↦ by nlinarith)
        ⟨t, ht0, not_le.mp hlo⟩ with ⟨s, _, hsurv⟩ | hzmin
      · refine Or.inl ⟨θ + σ * s, ?_⟩; have hms := hM_surv (θ + σ * s)
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hσ.ne'] at hms; rw [qWarmup_def] at hsurv
        linarith
      · exact Or.inr (le_of_lt (show (θ : EReal) < Zmin z from hzmin))
    · left; rcases subset_union_Zmax_of_QnMinus (θ := θ) (qWarmup n α) (fun s ↦ θ - σ * s)
        (fun s _ ↦ zero_lt_qWarmup n α s) (fun s hs ↦ by nlinarith)
        ⟨t, ht0, (not_le.mp hhi).le⟩ with ⟨s, _, hcdf⟩ | hzmax
      · refine Or.inl ⟨θ - σ * s, ?_⟩; have hmc := hM_cdf (θ - σ * s)
        rw [show (θ - σ * s - θ) / σ = -s by field_simp [hσ.ne']; ring,
          gaussianQ_neg, sub_sub_cancel] at hmc; rw [qWarmup_def] at hcdf; linarith
      · exact Or.inr hzmax
  have hexp_δ := exp_dkw_warmup hn hα0 (by linarith)
  refine prob_ge_one_sub_of_compl_le μ hG_meas hα0.le hcompl_sub ?_
  have := union_prob_le μ (by positivity) (by positivity)
    (union_prob_le μ (by positivity) (by positivity)
      (measure_le_ofReal_of_measureReal_le μ
        ((dkw_rStar_one_sided_cdf hn M (Real.sqrt_nonneg _)).1.trans_eq hexp_δ))
      (realisableModel_Zmax_le_theta hn hα0 hα1 hM (by simpa using hε1)
        (by rw [← ofReal_measureReal, normalDist_Ioi_self θ hσ])))
    (union_prob_le μ (by positivity) (by positivity)
      (measure_le_ofReal_of_measureReal_le μ
        ((dkw_rStar_one_sided_surv hn M (Real.sqrt_nonneg _)).1.trans_eq hexp_δ))
      (realisableModel_Zmin_ge_theta hn hα0 hα1 hM (by simpa using hε1)
        (by rw [← ofReal_measureReal, normalDist_Iio_self θ hσ])))
  rwa [show α / 4 + α / 4 + (α / 4 + α / 4) = α by ring] at this

/-! ### Section 2: Finite-Grid Adaptive Selector (`eq:hat-t` Repair) -/

/-- Nonnegative right-inverse of `gaussianQ` on `(0, 1 / 2]`, returning `0` outside its range. -/
def gaussianQInv (y : ℝ) : ℝ :=
  @dite ℝ (∃ s : ℝ, 0 ≤ s ∧ gaussianQ s = y) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

lemma gaussianQInv_def (y : ℝ) :
    gaussianQInv y = @dite ℝ (∃ s : ℝ, 0 ≤ s ∧ gaussianQ s = y) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 0) := by
  unfold gaussianQInv; rfl

private lemma gaussianQInv_nonneg (y : ℝ) : 0 ≤ gaussianQInv y := by
  rw [gaussianQInv_def]; split_ifs with h; exacts [h.choose_spec.1, le_rfl]
private lemma gaussianQInv_gaussianQ {t : ℝ} (ht : 0 ≤ t) : gaussianQInv (gaussianQ t) = t := by
  rw [gaussianQInv_def]; have h : ∃ s : ℝ, 0 ≤ s ∧ gaussianQ s = gaussianQ t := ⟨t, ht, rfl⟩
  simp only [h, ↓reduceDIte]; exact strictAnti_gaussianQ.injective h.choose_spec.2

private def tGridBase (n : ℕ) (α : ℝ) : Finset ℝ :=
  insert 0 ((Finset.range (n + 1)).image fun m : ℕ ↦
    gaussianQInv ((m : ℝ) / n - Real.sqrt (Real.log (4 / α) / (2 * n))))

private def tGridStep (n : ℕ) (α : ℝ) : ℝ :=
  let diffs := ((tGridBase n α ×ˢ tGridBase n α).image fun p ↦ p.2 - p.1).filter (0 < ·)
  min (1 / (2 * Real.sqrt (max 1 (n : ℝ)))) (if h : diffs.Nonempty then diffs.min' h / 2 else 1)

private lemma zero_lt_tGridStep (n : ℕ) (α : ℝ) : 0 < tGridStep n α := by
  dsimp [tGridStep]; refine lt_min (by positivity) ?_
  split_ifs with h; exacts [half_pos (Finset.mem_filter.mp (Finset.min'_mem _ h)).2, one_pos]

/-- Deterministic finite candidate grid in `[0, ∞)` for adaptive `t`-selection (`eq:hat-t`). -/
def tGridWarmup (n : ℕ) (α : ℝ) : Finset ℝ :=
  tGridBase n α ∪ (tGridBase n α).image (· + tGridStep n α)

lemma tGridWarmup_def (n : ℕ) (α : ℝ) :
    tGridWarmup n α =
      let base : Finset ℝ := insert 0 ((Finset.range (n + 1)).image fun m : ℕ ↦
        gaussianQInv ((m : ℝ) / n - Real.sqrt (Real.log (4 / α) / (2 * n))))
      let diffs : Finset ℝ := ((base ×ˢ base).image fun p ↦ p.2 - p.1).filter (0 < ·)
      let δ : ℝ := min (1 / (2 * Real.sqrt (max 1 (n : ℝ))))
        (if h : diffs.Nonempty then diffs.min' h / 2 else 1)
      base ∪ base.image (· + δ) := by
  unfold tGridWarmup tGridBase tGridStep; rfl

lemma tGridWarmup_nonempty (n : ℕ) (α : ℝ) : (tGridWarmup n α).Nonempty :=
  ⟨0, Finset.mem_union_left _ (Finset.mem_insert_self 0 _)⟩

private lemma tGridWarmup_nonneg {n : ℕ} {α t : ℝ} (ht : t ∈ tGridWarmup n α) : 0 ≤ t := by
  have hbase : ∀ b ∈ tGridBase n α, 0 ≤ b := fun b hb ↦ by
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact le_rfl
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hb'; exact gaussianQInv_nonneg _
  rcases Finset.mem_union.mp ht with hb | hb'
  · exact hbase t hb
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'; linarith [hbase b hb, zero_lt_tGridStep n α]

private lemma ereal_eq_of_forall_le_coe_iff {x y : EReal}
    (h : ∀ r : ℝ, x ≤ (r : EReal) ↔ y ≤ (r : EReal)) : x = y := by
  refine le_antisymm ?_ ?_ <;> by_contra hlt <;>
    obtain ⟨q, h1, h2⟩ := EReal.exists_rat_btwn_of_lt (not_le.mp hlt)
  exacts [not_le.mpr h2 ((h q).mpr h1.le), not_le.mpr h2 ((h q).mp h1.le)]

private lemma ereal_eq_of_forall_coe_lt_iff {x y : EReal}
    (h : ∀ r : ℝ, (r : EReal) < x ↔ (r : EReal) < y) : x = y := by
  refine le_antisymm ?_ ?_ <;> by_contra hlt <;>
    obtain ⟨q, h1, h2⟩ := EReal.exists_rat_btwn_of_lt (not_le.mp hlt)
  exacts [not_lt.mpr h1.le ((h q).mp h2), not_lt.mpr h1.le ((h q).mpr h2)]

private lemma Qn_eq_of_no_grid_between {n : ℕ} {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hno : ∀ m : ℕ, m ≤ n → (m : ℝ) / n < min p₁ p₂ ∨ max p₁ p₂ < (m : ℝ) / n)
    (z : Fin n → RStar) : QnMinus z p₁ = QnMinus z p₂ ∧ QnPlus z p₁ = QnPlus z p₂ := by
  have hle_iff : ∀ m : ℕ, m ≤ n → (p₁ ≤ (m : ℝ) / n ↔ p₂ ≤ (m : ℝ) / n) := fun m hm ↦ by
    rcases hno m hm with hlt | hgt
    · exact ⟨fun h ↦ absurd (hlt.trans_le (min_le_left _ _)) (not_lt.mpr h),
        fun h ↦ absurd (hlt.trans_le (min_le_right _ _)) (not_lt.mpr h)⟩
    · exact ⟨fun _ ↦ ((le_max_right _ _).trans_lt hgt).le,
        fun _ ↦ ((le_max_left _ _).trans_lt hgt).le⟩
  have hlt_iff : ∀ m : ℕ, m ≤ n → (p₁ < (m : ℝ) / n ↔ p₂ < (m : ℝ) / n) := fun m hm ↦ by
    rcases hno m hm with hlt | hgt
    · exact ⟨fun h ↦ absurd ((min_le_left _ _).trans_lt h) (not_lt.mpr hlt.le),
        fun h ↦ absurd ((min_le_right _ _).trans_lt h) (not_lt.mpr hlt.le)⟩
    · exact ⟨fun _ ↦ (le_max_right _ _).trans_lt hgt, fun _ ↦ (le_max_left _ _).trans_lt hgt⟩
  have hpHat_card : (obsSet z).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  refine ⟨ereal_eq_of_forall_le_coe_iff fun a ↦ ?_, ereal_eq_of_forall_coe_lt_iff fun a ↦ ?_⟩
  · rw [QnMinus_le_coe_iff hp₁ a, QnMinus_le_coe_iff hp₂ a, pHat_def, empCdf_def]
    have hc_le : (Finset.univ.filter fun i : Fin n ↦ (z i).isReal ∧ (z i).toReal ≤ a).card ≤ n :=
      (Finset.card_le_univ _).trans (by simp)
    rw [hle_iff _ hpHat_card, hle_iff _ hc_le, ← not_le (a := p₁), ← not_le (a := p₂),
      hle_iff _ hpHat_card]
  · rw [coe_lt_QnPlus_iff hp₁.le a, coe_lt_QnPlus_iff hp₂.le a, pHat_def, empSurv_def]
    have hs_le : (Finset.univ.filter fun i : Fin n ↦ (z i).isReal ∧ a < (z i).toReal).card ≤ n :=
      (Finset.card_le_univ _).trans (by simp)
    rw [hlt_iff _ hpHat_card, hlt_iff _ hs_le, ← not_lt (a := p₁), ← not_lt (a := p₂),
      hlt_iff _ hpHat_card]

private lemma intervalLength_shift_le (lp um : EReal) {σ s t d : ℝ} (hσ : 0 ≤ σ)
    (hst : 2 * σ * (s - t) ≤ d) :
    intervalLength (lp - ((σ * s : ℝ) : EReal)) (um + ((σ * s : ℝ) : EReal)) ≤
      intervalLength (lp - ((σ * t : ℝ) : EReal)) (um + ((σ * t : ℝ) : EReal)) +
        ENNReal.ofReal d := by
  induction lp using EReal.rec with
  | top => simp [-EReal.coe_sub, -EReal.coe_mul]
  | bot => induction um using EReal.rec with
    | bot => simp [-EReal.coe_sub, -EReal.coe_mul]
    | coe b => rw [show (⊥ : EReal) - ((σ * s : ℝ) : EReal) = ⊥ by simp [-EReal.coe_mul],
        show (⊥ : EReal) - ((σ * t : ℝ) : EReal) = ⊥ by simp [-EReal.coe_mul],
        ← EReal.coe_add, ← EReal.coe_add, intervalLength_bot_coe, intervalLength_bot_coe, top_add]
    | top => simp [-EReal.coe_mul]
  | coe a => induction um using EReal.rec with
    | bot => simp [-EReal.coe_sub, -EReal.coe_mul]
    | top => rw [← EReal.coe_sub, ← EReal.coe_sub,
        show (⊤ : EReal) + ((σ * s : ℝ) : EReal) = ⊤ by simp [-EReal.coe_mul],
        show (⊤ : EReal) + ((σ * t : ℝ) : EReal) = ⊤ by simp [-EReal.coe_mul],
        intervalLength_coe_top, intervalLength_coe_top, top_add]
    | coe b =>
      rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add,
        intervalLength_coe_coe, intervalLength_coe_coe,
        show b + σ * s - (a - σ * s) = (b + σ * t - (a - σ * t)) + 2 * σ * (s - t) by ring]
      exact ENNReal.ofReal_add_le.trans (by have := hσ; gcongr)

private lemma exists_mem_tGridWarmup_length_le {n : ℕ} (hn : 1 ≤ n) {σ α t : ℝ}
    (hσ : 0 ≤ σ) (ht : 0 ≤ t) (z : Fin n → RStar) :
    ∃ s ∈ tGridWarmup n α,
      (ciWarmup n σ α s).length z ≤
        (ciWarmup n σ α t).length z + ENNReal.ofReal (σ / Real.sqrt n) := by
  let base := tGridBase n α; let δ := tGridStep n α
  have h0_base : (0 : ℝ) ∈ base := Finset.mem_insert_self 0 _
  let S_le := base.filter (· ≤ t)
  have hSne : S_le.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0_base, ht⟩⟩
  let t_lo := S_le.max' hSne
  have ht_lo_mem : t_lo ∈ base := (Finset.mem_filter.mp (S_le.max'_mem hSne)).1
  have ht_lo_le : t_lo ≤ t := (Finset.mem_filter.mp (S_le.max'_mem hSne)).2
  have ht_lo_nn : 0 ≤ t_lo := Finset.le_max' S_le 0 (Finset.mem_filter.mpr ⟨h0_base, ht⟩)
  rcases eq_or_lt_of_le ht_lo_le with heq_t | ht_gt
  · exact ⟨t_lo, Finset.mem_union_left _ ht_lo_mem, heq_t ▸ le_self_add⟩
  · have hδ_le : δ ≤ 1 / (2 * Real.sqrt n) :=
      (min_le_left _ _).trans_eq (by rw [max_eq_right (by exact_mod_cast hn : (1 : ℝ) ≤ n)])
    have hno_cross : ∀ {a b : ℝ}, t_lo < a → a ≤ b → (∀ w ∈ base, w ≤ t_lo ∨ b < w) →
        ∀ m : ℕ, m ≤ n → (m : ℝ) / n < min (qWarmup n α a) (qWarmup n α b) ∨
          max (qWarmup n α a) (qWarmup n α b) < (m : ℝ) / n := by
      intro a b ha hab hsep m hm; by_contra hmid; push Not at hmid
      rw [min_eq_right (antitone_qWarmup n α hab), max_eq_left (antitone_qWarmup n α hab)] at hmid
      obtain ⟨w, hw_mem, hw_eq⟩ :=
        intermediate_value_Icc' hab (continuous_qWarmup n α).continuousOn hmid
      have hgw : gaussianQ w = (m : ℝ) / n - Real.sqrt (Real.log (4 / α) / (2 * n)) := by
        rw [qWarmup_def] at hw_eq; linarith
      have hw_base : w ∈ base := Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), by
          rw [← hgw, gaussianQInv_gaussianQ (ht_lo_nn.trans (ha.le.trans hw_mem.1))]⟩)
      rcases hsep w hw_base with hw_le | hw_gt <;> linarith [hw_mem.1, hw_mem.2]
    let s := t_lo + δ
    have hs_mem : s ∈ tGridWarmup n α :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht_lo_mem)
    rcases le_or_gt s t with hst | hts
    · refine ⟨s, hs_mem, le_trans ?_ le_self_add⟩
      have hsep : ∀ w ∈ base, w ≤ t_lo ∨ t < w := fun w hw ↦
        if hwt : w ≤ t then Or.inl (Finset.le_max' S_le w (Finset.mem_filter.mpr ⟨hw, hwt⟩))
        else Or.inr (not_le.mp hwt)
      obtain ⟨hqm, hqp⟩ := Qn_eq_of_no_grid_between (zero_lt_qWarmup n α s) (zero_lt_qWarmup n α t)
        (hno_cross (lt_add_of_pos_right t_lo (zero_lt_tGridStep n α)) hst hsep) z
      rw [ConfidenceInterval.length_def, ConfidenceInterval.length_def]
      refine intervalLength_mono ?_ ?_
      · rw [ciWarmup_lower, ciWarmup_lower, hqp, sub_eq_add_neg, sub_eq_add_neg,
          ← EReal.coe_neg, ← EReal.coe_neg]; gcongr
      · rw [ciWarmup_upper, ciWarmup_upper, hqm]; gcongr
    · refine ⟨s, hs_mem, ?_⟩
      have hsep : ∀ w ∈ base, w ≤ t_lo ∨ s < w := fun w hw ↦ by
        rcases le_or_gt w t_lo with hle | hgt
        · exact Or.inl hle
        · let diffs := ((base ×ˢ base).image fun p ↦ p.2 - p.1).filter (0 < ·)
          have hdm : w - t_lo ∈ diffs := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
            ⟨(t_lo, w), Finset.mem_product.mpr ⟨ht_lo_mem, hw⟩, rfl⟩, sub_pos.mpr hgt⟩
          have hdne : diffs.Nonempty := ⟨w - t_lo, hdm⟩
          have h1 : δ ≤ diffs.min' hdne / 2 := (min_le_right _ _).trans (by
            change (if h : diffs.Nonempty then diffs.min' h / 2 else 1) ≤ _; simp [hdne])
          exact Or.inr (by linarith [Finset.min'_le diffs _ hdm, sub_pos.mpr hgt])
      obtain ⟨hqm, hqp⟩ := Qn_eq_of_no_grid_between (zero_lt_qWarmup n α t)
        (zero_lt_qWarmup n α s) (hno_cross ht_gt hts.le hsep) z
      rw [ConfidenceInterval.length_def, ConfidenceInterval.length_def, ciWarmup_lower,
        ciWarmup_upper, ciWarmup_lower, ciWarmup_upper, ← hqp, ← hqm]
      refine intervalLength_shift_le _ _ hσ ?_
      calc 2 * σ * (s - t) ≤ 2 * σ * (1 / (2 * Real.sqrt n)) := by gcongr; linarith
        _ = σ / Real.sqrt n := by ring

private def tHatArgminSet (n : ℕ) (σ α : ℝ) (z : Fin n → RStar) : Finset ℝ :=
  (tGridWarmup n α).filter fun t ↦
    (ciWarmup n σ α t).length z ≤
      (tGridWarmup n α).inf' (tGridWarmup_nonempty n α) fun u ↦ (ciWarmup n σ α u).length z

private lemma tHatArgminSet_nonempty (n : ℕ) (σ α : ℝ) (z : Fin n → RStar) :
    (tHatArgminSet n σ α z).Nonempty := by
  obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_inf' (tGridWarmup_nonempty n α)
    fun u ↦ (ciWarmup n σ α u).length z
  exact ⟨t, Finset.mem_filter.mpr ⟨ht, heq.symm.le⟩⟩

/-- Smallest grid point in `tGridWarmup n α` minimizing `(ciWarmup n σ α t).length z`
(`eq:hat-t` repair). -/
def tHatWarmup (n : ℕ) (σ α : ℝ) (z : Fin n → RStar) : ℝ :=
  (tHatArgminSet n σ α z).min' (tHatArgminSet_nonempty n σ α z)

lemma tHatWarmup_def (n : ℕ) (σ α : ℝ) (z : Fin n → RStar) :
    tHatWarmup n σ α z =
      let G := tGridWarmup n α
      let Lmin := G.inf' (tGridWarmup_nonempty n α) fun t ↦ (ciWarmup n σ α t).length z
      let argminSet := G.filter fun t ↦ (ciWarmup n σ α t).length z ≤ Lmin
      have hne : argminSet.Nonempty := by
        obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_inf' (tGridWarmup_nonempty n α)
          fun t ↦ (ciWarmup n σ α t).length z
        exact ⟨t, Finset.mem_filter.mpr ⟨ht, heq.symm.le⟩⟩
      argminSet.min' hne := by
  unfold tHatWarmup tHatArgminSet; rfl

private lemma tHatWarmup_mem (n : ℕ) (σ α : ℝ) (z : Fin n → RStar) :
    tHatWarmup n σ α z ∈ tGridWarmup n α :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
lemma tHatWarmup_nonneg (n : ℕ) (σ α : ℝ) (z : Fin n → RStar) : 0 ≤ tHatWarmup n σ α z :=
  tGridWarmup_nonneg (tHatWarmup_mem n σ α z)
private lemma tHatWarmup_length_le {n : ℕ} (σ α : ℝ) {s : ℝ} (hs : s ∈ tGridWarmup n α)
    (z : Fin n → RStar) :
    (ciWarmup n σ α (tHatWarmup n σ α z)).length z ≤ (ciWarmup n σ α s).length z := by
  have hm := (Finset.mem_filter.mp (Finset.min'_mem _ (tHatArgminSet_nonempty n σ α z))).2
  exact hm.trans (Finset.inf'_le (fun u ↦ (ciWarmup n σ α u).length z) hs)

private lemma measurableSet_tHatWarmup_eq (n : ℕ) (σ α t : ℝ) (ht : t ∈ tGridWarmup n α) :
    MeasurableSet {z : Fin n → RStar | tHatWarmup n σ α z = t} := by
  let G := tGridWarmup n α
  have heq : {z : Fin n → RStar | tHatWarmup n σ α z = t} =
      (⋂ s ∈ G, {z | (ciWarmup n σ α t).length z ≤ (ciWarmup n σ α s).length z}) ∩
      (⋂ s ∈ G.filter (· < t),
        {z | (ciWarmup n σ α t).length z < (ciWarmup n σ α s).length z}) := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter]
    refine ⟨?_, fun ⟨hle_all, hlt_lt⟩ ↦ ?_⟩
    · rintro rfl; refine ⟨fun s hs ↦ tHatWarmup_length_le σ α hs z, fun s ⟨hs, hslt⟩ ↦ ?_⟩
      by_contra hge
      have hmem : s ∈ tHatArgminSet n σ α z := Finset.mem_filter.mpr
        ⟨hs, (not_lt.mp hge).trans (Finset.mem_filter.mp
          (Finset.min'_mem _ (tHatArgminSet_nonempty n σ α z))).2⟩
      exact absurd hslt (not_lt.mpr (Finset.min'_le _ s hmem))
    · have ht_mem : t ∈ tHatArgminSet n σ α z := Finset.mem_filter.mpr
        ⟨ht, (Finset.le_inf'_iff (tGridWarmup_nonempty n α) _).mpr hle_all⟩
      refine le_antisymm (Finset.min'_le _ t ht_mem) ?_
      by_contra hlt_min; have hm := Finset.min'_mem _ (tHatArgminSet_nonempty n σ α z)
      exact not_lt.mpr ((Finset.mem_filter.mp hm).2.trans (Finset.inf'_le _ ht))
        (hlt_lt _ ⟨(Finset.mem_filter.mp hm).1, not_le.mp hlt_min⟩)
  rw [heq]
  exact (MeasurableSet.biInter G.countable_toSet fun s _ ↦
    measurableSet_le (ciWarmup n σ α t).measurable_length
      (ciWarmup n σ α s).measurable_length).inter
    (MeasurableSet.biInter (G.filter (· < t)).countable_toSet fun s _ ↦
      measurableSet_lt (ciWarmup n σ α t).measurable_length
        (ciWarmup n σ α s).measurable_length)

private lemma measurable_comp_tHatWarmup {γ : Type*} [MeasurableSpace γ] (n : ℕ) (σ α : ℝ)
    (F : ℝ → (Fin n → RStar) → γ) (hF : ∀ t ∈ tGridWarmup n α, Measurable (F t)) :
    Measurable (fun z : Fin n → RStar ↦ F (tHatWarmup n σ α z) z) := fun B hB ↦ by
  rw [show (fun z ↦ F (tHatWarmup n σ α z) z) ⁻¹' B =
      ⋃ t ∈ tGridWarmup n α, ({z | tHatWarmup n σ α z = t} ∩ (F t ⁻¹' B)) by
    ext z; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ ⟨tHatWarmup n σ α z, tHatWarmup_mem n σ α z, rfl, hz⟩,
      by rintro ⟨t, _, rfl, hz⟩; exact hz⟩]
  exact MeasurableSet.biUnion (tGridWarmup n α).countable_toSet fun t ht ↦
    (measurableSet_tHatWarmup_eq n σ α t ht).inter (hF t ht hB)

/-- Adaptive warm-up confidence interval $\widehat{\mathrm{CI}}^{(1)}_{n,\sigma,\alpha}(\hat{t})$
evaluated at the finite-grid selector `tHatWarmup`. -/
def ciWarmupAdaptive (n : ℕ) (σ α : ℝ) : ConfidenceInterval n where
  lower z := (ciWarmup n σ α (tHatWarmup n σ α z)).lower z
  upper z := (ciWarmup n σ α (tHatWarmup n σ α z)).upper z
  measurable_lower := measurable_comp_tHatWarmup n σ α
    (fun t z ↦ (ciWarmup n σ α t).lower z) fun t _ ↦ (ciWarmup n σ α t).measurable_lower
  measurable_upper := measurable_comp_tHatWarmup n σ α
    (fun t z ↦ (ciWarmup n σ α t).upper z) fun t _ ↦ (ciWarmup n σ α t).measurable_upper

@[simp] lemma ciWarmupAdaptive_lower (n : ℕ) (σ α : ℝ) (z : Fin n → RStar) :
    (ciWarmupAdaptive n σ α).lower z = (ciWarmup n σ α (tHatWarmup n σ α z)).lower z := by
  unfold ciWarmupAdaptive; rfl

@[simp] lemma ciWarmupAdaptive_upper (n : ℕ) (σ α : ℝ) (z : Fin n → RStar) :
    (ciWarmupAdaptive n σ α).upper z = (ciWarmup n σ α (tHatWarmup n σ α z)).upper z := by
  unfold ciWarmupAdaptive; rfl

lemma ciWarmupAdaptive_def (n : ℕ) (σ α : ℝ) (z : Fin n → RStar) :
    (ciWarmupAdaptive n σ α).set z = (ciWarmup n σ α (tHatWarmup n σ α z)).set z := by
  rw [ConfidenceInterval.set_def, ConfidenceInterval.set_def, ciWarmupAdaptive_lower,
    ciWarmupAdaptive_upper]

/-- Finite-grid approximate optimality of `ciWarmupAdaptive`: for all `t ≥ 0`, `σ ≥ 0`, `1 ≤ n`,
its length exceeds `(ciWarmup n σ α t).length z` by at most `σ / √n`. -/
theorem ciWarmupAdaptive_length_le {n : ℕ} (hn : 1 ≤ n) {σ α t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (z : Fin n → RStar) :
    (ciWarmupAdaptive n σ α).length z ≤
      (ciWarmup n σ α t).length z + ENNReal.ofReal (σ / Real.sqrt n) := by
  obtain ⟨s, hs_mem, hs_le⟩ := exists_mem_tGridWarmup_length_le hn hσ ht z
  rw [ConfidenceInterval.length_def, ciWarmupAdaptive_lower, ciWarmupAdaptive_upper,
    ← ConfidenceInterval.length_def]
  exact (tHatWarmup_length_le σ α hs_mem z).trans hs_le

/-! ### Section 3: Minimax Length Rate for Known `σ` (`prop:all-param-known`(b), `B.2`) -/
/-- Upper bound `QnMinus z p ≤ Zmax z` for `0 < p`. -/
lemma QnMinus_le_Zmax {n : ℕ} (z : Fin n → RStar) {p : ℝ} (hp : 0 < p) :
    QnMinus z p ≤ Zmax z := by
  by_cases hobs : (obsSet z).Nonempty
  · simp only [Zmax_def, hobs, ↓reduceDIte]
    let M := (obsSet z).sup' hobs fun i ↦ (z i).toReal
    rw [QnMinus_le_coe_iff hp M]
    have hcdf : empCdf z M = pHat z := by
      rw [empCdf_def, pHat_def]
      refine congrArg (fun k : ℕ ↦ (k : ℝ) / n) (congrArg Finset.card ?_)
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_obsSet]
      exact ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, Finset.le_sup' (fun j ↦ (z j).toReal) (mem_obsSet.mpr hi)⟩⟩
    exact if hle : p ≤ pHat z then Or.inl ⟨hle, hcdf ▸ hle⟩
      else Or.inr ⟨not_le.mp hle, by simp only [Zmax_def, hobs, ↓reduceDIte]; exact le_rfl⟩
  · simp only [Zmax_def, hobs, ↓reduceDIte, le_top]

/-- Lower bound `Zmin z ≤ QnPlus z p` for `0 ≤ p`. -/
lemma Zmin_le_QnPlus {n : ℕ} (z : Fin n → RStar) {p : ℝ} (hp : 0 ≤ p) :
    Zmin z ≤ QnPlus z p := by
  by_cases hobs : (obsSet z).Nonempty
  · simp only [Zmin_def, hobs, ↓reduceDIte]
    by_contra hlt; obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt (not_le.mp hlt)
    have hzm : ((q : ℝ) : EReal) < Zmin z := by simp only [Zmin_def, hobs, ↓reduceDIte]; exact hq2
    exact not_lt.mpr hq1.le ((coe_lt_QnPlus_iff hp (q : ℝ)).mpr
      (if hplt : p < pHat z then Or.inl ⟨hplt, by rwa [empSurv_eq_pHat_of_lt_Zmin hzm]⟩
       else Or.inr ⟨not_lt.mp hplt, hzm⟩))
  · simp only [Zmin_def, hobs, ↓reduceDIte, bot_le]

/-- Finite-real representation of `QnMinus z p` and `QnPlus z p` when `obsSet z` is nonempty. -/
lemma Qn_eq_coe_toReal_of_nonempty {n : ℕ} {z : Fin n → RStar}
    (hobs : (obsSet z).Nonempty) {p : ℝ} (hp : 0 < p) :
    QnMinus z p = ((QnMinus z p).toReal : EReal) ∧
      QnPlus z p = ((QnPlus z p).toReal : EReal) := by
  have hmin_ne : Zmin z ≠ ⊥ := by simp only [Zmin_def, hobs, ↓reduceDIte]; exact EReal.coe_ne_bot _
  have hmax_ne : Zmax z ≠ ⊤ := by simp only [Zmax_def, hobs, ↓reduceDIte]; exact EReal.coe_ne_top _
  exact ⟨(EReal.coe_toReal (fun h ↦ hmax_ne (top_le_iff.mp (h ▸ QnMinus_le_Zmax z hp)))
      (fun h ↦ hmin_ne (le_bot_iff.mp (h ▸ Zmin_le_QnMinus z hp)))).symm,
    (EReal.coe_toReal (fun h ↦ hmax_ne (top_le_iff.mp (h ▸ QnPlus_le_Zmax z hp.le)))
      (fun h ↦ hmin_ne (le_bot_iff.mp (h ▸ Zmin_le_QnPlus z hp.le)))).symm⟩


/-- Extreme values `QnMinus z p = ⊤` and `QnPlus z p = ⊥` when `obsSet z` is empty. -/
lemma Qn_eq_top_bot_of_not_nonempty {n : ℕ} {z : Fin n → RStar}
    (hobs : ¬ (obsSet z).Nonempty) {p : ℝ} (hp : 0 < p) : QnMinus z p = ⊤ ∧ QnPlus z p = ⊥ := by
  have hp0 : pHat z = 0 := by rw [pHat_def, Finset.not_nonempty_iff_eq_empty.mp hobs]; simp
  refine ⟨top_le_iff.mp ?_, le_bot_iff.mp ?_⟩
  · by_contra hlt; obtain ⟨q, hq1, _⟩ := EReal.exists_rat_btwn_of_lt (not_le.mp hlt)
    rcases (QnMinus_le_coe_iff hp q).mp hq1.le with ⟨h1, _⟩ | ⟨_, h2⟩
    exacts [by linarith, absurd ((Zmax_le_coe_iff z q).mp h2).1 hobs]
  · by_contra hlt; obtain ⟨q, _, hq2⟩ := EReal.exists_rat_btwn_of_lt (not_le.mp hlt)
    rcases (coe_lt_QnPlus_iff hp.le q).mp hq2 with ⟨h1, _⟩ | ⟨_, h2⟩
    exacts [by linarith, absurd ((coe_lt_Zmin_iff z q).mp h2).1 hobs]

end Papers.arxiv_2609_28336

end
