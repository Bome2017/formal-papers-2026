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

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2605_15507.Defs
public import TauCeti.Probability.Distributions.Mixture.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2605_15507.TransformAndEM

/-!
# Reverse-Waterfilling Optimality, KKT Stationarity, and Mixture Converse Bounds

This module formalizes the single global reverse-waterfilling characterization of the
conditional Gaussian-mixture rate–distortion benchmark (`arXiv:2605.15507v1`, Theorem 1,
Appendix A `\label{app:proof_water}`), its extended-real
`ℝ≥0∞` boundary bridges across all `μ ≥ 0` and `D : ℝ`, and the single-letter Gaussian and
mixture test-channel converse bounds (Theorem 2, Appendix B
`\label{app:proof_converse}`):

1. **Reverse-waterfilling optimality and Theorem 1**:
   - Per-eigenmode KKT inequalities `modeRate_add_sub_div_le_modeRate`,
     `modeRate_add_sub_div_lt_modeRate_of_ne`, `modeRate_add_sub_div_eq_modeRate_iff`, and
     `modeDistortion_eq_modeDistortion_iff`.
   - Per-component and single global water level optimality
     `componentRDFunction_eq_componentWaterfillingRate`,
     `condRDFunction_eq_globalWaterfillingRate`, monotonicity
     `globalWaterfillingDistortion_mono` and `globalWaterfillingRate_anti`, and
     intermediate-value parameterization `exists_globalWaterfillingDistortion_eq`.
   - Zero-rate high-distortion regimes (`componentRDFunction_eq_zero_of_ge`,
     `condRDFunction_eq_zero_of_ge`, `condERDFunction_eq_zero_of_ge`) and extended-real
     `ℝ≥0∞` bridges (`componentERDFunction_eq_ofReal_componentRDFunction`,
     `condERDFunction_eq_ofReal_condRDFunction`,
     `condERDFunction_eq_globalEWaterfillingRate`,
     `exists_globalWaterfilling_for_condERDFunction`, `globalEWaterfillingRate_anti`,
     `condERDFunction_antitone`).
2. **Appendix A KKT stationarity**:
   - Piecewise derivatives `hasDerivAt_componentWaterfillingRate` and
     `hasDerivAt_componentWaterfillingDistortion`, derivative ratio
     `componentWaterfilling_deriv_ratio`, and prior cancellation
     `kkt_stationarity_waterLevel_eq`.
3. **Single-letter Gaussian and mixture test-channel converse bounds**:
   - Differential-entropy lower bounds `ereal_mul_modeRate_le_diffEntropy_sub` and
     `modeRate_le_inv_log_two_mul_diffEntropy_sub` via
     `InformationTheory.diffEntropy_le_of_variance_le`.
   - Mixture mutual-information conditioning bounds
     `klDiv_fst_prod_finiteMixtureMeasure_eq_mutualInfo_add`,
     `sum_weights_mutualInfo_le_sum_weights_klDiv_ennreal`,
     `sum_weights_toReal_mutualInfo_le_sum_weights_toReal_klDiv`, and
     `condRDFunction_le_unconditional_mixture_testChannel_rate`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_15507

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Fundamental KKT waterfilling inequalities and single global water level -/

section WaterfillingOptimality

variable {κ ι : Type*}

private lemma sum_weights_real [Fintype κ] (p : StdSimplex ℝ≥0 κ) :
    ∑ c : κ, (p.weights c : ℝ) = 1 := by exact_mod_cast p.total_of_fintype

private lemma exists_weights_pos (p : StdSimplex ℝ≥0 κ) : ∃ c : κ, 0 < p.weights c := by
  obtain ⟨c, hc⟩ := p.support_weights_nonempty
  exact ⟨c, pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hc)⟩

private lemma componentRDFunction_nonneg [Fintype ι] (lam_c : ι → ℝ) (D_c : ℝ) :
    0 ≤ componentRDFunction lam_c D_c := by
  rw [componentRDFunction_def]
  exact Real.sInf_nonneg (Set.forall_mem_image.2 fun d _ ↦ by
    rw [componentModeRateSum_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ modeRate_nonneg _ _))

private lemma condRDFunction_nonneg [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (D : ℝ) :
    0 ≤ condRDFunction p lam D := by
  rw [condRDFunction_def]
  exact Real.sInf_nonneg (Set.forall_mem_image.2 fun D_c _ ↦
    Finset.sum_nonneg fun c _ ↦
      mul_nonneg (NNReal.coe_nonneg _) (componentRDFunction_nonneg _ _))

private lemma ennreal_le_of_forall_pos_le_add {a b : ℝ≥0∞} (hb : b ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ENNReal.ofReal ε) : a ≤ b := by
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top⟩) (h 1 zero_lt_one)
  refine (ENNReal.toReal_le_toReal ha hb).mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have h1 := (ENNReal.toReal_le_toReal ha
    (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top⟩)).mpr (h ε hε)
  rwa [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h1

private lemma ofReal_componentModeRateSum [Fintype ι] [Nonempty ι]
    (lam_c : ι → ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    ENNReal.ofReal (componentModeRateSum lam_c d) =
      ∑ i : ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam_c i) (d i) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [componentModeRateSum_def]
  simp_rw [eModeRate_of_pos _ (hd _), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hn_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
    ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (modeRate_nonneg _ _), ← Finset.mul_sum]

private lemma componentERDFunction_eq_top_of_nonpos [Fintype ι] [Nonempty ι]
    {lam_c : ι → ℝ} (hlam : ∀ i, 0 < lam_c i) {D_c : ℝ} (hD : D_c ≤ 0) :
    componentERDFunction lam_c D_c = ⊤ := by
  rw [componentERDFunction_def, sInf_eq_top]
  rintro s ⟨d, ⟨hd_nn, hd_sum⟩, rfl⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : (Fintype.card ι : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hdi₀ : d i₀ = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hd_nn i).mp
    (le_antisymm
      (nonpos_of_mul_nonpos_right (componentModeDistortionSum_def d ▸ hd_sum.trans hD)
        (inv_pos.mpr hn_pos))
      (Finset.sum_nonneg fun i _ ↦ hd_nn i)) i₀ (Finset.mem_univ i₀)
  have hle := Finset.single_le_sum
    (f := fun i ↦ (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam_c i) (d i))
    (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)
  rw [eModeRate_of_nonpos_of_pos hdi₀.le (hlam i₀), ENNReal.mul_top hinv] at hle
  exact top_le_iff.mp hle

private lemma condERDFunction_eq_top_of_nonpos [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i)
    {D : ℝ} (hD : D ≤ 0) :
    condERDFunction p lam D = ⊤ := by
  rw [condERDFunction_def, sInf_eq_top]
  rintro r ⟨D_c, ⟨hD_c_nn, hD_c_sum⟩, rfl⟩
  obtain ⟨c₀, hc₀⟩ := exists_weights_pos p
  have hc₀_pos : 0 < (p.weights c₀ : ℝ) := NNReal.coe_pos.mpr hc₀
  have hc₀_enn : (p.weights c₀ : ℝ≥0∞) ≠ 0 := by simpa [ENNReal.coe_eq_zero] using hc₀_pos.ne'
  have hDc₀ : D_c c₀ = 0 := (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
    mul_nonneg (NNReal.coe_nonneg _) (hD_c_nn c)).mp (le_antisymm (hD_c_sum.trans hD)
      (Finset.sum_nonneg fun c _ ↦ mul_nonneg (NNReal.coe_nonneg _) (hD_c_nn c))) c₀
      (Finset.mem_univ c₀))).resolve_left hc₀_pos.ne'
  have hle := Finset.single_le_sum
    (f := fun c ↦ (p.weights c : ℝ≥0∞) * componentERDFunction (lam c) (D_c c))
    (fun _ _ ↦ zero_le) (Finset.mem_univ c₀)
  rw [componentERDFunction_eq_top_of_nonpos (hlam c₀) hDc₀.le, ENNReal.mul_top hc₀_enn] at hle
  exact top_le_iff.mp hle

private lemma globalWaterfillingDistortion_zero [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i) :
    globalWaterfillingDistortion p lam 0 = 0 := by
  rw [globalWaterfillingDistortion_def, mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun c _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [modeDistortion_def]
  exact min_eq_right (hlam c i).le

private lemma globalWaterfillingDistortion_pos [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i)
    {μ : ℝ} (hμ : 0 < μ) :
    0 < globalWaterfillingDistortion p lam μ := by
  obtain ⟨c₀, hc₀⟩ := exists_weights_pos p
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [globalWaterfillingDistortion_def]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) ?_
  exact Finset.sum_pos'
    (fun c _ ↦ mul_nonneg (NNReal.coe_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ (lt_min (hlam c i) hμ).le.trans_eq
        (modeDistortion_def _ _).symm))
    ⟨c₀, Finset.mem_univ c₀, mul_pos (NNReal.coe_pos.mpr hc₀)
      (Finset.sum_pos (fun i _ ↦ by rw [modeDistortion_def]; exact lt_min (hlam c₀ i) hμ)
        Finset.univ_nonempty)⟩

/-- For positive eigenvalue `lam` and positive water level `μ`, `modeDistortion lam μ > 0`. -/
theorem modeDistortion_pos {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    0 < modeDistortion lam μ := by
  rw [modeDistortion_def]
  exact lt_min hlam hμ

/-- Evaluating `modeRate lam` at `modeDistortion lam μ` recovers `modeRate lam μ`. -/
theorem modeRate_modeDistortion_eq {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    modeRate lam (modeDistortion lam μ) = modeRate lam μ := by
  rw [modeDistortion_def, modeRate_def, modeRate_def]
  rcases le_total lam μ with hle | hle
  · rw [min_eq_left hle, div_self hlam.ne', Real.logb_one, max_self,
      max_eq_left (Real.logb_nonpos one_lt_two (div_nonneg hlam.le hμ.le)
        ((div_le_one hμ).mpr hle))]
  · rw [min_eq_right hle]

/-- Unified logarithm representation: `modeRate lam μ = log(lam / min(lam, μ)) / (2 log 2)`. -/
theorem modeRate_eq_log_div_modeDistortion {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    modeRate lam μ = Real.log (lam / modeDistortion lam μ) / (2 * Real.log 2) := by
  rw [modeRate_def, modeDistortion_def, Real.logb]
  rcases le_total lam μ with hle | hle
  · have hnp : Real.log (lam / μ) ≤ 0 :=
      Real.log_nonpos (div_nonneg hlam.le hμ.le) ((div_le_one hμ).mpr hle)
    rw [min_eq_left hle, div_self hlam.ne', Real.log_one, zero_div,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg hnp (Real.log_pos one_lt_two).le), mul_zero]
  · have hnn : 0 ≤ Real.log (lam / μ) := Real.log_nonneg ((one_le_div hμ).mpr hle)
    rw [min_eq_right hle, max_eq_right (div_nonneg hnn (Real.log_pos one_lt_two).le)]
    ring

private lemma sub_div_le_sub_modeDistortion_div {lam μ d : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    (modeDistortion lam μ - d) / μ ≤
      (modeDistortion lam μ - modeDistortion lam d) / modeDistortion lam μ := by
  have hd₀ : 0 < modeDistortion lam μ := modeDistortion_pos hlam hμ
  have hd₁_le_d : modeDistortion lam d ≤ d := by
    rw [modeDistortion_def]; exact min_le_right lam d
  rcases le_total μ lam with hle | hle
  · have heq : modeDistortion lam μ = μ := by
      rw [modeDistortion_def]; exact min_eq_right hle
    rw [heq]; exact div_le_div_of_nonneg_right (by linarith) hμ.le
  · have heq : modeDistortion lam μ = lam := by
      rw [modeDistortion_def]; exact min_eq_left hle
    have hnum_nn : 0 ≤ modeDistortion lam μ - modeDistortion lam d := by
      rw [heq, modeDistortion_def]; exact sub_nonneg.mpr (min_le_left lam d)
    exact (div_le_div_of_nonneg_right (by linarith) hμ.le).trans
      (div_le_div_of_nonneg_left hnum_nn hd₀ (heq.symm ▸ hle))

private lemma modeRate_sub_modeRate_eq {lam μ d : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (hd : 0 < d) :
    modeRate lam d - modeRate lam μ =
      -Real.log (modeDistortion lam d / modeDistortion lam μ) / (2 * Real.log 2) := by
  have hd₀ : 0 < modeDistortion lam μ := modeDistortion_pos hlam hμ
  have hd₁ : 0 < modeDistortion lam d := modeDistortion_pos hlam hd
  have hdiv : (lam / modeDistortion lam d) / (lam / modeDistortion lam μ) =
      (modeDistortion lam d / modeDistortion lam μ)⁻¹ := by
    field_simp [hlam.ne', hd₀.ne', hd₁.ne']
  rw [modeRate_eq_log_div_modeDistortion hlam hd, modeRate_eq_log_div_modeDistortion hlam hμ,
    ← sub_div, ← Real.log_div (div_pos hlam hd₁).ne' (div_pos hlam hd₀).ne', hdiv, Real.log_inv]

/-- Fundamental KKT reverse-waterfilling inequality: for `0 < lam`, `0 < μ`, and `0 < d`,
`modeRate lam μ + (modeDistortion lam μ - d) / (2 * Real.log 2 * μ) ≤ modeRate lam d`. -/
theorem modeRate_add_sub_div_le_modeRate {lam μ d : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hd : 0 < d) :
    modeRate lam μ + (modeDistortion lam μ - d) / (2 * Real.log 2 * μ) ≤ modeRate lam d := by
  set d₀ := modeDistortion lam μ
  set d₁ := modeDistortion lam d
  have hd₀ : 0 < d₀ := modeDistortion_pos hlam hμ
  have hd₁ : 0 < d₁ := modeDistortion_pos hlam hd
  have hlog2 : 0 < 2 * Real.log 2 := by positivity
  have hlog_le : (d₀ - d₁) / d₀ ≤ -Real.log (d₁ / d₀) := by
    have h1 : d₁ / d₀ - 1 = -((d₀ - d₁) / d₀) := by field_simp [hd₀.ne']; ring
    linarith [Real.log_le_sub_one_of_pos (div_pos hd₁ hd₀)]
  have hdiv := div_le_div_of_nonneg_right
    ((sub_div_le_sub_modeDistortion_div hlam hμ).trans hlog_le) hlog2.le
  rw [div_div, mul_comm μ (2 * Real.log 2), ← modeRate_sub_modeRate_eq hlam hμ hd] at hdiv
  linarith

/-- Strict KKT reverse-waterfilling inequality when `d ≠ modeDistortion lam μ`. -/
theorem modeRate_add_sub_div_lt_modeRate_of_ne {lam μ d : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hd : 0 < d) (hne : d ≠ modeDistortion lam μ) :
    modeRate lam μ + (modeDistortion lam μ - d) / (2 * Real.log 2 * μ) < modeRate lam d := by
  set d₀ := modeDistortion lam μ
  set d₁ := modeDistortion lam d
  have hd₀ : 0 < d₀ := modeDistortion_pos hlam hμ
  have hd₁ : 0 < d₁ := modeDistortion_pos hlam hd
  have hlog2 : 0 < 2 * Real.log 2 := by positivity
  have hlt : (d₀ - d) / μ < -Real.log (d₁ / d₀) := by
    by_cases h1 : d₁ = d₀
    · have hd_le : d₁ ≤ d := by
        dsimp [d₁]; rw [modeDistortion_def]; exact min_le_right lam d
      have hd_gt : d₀ < d := lt_of_le_of_ne (h1 ▸ hd_le) hne.symm
      rw [h1, div_self hd₀.ne', Real.log_one, neg_zero]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hd_gt) hμ
    · have hratio_ne : d₁ / d₀ ≠ 1 := fun hr ↦ h1 ((div_eq_one_iff_eq hd₀.ne').mp hr)
      have hsub : d₁ / d₀ - 1 = -((d₀ - d₁) / d₀) := by field_simp [hd₀.ne']; ring
      have hlog_lt : (d₀ - d₁) / d₀ < -Real.log (d₁ / d₀) := by
        linarith [Real.log_lt_sub_one_of_pos (div_pos hd₁ hd₀) hratio_ne]
      exact (sub_div_le_sub_modeDistortion_div hlam hμ).trans_lt hlog_lt
  have hdiv := div_lt_div_of_pos_right hlt hlog2
  rw [div_div, mul_comm μ (2 * Real.log 2), ← modeRate_sub_modeRate_eq hlam hμ hd] at hdiv
  linarith

/-- Equality holds in `modeRate_add_sub_div_le_modeRate` iff `d = modeDistortion lam μ`. -/
theorem modeRate_add_sub_div_eq_modeRate_iff {lam μ d : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hd : 0 < d) :
    modeRate lam μ + (modeDistortion lam μ - d) / (2 * Real.log 2 * μ) = modeRate lam d ↔
      d = modeDistortion lam μ := by
  refine ⟨fun heq ↦ by_contra fun hne ↦
    (modeRate_add_sub_div_lt_modeRate_of_ne hlam hμ hd hne).ne heq, fun hEq ↦ ?_⟩
  rw [hEq, sub_self, zero_div, add_zero, modeRate_modeDistortion_eq hlam hμ]

/-- Characterization of when two water levels `μ, μ'` yield the same waterfilling distortion. -/
theorem modeDistortion_eq_modeDistortion_iff {lam μ μ' : ℝ} :
    modeDistortion lam μ' = modeDistortion lam μ ↔
      (lam ≤ μ ∧ lam ≤ μ') ∨ μ' = modeDistortion lam μ := by
  simp only [modeDistortion_def]
  rcases le_total lam μ with hμ | hμ <;> rcases le_total lam μ' with hμ' | hμ'
  · rw [min_eq_left hμ, min_eq_left hμ']; exact ⟨fun _ ↦ Or.inl ⟨hμ, hμ'⟩, fun _ ↦ rfl⟩
  · rw [min_eq_left hμ, min_eq_right hμ']
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ le_antisymm hμ' h2) id⟩
  · rw [min_eq_right hμ, min_eq_left hμ']
    exact ⟨fun h ↦ Or.inl ⟨h.le, hμ'⟩,
      fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ le_antisymm h1 hμ) (fun h2 ↦ le_antisymm (h2 ▸ hμ') hμ)⟩
  · rw [min_eq_right hμ, min_eq_right hμ']
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ by linarith) id⟩

/-- Per-component KKT inequality relating `componentWaterfillingRate` and `componentModeRateSum`.
-/
theorem componentWaterfillingRate_add_sub_div_le_componentModeRateSum [Fintype ι]
    {lam_c d : ι → ℝ} {μ_c : ℝ} (hlam : ∀ i, 0 < lam_c i) (hμ : 0 < μ_c)
    (hd : ∀ i, 0 < d i) :
    componentWaterfillingRate lam_c μ_c +
        (componentWaterfillingDistortion lam_c μ_c - componentModeDistortionSum d) /
          (2 * Real.log 2 * μ_c) ≤
      componentModeRateSum lam_c d := by
  have hsum : (∑ i : ι, modeRate (lam_c i) μ_c) +
      ((∑ i : ι, modeDistortion (lam_c i) μ_c) - ∑ i : ι, d i) / (2 * Real.log 2 * μ_c) ≤
        ∑ i : ι, modeRate (lam_c i) (d i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ modeRate_add_sub_div_le_modeRate (hlam i) hμ (hd i)
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι)))
  rw [componentWaterfillingRate_def, componentWaterfillingDistortion_def,
    componentModeDistortionSum_def, componentModeRateSum_def]
  linarith [show (Fintype.card ι : ℝ)⁻¹ * ((∑ i : ι, modeRate (lam_c i) μ_c) +
      ((∑ i : ι, modeDistortion (lam_c i) μ_c) - ∑ i : ι, d i) / (2 * Real.log 2 * μ_c)) =
    (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, modeRate (lam_c i) μ_c) +
      ((Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, modeDistortion (lam_c i) μ_c) -
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, d i) / (2 * Real.log 2 * μ_c) by ring]

/-- Per-component reverse-waterfilling rate lower bound over `componentFeasibleModeDistortions`. -/
theorem componentWaterfillingRate_le_componentModeRateSum [Fintype ι]
    {lam_c d : ι → ℝ} {μ_c : ℝ} (hlam : ∀ i, 0 < lam_c i) (hμ : 0 < μ_c)
    (hd : d ∈ componentFeasibleModeDistortions (componentWaterfillingDistortion lam_c μ_c)) :
    componentWaterfillingRate lam_c μ_c ≤ componentModeRateSum lam_c d := by
  obtain ⟨hd_pos, hd_sum⟩ := mem_componentFeasibleModeDistortions_iff.mp hd
  have hkkt := componentWaterfillingRate_add_sub_div_le_componentModeRateSum hlam hμ hd_pos
  have hnn : 0 ≤ (componentWaterfillingDistortion lam_c μ_c - componentModeDistortionSum d) /
      (2 * Real.log 2 * μ_c) := div_nonneg (sub_nonneg.mpr hd_sum) (by positivity)
  linarith

/-- Per-component Gaussian rate–distortion optimality:
`componentRDFunction lam_c (componentWaterfillingDistortion lam_c μ_c) =
componentWaterfillingRate lam_c μ_c`. -/
theorem componentRDFunction_eq_componentWaterfillingRate [Fintype ι]
    {lam_c : ι → ℝ} {μ_c : ℝ} (hlam : ∀ i, 0 < lam_c i) (hμ : 0 < μ_c) :
    componentRDFunction lam_c (componentWaterfillingDistortion lam_c μ_c) =
      componentWaterfillingRate lam_c μ_c := by
  rw [componentRDFunction_def]
  set d₀ : ι → ℝ := fun i ↦ modeDistortion (lam_c i) μ_c
  have hd₀_sum : componentModeDistortionSum d₀ = componentWaterfillingDistortion lam_c μ_c := by
    rw [componentModeDistortionSum_def, componentWaterfillingDistortion_def]
  have hd₀_mem : d₀ ∈ componentFeasibleModeDistortions
      (componentWaterfillingDistortion lam_c μ_c) :=
    mem_componentFeasibleModeDistortions_iff.mpr
      ⟨fun i ↦ modeDistortion_pos (hlam i) hμ, hd₀_sum.le⟩
  have hd₀_rate : componentModeRateSum lam_c d₀ = componentWaterfillingRate lam_c μ_c := by
    simp only [componentModeRateSum_def, componentWaterfillingRate_def, d₀,
      modeRate_modeDistortion_eq (hlam _) hμ]
  have hlb := Set.forall_mem_image.2 fun d hd ↦
    componentWaterfillingRate_le_componentModeRateSum hlam hμ hd
  exact le_antisymm (hd₀_rate ▸ csInf_le ⟨_, hlb⟩ ⟨d₀, hd₀_mem, rfl⟩)
    (le_csInf ⟨_, ⟨d₀, hd₀_mem, rfl⟩⟩ hlb)

/-- Decomposition of `jointModeRate` as the prior-weighted sum of `componentModeRateSum`. -/
theorem jointModeRate_eq_sum_componentModeRateSum [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam d : κ → ι → ℝ) :
    jointModeRate p lam d =
      ∑ c : κ, (p.weights c : ℝ) * componentModeRateSum (lam c) (d c) := by
  rw [jointModeRate_def, Finset.mul_sum]
  simp_rw [componentModeRateSum_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Decomposition of `jointModeDistortion` as the prior-weighted sum of
`componentModeDistortionSum`. -/
theorem jointModeDistortion_eq_sum_componentModeDistortionSum [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (d : κ → ι → ℝ) :
    jointModeDistortion p d =
      ∑ c : κ, (p.weights c : ℝ) * componentModeDistortionSum (d c) := by
  rw [jointModeDistortion_def, Finset.mul_sum]
  simp_rw [componentModeDistortionSum_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Decomposition of `globalWaterfillingRate` as the prior-weighted sum of
`componentWaterfillingRate`. -/
theorem globalWaterfillingRate_eq_sum_componentWaterfillingRate [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (μ : ℝ) :
    globalWaterfillingRate p lam μ =
      ∑ c : κ, (p.weights c : ℝ) * componentWaterfillingRate (lam c) μ := by
  rw [globalWaterfillingRate_def, Finset.mul_sum]
  simp_rw [componentWaterfillingRate_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Decomposition of `globalWaterfillingDistortion` as the prior-weighted sum of
`componentWaterfillingDistortion`. -/
theorem globalWaterfillingDistortion_eq_sum_componentWaterfillingDistortion [Fintype κ]
    [Fintype ι] (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (μ : ℝ) :
    globalWaterfillingDistortion p lam μ =
      ∑ c : κ, (p.weights c : ℝ) * componentWaterfillingDistortion (lam c) μ := by
  rw [globalWaterfillingDistortion_def, Finset.mul_sum]
  simp_rw [componentWaterfillingDistortion_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Weighted KKT inequality across all mixture components and eigenmodes for a single global water
level `μ`. -/
theorem globalWaterfillingRate_add_sub_div_le_jointModeRate [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) {lam d : κ → ι → ℝ} {μ : ℝ} (hlam : ∀ c i, 0 < lam c i)
    (hμ : 0 < μ) (hd : ∀ c i, 0 < d c i) :
    globalWaterfillingRate p lam μ +
        (globalWaterfillingDistortion p lam μ - jointModeDistortion p d) /
          (2 * Real.log 2 * μ) ≤
      jointModeRate p lam d := by
  rw [globalWaterfillingRate_eq_sum_componentWaterfillingRate,
    globalWaterfillingDistortion_eq_sum_componentWaterfillingDistortion,
    jointModeDistortion_eq_sum_componentModeDistortionSum,
    jointModeRate_eq_sum_componentModeRateSum, ← Finset.sum_sub_distrib, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hc := componentWaterfillingRate_add_sub_div_le_componentModeRateSum (hlam c) hμ (hd c)
  have hmul := mul_le_mul_of_nonneg_left hc (NNReal.coe_nonneg (p.weights c))
  linarith [show (p.weights c : ℝ) * (componentWaterfillingRate (lam c) μ +
      (componentWaterfillingDistortion (lam c) μ - componentModeDistortionSum (d c)) /
        (2 * Real.log 2 * μ)) =
    (p.weights c : ℝ) * componentWaterfillingRate (lam c) μ +
      ((p.weights c : ℝ) * componentWaterfillingDistortion (lam c) μ -
        (p.weights c : ℝ) * componentModeDistortionSum (d c)) / (2 * Real.log 2 * μ) by ring]

/-- Single global water level rate optimality over `jointRDFeasibleDistortions`. -/
theorem globalWaterfillingRate_le_jointModeRate [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) {lam d : κ → ι → ℝ} {μ : ℝ} (hlam : ∀ c i, 0 < lam c i)
    (hμ : 0 < μ) (hd : d ∈ jointRDFeasibleDistortions p (globalWaterfillingDistortion p lam μ)) :
    globalWaterfillingRate p lam μ ≤ jointModeRate p lam d := by
  obtain ⟨hd_pos, hd_sum⟩ := mem_jointRDFeasibleDistortions_iff.mp hd
  have hkkt := globalWaterfillingRate_add_sub_div_le_jointModeRate p hlam hμ hd_pos
  have hnn : 0 ≤ (globalWaterfillingDistortion p lam μ - jointModeDistortion p d) /
      (2 * Real.log 2 * μ) := div_nonneg (sub_nonneg.mpr hd_sum) (by positivity)
  linarith

/-- Per-component waterfilling rate lower bound for any positive distortion budget `D_c`. -/
theorem componentWaterfillingRate_add_sub_div_le_componentRDFunction [Fintype ι]
    {lam_c : ι → ℝ} {μ D_c : ℝ} (hlam : ∀ i, 0 < lam_c i) (hμ : 0 < μ) (hD_c : 0 < D_c) :
    componentWaterfillingRate lam_c μ +
        (componentWaterfillingDistortion lam_c μ - D_c) / (2 * Real.log 2 * μ) ≤
      componentRDFunction lam_c D_c := by
  rw [componentRDFunction_def]
  have hconst_mem : (fun _ : ι ↦ D_c) ∈ componentFeasibleModeDistortions D_c := by
    refine mem_componentFeasibleModeDistortions_iff.mpr ⟨fun _ ↦ hD_c, ?_⟩
    rw [componentModeDistortionSum_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rcases eq_or_ne (Fintype.card ι) 0 with h0 | hne
    · simp [h0, hD_c.le]
    · rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hne)]
  refine le_csInf ⟨_, ⟨fun _ ↦ D_c, hconst_mem, rfl⟩⟩ (Set.forall_mem_image.2 fun d hd ↦ ?_)
  obtain ⟨hd_pos, hd_sum⟩ := mem_componentFeasibleModeDistortions_iff.mp hd
  have hkkt := componentWaterfillingRate_add_sub_div_le_componentModeRateSum hlam hμ hd_pos
  have hle : (componentWaterfillingDistortion lam_c μ - D_c) / (2 * Real.log 2 * μ) ≤
      (componentWaterfillingDistortion lam_c μ - componentModeDistortionSum d) /
        (2 * Real.log 2 * μ) := div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- Single global water level characterization of the conditional Gaussian-mixture rate–distortion
benchmark:
$R_{\mathrm{cond}}(D(\mu)) = R_{\mathrm{cond}}(\mu)$. -/
theorem condRDFunction_eq_globalWaterfillingRate [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} {μ : ℝ} (hlam : ∀ c i, 0 < lam c i)
    (hμ : 0 < μ) :
    condRDFunction p lam (globalWaterfillingDistortion p lam μ) =
      globalWaterfillingRate p lam μ := by
  rw [condRDFunction_def]
  set D_c₀ : κ → ℝ := fun c ↦ componentWaterfillingDistortion (lam c) μ
  have hD_c₀_pos : ∀ c : κ, 0 < D_c₀ c := fun c ↦ by
    dsimp [D_c₀]
    rw [componentWaterfillingDistortion_def]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      (Finset.sum_pos (fun i _ ↦ modeDistortion_pos (hlam c i) hμ) Finset.univ_nonempty)
  have hD_c₀_mem : D_c₀ ∈ condFeasibleComponentBudgets p (globalWaterfillingDistortion p lam μ) :=
    mem_condFeasibleComponentBudgets_iff.mpr
      ⟨hD_c₀_pos, (globalWaterfillingDistortion_eq_sum_componentWaterfillingDistortion p lam μ).ge⟩
  have hD_c₀_rate : (∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c₀ c)) =
      globalWaterfillingRate p lam μ := by
    rw [globalWaterfillingRate_eq_sum_componentWaterfillingRate]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [componentRDFunction_eq_componentWaterfillingRate (hlam c) hμ]
  have hlb : ∀ D_c ∈ condFeasibleComponentBudgets p (globalWaterfillingDistortion p lam μ),
      globalWaterfillingRate p lam μ ≤
        ∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c c) := by
    intro D_c hD_c
    obtain ⟨hD_pos, hD_sum⟩ := mem_condFeasibleComponentBudgets_iff.mp hD_c
    have hsum : globalWaterfillingRate p lam μ +
        (globalWaterfillingDistortion p lam μ - ∑ c : κ, (p.weights c : ℝ) * D_c c) /
          (2 * Real.log 2 * μ) ≤
        ∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c c) := by
      rw [globalWaterfillingRate_eq_sum_componentWaterfillingRate,
        globalWaterfillingDistortion_eq_sum_componentWaterfillingDistortion,
        ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      have hc := componentWaterfillingRate_add_sub_div_le_componentRDFunction
        (hlam c) hμ (hD_pos c)
      have hmul := mul_le_mul_of_nonneg_left hc (NNReal.coe_nonneg (p.weights c))
      linarith [show (p.weights c : ℝ) * (componentWaterfillingRate (lam c) μ +
          (componentWaterfillingDistortion (lam c) μ - D_c c) / (2 * Real.log 2 * μ)) =
        (p.weights c : ℝ) * componentWaterfillingRate (lam c) μ +
          ((p.weights c : ℝ) * componentWaterfillingDistortion (lam c) μ -
            (p.weights c : ℝ) * D_c c) / (2 * Real.log 2 * μ) by ring]
    have hnn : 0 ≤ (globalWaterfillingDistortion p lam μ - ∑ c : κ, (p.weights c : ℝ) * D_c c) /
        (2 * Real.log 2 * μ) := div_nonneg (sub_nonneg.mpr hD_sum) (by positivity)
    linarith
  exact le_antisymm
    (hD_c₀_rate ▸ csInf_le ⟨_, Set.forall_mem_image.2 hlb⟩ ⟨D_c₀, hD_c₀_mem, rfl⟩)
    (le_csInf ⟨_, ⟨D_c₀, hD_c₀_mem, rfl⟩⟩ (Set.forall_mem_image.2 hlb))

/-- Parametric conditional distortion `globalWaterfillingDistortion p lam μ` is non-decreasing in
`μ` (`\label{thm:water}`, Appendix A). -/
theorem globalWaterfillingDistortion_mono [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) :
    globalWaterfillingDistortion p lam μ₁ ≤ globalWaterfillingDistortion p lam μ₂ := by
  rw [globalWaterfillingDistortion_def, globalWaterfillingDistortion_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (NNReal.coe_nonneg _))
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [modeDistortion_def, modeDistortion_def]
  exact min_le_min_left (lam c i) hμ

/-- Parametric conditional rate `globalWaterfillingRate p lam μ` is non-increasing in `μ > 0`
(`\label{thm:water}`, Appendix A). -/
theorem globalWaterfillingRate_anti [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μ₂) :
    globalWaterfillingRate p lam μ₂ ≤ globalWaterfillingRate p lam μ₁ := by
  rw [globalWaterfillingRate_def, globalWaterfillingRate_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (NNReal.coe_nonneg _))
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [modeRate_def, modeRate_def]
  exact mul_le_mul_of_nonneg_left (max_le_max_left 0
    (Real.logb_le_logb_of_le one_lt_two (div_pos (hlam c i) (hμ₁.trans_le hμ))
      (div_le_div_of_nonneg_left (hlam c i).le hμ₁ hμ))) (by positivity)

/-- Intermediate-value theorem parameterization of $D(\mu)$: for every target
distortion $D \in (0, D_{\max}]$, there exists $\mu > 0$ with $D(\mu) = D$ and
$R_{\mathrm{cond}}(D) = R_{\mathrm{cond}}(\mu)$. -/
theorem exists_globalWaterfillingDistortion_eq [Fintype κ] [Nonempty κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i) {D : ℝ}
    (hD : D ∈ Set.Ioc 0 (globalWaterfillingDistortion p lam
      (Finset.univ.sup' Finset.univ_nonempty fun q : κ × ι ↦ lam q.1 q.2))) :
    ∃ μ > 0, globalWaterfillingDistortion p lam μ = D ∧
      condRDFunction p lam D = globalWaterfillingRate p lam μ := by
  set μ_max := Finset.univ.sup' Finset.univ_nonempty fun q : κ × ι ↦ lam q.1 q.2
  obtain ⟨c₀⟩ := ‹Nonempty κ›
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hμ_max_pos : 0 < μ_max :=
    (hlam c₀ i₀).trans_le (Finset.le_sup' (fun q : κ × ι ↦ lam q.1 q.2)
      (Finset.mem_univ (c₀, i₀)))
  have hD0 := globalWaterfillingDistortion_zero p hlam
  have hcont : Continuous (globalWaterfillingDistortion p lam) := by
    simp only [funext (globalWaterfillingDistortion_def p lam), modeDistortion_def]
    fun_prop
  have hmem_Icc : D ∈ Set.Icc (globalWaterfillingDistortion p lam 0)
      (globalWaterfillingDistortion p lam μ_max) := by
    rw [hD0]; exact ⟨hD.1.le, hD.2⟩
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Icc hμ_max_pos.le hcont.continuousOn hmem_Icc
  have hμ_ne : μ ≠ 0 := by rintro rfl; linarith [hD.1]
  have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_mem.1 hμ_ne.symm
  exact ⟨μ, hμ_pos, hμ_eq, hμ_eq ▸ condRDFunction_eq_globalWaterfillingRate p hlam hμ_pos⟩

/-- When the target distortion `D_c` reaches or exceeds the per-component average variance
`componentModeDistortionSum lam_c`, `componentRDFunction lam_c D_c = 0`. -/
theorem componentRDFunction_eq_zero_of_ge [Fintype ι] {lam_c : ι → ℝ} {D_c : ℝ}
    (hlam : ∀ i, 0 < lam_c i) (hD : componentModeDistortionSum lam_c ≤ D_c) :
    componentRDFunction lam_c D_c = 0 := by
  rw [componentRDFunction_def]
  have hmem : lam_c ∈ componentFeasibleModeDistortions D_c :=
    mem_componentFeasibleModeDistortions_iff.mpr ⟨hlam, hD⟩
  have hrate0 : componentModeRateSum lam_c lam_c = 0 := by
    rw [componentModeRateSum_def, mul_eq_zero]
    right
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [modeRate_def, div_self (hlam i).ne', Real.logb_one, max_self, mul_zero]
  have hnn : ∀ x ∈ componentModeRateSum lam_c '' componentFeasibleModeDistortions D_c, 0 ≤ x :=
    Set.forall_mem_image.2 fun d _ ↦ by
      rw [componentModeRateSum_def]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ modeRate_nonneg _ _)
  exact le_antisymm (hrate0 ▸ csInf_le ⟨0, hnn⟩ ⟨lam_c, hmem, rfl⟩)
    (le_csInf ⟨0, ⟨lam_c, hmem, hrate0⟩⟩ hnn)

/-- When the target distortion `D` reaches or exceeds the total average variance
`jointModeDistortion p lam`, `condRDFunction p lam D = 0`. -/
theorem condRDFunction_eq_zero_of_ge [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i)
    {D : ℝ} (hD : jointModeDistortion p lam ≤ D) :
    condRDFunction p lam D = 0 := by
  by_cases hne_ι : Nonempty ι
  · rw [condRDFunction_def]
    set D_c : κ → ℝ := fun c ↦ componentModeDistortionSum (lam c)
    have hD_pos : ∀ c : κ, 0 < D_c c := fun c ↦ by
      dsimp [D_c]
      rw [componentModeDistortionSum_def]
      exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
        (Finset.sum_pos (fun i _ ↦ hlam c i) Finset.univ_nonempty)
    have hD_mem : D_c ∈ condFeasibleComponentBudgets p D :=
      mem_condFeasibleComponentBudgets_iff.mpr
        ⟨hD_pos, by rwa [← jointModeDistortion_eq_sum_componentModeDistortionSum]⟩
    have hrate0 : (∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c c)) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by
        rw [componentRDFunction_eq_zero_of_ge (hlam c) le_rfl, mul_zero]
    have hnn : ∀ x ∈ (fun D_c' : κ → ℝ ↦
        ∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c' c)) ''
        condFeasibleComponentBudgets p D, 0 ≤ x :=
      Set.forall_mem_image.2 fun D_c' _ ↦ Finset.sum_nonneg fun c _ ↦
        mul_nonneg (NNReal.coe_nonneg _) (componentRDFunction_nonneg _ _)
    exact le_antisymm (hrate0 ▸ csInf_le ⟨0, hnn⟩ ⟨D_c, hD_mem, rfl⟩)
      (le_csInf ⟨0, ⟨D_c, hD_mem, hrate0⟩⟩ hnn)
  · have hι : IsEmpty ι := not_nonempty_iff.mp hne_ι
    have hjoint0 : jointModeDistortion p lam = 0 := by
      rw [jointModeDistortion_def, Fintype.card_eq_zero, Nat.cast_zero, inv_zero, zero_mul]
    rw [hjoint0] at hD
    rcases eq_or_lt_of_le hD with rfl | hD_pos
    · obtain ⟨c₀, hc₀⟩ := exists_weights_pos p
      have hemp : condFeasibleComponentBudgets p 0 = ∅ := by
        ext D_c
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hmem
        obtain ⟨hpos, hsum⟩ := mem_condFeasibleComponentBudgets_iff.mp hmem
        have : 0 < ∑ c : κ, (p.weights c : ℝ) * D_c c :=
          Finset.sum_pos' (fun c _ ↦ mul_nonneg (NNReal.coe_nonneg _) (hpos c).le)
            ⟨c₀, Finset.mem_univ c₀, mul_pos (NNReal.coe_pos.mpr hc₀) (hpos c₀)⟩
        linarith
      rw [condRDFunction_def, hemp, Set.image_empty, Real.sInf_empty]
    · rw [condRDFunction_def]
      have hmem : (fun _ : κ ↦ D) ∈ condFeasibleComponentBudgets p D :=
        mem_condFeasibleComponentBudgets_iff.mpr
          ⟨fun _ ↦ hD_pos, by rw [← Finset.sum_mul, sum_weights_real p, one_mul]⟩
      have hrate0 : (∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) D) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by
          have hc0 : componentModeDistortionSum (lam c) = 0 := by
            rw [componentModeDistortionSum_def, Fintype.card_eq_zero, Nat.cast_zero,
              inv_zero, zero_mul]
          rw [componentRDFunction_eq_zero_of_ge (hlam c) (hc0.symm ▸ hD_pos.le), mul_zero]
      have hnn : ∀ x ∈ (fun D_c' : κ → ℝ ↦
          ∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c' c)) ''
          condFeasibleComponentBudgets p D, 0 ≤ x :=
        Set.forall_mem_image.2 fun D_c' _ ↦ Finset.sum_nonneg fun c _ ↦
          mul_nonneg (NNReal.coe_nonneg _) (componentRDFunction_nonneg _ _)
      exact le_antisymm (hrate0 ▸ csInf_le ⟨0, hnn⟩ ⟨fun _ ↦ D, hmem, rfl⟩)
        (le_csInf ⟨0, ⟨fun _ ↦ D, hmem, hrate0⟩⟩ hnn)

/-- Identification of `componentERDFunction lam_c D_c` with `ENNReal.ofReal (componentRDFunction
lam_c D_c)` for positive `D_c` and positive eigenvalues. -/
theorem componentERDFunction_eq_ofReal_componentRDFunction [Fintype ι] [Nonempty ι]
    {lam_c : ι → ℝ} (hlam : ∀ i, 0 < lam_c i) {D_c : ℝ} (hD : 0 < D_c) :
    componentERDFunction lam_c D_c = ENNReal.ofReal (componentRDFunction lam_c D_c) := by
  have hconst_mem : (fun _ : ι ↦ D_c) ∈ componentFeasibleModeDistortions D_c := by
    refine mem_componentFeasibleModeDistortions_iff.mpr ⟨fun _ ↦ hD, ?_⟩
    rw [componentModeDistortionSum_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hne : (componentModeRateSum lam_c '' componentFeasibleModeDistortions D_c).Nonempty :=
    ⟨_, ⟨fun _ ↦ D_c, hconst_mem, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine ennreal_le_of_forall_pos_le_add ENNReal.ofReal_ne_top fun ε hε ↦ ?_
    obtain ⟨_, ⟨d, hd_mem, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hε
    rw [← componentRDFunction_def] at hlt
    obtain ⟨hd_pos, hd_sum⟩ := mem_componentFeasibleModeDistortions_iff.mp hd_mem
    have hle : componentERDFunction lam_c D_c ≤
        ENNReal.ofReal (componentModeRateSum lam_c d) := by
      rw [componentERDFunction_def, ofReal_componentModeRateSum lam_c hd_pos]
      exact sInf_le ⟨d, ⟨fun i ↦ (hd_pos i).le, hd_sum⟩, rfl⟩
    exact hle.trans ((ENNReal.ofReal_le_ofReal hlt.le).trans_eq
      (ENNReal.ofReal_add (componentRDFunction_nonneg lam_c D_c) hε.le))
  · rw [componentERDFunction_def]
    refine le_sInf (Set.forall_mem_image.2 fun d ⟨_, hd_sum⟩ ↦ ?_)
    by_cases hpos : ∀ i, 0 < d i
    · rw [← ofReal_componentModeRateSum lam_c hpos]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [componentRDFunction_def]
      exact csInf_le ⟨0, Set.forall_mem_image.2 fun d' _ ↦ by
        rw [componentModeRateSum_def]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun i _ ↦ modeRate_nonneg _ _)⟩
        ⟨d, mem_componentFeasibleModeDistortions_iff.mpr ⟨hpos, hd_sum⟩, rfl⟩
    · push Not at hpos
      obtain ⟨i₀, hi₀⟩ := hpos
      have hinv : (Fintype.card ι : ℝ≥0∞)⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
      have hle_top : (⊤ : ℝ≥0∞) ≤
          ∑ i : ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam_c i) (d i) := by
        calc (⊤ : ℝ≥0∞)
            = (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam_c i₀) (d i₀) := by
              rw [eModeRate_of_nonpos_of_pos hi₀ (hlam i₀), ENNReal.mul_top hinv]
          _ ≤ ∑ i : ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam_c i) (d i) :=
              Finset.single_le_sum
                (f := fun i ↦ (Fintype.card ι : ℝ≥0∞)⁻¹ * eModeRate (lam_c i) (d i))
                (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)
      rw [top_le_iff.mp hle_top]
      exact le_top

/-- Identification of `condERDFunction p lam D` with `ENNReal.ofReal (condRDFunction p lam D)` for
positive `D` and positive eigenvalues. -/
theorem condERDFunction_eq_ofReal_condRDFunction [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i)
    {D : ℝ} (hD : 0 < D) :
    condERDFunction p lam D = ENNReal.ofReal (condRDFunction p lam D) := by
  have hconst_mem : (fun _ : κ ↦ D) ∈ condFeasibleComponentBudgets p D :=
    mem_condFeasibleComponentBudgets_iff.mpr
      ⟨fun _ ↦ hD, by rw [← Finset.sum_mul, sum_weights_real p, one_mul]⟩
  have hne : ((fun D_c : κ → ℝ ↦
      ∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c c)) ''
      condFeasibleComponentBudgets p D).Nonempty :=
    ⟨_, ⟨fun _ ↦ D, hconst_mem, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine ennreal_le_of_forall_pos_le_add ENNReal.ofReal_ne_top fun ε hε ↦ ?_
    obtain ⟨_, ⟨D_c, hD_c_mem, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hε
    rw [← condRDFunction_def] at hlt
    obtain ⟨hD_pos, hD_sum⟩ := mem_condFeasibleComponentBudgets_iff.mp hD_c_mem
    have hsum_eq : ∑ c : κ, (p.weights c : ℝ≥0∞) * componentERDFunction (lam c) (D_c c) =
        ENNReal.ofReal (∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c c)) := by
      simp_rw [componentERDFunction_eq_ofReal_componentRDFunction (hlam _) (hD_pos _),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      exact (ENNReal.ofReal_sum_of_nonneg fun c _ ↦
        mul_nonneg (NNReal.coe_nonneg _) (componentRDFunction_nonneg _ _)).symm
    have hle : condERDFunction p lam D ≤
        ENNReal.ofReal (∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c c)) := by
      rw [condERDFunction_def, ← hsum_eq]
      exact sInf_le ⟨D_c, ⟨fun c ↦ (hD_pos c).le, hD_sum⟩, rfl⟩
    exact hle.trans ((ENNReal.ofReal_le_ofReal hlt.le).trans_eq
      (ENNReal.ofReal_add (condRDFunction_nonneg p lam D) hε.le))
  · rw [condERDFunction_def]
    refine le_sInf (Set.forall_mem_image.2 fun D_c ⟨_, hD_sum⟩ ↦ ?_)
    by_cases hpos : ∀ c, 0 < p.weights c → 0 < D_c c
    · let D_c' : κ → ℝ := fun c ↦ if 0 < p.weights c then D_c c else 1
      have hD_c'_mem : D_c' ∈ condFeasibleComponentBudgets p D := by
        refine mem_condFeasibleComponentBudgets_iff.mpr ⟨fun c ↦ ?_, ?_⟩
        · by_cases hc : 0 < p.weights c
          · simpa [D_c', hc] using hpos c hc
          · simp [D_c', hc]
        · refine (Finset.sum_le_sum fun c _ ↦ ?_).trans hD_sum
          by_cases hc : 0 < p.weights c
          · simp [D_c', hc]
          · have h0 : (p.weights c : ℝ) = 0 := by simpa [pos_iff_ne_zero] using hc
            simp [h0]
      have hsum_eq : ∑ c : κ, (p.weights c : ℝ≥0∞) * componentERDFunction (lam c) (D_c c) =
          ENNReal.ofReal
            (∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c' c)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun c _ ↦
          mul_nonneg (NNReal.coe_nonneg _) (componentRDFunction_nonneg _ _)]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hc : 0 < p.weights c
        · simp only [D_c', hc, ↓reduceIte]
          rw [componentERDFunction_eq_ofReal_componentRDFunction (hlam c) (hpos c hc),
            ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
        · have h0 : p.weights c = 0 := le_antisymm (not_lt.mp hc) bot_le
          simp [h0]
      rw [hsum_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [condRDFunction_def]
      exact csInf_le ⟨0, Set.forall_mem_image.2 fun x _ ↦ Finset.sum_nonneg fun c _ ↦
        mul_nonneg (NNReal.coe_nonneg _) (componentRDFunction_nonneg _ _)⟩
        ⟨D_c', hD_c'_mem, rfl⟩
    · push Not at hpos
      obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := hpos
      have hc₀_ne : (p.weights c₀ : ℝ≥0∞) ≠ 0 := by
        simpa [ENNReal.coe_eq_zero] using hc₀_pos.ne'
      have hle_top : (⊤ : ℝ≥0∞) ≤
          ∑ c : κ, (p.weights c : ℝ≥0∞) * componentERDFunction (lam c) (D_c c) := by
        calc (⊤ : ℝ≥0∞)
            = (p.weights c₀ : ℝ≥0∞) * componentERDFunction (lam c₀) (D_c c₀) := by
              rw [componentERDFunction_eq_top_of_nonpos (hlam c₀) hc₀_le,
                ENNReal.mul_top hc₀_ne]
          _ ≤ ∑ c : κ, (p.weights c : ℝ≥0∞) * componentERDFunction (lam c) (D_c c) :=
              Finset.single_le_sum
                (f := fun c ↦ (p.weights c : ℝ≥0∞) * componentERDFunction (lam c) (D_c c))
                (fun _ _ ↦ zero_le) (Finset.mem_univ c₀)
      rw [top_le_iff.mp hle_top]
      exact le_top

/-- When `jointModeDistortion p lam ≤ D`, `condERDFunction p lam D = 0`. -/
theorem condERDFunction_eq_zero_of_ge [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i)
    {D : ℝ} (hD : jointModeDistortion p lam ≤ D) :
    condERDFunction p lam D = 0 := by
  obtain ⟨c₀, hc₀⟩ := exists_weights_pos p
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hjoint_pos : 0 < jointModeDistortion p lam := by
    rw [jointModeDistortion_def]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      (Finset.sum_pos'
        (fun c _ ↦ mul_nonneg (NNReal.coe_nonneg _)
          (Finset.sum_nonneg fun i _ ↦ (hlam c i).le))
        ⟨c₀, Finset.mem_univ c₀, mul_pos (NNReal.coe_pos.mpr hc₀)
          (Finset.sum_pos (fun i _ ↦ hlam c₀ i) Finset.univ_nonempty)⟩)
  rw [condERDFunction_eq_ofReal_condRDFunction p hlam (hjoint_pos.trans_le hD),
    condRDFunction_eq_zero_of_ge p hlam hD, ENNReal.ofReal_zero]

/-- Unified extended-real waterfilling characterization: for every `0 ≤ μ`,
`condERDFunction p lam (globalWaterfillingDistortion p lam μ) = globalEWaterfillingRate p lam μ`.
-/
theorem condERDFunction_eq_globalEWaterfillingRate [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    condERDFunction p lam (globalWaterfillingDistortion p lam μ) =
      globalEWaterfillingRate p lam μ := by
  rcases eq_or_lt_of_le hμ with h0 | hμ_pos
  · rw [← h0, globalWaterfillingDistortion_zero p hlam,
      condERDFunction_eq_top_of_nonpos p hlam le_rfl,
      globalEWaterfillingRate_of_nonpos p hlam le_rfl]
  · rw [condERDFunction_eq_ofReal_condRDFunction p hlam
        (globalWaterfillingDistortion_pos p hlam hμ_pos),
      condRDFunction_eq_globalWaterfillingRate p hlam hμ_pos,
      globalEWaterfillingRate_of_pos p lam hμ_pos]

/-- Unified Theorem 1 parameterization over `μ ≥ 0`: for every `0 ≤ D`,
there exists a global water level `μ ≥ 0` achieving `globalWaterfillingDistortion p lam μ ≤ D`
and `condERDFunction p lam D = globalEWaterfillingRate p lam μ`, with equality `D(μ) = D`
whenever `D ≤ jointModeDistortion p lam`. -/
theorem exists_globalWaterfilling_for_condERDFunction [Fintype κ] [Nonempty κ]
    [Fintype ι] [Nonempty ι] (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ}
    (hlam : ∀ c i, 0 < lam c i) {D : ℝ} (hD : 0 ≤ D) :
    ∃ μ ≥ 0, globalWaterfillingDistortion p lam μ ≤ D ∧
      condERDFunction p lam D = globalEWaterfillingRate p lam μ ∧
      (D ≤ jointModeDistortion p lam → globalWaterfillingDistortion p lam μ = D) := by
  set μ_max := Finset.univ.sup' Finset.univ_nonempty fun q : κ × ι ↦ lam q.1 q.2
  have hDmax_eq : globalWaterfillingDistortion p lam μ_max = jointModeDistortion p lam := by
    rw [globalWaterfillingDistortion_def, jointModeDistortion_def]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [modeDistortion_def]
    exact min_eq_left (Finset.le_sup' (fun q : κ × ι ↦ lam q.1 q.2) (Finset.mem_univ (c, i)))
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · refine ⟨0, le_rfl, (globalWaterfillingDistortion_zero p hlam).le, ?_,
      fun _ ↦ globalWaterfillingDistortion_zero p hlam⟩
    rw [condERDFunction_eq_top_of_nonpos p hlam le_rfl,
      globalEWaterfillingRate_of_nonpos p hlam le_rfl]
  · rcases le_or_gt D (jointModeDistortion p lam) with hD_le | hD_gt
    · obtain ⟨μ, hμ_pos, hD_eq, hR_eq⟩ :=
        exists_globalWaterfillingDistortion_eq p hlam ⟨hD_pos, hDmax_eq.symm ▸ hD_le⟩
      refine ⟨μ, hμ_pos.le, hD_eq.le, ?_, fun _ ↦ hD_eq⟩
      rw [condERDFunction_eq_ofReal_condRDFunction p hlam hD_pos, hR_eq,
        globalEWaterfillingRate_of_pos p lam hμ_pos]
    · obtain ⟨c₀⟩ := ‹Nonempty κ›
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hμ_max_pos : 0 < μ_max :=
        (hlam c₀ i₀).trans_le (Finset.le_sup' (fun q : κ × ι ↦ lam q.1 q.2)
          (Finset.mem_univ (c₀, i₀)))
      have hR_max0 : globalWaterfillingRate p lam μ_max = 0 := by
        rw [globalWaterfillingRate_def, mul_eq_zero]
        right
        refine Finset.sum_eq_zero fun c _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
        have hle : lam c i ≤ μ_max :=
          Finset.le_sup' (fun q : κ × ι ↦ lam q.1 q.2) (Finset.mem_univ (c, i))
        rw [modeRate_def, max_eq_left (Real.logb_nonpos one_lt_two
          (div_nonneg (hlam c i).le hμ_max_pos.le) ((div_le_one hμ_max_pos).mpr hle)), mul_zero]
      refine ⟨μ_max, hμ_max_pos.le, hDmax_eq.symm ▸ hD_gt.le, ?_, fun hle ↦ absurd hle hD_gt.not_ge⟩
      rw [condERDFunction_eq_zero_of_ge p hlam hD_gt.le,
        globalEWaterfillingRate_of_pos p lam hμ_max_pos, hR_max0, ENNReal.ofReal_zero]

/-- Parametric extended-real rate `globalEWaterfillingRate p lam μ` is non-increasing in `μ ≥ 0`.
-/
theorem globalEWaterfillingRate_anti [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ : μ₁ ≤ μ₂) :
    globalEWaterfillingRate p lam μ₂ ≤ globalEWaterfillingRate p lam μ₁ := by
  rcases eq_or_lt_of_le hμ₁ with rfl | hμ₁_pos
  · rw [globalEWaterfillingRate_of_nonpos p hlam le_rfl]
    exact le_top
  · rw [globalEWaterfillingRate_of_pos p lam (hμ₁_pos.trans_le hμ),
      globalEWaterfillingRate_of_pos p lam hμ₁_pos]
    exact ENNReal.ofReal_le_ofReal (globalWaterfillingRate_anti p hlam hμ₁_pos hμ)

/-- Antitonicity of `condERDFunction p lam`: larger distortion target allows smaller rate. -/
theorem condERDFunction_antitone [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    condERDFunction p lam D₂ ≤ condERDFunction p lam D₁ := by
  rw [condERDFunction_def, condERDFunction_def]
  exact sInf_le_sInf (Set.image_mono fun _ h ↦ ⟨h.1, h.2.trans hD⟩)

end WaterfillingOptimality

/-! ### 2. Appendix A KKT stationarity and prior cancellation -/

section AppendixAKKTStationarity

variable {κ ι : Type*}

/-- Piecewise derivative of `componentWaterfillingRate lam_c` with respect to $\mu_c$ away from
eigenvalue breakpoints (`\label{app:proof_water}`, eqs. (14)–(15)). -/
theorem hasDerivAt_componentWaterfillingRate [Fintype ι] {lam_c : ι → ℝ} {μ_c : ℝ}
    (hlam : ∀ i, 0 < lam_c i) (hμ : 0 < μ_c) (hne : ∀ i, μ_c ≠ lam_c i) :
    HasDerivAt (componentWaterfillingRate lam_c)
      (-(activeEigenmodeCount lam_c μ_c : ℝ) /
        ((Fintype.card ι : ℝ) * (2 * μ_c * Real.log 2))) μ_c := by
  have hmode : ∀ i : ι, HasDerivAt (modeRate (lam_c i))
      (if μ_c < lam_c i then -1 / (2 * μ_c * Real.log 2) else 0) μ_c := fun i ↦ by
    by_cases hlt : μ_c < lam_c i
    · simp only [hlt, ↓reduceIte]
      have h_ev : modeRate (lam_c i) =ᶠ[nhds μ_c]
          fun x ↦ (Real.log (lam_c i) - Real.log x) / (2 * Real.log 2) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hμ, hlt⟩] with x ⟨hx_pos, hx_lt⟩
        have hlog : 0 ≤ Real.logb 2 (lam_c i / x) :=
          Real.logb_nonneg one_lt_two ((one_lt_div hx_pos).mpr hx_lt).le
        rw [modeRate_def, max_eq_right hlog, Real.logb, Real.log_div (hlam i).ne' hx_pos.ne']
        ring
      have hderiv : HasDerivAt (fun x ↦ (Real.log (lam_c i) - Real.log x) / (2 * Real.log 2))
          (-1 / (2 * μ_c * Real.log 2)) μ_c := by
        convert ((hasDerivAt_const μ_c (Real.log (lam_c i))).sub
          (Real.hasDerivAt_log hμ.ne')).div_const (2 * Real.log 2) using 1
        ring
      exact hderiv.congr_of_eventuallyEq h_ev
    · simp only [hlt, ↓reduceIte]
      have hgt : lam_c i < μ_c := lt_of_le_of_ne (not_lt.mp hlt) (hne i).symm
      have h_ev : modeRate (lam_c i) =ᶠ[nhds μ_c] fun _ ↦ 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx_gt
        have hx_pos : 0 < x := (hlam i).trans hx_gt
        have hlog : Real.logb 2 (lam_c i / x) ≤ 0 :=
          Real.logb_nonpos one_lt_two (div_nonneg (hlam i).le hx_pos.le)
            ((div_le_one hx_pos).mpr hx_gt.le)
        rw [modeRate_def, max_eq_left hlog, mul_zero]
      exact (hasDerivAt_const μ_c (0 : ℝ)).congr_of_eventuallyEq h_ev
  convert (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hmode i).const_mul
    (Fintype.card ι : ℝ)⁻¹ using 1
  · ext x; simp [componentWaterfillingRate_def]
  · rw [← Finset.sum_filter, ← activeEigenmodes_def, Finset.sum_const, nsmul_eq_mul,
      ← activeEigenmodeCount_def]
    ring

/-- Piecewise derivative of `componentWaterfillingDistortion lam_c` with respect to $\mu_c$ away
from eigenvalue breakpoints (`\label{app:proof_water}`, eqs. (14)–(15)). -/
theorem hasDerivAt_componentWaterfillingDistortion [Fintype ι] {lam_c : ι → ℝ} {μ_c : ℝ}
    (hμ : 0 < μ_c) (hne : ∀ i, μ_c ≠ lam_c i) :
    HasDerivAt (componentWaterfillingDistortion lam_c)
      ((activeEigenmodeCount lam_c μ_c : ℝ) / (Fintype.card ι : ℝ)) μ_c := by
  have hmode : ∀ i : ι, HasDerivAt (modeDistortion (lam_c i))
      (if μ_c < lam_c i then (1 : ℝ) else 0) μ_c := fun i ↦ by
    by_cases hlt : μ_c < lam_c i
    · simp only [hlt, ↓reduceIte]
      refine (hasDerivAt_id μ_c).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hμ, hlt⟩] with x ⟨_, hx_lt⟩
      rw [modeDistortion_def]
      exact min_eq_right hx_lt.le
    · simp only [hlt, ↓reduceIte]
      have hgt : lam_c i < μ_c := lt_of_le_of_ne (not_lt.mp hlt) (hne i).symm
      refine (hasDerivAt_const μ_c (lam_c i)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx_gt
      rw [modeDistortion_def]
      exact min_eq_left hx_gt.le
  convert (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hmode i).const_mul
    (Fintype.card ι : ℝ)⁻¹ using 1
  · ext x; simp [componentWaterfillingDistortion_def]
  · rw [← Finset.sum_filter, ← activeEigenmodes_def, Finset.sum_const, nsmul_eq_mul,
      ← activeEigenmodeCount_def]
    ring

/-- The derivative ratio $(dR_c/d\mu_c) / (dD_c/d\mu_c)$ equals $-1 / (2 \mu_c \ln 2)$ whenever
component $c$ has at least one active eigenmode (`\label{app:proof_water}`, eq. (15)). -/
theorem componentWaterfilling_deriv_ratio [Fintype ι] [Nonempty ι] {lam_c : ι → ℝ} {μ_c : ℝ}
    (hactive : 0 < activeEigenmodeCount lam_c μ_c) :
    (-(activeEigenmodeCount lam_c μ_c : ℝ) / ((Fintype.card ι : ℝ) * (2 * μ_c * Real.log 2))) /
        ((activeEigenmodeCount lam_c μ_c : ℝ) / (Fintype.card ι : ℝ)) =
      -1 / (2 * μ_c * Real.log 2) := by
  have hL : (activeEigenmodeCount lam_c μ_c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hactive.ne'
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hL, hn]

/-- Prior weight cancellation in the Appendix A KKT stationarity equation
(`\label{app:proof_water}`, eqs. (13) and (16)): for any component $c$ with $\pi_c > 0$,
$\pi_c (-1 / (2 \mu_c \ln 2)) + \nu \pi_c = 0 \iff \mu_c = 1 / (2 \nu \ln 2)$. -/
theorem kkt_stationarity_waterLevel_eq (p : StdSimplex ℝ≥0 κ) {c : κ}
    (hc : 0 < p.weights c) {μ_c ν : ℝ} (hμ : 0 < μ_c) (hν : 0 < ν) :
    (p.weights c : ℝ) * (-1 / (2 * μ_c * Real.log 2)) + ν * (p.weights c : ℝ) = 0 ↔
      μ_c = 1 / (2 * ν * Real.log 2) := by
  have hpc : (p.weights c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc.ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hν_ne : ν ≠ 0 := hν.ne'
  constructor
  · intro h
    have h1 : -1 / (2 * μ_c * Real.log 2) + ν = 0 := mul_left_cancel₀ hpc (by linarith)
    have hdenom : 2 * μ_c * Real.log 2 ≠ 0 := by positivity
    have h2 : 2 * μ_c * Real.log 2 * ν = 1 := by
      calc 2 * μ_c * Real.log 2 * ν
          = (2 * μ_c * Real.log 2) * (-1 / (2 * μ_c * Real.log 2) + ν) + 1 := by
            field_simp [hdenom]; ring
        _ = 1 := by rw [h1, mul_zero, zero_add]
    rw [eq_div_iff (by positivity)]
    linarith
  · rintro rfl
    field_simp [hpc, hlog2, hν_ne]
    ring

end AppendixAKKTStationarity

/-! ### 3. Theorem 2 (`\label{thm:converse}`, Appendix B): Genie-aided converse -/

section ConverseBounds

variable {κ ι : Type*}

/-- One-dimensional Gaussian rate–distortion lower bound in `EReal` via
`InformationTheory.diffEntropy_le_of_variance_le`. -/
theorem ereal_mul_modeRate_le_diffEntropy_sub {lam d : ℝ} (hlam : 0 < lam) (hd : 0 < d)
    (P_err : Measure ℝ) [IsProbabilityMeasure P_err] (h2 : MemLp id 2 P_err)
    (hmse : ∫ e, e ^ 2 ∂P_err ≤ d) :
    ((Real.log 2 * modeRate lam d : ℝ) : EReal) ≤
      max 0 (diffEntropy (gaussianReal 0 lam.toNNReal) - diffEntropy P_err) := by
  have hvar_le : Var[id; P_err] ≤ d := by
    have hsq := integral_sub_sq_eq_variance_add_sq h2 0
    simp only [sub_zero] at hsq
    linarith [sq_nonneg (∫ x, x ∂P_err)]
  have hent_le := diffEntropy_le_of_variance_le h2 hd hvar_le
  have hgauss := diffEntropy_gaussianReal 0 (Real.toNNReal_pos.mpr hlam).ne'
  rw [Real.coe_toNNReal _ hlam.le] at hgauss
  rw [modeRate_def, Real.logb]
  rcases le_total (Real.log (lam / d)) 0 with hnp | hnn
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hnp (Real.log_pos one_lt_two).le),
      mul_zero, mul_zero, EReal.coe_zero]
    exact le_max_left 0 _
  · rw [max_eq_right (div_nonneg hnn (Real.log_pos one_lt_two).le),
      show Real.log 2 * (2⁻¹ * (Real.log (lam / d) / Real.log 2)) =
        2⁻¹ * Real.log (lam / d) by field_simp [(Real.log_pos one_lt_two).ne']]
    refine (?_ : ((2⁻¹ * Real.log (lam / d) : ℝ) : EReal) ≤
      diffEntropy (gaussianReal 0 lam.toNNReal) - diffEntropy P_err).trans (le_max_right 0 _)
    rw [hgauss]
    have hconst : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    have hdiff_eq : 2⁻¹ * Real.log (lam / d) =
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * lam) -
          2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * d) := by
      rw [Real.log_mul hconst.ne' hlam.ne', Real.log_mul hconst.ne' hd.ne',
        Real.log_div hlam.ne' hd.ne']; ring
    rw [hdiff_eq, EReal.coe_sub]
    exact EReal.sub_le_sub le_rfl hent_le

/-- Real-valued one-dimensional Gaussian rate–distortion converse bound via
`InformationTheory.diffEntropy_le_of_variance_le`. -/
theorem modeRate_le_inv_log_two_mul_diffEntropy_sub {lam d : ℝ} (hlam : 0 < lam) (hd : 0 < d)
    (P_err : Measure ℝ) [IsProbabilityMeasure P_err] (h2 : MemLp id 2 P_err)
    (hbot : diffEntropy P_err ≠ ⊥) (hmse : ∫ e, e ^ 2 ∂P_err ≤ d) :
    modeRate lam d ≤
      (Real.log 2)⁻¹ *
        max 0 (diffEntropy (gaussianReal 0 lam.toNNReal) - diffEntropy P_err).toReal := by
  have htop : diffEntropy P_err ≠ ⊤ := diffEntropy_ne_top_of_memLp_two h2
  have hvar_le : Var[id; P_err] ≤ d := by
    have hsq := integral_sub_sq_eq_variance_add_sq h2 0
    simp only [sub_zero] at hsq
    linarith [sq_nonneg (∫ x, x ∂P_err)]
  have hent_le : (diffEntropy P_err).toReal ≤ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * d) := by
    have h := diffEntropy_le_of_variance_le h2 hd hvar_le
    rwa [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at h
  have hgauss := diffEntropy_gaussianReal 0 (Real.toNNReal_pos.mpr hlam).ne'
  rw [Real.coe_toNNReal _ hlam.le] at hgauss
  have hsub_toReal :
      (diffEntropy (gaussianReal 0 lam.toNNReal) - diffEntropy P_err).toReal =
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * lam) - (diffEntropy P_err).toReal := by
    conv_lhs => rw [hgauss, ← EReal.coe_toReal htop hbot, ← EReal.coe_sub, EReal.toReal_coe]
  have hconst : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hlog_sub : 2⁻¹ * Real.log (lam / d) ≤
      (diffEntropy (gaussianReal 0 lam.toNNReal) - diffEntropy P_err).toReal := by
    rw [hsub_toReal, Real.log_div hlam.ne' hd.ne', Real.log_mul hconst.ne' hlam.ne']
    linarith [Real.log_mul hconst.ne' hd.ne']
  rw [modeRate_def, Real.logb]
  rcases le_total (Real.log (lam / d)) 0 with hnp | hnn
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hnp (Real.log_pos one_lt_two).le), mul_zero]
    positivity
  · rw [max_eq_right (div_nonneg hnn (Real.log_pos one_lt_two).le),
      show 2⁻¹ * (Real.log (lam / d) / Real.log 2) =
        (Real.log 2)⁻¹ * (2⁻¹ * Real.log (lam / d)) by ring]
    exact mul_le_mul_of_nonneg_left (hlog_sub.trans (le_max_right 0 _))
      (inv_nonneg.mpr (Real.log_pos one_lt_two).le)

/-- Markov-chain mixture mutual-information conditioning identity (Appendix B, eqs. (17)–(18)) via
`InformationTheory.klDiv_fst_prod_eq_mutualInfo_add`. -/
theorem klDiv_fst_prod_finiteMixtureMeasure_eq_mutualInfo_add [Fintype κ]
    (p : StdSimplex ℝ≥0 κ)
    (γ : κ → Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    [∀ c, IsProbabilityMeasure (γ c)] (c : κ) :
    klDiv (γ c) ((γ c).fst.prod (finiteMixtureMeasure p fun d ↦ (γ d).snd)) =
      mutualInfo (γ c) + klDiv (γ c).snd (finiteMixtureMeasure p fun d ↦ (γ d).snd) :=
  klDiv_fst_prod_eq_mutualInfo_add (γ c) (finiteMixtureMeasure p fun d ↦ (γ d).snd)

/-- Prior-weighted mutual-information conditioning inequality in `ℝ≥0∞` (Appendix B, eq. (18)). -/
theorem sum_weights_mutualInfo_le_sum_weights_klDiv_ennreal [Fintype κ]
    (p : StdSimplex ℝ≥0 κ)
    (γ : κ → Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    [∀ c, IsProbabilityMeasure (γ c)] :
    ∑ c : κ, (p.weights c : ℝ≥0∞) * mutualInfo (γ c) ≤
      ∑ c : κ, (p.weights c : ℝ≥0∞) *
        klDiv (γ c) ((γ c).fst.prod (finiteMixtureMeasure p fun d ↦ (γ d).snd)) :=
  Finset.sum_le_sum fun c _ ↦
    mul_le_mul_of_nonneg_left
      (mutualInfo_le_klDiv_fst_prod (γ c) (finiteMixtureMeasure p fun d ↦ (γ d).snd))
      zero_le

/-- Prior-weighted mutual-information conditioning inequality in `ℝ` (Appendix B, eq. (18)). -/
theorem sum_weights_toReal_mutualInfo_le_sum_weights_toReal_klDiv [Fintype κ]
    (p : StdSimplex ℝ≥0 κ)
    (γ : κ → Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    [∀ c, IsProbabilityMeasure (γ c)]
    (hfin : ∀ c, klDiv (γ c) ((γ c).fst.prod (finiteMixtureMeasure p fun d ↦ (γ d).snd)) ≠ ∞) :
    ∑ c : κ, (p.weights c : ℝ) * (mutualInfo (γ c)).toReal ≤
      ∑ c : κ, (p.weights c : ℝ) *
        (klDiv (γ c) ((γ c).fst.prod (finiteMixtureMeasure p fun d ↦ (γ d).snd))).toReal :=
  Finset.sum_le_sum fun c _ ↦
    mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (hfin c)
        (mutualInfo_le_klDiv_fst_prod (γ c) (finiteMixtureMeasure p fun d ↦ (γ d).snd)))
      (NNReal.coe_nonneg _)

/-- Every feasible joint per-mode distortion profile `d ∈ jointRDFeasibleDistortions p D` has joint
rate at least `condRDFunction p lam D` (Appendix B, eq. (18)). -/
theorem condRDFunction_le_jointModeRate [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) {D : ℝ} {d : κ → ι → ℝ}
    (hd : d ∈ jointRDFeasibleDistortions p D) :
    condRDFunction p lam D ≤ jointModeRate p lam d := by
  obtain ⟨hd_pos, hd_sum⟩ := mem_jointRDFeasibleDistortions_iff.mp hd
  rw [condRDFunction_def, jointModeRate_eq_sum_componentModeRateSum]
  set D_c : κ → ℝ := fun c ↦ componentModeDistortionSum (d c)
  have hD_c_pos : ∀ c : κ, 0 < D_c c := fun c ↦ by
    dsimp [D_c]
    rw [componentModeDistortionSum_def]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      (Finset.sum_pos (fun i _ ↦ hd_pos c i) Finset.univ_nonempty)
  have hD_c_mem : D_c ∈ condFeasibleComponentBudgets p D :=
    mem_condFeasibleComponentBudgets_iff.mpr
      ⟨hD_c_pos, by rwa [← jointModeDistortion_eq_sum_componentModeDistortionSum]⟩
  have hcomp_nn : ∀ (c : κ) (x : ℝ),
      x ∈ componentModeRateSum (lam c) '' componentFeasibleModeDistortions (D_c c) → 0 ≤ x :=
    fun c ↦ Set.forall_mem_image.2 fun d' _ ↦ by
      rw [componentModeRateSum_def]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ modeRate_nonneg _ _)
  have hcomp_le : ∀ c : κ, componentRDFunction (lam c) (D_c c) ≤
      componentModeRateSum (lam c) (d c) := fun c ↦ by
    rw [componentRDFunction_def]
    exact csInf_le ⟨0, hcomp_nn c⟩
      ⟨d c, mem_componentFeasibleModeDistortions_iff.mpr ⟨hd_pos c, le_rfl⟩, rfl⟩
  have hbdd : BddBelow ((fun D_c' : κ → ℝ ↦
      ∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c' c)) ''
        condFeasibleComponentBudgets p D) :=
    ⟨0, Set.forall_mem_image.2 fun D_c' _ ↦ Finset.sum_nonneg fun c _ ↦
      mul_nonneg (NNReal.coe_nonneg _) (componentRDFunction_nonneg _ _)⟩
  exact (csInf_le hbdd ⟨D_c, hD_c_mem, rfl⟩).trans
    (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hcomp_le c) (NNReal.coe_nonneg _))

private lemma const_mem_jointRDFeasibleDistortions [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) {D : ℝ} (hD : 0 < D) :
    (fun _ : κ ↦ fun _ : ι ↦ D) ∈ jointRDFeasibleDistortions p D := by
  refine mem_jointRDFeasibleDistortions_iff.mpr ⟨fun _ _ ↦ hD, ?_⟩
  rw [jointModeDistortion_def]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul,
    sum_weights_real p, one_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Equivalence between the two-level infimum `condRDFunction p lam D` and the single-level joint
mode-rate infimum over `jointRDFeasibleDistortions p D`. -/
theorem sInf_jointModeRate_eq_condRDFunction [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (D : ℝ) :
    sInf (jointModeRate p lam '' jointRDFeasibleDistortions p D) = condRDFunction p lam D := by
  rcases le_or_gt D 0 with hD | hD
  · obtain ⟨c₀, hc₀⟩ := exists_weights_pos p
    have hemp₁ : (jointRDFeasibleDistortions p D : Set (κ → ι → ℝ)) = ∅ := by
      ext d
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hmem
      obtain ⟨hd_pos, hd_sum⟩ := mem_jointRDFeasibleDistortions_iff.mp hmem
      have hpos : 0 < jointModeDistortion p d := by
        rw [jointModeDistortion_eq_sum_componentModeDistortionSum]
        refine Finset.sum_pos' (fun c _ ↦ mul_nonneg (NNReal.coe_nonneg _) ?_)
          ⟨c₀, Finset.mem_univ c₀, mul_pos (NNReal.coe_pos.mpr hc₀) ?_⟩
        · rw [componentModeDistortionSum_def]
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun i _ ↦ (hd_pos c i).le)
        · rw [componentModeDistortionSum_def]
          exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
            (Finset.sum_pos (fun i _ ↦ hd_pos c₀ i) Finset.univ_nonempty)
      linarith
    have hemp₂ : condFeasibleComponentBudgets p D = ∅ := by
      ext D_c
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hmem
      obtain ⟨hD_pos, hD_sum⟩ := mem_condFeasibleComponentBudgets_iff.mp hmem
      have hpos : 0 < ∑ c : κ, (p.weights c : ℝ) * D_c c :=
        Finset.sum_pos' (fun c _ ↦ mul_nonneg (NNReal.coe_nonneg _) (hD_pos c).le)
          ⟨c₀, Finset.mem_univ c₀, mul_pos (NNReal.coe_pos.mpr hc₀) (hD_pos c₀)⟩
      linarith
    rw [condRDFunction_def, hemp₁, hemp₂, Set.image_empty, Set.image_empty]
  · have hconst_mem := const_mem_jointRDFeasibleDistortions (ι := ι) p hD
    refine le_antisymm ?_ (le_csInf ⟨_, ⟨fun _ _ ↦ D, hconst_mem, rfl⟩⟩
      (Set.forall_mem_image.2 fun d hd ↦ condRDFunction_le_jointModeRate p lam hd))
    rw [condRDFunction_def]
    have hD_c_mem : (fun _ : κ ↦ D) ∈ condFeasibleComponentBudgets p D :=
      mem_condFeasibleComponentBudgets_iff.mpr
        ⟨fun _ ↦ hD, by rw [← Finset.sum_mul, sum_weights_real p, one_mul]⟩
    refine le_csInf ⟨_, ⟨fun _ ↦ D, hD_c_mem, rfl⟩⟩ (Set.forall_mem_image.2 fun D_c hD_c ↦ ?_)
    obtain ⟨hD_pos, hD_sum⟩ := mem_condFeasibleComponentBudgets_iff.mp hD_c
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcomp_ex : ∀ c : κ, ∃ d_c ∈ componentFeasibleModeDistortions (D_c c),
        componentModeRateSum (lam c) d_c < componentRDFunction (lam c) (D_c c) + ε := fun c ↦ by
      have hne : (componentModeRateSum (lam c) ''
          componentFeasibleModeDistortions (D_c c)).Nonempty :=
        ⟨_, ⟨fun _ ↦ D_c c, mem_componentFeasibleModeDistortions_iff.mpr ⟨fun _ ↦ hD_pos c, by
          rw [componentModeDistortionSum_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]⟩, rfl⟩⟩
      obtain ⟨_, ⟨d_c, hd_c, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hε
      rw [← componentRDFunction_def] at hlt
      exact ⟨d_c, hd_c, hlt⟩
    choose d hd_mem hd_lt using hcomp_ex
    have hd_joint : d ∈ jointRDFeasibleDistortions p D :=
      mem_jointRDFeasibleDistortions_iff.mpr ⟨fun c i ↦
        (mem_componentFeasibleModeDistortions_iff.mp (hd_mem c)).1 i, by
        rw [jointModeDistortion_eq_sum_componentModeDistortionSum]
        exact (Finset.sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_left
            (mem_componentFeasibleModeDistortions_iff.mp (hd_mem c)).2
            (NNReal.coe_nonneg _)).trans hD_sum⟩
    have hle_sInf : sInf (jointModeRate p lam '' jointRDFeasibleDistortions p D) ≤
        jointModeRate p lam d := by
      refine csInf_le ⟨0, Set.forall_mem_image.2 fun d' _ ↦ ?_⟩ ⟨d, hd_joint, rfl⟩
      rw [jointModeRate_def]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun c _ ↦ mul_nonneg (NNReal.coe_nonneg _)
          (Finset.sum_nonneg fun i _ ↦ modeRate_nonneg _ _))
    have hsum_le : jointModeRate p lam d ≤
        (∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c c)) + ε := by
      rw [jointModeRate_eq_sum_componentModeRateSum]
      calc ∑ c : κ, (p.weights c : ℝ) * componentModeRateSum (lam c) (d c)
          ≤ ∑ c : κ, (p.weights c : ℝ) * (componentRDFunction (lam c) (D_c c) + ε) :=
            Finset.sum_le_sum fun c _ ↦
              mul_le_mul_of_nonneg_left (hd_lt c).le (NNReal.coe_nonneg _)
        _ = (∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c c)) +
              (∑ c : κ, (p.weights c : ℝ)) * ε := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = (∑ c : κ, (p.weights c : ℝ) * componentRDFunction (lam c) (D_c c)) + ε := by
            rw [sum_weights_real p, one_mul]
    exact hle_sInf.trans hsum_le

/-- Normalized label rate `normalizedLabelRate n p = H(C)/n` is always nonnegative. -/
theorem normalizedLabelRate_nonneg [Fintype κ] (n : ℕ) (p : StdSimplex ℝ≥0 κ) :
    0 ≤ normalizedLabelRate n p := by
  rw [normalizedLabelRate_def]
  exact div_nonneg (priorEntropyBits_nonneg p) (Nat.cast_nonneg n)

/-- Measure-theoretic genie-aided converse (Appendix B, eqs. (17)–(19)): for any component-indexed
family of test-channel joint probability measures `γ : κ → Measure (E × E)` whose conditional
mutual informations satisfy the per-component Gaussian mode-rate lower bound at a feasible
distortion profile `d ∈ jointRDFeasibleDistortions p D`, the unconditional mixture test-channel
mutual-information rate (in bits per dimension) is at least `condRDFunction p lam D`. -/
theorem condRDFunction_le_unconditional_mixture_testChannel_rate
    [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) {D : ℝ} {d : κ → ι → ℝ}
    (hd : d ∈ jointRDFeasibleDistortions p D)
    (γ : κ → Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    [∀ c, IsProbabilityMeasure (γ c)]
    (hfin : ∀ c, klDiv (γ c) ((γ c).fst.prod (finiteMixtureMeasure p fun d ↦ (γ d).snd)) ≠ ∞)
    (hcomp : ∀ c : κ, componentModeRateSum (lam c) (d c) ≤
      (Fintype.card ι : ℝ)⁻¹ * (Real.log 2)⁻¹ * (mutualInfo (γ c)).toReal) :
    condRDFunction p lam D ≤
      (Fintype.card ι : ℝ)⁻¹ * (Real.log 2)⁻¹ *
        ∑ c : κ, (p.weights c : ℝ) *
          (klDiv (γ c) ((γ c).fst.prod (finiteMixtureMeasure p fun d ↦ (γ d).snd))).toReal := by
  have h1 : condRDFunction p lam D ≤ jointModeRate p lam d :=
    condRDFunction_le_jointModeRate p lam hd
  have h2 : jointModeRate p lam d ≤
      (Fintype.card ι : ℝ)⁻¹ * (Real.log 2)⁻¹ *
        ∑ c : κ, (p.weights c : ℝ) * (mutualInfo (γ c)).toReal := by
    rw [jointModeRate_eq_sum_componentModeRateSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    calc (p.weights c : ℝ) * componentModeRateSum (lam c) (d c)
        ≤ (p.weights c : ℝ) *
            ((Fintype.card ι : ℝ)⁻¹ * (Real.log 2)⁻¹ * (mutualInfo (γ c)).toReal) :=
          mul_le_mul_of_nonneg_left (hcomp c) (NNReal.coe_nonneg _)
      _ = (Fintype.card ι : ℝ)⁻¹ * (Real.log 2)⁻¹ *
            ((p.weights c : ℝ) * (mutualInfo (γ c)).toReal) := by ring
  have h3 : (Fintype.card ι : ℝ)⁻¹ * (Real.log 2)⁻¹ *
      ∑ c : κ, (p.weights c : ℝ) * (mutualInfo (γ c)).toReal ≤
      (Fintype.card ι : ℝ)⁻¹ * (Real.log 2)⁻¹ *
        ∑ c : κ, (p.weights c : ℝ) *
          (klDiv (γ c) ((γ c).fst.prod (finiteMixtureMeasure p fun d ↦ (γ d).snd))).toReal :=
    mul_le_mul_of_nonneg_left
      (sum_weights_toReal_mutualInfo_le_sum_weights_toReal_klDiv p γ hfin)
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (inv_nonneg.mpr (Real.log_pos one_lt_two).le))
  exact h1.trans (h2.trans h3)

end ConverseBounds

end Papers.arxiv_2605_15507

end
