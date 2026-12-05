module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Milanian, Alex Dytso, Martina
   Cardone, "$\alpha$-Mutual Information for the Gaussian Noise Channel", arXiv:2604.10922 (v3),
   https://arxiv.org/abs/2604.10922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10922.GaussianChannelExamples
public import Papers.arxiv_2604_10922.UniformBallBounds

import PaperLib.Data.EReal.Scaling
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.Renyi.DataProcessing
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Rényi Information Dimension (`arXiv:2604.10922v3`)

Rényi information dimension for discrete, absolutely continuous (including the $L^\alpha$ density
integrability repair and symmetric zero-mean counterexample for $\alpha > 1$), and mixed input
laws (Proposition 10) for Milanian, Dytso, and Cardone, *"$\alpha$-Mutual Information for the
Gaussian Noise Channel"* (`arXiv:2604.10922v3`), proved under standard Lean axioms. The downstream
Corollary 3 high-SNR phase transition and $\alpha = 1$ Wu–Verdú limit live in
`Papers.arxiv_2604_10922.HighSNRPhaseTransition`.

## Main declarations

- `Papers.arxiv_2604_10922.hasRenyiInfoDim_zero_of_diffusePart_eq_zero`,
  `Papers.arxiv_2604_10922.hasRenyiInfoDim_one_of_ac_of_le_one`,
  `Papers.arxiv_2604_10922.hasRenyiInfoDim_one_of_ac_of_one_lt`,
  `Papers.arxiv_2604_10922.exists_ac_zero_mean_floor_lt_top_upperRenyiInfoDim_lt_one`,
  `Papers.arxiv_2604_10922.hasRenyiInfoDim_mixture_of_lt_one`,
  `Papers.arxiv_2604_10922.hasRenyiInfoDim_mixture_of_one_lt`,
  `Papers.arxiv_2604_10922.hasRenyiInfoDim_one_mixture`,
  `Papers.arxiv_2604_10922.hasRenyiInfoDim_one_ac_discrete_mixture`:
  Proposition 10, including the $L^\alpha(\mathbb{R})$
  density-integrability repair and symmetric zero-mean counterexample for $\alpha > 1$, together
  with the mixture formulas for $\alpha \in (0, 1)$, $\alpha > 1$, and $\alpha = 1$.

## Source correspondence

- Proposition 10 `\label{prop:beh_renyin_dimenion}` (`ArXiv_Revision_v2.tex:1208-1240`):
  `hasRenyiInfoDim_zero_of_diffusePart_eq_zero`, `hasRenyiInfoDim_one_of_ac_of_le_one`,
  `hasRenyiInfoDim_one_of_ac_of_one_lt`,
  `exists_ac_zero_mean_floor_lt_top_upperRenyiInfoDim_lt_one`,
  `hasRenyiInfoDim_mixture_of_lt_one`, `hasRenyiInfoDim_mixture_of_one_lt`,
  `hasRenyiInfoDim_one_mixture`, `hasRenyiInfoDim_one_ac_discrete_mixture`.

## Source notes

- In Proposition 10 (`\label{prop:beh_renyin_dimenion}`, `ArXiv_Revision_v2.tex:1217-1220`,
  `arXiv:2604.10922v3`), the claim $d_\alpha(\mathsf{X}_C) = 1$ under only
  $\mathsf{X}_C \ll \mathrm{Leb}$ and $H_\alpha(\lfloor \mathsf{X}_C \rfloor) < \infty$ holds
  unconditionally for $\alpha \in (0, 1]$ (`hasRenyiInfoDim_one_of_ac_of_le_one`), but fails for
  $\alpha > 1$ (`exists_ac_zero_mean_floor_lt_top_upperRenyiInfoDim_lt_one`): a symmetric
  zero-mean density on $[-1, 1]$ proportional to $|x|^{(\alpha - 1)/(2\alpha) - 1}$ has
  $H_\alpha(\lfloor \mathsf{X}_C \rfloor) < \infty$ and $\overline{d}_\alpha(\mathsf{X}_C) \le
  1/2$. Adding the Csiszár (1962) integrability hypothesis
  $\int (dP_C / d\mathrm{Leb})^\alpha \,dx < \infty$ restores $d_\alpha(\mathsf{X}_C) = 1$
  (`hasRenyiInfoDim_one_of_ac_of_one_lt`). The downstream impact on Corollary 3 is formalized in
  `Papers.arxiv_2604_10922.HighSNRPhaseTransition`.
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

private lemma ofReal_ne_zero_of_pos {α : ℝ} (hα : 0 < α) : ENNReal.ofReal α ≠ 0 :=
  (ENNReal.ofReal_pos.mpr hα).ne'

private lemma ofReal_ne_one_of_ne_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    ENNReal.ofReal α ≠ 1 :=
  fun h ↦ hα1 (by simpa [hα0.le] using congrArg ENNReal.toReal h)

private lemma ereal_coe_ennreal_div_coe {x : ℝ≥0∞} (hx : x ≠ ∞) (y : ℝ) :
    (x : EReal) / (y : EReal) = ((x.toReal / y : ℝ) : EReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hx]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_div]

private lemma tendsto_real_of_ereal {ι : Type*} {l : Filter ι} {f : ι → ℝ} {d : ℝ}
    (h : Tendsto (fun i ↦ (f i : EReal)) l (𝓝 (d : EReal))) : Tendsto f l (𝓝 d) :=
  tendsto_order.mpr
    ⟨fun _ ha ↦ (h.eventually (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr ha))).mono
        fun _ hs ↦ EReal.coe_lt_coe_iff.mp hs,
      fun _ hb ↦ (h.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr hb))).mono
        fun _ hs ↦ EReal.coe_lt_coe_iff.mp hs⟩

private lemma ereal_le_of_forall_pos_le {x y : EReal}
    (h : ∀ δ : ℝ, 0 < δ → x ≤ y + (δ : EReal)) : x ≤ y := by
  induction y with
  | bot => simpa using h 1 one_pos
  | top => exact le_top
  | coe r =>
    induction x with
    | bot => exact bot_le
    | top =>
      have h1 := h 1 one_pos; rw [← EReal.coe_add] at h1
      exact (EReal.coe_ne_top _ (top_unique h1)).elim
    | coe s =>
      exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun δ hδ ↦
        EReal.coe_le_coe_iff.mp (by simpa [← EReal.coe_add] using h δ hδ))

private lemma le_ereal_of_forall_pos_sub_le {x y : EReal}
    (h : ∀ δ : ℝ, 0 < δ → y - (δ : EReal) ≤ x) : y ≤ x := by
  refine ereal_le_of_forall_pos_le fun δ hδ ↦ ?_
  have h2 := add_le_add_right (h δ hδ) (δ : EReal)
  have hcancel : (δ : EReal) + (y - (δ : EReal)) = y := by
    induction y with
    | bot => simp
    | top => simp
    | coe r => rw [← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring
  rw [hcancel] at h2; rwa [add_comm]

private lemma c_div_log_le_of_exp_le {c δ x : ℝ} (hδ : 0 < δ) (hx : 1 < x)
    (hexp : Real.exp (|c| / δ) ≤ x) :
    |c| / Real.log x ≤ δ ∧ -δ ≤ c / Real.log x ∧ c / Real.log x ≤ δ := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have h1 : |c| / δ ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  have hdiv : |c| / Real.log x ≤ δ :=
    (div_le_iff₀ hlog).mpr (((div_le_iff₀ hδ).mp h1).trans_eq (mul_comm _ _))
  have hc1 := div_le_div_of_nonneg_right (le_abs_self c) hlog.le
  have hc2 := div_le_div_of_nonneg_right (neg_abs_le c) hlog.le
  have hneg : -δ ≤ -(|c| / Real.log x) := neg_le_neg hdiv
  have hc2' : -(|c| / Real.log x) ≤ c / Real.log x := by
    simpa [neg_div] using hc2
  exact ⟨hdiv, hneg.trans hc2', hc1.trans hdiv⟩

private lemma renyiEntropy_sum_pos {ι : Type*} (q : PMF ι) (α : ℝ) : 0 < ∑' i : ι, (q i) ^ α := by
  obtain ⟨i0, hi0⟩ := q.support_nonempty
  exact (ENNReal.rpow_pos ((q.apply_pos_iff i0).mpr hi0) (q.apply_ne_top i0)).trans_le
    (le_tsum (fun i ↦ (q i) ^ α) i0)

private lemma ennreal_rpow_tsum_le {ι : Type*} (f : ι → ℝ≥0∞) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) : (∑' i : ι, f i) ^ α ≤ ∑' i : ι, f i ^ α := by
  classical
  have hfin : ∀ s : Finset ι, (∑ i ∈ s, f i) ^ α ≤ ∑ i ∈ s, f i ^ α := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hα0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hα0.le hα1).trans (add_le_add_right ih _)
  have hle : ∑' i : ι, f i ≤ (∑' i : ι, f i ^ α) ^ (1 / α) := by
    rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    calc ∑ i ∈ s, f i = ((∑ i ∈ s, f i) ^ α) ^ (1 / α) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hα0.ne', ENNReal.rpow_one]
      _ ≤ (∑' i : ι, f i ^ α) ^ (1 / α) :=
          ENNReal.rpow_le_rpow ((hfin s).trans (sum_le_tsum s)) (one_div_nonneg.mpr hα0.le)
  calc (∑' i : ι, f i) ^ α ≤ ((∑' i : ι, f i ^ α) ^ (1 / α)) ^ α :=
        ENNReal.rpow_le_rpow hle hα0.le
    _ = ∑' i : ι, f i ^ α := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hα0.ne', ENNReal.rpow_one]

private lemma ennreal_tsum_rpow_le_rpow_tsum {ι : Type*} (f : ι → ℝ≥0∞) {α : ℝ} (hα1 : 1 ≤ α) :
    ∑' i : ι, f i ^ α ≤ (∑' i : ι, f i) ^ α := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
  by_cases htop : ∃ i ∈ s, f i = ∞
  · obtain ⟨i, hi, hfi⟩ := htop
    have hpow_top : (∑' i : ι, f i) ^ α = ∞ := top_unique <| by
      calc (∞ : ℝ≥0∞) = (f i) ^ α := by rw [hfi, ENNReal.top_rpow_of_pos hα0]
        _ ≤ (∑ j ∈ s, f j) ^ α :=
            ENNReal.rpow_le_rpow (Finset.single_le_sum (f := f) (fun _ _ ↦ zero_le) hi) hα0.le
        _ ≤ (∑' i : ι, f i) ^ α := ENNReal.rpow_le_rpow (sum_le_tsum s) hα0.le
    rw [hpow_top]; exact le_top
  · refine (?_ : ∑ i ∈ s, f i ^ α ≤ (∑ i ∈ s, f i) ^ α).trans
      (ENNReal.rpow_le_rpow (sum_le_tsum s) hα0.le)
    push Not at htop
    by_cases h0 : ∑ j ∈ s, f j = 0
    · rw [Finset.sum_eq_zero_iff] at h0
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [h0 i hi, ENNReal.zero_rpow_of_pos hα0],
        Finset.sum_eq_zero h0, ENNReal.zero_rpow_of_pos hα0]
    · let S := ∑ j ∈ s, f j
      have hS_top : S ≠ ∞ := (ENNReal.sum_lt_top.mpr fun i hi ↦ (htop i hi).lt_top).ne
      refine ((Finset.sum_le_sum (g := fun i ↦ f i * S ^ (α - 1)) fun i hi ↦ ?_).trans_eq
        (Finset.sum_mul _ _ _).symm).trans_eq ?_
      · by_cases hfi0 : f i = 0
        · simp [hfi0, ENNReal.zero_rpow_of_pos hα0]
        · conv_lhs => rw [show α = 1 + (α - 1) by ring]
          rw [ENNReal.rpow_add 1 (α - 1) hfi0 (htop i hi), ENNReal.rpow_one]
          exact mul_le_mul_of_nonneg_left
            (ENNReal.rpow_le_rpow (Finset.single_le_sum (fun _ _ ↦ zero_le) hi)
              (sub_nonneg.mpr hα1)) zero_le
      · change S * S ^ (α - 1) = S ^ α; nth_rw 1 [← ENNReal.rpow_one S]
        rw [← ENNReal.rpow_add 1 (α - 1) h0 hS_top]; dsimp only [S]; ring_nf

private lemma isProbabilityMeasure_mixture {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - ρ) • P₁ + ENNReal.ofReal ρ • P₂) :=
  ⟨by simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hρ1) hρ0, sub_add_cancel, ENNReal.ofReal_one]⟩

private lemma floor_real_renyiEntropyRV_eq (α : ℝ≥0∞) (P : Measure ℝ) :
    renyiEntropyRV α (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P = renyiEntropyRV α Int.floor P :=
  renyiEntropyRV_comp_of_injective Int.cast_injective α Int.floor P

private def quantizerPMF (m : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] : PMF ℤ :=
  ⟨fun k ↦ P {x : ℝ | ⌊(m : ℝ) * x⌋ = k},
    hasSum_fiber_of_countable (Int.measurable_floor.comp (measurable_const.mul measurable_id)) P⟩

private lemma quantizerPMF_apply (m : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] (k : ℤ) :
    quantizerPMF m P k = P {x : ℝ | ⌊(m : ℝ) * x⌋ = k} := rfl

private lemma renyiEntropyRV_uniformQuantizer_eq_pmf {m : ℕ} (hm : 0 < m) (α : ℝ)
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P =
      pmfRenyiEntropy (ENNReal.ofReal α) (quantizerPMF m P) := by
  rw [renyiEntropyRV_uniformQuantizer_eq hm]
  exact renyiEntropyRV_of_hasSum _ (quantizerPMF m P).2

private lemma pmfRenyiEntropy_ofReal_ne {ι : Type*} (q : PMF ι) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≠ 1) :
    pmfRenyiEntropy (ENNReal.ofReal α) q =
      ((((1 - α)⁻¹ : ℝ) : EReal) * ENNReal.log (∑' i : ι, q i ^ α)).toENNReal := by
  rw [pmfRenyiEntropy_of_ne (ofReal_ne_zero_of_pos hα0)
    (ofReal_ne_one_of_ne_one hα0 hα1) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hα0.le]

/-! ### Proposition 10: Discrete, Absolutely Continuous, and Mixed Information Dimension -/

private lemma discrete_pushforward_renyiEntropyRV_le (P : Measure ℝ) [IsProbabilityMeasure P]
    (hdiff : P.diffusePart = 0) {α : ℝ} (hα : 0 < α) {g : ℝ → ℤ} (hg : Measurable g) :
    renyiEntropyRV (ENNReal.ofReal α) g P ≤ renyiEntropyRV (ENNReal.ofReal α) id P := by
  classical
  have hsing : HasSum (fun x : ℝ ↦ P {x}) 1 := (diffusePart_eq_zero_iff_hasSum_singleton P).mp hdiff
  have hid : HasSum (fun x : ℝ ↦ P {ω | id ω = x}) 1 := by
    simpa [Set.ofPred_eq_eq_singleton] using hsing
  have hgf : HasSum (fun k : ℤ ↦ P {x | g x = k}) 1 := hasSum_fiber_of_countable hg P
  let p : PMF ℝ := ⟨fun x ↦ P {x}, hsing⟩
  let q : PMF ℤ := ⟨fun k ↦ P {x | g x = k}, hgf⟩
  have hrv_id : renyiEntropyRV (ENNReal.ofReal α) id P = pmfRenyiEntropy (ENNReal.ofReal α) p :=
    (renyiEntropyRV_of_hasSum _ hid).trans (congrArg (pmfRenyiEntropy _) (by
      ext x; change P {ω | id ω = x} = P {x}; simp [Set.ofPred_eq_eq_singleton]))
  have hrv_g : renyiEntropyRV (ENNReal.ofReal α) g P = pmfRenyiEntropy (ENNReal.ofReal α) q :=
    renyiEntropyRV_of_hasSum _ hgf
  rw [hrv_g, hrv_id]
  let supp := P.positiveSingletons
  have : Countable supp := (Measure.countable_positiveSingletons P).to_subtype
  have hp_tsum_supp : ∀ (φ : ℝ → ℝ≥0∞), (∀ x, p x = 0 → φ x = 0) →
      (∑' x : supp, φ (x : ℝ)) = ∑' x : ℝ, φ x := fun φ hφ0 ↦ by
    rw [tsum_subtype supp φ]
    exact tsum_congr fun x ↦ if hx : x ∈ supp then by simp [Set.indicator_of_mem hx] else by
      simp [Set.indicator_of_notMem hx,
        hφ0 x (not_not.mp ((Measure.mem_positiveSingletons_iff P x).not.mp hx))]
  have hp_meas : P = p.toMeasure := by
    have hat := Measure.atomicPart_add_diffusePart P
    rw [hdiff, add_zero] at hat; ext s hs
    rw [← hat, Measure.atomicPart_eq_sum_dirac, Measure.sum_apply _ hs, p.toMeasure_apply hs]
    have heq : (∑' i : supp, (P {(i : ℝ)} • Measure.dirac (i : ℝ)) s) =
        ∑' x : supp, s.indicator p (x : ℝ) := tsum_congr fun x ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
      by_cases hx : (x : ℝ) ∈ s <;> simp [hx]; rfl
    rw [heq]; exact hp_tsum_supp (s.indicator p) fun x hx ↦ by
      by_cases hxs : x ∈ s <;> simp [hxs, hx]
  have hq_eq : ∀ k : ℤ, q k = ∑' x : supp, if g (x : ℝ) = k then p (x : ℝ) else 0 := fun k ↦ by
    have hq_map : q k = p.toMeasure (g ⁻¹' {k}) := by
      change P {x | g x = k} = _; rw [← hp_meas]; rfl
    rw [hq_map, p.toMeasure_apply (hg (measurableSet_singleton k)),
      ← hp_tsum_supp ((g ⁻¹' {k}).indicator p) fun x hx ↦ by
        by_cases hgx : g x = k <;> simp [hgx, hx]]
    exact tsum_congr fun x ↦ by by_cases hgx : g (x : ℝ) = k <;> simp [hgx]
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rw [pmfRenyiEntropy_ofReal_ne q hα hlt.ne, pmfRenyiEntropy_ofReal_ne p hα hlt.ne]
    refine EReal.toENNReal_le_toENNReal (mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_)
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))))
    calc ∑' k : ℤ, (q k) ^ α
        = ∑' k : ℤ, (∑' x : supp, if g (x : ℝ) = k then p (x : ℝ) else 0) ^ α :=
          tsum_congr fun k ↦ by rw [hq_eq k]
      _ ≤ ∑' k : ℤ, ∑' x : supp, (if g (x : ℝ) = k then p (x : ℝ) else 0) ^ α :=
          tsum_le_tsum fun k ↦ ennreal_rpow_tsum_le _ hα hlt.le
      _ = ∑' k : ℤ, ∑' x : supp, if g (x : ℝ) = k then (p (x : ℝ)) ^ α else 0 :=
          tsum_congr fun k ↦ tsum_congr fun x ↦ by split_ifs <;> simp [ENNReal.zero_rpow_of_pos hα]
      _ = ∑' x : supp, ∑' k : ℤ, if g (x : ℝ) = k then (p (x : ℝ)) ^ α else 0 := tsum_comm
      _ = ∑' x : supp, (p (x : ℝ)) ^ α := tsum_congr fun x ↦ by
          rw [tsum_eq_single (g (x : ℝ)) (fun k hk ↦ by simp [Ne.symm hk]),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      _ = ∑' x : ℝ, (p x) ^ α := hp_tsum_supp (fun x ↦ (p x) ^ α) fun x hx ↦ by
          rw [hx, ENNReal.zero_rpow_of_pos hα]
  · simp only [ENNReal.ofReal_one, pmfRenyiEntropy_one, pmfShannonEntropy_def]
    have hterm : ∀ k : ℤ,
        ENNReal.ofReal (-(q k).toReal * Real.log (q k).toReal) ≤
          ∑' x : supp, if g (x : ℝ) = k then
            ENNReal.ofReal (-(p (x : ℝ)).toReal * Real.log (p (x : ℝ)).toReal) else 0 :=
      fun k ↦ by
      by_cases hqk : q k = 0
      · simp [hqk]
      · have hqk_pos : 0 < (q k).toReal := ENNReal.toReal_pos hqk (q.apply_ne_top k)
        let f : supp → ℝ := fun x ↦ if g (x : ℝ) = k then (p (x : ℝ)).toReal else 0
        have hf_nn : ∀ x : supp, 0 ≤ f x := fun x ↦ by dsimp only [f]; split_ifs <;> positivity
        have hsub : ∑' x : supp, ENNReal.ofReal (f x) = q k := by
          rw [hq_eq k]; refine tsum_congr fun x ↦ ?_
          dsimp only [f]; split_ifs <;> simp [ENNReal.ofReal_toReal (p.apply_ne_top x.1)]
        have hsumm : Summable f := (ENNReal.summable_toReal (hsub ▸ q.apply_ne_top k)).congr
          fun x ↦ ENNReal.toReal_ofReal (hf_nn x)
        have htsum_eq : ∑' x : supp, f x = (q k).toReal := by
          have hof := ENNReal.ofReal_tsum_of_nonneg hf_nn hsumm
          rw [hsub, ← ENNReal.ofReal_toReal (q.apply_ne_top k)] at hof
          exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf_nn) hqk_pos.le).mp hof
        have hle_sum : ∀ x : supp, f x * (-Real.log (q k).toReal) ≤
            if g (x : ℝ) = k then -(p (x : ℝ)).toReal * Real.log (p (x : ℝ)).toReal else 0 :=
          fun x ↦ by
          dsimp only [f]; split_ifs with hgx
          · by_cases hpx : p (x : ℝ) = 0
            · simp [hpx]
            · have hpx_pos : 0 < (p (x : ℝ)).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x.1)
              have hpx_le : p (x : ℝ) ≤ q k := by
                rw [hq_eq k]
                exact (le_tsum (fun y : supp ↦ if g (y : ℝ) = k then p (y : ℝ) else 0) x).trans_eq'
                  (by simp [hgx])
              nlinarith [Real.log_le_log hpx_pos (ENNReal.toReal_mono (q.apply_ne_top k) hpx_le)]
          · simp
        have h1 : HasSum (fun x : supp ↦ f x * (-Real.log (q k).toReal))
            ((q k).toReal * (-Real.log (q k).toReal)) :=
          (htsum_eq ▸ hsumm.hasSum).mul_right (-Real.log (q k).toReal)
        have h2 : (∑' x : supp, if g (x : ℝ) = k then
              ENNReal.ofReal (-(p (x : ℝ)).toReal * Real.log (p (x : ℝ)).toReal) else 0) =
            ∑' x : supp, ENNReal.ofReal (if g (x : ℝ) = k then
              -(p (x : ℝ)).toReal * Real.log (p (x : ℝ)).toReal else 0) :=
          tsum_congr fun x ↦ by split_ifs <;> simp
        rw [h2, show -(q k).toReal * Real.log (q k).toReal =
            (q k).toReal * (-Real.log (q k).toReal) by ring, ← h1.tsum_eq]
        by_cases htop : (∑' x : supp, ENNReal.ofReal (if g (x : ℝ) = k then
            -(p (x : ℝ)).toReal * Real.log (p (x : ℝ)).toReal else 0)) = ∞
        · rw [htop]; exact le_top
        · have hnn : ∀ x : supp, 0 ≤ if g (x : ℝ) = k then
              -(p (x : ℝ)).toReal * Real.log (p (x : ℝ)).toReal else 0 := fun x ↦ by
            split_ifs
            · exact Real.negMulLog_nonneg ENNReal.toReal_nonneg
                (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x.1))
            · exact le_rfl
          have hts : Summable fun x : supp ↦ if g (x : ℝ) = k then
              -(p (x : ℝ)).toReal * Real.log (p (x : ℝ)).toReal else 0 :=
            (ENNReal.summable_toReal htop).congr fun x ↦ ENNReal.toReal_ofReal (hnn x)
          rw [← ENNReal.ofReal_tsum_of_nonneg hnn hts]
          exact ENNReal.ofReal_le_ofReal (h1.summable.tsum_le_tsum hle_sum hts)
    calc ∑' k : ℤ, ENNReal.ofReal (-(q k).toReal * Real.log (q k).toReal)
        ≤ ∑' k : ℤ, ∑' x : supp, if g (x : ℝ) = k then
            ENNReal.ofReal (-(p (x : ℝ)).toReal * Real.log (p (x : ℝ)).toReal) else 0 :=
          tsum_le_tsum hterm
      _ = ∑' x : supp, ∑' k : ℤ, if g (x : ℝ) = k then
            ENNReal.ofReal (-(p (x : ℝ)).toReal * Real.log (p (x : ℝ)).toReal) else 0 := tsum_comm
      _ = ∑' x : supp, ENNReal.ofReal (-(p (x : ℝ)).toReal * Real.log (p (x : ℝ)).toReal) :=
          tsum_congr fun x ↦ by
            rw [tsum_eq_single (g (x : ℝ)) (fun k hk ↦ by simp [Ne.symm hk]),
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      _ = ∑' x : ℝ, ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) :=
          hp_tsum_supp (fun x ↦ ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal))
            fun x hx ↦ by rw [hx, ENNReal.toReal_zero, neg_zero, zero_mul, ENNReal.ofReal_zero]
  · rw [pmfRenyiEntropy_ofReal_ne q hα hgt.ne', pmfRenyiEntropy_ofReal_ne p hα hgt.ne']
    refine EReal.toENNReal_le_toENNReal ((EReal.coe_mul_le_coe_mul_iff_of_neg
      (inv_lt_zero.mpr (sub_neg.mpr hgt))).mpr (ENNReal.log_monotone ?_))
    calc ∑' x : ℝ, (p x) ^ α
        = ∑' x : supp, (p (x : ℝ)) ^ α := (hp_tsum_supp (fun x ↦ (p x) ^ α) fun x hx ↦ by
          rw [hx, ENNReal.zero_rpow_of_pos hα]).symm
      _ = ∑' x : supp, ∑' k : ℤ, if g (x : ℝ) = k then (p (x : ℝ)) ^ α else 0 :=
          tsum_congr fun x ↦ (by
            rw [tsum_eq_single (g (x : ℝ)) (fun k hk ↦ by simp [Ne.symm hk]),
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h] :
            (∑' k : ℤ, if g (x : ℝ) = k then (p (x : ℝ)) ^ α else 0) = (p (x : ℝ)) ^ α).symm
      _ = ∑' k : ℤ, ∑' x : supp, if g (x : ℝ) = k then (p (x : ℝ)) ^ α else 0 := tsum_comm
      _ = ∑' k : ℤ, ∑' x : supp, (if g (x : ℝ) = k then p (x : ℝ) else 0) ^ α :=
          tsum_congr fun k ↦ tsum_congr fun x ↦ by split_ifs <;> simp [ENNReal.zero_rpow_of_pos hα]
      _ ≤ ∑' k : ℤ, (∑' x : supp, if g (x : ℝ) = k then p (x : ℝ) else 0) ^ α :=
          tsum_le_tsum fun k ↦ ennreal_tsum_rpow_le_rpow_tsum _ hgt.le
      _ = ∑' k : ℤ, (q k) ^ α := tsum_congr fun k ↦ by rw [hq_eq k]

/-- **Proposition 10, Bullet 1**: every discrete Borel
probability measure (`P.diffusePart = 0`) with finite discrete Rényi entropy
$H_\alpha(\mathsf{X}_D) < \infty$ ($\alpha > 0$, including $\alpha = 1$) has Rényi information
dimension $d_\alpha(\mathsf{X}_D) = 0$. -/
theorem hasRenyiInfoDim_zero_of_diffusePart_eq_zero (P : Measure ℝ) [IsProbabilityMeasure P]
    (hdiff : P.diffusePart = 0) {α : ℝ} (hα : 0 < α)
    (hfin : renyiEntropyRV (ENNReal.ofReal α) id P < ∞) :
    HasRenyiInfoDim α P 0 := by
  rw [hasRenyiInfoDim_iff_tendsto_uniformQuantizer P hα]
  let c : ℝ := (renyiEntropyRV (ENNReal.ofReal α) id P).toReal
  have hle_c : ∀ m : ℕ, 2 ≤ m →
      (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P : EReal) /
          (Real.log (m : ℝ) : EReal) ≤
        ((c / Real.log (m : ℝ) : ℝ) : EReal) := fun m hm ↦ by
    have hm_pos : 0 < m := by omega
    have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
    have h1 : renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P ≤ ENNReal.ofReal c := by
      rw [renyiEntropyRV_uniformQuantizer_eq hm_pos, ENNReal.ofReal_toReal hfin.ne]
      exact discrete_pushforward_renyiEntropyRV_le P hdiff hα
        (Int.measurable_floor.comp (measurable_const.mul measurable_id))
    have h2 : (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P : EReal) ≤ (c : EReal) := by
      have hc := EReal.coe_ennreal_le_coe_ennreal_iff.mpr h1
      rwa [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg] at hc
    simpa [EReal.coe_div] using (EReal.div_coe_le_div_coe_iff hlogm).mpr h2
  have h0_le : ∀ m : ℕ, 2 ≤ m → (0 : EReal) ≤
      (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P : EReal) /
        (Real.log (m : ℝ) : EReal) := fun m hm ↦ by
    rw [div_eq_mul_inv, ← EReal.coe_inv]
    exact EReal.mul_nonneg (EReal.coe_ennreal_nonneg _)
      (EReal.coe_nonneg.mpr
        (inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m)))))
  have hreal_rhs : Tendsto (fun m : ℕ ↦ c / Real.log (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have htend_rhs : Tendsto (fun m : ℕ ↦ ((c / Real.log (m : ℝ) : ℝ) : EReal)) atTop
      (𝓝 (0 : EReal)) := continuous_coe_real_ereal.continuousAt.tendsto.comp hreal_rhs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simp) htend_rhs
    ((eventually_ge_atTop 2).mono h0_le) ((eventually_ge_atTop 2).mono hle_c)

private lemma ae_tendsto_closedBallInf_div_rnDeriv (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP_ac : P ≪ volume) :
    ∀ᵐ x ∂P, Tendsto (fun ε : ℝ ↦ P (closedBallInf x ε) / ENNReal.ofReal (2 * ε)) (𝓝[>] 0)
        (𝓝 (P.rnDeriv volume x)) ∧
      0 < P.rnDeriv volume x ∧ P.rnDeriv volume x < ∞ := by
  filter_upwards [hP_ac.ae_le (Besicovitch.ae_tendsto_rnDeriv P volume),
    Measure.rnDeriv_pos hP_ac, hP_ac.ae_le (Measure.rnDeriv_lt_top P volume)] with x hlim hp ht
  refine ⟨hlim.congr' ((eventually_mem_nhdsWithin).mono fun ε (_ : 0 < ε) ↦ ?_), hp, ht⟩
  rw [← closedBallInf_eq_closedBall, volume_closedBallInf]

private lemma lintegral_rnDeriv_rpow_pos (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP_ac : P ≪ volume) (μ : Measure ℝ) (hP_ae : P ≪ μ) (p : ℝ) :
    0 < ∫⁻ x, (P.rnDeriv volume x) ^ p ∂μ := by
  have hpos_ae : ∀ᵐ x ∂P, (0 : ℝ≥0∞) < (P.rnDeriv volume x) ^ p := by
    filter_upwards [Measure.rnDeriv_pos hP_ac, hP_ac.ae_le (Measure.rnDeriv_lt_top P volume)]
      with x hx0 hxtop
    exact ENNReal.rpow_pos hx0 hxtop.ne
  by_contra h0; rw [not_lt, le_zero_iff] at h0
  have hae0 := (lintegral_eq_zero_iff' ((Measure.measurable_rnDeriv P volume).pow_const
    p).aemeasurable).mp h0
  have hfalse : ∀ᵐ x ∂P, False := by
    filter_upwards [hP_ae.ae_le hae0, hpos_ae] with x hx hxp
    rw [hx] at hxp; exact lt_irrefl 0 hxp
  have h1 : P Set.univ = 0 := by
    rw [ae_iff] at hfalse; convert hfalse; simp
  exact absurd h1 (by simp)

/-- **Proposition 10, Bullet 2 (`0 < α ≤ 1`)**: every
absolutely continuous Borel probability measure `P ≪ volume` with $H_\alpha(\lfloor \mathsf{X}_C
\rfloor) < \infty$ and $\alpha \in (0, 1]$ has Rényi information dimension
$d_\alpha(\mathsf{X}_C) = 1$, with no additional density-integrability assumption. -/
theorem hasRenyiInfoDim_one_of_ac_of_le_one (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP_ac : P ≪ volume) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hfl : renyiEntropyRV (ENNReal.ofReal α) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞) :
    HasRenyiInfoDim α P 1 := by
  have hlo : (1 : EReal) ≤ lowerRenyiInfoDim α P := by
    rcases eq_or_lt_of_le hα1 with rfl | hα_lt
    · let g : ℝ → ℝ → ℝ≥0∞ := fun ε x ↦
        ENNReal.ofReal ((-ENNReal.log (P (closedBallInf x ε))).toENNReal.toReal / (-Real.log ε))
      have hg_meas : ∀ ε : ℝ, Measurable (g ε) := fun ε ↦
        ENNReal.measurable_ofReal.comp ((ENNReal.measurable_toReal.comp
          (Measurable.ereal_toENNReal (Measurable.neg
            (ENNReal.measurable_log.comp (measurable_measure_closedBallInf P ε))))).div_const _)
      have hg_ae : ∀ᵐ x ∂P, (1 : ℝ≥0∞) ≤ Filter.liminf (fun ε : ℝ ↦ g ε x) (𝓝[>] 0) := by
        filter_upwards [ae_tendsto_closedBallInf_div_rnDeriv P hP_ac] with x ⟨hx_lim, hx_pos, hx_lt⟩
        have hlog_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
            (-ENNReal.log (P (closedBallInf x ε))).toENNReal.toReal / (-Real.log ε) =
              1 - Real.log ((P (closedBallInf x ε) / ENNReal.ofReal (2 * ε)).toReal) /
                (-Real.log ε) - Real.log 2 / (-Real.log ε) := by
          filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2),
            hx_lim.eventually (Ioo_mem_nhds hx_pos hx_lt)] with ε ⟨hε0, hε_half⟩ ⟨hdiv_pos, _⟩
          have hball_pos : P (closedBallInf x ε) ≠ 0 := fun h0 ↦ by
            rw [h0, ENNReal.zero_div] at hdiv_pos; exact lt_irrefl _ hdiv_pos
          have hball_lt : P (closedBallInf x ε) ≠ ∞ := measure_ne_top P _
          have hlog_b : (-ENNReal.log (P (closedBallInf x ε))).toENNReal.toReal =
              -Real.log (P (closedBallInf x ε)).toReal := by
            rw [ENNReal.log_pos_real hball_pos hball_lt, ← EReal.coe_neg, EReal.real_coe_toENNReal,
              ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
                (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)))]
          have hdiv_toReal : (P (closedBallInf x ε) / ENNReal.ofReal (2 * ε)).toReal =
              (P (closedBallInf x ε)).toReal / (2 * ε) := by
            rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity)]
          have hb_pos : 0 < (P (closedBallInf x ε)).toReal := ENNReal.toReal_pos hball_pos hball_lt
          have hlog_neg : Real.log ε ≠ 0 := (Real.log_neg hε0 (by linarith)).ne
          rw [hlog_b, hdiv_toReal, Real.log_div hb_pos.ne' (by positivity),
            Real.log_mul two_ne_zero hε0.ne']
          field_simp [hlog_neg]; ring
        have hinv_log : Tendsto (fun ε : ℝ ↦ (-Real.log ε)⁻¹) (𝓝[>] 0) (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero)
        have hlog_lim : Tendsto (fun ε : ℝ ↦
            Real.log ((P (closedBallInf x ε) / ENNReal.ofReal (2 * ε)).toReal)) (𝓝[>] 0)
            (𝓝 (Real.log (P.rnDeriv volume x).toReal)) :=
          (Real.continuousAt_log (ENNReal.toReal_pos hx_pos.ne' hx_lt.ne).ne').tendsto.comp
            ((ENNReal.continuousAt_toReal hx_lt.ne).tendsto.comp hx_lim)
        have hterm1 : Tendsto (fun ε : ℝ ↦
            Real.log ((P (closedBallInf x ε) / ENNReal.ofReal (2 * ε)).toReal) / (-Real.log ε))
            (𝓝[>] 0) (𝓝 0) := by
          simpa [div_eq_mul_inv] using hlog_lim.mul hinv_log
        have hterm2 : Tendsto (fun ε : ℝ ↦ Real.log 2 / (-Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log 2)).mul hinv_log
        have hreal_lim : Tendsto (fun ε : ℝ ↦
            1 - Real.log ((P (closedBallInf x ε) / ENNReal.ofReal (2 * ε)).toReal) /
              (-Real.log ε) - Real.log 2 / (-Real.log ε)) (𝓝[>] 0) (𝓝 1) := by
          simpa using (tendsto_const_nhds.sub hterm1).sub hterm2
        have htend : Tendsto (fun ε : ℝ ↦ g ε x) (𝓝[>] 0) (𝓝 1) := by
          simpa [g, ENNReal.ofReal_one] using ENNReal.tendsto_ofReal
            (hreal_lim.congr' (hlog_eq.mono fun _ h ↦ h.symm))
        rw [htend.liminf_eq]
      have hfatou : (1 : ℝ≥0∞) ≤ Filter.liminf (fun ε : ℝ ↦ ∫⁻ x, g ε x ∂P) (𝓝[>] 0) :=
        calc (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂P := by simp
          _ ≤ ∫⁻ x, Filter.liminf (fun ε : ℝ ↦ g ε x) (𝓝[>] 0) ∂P := lintegral_mono_ae hg_ae
          _ ≤ Filter.liminf (fun ε : ℝ ↦ ∫⁻ x, g ε x ∂P) (𝓝[>] 0) := lintegral_liminf_le hg_meas
      have hrat_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∫⁻ x, g ε x ∂P : EReal) ≤ renyiBallRatio 1 P ε := by
        filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hε_half⟩
        have hneg_log : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 (by linarith))
        have hlint : ∫⁻ x, g ε x ∂P ≤ (∫⁻ x, (-ENNReal.log (P (closedBallInf x ε))).toENNReal ∂P) *
            ENNReal.ofReal (-Real.log ε)⁻¹ := by
          refine (lintegral_mono fun x ↦ ?_).trans_eq (lintegral_mul_const _
            (Measurable.ereal_toENNReal (Measurable.neg (ENNReal.measurable_log.comp
              (measurable_measure_closedBallInf P ε)))))
          dsimp only [g]; rw [div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_right ENNReal.ofReal_toReal_le zero_le
        rw [renyiBallRatio_one hε0 (by linarith), mul_comm]
        have hcoe := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlint
        rwa [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal,
          max_eq_left (inv_nonneg.mpr hneg_log.le)] at hcoe
      refine le_ereal_of_forall_pos_sub_le fun δ hδ ↦ ?_
      have hev_lt : ∀ᶠ ε : ℝ in 𝓝[>] 0, ENNReal.ofReal (1 - δ) ≤ ∫⁻ x, g ε x ∂P := by
        by_cases hδ1 : 1 ≤ δ
        · exact Eventually.of_forall fun ε ↦ by
            rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]; exact zero_le
        · exact (eventually_lt_of_lt_liminf ((ENNReal.ofReal_lt_one.mpr
            (by linarith)).trans_le hfatou)).mono fun _ h ↦ h.le
      have hev_ratio : ∀ᶠ ε : ℝ in 𝓝[>] 0, ((1 - δ : ℝ) : EReal) ≤ renyiBallRatio 1 P ε := by
        filter_upwards [hrat_eq, hev_lt] with ε hrat hge
        have h1 : ((1 - δ : ℝ) : EReal) ≤ ((∫⁻ x, g ε x ∂P : ℝ≥0∞) : EReal) := by
          by_cases hδ1 : 1 ≤ δ
          · exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans (EReal.coe_ennreal_nonneg _)
          · have hco := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hge
            rwa [EReal.coe_ennreal_ofReal, max_eq_left (by linarith)] at hco
        exact h1.trans hrat
      simpa [lowerRenyiInfoDim_def, EReal.coe_sub] using
        le_liminf_of_le (by isBoundedDefault) hev_ratio
    · let C : ℝ≥0∞ := ∫⁻ x, (P.rnDeriv volume x) ^ (α - 1) ∂P
      have hC_pos : 0 < C :=
        lintegral_rnDeriv_rpow_pos P hP_ac P Measure.AbsolutelyContinuous.rfl (α - 1)
      let f : ℝ → ℝ → ℝ≥0∞ := fun ε x ↦
        ENNReal.ofReal (2 * ε) ^ (1 - α) * (P (closedBallInf x ε)) ^ (α - 1)
      have hf_meas : ∀ ε : ℝ, Measurable (f ε) := fun ε ↦
        measurable_const.mul ((measurable_measure_closedBallInf P ε).pow_const _)
      have hf_ae : ∀ᵐ x ∂P, Tendsto (fun ε : ℝ ↦ f ε x) (𝓝[>] 0)
          (𝓝 ((P.rnDeriv volume x) ^ (α - 1))) := by
        filter_upwards [ae_tendsto_closedBallInf_div_rnDeriv P hP_ac] with x ⟨hx_lim, _, _⟩
        refine (((ENNReal.continuous_rpow_const (y := α - 1)).continuousAt.tendsto).comp
          hx_lim).congr' ((eventually_mem_nhdsWithin).mono fun ε (hε : 0 < ε) ↦ ?_)
        have h2ε0 : ENNReal.ofReal (2 * ε) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        change (P (closedBallInf x ε) / ENNReal.ofReal (2 * ε)) ^ (α - 1) =
          ENNReal.ofReal (2 * ε) ^ (1 - α) * P (closedBallInf x ε) ^ (α - 1)
        rw [div_eq_mul_inv, ENNReal.mul_rpow_of_ne_top (measure_ne_top P _)
          (ENNReal.inv_ne_top.mpr h2ε0), ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_sub, mul_comm]
      have hC_le : C ≤ Filter.liminf (fun ε : ℝ ↦ ∫⁻ x, f ε x ∂P) (𝓝[>] 0) :=
        (lintegral_congr_ae (hf_ae.mono fun _ hx ↦ hx.liminf_eq.symm)).trans_le
          (lintegral_liminf_le hf_meas)
      have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
      let c₀ : ℝ≥0∞ := min (C / 2) 1
      have hc₀_pos : 0 < c₀ := lt_min (ENNReal.div_pos hC_pos.ne' (by norm_num)) one_pos
      have hc₀_lt : c₀ < ∞ := (min_le_right _ _).trans_lt ENNReal.one_lt_top
      have hc₀_lt_liminf : c₀ < Filter.liminf (fun ε : ℝ ↦ ∫⁻ x, f ε x ∂P) (𝓝[>] 0) := by
        refine lt_of_lt_of_le ?_ hC_le
        by_cases hC_top : C = ∞
        · exact hc₀_lt.trans_eq hC_top.symm
        · exact (min_le_left _ _).trans_lt (ENNReal.half_lt_self hC_pos.ne' hC_top)
      refine le_ereal_of_forall_pos_sub_le fun δ hδ ↦ ?_
      let K : ℝ := (1 - α)⁻¹ * (Real.log c₀.toReal - (1 - α) * Real.log 2)
      let ε₀ : ℝ := min (1 / 2) (Real.exp (-|K| / δ))
      have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (Real.exp_pos _)
      have hev_ratio : ∀ᶠ ε : ℝ in 𝓝[>] 0, ((1 - δ : ℝ) : EReal) ≤ renyiBallRatio α P ε := by
        filter_upwards [Ioo_mem_nhdsGT hε₀_pos, eventually_lt_of_lt_liminf hc₀_lt_liminf] with ε
          ⟨hε0, hε_lt⟩ hlt_f
        have hε_half : ε < 1 / 2 := hε_lt.trans_le (min_le_left _ _)
        have hneg_log : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 (by linarith))
        have hK_div : |K| / (-Real.log ε) ≤ δ := by
          have hlog := Real.log_lt_log hε0 (hε_lt.trans_le (min_le_right _ _))
          rw [Real.log_exp] at hlog
          have hlog' := (mul_lt_mul_iff_of_pos_left hδ).mpr hlog
          rw [mul_div_cancel₀ _ hδ.ne'] at hlog'
          exact (div_le_iff₀ hneg_log).mpr (by linarith)
        have hB_ge : c₀ * ENNReal.ofReal (2 * ε) ^ (α - 1) ≤
            ∫⁻ x, (P (closedBallInf x ε)) ^ (α - 1) ∂P := by
          have hflint : ∫⁻ x, f ε x ∂P =
              ENNReal.ofReal (2 * ε) ^ (1 - α) * ∫⁻ x, (P (closedBallInf x ε)) ^ (α - 1) ∂P :=
            lintegral_const_mul _ ((measurable_measure_closedBallInf P ε).pow_const _)
          have hmul := mul_le_mul_of_nonneg_right (hflint ▸ hlt_f.le)
            (zero_le (a := ENNReal.ofReal (2 * ε) ^ (α - 1)))
          rwa [mul_assoc, mul_comm (∫⁻ x, (P (closedBallInf x ε)) ^ (α - 1) ∂P), ← mul_assoc,
            ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
              ENNReal.ofReal_lt_top.ne,
            show (1 - α) + (α - 1) = 0 by ring, ENNReal.rpow_zero, one_mul] at hmul
        have hlog_ge := ENNReal.log_monotone hB_ge
        rw [ENNReal.log_mul_add, ENNReal.log_pos_real hc₀_pos.ne' hc₀_lt.ne,
          ENNReal.log_rpow, ENNReal.log_ofReal_of_pos (by positivity),
          ← EReal.coe_mul, ← EReal.coe_add] at hlog_ge
        rw [renyiBallRatio_of_ne_one hα_lt.ne hε0 (by linarith),
          show (α - 1) * Real.log ε = (1 - α) * (-Real.log ε) by ring]
        have hmul_le := mul_le_mul_of_nonneg_left hlog_ge
          (EReal.coe_nonneg.mpr (inv_pos.mpr (mul_pos h1α_pos hneg_log)).le)
        rw [← EReal.coe_mul] at hmul_le
        refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hmul_le
        rw [Real.log_mul two_ne_zero hε0.ne']
        have hrew : ((1 - α) * (-Real.log ε))⁻¹ *
              (Real.log c₀.toReal + (α - 1) * (Real.log 2 + Real.log ε)) =
            1 + K / (-Real.log ε) := by
          dsimp only [K]; field_simp [h1α_pos.ne', (Real.log_neg hε0 (by linarith)).ne]; ring
        rw [hrew]
        linarith [div_le_div_of_nonneg_right (neg_abs_le K) hneg_log.le,
          show -|K| / (-Real.log ε) = -(|K| / (-Real.log ε)) by ring]
      simpa [lowerRenyiInfoDim_def, EReal.coe_sub] using
        le_liminf_of_le (by isBoundedDefault) hev_ratio
  have hup := upperRenyiInfoDim_le_one_of_floor_lt_top P hα0 hfl
  have hchain := lowerRenyiInfoDim_def α P ▸ upperRenyiInfoDim_def α P ▸
    liminf_le_limsup (u := renyiBallRatio α P) (f := 𝓝[>] 0)
  exact hasRenyiInfoDim_of_lower_eq_upper
    (le_antisymm (hchain.trans hup) hlo) (le_antisymm hup (hlo.trans hchain))

/-- **Proposition 10, Bullet 2 (`1 < α`, Csiszár 1962 $L^\alpha$ repair)**: if `P ≪ volume`, `1
< α`,
$H_\alpha(\lfloor \mathsf{X}_C \rfloor) < \infty$, and
$\int_{\mathbb{R}} (dP / d\mathrm{Leb})^\alpha\,dx < \infty$, then
$d_\alpha(\mathsf{X}_C) = 1$. -/
theorem hasRenyiInfoDim_one_of_ac_of_one_lt (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP_ac : P ≪ volume) {α : ℝ} (hα : 1 < α)
    (hfl : renyiEntropyRV (ENNReal.ofReal α) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞)
    (hLp : (∫⁻ x, (P.rnDeriv volume x) ^ α ∂volume) < ∞) :
    HasRenyiInfoDim α P 1 := by
  let I : ℝ≥0∞ := ∫⁻ x, (P.rnDeriv volume x) ^ α ∂volume
  have hI_pos : 0 < I := lintegral_rnDeriv_rpow_pos P hP_ac volume hP_ac α
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hq : α.HolderConjugate (α / (α - 1)) := Real.HolderConjugate.conjExponent hα
  have hlo : (1 : EReal) ≤ lowerRenyiInfoDim α P := by
    rw [lowerRenyiInfoDim_eq_liminf_uniformQuantizer P hα0]
    refine le_ereal_of_forall_pos_sub_le fun δ hδ ↦ ?_
    let c : ℝ := (α - 1)⁻¹ * Real.log I.toReal
    have hev : ∀ᶠ m : ℕ in atTop, ((1 - δ : ℝ) : EReal) ≤
        (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P : EReal) /
          (Real.log (m : ℝ) : EReal) := by
      refine (eventually_ge_atTop (max 2 ⌈Real.exp (|c| / δ)⌉₊)).mono fun m hm ↦ ?_
      have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
      have hm_pos : 0 < m := by omega
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm2)
      have hm1R : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      have hceilR : Real.exp (|c| / δ) ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
      have hc_div := (c_div_log_le_of_exp_le hδ hm1R hceilR).2.2
      rw [renyiEntropyRV_uniformQuantizer_eq_pmf hm_pos,
        pmfRenyiEntropy_ofReal_ne (quantizerPMF m P) hα0 hα.ne']
      let q : PMF ℤ := quantizerPMF m P
      let cell : ℤ → Set ℝ := fun k ↦ {x : ℝ | ⌊(m : ℝ) * x⌋ = k}
      have hg_meas : Measurable fun x : ℝ ↦ ⌊(m : ℝ) * x⌋ :=
        Int.measurable_floor.comp (measurable_const.mul measurable_id)
      have hcell_eq : ∀ k : ℤ, cell k = Set.Ico ((k : ℝ) / (m : ℝ)) (((k : ℝ) + 1) / (m : ℝ)) :=
        fun k ↦ by
          ext x; simp only [cell, Set.mem_ofPred_eq, Set.mem_Ico, Int.floor_eq_iff]
          constructor <;> intro ⟨h1, h2⟩
          · exact ⟨(div_le_iff₀ hmR).mpr (by linarith), (lt_div_iff₀ hmR).mpr (by linarith)⟩
          · exact ⟨by rw [mul_comm]; exact (div_le_iff₀ hmR).mp h1,
              by rw [mul_comm]; exact (lt_div_iff₀ hmR).mp h2⟩
      have hcell_vol : ∀ k : ℤ, volume (cell k) = (m : ℝ≥0∞)⁻¹ := fun k ↦ by
        rw [hcell_eq k, Real.volume_Ico,
          show ((k : ℝ) + 1) / (m : ℝ) - (k : ℝ) / (m : ℝ) = (m : ℝ)⁻¹ by
            field_simp [hmR.ne']; ring,
          ENNReal.ofReal_inv_of_pos hmR, ENNReal.ofReal_natCast]
      have hterm : ∀ k : ℤ, (q k) ^ α ≤ (m : ℝ≥0∞) ^ (1 - α) *
          ∫⁻ x in cell k, (P.rnDeriv volume x) ^ α ∂volume := fun k ↦ by
        have hqk : q k = ∫⁻ x in cell k, P.rnDeriv volume x ∂volume :=
          (Measure.setLIntegral_rnDeriv hP_ac (cell k)).symm
        have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (cell k)) hq
          (Measure.measurable_rnDeriv P volume).aemeasurable measurable_const.aemeasurable
          (g := fun _ ↦ (1 : ℝ≥0∞))
        simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
          Measure.restrict_apply_univ, hcell_vol k, ← hqk] at hholder
        have hpow := ENNReal.rpow_le_rpow hholder hα0.le
        rwa [ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hα0.ne', ENNReal.rpow_one, one_div_div,
          div_mul_cancel₀ _ hα0.ne', one_mul, ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_sub,
          mul_comm] at hpow
      have hsum_le : (∑' k : ℤ, (q k) ^ α) ≤ (m : ℝ≥0∞) ^ (1 - α) * I := by
        calc ∑' k : ℤ, (q k) ^ α
            ≤ ∑' k : ℤ, (m : ℝ≥0∞) ^ (1 - α) *
                ∫⁻ x in cell k, (P.rnDeriv volume x) ^ α ∂volume := tsum_le_tsum hterm
          _ = (m : ℝ≥0∞) ^ (1 - α) *
                ∑' k : ℤ, ∫⁻ x in cell k, (P.rnDeriv volume x) ^ α ∂volume := ENNReal.tsum_mul_left
          _ = (m : ℝ≥0∞) ^ (1 - α) * ∫⁻ x, (P.rnDeriv volume x) ^ α ∂volume := by
              have hsum_cells : (∑' k : ℤ, ∫⁻ x in cell k, (P.rnDeriv volume x) ^ α ∂volume) =
                  ∫⁻ x, (P.rnDeriv volume x) ^ α ∂volume := by
                have hu : (⋃ k : ℤ, (fun x : ℝ ↦ ⌊(m : ℝ) * x⌋) ⁻¹' {k}) = Set.univ := by
                  ext x; simp
                change (∑' k : ℤ, ∫⁻ x in (fun x : ℝ ↦ ⌊(m : ℝ) * x⌋) ⁻¹' {k},
                    (P.rnDeriv volume x) ^ α ∂volume) = _
                rw [← lintegral_iUnion (fun k ↦ hg_meas (measurableSet_singleton k))
                  (fun a b hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.symm.trans hb)),
                  hu, setLIntegral_univ]
              rw [hsum_cells]
      have hq_pos := renyiEntropy_sum_pos q α
      have hq_le1 : ∑' k : ℤ, (q k) ^ α ≤ 1 := q.tsum_coe ▸ tsum_le_tsum fun k ↦ by
        simpa using ENNReal.rpow_le_rpow_of_exponent_ge (q.coe_le_one k) hα.le
      have hq_ne_top : (∑' k : ℤ, (q k) ^ α) ≠ ∞ := (hq_le1.trans_lt ENNReal.one_lt_top).ne
      have hm_pow_pos : (0 : ℝ≥0∞) < (m : ℝ≥0∞) ^ (1 - α) :=
        ENNReal.rpow_pos (Nat.cast_pos.mpr hm_pos) (ENNReal.natCast_ne_top m)
      have hm_pow_ne_top : (m : ℝ≥0∞) ^ (1 - α) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_ne_zero (Nat.cast_pos.mpr hm_pos).ne' (ENNReal.natCast_ne_top m)
      have hlog_le := ENNReal.log_monotone hsum_le
      rw [ENNReal.log_pos_real hq_pos.ne' hq_ne_top, ENNReal.log_mul_add,
        ENNReal.log_pos_real hm_pow_pos.ne' hm_pow_ne_top,
        ENNReal.log_pos_real hI_pos.ne' hLp.ne, ← EReal.coe_add] at hlog_le
      have hmul_ge := (EReal.coe_mul_le_coe_mul_iff_of_neg (inv_lt_zero.mpr (sub_neg.mpr hα))).mpr
        hlog_le
      rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hmul_ge
      have hreal_eq : (1 - α)⁻¹ * (Real.log ((m : ℝ≥0∞) ^ (1 - α)).toReal + Real.log I.toReal) =
          Real.log (m : ℝ) - c := by
        rw [← ENNReal.toReal_rpow, ENNReal.toReal_natCast, Real.log_rpow hmR]
        have h1α : 1 - α ≠ 0 := (sub_neg.mpr hα).ne
        have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
        dsimp only [c]; field_simp [h1α, hα1]; ring
      have hq_ent_ge : (((Real.log (m : ℝ) - c : ℝ) : EReal)) ≤
          (((((1 - α)⁻¹ : ℝ) : EReal) * ENNReal.log (∑' k : ℤ, (q k) ^ α)).toENNReal : EReal) := by
        rw [ENNReal.log_pos_real hq_pos.ne' hq_ne_top, ← EReal.coe_mul, EReal.real_coe_toENNReal,
          EReal.coe_ennreal_ofReal]
        exact EReal.coe_le_coe_iff.mpr ((hreal_eq ▸ hmul_ge).trans (le_max_left _ _))
      have hdiv := ((EReal.div_coe_le_div_coe_iff hlogm).mpr hq_ent_ge).trans_eq'
        (by rw [← EReal.coe_div])
      refine le_trans ?_ hdiv
      refine EReal.coe_le_coe_iff.mpr ?_
      rw [sub_div, div_self hlogm.ne']; linarith
    simpa [EReal.coe_sub] using le_liminf_of_le (by isBoundedDefault) hev
  have hup := upperRenyiInfoDim_le_one_of_floor_lt_top P hα0 hfl
  have hchain : lowerRenyiInfoDim α P ≤ upperRenyiInfoDim α P := by
    rw [lowerRenyiInfoDim_eq_liminf_uniformQuantizer P hα0,
      upperRenyiInfoDim_eq_limsup_uniformQuantizer P hα0]
    exact liminf_le_limsup
  exact hasRenyiInfoDim_of_lower_eq_upper
    (le_antisymm (hchain.trans hup) hlo) (le_antisymm hup (hlo.trans hchain))

/-- **Proposition 10, Bullet 2 (`1 < α`, genuine zero-mean counterexample)**: for every `α > 1`,
there exists a Borel probability measure
`P ≪ volume` (supported on `[-1, 1]`) with `Integrable id P`, `∫ x, x ∂P = 0`,
`renyiEntropyRV (ENNReal.ofReal α) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞`, and
`upperRenyiInfoDim α P ≤ 1 / 2` (so `¬ HasRenyiInfoDim α P 1`). -/
theorem exists_ac_zero_mean_floor_lt_top_upperRenyiInfoDim_lt_one {α : ℝ} (hα : 1 < α) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P ≪ volume ∧ Integrable id P ∧
      (∫ x, x ∂P = 0) ∧
      renyiEntropyRV (ENNReal.ofReal α) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞ ∧
      upperRenyiInfoDim α P ≤ ((1 / 2 : ℝ) : EReal) ∧ ¬ HasRenyiInfoDim α P 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  let r : ℝ := (α - 1) / (2 * α)
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hα) (by positivity)
  have hr_lt : r < 1 / 2 := by
    dsimp only [r]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hr_neg1 : -1 < r - 1 := by linarith
  let dens : ℝ → ℝ := fun x ↦ if 0 < |x| ∧ |x| < 1 then (r / 2) * |x| ^ (r - 1) else 0
  have hdens_nn : ∀ x : ℝ, 0 ≤ dens x := fun x ↦ by
    dsimp only [dens]; split_ifs
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg x) _)
    · exact le_rfl
  have hdens_meas : Measurable dens := Measurable.ite
    ((measurableSet_Ioi.preimage continuous_abs.measurable).inter
      (measurableSet_Iio.preimage continuous_abs.measurable))
    (measurable_const.mul ((continuous_abs.measurable).pow_const _)) measurable_const
  have hdens_even : ∀ x : ℝ, dens (-x) = dens x := fun x ↦ by simp only [dens, abs_neg]
  have hIoo_rpow : ∀ a : ℝ, 0 < a → a ≤ 1 →
      (∫ x in Set.Ioo (0 : ℝ) a, (r / 2) * x ^ (r - 1)) = a ^ r / 2 := fun a ha0 _ ↦ by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha0.le,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr_neg1),
      Real.zero_rpow (by linarith : r - 1 + 1 ≠ 0), show r - 1 + 1 = r by ring, sub_zero]
    field_simp [hr_pos.ne']
  have hIoo_int : IntegrableOn (fun x : ℝ ↦ (r / 2) * x ^ (r - 1)) (Set.Ioo 0 1) volume := by
    have h2 : IntegrableOn (fun x : ℝ ↦ x ^ (r - 1)) (Set.Ioc 0 1) volume := by
      have h1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (r - 1)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' hr_neg1
      simpa [Set.uIoc_of_le zero_le_one] using h1.def'
    exact (h2.mono_set Set.Ioo_subset_Ioc_self).const_mul (r / 2)
  have hdens_Ioo_int : IntegrableOn dens (Set.Ioo (0 : ℝ) 1) volume :=
    hIoo_int.congr_fun (fun x hx ↦ by
      simp only [dens, abs_of_pos hx.1, hx.1, hx.2, and_self, ↓reduceIte]) measurableSet_Ioo
  have hdens_Ioi_ind :
      (Set.Ioi (0 : ℝ)).indicator dens = (Set.Ioo (0 : ℝ) 1).indicator dens := by
    ext x; by_cases h1 : 0 < x <;> by_cases h2 : x < 1 <;>
      simp [dens, abs_of_pos, h1, h2]
  have hdens_Ioi_lint : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (dens x) = 2⁻¹ := by
    have hdens_Ioi_int : IntegrableOn dens (Set.Ioi (0 : ℝ)) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mp
        (hdens_Ioi_ind ▸ (integrable_indicator_iff measurableSet_Ioo).mpr hdens_Ioo_int)
    have hdens_Ioi_eq : ∫ x in Set.Ioi (0 : ℝ), dens x = 1 / 2 := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi, hdens_Ioi_ind,
        MeasureTheory.integral_indicator measurableSet_Ioo]
      calc ∫ x in Set.Ioo (0 : ℝ) 1, dens x
          = ∫ x in Set.Ioo (0 : ℝ) 1, (r / 2) * x ^ (r - 1) :=
            setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
              simp only [dens, abs_of_pos hx.1, hx.1, hx.2, and_self, ↓reduceIte]
        _ = 1 / 2 := by rw [hIoo_rpow 1 one_pos le_rfl, Real.one_rpow]
    rw [← ofReal_integral_eq_lintegral_ofReal hdens_Ioi_int (ae_of_all _ hdens_nn),
      hdens_Ioi_eq, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_ofNat]
  have hdens_Iic_lint : ∫⁻ x in Set.Iic (0 : ℝ), ENNReal.ofReal (dens x) = 2⁻¹ := by
    have hneg_meas : Measurable (fun y : ℝ ↦ (Set.Iic (0 : ℝ)).indicator
        (fun x ↦ ENNReal.ofReal (dens x)) y) :=
      (ENNReal.measurable_ofReal.comp hdens_meas).indicator measurableSet_Iic
    rw [← MeasureTheory.lintegral_indicator measurableSet_Iic,
      ← (Measure.measurePreserving_neg volume).lintegral_comp hneg_meas,
      ← hdens_Ioi_lint, ← MeasureTheory.lintegral_indicator measurableSet_Ioi]
    have h0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
      rw [ae_iff]; simp
    exact lintegral_congr_ae (h0.mono fun x hx0 ↦ by
      dsimp only
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr (by linarith)),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hx), hdens_even]
      · have hxlt : x < 0 := lt_of_le_of_ne (not_lt.mp hx) hx0
        rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr (by linarith)),
          Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (by linarith))])
  have hdens_lint_univ : ∫⁻ x, ENNReal.ofReal (dens x) = 1 := by
    rw [← MeasureTheory.lintegral_add_compl (fun x ↦ ENNReal.ofReal (dens x)) measurableSet_Iic,
      show (Set.Iic (0 : ℝ))ᶜ = Set.Ioi 0 by ext x; simp, hdens_Iic_lint, hdens_Ioi_lint,
      ENNReal.inv_two_add_inv_two]
  let P : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (dens x)
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact hdens_lint_univ⟩
  have hP_ac : P ≪ volume := withDensity_absolutelyContinuous volume _
  have hsupp_bnd : ∀ᵐ x ∂P, |x| ≤ 1 := by
    have hs : MeasurableSet {x : ℝ | ¬ |x| ≤ 1} :=
      (measurableSet_le continuous_abs.measurable measurable_const).compl
    refine ae_iff.mpr ?_
    rw [withDensity_apply _ hs]
    change ∫⁻ x in {x : ℝ | ¬ |x| ≤ 1}, (ENNReal.ofReal ∘ dens) x ∂volume = 0
    rw [setLIntegral_eq_zero_iff hs (ENNReal.measurable_ofReal.comp hdens_meas)]
    exact ae_of_all _ fun x hx ↦ by simp [dens, show ¬ |x| < 1 by linarith [not_le.mp hx]]
  have hid_int : Integrable id P :=
    Integrable.mono' (integrable_const (1 : ℝ)) aemeasurable_id.aestronglyMeasurable
      (hsupp_bnd.mono fun x hx ↦ by simpa using hx)
  have hint_zero : ∫ x, x ∂P = 0 := by
    change ∫ x, x ∂(volume.withDensity (ENNReal.ofReal ∘ dens)) = 0
    rw [integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hdens_meas)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [Function.comp_apply, ENNReal.toReal_ofReal (hdens_nn _), smul_eq_mul]
    have hneg_eq := MeasureTheory.integral_neg_eq_self (fun x : ℝ ↦ x * dens x) volume
    have hodd : ∫ x : ℝ, (-x) * dens (-x) = -(∫ x : ℝ, x * dens x) := by
      simp_rw [hdens_even, neg_mul, integral_neg]
    simpa [mul_comm] using (by linarith : ∫ x : ℝ, x * dens x = 0)
  have hfl_fin : renyiEntropyRV (ENNReal.ofReal α) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞ := by
    rw [floor_real_renyiEntropyRV_eq]
    exact renyiEntropyRV_lt_top_of_one_lt (ENNReal.one_lt_ofReal.mpr hα) Int.floor P
  have hup_le : upperRenyiInfoDim α P ≤ ((1 / 2 : ℝ) : EReal) := by
    rw [upperRenyiInfoDim_eq_limsup_uniformQuantizer P hα0]
    have hm_bound : ∀ m : ℕ, 2 ≤ m →
        (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P : EReal) /
          (Real.log (m : ℝ) : EReal) ≤
          ((((α - 1)⁻¹ * (α * Real.log 2) : ℝ) / Real.log (m : ℝ) + 1 / 2 : ℝ) : EReal) := by
      intro m hm2
      have hm_pos : 0 < m := by omega
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have h1m_le1 : 1 / (m : ℝ) ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast (by omega : 1 ≤ m))
      have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm2)
      rw [renyiEntropyRV_uniformQuantizer_eq_pmf hm_pos,
        pmfRenyiEntropy_ofReal_ne (quantizerPMF m P) hα0 hα.ne']
      let q : PMF ℤ := quantizerPMF m P
      have hcell0 : {x : ℝ | ⌊(m : ℝ) * x⌋ = 0} = Set.Ico 0 (1 / (m : ℝ)) := by
        ext x; simp only [Set.mem_ofPred_eq, Int.floor_eq_iff, Int.cast_zero, zero_add,
          Set.mem_Ico]
        constructor <;> intro ⟨h1, h2⟩
        · exact ⟨nonneg_of_mul_nonneg_right h1 hmR,
            (lt_div_iff₀ hmR).mpr (by rw [mul_comm]; exact h2)⟩
        · exact ⟨mul_nonneg hmR.le h1, by rw [mul_comm, ← lt_div_iff₀ hmR]; exact h2⟩
      have hq0_eq : q 0 = ENNReal.ofReal (((1 / (m : ℝ)) ^ r) / 2) := by
        change P {x : ℝ | ⌊(m : ℝ) * x⌋ = 0} = _
        rw [hcell0, withDensity_apply _ measurableSet_Ico, setLIntegral_congr Ioo_ae_eq_Ico.symm]
        have hcongr_oo : ∫⁻ x in Set.Ioo 0 (1 / (m : ℝ)), ENNReal.ofReal (dens x) ∂volume =
            ∫⁻ x in Set.Ioo 0 (1 / (m : ℝ)), ENNReal.ofReal ((r / 2) * x ^ (r - 1)) ∂volume :=
          setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
            simp only [dens, abs_of_pos hx.1, hx.1, hx.2.trans_le h1m_le1, and_self, ↓reduceIte]
        rw [hcongr_oo, ← ofReal_integral_eq_lintegral_ofReal
            (hIoo_int.mono_set (Set.Ioo_subset_Ioo_right h1m_le1))
            ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx ↦
              mul_nonneg (by positivity) (Real.rpow_nonneg hx.1.le _))),
          hIoo_rpow _ (one_div_pos.mpr hmR) h1m_le1]
      have hS_ge : (q 0) ^ α ≤ ∑' k : ℤ, (q k) ^ α := le_tsum (fun k ↦ (q k) ^ α) 0
      have hS_le1 : ∑' k : ℤ, (q k) ^ α ≤ 1 := q.tsum_coe ▸ tsum_le_tsum fun k ↦ by
        simpa using ENNReal.rpow_le_rpow_of_exponent_ge (q.coe_le_one k) hα.le
      have hS_pos : 0 < ∑' k : ℤ, (q k) ^ α :=
        (ENNReal.rpow_pos (hq0_eq ▸ ENNReal.ofReal_pos.mpr (by positivity))
          (q.apply_ne_top 0)).trans_le hS_ge
      have hS_ne_top : (∑' k : ℤ, (q k) ^ α) ≠ ∞ := (hS_le1.trans_lt ENNReal.one_lt_top).ne
      have hneg : ((1 - α)⁻¹ : ℝ) < 0 := inv_lt_zero.mpr (sub_neg.mpr hα)
      have hlog_ge := ENNReal.log_monotone hS_ge
      rw [hq0_eq, ENNReal.ofReal_rpow_of_pos (by positivity),
        ENNReal.log_ofReal_of_pos (by positivity),
        ENNReal.log_pos_real hS_pos.ne' hS_ne_top] at hlog_ge
      have hmul_le := (EReal.coe_mul_le_coe_mul_iff_of_neg hneg).mpr hlog_ge
      rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hmul_le
      have hrhs_real : (1 - α)⁻¹ * Real.log ((((1 / (m : ℝ)) ^ r / 2) ^ α)) =
          (α - 1)⁻¹ * (α * Real.log 2) + (1 / 2 : ℝ) * Real.log (m : ℝ) := by
        rw [Real.log_rpow (by positivity), Real.log_div (by positivity) (by norm_num),
          Real.log_rpow (one_div_pos.mpr hmR), one_div, Real.log_inv]
        have hr_eq : α * r = (α - 1) / 2 := by dsimp only [r]; field_simp [hα0.ne']
        have h1α : 1 - α ≠ 0 := (sub_neg.mpr hα).ne
        have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
        have step1 : (1 - α)⁻¹ * (α * (r * -Real.log (m : ℝ) - Real.log 2)) =
            (α - 1)⁻¹ * (α * r * Real.log (m : ℝ) + α * Real.log 2) := by
          field_simp [h1α, hα1]; ring
        rw [step1, hr_eq]; field_simp [hα1]; ring
      have hcoe_le : (((((1 - α)⁻¹ : ℝ) : EReal) * ENNReal.log (∑' k : ℤ, (q k) ^ α)).toENNReal :
            EReal) ≤
          ((((α - 1)⁻¹ * (α * Real.log 2) + (1 / 2 : ℝ) * Real.log (m : ℝ)) : ℝ) : EReal) := by
        rw [ENNReal.log_pos_real hS_pos.ne' hS_ne_top, ← EReal.coe_mul, EReal.real_coe_toENNReal,
          EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg_of_nonpos_of_nonpos hneg.le
            (Real.log_nonpos ENNReal.toReal_nonneg
              (ENNReal.toReal_mono ENNReal.one_ne_top hS_le1)))]
        exact EReal.coe_le_coe_iff.mpr (hmul_le.trans_eq hrhs_real)
      refine ((EReal.div_coe_le_div_coe_iff hlogm).mpr hcoe_le).trans_eq ?_
      rw [← EReal.coe_div]; congr 1; field_simp [hlogm.ne']
    have htend_rhs : Tendsto (fun m : ℕ ↦
        ((((α - 1)⁻¹ * (α * Real.log 2) : ℝ) / Real.log (m : ℝ) + 1 / 2 : ℝ) : EReal))
        atTop (𝓝 ((1 / 2 : ℝ) : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp (by simpa using
        (tendsto_const_nhds.div_atTop
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).add tendsto_const_nhds)
    exact (limsup_le_limsup ((eventually_ge_atTop 2).mono hm_bound)).trans htend_rhs.limsup_eq.le
  refine ⟨P, hP_prob, hP_ac, hid_int, hint_zero, hfl_fin, hup_le, fun h1 ↦ ?_⟩
  have h1_le : ((1 : ℝ) : EReal) ≤ ((1 / 2 : ℝ) : EReal) := h1.upperRenyiInfoDim_eq ▸ hup_le
  rw [EReal.coe_le_coe_iff] at h1_le; norm_num at h1_le

private lemma quantizerPMF_mixture (m : ℕ) (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℤ) :
    let _ : IsProbabilityMeasure (ENNReal.ofReal (1 - ρ) • P₁ + ENNReal.ofReal ρ • P₂) :=
      isProbabilityMeasure_mixture hρ0 hρ1
    quantizerPMF m (ENNReal.ofReal (1 - ρ) • P₁ + ENNReal.ofReal ρ • P₂) k =
      ENNReal.ofReal (1 - ρ) * quantizerPMF m P₁ k +
        ENNReal.ofReal ρ * quantizerPMF m P₂ k := by
  simp [quantizerPMF_apply, add_apply, smul_apply, smul_eq_mul]

private lemma quantizer_entropy_lt_top_of_hasRenyiInfoDim (P : Measure ℝ) [IsProbabilityMeasure P]
    {α d : ℝ} (hα0 : 0 < α) (hd : HasRenyiInfoDim α P d) {m : ℕ} (hm : 0 < m) :
    renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P < ∞ := by
  have hfl := renyiEntropyRV_floor_lt_top_of_lowerRenyiInfoDim_lt_top P hα0
    (hd.lowerRenyiInfoDim_eq ▸ EReal.coe_lt_top d)
  rw [floor_real_renyiEntropyRV_eq] at hfl
  exact (renyiEntropyRV_uniformQuantizer_le_floor_add_log hm hα0 P).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hfl, ENNReal.ofReal_lt_top⟩)

private lemma tendsto_quantizer_toReal_of_hasRenyiInfoDim (P : Measure ℝ) [IsProbabilityMeasure P]
    {α d : ℝ} (hα0 : 0 < α) (hd : HasRenyiInfoDim α P d) :
    Tendsto (fun m : ℕ ↦
        (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P).toReal / Real.log (m : ℝ))
      atTop (𝓝 d) := by
  have ht := (hasRenyiInfoDim_iff_tendsto_uniformQuantizer P hα0).mp hd
  refine tendsto_real_of_ereal (ht.congr' ((eventually_ge_atTop 2).mono fun m hm ↦ ?_))
  exact ereal_coe_ennreal_div_coe
    (quantizer_entropy_lt_top_of_hasRenyiInfoDim P hα0 hd (by omega)).ne (Real.log (m : ℝ))

private lemma hasRenyiInfoDim_of_tendsto_quantizer_toReal (P : Measure ℝ) [IsProbabilityMeasure P]
    {α d : ℝ} (hα0 : 0 < α)
    (hfin : ∀ m : ℕ, 2 ≤ m → renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P < ∞)
    (htend : Tendsto (fun m : ℕ ↦
        (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P).toReal / Real.log (m : ℝ))
      atTop (𝓝 d)) :
    HasRenyiInfoDim α P d := by
  rw [hasRenyiInfoDim_iff_tendsto_uniformQuantizer P hα0]
  refine (continuous_coe_real_ereal.continuousAt.tendsto.comp htend).congr'
    ((eventually_ge_atTop 2).mono fun m hm ↦ ?_)
  exact (ereal_coe_ennreal_div_coe (hfin m hm).ne (Real.log (m : ℝ))).symm

private lemma quantizer_sum_rpow_ne_top_of_lt_one (P : Measure ℝ) [IsProbabilityMeasure P]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hm : 0 < m)
    (hlt : renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P < ∞) :
    ∑' k : ℤ, quantizerPMF m P k ^ α ≠ ∞ := by
  intro htop
  rw [renyiEntropyRV_uniformQuantizer_eq_pmf hm, pmfRenyiEntropy_ofReal_ne _ hα0 hα1.ne,
    htop, ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr (sub_pos.mpr hα1)),
    EReal.toENNReal_top] at hlt
  exact lt_irrefl ∞ hlt

private lemma pmfRenyiEntropy_ofReal_toReal (q : PMF ℤ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hS_top : ∑' k : ℤ, q k ^ α ≠ ∞) :
    (pmfRenyiEntropy (ENNReal.ofReal α) q).toReal =
      (1 - α)⁻¹ * Real.log (∑' k : ℤ, q k ^ α).toReal := by
  have hS_pos := renyiEntropy_sum_pos q α
  have hnn : 0 ≤ (1 - α)⁻¹ * Real.log (∑' k : ℤ, q k ^ α).toReal := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have h1 : 1 ≤ ∑' k : ℤ, q k ^ α := q.tsum_coe ▸ tsum_le_tsum fun k ↦ by
        simpa using ENNReal.rpow_le_rpow_of_exponent_ge (q.coe_le_one k) hlt.le
      exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))
        (Real.log_nonneg (by simpa using ENNReal.toReal_mono hS_top h1))
    · have h1 : ∑' k : ℤ, q k ^ α ≤ 1 := q.tsum_coe ▸ tsum_le_tsum fun k ↦ by
        simpa using ENNReal.rpow_le_rpow_of_exponent_ge (q.coe_le_one k) hgt.le
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hgt.le))
        (Real.log_nonpos ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top h1))
  rw [pmfRenyiEntropy_ofReal_ne q hα0 hα1, ENNReal.log_pos_real hS_pos.ne' hS_top,
    ← EReal.coe_mul, EReal.real_coe_toENNReal, ENNReal.toReal_ofReal hnn]

private lemma quantizer_mixture_rpow_lower (m : ℕ) (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {α ρ : ℝ} (hα0 : 0 < α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    let _ : IsProbabilityMeasure (ENNReal.ofReal (1 - ρ) • P₁ + ENNReal.ofReal ρ • P₂) :=
      isProbabilityMeasure_mixture hρ0 hρ1
    let P := ENNReal.ofReal (1 - ρ) • P₁ + ENNReal.ofReal ρ • P₂
    ENNReal.ofReal (1 - ρ) ^ α * ∑' k : ℤ, quantizerPMF m P₁ k ^ α ≤
        ∑' k : ℤ, quantizerPMF m P k ^ α ∧
      ENNReal.ofReal ρ ^ α * ∑' k : ℤ, quantizerPMF m P₂ k ^ α ≤
        ∑' k : ℤ, quantizerPMF m P k ^ α := by
  refine ⟨?_, ?_⟩
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hα0.le, quantizerPMF_mixture m P₁ P₂ hρ0 hρ1]
    exact ENNReal.rpow_le_rpow le_self_add hα0.le
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hα0.le, quantizerPMF_mixture m P₁ P₂ hρ0 hρ1]
    exact ENNReal.rpow_le_rpow le_add_self hα0.le

private lemma max_div_eq_of_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (div_le_div_of_nonneg_right hab hc)]
  · rw [max_eq_left hba, max_eq_left (div_le_div_of_nonneg_right hba hc)]

private lemma min_div_eq_of_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, min_eq_left (div_le_div_of_nonneg_right hab hc)]
  · rw [min_eq_right hba, min_eq_right (div_le_div_of_nonneg_right hba hc)]

private lemma tendsto_div_log_of_sandwich {f g : ℕ → ℝ} {l c_lo c_hi : ℝ}
    (hf : Tendsto (fun m : ℕ ↦ f m / Real.log (m : ℝ)) atTop (𝓝 l))
    (hbounds : ∀ m : ℕ, 0 < m → f m + c_lo ≤ g m ∧ g m ≤ f m + c_hi) :
    Tendsto (fun m : ℕ ↦ g m / Real.log (m : ℝ)) atTop (𝓝 l) := by
  have hlo : ∀ᶠ m : ℕ in atTop,
      f m / Real.log (m : ℝ) + c_lo / Real.log (m : ℝ) ≤ g m / Real.log (m : ℝ) :=
    (eventually_ge_atTop 2).mono fun m hm ↦ by
      have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
      rw [← add_div]; exact div_le_div_of_nonneg_right (hbounds m (by omega)).1 hlogm.le
  have hhi : ∀ᶠ m : ℕ in atTop,
      g m / Real.log (m : ℝ) ≤ f m / Real.log (m : ℝ) + c_hi / Real.log (m : ℝ) :=
    (eventually_ge_atTop 2).mono fun m hm ↦ by
      have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
      rw [← add_div]; exact div_le_div_of_nonneg_right (hbounds m (by omega)).2 hlogm.le
  have ht_lo := hf.add ((tendsto_const_nhds (x := c_lo)).div_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have ht_hi := hf.add ((tendsto_const_nhds (x := c_hi)).div_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  simpa using tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_hi hlo hhi

/-- **Proposition 10, Bullet 3 (`0 < α < 1`)**: for any two
Borel probability measures `P₁` and `P₂` with finite Rényi information dimensions `d₁` and `d₂`
of order `α ∈ (0, 1)`, and any mixing weight `ρ ∈ (0, 1)`, the mixture
`(1 - ρ) P₁ + ρ P₂` has Rényi information dimension `max d₁ d₂`. -/
theorem hasRenyiInfoDim_mixture_of_lt_one (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {α ρ d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hd₁ : HasRenyiInfoDim α P₁ d₁) (hd₂ : HasRenyiInfoDim α P₂ d₂) :
    HasRenyiInfoDim α (ENNReal.ofReal (1 - ρ) • P₁ + ENNReal.ofReal ρ • P₂) (max d₁ d₂) := by
  let P : Measure ℝ := ENNReal.ofReal (1 - ρ) • P₁ + ENNReal.ofReal ρ • P₂
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_mixture hρ0.le hρ1.le
  let c_lo : ℝ := min ((1 - α)⁻¹ * (α * Real.log (1 - ρ))) ((1 - α)⁻¹ * (α * Real.log ρ))
  let c_hi : ℝ := (1 - α)⁻¹ * Real.log 2
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hsum_le : ∀ m : ℕ, 0 < m →
      ∑' k : ℤ, quantizerPMF m P k ^ α ≤
        (∑' k : ℤ, quantizerPMF m P₁ k ^ α) + ∑' k : ℤ, quantizerPMF m P₂ k ^ α := fun m _ ↦ by
    rw [← tsum_add]; refine tsum_le_tsum fun k ↦ ?_
    rw [quantizerPMF_mixture m P₁ P₂ hρ0.le hρ1.le]
    refine (ENNReal.rpow_add_le_add_rpow _ _ hα0.le hα1.le).trans (add_le_add ?_ ?_)
    · exact (ENNReal.rpow_le_rpow (mul_le_of_le_one_left zero_le
        (ENNReal.ofReal_le_one.mpr (by linarith))) hα0.le)
    · exact (ENNReal.rpow_le_rpow (mul_le_of_le_one_left zero_le
        (ENNReal.ofReal_le_one.mpr hρ1.le)) hα0.le)
  have hS_ne_top : ∀ m : ℕ, 0 < m → ∑' k : ℤ, quantizerPMF m P k ^ α ≠ ∞ := fun m hm ↦
    ((hsum_le m hm).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(quantizer_sum_rpow_ne_top_of_lt_one P₁ hα0 hα1 hm
        (quantizer_entropy_lt_top_of_hasRenyiInfoDim P₁ hα0 hd₁ hm)).lt_top,
       (quantizer_sum_rpow_ne_top_of_lt_one P₂ hα0 hα1 hm
        (quantizer_entropy_lt_top_of_hasRenyiInfoDim P₂ hα0 hd₂ hm)).lt_top⟩)).ne
  have hfin : ∀ m : ℕ, 2 ≤ m → renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P < ∞ :=
    fun m hm ↦ by
      rw [renyiEntropyRV_uniformQuantizer_eq_pmf (by omega), pmfRenyiEntropy_ofReal_ne _ hα0 hα1.ne,
        ENNReal.log_pos_real (renyiEntropy_sum_pos _ α).ne' (hS_ne_top m (by omega)),
        ← EReal.coe_mul, EReal.real_coe_toENNReal]
      exact ENNReal.ofReal_lt_top
  have hbounds : ∀ m : ℕ, 0 < m →
      max (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P₁).toReal
          (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P₂).toReal + c_lo ≤
        (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P).toReal ∧
      (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P).toReal ≤
        max (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P₁).toReal
          (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P₂).toReal + c_hi :=
    fun m hm ↦ by
    have hS1 := quantizer_sum_rpow_ne_top_of_lt_one P₁ hα0 hα1 hm
      (quantizer_entropy_lt_top_of_hasRenyiInfoDim P₁ hα0 hd₁ hm)
    have hS2 := quantizer_sum_rpow_ne_top_of_lt_one P₂ hα0 hα1 hm
      (quantizer_entropy_lt_top_of_hasRenyiInfoDim P₂ hα0 hd₂ hm)
    have hSm := hS_ne_top m hm
    have hS1_pos : 0 < (∑' k : ℤ, quantizerPMF m P₁ k ^ α).toReal :=
      ENNReal.toReal_pos (renyiEntropy_sum_pos _ α).ne' hS1
    have hS2_pos : 0 < (∑' k : ℤ, quantizerPMF m P₂ k ^ α).toReal :=
      ENNReal.toReal_pos (renyiEntropy_sum_pos _ α).ne' hS2
    have hSm_pos : 0 < (∑' k : ℤ, quantizerPMF m P k ^ α).toReal :=
      ENNReal.toReal_pos (renyiEntropy_sum_pos _ α).ne' hSm
    have hlow := quantizer_mixture_rpow_lower m P₁ P₂ hα0 hρ0.le hρ1.le
    have hlog_step : ∀ {r : ℝ} {q' : PMF ℤ}, 0 < r → (∑' k : ℤ, q' k ^ α ≠ ∞) →
        0 < (∑' k : ℤ, q' k ^ α).toReal →
        ENNReal.ofReal r ^ α * (∑' k : ℤ, q' k ^ α) ≤ ∑' k : ℤ, quantizerPMF m P k ^ α →
        (1 - α)⁻¹ * (α * Real.log r) + (pmfRenyiEntropy (ENNReal.ofReal α) q').toReal ≤
          (pmfRenyiEntropy (ENNReal.ofReal α) (quantizerPMF m P)).toReal :=
      fun {r q'} hr0 hq'_ne hq'_pos hle ↦ by
        rw [pmfRenyiEntropy_ofReal_toReal q' hα0 hα1.ne hq'_ne,
          pmfRenyiEntropy_ofReal_toReal _ hα0 hα1.ne hSm]
        have htr : r ^ α * (∑' k : ℤ, q' k ^ α).toReal ≤
            (∑' k : ℤ, quantizerPMF m P k ^ α).toReal := by
          have h := ENNReal.toReal_mono hSm hle
          rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hr0.le] at h
        have hlg := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hr0 α) hq'_pos) htr
        rw [Real.log_mul (Real.rpow_pos_of_pos hr0 α).ne' hq'_pos.ne', Real.log_rpow hr0] at hlg
        linarith [mul_le_mul_of_nonneg_left hlg (inv_nonneg.mpr (sub_pos.mpr hα1).le)]
    have hb1 := hlog_step h1ρ hS1 hS1_pos hlow.1
    have hb2 := hlog_step hρ0 hS2 hS2_pos hlow.2
    rw [renyiEntropyRV_uniformQuantizer_eq_pmf hm, renyiEntropyRV_uniformQuantizer_eq_pmf hm,
      renyiEntropyRV_uniformQuantizer_eq_pmf hm]
    refine ⟨add_le_of_le_sub_right (max_le (le_sub_iff_add_le.mpr (by
        linarith [min_le_left ((1 - α)⁻¹ * (α * Real.log (1 - ρ))) ((1 - α)⁻¹ * (α * Real.log ρ)),
          hb1])) (le_sub_iff_add_le.mpr (by
        linarith [min_le_right ((1 - α)⁻¹ * (α * Real.log (1 - ρ)))
          ((1 - α)⁻¹ * (α * Real.log ρ)), hb2]))), ?_⟩
    have htoR : (∑' k : ℤ, quantizerPMF m P k ^ α).toReal ≤
        2 * max (∑' k : ℤ, quantizerPMF m P₁ k ^ α).toReal
          (∑' k : ℤ, quantizerPMF m P₂ k ^ α).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hS1.lt_top, hS2.lt_top⟩).ne
        (hsum_le m hm)
      rw [ENNReal.toReal_add hS1 hS2] at h
      linarith [le_max_left (∑' k : ℤ, quantizerPMF m P₁ k ^ α).toReal
        (∑' k : ℤ, quantizerPMF m P₂ k ^ α).toReal,
        le_max_right (∑' k : ℤ, quantizerPMF m P₁ k ^ α).toReal
        (∑' k : ℤ, quantizerPMF m P₂ k ^ α).toReal]
    have hlg := Real.log_le_log hSm_pos htoR
    rw [Real.log_mul two_ne_zero (lt_max_of_lt_left hS1_pos).ne'] at hlg
    have hmul := mul_le_mul_of_nonneg_left hlg (inv_nonneg.mpr (sub_pos.mpr hα1).le)
    rw [mul_add, ← pmfRenyiEntropy_ofReal_toReal _ hα0 hα1.ne hSm] at hmul
    have hmax_log : (1 - α)⁻¹ * Real.log (max (∑' k : ℤ, quantizerPMF m P₁ k ^ α).toReal
          (∑' k : ℤ, quantizerPMF m P₂ k ^ α).toReal) =
        max (pmfRenyiEntropy (ENNReal.ofReal α) (quantizerPMF m P₁)).toReal
          (pmfRenyiEntropy (ENNReal.ofReal α) (quantizerPMF m P₂)).toReal := by
      rcases le_total (∑' k : ℤ, quantizerPMF m P₁ k ^ α).toReal
          (∑' k : ℤ, quantizerPMF m P₂ k ^ α).toReal with h12 | h21
      · rw [max_eq_right h12, pmfRenyiEntropy_ofReal_toReal _ hα0 hα1.ne hS1,
          pmfRenyiEntropy_ofReal_toReal _ hα0 hα1.ne hS2, max_eq_right
          (mul_le_mul_of_nonneg_left (Real.log_le_log hS1_pos h12)
            (inv_nonneg.mpr (sub_pos.mpr hα1).le))]
      · rw [max_eq_left h21, pmfRenyiEntropy_ofReal_toReal _ hα0 hα1.ne hS1,
          pmfRenyiEntropy_ofReal_toReal _ hα0 hα1.ne hS2, max_eq_left
          (mul_le_mul_of_nonneg_left (Real.log_le_log hS2_pos h21)
            (inv_nonneg.mpr (sub_pos.mpr hα1).le))]
    rw [hmax_log] at hmul; linarith
  have h1 := tendsto_quantizer_toReal_of_hasRenyiInfoDim P₁ hα0 hd₁
  have h2 := tendsto_quantizer_toReal_of_hasRenyiInfoDim P₂ hα0 hd₂
  refine hasRenyiInfoDim_of_tendsto_quantizer_toReal P hα0 hfin
    (tendsto_div_log_of_sandwich ((h1.max h2).congr' ((eventually_ge_atTop 2).mono fun m hm ↦
      (max_div_eq_of_nonneg (Real.log_pos (by exact_mod_cast hm)).le).symm)) hbounds)

/-- **Proposition 10, Bullet 3 (`1 < α`)**: for any two Borel
probability measures `P₁` and `P₂` with finite Rényi information dimensions `d₁` and `d₂` of
order `α > 1`, and any mixing weight `ρ ∈ (0, 1)`, the mixture `(1 - ρ) P₁ + ρ P₂` has Rényi
information dimension `min d₁ d₂`. -/
theorem hasRenyiInfoDim_mixture_of_one_lt (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {α ρ d₁ d₂ : ℝ} (hα : 1 < α) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hd₁ : HasRenyiInfoDim α P₁ d₁) (hd₂ : HasRenyiInfoDim α P₂ d₂) :
    HasRenyiInfoDim α (ENNReal.ofReal (1 - ρ) • P₁ + ENNReal.ofReal ρ • P₂) (min d₁ d₂) := by
  let P : Measure ℝ := ENNReal.ofReal (1 - ρ) • P₁ + ENNReal.ofReal ρ • P₂
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_mixture hρ0.le hρ1.le
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  let c_hi : ℝ := max ((1 - α)⁻¹ * (α * Real.log (1 - ρ))) ((1 - α)⁻¹ * (α * Real.log ρ))
  let c_lo : ℝ := (1 - α)⁻¹ * ((α + 1) * Real.log 2)
  have hS_le1 : ∀ (R : Measure ℝ) [IsProbabilityMeasure R] (m : ℕ),
      ∑' k : ℤ, quantizerPMF m R k ^ α ≤ 1 := fun R _ m ↦
    (quantizerPMF m R).tsum_coe ▸ tsum_le_tsum fun k ↦ by
      simpa using ENNReal.rpow_le_rpow_of_exponent_ge ((quantizerPMF m R).coe_le_one k) hα.le
  have hfin : ∀ m : ℕ, 2 ≤ m → renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P < ∞ :=
    fun _ _ ↦ renyiEntropyRV_lt_top_of_one_lt (ENNReal.one_lt_ofReal.mpr hα) _ P
  have hbounds : ∀ m : ℕ, 0 < m →
      min (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P₁).toReal
          (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P₂).toReal + c_lo ≤
        (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P).toReal ∧
      (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P).toReal ≤
        min (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P₁).toReal
          (renyiEntropyRV (ENNReal.ofReal α) (uniformQuantizer m) P₂).toReal + c_hi :=
    fun m hm ↦ by
    have hS1_ne := ((hS_le1 P₁ m).trans_lt ENNReal.one_lt_top).ne
    have hS2_ne := ((hS_le1 P₂ m).trans_lt ENNReal.one_lt_top).ne
    have hSm_ne := ((hS_le1 P m).trans_lt ENNReal.one_lt_top).ne
    have hS1_pos : 0 < (∑' k : ℤ, quantizerPMF m P₁ k ^ α).toReal :=
      ENNReal.toReal_pos (renyiEntropy_sum_pos _ α).ne' hS1_ne
    have hS2_pos : 0 < (∑' k : ℤ, quantizerPMF m P₂ k ^ α).toReal :=
      ENNReal.toReal_pos (renyiEntropy_sum_pos _ α).ne' hS2_ne
    have hSm_pos : 0 < (∑' k : ℤ, quantizerPMF m P k ^ α).toReal :=
      ENNReal.toReal_pos (renyiEntropy_sum_pos _ α).ne' hSm_ne
    have hneg : (1 - α)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hα)
    have hq_le : ∑' k : ℤ, quantizerPMF m P k ^ α ≤
        (2 : ℝ≥0∞) ^ α * ((∑' k : ℤ, quantizerPMF m P₁ k ^ α) +
          ∑' k : ℤ, quantizerPMF m P₂ k ^ α) := by
      rw [← tsum_add, ← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k ↦ ?_
      rw [quantizerPMF_mixture m P₁ P₂ hρ0.le hρ1.le]
      have hsum_le : ENNReal.ofReal (1 - ρ) * quantizerPMF m P₁ k +
            ENNReal.ofReal ρ * quantizerPMF m P₂ k ≤
          2 * max (quantizerPMF m P₁ k) (quantizerPMF m P₂ k) := by
        have h1' : ENNReal.ofReal (1 - ρ) * quantizerPMF m P₁ k ≤
            max (quantizerPMF m P₁ k) (quantizerPMF m P₂ k) :=
          (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr
            (by linarith))).trans (le_max_left _ _)
        have h2' : ENNReal.ofReal ρ * quantizerPMF m P₂ k ≤
            max (quantizerPMF m P₁ k) (quantizerPMF m P₂ k) :=
          (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr hρ1.le)).trans
            (le_max_right _ _)
        exact (add_le_add h1' h2').trans_eq (two_mul _).symm
      refine ((ENNReal.rpow_le_rpow hsum_le hα0.le).trans_eq
        (ENNReal.mul_rpow_of_nonneg _ _ hα0.le)).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
      rcases le_total (quantizerPMF m P₁ k) (quantizerPMF m P₂ k) with h12 | h21
      · rw [max_eq_right h12]; exact le_add_self
      · rw [max_eq_left h21]; exact le_self_add
    have htoR : (∑' k : ℤ, quantizerPMF m P k ^ α).toReal ≤
        2 ^ (α + 1) * max (∑' k : ℤ, quantizerPMF m P₁ k ^ α).toReal
          (∑' k : ℤ, quantizerPMF m P₂ k ^ α).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hα0.le
        (by norm_num)) (ENNReal.add_ne_top.mpr ⟨hS1_ne, hS2_ne⟩)) hq_le
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat,
        ENNReal.toReal_add hS1_ne hS2_ne] at h
      have h2m : (∑' k : ℤ, quantizerPMF m P₁ k ^ α).toReal +
          (∑' k : ℤ, quantizerPMF m P₂ k ^ α).toReal ≤
          2 * max (∑' k : ℤ, quantizerPMF m P₁ k ^ α).toReal
            (∑' k : ℤ, quantizerPMF m P₂ k ^ α).toReal := by
        linarith [le_max_left (∑' k : ℤ, quantizerPMF m P₁ k ^ α).toReal
          (∑' k : ℤ, quantizerPMF m P₂ k ^ α).toReal,
          le_max_right (∑' k : ℤ, quantizerPMF m P₁ k ^ α).toReal
          (∑' k : ℤ, quantizerPMF m P₂ k ^ α).toReal]
      calc (∑' k : ℤ, quantizerPMF m P k ^ α).toReal
          ≤ (2 : ℝ) ^ α * (2 * max (∑' k : ℤ, quantizerPMF m P₁ k ^ α).toReal
              (∑' k : ℤ, quantizerPMF m P₂ k ^ α).toReal) :=
            h.trans (mul_le_mul_of_nonneg_left h2m (by positivity))
        _ = 2 ^ (α + 1) * max (∑' k : ℤ, quantizerPMF m P₁ k ^ α).toReal
              (∑' k : ℤ, quantizerPMF m P₂ k ^ α).toReal := by
            rw [Real.rpow_add two_pos, Real.rpow_one]; ring
    have hlg := Real.log_le_log hSm_pos htoR
    rw [Real.log_mul (Real.rpow_pos_of_pos two_pos _).ne' (lt_max_of_lt_left hS1_pos).ne',
      Real.log_rpow two_pos] at hlg
    have hmul := mul_le_mul_of_nonpos_left hlg hneg.le
    rw [mul_add, ← pmfRenyiEntropy_ofReal_toReal _ hα0 hα.ne' hSm_ne] at hmul
    have hmin_log : (1 - α)⁻¹ * Real.log (max (∑' k : ℤ, quantizerPMF m P₁ k ^ α).toReal
          (∑' k : ℤ, quantizerPMF m P₂ k ^ α).toReal) =
        min (pmfRenyiEntropy (ENNReal.ofReal α) (quantizerPMF m P₁)).toReal
          (pmfRenyiEntropy (ENNReal.ofReal α) (quantizerPMF m P₂)).toReal := by
      rcases le_total (∑' k : ℤ, quantizerPMF m P₁ k ^ α).toReal
          (∑' k : ℤ, quantizerPMF m P₂ k ^ α).toReal with h12 | h21
      · rw [max_eq_right h12, pmfRenyiEntropy_ofReal_toReal _ hα0 hα.ne' hS1_ne,
          pmfRenyiEntropy_ofReal_toReal _ hα0 hα.ne' hS2_ne, min_eq_right
          (mul_le_mul_of_nonpos_left (Real.log_le_log hS1_pos h12) hneg.le)]
      · rw [max_eq_left h21, pmfRenyiEntropy_ofReal_toReal _ hα0 hα.ne' hS1_ne,
          pmfRenyiEntropy_ofReal_toReal _ hα0 hα.ne' hS2_ne, min_eq_left
          (mul_le_mul_of_nonpos_left (Real.log_le_log hS2_pos h21) hneg.le)]
    rw [hmin_log] at hmul
    have hlow := quantizer_mixture_rpow_lower m P₁ P₂ hα0 hρ0.le hρ1.le
    have hlog_step : ∀ {r : ℝ} {q' : PMF ℤ}, 0 < r → (∑' k : ℤ, q' k ^ α ≠ ∞) →
        0 < (∑' k : ℤ, q' k ^ α).toReal →
        ENNReal.ofReal r ^ α * (∑' k : ℤ, q' k ^ α) ≤ ∑' k : ℤ, quantizerPMF m P k ^ α →
        (pmfRenyiEntropy (ENNReal.ofReal α) (quantizerPMF m P)).toReal ≤
          (pmfRenyiEntropy (ENNReal.ofReal α) q').toReal + (1 - α)⁻¹ * (α * Real.log r) :=
      fun {r q'} hr0 hq'_ne hq'_pos hle ↦ by
        rw [pmfRenyiEntropy_ofReal_toReal q' hα0 hα.ne' hq'_ne,
          pmfRenyiEntropy_ofReal_toReal _ hα0 hα.ne' hSm_ne]
        have htr : r ^ α * (∑' k : ℤ, q' k ^ α).toReal ≤
            (∑' k : ℤ, quantizerPMF m P k ^ α).toReal := by
          have h := ENNReal.toReal_mono hSm_ne hle
          rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hr0.le] at h
        have hlg' := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hr0 α) hq'_pos) htr
        rw [Real.log_mul (Real.rpow_pos_of_pos hr0 α).ne' hq'_pos.ne', Real.log_rpow hr0] at hlg'
        linarith [mul_le_mul_of_nonpos_left hlg' hneg.le]
    have hb1 := hlog_step h1ρ hS1_ne hS1_pos hlow.1
    have hb2 := hlog_step hρ0 hS2_ne hS2_pos hlow.2
    rw [renyiEntropyRV_uniformQuantizer_eq_pmf hm, renyiEntropyRV_uniformQuantizer_eq_pmf hm,
      renyiEntropyRV_uniformQuantizer_eq_pmf hm]
    refine ⟨by linarith, sub_le_iff_le_add.mp (le_min
      (sub_le_iff_le_add.mpr (hb1.trans (add_le_add le_rfl (le_max_left _ _))))
      (sub_le_iff_le_add.mpr (hb2.trans (add_le_add le_rfl (le_max_right _ _)))))⟩
  have h1 := tendsto_quantizer_toReal_of_hasRenyiInfoDim P₁ hα0 hd₁
  have h2 := tendsto_quantizer_toReal_of_hasRenyiInfoDim P₂ hα0 hd₂
  refine hasRenyiInfoDim_of_tendsto_quantizer_toReal P hα0 hfin
    (tendsto_div_log_of_sandwich ((h1.min h2).congr' ((eventually_ge_atTop 2).mono fun m hm ↦
      (min_div_eq_of_nonneg (Real.log_pos (by exact_mod_cast hm)).le).symm)) hbounds)

/-- **Proposition 10, Bullet 3 (`α = 1`, general mixture)**:
for any two Borel probability measures `P₁` and `P₂` with finite Shannon information dimensions `d₁`
and `d₂` (`HasRenyiInfoDim 1 P₁ d₁`, `HasRenyiInfoDim 1 P₂ d₂`), and any mixing weight `ρ ∈ (0, 1)`,
the mixture `(1 - ρ) P₁ + ρ P₂` has Shannon information dimension `(1 - ρ) * d₁ + ρ * d₂`. -/
theorem hasRenyiInfoDim_one_mixture (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {ρ d₁ d₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hd₁ : HasRenyiInfoDim 1 P₁ d₁) (hd₂ : HasRenyiInfoDim 1 P₂ d₂) :
    HasRenyiInfoDim 1 (ENNReal.ofReal (1 - ρ) • P₁ + ENNReal.ofReal ρ • P₂)
      ((1 - ρ) * d₁ + ρ * d₂) := by
  let P : Measure ℝ := ENNReal.ofReal (1 - ρ) • P₁ + ENNReal.ofReal ρ • P₂
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_mixture hρ0.le hρ1.le
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  let hbin : ℝ := (1 - ρ) * (-Real.log (1 - ρ)) + ρ * (-Real.log ρ)
  have hbin_nn : 0 ≤ hbin := add_nonneg
    (mul_nonneg h1ρ.le (neg_nonneg.mpr (Real.log_nonpos h1ρ.le (by linarith))))
    (mul_nonneg hρ0.le (neg_nonneg.mpr (Real.log_nonpos hρ0.le hρ1.le)))
  have hbounds : ∀ m : ℕ, 0 < m →
      ENNReal.ofReal (1 - ρ) * renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P₁ +
        ENNReal.ofReal ρ * renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P₂ ≤
      renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P ∧
      renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P ≤
      ENNReal.ofReal (1 - ρ) * renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P₁ +
        ENNReal.ofReal ρ * renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P₂ +
        ENNReal.ofReal hbin := fun m hm ↦ by
    rw [renyiEntropyRV_uniformQuantizer_eq_pmf hm, renyiEntropyRV_uniformQuantizer_eq_pmf hm,
      renyiEntropyRV_uniformQuantizer_eq_pmf hm, ENNReal.ofReal_one, pmfRenyiEntropy_one,
      pmfRenyiEntropy_one, pmfRenyiEntropy_one, pmfShannonEntropy_def, pmfShannonEntropy_def,
      pmfShannonEntropy_def]
    let q := quantizerPMF m P; let q₁ := quantizerPMF m P₁; let q₂ := quantizerPMF m P₂
    have hq_real : ∀ k : ℤ, (q k).toReal = (1 - ρ) * (q₁ k).toReal + ρ * (q₂ k).toReal :=
      fun k ↦ by
        have hk := quantizerPMF_mixture m P₁ P₂ hρ0.le hρ1.le k
        change q k = ENNReal.ofReal (1 - ρ) * q₁ k + ENNReal.ofReal ρ * q₂ k at hk
        rw [hk, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (q₁.apply_ne_top k))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (q₂.apply_ne_top k)),
          ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal h1ρ.le, ENNReal.toReal_ofReal hρ0.le]
    have hnn1 : ∀ k : ℤ, 0 ≤ -(q₁ k).toReal * Real.log (q₁ k).toReal := fun k ↦
      Real.negMulLog_nonneg ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top (q₁.coe_le_one k))
    have hnn2 : ∀ k : ℤ, 0 ≤ -(q₂ k).toReal * Real.log (q₂ k).toReal := fun k ↦
      Real.negMulLog_nonneg ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top (q₂.coe_le_one k))
    constructor
    · rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
      refine tsum_le_tsum fun k ↦ ?_
      have hconc := Real.concaveOn_negMulLog.2
        (Set.mem_Ici.mpr (ENNReal.toReal_nonneg : 0 ≤ (q₁ k).toReal))
        (Set.mem_Ici.mpr (ENNReal.toReal_nonneg : 0 ≤ (q₂ k).toReal)) h1ρ.le hρ0.le
        (sub_add_cancel 1 ρ)
      simp only [smul_eq_mul, Real.negMulLog_def, ← hq_real k] at hconc
      rw [← ENNReal.ofReal_mul h1ρ.le, ← ENNReal.ofReal_mul hρ0.le,
        ← ENNReal.ofReal_add (mul_nonneg h1ρ.le (hnn1 k)) (mul_nonneg hρ0.le (hnn2 k))]
      exact ENNReal.ofReal_le_ofReal (hconc.trans_eq (by ring))
    · have hsum_bin : ENNReal.ofReal hbin =
          ∑' k : ℤ, (ENNReal.ofReal ((1 - ρ) * (-Real.log (1 - ρ))) * q₁ k +
            ENNReal.ofReal (ρ * (-Real.log ρ)) * q₂ k) := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, q₁.tsum_coe, q₂.tsum_coe,
          mul_one, mul_one, ENNReal.ofReal_add
          (mul_nonneg h1ρ.le (neg_nonneg.mpr (Real.log_nonpos h1ρ.le (by linarith))))
          (mul_nonneg hρ0.le (neg_nonneg.mpr (Real.log_nonpos hρ0.le hρ1.le)))]
      rw [hsum_bin, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add, ← tsum_add]
      refine tsum_le_tsum fun k ↦ ?_
      have hpart : ∀ {r u w : ℝ}, 0 < r → 0 ≤ u → r * u ≤ w →
          r * u * (-Real.log w) ≤ r * (-u * Real.log u) + r * (-Real.log r) * u :=
        fun {r u w} hr0 hu0 hru ↦ by
          rcases eq_or_lt_of_le hu0 with rfl | hu_pos
          · simp
          · have hlg := Real.log_le_log (mul_pos hr0 hu_pos) hru
            rw [Real.log_mul hr0.ne' hu_pos.ne'] at hlg
            linarith [mul_le_mul_of_nonneg_left (neg_le_neg hlg) (mul_pos hr0 hu_pos).le]
      have hpt1 := hpart (u := (q₁ k).toReal) (w := (q k).toReal) h1ρ ENNReal.toReal_nonneg
        (by rw [hq_real k]; exact le_add_of_nonneg_right (mul_nonneg hρ0.le ENNReal.toReal_nonneg))
      have hpt2 := hpart (u := (q₂ k).toReal) (w := (q k).toReal) hρ0 ENNReal.toReal_nonneg
        (by rw [hq_real k]; exact le_add_of_nonneg_left (mul_nonneg h1ρ.le ENNReal.toReal_nonneg))
      have hpt : -(q k).toReal * Real.log (q k).toReal ≤
          (1 - ρ) * (-(q₁ k).toReal * Real.log (q₁ k).toReal) +
          ρ * (-(q₂ k).toReal * Real.log (q₂ k).toReal) +
          ((1 - ρ) * (-Real.log (1 - ρ)) * (q₁ k).toReal +
          ρ * (-Real.log ρ) * (q₂ k).toReal) := by
        calc -(q k).toReal * Real.log (q k).toReal
            = (1 - ρ) * (q₁ k).toReal * (-Real.log (q k).toReal) +
              ρ * (q₂ k).toReal * (-Real.log (q k).toReal) := by rw [hq_real k]; ring
          _ ≤ _ := by linarith [hpt1, hpt2]
      have hl1 : 0 ≤ (1 - ρ) * (-Real.log (1 - ρ)) :=
        mul_nonneg h1ρ.le (neg_nonneg.mpr (Real.log_nonpos h1ρ.le (by linarith)))
      have hl2 : 0 ≤ ρ * (-Real.log ρ) :=
        mul_nonneg hρ0.le (neg_nonneg.mpr (Real.log_nonpos hρ0.le hρ1.le))
      have hr3 : ENNReal.ofReal ((1 - ρ) * (-Real.log (1 - ρ))) * q₁ k =
          ENNReal.ofReal ((1 - ρ) * (-Real.log (1 - ρ)) * (q₁ k).toReal) := by
        rw [ENNReal.ofReal_mul hl1, ENNReal.ofReal_toReal (q₁.apply_ne_top k)]
      have hr4 : ENNReal.ofReal (ρ * (-Real.log ρ)) * q₂ k =
          ENNReal.ofReal (ρ * (-Real.log ρ) * (q₂ k).toReal) := by
        rw [ENNReal.ofReal_mul hl2, ENNReal.ofReal_toReal (q₂.apply_ne_top k)]
      rw [← ENNReal.ofReal_mul h1ρ.le, ← ENNReal.ofReal_mul hρ0.le, hr3, hr4,
        ← ENNReal.ofReal_add (mul_nonneg h1ρ.le (hnn1 k)) (mul_nonneg hρ0.le (hnn2 k)),
        ← ENNReal.ofReal_add (mul_nonneg hl1 ENNReal.toReal_nonneg)
          (mul_nonneg hl2 ENNReal.toReal_nonneg),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg h1ρ.le (hnn1 k)) (mul_nonneg hρ0.le (hnn2 k)))
          (add_nonneg (mul_nonneg hl1 ENNReal.toReal_nonneg)
            (mul_nonneg hl2 ENNReal.toReal_nonneg))]
      exact ENNReal.ofReal_le_ofReal hpt
  have hfin : ∀ m : ℕ, 2 ≤ m → renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P < ∞ :=
    fun m hm ↦ (hbounds m (by omega)).2.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (quantizer_entropy_lt_top_of_hasRenyiInfoDim P₁ one_pos hd₁ (by omega)),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (quantizer_entropy_lt_top_of_hasRenyiInfoDim P₂ one_pos hd₂ (by omega))⟩,
      ENNReal.ofReal_lt_top⟩)
  have hreal_bounds : ∀ m : ℕ, 0 < m →
      ((1 - ρ) * (renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P₁).toReal +
          ρ * (renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P₂).toReal) + 0 ≤
        (renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P).toReal ∧
      (renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P).toReal ≤
        ((1 - ρ) * (renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P₁).toReal +
          ρ * (renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P₂).toReal) + hbin :=
    fun m hm ↦ by
      have h1f := quantizer_entropy_lt_top_of_hasRenyiInfoDim P₁ one_pos hd₁ hm
      have h2f := quantizer_entropy_lt_top_of_hasRenyiInfoDim P₂ one_pos hd₂ hm
      have hm1 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 - ρ)) h1f.ne
      have hm2 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := ρ)) h2f.ne
      have hPm := (hbounds m hm).2.trans_lt (ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨hm1.lt_top, hm2.lt_top⟩, ENNReal.ofReal_lt_top⟩)
      have h1_tr := ENNReal.toReal_mono hPm.ne (hbounds m hm).1
      have h2_tr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hm1, hm2⟩, ENNReal.ofReal_ne_top⟩)
        (hbounds m hm).2
      rw [ENNReal.toReal_add hm1 hm2, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal h1ρ.le, ENNReal.toReal_ofReal hρ0.le] at h1_tr
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hm1, hm2⟩) ENNReal.ofReal_ne_top,
        ENNReal.toReal_add hm1 hm2, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal h1ρ.le, ENNReal.toReal_ofReal hρ0.le,
        ENNReal.toReal_ofReal hbin_nn] at h2_tr
      exact ⟨by linarith, h2_tr⟩
  have h1 := tendsto_quantizer_toReal_of_hasRenyiInfoDim P₁ one_pos hd₁
  have h2 := tendsto_quantizer_toReal_of_hasRenyiInfoDim P₂ one_pos hd₂
  refine hasRenyiInfoDim_of_tendsto_quantizer_toReal P one_pos hfin
    (tendsto_div_log_of_sandwich (((h1.const_mul (1 - ρ)).add (h2.const_mul ρ)).congr fun m ↦ by
      ring) hreal_bounds)

/-- **Proposition 10, Bullet 3 (`α = 1`, AC-discrete mixture)**: if `P_C ≪ volume`,
`P_D.diffusePart = 0`,
`renyiEntropyRV 1 (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P_C < ∞`, `renyiEntropyRV 1 id P_D < ∞`, and
`0 ≤ ρ ≤ 1`, then `(1 - ρ) P_C + ρ P_D` has Shannon information dimension `1 - ρ`. -/
theorem hasRenyiInfoDim_one_ac_discrete_mixture (P_C P_D : Measure ℝ) [IsProbabilityMeasure P_C]
    [IsProbabilityMeasure P_D] (hC_ac : P_C ≪ volume) (hD_diff : P_D.diffusePart = 0)
    (hC_fl : renyiEntropyRV 1 (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P_C < ∞)
    (hD_fin : renyiEntropyRV 1 id P_D < ∞) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    HasRenyiInfoDim 1 (ENNReal.ofReal (1 - ρ) • P_C + ENNReal.ofReal ρ • P_D) (1 - ρ) := by
  have hdC : HasRenyiInfoDim 1 P_C 1 :=
    hasRenyiInfoDim_one_of_ac_of_le_one P_C hC_ac one_pos le_rfl (by simpa using hC_fl)
  have hdD : HasRenyiInfoDim 1 P_D 0 :=
    hasRenyiInfoDim_zero_of_diffusePart_eq_zero P_D hD_diff one_pos (by simpa using hD_fin)
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · simpa using hdC
  · rcases eq_or_lt_of_le hρ1 with rfl | hρ_lt
    · simpa using hdD
    · simpa using hasRenyiInfoDim_one_mixture P_C P_D hρ_pos hρ_lt hdC hdD

end

end Papers.arxiv_2604_10922
