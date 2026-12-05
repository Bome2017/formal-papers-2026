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

public import Papers.arxiv_2604_10922.InformationDimension
public import Papers.arxiv_2604_10922.ZeroSNRContinuity
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.Renyi.Entropy
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# High-SNR Phase Transition and Wu–Verdú Theorem (`arXiv:2604.10922v3`)

High-SNR characterization of Shannon ($\alpha = 1$) Gaussian mutual information in terms of
information dimension (Wu–Verdú 2010), proved directly under standard Lean axioms, together with
the complete Corollary 3 phase transition across all
$\alpha \in (0, \infty)$ and mixing weights $\rho \in [0, 1]$ for Milanian, Dytso, and Cardone,
*"$\alpha$-Mutual Information for the Gaussian Noise Channel"* (`arXiv:2604.10922v3`).

## Main declarations

- `Papers.arxiv_2604_10922.awgnAlphaMI_one_lt_top_of_floor_lt_top`,
  `Papers.arxiv_2604_10922.tendsto_awgnAlphaMI_one_div_half_log_of_hasRenyiInfoDim`:
  finiteness of $I_1(\mathsf{X}; \mathrm{snr})$ under $H_1(\lfloor \mathsf{X} \rfloor) < \infty$
  and the high-SNR Wu–Verdú limit $\lim_{\mathrm{snr} \to \infty} I_1(\mathsf{X}; \mathrm{snr}) /
  (\frac{1}{2}\log \mathrm{snr}) = d_1(\mathsf{X})$.
- `Papers.arxiv_2604_10922.tendsto_awgnAlphaMI_div_half_log_ac_discrete_mixture_of_one_lt`,
  `Papers.arxiv_2604_10922.tendsto_awgnAlphaMI_div_half_log_ac_discrete_mixture_of_lt_one_of_pos`,
  `Papers.arxiv_2604_10922.tendsto_awgnAlphaMI_div_half_log_of_ac_of_lt_one`,
  `Papers.arxiv_2604_10922.tendsto_awgnAlphaMI_div_half_log_ac_discrete_mixture_of_lt_one`,
  `Papers.arxiv_2604_10922.exists_ac_zero_mean_limsup_awgnAlphaMI_div_half_log_le_half_of_lt_one`,
  `Papers.arxiv_2604_10922.tendsto_awgnAlphaMI_one_div_half_log_ac_discrete_mixture`,
  `Papers.arxiv_2604_10922.highSNR_phase_transition_ac_discrete_mixture`:
  sharp phase transition for $(1 - \rho) P_C + \rho P_D$, including the unconditional $0 < \alpha <
  1, \rho > 0$ suppression, the $L^{1/\alpha}$ density-integrability repair and zero-mean
  counterexample at $0 < \alpha < 1, \rho = 0$, and the $\alpha = 1$ and $\alpha > 1$ branches.
- `Papers.arxiv_2604_10922.highSNR_phase_transition_gaussian_rademacher_mixture`:
  joint non-vacuity verification on `gaussianReal 0 1` and `TauCeti.Probability.rademacherMeasure`
  for all $\alpha > 0$ and $\rho \in [0, 1]$.

## Source correspondence

- Corollary 3 `\label{corollary:HIghSNRCsizar}` (`ArXiv_Revision_v2.tex:1242-1263`):
  `tendsto_awgnAlphaMI_div_half_log_ac_discrete_mixture_of_one_lt`,
  `tendsto_awgnAlphaMI_div_half_log_ac_discrete_mixture_of_lt_one_of_pos`,
  `tendsto_awgnAlphaMI_div_half_log_of_ac_of_lt_one`,
  `tendsto_awgnAlphaMI_div_half_log_ac_discrete_mixture_of_lt_one`,
  `exists_ac_zero_mean_limsup_awgnAlphaMI_div_half_log_le_half_of_lt_one`,
  `tendsto_awgnAlphaMI_one_div_half_log_ac_discrete_mixture`,
  `highSNR_phase_transition_ac_discrete_mixture`,
  `highSNR_phase_transition_gaussian_rademacher_mixture`.

## Source notes

- Because Corollary 3 (`\label{corollary:HIghSNRCsizar}`, `ArXiv_Revision_v2.tex:1242-1263`)
  invokes Proposition 10 (`\label{prop:beh_renyin_dimenion}`, `ArXiv_Revision_v2.tex:1217-1220`) at
  order $1/\alpha$, the $\alpha \in (0, 1)$, $\rho = 0$ case (where $1/\alpha > 1$) inherits the
  gap at Proposition 10: `P_C ≪ volume` and $H_{1/\alpha}(\lfloor \mathsf{X}_C \rfloor) < \infty$
  alone do not ensure $I_\alpha(\mathsf{X}_C; \mathrm{snr}) / (\frac{1}{2}\log \mathrm{snr}) \to 1$
  (`exists_ac_zero_mean_limsup_awgnAlphaMI_div_half_log_le_half_of_lt_one`). Adding
  $\int (dP_C / d\mathrm{Leb})^{1/\alpha}\,dx < \infty$ restores the limit
  (`tendsto_awgnAlphaMI_div_half_log_of_ac_of_lt_one`), while for $\alpha \in (0, 1)$ and
  $\rho \in (0, 1]$ the limit $0$ holds unconditionally
  (`tendsto_awgnAlphaMI_div_half_log_ac_discrete_mixture_of_lt_one_of_pos`).
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability (rademacherMeasure)
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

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

private lemma isProbabilityMeasure_mixture {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - ρ) • P₁ + ENNReal.ofReal ρ • P₂) :=
  ⟨by simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hρ1) hρ0, sub_add_cancel, ENNReal.ofReal_one]⟩

private lemma quantizer_tsum_eq_renyiEntropyRV {m : ℕ} (hm : 0 < m) (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P =
      ∑' k : ℤ, ENNReal.ofReal (-(P {x : ℝ | ⌊(m : ℝ) * x⌋ = k}).toReal *
        Real.log (P {x : ℝ | ⌊(m : ℝ) * x⌋ = k}).toReal) := by
  have hsum : HasSum (fun k : ℤ ↦ P {x : ℝ | ⌊(m : ℝ) * x⌋ = k}) 1 :=
    hasSum_fiber_of_countable (Int.measurable_floor.comp (measurable_const.mul measurable_id)) P
  let q : PMF ℤ := ⟨fun k ↦ P {x : ℝ | ⌊(m : ℝ) * x⌋ = k}, hsum⟩
  rw [renyiEntropyRV_uniformQuantizer_eq hm, renyiEntropyRV_of_hasSum (ENNReal.ofReal 1) hsum,
    ENNReal.ofReal_one]
  change pmfRenyiEntropy 1 q = _
  rw [pmfRenyiEntropy_one q, pmfShannonEntropy_def q]
  rfl

/-! ### Wu–Verdú High-SNR Limit for $\alpha = 1$ -/

private lemma awgnAlphaMI_one_le_quantizer_add (P : Measure ℝ) [IsProbabilityMeasure P]
    {snr : ℝ} (hsnr : 0 < snr) {m : ℕ} (hm : 0 < m) :
    awgnAlphaMI 1 P snr ≤
      ENNReal.ofReal (snr / (8 * (m : ℝ) ^ 2)) +
        renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P := by
  let f : ℝ → ℤ := fun x ↦ ⌊(m : ℝ) * x⌋
  have hf : Measurable f := Int.measurable_floor.comp (measurable_const.mul measurable_id)
  let cell : ℤ → Set ℝ := fun k ↦ f ⁻¹' {k}
  have hcell_meas : ∀ k : ℤ, MeasurableSet (cell k) := fun k ↦ hf (measurableSet_singleton k)
  have hcell_disj : Pairwise fun i j ↦ Disjoint (cell i) (cell j) :=
    fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj)
  have hcell_univ : (⋃ k : ℤ, cell k) = Set.univ := by ext x; simp [cell]
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let v : ℝ≥0 := Real.toNNReal snr⁻¹
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (inv_pos.mpr hsnr)).ne'
  have hP_sum : P = Measure.sum (fun k : ℤ ↦ P.restrict (cell k)) := by
    ext s hs
    rw [Measure.sum_apply _ hs]; simp_rw [Measure.restrict_apply hs]
    rw [← measure_iUnion (fun i j hij ↦ (hcell_disj hij).mono inter_subset_right inter_subset_right)
      fun k ↦ hs.inter (hcell_meas k), ← Set.inter_iUnion, hcell_univ, Set.inter_univ]
  have hkl_sum : awgnAlphaMI 1 P snr =
      ∑' k : ℤ, ∫⁻ x in cell k, klDiv (awgnKernel snr x) (awgnKernel snr ∘ₘ P) ∂P := by
    rw [awgnAlphaMI_one_eq_lintegral_klDiv P snr,
      ← lintegral_sum_measure (fun x ↦ klDiv (awgnKernel snr x) (awgnKernel snr ∘ₘ P))
        (fun k : ℤ ↦ P.restrict (cell k)),
      ← hP_sum]
  have hterm : ∀ k : ℤ,
      ∫⁻ x in cell k, klDiv (awgnKernel snr x) (awgnKernel snr ∘ₘ P) ∂P ≤
        P (cell k) * ENNReal.ofReal (snr / (8 * (m : ℝ) ^ 2)) +
          ENNReal.ofReal (-(P (cell k)).toReal * Real.log (P (cell k)).toReal) := fun k ↦ by
    by_cases hPk0 : P (cell k) = 0
    · rw [setLIntegral_measure_zero (cell k) _ hPk0]
      exact zero_le
    · let Q : Measure ℝ := (P (cell k))⁻¹ • P.restrict (cell k)
      have hQ_prob : IsProbabilityMeasure Q := ⟨by
        simp [Q, smul_apply, ENNReal.inv_mul_cancel hPk0 (measure_ne_top P (cell k))]⟩
      have hres : P.restrict (cell k) = P (cell k) • Q := by
        ext s _
        simp [Q, smul_apply, ← mul_assoc, ENNReal.mul_inv_cancel hPk0 (measure_ne_top P (cell k))]
      have hcy : ∀ y : ℝ, (P (cell k)).toReal * awgnOutputPDF Q snr y ≤ awgnOutputPDF P snr y :=
        fun y ↦ by
          have hintP : Integrable (fun x : ℝ ↦ gaussianPDFReal x v y) P :=
            integrable_gaussianPDFReal_left P (inv_pos.mpr hsnr) y
          have hres_int : IntegrableOn (fun x : ℝ ↦ gaussianPDFReal x v y) (cell k) P :=
            hintP.integrableOn
          have hcompl_int : IntegrableOn (fun x : ℝ ↦ gaussianPDFReal x v y) (cell k)ᶜ P :=
            hintP.integrableOn
          have hsplit := integral_add_compl (hcell_meas k) hintP
          have hcomp_nn : 0 ≤ ∫ x in (cell k)ᶜ, gaussianPDFReal x v y ∂P :=
            setIntegral_nonneg (hcell_meas k).compl fun x _ ↦ gaussianPDFReal_nonneg x v y
          have hcell_eq : (P (cell k)).toReal * ∫ x, gaussianPDFReal x v y ∂Q =
              ∫ x in cell k, gaussianPDFReal x v y ∂P := by
            simp only [Q, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
            rw [← mul_assoc,
              mul_inv_cancel₀ (ENNReal.toReal_pos hPk0 (measure_ne_top P (cell k))).ne', one_mul]
          have hge : (P (cell k)).toReal * ∫ x, gaussianPDFReal x v y ∂Q ≤
              ∫ x, gaussianPDFReal x v y ∂P := by linarith
          simp only [awgnOutputPDF_def, gaussianSmoothedPDF_def]
          exact hge
      let c : ℝ := ((k : ℝ) + 1 / 2) / (m : ℝ)
      have hQ_ae : ∀ᵐ x ∂Q, x ∈ cell k := by
        rw [ae_iff]; simp only [Q, smul_apply, smul_eq_mul, mul_eq_zero]
        exact Or.inr (by
          change (P.restrict (cell k)) (cell k)ᶜ = 0
          rw [Measure.restrict_apply (hcell_meas k).compl, compl_inter_self, measure_empty])
      have hQ_mi : awgnAlphaMI 1 Q snr ≤ ENNReal.ofReal (snr / (8 * (m : ℝ) ^ 2)) := by
        refine (awgnAlphaMI_one_le_lintegral_klDiv Q (gaussianReal c v) snr).trans ?_
        refine (lintegral_mono_ae (hQ_ae.mono fun x hx ↦ ?_)).trans_eq
          (by rw [lintegral_const, measure_univ, mul_one])
        rw [awgnKernel_of_pos hsnr, klDiv_gaussianReal_same_var x c hv,
          Real.coe_toNNReal _ (inv_pos.mpr hsnr).le]
        have hx_fl := Int.floor_eq_iff.mp hx
        have hlo : (k : ℝ) / (m : ℝ) ≤ x := (div_le_iff₀ hmR).mpr (by linarith [hx_fl.1])
        have hhi : x < ((k : ℝ) + 1) / (m : ℝ) := (lt_div_iff₀ hmR).mpr (by linarith [hx_fl.2])
        have hdiff : |x - c| ≤ 1 / (2 * (m : ℝ)) := abs_le.mpr ⟨by
          dsimp only [c]
          have h1 : ((k : ℝ) + 1 / 2) / (m : ℝ) - 1 / (2 * (m : ℝ)) = (k : ℝ) / (m : ℝ) := by
            field_simp [hmR.ne']; ring
          linarith, by
          dsimp only [c]
          have h2 : ((k : ℝ) + 1 / 2) / (m : ℝ) + 1 / (2 * (m : ℝ)) =
              ((k : ℝ) + 1) / (m : ℝ) := by field_simp [hmR.ne']; ring
          linarith⟩
        have hsq : (x - c) ^ 2 ≤ (1 / (2 * (m : ℝ))) ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (m : ℝ)))])
        have hval : (x - c) ^ 2 / (2 * snr⁻¹) ≤ snr / (8 * (m : ℝ) ^ 2) := by
          have h1 : (1 / (2 * (m : ℝ))) ^ 2 / (2 * snr⁻¹) = snr / (8 * (m : ℝ) ^ 2) := by
            field_simp [hsnr.ne', hmR.ne']; ring
          exact (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq h1
        exact ENNReal.ofReal_le_ofReal hval
      have hcond := (awgn_one_cond_part_le P Q hsnr hPk0 hres hcy).trans
        (add_le_add (mul_le_mul_of_nonneg_left hQ_mi zero_le) le_rfl)
      refine hcond.trans_eq ?_
      congr 1
      have hPk_ne : P (cell k) ≠ ∞ := measure_ne_top P (cell k)
      have hlog_nn : 0 ≤ -Real.log (P (cell k)).toReal :=
        neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
          (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one))
      conv_lhs => arg 1; rw [← ENNReal.ofReal_toReal hPk_ne]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      congr 1; ring
  have hsum_cell : (∑' k : ℤ, P (cell k)) = 1 := (hasSum_fiber_of_countable hf P).tsum_eq
  calc awgnAlphaMI 1 P snr
      = ∑' k : ℤ, ∫⁻ x in cell k, klDiv (awgnKernel snr x) (awgnKernel snr ∘ₘ P) ∂P := hkl_sum
    _ ≤ ∑' k : ℤ, (P (cell k) * ENNReal.ofReal (snr / (8 * (m : ℝ) ^ 2)) +
          ENNReal.ofReal (-(P (cell k)).toReal * Real.log (P (cell k)).toReal)) :=
        tsum_le_tsum hterm
    _ = (∑' k : ℤ, P (cell k) * ENNReal.ofReal (snr / (8 * (m : ℝ) ^ 2))) +
          ∑' k : ℤ, ENNReal.ofReal (-(P (cell k)).toReal * Real.log (P (cell k)).toReal) :=
        tsum_add
    _ = ENNReal.ofReal (snr / (8 * (m : ℝ) ^ 2)) +
          renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P := by
        rw [ENNReal.tsum_mul_right, hsum_cell, one_mul, quantizer_tsum_eq_renyiEntropyRV hm P]
        rfl

/-- For every Borel probability measure `P` with $H_1(\lfloor \mathsf{X} \rfloor) < \infty$ and
every $\mathrm{snr} > 0$, Shannon Gaussian mutual information $I_1(\mathsf{X}; \mathrm{snr})$ is
finite. -/
theorem awgnAlphaMI_one_lt_top_of_floor_lt_top (P : Measure ℝ) [IsProbabilityMeasure P]
    {snr : ℝ} (hsnr : 0 < snr)
    (hfl : renyiEntropyRV 1 (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞) :
    awgnAlphaMI 1 P snr < ∞ := by
  have h1 : renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer 1) P < ∞ := by
    simpa only [ENNReal.ofReal_one,
      show uniformQuantizer 1 = fun x : ℝ ↦ (⌊x⌋ : ℝ) from funext uniformQuantizer_one] using hfl
  exact (awgnAlphaMI_one_le_quantizer_add P hsnr one_pos).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, h1⟩)

private lemma pmf_mul_neg_log_eq {Z : Type*} (r : PMF Z) (z : Z) :
    r z * (-ENNReal.log (r z)).toENNReal =
      ENNReal.ofReal (-(r z).toReal * Real.log (r z).toReal) := by
  by_cases hz : r z = 0
  · simp [hz]
  · rw [ENNReal.log_pos_real hz (r.apply_ne_top z), ← EReal.coe_neg, EReal.real_coe_toENNReal,
      show -(r z).toReal * Real.log (r z).toReal = (r z).toReal * (-Real.log (r z).toReal) by ring,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (r.apply_ne_top z)]

private lemma pmfShannonEntropy_map_le {X Y : Type*} (p : PMF X) (f : X → Y) :
    pmfShannonEntropy (p.map f) ≤ pmfShannonEntropy p := by
  classical
  let q := p.map f
  rw [pmfShannonEntropy_def, pmfShannonEntropy_def]
  have hle : ∀ y : Y,
      ENNReal.ofReal (-(q y).toReal * Real.log (q y).toReal) ≤
        ∑' x : X, if f x = y then ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) else 0 :=
    fun y ↦ by
      by_cases hqy : q y = 0
      · simp [hqy]
      · have hqy_eq : q y = ∑' x : X, if f x = y then p x else 0 := by
          rw [PMF.map_apply]
          exact tsum_congr fun x ↦ by simp [eq_comm]
        rw [← pmf_mul_neg_log_eq q y]
        nth_rw 1 [hqy_eq]
        rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun x ↦ ?_
        split_ifs with hfx
        · by_cases hpx : p x = 0
          · simp [hpx]
          · have hpx_le : p x ≤ q y := by
              rw [hqy_eq]
              exact (le_tsum (fun x' ↦ if f x' = y then p x' else 0) x).trans_eq' (by simp [hfx])
            have hlog_le : (-ENNReal.log (q y)).toENNReal ≤ (-ENNReal.log (p x)).toENNReal :=
              EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (ENNReal.log_monotone hpx_le))
            exact (mul_le_mul_of_nonneg_left hlog_le zero_le).trans_eq (pmf_mul_neg_log_eq p x)
        · simp
  calc ∑' y : Y, ENNReal.ofReal (-(q y).toReal * Real.log (q y).toReal)
      ≤ ∑' y : Y, ∑' x : X,
          if f x = y then ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) else 0 :=
        tsum_le_tsum hle
    _ = ∑' x : X, ∑' y : Y,
          if f x = y then ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) else 0 :=
        tsum_comm
    _ = ∑' x : X, ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) := by
        refine tsum_congr fun x ↦ ?_
        rw [tsum_eq_single (f x) (fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hy),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma pmfCrossEntropy_prod_eq {X Y : Type*} (q : PMF (X × Y)) (q₁ : PMF X) (q₂ : PMF Y)
    (h1 : ∀ x, ∑' y, q (x, y) = q₁ x) (h2 : ∀ y, ∑' x, q (x, y) = q₂ y) :
    pmfCrossEntropy q (q₁.prod q₂) = pmfShannonEntropy q₁ + pmfShannonEntropy q₂ := by
  rw [pmfCrossEntropy_def, _root_.tsum_prod']
  have hterm : ∀ x y,
      q (x, y) * (-ENNReal.log ((q₁.prod q₂) (x, y))).toENNReal =
        q (x, y) * (-ENNReal.log (q₁ x)).toENNReal +
          q (x, y) * (-ENNReal.log (q₂ y)).toENNReal := fun x y ↦ by
    by_cases h10 : q₁ x = 0
    · have hq0 : q (x, y) = 0 := le_antisymm
        ((le_tsum (fun y' ↦ q (x, y')) y).trans_eq (h1 x) |>.trans_eq h10) zero_le
      simp [hq0]
    · by_cases h20 : q₂ y = 0
      · have hq0 : q (x, y) = 0 := le_antisymm
          ((le_tsum (fun x' ↦ q (x', y)) x).trans_eq (h2 y) |>.trans_eq h20) zero_le
        simp [hq0]
      · rw [PMF.prod_apply, ENNReal.log_pos_real (ENNReal.mul_pos h10 h20).ne'
          (ENNReal.mul_ne_top (q₁.apply_ne_top x) (q₂.apply_ne_top y)),
          ENNReal.log_pos_real h10 (q₁.apply_ne_top x),
          ENNReal.log_pos_real h20 (q₂.apply_ne_top y),
          ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_neg,
          EReal.real_coe_toENNReal, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
          ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos h10 (q₁.apply_ne_top x)).ne'
            (ENNReal.toReal_pos h20 (q₂.apply_ne_top y)).ne',
          neg_add, ENNReal.ofReal_add
            (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
              (ENNReal.toReal_mono ENNReal.one_ne_top (q₁.coe_le_one x))))
            (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
              (ENNReal.toReal_mono ENNReal.one_ne_top (q₂.coe_le_one y)))),
          mul_add]
  simp_rw [hterm, tsum_add]
  rw [pmfShannonEntropy_def, pmfShannonEntropy_def]
  congr 1
  · exact tsum_congr fun x ↦ by rw [ENNReal.tsum_mul_right, h1 x, pmf_mul_neg_log_eq q₁ x]
  · rw [tsum_comm]
    exact tsum_congr fun y ↦ by rw [ENNReal.tsum_mul_right, h2 y, pmf_mul_neg_log_eq q₂ y]

private lemma gaussianReal_abs_sub_tail_le {snr : ℝ} (hsnr : 0 < snr) (x : ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    gaussianReal x (Real.toNNReal snr⁻¹) {y : ℝ | c < |y - x|} ≤
      ENNReal.ofReal (2 * Real.exp (-snr * c ^ 2 / 2)) := by
  let v : ℝ≥0 := Real.toNNReal snr⁻¹
  have hv : (v : ℝ) = snr⁻¹ := Real.coe_toNNReal _ (inv_pos.mpr hsnr).le
  have hshift : gaussianReal x v {y : ℝ | c < |y - x|} = gaussianReal 0 v {z : ℝ | c < |z|} := by
    have hmap : gaussianReal x v = (gaussianReal 0 v).map (x + ·) := by
      rw [gaussianReal_map_const_add, zero_add]
    have hm_set : MeasurableSet {y : ℝ | c < |y - x|} :=
      measurableSet_lt measurable_const
        (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
    rw [hmap, Measure.map_apply (measurable_const_add x) hm_set]
    congr 1; ext z; simp
  have hsymm : gaussianReal 0 v {z : ℝ | c < -z} = gaussianReal 0 v {z : ℝ | c < z} := by
    have hneg : (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v := by
      have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v) (-1)
      simpa using h
    have hm_set : MeasurableSet {z : ℝ | c < z} := measurableSet_lt measurable_const measurable_id
    conv_rhs => rw [← hneg, Measure.map_apply measurable_neg hm_set]
    rfl
  have hsub : {z : ℝ | c < |z|} ⊆ {z : ℝ | c < z} ∪ {z : ℝ | c < -z} := fun z hz ↦ by
    rcases lt_or_ge z 0 with hz0 | hz0
    · exact Or.inr (by simpa [abs_of_neg hz0] using hz)
    · exact Or.inl (by simpa [abs_of_nonneg hz0] using hz)
  have htail : gaussianReal 0 v {z : ℝ | c < z} ≤ ENNReal.ofReal (Real.exp (-snr * c ^ 2 / 2)) := by
    let t : ℝ := c * snr
    have ht : 0 ≤ t := mul_nonneg hc hsnr.le
    have hsub_le : {z : ℝ | c < z} ⊆ {z : ℝ | ENNReal.ofReal (Real.exp (t * c)) ≤
        ENNReal.ofReal (Real.exp (t * z))} := fun z hz ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.le ht))
    have hmarkov : ENNReal.ofReal (Real.exp (t * c)) * gaussianReal 0 v {z : ℝ | c < z} ≤
        ∫⁻ z, ENNReal.ofReal (Real.exp (t * z)) ∂gaussianReal 0 v :=
      (mul_le_mul_of_nonneg_left (measure_mono hsub_le) zero_le).trans
        (mul_meas_ge_le_lintegral (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable) _)
    have hmgf : (∫⁻ z, ENNReal.ofReal (Real.exp (t * z)) ∂gaussianReal 0 v) =
        ENNReal.ofReal (Real.exp (snr⁻¹ * t ^ 2 / 2)) := by
      have hm := mgf_id_gaussianReal (μ := (0 : ℝ)) (v := v)
      have hm_val := congrFun hm t
      have hint : Integrable (fun z : ℝ ↦ Real.exp (t * z)) (gaussianReal 0 v) :=
        integrable_exp_mul_gaussianReal t
      rw [mgf] at hm_val
      simp only [id_eq, zero_mul, zero_add, hv] at hm_val
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z ↦ (Real.exp_pos _).le),
        hm_val]
    have hle := hmarkov.trans_eq hmgf
    have hdiv := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (mul_comm (ENNReal.ofReal (Real.exp (t * c))) _ ▸ hle)
    refine hdiv.trans_eq ?_
    rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_neg, ← Real.exp_add]
    congr 2; dsimp only [t]; field_simp [hsnr.ne']; ring
  rw [hshift]
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ?_
  rw [hsymm, ← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left htail zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]

private lemma neg_mul_log_le_two_sqrt {u : ℝ} (hu : 0 ≤ u) : -u * Real.log u ≤ 2 * Real.sqrt u := by
  rcases eq_or_lt_of_le hu with rfl | hu0
  · simp
  · let t : ℝ := Real.sqrt u
    have ht0 : 0 < t := Real.sqrt_pos.mpr hu0
    have htu : t ^ 2 = u := Real.sq_sqrt hu
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
    rw [Real.log_inv] at hlog
    have ht_inv : -Real.log t ≤ t⁻¹ := by linarith
    have h1 : t ^ 2 * (-Real.log t) ≤ t := by
      have := mul_le_mul_of_nonneg_left ht_inv (sq_nonneg t)
      rwa [show t ^ 2 * t⁻¹ = t by field_simp [ht0.ne']] at this
    calc -u * Real.log u = -(t ^ 2) * Real.log (t ^ 2) := by rw [htu]
      _ = 2 * (t ^ 2 * (-Real.log t)) := by rw [Real.log_pow, Nat.cast_ofNat]; ring
      _ ≤ 2 * t := mul_le_mul_of_nonneg_left h1 (by norm_num)

private lemma diff_shannon_entropy_le_universal (P : Measure ℝ) [IsProbabilityMeasure P]
    {snr : ℝ} (hsnr : 4 ≤ snr) :
    let m : ℕ := ⌈Real.sqrt snr⌉₊
    let f : ℝ → ℤ := fun x ↦ ⌊(m : ℝ) * x⌋
    let pD : PMF ℤ := ((P ⊗ₘ awgnKernel snr).map (fun p : ℝ × ℝ ↦ f p.2 - f p.1)).toPMF
    pmfShannonEntropy pD ≤ ENNReal.ofReal (3 + 4 * Real.sqrt 2 * (1 - Real.exp (-1 / 16))⁻¹) := by
  intro m f pD
  have hsnr_pos : 0 < snr := by linarith
  have hsq_ge2 : 2 ≤ Real.sqrt snr := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by linarith)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_lt : (m : ℝ) ≤ 2 * Real.sqrt snr := by
    have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.sqrt snr)
    dsimp only [m]; linarith
  have hsnr_m : (1 / 4 : ℝ) ≤ snr / (m : ℝ) ^ 2 := by
    have hm_sq : (m : ℝ) ^ 2 ≤ 4 * snr := by
      calc (m : ℝ) ^ 2 ≤ (2 * Real.sqrt snr) ^ 2 := sq_le_sq' (by linarith) hm_lt
        _ = 4 * snr := by rw [mul_pow, Real.sq_sqrt hsnr_pos.le]; ring
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hmR)]; linarith
  let g : ℝ × ℝ → ℤ := fun p ↦ f p.2 - f p.1
  have hg : Measurable g :=
    (Int.measurable_floor.comp (measurable_const.mul measurable_snd)).sub
      (Int.measurable_floor.comp (measurable_const.mul measurable_fst))
  let _ : IsProbabilityMeasure ((P ⊗ₘ awgnKernel snr).map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hpD_bound : ∀ n : ℤ, 2 ≤ n.natAbs →
      pD n ≤ ENNReal.ofReal (2 * Real.exp (-((n.natAbs : ℝ) - 1) ^ 2 / 8)) := fun n hn ↦ by
    have hpD_eq : pD n = (P ⊗ₘ awgnKernel snr) (g ⁻¹' {n}) := by
      rw [Measure.toPMF_apply, Measure.map_apply hg (measurableSet_singleton n)]
    rw [hpD_eq, Measure.compProd_apply (hg (measurableSet_singleton n))]
    let c : ℝ := ((n.natAbs : ℝ) - 1) / (m : ℝ)
    have hc : 0 ≤ c := div_nonneg (by
      have : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast (by omega : 1 ≤ n.natAbs)
      linarith) hmR.le
    have hpt : ∀ x : ℝ, awgnKernel snr x (Prod.mk x ⁻¹' (g ⁻¹' {n})) ≤
        ENNReal.ofReal (2 * Real.exp (-snr * c ^ 2 / 2)) := fun x ↦ by
      rw [awgnKernel_of_pos hsnr_pos]
      refine (measure_mono fun y hy ↦ ?_).trans (gaussianReal_abs_sub_tail_le hsnr_pos x hc)
      change f y - f x = n at hy
      have hfx := Int.floor_eq_iff.mp (rfl : f x = ⌊(m : ℝ) * x⌋)
      have hfy := Int.floor_eq_iff.mp (rfl : f y = ⌊(m : ℝ) * y⌋)
      have hnum : (n.natAbs : ℝ) - 1 < (m : ℝ) * |y - x| := by
        rcases le_or_gt 0 n with hn0 | hn0
        · have hnat : (n.natAbs : ℝ) = (n : ℝ) := by
            rw [← Int.cast_natCast n.natAbs, Int.natAbs_of_nonneg hn0]
          have hmy : (m : ℝ) * x - 1 + (n : ℝ) < (m : ℝ) * y := by
            have hn_eq : (f y : ℝ) = (f x : ℝ) + (n : ℝ) := by
              exact_mod_cast (by omega : f y = f x + n)
            linarith [hfx.1, hfy.1, hn_eq]
          have hyx : 0 ≤ y - x := by
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
            have : (m : ℝ) * x < (m : ℝ) * y := by linarith
            linarith [(mul_lt_mul_iff_of_pos_left hmR).mp this]
          rw [hnat, abs_of_nonneg hyx]; linarith
        · have hnat : (n.natAbs : ℝ) = -(n : ℝ) := by
            rw [← Int.cast_natCast n.natAbs, show (n.natAbs : ℤ) = -n by omega, Int.cast_neg]
          have hmx : (m : ℝ) * y - 1 < (m : ℝ) * x + (n : ℝ) := by
            have hn_eq : (f y : ℝ) = (f x : ℝ) + (n : ℝ) := by
              exact_mod_cast (by omega : f y = f x + n)
            linarith [hfx.2, hfy.2, hn_eq]
          have hyx : y - x ≤ 0 := by
            have hn2 : (n : ℝ) ≤ -2 := by exact_mod_cast (by omega : n ≤ -2)
            have : (m : ℝ) * y < (m : ℝ) * x := by linarith
            linarith [(mul_lt_mul_iff_of_pos_left hmR).mp this]
          rw [hnat, abs_of_nonpos hyx]; linarith
      exact (div_lt_iff₀ hmR).mpr (by rwa [mul_comm])
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have h1 : -snr * c ^ 2 / 2 = -((snr / (m : ℝ) ^ 2) * ((n.natAbs : ℝ) - 1) ^ 2 / 2) := by
      dsimp only [c]; ring
    rw [h1]
    have h2 : (1 / 4 : ℝ) * ((n.natAbs : ℝ) - 1) ^ 2 ≤
        (snr / (m : ℝ) ^ 2) * ((n.natAbs : ℝ) - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hsnr_m (sq_nonneg _)
    linarith
  have htail_real : ∀ k : ℕ, 1 ≤ k → ∀ n : ℤ, n.natAbs = k + 1 →
      -(pD n).toReal * Real.log (pD n).toReal ≤ 2 * Real.sqrt 2 * (Real.exp (-1 / 16)) ^ k :=
    fun k hk n hnk ↦ by
      have hn2 : 2 ≤ n.natAbs := by omega
      have h1 := neg_mul_log_le_two_sqrt (ENNReal.toReal_nonneg (a := pD n))
      have hp_le : (pD n).toReal ≤ 2 * Real.exp (-(k : ℝ) ^ 2 / 8) := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hpD_bound n hn2)
        rw [ENNReal.toReal_ofReal (by positivity)] at h
        rwa [hnk, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
      have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have hp_le' : (pD n).toReal ≤ 2 * Real.exp (-(k : ℝ) / 8) :=
        hp_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
      have hsq_exp : Real.sqrt (Real.exp (-(k : ℝ) / 8)) = Real.exp (-(k : ℝ) / 16) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      have hsqrt : Real.sqrt (pD n).toReal ≤ Real.sqrt 2 * (Real.exp (-1 / 16)) ^ k := by
        calc Real.sqrt (pD n).toReal
            ≤ Real.sqrt (2 * Real.exp (-(k : ℝ) / 8)) := Real.sqrt_le_sqrt hp_le'
          _ = Real.sqrt 2 * Real.sqrt (Real.exp (-(k : ℝ) / 8)) := Real.sqrt_mul (by norm_num) _
          _ = Real.sqrt 2 * Real.exp (-(k : ℝ) / 16) := by rw [hsq_exp]
          _ = Real.sqrt 2 * (Real.exp (-1 / 16)) ^ k := by
              rw [← Real.exp_nat_mul]; congr 2; ring
      linarith
  let term : ℤ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (-(pD n).toReal * Real.log (pD n).toReal)
  have hsmall : ∀ n : ℤ, term n ≤ 1 := fun n ↦ by
    refine ENNReal.ofReal_le_one.mpr ?_
    simpa [Real.negMulLog_def] using (Real.negMulLog_le_one_sub_self
      (ENNReal.toReal_nonneg (a := pD n))).trans (by linarith [ENNReal.toReal_nonneg (a := pD n)])
  have hgeom_sum :
      (∑' k : ℕ, ENNReal.ofReal (2 * Real.sqrt 2 * (Real.exp (-1 / 16)) ^ (k + 1))) ≤
        ENNReal.ofReal (2 * Real.sqrt 2 * (1 - Real.exp (-1 / 16))⁻¹) := by
    have hr_nn : 0 ≤ Real.exp (-1 / 16) := (Real.exp_pos _).le
    have hr_lt1 : Real.exp (-1 / 16) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hgeom : Summable fun k : ℕ ↦ 2 * Real.sqrt 2 * (Real.exp (-1 / 16)) ^ (k + 1) :=
      ((summable_geometric_of_lt_one hr_nn hr_lt1).comp_injective Nat.succ_injective).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub : ∑' k : ℕ, 2 * Real.sqrt 2 * (Real.exp (-1 / 16)) ^ (k + 1) ≤
        ∑' k : ℕ, 2 * Real.sqrt 2 * (Real.exp (-1 / 16)) ^ k :=
      hgeom.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr_nn hr_lt1.le (by omega)) (by positivity))
        ((summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _)
    exact hsub.trans_eq (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1])
  have hsplit : (∑' n : ℤ, term n) =
      term 0 + (∑' k : ℕ, term ((k + 1 : ℕ) : ℤ)) +
        ∑' k : ℕ, term (-((k : ℤ) + 1)) := by
    have hnat : (∑' k : ℕ, term (k : ℤ)) = term 0 + ∑' k : ℕ, term ((k + 1 : ℕ) : ℤ) :=
      tsum_eq_zero_add' CompleteLattice.summable
    have hsum : HasSum term ((∑' k : ℕ, term (k : ℤ)) + ∑' k : ℕ, term (-((k : ℤ) + 1))) :=
      HasSum.of_nat_of_neg_add_one CompleteLattice.summable.hasSum CompleteLattice.summable.hasSum
    rw [hsum.tsum_eq, hnat]
  have hpos_tail : (∑' k : ℕ, term ((k + 1 : ℕ) : ℤ)) ≤
      1 + ENNReal.ofReal (2 * Real.sqrt 2 * (1 - Real.exp (-1 / 16))⁻¹) := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    refine add_le_add (by simpa using hsmall 1) ?_
    refine (tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal
      (htail_real (k + 1) (by omega) (((k + 1) + 1 : ℕ) : ℤ) (Int.natAbs_natCast _))).trans
        hgeom_sum
  have hneg_tail : (∑' k : ℕ, term (-((k : ℤ) + 1))) ≤
      1 + ENNReal.ofReal (2 * Real.sqrt 2 * (1 - Real.exp (-1 / 16))⁻¹) := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    refine add_le_add (hsmall _) ?_
    refine (tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal
      (htail_real (k + 1) (by omega) (-(((k + 1 : ℕ) : ℤ) + 1)) (by
        rw [Int.natAbs_neg, show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 1 + 1 : ℕ) : ℤ) by
          push_cast; rfl, Int.natAbs_natCast]))).trans hgeom_sum
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  rw [pmfShannonEntropy_def]; change ∑' n : ℤ, term n ≤ _; rw [hsplit]
  refine (add_le_add (add_le_add (hsmall 0) hpos_tail) hneg_tail).trans_eq ?_
  have hC_nn : 0 ≤ 2 * Real.sqrt 2 * (1 - Real.exp (-1 / 16))⁻¹ := by
    have : Real.exp (-1 / 16) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    positivity
  rw [h1, ← ENNReal.ofReal_add zero_le_one hC_nn, ← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma awgnAlphaMI_one_ge_quantizer_sub (P : Measure ℝ) [IsProbabilityMeasure P]
    {snr : ℝ} (hsnr : 4 ≤ snr)
    (hfl : renyiEntropyRV 1 (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞) :
    let m : ℕ := ⌈Real.sqrt snr⌉₊
    (renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P).toReal -
        (3 + 4 * Real.sqrt 2 * (1 - Real.exp (-1 / 16))⁻¹) ≤
      (awgnAlphaMI 1 P snr).toReal := by
  intro m
  classical
  have hsnr_pos : 0 < snr := by linarith
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hsnr_pos)
  let f : ℝ → ℤ := fun x ↦ ⌊(m : ℝ) * x⌋
  have hf : Measurable f := Int.measurable_floor.comp (measurable_const.mul measurable_id)
  let h : ℝ × ℝ → ℤ × ℤ := Prod.map f f
  have hh : Measurable h := hf.prodMap hf
  let μ : Measure (ℝ × ℝ) := P ⊗ₘ awgnKernel snr
  let ν : Measure (ℝ × ℝ) := P.prod (awgnKernel snr ∘ₘ P)
  let _ : IsProbabilityMeasure (μ.map h) :=
    (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ((awgnKernel snr ∘ₘ P).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let pXY : PMF (ℤ × ℤ) := (μ.map h).toPMF
  let pX : PMF ℤ := (P.map f).toPMF
  let pY : PMF ℤ := ((awgnKernel snr ∘ₘ P).map f).toPMF
  have hpXY_meas : pXY.toMeasure = μ.map h := Measure.ext_of_singleton fun z ↦ by
    rw [pXY.toMeasure_apply_singleton z (measurableSet_singleton z), Measure.toPMF_apply]
  have hpX_meas : pX.toMeasure = P.map f := Measure.ext_of_singleton fun k ↦ by
    rw [pX.toMeasure_apply_singleton k (measurableSet_singleton k), Measure.toPMF_apply]
  have hpY_meas : pY.toMeasure = (awgnKernel snr ∘ₘ P).map f := Measure.ext_of_singleton fun l ↦ by
    rw [pY.toMeasure_apply_singleton l (measurableSet_singleton l), Measure.toPMF_apply]
  have hpXY_prod_meas : (pX.prod pY).toMeasure = ν.map h := Measure.ext_of_singleton fun ⟨k, l⟩ ↦ by
    rw [(pX.prod pY).toMeasure_apply_singleton _ (measurableSet_singleton _), PMF.prod_apply,
      Measure.toPMF_apply, Measure.toPMF_apply, Measure.map_apply hh (measurableSet_singleton _),
      Measure.map_apply hf (measurableSet_singleton k),
      Measure.map_apply hf (measurableSet_singleton l),
      show h ⁻¹' {(k, l)} = (f ⁻¹' {k}) ×ˢ (f ⁻¹' {l}) by ext ⟨x, y⟩; simp [h],
      Measure.prod_prod]
  have hmarg1 : ∀ k : ℤ, ∑' l : ℤ, pXY (k, l) = pX k := fun k ↦ by
    have hdisj : Pairwise fun l₁ l₂ : ℤ ↦ Disjoint ({(k, l₁)} : Set (ℤ × ℤ)) {(k, l₂)} :=
      fun _ _ hl ↦ Set.disjoint_singleton.mpr fun heq ↦ hl (Prod.ext_iff.mp heq).2
    have hunion : (⋃ l : ℤ, ({(k, l)} : Set (ℤ × ℤ))) = Prod.fst ⁻¹' {k} := by
      ext ⟨a, b⟩; simp [eq_comm]
    have hsum : ∑' l : ℤ, pXY (k, l) = (μ.map h) (Prod.fst ⁻¹' {k}) := by
      calc ∑' l : ℤ, pXY (k, l)
          = ∑' l : ℤ, (μ.map h) {(k, l)} := tsum_congr fun l ↦ Measure.toPMF_apply _ _
        _ = (μ.map h) (⋃ l : ℤ, {(k, l)}) :=
            (measure_iUnion hdisj fun _ ↦ measurableSet_singleton _).symm
        _ = (μ.map h) (Prod.fst ⁻¹' {k}) := by rw [hunion]
    rw [hsum, Measure.map_apply hh (measurable_fst (measurableSet_singleton k)),
      Measure.toPMF_apply, Measure.map_apply hf (measurableSet_singleton k)]
    have hpre : h ⁻¹' (Prod.fst ⁻¹' {k}) = Prod.fst ⁻¹' (f ⁻¹' {k}) := rfl
    rw [hpre, ← Measure.fst_apply (hf (measurableSet_singleton k)),
      Measure.fst_compProd P (awgnKernel snr)]
  have hmarg2 : ∀ l : ℤ, ∑' k : ℤ, pXY (k, l) = pY l := fun l ↦ by
    have hdisj : Pairwise fun k₁ k₂ : ℤ ↦ Disjoint ({(k₁, l)} : Set (ℤ × ℤ)) {(k₂, l)} :=
      fun _ _ hk ↦ Set.disjoint_singleton.mpr fun heq ↦ hk (Prod.ext_iff.mp heq).1
    have hunion : (⋃ k : ℤ, ({(k, l)} : Set (ℤ × ℤ))) = Prod.snd ⁻¹' {l} := by
      ext ⟨a, b⟩; simp [eq_comm]
    have hsum : ∑' k : ℤ, pXY (k, l) = (μ.map h) (Prod.snd ⁻¹' {l}) := by
      calc ∑' k : ℤ, pXY (k, l)
          = ∑' k : ℤ, (μ.map h) {(k, l)} := tsum_congr fun k ↦ Measure.toPMF_apply _ _
        _ = (μ.map h) (⋃ k : ℤ, {(k, l)}) :=
            (measure_iUnion hdisj fun _ ↦ measurableSet_singleton _).symm
        _ = (μ.map h) (Prod.snd ⁻¹' {l}) := by rw [hunion]
    rw [hsum, Measure.map_apply hh (measurable_snd (measurableSet_singleton l)),
      Measure.toPMF_apply, Measure.map_apply hf (measurableSet_singleton l)]
    have hpre : h ⁻¹' (Prod.snd ⁻¹' {l}) = Prod.snd ⁻¹' (f ⁻¹' {l}) := rfl
    rw [hpre, ← Measure.snd_apply (hf (measurableSet_singleton l)),
      Measure.snd_compProd P (awgnKernel snr)]
  have hkl_le : klDiv pXY.toMeasure (pX.prod pY).toMeasure ≤ awgnAlphaMI 1 P snr := by
    rw [hpXY_meas, hpXY_prod_meas, awgnAlphaMI_def, ENNReal.ofReal_one,
      sibsonMutualInfo_one_eq_klDiv]
    exact klDiv_map_le μ ν hh
  have hcross := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv pXY (pX.prod pY)
  rw [pmfCrossEntropy_prod_eq pXY pX pY hmarg1 hmarg2] at hcross
  let diffMap : ℤ × ℤ → ℤ := fun z ↦ z.2 - z.1
  let pD : PMF ℤ := pXY.map diffMap
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun z ↦ (z.1, z.2 - z.1)
      invFun := fun z ↦ (z.1, z.1 + z.2)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun ⟨a, d⟩ ↦ by simp }
  let pXD : PMF (ℤ × ℤ) := pXY.map e
  have hpXD_m1 : ∀ k : ℤ, ∑' d : ℤ, pXD (k, d) = pX k := fun k ↦ by
    rw [← hmarg1 k]
    have hsum : ∀ l : ℤ, pXD (k, l - k) = pXY (k, l) := fun l ↦ by
      rw [PMF.map_apply]
      refine (tsum_eq_single (k, l) fun ⟨a, b⟩ hab ↦ ?_).trans ?_
      · split_ifs with h1
        · have h1' : k = a ∧ l - k = b - a := Prod.ext_iff.mp h1
          exact absurd (Prod.ext h1'.1.symm (by omega)) hab
        · rfl
      · split_ifs with h1
        · rfl
        · exact absurd (by simp [e]) h1
    have heq : (fun d : ℤ ↦ pXD (k, d)) ∘ (fun l : ℤ ↦ l - k) = fun l : ℤ ↦ pXY (k, l) := by
      ext l; exact hsum l
    rw [← heq]
    exact ((Equiv.subRight k).tsum_eq (fun d ↦ pXD (k, d))).symm
  have hpXD_m2 : ∀ d : ℤ, ∑' k : ℤ, pXD (k, d) = pD d := fun d ↦ by
    simp only [pXD, pD, PMF.map_apply]
    calc ∑' k : ℤ, _
        = ∑' k : ℤ, ∑' l : ℤ, if d = diffMap (k, l) then pXY (k, l) else 0 :=
          tsum_congr fun k ↦ by
            rw [_root_.tsum_prod']
            refine (tsum_eq_single k fun k' hk' ↦ ?_).trans ?_
            · exact tsum_eq_zero_iff.mpr fun l ↦ by
                split_ifs with heq
                · exact absurd (congrArg Prod.fst heq).symm hk'
                · rfl
            · refine tsum_congr fun l ↦ ?_
              have hiff : (k, d) = e (k, l) ↔ d = diffMap (k, l) := by
                simp [e, diffMap, Prod.ext_iff]
              split_ifs with h1 h2 h2
              · rfl
              · exact absurd (hiff.mp h1) h2
              · exact absurd (hiff.mpr h2) h1
              · rfl
      _ = ∑' z : ℤ × ℤ, if d = diffMap z then pXY z else 0 :=
          (_root_.tsum_prod' (f := fun z : ℤ × ℤ ↦ if d = diffMap z then pXY z else 0)).symm
      _ = _ := tsum_congr fun z ↦ by split_ifs <;> rfl
  have hXY_le_XD : pmfShannonEntropy pXY ≤ pmfShannonEntropy pX + pmfShannonEntropy pD := by
    calc pmfShannonEntropy pXY
        = pmfShannonEntropy pXD := by
          simpa [pmfRenyiEntropy_one] using (pmfRenyiEntropy_map_equiv e 1 pXY).symm
      _ ≤ pmfCrossEntropy pXD (pX.prod pD) := pmfShannonEntropy_le_pmfCrossEntropy pXD _
      _ = pmfShannonEntropy pX + pmfShannonEntropy pD :=
          pmfCrossEntropy_prod_eq pXD pX pD hpXD_m1 hpXD_m2
  let e2 : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun z ↦ (z.2, z.2 - z.1)
      invFun := fun z ↦ (z.1 - z.2, z.1)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun ⟨b, d⟩ ↦ by simp }
  let pYD : PMF (ℤ × ℤ) := pXY.map e2
  have hpYD_m1 : ∀ l : ℤ, ∑' d : ℤ, pYD (l, d) = pY l := fun l ↦ by
    rw [← hmarg2 l]
    have hsum : ∀ k : ℤ, pYD (l, l - k) = pXY (k, l) := fun k ↦ by
      rw [PMF.map_apply]
      refine (tsum_eq_single (k, l) fun ⟨a, b⟩ hab ↦ ?_).trans ?_
      · split_ifs with h1
        · have h1' : l = b ∧ l - k = b - a := Prod.ext_iff.mp h1
          exact absurd (Prod.ext (by omega) h1'.1.symm) hab
        · rfl
      · split_ifs with h1
        · rfl
        · exact absurd (by simp [e2]) h1
    have heq : (fun d : ℤ ↦ pYD (l, d)) ∘ (fun k : ℤ ↦ l - k) = fun k : ℤ ↦ pXY (k, l) := by
      ext k; exact hsum k
    rw [← heq]
    exact ((Equiv.subLeft l).tsum_eq (fun d ↦ pYD (l, d))).symm
  have hpYD_m2 : ∀ d : ℤ, ∑' l : ℤ, pYD (l, d) = pD d := fun d ↦ by
    simp only [pYD, pD, PMF.map_apply]
    calc ∑' l : ℤ, _
        = ∑' l : ℤ, ∑' k : ℤ, if d = diffMap (k, l) then pXY (k, l) else 0 :=
          tsum_congr fun l ↦ by
            rw [_root_.tsum_prod', tsum_comm]
            refine (tsum_eq_single l fun l' hl' ↦ ?_).trans ?_
            · exact tsum_eq_zero_iff.mpr fun k ↦ by
                split_ifs with heq
                · exact absurd (congrArg Prod.fst heq).symm hl'
                · rfl
            · refine tsum_congr fun k ↦ ?_
              have hiff : (l, d) = e2 (k, l) ↔ d = diffMap (k, l) := by
                simp [e2, diffMap, Prod.ext_iff]
              split_ifs with h1 h2 h2
              · rfl
              · exact absurd (hiff.mp h1) h2
              · exact absurd (hiff.mpr h2) h1
              · rfl
      _ = ∑' k : ℤ, ∑' l : ℤ, if d = diffMap (k, l) then pXY (k, l) else 0 := tsum_comm
      _ = ∑' z : ℤ × ℤ, if d = diffMap z then pXY z else 0 :=
          (_root_.tsum_prod' (f := fun z : ℤ × ℤ ↦ if d = diffMap z then pXY z else 0)).symm
      _ = _ := tsum_congr fun z ↦ by split_ifs <;> rfl
  have hXY_le_YD : pmfShannonEntropy pXY ≤ pmfShannonEntropy pY + pmfShannonEntropy pD := by
    calc pmfShannonEntropy pXY
        = pmfShannonEntropy pYD := by
          simpa [pmfRenyiEntropy_one] using (pmfRenyiEntropy_map_equiv e2 1 pXY).symm
      _ ≤ pmfCrossEntropy pYD (pY.prod pD) := pmfShannonEntropy_le_pmfCrossEntropy pYD _
      _ = pmfShannonEntropy pY + pmfShannonEntropy pD :=
          pmfCrossEntropy_prod_eq pYD pY pD hpYD_m1 hpYD_m2
  have hpD_eq : pD = ((P ⊗ₘ awgnKernel snr).map (fun p : ℝ × ℝ ↦ f p.2 - f p.1)).toPMF := by
    ext d
    have hdiff : Measurable (fun p : ℝ × ℝ ↦ f p.2 - f p.1) :=
      (hf.comp measurable_snd).sub (hf.comp measurable_fst)
    rw [PMF.map_apply, Measure.toPMF_apply, Measure.map_apply hdiff (measurableSet_singleton d)]
    have hpre : (⋃ z : ℤ × ℤ, if d = diffMap z then ({z} : Set (ℤ × ℤ)) else ∅) =
        diffMap ⁻¹' {d} := by
      ext ⟨a, b⟩; simp [diffMap, eq_comm]
    calc ∑' z : ℤ × ℤ, _
        = ∑' z : ℤ × ℤ, (μ.map h) (if d = diffMap z then {z} else ∅) :=
          tsum_congr fun z ↦ by split_ifs <;> simp [pXY, Measure.toPMF_apply]
      _ = (μ.map h) (⋃ z : ℤ × ℤ, if d = diffMap z then ({z} : Set (ℤ × ℤ)) else ∅) :=
          (measure_iUnion (fun z₁ z₂ hz ↦ by
            dsimp only [Function.onFun]; split_ifs <;> simp [hz]) fun z ↦ by
            split_ifs <;> simp).symm
      _ = (μ.map h) (diffMap ⁻¹' {d}) := by rw [hpre]
      _ = μ {p : ℝ × ℝ | f p.2 - f p.1 = d} := by
          rw [Measure.map_apply hh MeasurableSet.of_discrete]
          rfl
  let C : ℝ := 3 + 4 * Real.sqrt 2 * (1 - Real.exp (-1 / 16))⁻¹
  have hpD_le : pmfShannonEntropy pD ≤ ENNReal.ofReal C :=
    hpD_eq ▸ diff_shannon_entropy_le_universal P hsnr
  have hpX_eq :
      pmfShannonEntropy pX = renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P := by
    rw [renyiEntropyRV_uniformQuantizer_eq hm_pos,
      renyiEntropyRV_eq_pmfRenyiEntropy_toPMF (ENNReal.ofReal 1) hf P, ENNReal.ofReal_one,
      pmfRenyiEntropy_one]
  have hpX_lt : pmfShannonEntropy pX < ∞ := by
    rw [hpX_eq]
    have hfl' : renyiEntropyRV (ENNReal.ofReal 1) Int.floor P < ∞ := by
      change renyiEntropyRV 1 ((Int.cast : ℤ → ℝ) ∘ Int.floor) P < ∞ at hfl
      rw [renyiEntropyRV_comp_of_injective Int.cast_injective] at hfl
      simpa using hfl
    exact (renyiEntropyRV_uniformQuantizer_le_floor_add_log hm_pos one_pos P).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hfl', ENNReal.ofReal_lt_top⟩)
  have hpD_lt : pmfShannonEntropy pD < ∞ := hpD_le.trans_lt ENNReal.ofReal_lt_top
  have hpXY_lt : pmfShannonEntropy pXY < ∞ :=
    hXY_le_XD.trans_lt (ENNReal.add_lt_top.mpr ⟨hpX_lt, hpD_lt⟩)
  have hpY_lt : pmfShannonEntropy pY < ∞ := by
    have h : pmfShannonEntropy (pXY.map Prod.snd) ≤ pmfShannonEntropy pXY :=
      pmfShannonEntropy_map_le pXY Prod.snd
    have hpY_eq : pXY.map Prod.snd = pY := by
      ext l
      rw [PMF.map_apply, ← hmarg2 l, _root_.tsum_prod']
      refine tsum_congr fun k ↦ ?_
      refine (tsum_eq_single l fun l' hl' ↦ ?_).trans ?_
      · split_ifs with heq
        · exact absurd heq.symm hl'
        · rfl
      · split_ifs with heq
        · rfl
        · exact absurd rfl heq
    rw [hpY_eq] at h
    exact h.trans_lt hpXY_lt
  have hmi_lt : awgnAlphaMI 1 P snr < ∞ := awgnAlphaMI_one_lt_top_of_floor_lt_top P hsnr_pos hfl
  have hkl_lt : klDiv pXY.toMeasure (pX.prod pY).toMeasure < ∞ := hkl_le.trans_lt hmi_lt
  have hcross_tr := congrArg ENNReal.toReal hcross
  rw [ENNReal.toReal_add hpX_lt.ne hpY_lt.ne, ENNReal.toReal_add hpXY_lt.ne hkl_lt.ne] at hcross_tr
  have hXY_tr := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hpY_lt, hpD_lt⟩).ne hXY_le_YD
  rw [ENNReal.toReal_add hpY_lt.ne hpD_lt.ne] at hXY_tr
  have hpD_tr : (pmfShannonEntropy pD).toReal ≤ C := by
    simpa [ENNReal.toReal_ofReal (by
      have : Real.exp (-1 / 16) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      positivity : 0 ≤ C)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hpD_le
  have hkl_tr := ENNReal.toReal_mono hmi_lt.ne hkl_le
  rw [hpX_eq] at hcross_tr
  dsimp only [C] at hpD_tr
  linarith

/-- **Wu–Verdú high-SNR theorem ($\alpha = 1$)**: for any Borel probability measure `P` with finite
Shannon information dimension `HasRenyiInfoDim 1 P d`,
$\lim_{\mathrm{snr} \to \infty} \frac{I_1(\mathsf{X}; \mathrm{snr})}{\frac{1}{2}\log \mathrm{snr}}
= d$. Proved directly under standard Lean axioms. -/
theorem tendsto_awgnAlphaMI_one_div_half_log_of_hasRenyiInfoDim (P : Measure ℝ)
    [IsProbabilityMeasure P] {d : ℝ} (hd : HasRenyiInfoDim 1 P d) :
    Tendsto (fun snr : ℝ ↦ (awgnAlphaMI 1 P snr).toReal / ((1 / 2) * Real.log snr))
      atTop (𝓝 d) := by
  have hfl_int : renyiEntropyRV 1 (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞ := by
    simpa using renyiEntropyRV_floor_lt_top_of_lowerRenyiInfoDim_lt_top P one_pos
      (hd.lowerRenyiInfoDim_eq ▸ EReal.coe_lt_top d)
  have hq_tend : Tendsto (fun m : ℕ ↦
      (renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer m) P).toReal / Real.log (m : ℝ))
      atTop (𝓝 d) := by
    have hE := (hasRenyiInfoDim_iff_tendsto_uniformQuantizer P one_pos).mp hd
    refine tendsto_real_of_ereal (hE.congr' ((eventually_ge_atTop 2).mono fun m hm ↦ ?_))
    have hfl' : renyiEntropyRV (ENNReal.ofReal 1) Int.floor P < ∞ := by
      change renyiEntropyRV 1 ((Int.cast : ℤ → ℝ) ∘ Int.floor) P < ∞ at hfl_int
      rw [renyiEntropyRV_comp_of_injective Int.cast_injective] at hfl_int
      simpa using hfl_int
    have hm_pos : 0 < m := Nat.lt_of_lt_of_le (by omega) hm
    have hm_fin := (renyiEntropyRV_uniformQuantizer_le_floor_add_log hm_pos one_pos P).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hfl', ENNReal.ofReal_lt_top⟩)
    exact ereal_coe_ennreal_div_coe hm_fin.ne _
  have hm_tend : Tendsto (fun snr : ℝ ↦ ⌈Real.sqrt snr⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_id)
  have hlog_ratio : Tendsto (fun snr : ℝ ↦
      Real.log (⌈Real.sqrt snr⌉₊ : ℝ) / ((1 / 2) * Real.log snr)) atTop (𝓝 1) := by
    have hlo : ∀ᶠ snr : ℝ in atTop, (1 : ℝ) ≤
        Real.log (⌈Real.sqrt snr⌉₊ : ℝ) / ((1 / 2) * Real.log snr) :=
      (eventually_ge_atTop 4).mono fun snr hsnr ↦ by
        have hsnr_pos : 0 < snr := by linarith
        have hlog_pos : 0 < (1 / 2) * Real.log snr :=
          mul_pos (by norm_num) (Real.log_pos (by linarith))
        have hsqrt_le : Real.sqrt snr ≤ (⌈Real.sqrt snr⌉₊ : ℝ) := Nat.le_ceil _
        have hlog_le : (1 / 2) * Real.log snr ≤ Real.log (⌈Real.sqrt snr⌉₊ : ℝ) := by
          have hhalf : (1 / 2) * Real.log snr = Real.log (Real.sqrt snr) := by
            rw [Real.log_sqrt hsnr_pos.le]; ring
          rw [hhalf]
          exact Real.log_le_log (Real.sqrt_pos.mpr hsnr_pos) hsqrt_le
        exact (one_le_div₀ hlog_pos).mpr hlog_le
    have hhi : ∀ᶠ snr : ℝ in atTop,
        Real.log (⌈Real.sqrt snr⌉₊ : ℝ) / ((1 / 2) * Real.log snr) ≤
          1 + Real.log 2 / ((1 / 2) * Real.log snr) :=
      (eventually_ge_atTop 4).mono fun snr hsnr ↦ by
        have hsnr_pos : 0 < snr := by linarith
        have hlog_pos : 0 < (1 / 2) * Real.log snr :=
          mul_pos (by norm_num) (Real.log_pos (by linarith))
        have hsq_ge2 : 2 ≤ Real.sqrt snr := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
        have hm_pos : (0 : ℝ) < (⌈Real.sqrt snr⌉₊ : ℝ) :=
          Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by linarith))
        have hm_lt : (⌈Real.sqrt snr⌉₊ : ℝ) ≤ 2 * Real.sqrt snr := by
          have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.sqrt snr); linarith
        have hlog_le : Real.log (⌈Real.sqrt snr⌉₊ : ℝ) ≤
            (1 / 2) * Real.log snr + Real.log 2 := by
          calc Real.log (⌈Real.sqrt snr⌉₊ : ℝ)
              ≤ Real.log (2 * Real.sqrt snr) := Real.log_le_log hm_pos hm_lt
            _ = Real.log 2 + Real.log (Real.sqrt snr) :=
                Real.log_mul two_ne_zero (Real.sqrt_pos.mpr hsnr_pos).ne'
            _ = (1 / 2) * Real.log snr + Real.log 2 := by rw [Real.log_sqrt hsnr_pos.le]; ring
        rw [one_add_div hlog_pos.ne']
        exact div_le_div_of_nonneg_right hlog_le hlog_pos.le
    have ht_hi :
        Tendsto (fun snr : ℝ ↦ 1 + Real.log 2 / ((1 / 2) * Real.log snr)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := Real.log 2)).div_atTop
        ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mpr
          Real.tendsto_log_atTop))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_hi hlo hhi
  have hmain_tend : Tendsto (fun snr : ℝ ↦
      ((renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer ⌈Real.sqrt snr⌉₊) P).toReal /
        Real.log (⌈Real.sqrt snr⌉₊ : ℝ)) *
        (Real.log (⌈Real.sqrt snr⌉₊ : ℝ) / ((1 / 2) * Real.log snr))) atTop (𝓝 d) := by
    simpa using (hq_tend.comp hm_tend).mul hlog_ratio
  let C : ℝ := 3 + 4 * Real.sqrt 2 * (1 - Real.exp (-1 / 16))⁻¹
  have hev_lo : ∀ᶠ snr : ℝ in atTop,
      ((renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer ⌈Real.sqrt snr⌉₊) P).toReal /
          Real.log (⌈Real.sqrt snr⌉₊ : ℝ)) *
          (Real.log (⌈Real.sqrt snr⌉₊ : ℝ) / ((1 / 2) * Real.log snr)) -
        C / ((1 / 2) * Real.log snr) ≤
      (awgnAlphaMI 1 P snr).toReal / ((1 / 2) * Real.log snr) :=
    (eventually_ge_atTop 4).mono fun snr hsnr ↦ by
      have hlog_pos : 0 < (1 / 2) * Real.log snr :=
        mul_pos (by norm_num) (Real.log_pos (by linarith))
      have hsq_ge2 : 2 ≤ Real.sqrt snr := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
      have hm2R : (2 : ℝ) ≤ (⌈Real.sqrt snr⌉₊ : ℝ) := hsq_ge2.trans (Nat.le_ceil _)
      have hlogm_ne : Real.log (⌈Real.sqrt snr⌉₊ : ℝ) ≠ 0 :=
        (Real.log_pos (by linarith)).ne'
      have hcancel :
          ((renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer ⌈Real.sqrt snr⌉₊) P).toReal /
              Real.log (⌈Real.sqrt snr⌉₊ : ℝ)) *
              (Real.log (⌈Real.sqrt snr⌉₊ : ℝ) / ((1 / 2) * Real.log snr)) =
            (renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer ⌈Real.sqrt snr⌉₊) P).toReal /
              ((1 / 2) * Real.log snr) := by
        field_simp [hlogm_ne, hlog_pos.ne']
      rw [hcancel, ← sub_div]
      exact div_le_div_of_nonneg_right (awgnAlphaMI_one_ge_quantizer_sub P hsnr hfl_int)
        hlog_pos.le
  have hev_hi : ∀ᶠ snr : ℝ in atTop,
      (awgnAlphaMI 1 P snr).toReal / ((1 / 2) * Real.log snr) ≤
        ((renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer ⌈Real.sqrt snr⌉₊) P).toReal /
            Real.log (⌈Real.sqrt snr⌉₊ : ℝ)) *
            (Real.log (⌈Real.sqrt snr⌉₊ : ℝ) / ((1 / 2) * Real.log snr)) +
          (1 / 8 : ℝ) / ((1 / 2) * Real.log snr) :=
    (eventually_ge_atTop 4).mono fun snr hsnr ↦ by
      have hsnr_pos : 0 < snr := by linarith
      have hlog_pos : 0 < (1 / 2) * Real.log snr :=
        mul_pos (by norm_num) (Real.log_pos (by linarith))
      have hsq_ge2 : 2 ≤ Real.sqrt snr := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
      have hm2R : (2 : ℝ) ≤ (⌈Real.sqrt snr⌉₊ : ℝ) := hsq_ge2.trans (Nat.le_ceil _)
      have hm2 : 2 ≤ ⌈Real.sqrt snr⌉₊ := by exact_mod_cast hm2R
      have hm_pos : 0 < ⌈Real.sqrt snr⌉₊ := by omega
      have hlogm_ne : Real.log (⌈Real.sqrt snr⌉₊ : ℝ) ≠ 0 :=
        (Real.log_pos (by linarith)).ne'
      have hsnr_m : snr / (8 * (⌈Real.sqrt snr⌉₊ : ℝ) ^ 2) ≤ 1 / 8 := by
        have hsq : snr ≤ (⌈Real.sqrt snr⌉₊ : ℝ) ^ 2 := by
          calc snr = (Real.sqrt snr) ^ 2 := (Real.sq_sqrt hsnr_pos.le).symm
            _ ≤ (⌈Real.sqrt snr⌉₊ : ℝ) ^ 2 :=
                sq_le_sq' (by linarith [Real.sqrt_nonneg snr, hm2R]) (Nat.le_ceil _)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hmi_le := (awgnAlphaMI_one_le_quantizer_add P hsnr_pos hm_pos).trans
        (add_le_add (ENNReal.ofReal_le_ofReal hsnr_m) le_rfl)
      have hm_fin :
          renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer ⌈Real.sqrt snr⌉₊) P < ∞ := by
        have hfl' : renyiEntropyRV (ENNReal.ofReal 1) Int.floor P < ∞ := by
          change renyiEntropyRV 1 ((Int.cast : ℤ → ℝ) ∘ Int.floor) P < ∞ at hfl_int
          rw [renyiEntropyRV_comp_of_injective Int.cast_injective] at hfl_int
          simpa using hfl_int
        exact (renyiEntropyRV_uniformQuantizer_le_floor_add_log hm_pos one_pos P).trans_lt
          (ENNReal.add_lt_top.mpr ⟨hfl', ENNReal.ofReal_lt_top⟩)
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hm_fin.ne⟩) hmi_le
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hm_fin.ne,
        ENNReal.toReal_ofReal (by norm_num)] at htr
      have hcancel :
          ((renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer ⌈Real.sqrt snr⌉₊) P).toReal /
              Real.log (⌈Real.sqrt snr⌉₊ : ℝ)) *
              (Real.log (⌈Real.sqrt snr⌉₊ : ℝ) / ((1 / 2) * Real.log snr)) =
            (renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer ⌈Real.sqrt snr⌉₊) P).toReal /
              ((1 / 2) * Real.log snr) := by
        field_simp [hlogm_ne, hlog_pos.ne']
      rw [hcancel, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
  have ht_lo : Tendsto (fun snr : ℝ ↦
      ((renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer ⌈Real.sqrt snr⌉₊) P).toReal /
          Real.log (⌈Real.sqrt snr⌉₊ : ℝ)) *
          (Real.log (⌈Real.sqrt snr⌉₊ : ℝ) / ((1 / 2) * Real.log snr)) -
        C / ((1 / 2) * Real.log snr)) atTop (𝓝 d) := by
    simpa using hmain_tend.sub ((tendsto_const_nhds (x := C)).div_atTop
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mpr
        Real.tendsto_log_atTop))
  have ht_hi : Tendsto (fun snr : ℝ ↦
      ((renyiEntropyRV (ENNReal.ofReal 1) (uniformQuantizer ⌈Real.sqrt snr⌉₊) P).toReal /
          Real.log (⌈Real.sqrt snr⌉₊ : ℝ)) *
          (Real.log (⌈Real.sqrt snr⌉₊ : ℝ) / ((1 / 2) * Real.log snr)) +
        (1 / 8 : ℝ) / ((1 / 2) * Real.log snr)) atTop (𝓝 d) := by
    simpa using hmain_tend.add ((tendsto_const_nhds (x := (1 / 8 : ℝ))).div_atTop
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mpr
        Real.tendsto_log_atTop))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_hi hev_lo hev_hi

/-! ### Corollary 3: Sharp High-SNR Phase Transition -/

/-- **Corollary 3 (`1 < α`)**: for `α > 1`, an absolutely
continuous `P_C ≪ volume` with $H_{1/\alpha}(\lfloor \mathsf{X}_C \rfloor) < \infty$, a discrete
`P_D` with $H_{1/\alpha}(\mathsf{X}_D) < \infty$, and `ρ ∈ [0, 1]`, the mixture
$P = (1 - \rho) P_C + \rho P_D$ satisfies $d_{1/\alpha}(P) = \mathbbm{1}_{\{\rho < 1\}}$ and
$\lim_{\mathrm{snr} \to \infty} I_\alpha(P; \mathrm{snr}) / (\frac{1}{2}\log \mathrm{snr}) =
\mathbbm{1}_{\{\rho < 1\}}$. -/
theorem tendsto_awgnAlphaMI_div_half_log_ac_discrete_mixture_of_one_lt
    (P_C P_D : Measure ℝ) [IsProbabilityMeasure P_C] [IsProbabilityMeasure P_D]
    (hC_ac : P_C ≪ volume) (hD_diff : P_D.diffusePart = 0) {α ρ : ℝ} (hα : 1 < α)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hC_fl : renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P_C < ∞)
    (hD_fin : renyiEntropyRV (ENNReal.ofReal (1 / α)) id P_D < ∞) :
    let P : Measure ℝ := ENNReal.ofReal (1 - ρ) • P_C + ENNReal.ofReal ρ • P_D
    HasRenyiInfoDim (1 / α) P (if ρ < 1 then 1 else 0) ∧
      Tendsto (fun snr : ℝ ↦ (awgnAlphaMI α P snr).toReal / ((1 / 2) * Real.log snr))
        atTop (𝓝 (if ρ < 1 then 1 else 0)) := by
  intro P
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_mixture hρ0 hρ1
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < 1 / α := one_div_pos.mpr hα0
  have hβ1 : 1 / α < 1 := by simpa using one_div_lt_one_div_of_lt zero_lt_one hα
  have hdC : HasRenyiInfoDim (1 / α) P_C 1 :=
    hasRenyiInfoDim_one_of_ac_of_le_one P_C hC_ac hβ0 hβ1.le hC_fl
  have hdD : HasRenyiInfoDim (1 / α) P_D 0 :=
    hasRenyiInfoDim_zero_of_diffusePart_eq_zero P_D hD_diff hβ0 hD_fin
  have hdim : HasRenyiInfoDim (1 / α) P (if ρ < 1 then 1 else 0) := by
    rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
    · simpa [P] using hdC
    · rcases eq_or_lt_of_le hρ1 with rfl | hρ_lt
      · simpa [P] using hdD
      · simpa [P, hρ_lt] using
          hasRenyiInfoDim_mixture_of_lt_one P_C P_D hβ0 hβ1 hρ_pos hρ_lt hdC hdD
  exact ⟨hdim, tendsto_awgnAlphaMI_toReal_div_half_log_of_hasRenyiInfoDim P hα0 hα.ne' hdim⟩

/-- **Corollary 3 (`0 < α < 1`, `0 < ρ ≤ 1`, unconditional)**:
for `0 < α < 1` and `0 < ρ ≤ 1`, any probability measure `P_C` (without requiring
$H_{1/\alpha}(\lfloor \mathsf{X}_C \rfloor) < \infty$ or $L^{1/\alpha}$ density integrability)
and any purely atomic `P_D` (`P_D.diffusePart = 0`, without requiring $H_{1/\alpha}(\mathsf{X}_D) <
\infty$) give $d_{1/\alpha}(P) = 0$ and $\lim_{\mathrm{snr} \to \infty} I_\alpha(P; \mathrm{snr}) /
(\frac{1}{2}\log \mathrm{snr}) = 0$. -/
theorem tendsto_awgnAlphaMI_div_half_log_ac_discrete_mixture_of_lt_one_of_pos
    (P_C P_D : Measure ℝ) [IsProbabilityMeasure P_C] [IsProbabilityMeasure P_D]
    (hD_diff : P_D.diffusePart = 0) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    let P : Measure ℝ := ENNReal.ofReal (1 - ρ) • P_C + ENNReal.ofReal ρ • P_D
    HasRenyiInfoDim (1 / α) P 0 ∧
      Tendsto (fun snr : ℝ ↦ (awgnAlphaMI α P snr).toReal / ((1 / 2) * Real.log snr))
        atTop (𝓝 0) := by
  intro P
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_mixture hρ0.le hρ1
  let β : ℝ := 1 / α
  have hβ1 : 1 < β := one_lt_one_div hα0 hα1
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hD_fin : renyiEntropyRV (ENNReal.ofReal β) id P_D < ∞ :=
    renyiEntropyRV_lt_top_of_one_lt (ENNReal.one_lt_ofReal.mpr hβ1) id P_D
  have hdD : HasRenyiInfoDim β P_D 0 :=
    hasRenyiInfoDim_zero_of_diffusePart_eq_zero P_D hD_diff hβ0 hD_fin
  have hD_tend : Tendsto (fun m : ℕ ↦
      (renyiEntropyRV (ENNReal.ofReal β) (uniformQuantizer m) P_D).toReal / Real.log (m : ℝ))
      atTop (𝓝 0) := by
    have ht := (hasRenyiInfoDim_iff_tendsto_uniformQuantizer P_D hβ0).mp hdD
    refine tendsto_real_of_ereal (ht.congr' ((eventually_ge_atTop 2).mono fun m _ ↦ ?_))
    exact ereal_coe_ennreal_div_coe
      (renyiEntropyRV_lt_top_of_one_lt (ENNReal.one_lt_ofReal.mpr hβ1) _ P_D).ne _
  let c : ℝ := (β - 1)⁻¹ * (β * (-Real.log ρ))
  have hc_nn : 0 ≤ c := mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hβ1).le)
    (mul_nonneg hβ0.le (neg_nonneg.mpr (Real.log_nonpos hρ0.le hρ1)))
  have hle_m : ∀ m : ℕ, 2 ≤ m →
      (renyiEntropyRV (ENNReal.ofReal β) (uniformQuantizer m) P).toReal ≤
        (renyiEntropyRV (ENNReal.ofReal β) (uniformQuantizer m) P_D).toReal + c := fun m hm ↦ by
    have hm_pos : 0 < m := by omega
    let q : PMF ℤ := ⟨fun k ↦ P {x : ℝ | ⌊(m : ℝ) * x⌋ = k},
      hasSum_fiber_of_countable (Int.measurable_floor.comp (measurable_const.mul measurable_id)) P⟩
    let qD : PMF ℤ := ⟨fun k ↦ P_D {x : ℝ | ⌊(m : ℝ) * x⌋ = k},
      hasSum_fiber_of_countable
        (Int.measurable_floor.comp (measurable_const.mul measurable_id)) P_D⟩
    have hq_eq : renyiEntropyRV (ENNReal.ofReal β) (uniformQuantizer m) P =
        pmfRenyiEntropy (ENNReal.ofReal β) q := by
      rw [renyiEntropyRV_uniformQuantizer_eq hm_pos]; exact renyiEntropyRV_of_hasSum _ q.2
    have hqD_eq : renyiEntropyRV (ENNReal.ofReal β) (uniformQuantizer m) P_D =
        pmfRenyiEntropy (ENNReal.ofReal β) qD := by
      rw [renyiEntropyRV_uniformQuantizer_eq hm_pos]; exact renyiEntropyRV_of_hasSum _ qD.2
    have hS_ge : ENNReal.ofReal ρ ^ β * (∑' k : ℤ, qD k ^ β) ≤ ∑' k : ℤ, q k ^ β := by
      rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun k ↦ ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hβ0.le]
      refine ENNReal.rpow_le_rpow ?_ hβ0.le
      change ENNReal.ofReal ρ * P_D {x : ℝ | ⌊(m : ℝ) * x⌋ = k} ≤ P {x : ℝ | ⌊(m : ℝ) * x⌋ = k}
      simp only [P, add_apply, smul_apply, smul_eq_mul]
      exact le_add_self
    have hS_pos : ∀ (r : PMF ℤ), 0 < ∑' k : ℤ, r k ^ β := fun r ↦ by
      obtain ⟨k0, hk0⟩ := r.support_nonempty
      exact (ENNReal.rpow_pos ((r.apply_pos_iff k0).mpr hk0) (r.apply_ne_top k0)).trans_le
        (le_tsum (fun k ↦ r k ^ β) k0)
    have hS_le1 : ∀ (r : PMF ℤ), ∑' k : ℤ, r k ^ β ≤ 1 := fun r ↦
      r.tsum_coe ▸ tsum_le_tsum fun k ↦ by
        simpa using ENNReal.rpow_le_rpow_of_exponent_ge (r.coe_le_one k) hβ1.le
    have hS_ne : (∑' k : ℤ, q k ^ β) ≠ ∞ := ((hS_le1 q).trans_lt ENNReal.one_lt_top).ne
    have hSD_ne : (∑' k : ℤ, qD k ^ β) ≠ ∞ := ((hS_le1 qD).trans_lt ENNReal.one_lt_top).ne
    have htr_le : ρ ^ β * (∑' k : ℤ, qD k ^ β).toReal ≤ (∑' k : ℤ, q k ^ β).toReal := by
      have h := ENNReal.toReal_mono hS_ne hS_ge
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hρ0.le] at h
    have hSD_pos : 0 < (∑' k : ℤ, qD k ^ β).toReal := ENNReal.toReal_pos (hS_pos qD).ne' hSD_ne
    have hS_posR : 0 < (∑' k : ℤ, q k ^ β).toReal := ENNReal.toReal_pos (hS_pos q).ne' hS_ne
    have hlog_le := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hρ0 β) hSD_pos) htr_le
    rw [Real.log_mul (Real.rpow_pos_of_pos hρ0 β).ne' hSD_pos.ne', Real.log_rpow hρ0] at hlog_le
    have hpmf_toReal : ∀ (r : PMF ℤ), (∑' k : ℤ, r k ^ β ≤ 1) →
        (pmfRenyiEntropy (ENNReal.ofReal β) r).toReal =
          (1 - β)⁻¹ * Real.log (∑' k : ℤ, r k ^ β).toReal := fun r hr1 ↦ by
      have hr_ne : (∑' k : ℤ, r k ^ β) ≠ ∞ := (hr1.trans_lt ENNReal.one_lt_top).ne
      have hnn : 0 ≤ (1 - β)⁻¹ * Real.log (∑' k : ℤ, r k ^ β).toReal :=
        mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hβ1.le))
          (Real.log_nonpos ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top hr1))
      rw [pmfRenyiEntropy_of_ne (ENNReal.ofReal_pos.mpr hβ0).ne'
          (fun heq ↦ hβ1.ne' (by simpa [hβ0.le] using congrArg ENNReal.toReal heq))
          ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hβ0.le, ENNReal.log_pos_real (hS_pos r).ne' hr_ne,
        ← EReal.coe_mul, EReal.real_coe_toENNReal, ENNReal.toReal_ofReal hnn]
    rw [hq_eq, hqD_eq, hpmf_toReal q (hS_le1 q), hpmf_toReal qD (hS_le1 qD)]
    have hmul := mul_le_mul_of_nonpos_left hlog_le (inv_lt_zero.mpr (sub_neg.mpr hβ1)).le
    have hrew : (1 - β)⁻¹ * (β * Real.log ρ) = c := by
      dsimp only [c]; field_simp [(sub_pos.mpr hβ1).ne', (sub_neg.mpr hβ1).ne]; ring
    linarith
  have hq_tend : Tendsto (fun m : ℕ ↦
      (renyiEntropyRV (ENNReal.ofReal β) (uniformQuantizer m) P).toReal / Real.log (m : ℝ))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hD_tend.add ((tendsto_const_nhds (x := c)).div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
      ((eventually_ge_atTop 2).mono fun m hm ↦ div_nonneg ENNReal.toReal_nonneg
        (Real.log_pos (by exact_mod_cast hm)).le)
      ((eventually_ge_atTop 2).mono fun m hm ↦ by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (hle_m m hm) (Real.log_pos (by exact_mod_cast hm)).le)
  have hdim : HasRenyiInfoDim (1 / α) P 0 := by
    rw [hasRenyiInfoDim_iff_tendsto_uniformQuantizer P hβ0]
    refine (continuous_coe_real_ereal.continuousAt.tendsto.comp hq_tend).congr'
      ((eventually_ge_atTop 2).mono fun m _ ↦ ?_)
    exact (ereal_coe_ennreal_div_coe
      (renyiEntropyRV_lt_top_of_one_lt (ENNReal.one_lt_ofReal.mpr hβ1) _ P).ne _).symm
  exact ⟨hdim, tendsto_awgnAlphaMI_toReal_div_half_log_of_hasRenyiInfoDim P hα0 hα1.ne hdim⟩

/-- **Corollary 3 (`0 < α < 1`, `ρ = 0`, Csiszár $L^{1/\alpha}$ repair)**: if `0 < α < 1`, `P_C
≪ volume`, and
$\int_{\mathbb{R}} (dP_C / d\mathrm{Leb})^{1/\alpha}\,dx < \infty$, then
$d_{1/\alpha}(P_C) = 1$ and $\lim_{\mathrm{snr} \to \infty} I_\alpha(P_C; \mathrm{snr}) /
(\frac{1}{2}\log \mathrm{snr}) = 1$. -/
theorem tendsto_awgnAlphaMI_div_half_log_of_ac_of_lt_one (P_C : Measure ℝ)
    [IsProbabilityMeasure P_C] (hC_ac : P_C ≪ volume) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hLp : (∫⁻ x, (P_C.rnDeriv volume x) ^ (1 / α) ∂volume) < ∞) :
    HasRenyiInfoDim (1 / α) P_C 1 ∧
      Tendsto (fun snr : ℝ ↦ (awgnAlphaMI α P_C snr).toReal / ((1 / 2) * Real.log snr))
        atTop (𝓝 1) := by
  have hβ1 : 1 < 1 / α := one_lt_one_div hα0 hα1
  have hfl : renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P_C < ∞ := by
    change renyiEntropyRV (ENNReal.ofReal (1 / α)) ((Int.cast : ℤ → ℝ) ∘ Int.floor) P_C < ∞
    rw [renyiEntropyRV_comp_of_injective Int.cast_injective]
    exact renyiEntropyRV_lt_top_of_one_lt (ENNReal.one_lt_ofReal.mpr hβ1) Int.floor P_C
  have hdim : HasRenyiInfoDim (1 / α) P_C 1 :=
    hasRenyiInfoDim_one_of_ac_of_one_lt P_C hC_ac hβ1 hfl hLp
  exact ⟨hdim, tendsto_awgnAlphaMI_toReal_div_half_log_of_hasRenyiInfoDim P_C hα0 hα1.ne hdim⟩

/-- **Corollary 3 (`0 < α < 1`, full `ρ ∈ [0, 1]` branch with $L^{1/\alpha}$ repair)**: for `0 <
α < 1`, `P_C ≪ volume`, `P_D.diffusePart = 0`,
`0 ≤ ρ ≤ 1`, and $\int_{\mathbb{R}} (dP_C / d\mathrm{Leb})^{1/\alpha}\,dx < \infty$,
$d_{1/\alpha}(P) = \mathbbm{1}_{\{\rho = 0\}}$ and $\lim_{\mathrm{snr} \to \infty}
I_\alpha(P; \mathrm{snr}) / (\frac{1}{2}\log \mathrm{snr}) = \mathbbm{1}_{\{\rho = 0\}}$. -/
theorem tendsto_awgnAlphaMI_div_half_log_ac_discrete_mixture_of_lt_one
    (P_C P_D : Measure ℝ) [IsProbabilityMeasure P_C] [IsProbabilityMeasure P_D]
    (hC_ac : P_C ≪ volume) (hD_diff : P_D.diffusePart = 0) {α ρ : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hLp : (∫⁻ x, (P_C.rnDeriv volume x) ^ (1 / α) ∂volume) < ∞) :
    let P : Measure ℝ := ENNReal.ofReal (1 - ρ) • P_C + ENNReal.ofReal ρ • P_D
    HasRenyiInfoDim (1 / α) P (if ρ = 0 then 1 else 0) ∧
      Tendsto (fun snr : ℝ ↦ (awgnAlphaMI α P snr).toReal / ((1 / 2) * Real.log snr))
        atTop (𝓝 (if ρ = 0 then 1 else 0)) := by
  intro P
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · simpa [P] using tendsto_awgnAlphaMI_div_half_log_of_ac_of_lt_one P_C hC_ac hα0 hα1 hLp
  · simpa [P, hρ_pos.ne'] using
      tendsto_awgnAlphaMI_div_half_log_ac_discrete_mixture_of_lt_one_of_pos
        P_C P_D hD_diff hα0 hα1 hρ_pos hρ1

/-- **Counterexample for Corollary 3 (`0 < α < 1`, `ρ = 0` without $L^{1/\alpha}$ integrability)**:
for every `α ∈ (0, 1)`, there exists a Borel probability measure `P ≪ volume` supported on
`[-1, 1]` with `Integrable id P`, `∫ x, x ∂P = 0`, finite floor entropy
$H_{1/\alpha}(\lfloor \mathsf{X} \rfloor) < \infty$, and
$\limsup_{\mathrm{snr} \to \infty} \frac{I_\alpha(P; \mathrm{snr})}{\frac{1}{2}\log \mathrm{snr}}
\le \frac{1}{2}$, so the high-SNR ratio fails to converge to `1`. -/
theorem exists_ac_zero_mean_limsup_awgnAlphaMI_div_half_log_le_half_of_lt_one
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P ≪ volume ∧ Integrable id P ∧
      (∫ x, x ∂P = 0) ∧
      renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P < ∞ ∧
      Filter.limsup
          (fun snr : ℝ ↦ (awgnAlphaMI α P snr : EReal) / (((1 / 2) * Real.log snr : ℝ) : EReal))
          atTop ≤ ((1 / 2 : ℝ) : EReal) ∧
      ¬ Tendsto (fun snr : ℝ ↦ (awgnAlphaMI α P snr).toReal / ((1 / 2) * Real.log snr))
          atTop (𝓝 1) := by
  obtain ⟨P, hP_prob, hP_ac, hid, hmean, hfl, hup, _⟩ :=
    exists_ac_zero_mean_floor_lt_top_upperRenyiInfoDim_lt_one (one_lt_one_div hα0 hα1)
  have hlim_eq : Filter.limsup
      (fun snr : ℝ ↦ (awgnAlphaMI α P snr : EReal) / (((1 / 2) * Real.log snr : ℝ) : EReal))
      atTop ≤ ((1 / 2 : ℝ) : EReal) :=
    (limsup_awgnAlphaMI_div_half_log_eq_upperRenyiInfoDim P hα0 hα1.ne).symm ▸ hup
  refine ⟨P, hP_prob, hP_ac, hid, hmean, hfl, hlim_eq, fun htend ↦ ?_⟩
  have hE : Tendsto
      (fun snr : ℝ ↦ (awgnAlphaMI α P snr : EReal) / (((1 / 2) * Real.log snr : ℝ) : EReal))
      atTop (𝓝 (1 : EReal)) := by
    refine (continuous_coe_real_ereal.continuousAt.tendsto.comp htend).congr'
      ((eventually_gt_atTop 1).mono fun snr hsnr ↦ ?_)
    have hsnr0 : 0 < snr := zero_lt_one.trans hsnr
    let ε : ℝ := (Real.sqrt snr)⁻¹
    have hε0 : 0 < ε := inv_pos.mpr (Real.sqrt_pos.mpr hsnr0)
    have hε_sq : (ε ^ 2)⁻¹ = snr := by dsimp [ε]; rw [inv_pow, Real.sq_sqrt hsnr0.le, inv_inv]
    have hg_fin : awgnAlphaMI α P snr < ∞ :=
      hε_sq ▸ (uniformAlphaMI_lt_top_of_floor_lt_top P hα0 hα1.ne hε0 hfl).2.2
    exact (ereal_coe_ennreal_div_coe hg_fin.ne _).symm
  have h1_le : ((1 : ℝ) : EReal) ≤ ((1 / 2 : ℝ) : EReal) := by
    rwa [hE.limsup_eq] at hlim_eq
  rw [EReal.coe_le_coe_iff] at h1_le; norm_num at h1_le

/-- **Corollary 3 (`α = 1`)**: for `P_C ≪ volume`,
`P_D.diffusePart = 0`, `renyiEntropyRV 1 (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P_C < ∞`,
`renyiEntropyRV 1 id P_D < ∞`, and `0 ≤ ρ ≤ 1`, the mixture $P = (1 - \rho) P_C + \rho P_D$
satisfies $d_1(P) = 1 - \rho$ and $\lim_{\mathrm{snr} \to \infty} I_1(P; \mathrm{snr}) /
(\frac{1}{2}\log \mathrm{snr}) = 1 - \rho$. -/
theorem tendsto_awgnAlphaMI_one_div_half_log_ac_discrete_mixture
    (P_C P_D : Measure ℝ) [IsProbabilityMeasure P_C] [IsProbabilityMeasure P_D]
    (hC_ac : P_C ≪ volume) (hD_diff : P_D.diffusePart = 0)
    (hC_fl : renyiEntropyRV 1 (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P_C < ∞)
    (hD_fin : renyiEntropyRV 1 id P_D < ∞) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    let P : Measure ℝ := ENNReal.ofReal (1 - ρ) • P_C + ENNReal.ofReal ρ • P_D
    HasRenyiInfoDim 1 P (1 - ρ) ∧
      Tendsto (fun snr : ℝ ↦ (awgnAlphaMI 1 P snr).toReal / ((1 / 2) * Real.log snr))
        atTop (𝓝 (1 - ρ)) := by
  intro P
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_mixture hρ0 hρ1
  have hdim : HasRenyiInfoDim 1 P (1 - ρ) :=
    hasRenyiInfoDim_one_ac_discrete_mixture P_C P_D hC_ac hD_diff hC_fl hD_fin hρ0 hρ1
  exact ⟨hdim, tendsto_awgnAlphaMI_one_div_half_log_of_hasRenyiInfoDim P hdim⟩

/-- **Unified Corollary 3** across all $\alpha > 0$ and
$\rho \in [0, 1]$: under the standing hypotheses for each regime (with only the sharp $L^{1/\alpha}$
density integrability assumption at $\alpha \in (0, 1), \rho = 0$ and no entropy or $L^{1/\alpha}$
assumption at $\alpha \in (0, 1), \rho > 0$), $P = (1 - \rho) P_C + \rho P_D$ has
$d_{1/\alpha}(P) = \lim_{\mathrm{snr} \to \infty} \frac{I_\alpha(P; \mathrm{snr})}
{\frac{1}{2}\log \mathrm{snr}}$ equal to $\mathbbm{1}_{\{\rho = 0\}}$ for $\alpha \in (0, 1)$,
$1 - \rho$ for $\alpha = 1$, and $\mathbbm{1}_{\{\rho < 1\}}$ for $\alpha > 1$. -/
theorem highSNR_phase_transition_ac_discrete_mixture
    (P_C P_D : Measure ℝ) [IsProbabilityMeasure P_C] [IsProbabilityMeasure P_D]
    (hC_ac : P_C ≪ volume) (hD_diff : P_D.diffusePart = 0) {α ρ : ℝ} (hα : 0 < α)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hC_fl : 1 ≤ α → renyiEntropyRV (ENNReal.ofReal (1 / α)) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P_C < ∞)
    (hC_Lp : α < 1 → ρ = 0 → (∫⁻ x, (P_C.rnDeriv volume x) ^ (1 / α) ∂volume) < ∞)
    (hD_fin : 1 ≤ α → renyiEntropyRV (ENNReal.ofReal (1 / α)) id P_D < ∞) :
    let P : Measure ℝ := ENNReal.ofReal (1 - ρ) • P_C + ENNReal.ofReal ρ • P_D
    let limit : ℝ := if α < 1 then (if ρ = 0 then 1 else 0)
      else if α = 1 then 1 - ρ
      else if ρ < 1 then 1 else 0
    HasRenyiInfoDim (1 / α) P limit ∧
      Tendsto (fun snr : ℝ ↦ (awgnAlphaMI α P snr).toReal / ((1 / 2) * Real.log snr))
        atTop (𝓝 limit) := by
  intro P limit
  rcases lt_trichotomy α 1 with hα_lt | rfl | hα_gt
  · rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
    · simpa [P, limit, hα_lt] using
        tendsto_awgnAlphaMI_div_half_log_of_ac_of_lt_one P_C hC_ac hα hα_lt (hC_Lp hα_lt rfl)
    · simpa [P, limit, hα_lt, hρ_pos.ne'] using
        tendsto_awgnAlphaMI_div_half_log_ac_discrete_mixture_of_lt_one_of_pos
          P_C P_D hD_diff hα hα_lt hρ_pos hρ1
  · have hC_fl1 : renyiEntropyRV 1 (fun x : ℝ ↦ (⌊x⌋ : ℝ)) P_C < ∞ := by
      simpa using hC_fl le_rfl
    have hD_fin1 : renyiEntropyRV 1 id P_D < ∞ := by simpa using hD_fin le_rfl
    simpa [P, limit] using
      tendsto_awgnAlphaMI_one_div_half_log_ac_discrete_mixture
        P_C P_D hC_ac hD_diff hC_fl1 hD_fin1 hρ0 hρ1
  · have hnot_lt : ¬ (α < 1) := not_lt.mpr hα_gt.le
    simpa [P, limit, hnot_lt, hα_gt.ne'] using
      tendsto_awgnAlphaMI_div_half_log_ac_discrete_mixture_of_one_lt
        P_C P_D hC_ac hD_diff hα_gt hρ0 hρ1 (hC_fl hα_gt.le) (hD_fin hα_gt.le)

/-! ### Concrete Joint Non-Vacuity Check: Gaussian–Rademacher Mixture -/

private lemma rademacherMeasure_diffusePart_eq_zero : rademacherMeasure.diffusePart = 0 := by
  rw [diffusePart_eq_zero_iff_hasSum_singleton]
  have hpt : ∀ x : ℝ, rademacherMeasure {x} =
      (if x = (-1 : ℝ) then (2⁻¹ : ℝ≥0∞) else 0) +
        (if x = (1 : ℝ) then (2⁻¹ : ℝ≥0∞) else 0) := fun x ↦ by
    rw [TauCeti.Probability.rademacherMeasure_singleton, one_div]
    by_cases h1 : x = -1
    · subst h1; simp [show (-1 : ℝ) ≠ 1 by norm_num]
    · by_cases h2 : x = 1
      · subst h2; simp [show (1 : ℝ) ≠ -1 by norm_num]
      · simp [h1, h2]
  simp_rw [hpt]
  rw [← ENNReal.inv_two_add_inv_two]
  exact (hasSum_ite_eq (-1 : ℝ) (2⁻¹ : ℝ≥0∞)).add (hasSum_ite_eq (1 : ℝ) (2⁻¹ : ℝ≥0∞))

private lemma rademacherMeasure_renyiEntropyRV_id_lt_top (β : ℝ≥0∞) :
    renyiEntropyRV β id rademacherMeasure < ∞ := by
  have hdisc := (diffusePart_eq_zero_iff_hasSum_singleton rademacherMeasure).mp
    rademacherMeasure_diffusePart_eq_zero
  have hid : HasSum (fun x : ℝ ↦ rademacherMeasure {ω | id ω = x}) 1 := by
    simpa [Set.ofPred_eq_eq_singleton] using hdisc
  let p : PMF ℝ := ⟨fun x ↦ rademacherMeasure {ω | id ω = x}, hid⟩
  rw [renyiEntropyRV_of_hasSum β hid]
  have hanti := pmfRenyiEntropy_anti p (zero_le : (0 : ℝ≥0∞) ≤ β)
  dsimp only at hanti
  refine hanti.trans_lt ?_
  rw [pmfRenyiEntropy_zero, pmfHartleyEntropy_def]
  have hsupp : p.support ⊆ ({(-1 : ℝ), 1} : Set ℝ) := fun x hx ↦ by
    rw [PMF.mem_support_iff] at hx
    change rademacherMeasure {ω | id ω = x} ≠ 0 at hx
    simp only [Set.ofPred_eq_eq_singleton, id_eq,
      TauCeti.Probability.rademacherMeasure_singleton] at hx
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    simp [hnot.1, hnot.2] at hx
  have henc : p.support.encard ≤ 2 :=
    (Set.encard_le_encard hsupp).trans ((Set.encard_insert_le _ _).trans (by norm_num))
  have hle : p.support.encard.toENNReal ≤ 2 := by exact_mod_cast henc
  refine (EReal.toENNReal_le_toENNReal (ENNReal.log_monotone hle)).trans_lt ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.log_ofReal_of_pos (by norm_num),
    EReal.real_coe_toENNReal]
  exact ENNReal.ofReal_lt_top

private lemma gaussianReal_std_rnDeriv_rpow_lt_top {β : ℝ} (hβ : 0 < β) :
    (∫⁻ x, ((gaussianReal 0 1).rnDeriv volume x) ^ β ∂volume) < ∞ := by
  have hrn := rnDeriv_gaussianReal (0 : ℝ) (1 : ℝ≥0)
  have hcongr : ∫⁻ x, ((gaussianReal 0 1).rnDeriv volume x) ^ β ∂volume =
      ∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 x ^ β) ∂volume := by
    refine lintegral_congr_ae (hrn.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, gaussianPDF_def,
      ← ENNReal.ofReal_rpow_of_nonneg (gaussianPDFReal_nonneg 0 1 x) hβ.le]
  rw [hcongr]
  have hint : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x ^ β) volume := by
    have hrew : (fun x : ℝ ↦ gaussianPDFReal 0 1 x ^ β) =
        fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ ^ β * Real.exp (-(β / 2) * x ^ 2) := by
      ext x
      rw [show (1 : ℝ≥0) = (1 : ℝ).toNNReal by simp, gaussianPDFReal_toNNReal_of_pos one_pos,
        sub_zero, mul_one, Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
      congr 2; ring
    rw [hrew]
    exact (integrable_exp_neg_mul_sq (div_pos hβ zero_lt_two)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (gaussianPDFReal_nonneg 0 1 x) β)]
  exact ENNReal.ofReal_lt_top

private lemma gaussianReal_std_floor_renyiEntropyRV_lt_top {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    renyiEntropyRV (ENNReal.ofReal β) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) (gaussianReal 0 1) < ∞ := by
  have hmom : ∀ k : ℝ, 0 < k →
      (∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂gaussianReal 0 1) < ∞ := fun k hk ↦ by
    let n : ℕ := ⌈k⌉₊
    have hkn : k ≤ (n : ℝ) := Nat.le_ceil k
    have hint_cosh : Integrable
        (fun x : ℝ ↦ 1 + 2 * (Nat.factorial n : ℝ) * Real.cosh (1 * x) ^ (1 / (1 : ℝ)))
        (gaussianReal 0 1) :=
      (integrable_const 1).add ((integrable_cosh_rpow_gaussianReal_std one_pos 1).const_mul _)
    have hint_abs : Integrable (fun x : ℝ ↦ |x| ^ k) (gaussianReal 0 1) := by
      refine hint_cosh.mono'
        (continuous_abs.rpow_const fun _ ↦ Or.inr hk.le).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
      have hpow_le : |x| ^ k ≤ 1 + |x| ^ n := by
        rcases le_or_gt |x| 1 with hx1 | hx1
        · have : |x| ^ k ≤ 1 := Real.rpow_le_one (abs_nonneg x) hx1 hk.le
          linarith [pow_nonneg (abs_nonneg x) n]
        · have : |x| ^ k ≤ |x| ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hkn
          rw [Real.rpow_natCast] at this; linarith
      have hfac : |x| ^ n ≤ (Nat.factorial n : ℝ) * Real.exp |x| := by
        have h := Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) n
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))] at h
        linarith
      have hexp_cosh : Real.exp |x| ≤ 2 * Real.cosh (1 * x) := by
        rw [one_mul, Real.cosh_eq]
        rcases abs_choice x with hax | hax <;> rw [hax]
        · linarith [Real.exp_pos (-x)]
        · linarith [Real.exp_pos x]
      calc |x| ^ k ≤ 1 + |x| ^ n := hpow_le
        _ ≤ 1 + (Nat.factorial n : ℝ) * Real.exp |x| := by linarith
        _ ≤ 1 + (Nat.factorial n : ℝ) * (2 * Real.cosh (1 * x)) := by gcongr
        _ = 1 + 2 * (Nat.factorial n : ℝ) * Real.cosh (1 * x) ^ (1 / (1 : ℝ)) := by
            rw [div_one, Real.rpow_one]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_abs
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg x) _)]
    exact ENNReal.ofReal_lt_top
  change renyiEntropyRV (ENNReal.ofReal β) ((Int.cast : ℤ → ℝ) ∘ Int.floor) (gaussianReal 0 1) < ∞
  rw [renyiEntropyRV_comp_of_injective Int.cast_injective]
  rcases eq_or_lt_of_le hβ1 with rfl | hβ_lt
  · have hhalf : renyiEntropyRV (ENNReal.ofReal (1 / 2)) Int.floor (gaussianReal 0 1) < ∞ :=
      renyiEntropyRV_floor_lt_top_of_moment (gaussianReal 0 1) (by norm_num) (by norm_num)
        (by norm_num : (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) < 3) (hmom 3 (by norm_num))
    have hq_sum := hasSum_fiber_of_countable Int.measurable_floor (gaussianReal 0 1)
    let q : PMF ℤ := ⟨fun k ↦ gaussianReal 0 1 {x : ℝ | ⌊x⌋ = k}, hq_sum⟩
    have hle : renyiEntropyRV (ENNReal.ofReal 1) Int.floor (gaussianReal 0 1) ≤
        renyiEntropyRV (ENNReal.ofReal (1 / 2)) Int.floor (gaussianReal 0 1) := by
      rw [renyiEntropyRV_of_hasSum _ hq_sum, renyiEntropyRV_of_hasSum _ hq_sum]
      exact pmfRenyiEntropy_anti q (ENNReal.ofReal_le_ofReal (by norm_num))
    exact hle.trans_lt hhalf
  · refine renyiEntropyRV_floor_lt_top_of_moment (gaussianReal 0 1) hβ0 hβ_lt ?_
      (hmom (1 / β + 1) (by positivity))
    rw [sub_div, div_self hβ0.ne']; linarith

/-- **Joint non-vacuity check for Corollary 3**: for `P_C = gaussianReal 0 1`,
`P_D = TauCeti.Probability.rademacherMeasure`, every `α > 0`, and every `ρ ∈ [0, 1]`, all
hypotheses of `highSNR_phase_transition_ac_discrete_mixture` are jointly satisfied and the mixture
$(1 - \rho)\,\mathcal{N}(0, 1) + \rho\,\mathrm{Rad}$ exhibits the full three-regime phase
transition across `0 < α < 1`, `α = 1`, and `1 < α`. -/
theorem highSNR_phase_transition_gaussian_rademacher_mixture {α ρ : ℝ} (hα : 0 < α)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    let P : Measure ℝ :=
      ENNReal.ofReal (1 - ρ) • gaussianReal 0 1 + ENNReal.ofReal ρ • rademacherMeasure
    let limit : ℝ := if α < 1 then (if ρ = 0 then 1 else 0)
      else if α = 1 then 1 - ρ
      else if ρ < 1 then 1 else 0
    HasRenyiInfoDim (1 / α) P limit ∧
      Tendsto (fun snr : ℝ ↦ (awgnAlphaMI α P snr).toReal / ((1 / 2) * Real.log snr))
        atTop (𝓝 limit) :=
  highSNR_phase_transition_ac_discrete_mixture (gaussianReal 0 1) rademacherMeasure
    (gaussianReal_absolutelyContinuous 0 one_ne_zero) rademacherMeasure_diffusePart_eq_zero
    hα hρ0 hρ1
    (fun h1α ↦ gaussianReal_std_floor_renyiEntropyRV_lt_top (one_div_pos.mpr hα)
      (div_le_one_of_le₀ h1α hα.le))
    (fun _ _ ↦ gaussianReal_std_rnDeriv_rpow_lt_top (one_div_pos.mpr hα))
    (fun _ ↦ rademacherMeasure_renyiEntropyRV_id_lt_top _)

end

end Papers.arxiv_2604_10922
