module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "The differentiation and
   integration operator on weighted spaces of analytic functions in the weight sequence
   setting", arXiv:2610.11902, https://arxiv.org/abs/2610.11902. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedAnalytic.EntireSpace
public import PaperLib.Analysis.Complex.WeightedAnalytic.WeightSeq
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2610_11902.EntireOperatorsA
public import Papers.arxiv_2610_11902.WeightEssential
public import Papers.arxiv_2610_11902.WeightSeqBasics

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2610_11902.WeightBridgeMu
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Differentiation and Integration Operators on Weighted Entire Spaces (`arXiv:2610.11902`, §3.1)

Formalizes the remainder of Section 3.1 of Gerhard Schindl, *The differentiation and integration
operator on weighted spaces of analytic functions in the weight sequence setting*
(`arXiv:2610.11902`): general weight-to-sequence bridges for `D` and `J`,
weight-transformation invariance, and
`\label{finalDiffIntcor}`.

## Main declarations

* `isContinuousEntireDiff_implies_quot_le`, `isCompactEntireDiff_implies_quot_tendsto_atTop`,
  `diffop_weight_tfae`, `compact_diffop_weight_tfae`.
* `isContinuousEntireDiff_iff_omega_bigO`, `isCompactEntireDiff_iff_omega_littleO`,
  `isContinuousEntireDiff_powWeight_iff`, `isContinuousEntireDiff_dilateWeight_iff`,
  `isCompactEntireDiff_powWeight_iff`, `isCompactEntireDiff_dilateWeight_iff`.
* `entirePrimitive_monomial`, `isContinuousEntireInt_of_integral_bound`,
  `isCompactEntireInt_of_integral_tendsto`, `integral_bound_of_rightDeriv_pos`,
  `integral_tendsto_of_rightDeriv_atTop`, `isContinuousEntireInt_implies_quot_le`,
  `isCompactEntireInt_implies_quot_tendsto_zero`, `intop_integral_bdd_iff_limsup_lt_top`,
  `intop_seqWeight_tfae`, `intop_seqWeight_implies_preceq`, `compact_intop_seqWeight_tfae`,
  `compact_intop_seqWeight_implies_triangle`, `intop_seqWeight_mg_tfae`,
  `compact_intop_seqWeight_mg_tfae`, `intop_seqWeight_stronglyLC_iff`,
  `not_isCompactEntireInt_of_stronglyLogConvex`, `dilateWeight_integral_eq`.
* `diffIntop_seqWeight_iff`, `not_compact_diff_and_int_seqWeight`,
  `isContinuousEntireInt_of_isContinuousSurjectiveEntireDiff`,
  `isContinuousSurjectiveEntireDiff_iff`, `isContinuousSurjectiveEntireDiff_seqWeight_tfae`,
  `isContinuousSurjectiveEntireDiff_weight_tfae`, `final_diff_int_seqWeight_tfae`,
  `final_diff_int_weight_tfae`.

## Source correspondence

* `\label{Diffopthmcor}`, `\label{finalDiffIntcor}`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_11902

open Complex.WeightedAnalytic Filter MeasureTheory Metric Set Topology

/-! ### Section 1: Weight-to-Sequence Differentiation Bridges and `\label{Diffopthmcor}` -/

private lemma tendsto_norm_zero_of_isCompactOperator {u : ℝ → ℝ} {hu : IsEntireWeight u}
    {T : WeightedEntireInfty u hu →L[ℂ] WeightedEntireInfty u hu} (hTc : IsCompactOperator T)
    {f : ℕ → WeightedEntireInfty u hu} (hf : ∀ p, ‖f p‖ ≤ 1)
    (hpt : ∀ z : ℂ, Tendsto (fun p : ℕ ↦ T (f p) z) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ ↦ ‖T (f p)‖) atTop (𝓝 0) := by
  by_contra hnt; rw [Metric.tendsto_atTop] at hnt; push Not at hnt
  obtain ⟨ε, hε, hfreq⟩ := hnt
  obtain ⟨ψ, hψ_mono, hψ_bd⟩ := extraction_of_frequently_atTop (Filter.frequently_atTop.mpr
    fun N ↦ let ⟨p, hpN, hpε⟩ := hfreq N
      ⟨p, hpN, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hpε⟩)
  obtain ⟨y, φ, hφ_mono, hφ_lim⟩ := hTc.exists_subseq_tendsto (fun k ↦ hf (ψ k))
  have hy0 : y = 0 := WeightedEntireInfty.ext fun z ↦ tendsto_nhds_unique
    (WeightedEntireInfty.tendsto_apply_of_tendsto hφ_lim z)
    ((hpt z).comp (hψ_mono.comp hφ_mono).tendsto_atTop)
  have hnorm0 : Tendsto (fun k ↦ ‖T (f (ψ (φ k)))‖) atTop (𝓝 0) := by
    simpa [hy0] using hφ_lim.norm
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hnorm0.eventually (Iio_mem_nhds hε))
  linarith [hK K le_rfl, hψ_bd (φ K)]

private lemma deriv_monomial_apply {v : ℝ → ℝ} (hv : IsEntireWeight v) (p : ℕ) (z : ℂ) :
    deriv (monomial v hv p) z = ((p : ℂ) • monomial v hv (p - 1)) z := by
  rw [show (monomial v hv p : ℂ → ℂ) = fun w : ℂ ↦ w ^ p from rfl,
    (hasDerivAt_pow p z).deriv, WeightedEntireInfty.smul_apply, monomial_apply]

/-- Necessary ratio lower bound for continuity of differentiation on $H^\infty_u(\mathbb{C})$
for any entire weight `u`. -/
theorem isContinuousEntireDiff_implies_quot_le {u : ℝ → ℝ} (hu : IsEntireWeight u)
    (hD : IsContinuousEntireDiff u hu) :
    ∃ c > (0 : ℝ), ∀ p ≥ 1, c ≤ quotSeq (assocWeightSeq u) p / (p : ℝ) := by
  obtain ⟨D, hD⟩ := hD
  have hDpos : 0 < ‖D‖ := (norm_nonneg D).lt_of_ne' fun h0 ↦ by
    have h1 := hD (monomial u hu 1) 0
    rw [norm_eq_zero.mp h0, deriv_monomial_apply hu 1 0] at h1
    simp only [zero_apply, WeightedEntireInfty.zero_apply,
      WeightedEntireInfty.smul_apply, monomial_apply] at h1
    norm_num at h1
  refine ⟨‖D‖⁻¹, inv_pos.mpr hDpos, fun p hp ↦ ?_⟩
  have hDf : D (monomial u hu p) = (p : ℂ) • monomial u hu (p - 1) :=
    WeightedEntireInfty.ext fun z ↦ (hD _ z).trans (deriv_monomial_apply hu p z)
  have hle := D.le_opNorm (monomial u hu p)
  rw [hDf, norm_smul, Complex.norm_natCast, ← assocWeightSeq_eq_norm_monomial hu (p - 1),
    ← assocWeightSeq_eq_norm_monomial hu p] at hle
  rw [quotSeq_of_pos _ hp, le_div_iff₀ (Nat.cast_pos.mpr hp),
    le_div_iff₀ (assocWeightSeq_pos hu (p - 1)), mul_assoc, inv_mul_le_iff₀ hDpos]
  linarith

/-- Necessary ratio divergence for compactness of differentiation on $H^\infty_u(\mathbb{C})$
for any entire weight `u`. -/
theorem isCompactEntireDiff_implies_quot_tendsto_atTop {u : ℝ → ℝ} (hu : IsEntireWeight u)
    (hDc : IsCompactEntireDiff u hu) :
    Tendsto (fun p : ℕ ↦ quotSeq (assocWeightSeq u) p / (p : ℝ)) atTop atTop := by
  obtain ⟨D, hD, hDc⟩ := hDc
  let M := assocWeightSeq u
  have hMpos := assocWeightSeq_pos hu
  let f : ℕ → WeightedEntireInfty u hu := fun p ↦ ((M p : ℂ)⁻¹) • monomial u hu p
  have hf_norm : ∀ p : ℕ, ‖f p‖ ≤ 1 := fun p ↦ by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hMpos p).le,
      ← assocWeightSeq_eq_norm_monomial hu p, inv_mul_cancel₀ (hMpos p).ne']
  have hDf_eq : ∀ p : ℕ, D (f p) = ((M p : ℂ)⁻¹ * (p : ℂ)) • monomial u hu (p - 1) := fun p ↦
    WeightedEntireInfty.ext fun z ↦ by
      rw [hD, show (f p : ℂ → ℂ) = fun w ↦ (M p : ℂ)⁻¹ * w ^ p from rfl,
        ((hasDerivAt_pow p z).const_mul (M p : ℂ)⁻¹).deriv,
        WeightedEntireInfty.smul_apply, monomial_apply]; ring
  have hpt : ∀ z : ℂ, Tendsto (fun p : ℕ ↦ D (f p) z) atTop (𝓝 0) := fun z ↦ by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (assocWeightSeq_tendsto_root hu) (4 * (‖z‖ + 1))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨max N 1, fun p hp ↦ ?_⟩)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    have hMp_ge : (4 : ℝ) ^ p * (‖z‖ + 1) ^ p ≤ M p := by
      rw [← mul_pow]; exact (pow_le_pow_left₀ (by positivity)
        (hN p ((le_max_left N 1).trans hp)) p).trans_eq
        (rpow_nat_inv_pow (hMpos p).le ((le_max_right N 1).trans hp))
    have hzpow : ‖z‖ ^ (p - 1) ≤ (‖z‖ + 1) ^ p := (pow_le_pow_left₀ (norm_nonneg z) (by linarith)
      _).trans (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (Nat.sub_le p 1))
    have hp_le2 : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast Nat.lt_two_pow_self.le
    rw [hDf_eq p, WeightedEntireInfty.smul_apply, monomial_apply, norm_mul, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (hMpos p).le, Complex.norm_natCast, norm_pow]
    calc (M p)⁻¹ * (p : ℝ) * ‖z‖ ^ (p - 1)
        ≤ ((4 : ℝ) ^ p * (‖z‖ + 1) ^ p)⁻¹ * (2 : ℝ) ^ p * (‖z‖ + 1) ^ p := by gcongr
      _ = (1 / 2 : ℝ) ^ p := by
          rw [show ((4 : ℝ) ^ p * (‖z‖ + 1) ^ p)⁻¹ * (2 : ℝ) ^ p * (‖z‖ + 1) ^ p =
            ((2 : ℝ) / 4) ^ p * ((‖z‖ + 1) ^ p / (‖z‖ + 1) ^ p) by rw [div_pow]; ring,
            div_self (by positivity), mul_one]; norm_num
  have hD_zero := tendsto_norm_zero_of_isCompactOperator hDc hf_norm hpt
  have hnorm_eq : ∀ p ≥ 1, ‖D (f p)‖ = (p : ℝ) / quotSeq M p := fun p hp ↦ by
    dsimp only [M]
    rw [hDf_eq p, norm_smul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (hMpos p).le, Complex.norm_natCast,
      ← assocWeightSeq_eq_norm_monomial hu (p - 1), quotSeq_of_pos _ hp]
    field_simp [(hMpos (p - 1)).ne']
  have hpos : ∀ᶠ p : ℕ in atTop, 0 < ‖D (f p)‖ := eventually_atTop.mpr ⟨1, fun p hp ↦ by
    rw [hnorm_eq p hp]
    dsimp only [M]
    rw [quotSeq_of_pos _ hp]
    exact div_pos (Nat.cast_pos.mpr hp) (div_pos (hMpos p) (hMpos (p - 1)))⟩
  exact (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hD_zero hpos)).congr' (eventually_atTop.mpr ⟨1, fun p hp ↦ by
      dsimp only [Function.comp_apply]; rw [hnorm_eq p hp, inv_div]⟩)

/-- `\label{Diffopthmcor}` (continuity part): 7-way equivalence for continuity of
differentiation on $H^\infty_u(\mathbb{C})$ for a normalized log-convex entire weight `u`. -/
theorem diffop_weight_tfae {u : ℝ → ℝ} (huNorm : IsNormalizedEntireWeight u)
    (huLC : IsLogConvexEntireWeight u) {t : ℕ → ℝ}
    (ht : ∀ p : ℕ, 0 ≤ t p ∧ assocWeightSeq u p = (t p) ^ p * u (t p)) :
    [ IsContinuousEntireDiff u huNorm.isEntireWeight,
      ∃ C ≥ (1 : ℝ), ∀ s ≥ (0 : ℝ), omegaOfWeight u s ≤ C * s + C,
      ∃ C ≥ (1 : ℝ), ∀ s ≥ (0 : ℝ), assocFun (assocWeightSeq u) s ≤ C * s + C,
      SeqPreceq (gevreySeq 1) (assocWeightSeq u),
      ∃ c > (0 : ℝ), ∀ p ≥ 1, c ≤ quotSeq (assocWeightSeq u) p / (p : ℝ),
      ∃ c > (0 : ℝ), ∀ p ≥ 1, c ≤ t p / (p : ℝ),
      IsContinuousEntireDiff (seqWeight (assocWeightSeq u)) (isEntireWeight_seqWeight
        (isLogConvexWeightSeq_assocWeightSeq huNorm.isEntireWeight
          (huNorm.eq_one ⟨le_rfl, zero_le_one⟩)).isWeightSeq) ].TFAE := by
  have hM := isLogConvexWeightSeq_assocWeightSeq huNorm.isEntireWeight
    (huNorm.eq_one ⟨le_rfl, zero_le_one⟩)
  have hseq := diffop_seqWeight_tfae hM
  have hinter := critical_point_interleaving_quotSeq huNorm.isEntireWeight ht
  have h23 : (∃ C ≥ (1 : ℝ), ∀ s ≥ (0 : ℝ), omegaOfWeight u s ≤ C * s + C) ↔
      (∃ C ≥ (1 : ℝ), ∀ s ≥ (0 : ℝ), assocFun (assocWeightSeq u) s ≤ C * s + C) := by
    constructor
    · rintro ⟨C, hC, hbd⟩
      exact ⟨C, hC, fun s hs ↦ (assocFun_assocWeightSeq_le huNorm.isEntireWeight
        (huNorm.eq_one ⟨le_rfl, zero_le_one⟩) hs).trans (hbd s hs)⟩
    · rintro ⟨C, hC, hbd⟩
      have hM1 : 1 ≤ assocWeightSeq u 1 := (isLCWeightSeq_assocWeightSeq huNorm).one_le_one
      have hlog1 : 0 ≤ Real.log (assocWeightSeq u 1) := Real.log_nonneg hM1
      refine ⟨2 * C + Real.log (assocWeightSeq u 1), by linarith, fun s hs ↦ ?_⟩
      have h1 := omegaOfWeight_le_two_mul_assocFun_add_const huNorm huLC hs
      have h2 := hbd s hs
      nlinarith [mul_nonneg hlog1 hs]
  have h56 : (∃ c > (0 : ℝ), ∀ p ≥ 1, c ≤ quotSeq (assocWeightSeq u) p / (p : ℝ)) ↔
      (∃ c > (0 : ℝ), ∀ p ≥ 1, c ≤ t p / (p : ℝ)) := by
    constructor
    · rintro ⟨c, hc, hbd⟩; refine ⟨c, hc, fun p hp ↦ ?_⟩
      have hlo : quotSeq (assocWeightSeq u) p ≤ t p := by
        simpa [Nat.sub_add_cancel hp] using (hinter (p - 1)).2
      exact (hbd p hp).trans (div_le_div_of_nonneg_right hlo (Nat.cast_nonneg p))
    · rintro ⟨c, hc, hbd⟩
      refine ⟨min (c / 2) (quotSeq (assocWeightSeq u) 1),
        lt_min (half_pos hc) (hM.quotSeq_pos 1), fun p hp ↦ ?_⟩
      rcases eq_or_lt_of_le hp with rfl | hp2
      · simp
      · have hp1 : 1 ≤ p - 1 := by omega
        have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
        have hlo : t (p - 1) ≤ quotSeq (assocWeightSeq u) p := by
          simpa [Nat.sub_add_cancel hp] using (hinter (p - 1)).1
        have htm : c * ((p - 1 : ℕ) : ℝ) ≤ t (p - 1) :=
          (le_div_iff₀ (Nat.cast_pos.mpr hp1)).mp (hbd (p - 1) hp1)
        have hp_le : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by norm_cast; omega
        have hc_half : c / 2 ≤ c * ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ hppos, div_mul_eq_mul_div, div_le_iff₀ zero_lt_two]; nlinarith
        exact (min_le_left _ _).trans
          (hc_half.trans (div_le_div_of_nonneg_right (htm.trans hlo) hppos.le))
  tfae_have 1 → 5 := isContinuousEntireDiff_implies_quot_le huNorm.isEntireWeight
  tfae_have 2 → 1 := fun hO ↦ (isContinuousEntireDiff_of_omega_bigO huLC hO).1
  tfae_have 2 ↔ 3 := h23; tfae_have 3 ↔ 4 := hseq.out 3 4
  tfae_have 4 ↔ 5 := hseq.out 4 5; tfae_have 5 ↔ 6 := h56
  tfae_have 5 ↔ 7 := hseq.out 5 1; tfae_finish

/-- `\label{Diffopthmcor}` (compactness part): 7-way equivalence for compactness of
differentiation on $H^\infty_u(\mathbb{C})$ for a normalized log-convex entire weight `u`. -/
theorem compact_diffop_weight_tfae {u : ℝ → ℝ} (huNorm : IsNormalizedEntireWeight u)
    (huLC : IsLogConvexEntireWeight u) {t : ℕ → ℝ}
    (ht : ∀ p : ℕ, 0 ≤ t p ∧ assocWeightSeq u p = (t p) ^ p * u (t p)) :
    [ IsCompactEntireDiff u huNorm.isEntireWeight,
      Tendsto (fun s ↦ omegaOfWeight u s / s) atTop (𝓝 0),
      Tendsto (fun s ↦ assocFun (assocWeightSeq u) s / s) atTop (𝓝 0),
      SeqTriangle (gevreySeq 1) (assocWeightSeq u),
      Tendsto (fun p : ℕ ↦ quotSeq (assocWeightSeq u) p / (p : ℝ)) atTop atTop,
      Tendsto (fun p : ℕ ↦ t p / (p : ℝ)) atTop atTop,
      IsCompactEntireDiff (seqWeight (assocWeightSeq u)) (isEntireWeight_seqWeight
        (isLogConvexWeightSeq_assocWeightSeq huNorm.isEntireWeight
          (huNorm.eq_one ⟨le_rfl, zero_le_one⟩)).isWeightSeq) ].TFAE := by
  have hM := isLogConvexWeightSeq_assocWeightSeq huNorm.isEntireWeight
    (huNorm.eq_one ⟨le_rfl, zero_le_one⟩)
  have hseq := compact_diffop_seqWeight_tfae hM
  have hinter := critical_point_interleaving_quotSeq huNorm.isEntireWeight ht
  have h23 : Tendsto (fun s ↦ omegaOfWeight u s / s) atTop (𝓝 0) ↔
      Tendsto (fun s ↦ assocFun (assocWeightSeq u) s / s) atTop (𝓝 0) := by
    constructor
    · intro ho; refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun s hs ↦ div_nonneg
        (hM.isWeightSeq.assocFun_nonneg s) (by linarith)⟩)
        (eventually_atTop.mpr ⟨1, fun s hs ↦ div_le_div_of_nonneg_right
          (assocFun_assocWeightSeq_le huNorm.isEntireWeight
            (huNorm.eq_one ⟨le_rfl, zero_le_one⟩) (by linarith)) (by linarith)⟩) ho
    · intro ho
      have hlim : Tendsto (fun s : ℝ ↦ 2 * (assocFun (assocWeightSeq u) s / s) +
          Real.log (assocWeightSeq u 1) / s) atTop (𝓝 0) := by
        simpa using (ho.const_mul 2).add (tendsto_const_nhds.div_atTop tendsto_id)
      refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩)
        (eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩) hlim
      · have hus : u s ≤ 1 := (huNorm.isEntireWeight.antitoneOn zero_le_one (zero_le_one.trans hs)
            hs).trans (huNorm.eq_one ⟨zero_le_one, le_rfl⟩).le
        exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (huNorm.isEntireWeight.nonneg
          (by linarith)) hus)) (by linarith)
      · calc omegaOfWeight u s / s ≤ (2 * assocFun (assocWeightSeq u) s +
            Real.log (assocWeightSeq u 1)) / s := div_le_div_of_nonneg_right
              (omegaOfWeight_le_two_mul_assocFun_add_const huNorm huLC (by linarith)) (by linarith)
          _ = 2 * (assocFun (assocWeightSeq u) s / s) + Real.log (assocWeightSeq u 1) / s := by
              ring
  have h56 : Tendsto (fun p : ℕ ↦ quotSeq (assocWeightSeq u) p / (p : ℝ)) atTop atTop ↔
      Tendsto (fun p : ℕ ↦ t p / (p : ℝ)) atTop atTop := by
    constructor
    · intro hq; refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩) hq
      have hlo : quotSeq (assocWeightSeq u) p ≤ t p := by
        simpa [Nat.sub_add_cancel hp] using (hinter (p - 1)).2
      exact div_le_div_of_nonneg_right hlo (Nat.cast_nonneg p)
    · intro ht_top
      have hshift : Tendsto (fun p : ℕ ↦ (1 / 2 : ℝ) * (t (p - 1) / ((p - 1 : ℕ) : ℝ)))
          atTop atTop := (ht_top.comp (tendsto_sub_atTop_nat 1)).const_mul_atTop (by norm_num)
      refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨2, fun p hp ↦ ?_⟩) hshift
      have hp1 : 1 ≤ p - 1 := by omega
      have hlo : t (p - 1) ≤ quotSeq (assocWeightSeq u) p := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using (hinter (p - 1)).1
      have hp_le : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by norm_cast; omega
      have hdiv : ((p - 1 : ℕ) : ℝ) / (p : ℝ) ≥ 1 / 2 := by
        rw [ge_iff_le, div_le_div_iff₀ zero_lt_two (Nat.cast_pos.mpr (by omega))]; linarith
      calc (1 / 2 : ℝ) * (t (p - 1) / ((p - 1 : ℕ) : ℝ))
          ≤ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) * (t (p - 1) / ((p - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hdiv (div_nonneg (ht _).1 (Nat.cast_nonneg _))
        _ = t (p - 1) / (p : ℝ) := by field_simp [(Nat.cast_pos.mpr hp1).ne']
        _ ≤ quotSeq (assocWeightSeq u) p / (p : ℝ) :=
            div_le_div_of_nonneg_right hlo (Nat.cast_nonneg p)
  tfae_have 1 → 5 := isCompactEntireDiff_implies_quot_tendsto_atTop huNorm.isEntireWeight
  tfae_have 2 → 1 := isCompactEntireDiff_of_omega_littleO huLC
  tfae_have 2 ↔ 3 := h23; tfae_have 3 ↔ 4 := hseq.out 3 4
  tfae_have 4 ↔ 5 := hseq.out 4 5; tfae_have 5 ↔ 6 := h56
  tfae_have 5 ↔ 7 := hseq.out 5 1; tfae_finish

/-! ### Section 2: Weight Transformation Invariance -/

private lemma omega_bigO_congr_eventually {a b : ℝ → ℝ} (hb : IsEntireWeight b) {r₀ : ℝ}
    (hr₀ : 0 ≤ r₀) (heq : ∀ t ≥ r₀, a t = b t)
    (h : ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight a t ≤ C * t + C) :
    ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight b t ≤ C * t + C := by
  obtain ⟨C, hC, hbd⟩ := h
  refine ⟨max C (C * r₀ + C), hC.trans (le_max_left _ _), fun t ht ↦ ?_⟩
  rcases le_or_gt r₀ t with htr | htr
  · have h1 : omegaOfWeight b t = omegaOfWeight a t := by
      simp only [omegaOfWeight_apply, heq t htr]
    rw [h1]; exact (hbd t ht).trans (by gcongr <;> exact le_max_left _ _)
  · have hmono := monotoneOn_omegaOfWeight hb ht hr₀ htr.le
    have h1 : omegaOfWeight b r₀ = omegaOfWeight a r₀ := by
      simp only [omegaOfWeight_apply, heq r₀ le_rfl]
    have h2 := (hbd r₀ hr₀).trans (le_max_right C (C * r₀ + C))
    linarith [mul_nonneg (zero_le_one.trans (hC.trans (le_max_left C (C * r₀ + C)))) ht]

/-- Continuity of differentiation on $H^\infty_v(\mathbb{C})$ for any log-convex entire weight
`v` is equivalent to `omegaOfWeight v t = O(t)`. -/
theorem isContinuousEntireDiff_iff_omega_bigO {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v) :
    IsContinuousEntireDiff v hv.isEntireWeight ↔
      ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight v t ≤ C * t + C := by
  obtain ⟨hvn_norm, hvn_lc, ⟨r₀, hr₀, heq⟩, hequiv⟩ := normalizeLogConvexEntireWeight_spec v hv
  obtain ⟨t, _, ht, _⟩ := exists_critical_points_zero_eq hvn_norm.isEntireWeight
  have hnorm_iff := (diffop_weight_tfae hvn_norm hvn_lc ht).out 1 2
  constructor
  · intro hD
    have hvnD := isContinuousEntireDiff_of_weightEquiv (hv₂ := hvn_norm.isEntireWeight) hequiv hD
    exact omega_bigO_congr_eventually hv.isEntireWeight
      (zero_le_one.trans hr₀) (fun s hs ↦ heq s hs) (hnorm_iff.mp hvnD)
  · intro hO; exact (isContinuousEntireDiff_of_omega_bigO hv hO).1

/-- Compactness of differentiation on $H^\infty_v(\mathbb{C})$ for any log-convex entire weight
`v` is equivalent to `omegaOfWeight v t = o(t)`. -/
theorem isCompactEntireDiff_iff_omega_littleO {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v) :
    IsCompactEntireDiff v hv.isEntireWeight ↔
      Tendsto (fun t ↦ omegaOfWeight v t / t) atTop (𝓝 0) := by
  obtain ⟨hvn_norm, hvn_lc, ⟨r₀, _, heq⟩, hequiv⟩ := normalizeLogConvexEntireWeight_spec v hv
  obtain ⟨t, _, ht, _⟩ := exists_critical_points_zero_eq hvn_norm.isEntireWeight
  have hnorm_iff := (compact_diffop_weight_tfae hvn_norm hvn_lc ht).out 1 2
  constructor
  · intro hDc
    have hvnDc := isCompactEntireDiff_of_weightEquiv (hv₂ := hvn_norm.isEntireWeight) hequiv hDc
    exact (hnorm_iff.mp hvnDc).congr' (eventually_atTop.mpr ⟨r₀, fun s hs ↦ by
      simp only [omegaOfWeight_apply, heq s hs]⟩)
  · intro ho; exact isCompactEntireDiff_of_omega_littleO hv ho

/-- `\label{Diffopthmrem}`: continuity of differentiation is preserved under positive power
scaling `powWeight v c` for log-convex entire weights. -/
theorem isContinuousEntireDiff_powWeight_iff {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v)
    {c : ℝ} (hc : 0 < c) :
    IsContinuousEntireDiff (powWeight v c) (isEntireWeight_powWeight hv.isEntireWeight hc) ↔
      IsContinuousEntireDiff v hv.isEntireWeight := by
  have hO := omega_bigO_pow_dilate_tfae (fun _ ht ↦ hv.isEntireWeight.pos ht)
  have h12 := hO.out 1 2
  have h31 := hO.out 3 1
  rw [isContinuousEntireDiff_iff_omega_bigO (isLogConvexEntireWeight_powWeight hv hc),
    isContinuousEntireDiff_iff_omega_bigO hv]
  exact ⟨fun h ↦ h31.mp ⟨c, hc, h⟩, fun h ↦ h12.mp h c hc⟩

/-- `\label{Diffopthmrem}`: continuity of differentiation is preserved under positive dilation
`dilateWeight v c` for log-convex entire weights. -/
theorem isContinuousEntireDiff_dilateWeight_iff {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v)
    {c : ℝ} (hc : 0 < c) :
    IsContinuousEntireDiff (dilateWeight v c)
        (isEntireWeight_dilateWeight hv.isEntireWeight hc) ↔
      IsContinuousEntireDiff v hv.isEntireWeight := by
  have hO := omega_bigO_pow_dilate_tfae (fun _ ht ↦ hv.isEntireWeight.pos ht)
  have h14 := hO.out 1 4
  have h51 := hO.out 5 1
  rw [isContinuousEntireDiff_iff_omega_bigO (isLogConvexEntireWeight_dilateWeight hv hc),
    isContinuousEntireDiff_iff_omega_bigO hv]
  exact ⟨fun h ↦ h51.mp ⟨c, hc, h⟩, fun h ↦ h14.mp h c hc⟩

/-- `\label{Diffopthmrem}`: compactness of differentiation is preserved under positive power
scaling `powWeight v c` for log-convex entire weights. -/
theorem isCompactEntireDiff_powWeight_iff {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v)
    {c : ℝ} (hc : 0 < c) :
    IsCompactEntireDiff (powWeight v c) (isEntireWeight_powWeight hv.isEntireWeight hc) ↔
      IsCompactEntireDiff v hv.isEntireWeight := by
  have ho := omega_littleO_pow_dilate_tfae (fun _ ht ↦ hv.isEntireWeight.pos ht)
  have h12 := ho.out 1 2
  have h31 := ho.out 3 1
  rw [isCompactEntireDiff_iff_omega_littleO (isLogConvexEntireWeight_powWeight hv hc),
    isCompactEntireDiff_iff_omega_littleO hv]
  exact ⟨fun h ↦ h31.mp ⟨c, hc, h⟩, fun h ↦ h12.mp h c hc⟩

/-- `\label{Diffopthmrem}`: compactness of differentiation is preserved under positive dilation
`dilateWeight v c` for log-convex entire weights. -/
theorem isCompactEntireDiff_dilateWeight_iff {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v)
    {c : ℝ} (hc : 0 < c) :
    IsCompactEntireDiff (dilateWeight v c) (isEntireWeight_dilateWeight hv.isEntireWeight hc) ↔
      IsCompactEntireDiff v hv.isEntireWeight := by
  have ho := omega_littleO_pow_dilate_tfae (fun _ ht ↦ hv.isEntireWeight.pos ht)
  have h14 := ho.out 1 4
  have h51 := ho.out 5 1
  rw [isCompactEntireDiff_iff_omega_littleO (isLogConvexEntireWeight_dilateWeight hv hc),
    isCompactEntireDiff_iff_omega_littleO hv]
  exact ⟨fun h ↦ h51.mp ⟨c, hc, h⟩, fun h ↦ h14.mp h c hc⟩

/-! ### Section 3: General Integration Bridges and `\label{Intopthm}` -/

/-- Action of `entirePrimitive` on monomials: for `p ≥ 1`, `J(z^{p-1}) = p⁻¹ z^p`. -/
theorem entirePrimitive_monomial {u : ℝ → ℝ} (hu : IsEntireWeight u) {p : ℕ} (hp : 1 ≤ p)
    (z : ℂ) : entirePrimitive (monomial u hu (p - 1)) z = (p : ℂ)⁻¹ * monomial u hu p z := by
  let g : ℂ → ℂ := fun w ↦ (p : ℂ)⁻¹ * w ^ p
  have hderiv : deriv g = (monomial u hu (p - 1) : ℂ → ℂ) := by
    ext w
    rw [((hasDerivAt_pow p w).const_mul (p : ℂ)⁻¹).deriv, monomial_apply,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]
  have hftc := entirePrimitive_deriv ((differentiable_pow p).const_mul (p : ℂ)⁻¹) z
  rw [hderiv] at hftc
  simpa [g, zero_pow (by omega : p ≠ 0)] using hftc

private lemma intervalIntegrable_inv_weight {v : ℝ → ℝ} (hv : IsEntireWeight v) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable (fun r : ℝ ↦ (v r)⁻¹) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (((hv.continuousOn.mono fun _ (hx : _ ∈ Set.Icc a b) ↦ ha.trans hx.1).inv₀
      fun _ (hx : _ ∈ Set.Icc a b) ↦ hv.ne_zero (ha.trans hx.1)).integrableOn_Icc)

private lemma integral_inv_weight_nonneg {v : ℝ → ℝ} (hv : IsEntireWeight v) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : 0 ≤ ∫ r in a..b, (v r)⁻¹ :=
  intervalIntegral.integral_nonneg hab fun _ hx ↦ inv_nonneg.mpr (hv.nonneg (ha.trans hx.1))

private lemma integral_inv_weight_mono_bound {v : ℝ → ℝ} (hv : IsEntireWeight v) {R : ℝ}
    {t : ℝ} (ht0 : 0 ≤ t) (htR : t ≤ R) :
    v t * ∫ r in (0 : ℝ)..t, (v r)⁻¹ ≤ v 0 * ∫ r in (0 : ℝ)..R, (v r)⁻¹ := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_weight hv le_rfl ht0) (intervalIntegrable_inv_weight hv ht0 htR)
  have hle : ∫ r in (0 : ℝ)..t, (v r)⁻¹ ≤ ∫ r in (0 : ℝ)..R, (v r)⁻¹ := by
    linarith [integral_inv_weight_nonneg hv ht0 htR]
  exact mul_le_mul (hv.le_zero ht0) hle (integral_inv_weight_nonneg hv le_rfl ht0)
    (hv.nonneg le_rfl)

private def entirePrimitive_clm_of_bound {v : ℝ → ℝ} (hv : IsEntireWeight v) (M : ℝ)
    (hbd : ∀ (f : WeightedEntireInfty v hv) (z : ℂ),
      ‖entirePrimitive f z‖ * v ‖z‖ ≤ M * ‖f‖) :
    WeightedEntireInfty v hv →L[ℂ] WeightedEntireInfty v hv :=
  let mk : WeightedEntireInfty v hv → WeightedEntireInfty v hv := fun f ↦
    ⟨entirePrimitive f, differentiable_entirePrimitive f.differentiable,
      ⟨M * ‖f‖, by rintro _ ⟨z, rfl⟩; exact hbd f z⟩⟩
  LinearMap.mkContinuous
    { toFun := mk
      map_add' := fun f g ↦ WeightedEntireInfty.ext fun z ↦ by
        have hint : ∀ h : WeightedEntireInfty v hv,
            IntervalIntegrable (fun t : ℝ ↦ z * h ((t : ℂ) * z)) volume 0 1 := fun h ↦
          (continuous_const.mul (h.continuous.comp
            (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 1
        change (∫ t in (0 : ℝ)..1, z * (f ((t : ℂ) * z) + g ((t : ℂ) * z))) =
          (∫ t in (0 : ℝ)..1, z * f ((t : ℂ) * z)) + ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z)
        simp_rw [mul_add]
        exact intervalIntegral.integral_add (hint f) (hint g)
      map_smul' := fun c f ↦ WeightedEntireInfty.ext fun z ↦ by
        change entirePrimitive (c • f) z = c * entirePrimitive f z
        rw [entirePrimitive_def, entirePrimitive_def]
        change (∫ t in (0 : ℝ)..1, z * (c * f ((t : ℂ) * z))) =
          c * ∫ t in (0 : ℝ)..1, z * f ((t : ℂ) * z)
        simp_rw [mul_left_comm z c]
        exact intervalIntegral.integral_const_mul c _ }
    M fun f ↦ WeightedEntireInfty.norm_le_of_forall_mul_le _ fun z ↦ hbd f z

/-- Sufficient radial integral bound for continuity of the integration operator `J` on
$H^\infty_v(\mathbb{C})$. -/
theorem isContinuousEntireInt_of_integral_bound {v : ℝ → ℝ} (hv : IsEntireWeight v)
    (h : ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ), v t * ∫ r in (0 : ℝ)..t, (v r)⁻¹ ≤ C) :
    IsContinuousEntireInt v hv := by
  obtain ⟨C, _, hbd⟩ := h
  refine ⟨entirePrimitive_clm_of_bound hv C fun f z ↦ ?_, fun _ _ ↦ rfl⟩
  calc ‖entirePrimitive f z‖ * v ‖z‖
      ≤ (‖f‖ * ∫ r in (0 : ℝ)..‖z‖, (v r)⁻¹) * v ‖z‖ :=
        mul_le_mul_of_nonneg_right (norm_entirePrimitive_le f z) (hv.nonneg (norm_nonneg z))
    _ = (v ‖z‖ * ∫ r in (0 : ℝ)..‖z‖, (v r)⁻¹) * ‖f‖ := by ring
    _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_right (hbd ‖z‖ (norm_nonneg z)) (norm_nonneg f)

/-- Sufficient vanishing radial integral criterion for compactness of `J` on
$H^\infty_v(\mathbb{C})$. -/
theorem isCompactEntireInt_of_integral_tendsto {v : ℝ → ℝ} (hv : IsEntireWeight v)
    (h : Tendsto (fun t : ℝ ↦ v t * ∫ r in (0 : ℝ)..t, (v r)⁻¹) atTop (𝓝 0)) :
    IsCompactEntireInt v hv := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (h.eventually (Iic_mem_nhds zero_lt_one))
  let R : ℝ := max R₀ 0
  let C : ℝ := max 1 (v 0 * ∫ r in (0 : ℝ)..R, (v r)⁻¹)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbdd : ∀ t ≥ (0 : ℝ), v t * ∫ r in (0 : ℝ)..t, (v r)⁻¹ ≤ C := fun t ht ↦ by
    rcases le_or_gt t R with htR | htR
    · exact (integral_inv_weight_mono_bound hv ht htR).trans (le_max_right _ _)
    · exact (hR₀ t ((le_max_left R₀ 0).trans htR.le)).trans (le_max_left _ _)
  obtain ⟨J, hJ⟩ := isContinuousEntireInt_of_integral_bound hv ⟨C, hC_pos, hbdd⟩
  refine ⟨J, hJ, isCompactOperator_of_tail_bound J fun ε hε ↦ ?_⟩
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (h.eventually (Iic_mem_nhds hε))
  refine ⟨max R₁ 0, le_max_right _ _, fun f hf z hz ↦ ?_⟩
  have h1 := hR₁ ‖z‖ ((le_max_left R₁ 0).trans hz)
  rw [hJ f z]
  calc ‖entirePrimitive f z‖ * v ‖z‖
      ≤ (‖f‖ * ∫ r in (0 : ℝ)..‖z‖, (v r)⁻¹) * v ‖z‖ :=
        mul_le_mul_of_nonneg_right (norm_entirePrimitive_le f z) (hv.nonneg (norm_nonneg z))
    _ = ‖f‖ * (v ‖z‖ * ∫ r in (0 : ℝ)..‖z‖, (v r)⁻¹) := by ring
    _ ≤ 1 * ε := mul_le_mul hf h1 (mul_nonneg (hv.nonneg (norm_nonneg z))
        (integral_inv_weight_nonneg hv le_rfl (norm_nonneg z))) zero_le_one
    _ = ε := one_mul ε

private lemma entireInt_tail_bound {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v) {c R t : ℝ}
    (hc : 0 < c) (hR : 0 < R) (ht : R ≤ t)
    (hbd : ∀ r ≥ R, c ≤ v r * derivWithin (fun s ↦ (v s)⁻¹) (Set.Ioi r) r) :
    v t * ∫ s in R..t, (v s)⁻¹ ≤ c⁻¹ := by
  let F : ℝ → ℝ := fun ρ ↦ c * ∫ s in R..ρ, (v s)⁻¹
  let G : ℝ → ℝ := fun ρ ↦ (v ρ)⁻¹ - (v R)⁻¹
  have hsub : Set.Icc R t ⊆ Set.Ici 0 := fun _ hx ↦ hR.le.trans hx.1
  have hF_cont : ContinuousOn F (Set.Icc R t) := by
    have hint := intervalIntegrable_inv_weight hv.isEntireWeight hR.le ht
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht, ← uIcc_of_le ht] at hint
    simpa [F, uIcc_of_le ht] using
      (intervalIntegral.continuousOn_primitive_interval hint).const_mul c
  have hF_deriv : ∀ x ∈ Set.Ico R t, HasDerivWithinAt F (c * (v x)⁻¹) (Set.Ici x) x :=
    fun x hx ↦ by
      have hx_pos : 0 < x := hR.trans_le hx.1
      have hmeas : StronglyMeasurableAtFilter (fun s : ℝ ↦ (v s)⁻¹) (𝓝 x) volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
          ((hv.isEntireWeight.continuousOn.mono fun _ (hy : _ ∈ Set.Ioi 0) ↦ hy.le).inv₀
            fun _ (hy : _ ∈ Set.Ioi 0) ↦ hv.isEntireWeight.ne_zero hy.le) x hx_pos
      have hcont : ContinuousAt (fun s : ℝ ↦ (v s)⁻¹) x :=
        (hv.isEntireWeight.continuousOn.continuousAt (Ici_mem_nhds hx_pos)).inv₀
          (hv.isEntireWeight.ne_zero hx_pos.le)
      exact (intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_inv_weight hv.isEntireWeight hR.le hx.1)
        hmeas hcont).hasDerivWithinAt.const_mul c
  have hG_cont : ContinuousOn G (Set.Icc R t) :=
    ((hv.isEntireWeight.continuousOn.mono hsub).inv₀
      fun _ hs ↦ hv.isEntireWeight.ne_zero (hsub hs)).sub continuousOn_const
  have hG_deriv : ∀ x ∈ Set.Ico R t,
      HasDerivWithinAt G (derivWithin (fun s ↦ (v s)⁻¹) (Set.Ioi x) x) (Set.Ici x) x :=
    fun x hx ↦ by
      have hx_pos : 0 < x := hR.trans_le hx.1
      obtain ⟨_, _, hvd, hveq⟩ := entireWeight_rightDeriv_spec hv hx_pos
      rw [← hveq, mul_comm (v x), mul_assoc,
        mul_inv_cancel₀ (hv.isEntireWeight.ne_zero hx_pos.le), mul_one] at hvd
      exact (hasDerivWithinAt_Ioi_iff_Ici.mp hvd).sub_const (v R)⁻¹
  have hle_deriv : ∀ x ∈ Set.Ico R t,
      c * (v x)⁻¹ ≤ derivWithin (fun s ↦ (v s)⁻¹) (Set.Ioi x) x := fun x hx ↦ by
    have hx_pos : 0 < x := hR.trans_le hx.1
    have h1 := mul_le_mul_of_nonneg_right (hbd x hx.1)
      (inv_nonneg.mpr (hv.isEntireWeight.nonneg hx_pos.le))
    rwa [mul_assoc, mul_comm (derivWithin _ _ _), ← mul_assoc,
      mul_inv_cancel₀ (hv.isEntireWeight.ne_zero hx_pos.le), one_mul] at h1
  have hfence := image_le_of_deriv_right_le_deriv_boundary hF_cont hF_deriv
    (by simp [F, G]) hG_cont hG_deriv hle_deriv (right_mem_Icc.mpr ht)
  have hvt : 0 < v t := hv.isEntireWeight.pos (hR.le.trans ht)
  have hle_inv : ∫ s in R..t, (v s)⁻¹ ≤ c⁻¹ * (v t)⁻¹ := by
    have h1 : c * ∫ s in R..t, (v s)⁻¹ ≤ (v t)⁻¹ :=
      hfence.trans (sub_le_self _ (inv_nonneg.mpr (hv.isEntireWeight.nonneg hR.le)))
    exact (le_inv_mul_iff₀ hc).mpr h1
  calc v t * ∫ s in R..t, (v s)⁻¹ ≤ v t * (c⁻¹ * (v t)⁻¹) :=
        mul_le_mul_of_nonneg_left hle_inv hvt.le
    _ = c⁻¹ := by rw [mul_left_comm, mul_inv_cancel₀ hvt.ne', mul_one]

/-- Right-derivative lower bound implies uniform weighted integral bound for any log-convex
entire weight `v`. -/
theorem integral_bound_of_rightDeriv_pos {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v)
    (h : ∃ c > (0 : ℝ), ∃ R > (0 : ℝ), ∀ r ≥ R,
      c ≤ v r * derivWithin (fun t ↦ (v t)⁻¹) (Set.Ioi r) r) :
    ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ), v t * ∫ r in (0 : ℝ)..t, (v r)⁻¹ ≤ C := by
  obtain ⟨c, hc, R, hR, hbd⟩ := h
  refine ⟨(v 0 * ∫ r in (0 : ℝ)..R, (v r)⁻¹) + c⁻¹,
    add_pos_of_nonneg_of_pos (mul_nonneg (hv.isEntireWeight.nonneg le_rfl)
      (integral_inv_weight_nonneg hv.isEntireWeight le_rfl hR.le)) (inv_pos.mpr hc),
    fun t ht ↦ ?_⟩
  rcases le_or_gt t R with htR | htR
  · exact (integral_inv_weight_mono_bound hv.isEntireWeight ht htR).trans
      (le_add_of_nonneg_right (inv_pos.mpr hc).le)
  · have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_weight hv.isEntireWeight le_rfl hR.le)
      (intervalIntegrable_inv_weight hv.isEntireWeight hR.le htR.le)
    rw [← hadd, mul_add]
    have hhead : v t * ∫ r in (0 : ℝ)..R, (v r)⁻¹ ≤ v 0 * ∫ r in (0 : ℝ)..R, (v r)⁻¹ :=
      mul_le_mul_of_nonneg_right (hv.isEntireWeight.le_zero ht)
        (integral_inv_weight_nonneg hv.isEntireWeight le_rfl hR.le)
    exact add_le_add hhead (entireInt_tail_bound hv hc hR htR.le hbd)

/-- Diverging right-derivative ratio implies vanishing weighted integral at infinity for any
log-convex entire weight `v`. -/
theorem integral_tendsto_of_rightDeriv_atTop {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v)
    (h : Tendsto (fun r : ℝ ↦ v r * derivWithin (fun t ↦ (v t)⁻¹) (Set.Ioi r) r)
      atTop atTop) :
    Tendsto (fun t : ℝ ↦ v t * ∫ r in (0 : ℝ)..t, (v r)⁻¹) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨R₀, hR₀⟩ := tendsto_atTop_atTop.mp h (2 / ε)
  let R : ℝ := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  let K : ℝ := ∫ r in (0 : ℝ)..R, (v r)⁻¹
  have hK : 0 ≤ K := integral_inv_weight_nonneg hv.isEntireWeight le_rfl hR.le
  have hlim : Tendsto (fun x : ℝ ↦ v x * K) atTop (𝓝 0) := by
    simpa only [zero_mul] using hv.isEntireWeight.tendsto_zero.mul_const K
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (by positivity :
    (0 : ℝ) < ε / 2)))
  refine ⟨max R R₁, fun t ht ↦ ?_⟩
  have htR : R ≤ t := (le_max_left R R₁).trans ht
  have ht0 : 0 ≤ t := hR.le.trans htR
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_weight hv.isEntireWeight le_rfl hR.le)
    (intervalIntegrable_inv_weight hv.isEntireWeight hR.le htR)
  have hhead : v t * K < ε / 2 := hR₁ t ((le_max_right R R₁).trans ht)
  have htail := entireInt_tail_bound hv (show 0 < 2 / ε by positivity) hR htR
    fun r hr ↦ hR₀ r ((le_max_left R₀ 1).trans hr)
  rw [inv_div] at htail
  have hnn : 0 ≤ v t * ∫ r in (0 : ℝ)..t, (v r)⁻¹ :=
    mul_nonneg (hv.isEntireWeight.nonneg ht0)
      (integral_inv_weight_nonneg hv.isEntireWeight le_rfl ht0)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, ← hadd, mul_add]
  linarith

/-- Necessary ratio upper bound for continuity of integration on $H^\infty_u(\mathbb{C})$ for
any entire weight `u`. -/
theorem isContinuousEntireInt_implies_quot_le {u : ℝ → ℝ} (hu : IsEntireWeight u)
    (hJ : IsContinuousEntireInt u hu) :
    ∃ C > (0 : ℝ), ∀ p ≥ 1, quotSeq (assocWeightSeq u) p / (p : ℝ) ≤ C := by
  obtain ⟨J, hJ⟩ := hJ
  have hJpos : 0 < ‖J‖ := (norm_nonneg J).lt_of_ne' fun h0 ↦ by
    have h1 := hJ (monomial u hu 0) 1
    rw [norm_eq_zero.mp h0, zero_apply, WeightedEntireInfty.zero_apply,
      entirePrimitive_monomial hu le_rfl 1] at h1
    simp only [Nat.cast_one, inv_one, monomial_apply, pow_one, one_mul] at h1
    exact zero_ne_one h1
  refine ⟨‖J‖, hJpos, fun p hp ↦ ?_⟩
  have hJf : J (monomial u hu (p - 1)) = ((p : ℂ)⁻¹) • monomial u hu p :=
    WeightedEntireInfty.ext fun z ↦ (hJ _ z).trans (entirePrimitive_monomial hu hp z)
  have hle := J.le_opNorm (monomial u hu (p - 1))
  rw [hJf, norm_smul, norm_inv, Complex.norm_natCast, ← assocWeightSeq_eq_norm_monomial hu p,
    ← assocWeightSeq_eq_norm_monomial hu (p - 1)] at hle
  rw [quotSeq_of_pos _ hp, div_le_iff₀ (Nat.cast_pos.mpr hp),
    div_le_iff₀ (assocWeightSeq_pos hu (p - 1))]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  calc assocWeightSeq u p = (p : ℝ) * ((p : ℝ)⁻¹ * assocWeightSeq u p) := by
        rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
    _ ≤ (p : ℝ) * (‖J‖ * assocWeightSeq u (p - 1)) := mul_le_mul_of_nonneg_left hle hp_pos.le
    _ = ‖J‖ * (p : ℝ) * assocWeightSeq u (p - 1) := by ring

/-- Necessary ratio decay for compactness of integration on $H^\infty_u(\mathbb{C})$ for any
entire weight `u`. -/
theorem isCompactEntireInt_implies_quot_tendsto_zero {u : ℝ → ℝ} (hu : IsEntireWeight u)
    (hJc : IsCompactEntireInt u hu) :
    Tendsto (fun p : ℕ ↦ quotSeq (assocWeightSeq u) p / (p : ℝ)) atTop (𝓝 0) := by
  obtain ⟨J, hJ, hJc⟩ := hJc
  let M := assocWeightSeq u
  have hMpos := assocWeightSeq_pos hu
  let f : ℕ → WeightedEntireInfty u hu := fun p ↦ ((M (p - 1) : ℂ)⁻¹) • monomial u hu (p - 1)
  have hf_norm : ∀ p : ℕ, ‖f p‖ ≤ 1 := fun p ↦ by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hMpos (p - 1)).le,
      ← assocWeightSeq_eq_norm_monomial hu (p - 1), inv_mul_cancel₀ (hMpos (p - 1)).ne']
  have hJf_eq : ∀ p ≥ 1, J (f p) = ((M (p - 1) : ℂ)⁻¹ * (p : ℂ)⁻¹) • monomial u hu p :=
    fun p hp ↦ WeightedEntireInfty.ext fun z ↦ by
      rw [map_smul, WeightedEntireInfty.smul_apply, hJ, entirePrimitive_monomial hu hp z,
        WeightedEntireInfty.smul_apply, monomial_apply]; ring
  have hpt : ∀ z : ℂ, Tendsto (fun p : ℕ ↦ J (f p) z) atTop (𝓝 0) := fun z ↦ by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (assocWeightSeq_tendsto_root hu) (2 * (‖z‖ + 1))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun p : ℕ ↦ ‖z‖ * (1 / 2 : ℝ) ^ (p - 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp (tendsto_sub_atTop_nat 1)).const_mul ‖z‖
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨max (N + 1) 2, fun p hp ↦ ?_⟩) hlim
    have hp1 : 1 ≤ p := by omega
    have hpm : 1 ≤ p - 1 := by omega
    have hMp_ge : (2 : ℝ) ^ (p - 1) * (‖z‖ + 1) ^ (p - 1) ≤ M (p - 1) := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) (hN (p - 1) (by omega)) (p - 1)).trans_eq
        (rpow_nat_inv_pow (hMpos (p - 1)).le hpm)
    have hzpow : ‖z‖ ^ p ≤ ‖z‖ * (‖z‖ + 1) ^ (p - 1) := by
      rw [← Nat.sub_add_cancel hp1, pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) (by linarith) _)
        (norm_nonneg z)
    have hpinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp1)
    rw [hJf_eq p hp1, WeightedEntireInfty.smul_apply, monomial_apply, norm_mul, norm_mul,
      norm_inv, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hMpos (p - 1)).le,
      Complex.norm_natCast, norm_pow]
    calc (M (p - 1))⁻¹ * (p : ℝ)⁻¹ * ‖z‖ ^ p
        ≤ ((2 : ℝ) ^ (p - 1) * (‖z‖ + 1) ^ (p - 1))⁻¹ * 1 * (‖z‖ * (‖z‖ + 1) ^ (p - 1)) := by
          gcongr
      _ = ‖z‖ * (1 / 2 : ℝ) ^ (p - 1) := by
          rw [div_pow, one_pow]
          have hnz : (‖z‖ + 1) ^ (p - 1) ≠ 0 := by positivity
          have hp2 : (2 : ℝ) ^ (p - 1) ≠ 0 := by positivity
          field_simp [hnz, hp2]
  have hJ_zero := tendsto_norm_zero_of_isCompactOperator hJc hf_norm hpt
  refine hJ_zero.congr' (eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)
  dsimp only [M]
  rw [hJf_eq p hp, norm_smul, norm_mul, norm_inv, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (hMpos (p - 1)).le, Complex.norm_natCast,
    ← assocWeightSeq_eq_norm_monomial hu p, quotSeq_of_pos _ hp]; ring

/-- Equivalence between uniform boundedness of `v(t) * ∫_0^t (v r)⁻¹ dr` on `[0, ∞)` and
`limsup < ⊤` in `EReal`. -/
theorem intop_integral_bdd_iff_limsup_lt_top {v : ℝ → ℝ} (hv : IsEntireWeight v) :
    (∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ), v t * ∫ r in (0 : ℝ)..t, (v r)⁻¹ ≤ C) ↔
      Filter.limsup (fun t : ℝ ↦ ((v t * ∫ r in (0 : ℝ)..t, (v r)⁻¹ : ℝ) : EReal)) atTop < ⊤ := by
  let g : ℝ → ℝ := fun t ↦ v t * ∫ r in (0 : ℝ)..t, (v r)⁻¹
  constructor
  · rintro ⟨C, _, hbd⟩
    have hle : Filter.limsup (fun t : ℝ ↦ (g t : EReal)) atTop ≤ (C : EReal) :=
      Filter.limsup_le_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨0, fun t ht ↦
        EReal.coe_le_coe_iff.mpr (hbd t ht)⟩)
    exact hle.trans_lt (EReal.coe_lt_top C)
  · intro hlt
    have hex : ∃ M : ℝ, 0 < M ∧ Filter.limsup (fun t : ℝ ↦ (g t : EReal)) atTop < (M : EReal) := by
      cases hval : Filter.limsup (fun t : ℝ ↦ (g t : EReal)) atTop with
      | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe 1⟩
      | top => rw [hval] at hlt; exact absurd hlt (lt_irrefl ⊤)
      | coe r => exact ⟨max r 0 + 1, by positivity,
          EReal.coe_lt_coe_iff.mpr (lt_of_le_of_lt (le_max_left r 0) (lt_add_one _))⟩
    obtain ⟨M, hM, hltM⟩ := hex
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hltM)
    let R : ℝ := max R₀ 0
    refine ⟨max M (v 0 * ∫ r in (0 : ℝ)..R, (v r)⁻¹), lt_of_lt_of_le hM (le_max_left _ _),
      fun t ht ↦ ?_⟩
    rcases le_or_gt t R with htR | htR
    · exact (integral_inv_weight_mono_bound hv ht htR).trans (le_max_right _ _)
    · exact (EReal.coe_lt_coe_iff.mp (hR₀ t ((le_max_left R₀ 0).trans htR.le))).le.trans
        (le_max_left _ _)

private lemma exists_quotSeq_interval {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) {p₀ : ℕ}
    (hp₀ : 1 ≤ p₀) {t : ℝ} (ht : quotSeq M p₀ ≤ t) :
    ∃ p : ℕ, p₀ ≤ p ∧ quotSeq M p ≤ t ∧ t < quotSeq M (p + 1) := by
  classical
  have hex : ∃ m : ℕ, p₀ ≤ m ∧ t < quotSeq M (m + 1) := by
    obtain ⟨Q, hQ⟩ := tendsto_atTop_atTop.mp hM.tendsto_quotSeq (t + 1)
    exact ⟨max Q p₀, le_max_right Q p₀, by linarith [hQ (max Q p₀ + 1) (by omega)]⟩
  let p : ℕ := Nat.find hex
  obtain ⟨hp_ge, hp_hi⟩ := Nat.find_spec hex
  refine ⟨p, hp_ge, ?_, hp_hi⟩
  by_cases hEq : p = p₀
  · rwa [hEq]
  · have hnot : ¬ t < quotSeq M (p - 1 + 1) := fun h ↦
      Nat.find_min hex (Nat.sub_lt (lt_of_lt_of_le (by omega) hp_ge) zero_lt_one) ⟨by omega, h⟩
    rw [Nat.sub_add_cancel (hp₀.trans hp_ge)] at hnot
    exact not_lt.mp hnot

/-- `\label{Intopthm}` (continuity part): 4-way equivalence for continuity of the integration
operator on $H^\infty_{v_M}(\mathbb{C})$ for a log-convex weight sequence `M`. -/
theorem intop_seqWeight_tfae {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    [ IsContinuousEntireInt (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ), seqWeight M t * ∫ r in (0 : ℝ)..t, (seqWeight M r)⁻¹ ≤ C,
      ∃ c > (0 : ℝ), ∃ R > (0 : ℝ), ∀ r ≥ R,
        c ≤ seqWeight M r * derivWithin (fun t ↦ (seqWeight M t)⁻¹) (Set.Ioi r) r,
      ∃ C > (0 : ℝ), ∀ p ≥ 1, quotSeq M p / (p : ℝ) ≤ C ].TFAE := by
  have hv := isEntireWeight_seqWeight hM.isWeightSeq
  have h14 : IsContinuousEntireInt (seqWeight M) hv →
      ∃ C > (0 : ℝ), ∀ p ≥ 1, quotSeq M p / (p : ℝ) ≤ C := fun hJ ↦ by
    obtain ⟨C, hC, hbd⟩ := isContinuousEntireInt_implies_quot_le hv hJ
    refine ⟨C, hC, fun p hp ↦ ?_⟩
    simpa [quotSeq_of_pos _ hp, assocWeightSeq_seqWeight hM] using hbd p hp
  have h43 : (∃ C > (0 : ℝ), ∀ p ≥ 1, quotSeq M p / (p : ℝ) ≤ C) →
      ∃ c > (0 : ℝ), ∃ R > (0 : ℝ), ∀ r ≥ R,
        c ≤ seqWeight M r * derivWithin (fun t ↦ (seqWeight M t)⁻¹) (Set.Ioi r) r := by
    rintro ⟨D, hD, hbd⟩
    refine ⟨(2 * D)⁻¹, by positivity, quotSeq M 1, hM.quotSeq_pos 1, fun r hr ↦ ?_⟩
    obtain ⟨p, hp, hlo, hhi⟩ := exists_quotSeq_interval hM le_rfl hr
    rw [seqWeight_mul_derivWithin_inv hM hp hlo hhi]
    have hr_pos : 0 < r := (hM.quotSeq_pos 1).trans_le hr
    have hq_le : quotSeq M (p + 1) ≤ D * ((p + 1 : ℕ) : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos p))).mp (hbd (p + 1) (by omega))
    have h2p : ((p + 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by norm_cast; omega
    have hr_le : r ≤ (2 * D) * (p : ℝ) := by nlinarith
    rw [le_div_iff₀ hr_pos, inv_mul_le_iff₀ (by positivity)]; exact hr_le
  have h34 : (∃ c > (0 : ℝ), ∃ R > (0 : ℝ), ∀ r ≥ R,
        c ≤ seqWeight M r * derivWithin (fun t ↦ (seqWeight M t)⁻¹) (Set.Ioi r) r) →
      ∃ C > (0 : ℝ), ∀ p ≥ 1, quotSeq M p / (p : ℝ) ≤ C := by
    classical
    rintro ⟨c, hc, R, hR, hbd⟩
    obtain ⟨p₀, hp₀_ge⟩ := tendsto_atTop_atTop.mp hM.tendsto_quotSeq R
    let q₀ : ℕ := max p₀ 1
    have hq₀1 : 1 ≤ q₀ := le_max_right p₀ 1
    have hRq₀ : R ≤ quotSeq M q₀ := hp₀_ge q₀ (le_max_left p₀ 1)
    obtain ⟨p₁, hp₁⟩ := tendsto_atTop_atTop.mp hM.tendsto_quotSeq (quotSeq M q₀ + 1)
    let q₁ : ℕ := max p₁ (q₀ + 1)
    have hq_tail : ∀ p ≥ q₁, quotSeq M p / (p : ℝ) ≤ c⁻¹ := fun p hp ↦ by
      have hq₀_lt : quotSeq M q₀ < quotSeq M p :=
        lt_of_lt_of_le (lt_add_one _) (hp₁ p ((le_max_left p₁ (q₀ + 1)).trans hp))
      have hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ p ∧ quotSeq M k = quotSeq M p := ⟨p, by omega, le_rfl, rfl⟩
      let k : ℕ := Nat.find hex
      obtain ⟨hk1, hkp, hk_eq⟩ := Nat.find_spec hex
      have hq₀_lt_k : q₀ < k := by
        by_contra hle
        have hmono := hM.monotoneOn_quotSeq hk1 hq₀1 (not_lt.mp hle)
        linarith
      have hkm1 : 1 ≤ k - 1 := by omega
      have hnot_eq : quotSeq M (k - 1) ≠ quotSeq M k := by
        have hmin := Nat.find_min hex (show k - 1 < k by omega)
        intro heq; exact hmin ⟨hkm1, by omega, heq.trans hk_eq⟩
      have hstrict : quotSeq M (k - 1) < quotSeq M k := lt_of_le_of_ne
        (hM.monotoneOn_quotSeq hkm1 hk1 (Nat.sub_le k 1)) hnot_eq
      have hRkm1 : R ≤ quotSeq M (k - 1) :=
        hRq₀.trans (hM.monotoneOn_quotSeq hq₀1 hkm1 (by omega))
      have hck : c * quotSeq M k ≤ ((k - 1 : ℕ) : ℝ) := by
        by_contra hlt; push Not at hlt
        let m : ℝ := max (quotSeq M (k - 1)) (((k - 1 : ℕ) : ℝ) / c)
        have hm_lt : m < quotSeq M k := max_lt hstrict ((div_lt_iff₀ hc).mpr (by linarith))
        let t : ℝ := (m + quotSeq M k) / 2
        have hlo : quotSeq M (k - 1) ≤ t := by
          have hmt : quotSeq M (k - 1) ≤ m := le_max_left _ _
          have hlt' : m < t := by dsimp only [t]; linarith [hm_lt]
          exact hmt.trans hlt'.le
        have hhi : t < quotSeq M ((k - 1) + 1) := by
          rw [Nat.sub_add_cancel hk1]; dsimp only [t]; linarith [hm_lt]
        have hderiv := hbd t (hRkm1.trans hlo)
        rw [seqWeight_mul_derivWithin_inv hM hkm1 hlo hhi] at hderiv
        have hm_ge : ((k - 1 : ℕ) : ℝ) / c ≤ m := le_max_right _ _
        have ht_pos : 0 < t := (hR.trans_le hRkm1).trans_le hlo
        have hlt_c : ((k - 1 : ℕ) : ℝ) < c * t := by
          have hmt : m < t := by dsimp only [t]; linarith [hm_lt]
          have := (div_lt_iff₀ hc).mp (lt_of_le_of_lt hm_ge hmt)
          linarith
        linarith [(le_div_iff₀ ht_pos).mp hderiv]
      have hck_p : quotSeq M p / (p : ℝ) ≤ c⁻¹ := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega)), ← inv_mul_le_iff₀ (inv_pos.mpr hc), inv_inv]
        calc c * quotSeq M p = c * quotSeq M k := by rw [hk_eq]
          _ ≤ ((k - 1 : ℕ) : ℝ) := hck
          _ ≤ (p : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ p)
      exact hck_p
    refine ⟨max c⁻¹ (1 + ∑ j ∈ Finset.Ico 1 q₁, quotSeq M j / (j : ℝ)),
      lt_of_lt_of_le (inv_pos.mpr hc) (le_max_left _ _), fun p hp ↦ ?_⟩
    by_cases hpq : p < q₁
    · exact (Finset.single_le_sum (f := fun j ↦ quotSeq M j / (j : ℝ))
        (fun j _ ↦ div_nonneg (hM.quotSeq_pos j).le (Nat.cast_nonneg j))
        (Finset.mem_Ico.mpr ⟨hp, hpq⟩)).trans ((le_add_of_nonneg_left zero_le_one).trans
          (le_max_right _ _))
    · exact (hq_tail p (not_lt.mp hpq)).trans (le_max_left _ _)
  tfae_have 1 → 4 := h14; tfae_have 4 → 3 := h43; tfae_have 3 → 4 := h34
  tfae_have 3 → 2 :=
    integral_bound_of_rightDeriv_pos (isLogConvexEntireWeight_seqWeight hM.isWeightSeq)
  tfae_have 2 → 1 := isContinuousEntireInt_of_integral_bound hv; tfae_finish

/-- `\label{Intopthm}` implication `(iv) ⇒ (v)`: `sup_{p ≥ 1} μ_p / p < ∞` implies
`SeqPreceq M (gevreySeq 1)`. -/
theorem intop_seqWeight_implies_preceq {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    (h : ∃ C > (0 : ℝ), ∀ p ≥ 1, quotSeq M p / (p : ℝ) ≤ C) : SeqPreceq M (gevreySeq 1) := by
  obtain ⟨C, hC, hbd⟩ := h
  have hfac : ∀ q : ℕ, (q.factorial : ℝ) = ∏ i ∈ Finset.Icc 1 q, (i : ℝ) := by
    intro q
    induction q with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ← ih, Nat.factorial_succ, Nat.cast_mul,
        mul_comm]
  refine (seqPreceq_iff M (gevreySeq 1)).mpr ⟨C, hC, fun p hp ↦ ?_⟩
  have hprod : M p ≤ C ^ p * (p.factorial : ℝ) := by
    rw [← prod_quotSeq_eq hM.ne_zero hM.zero_eq p, hfac p]
    have h1 : ∏ i ∈ Finset.Icc 1 p, quotSeq M i ≤ ∏ i ∈ Finset.Icc 1 p, C * (i : ℝ) :=
      Finset.prod_le_prod₀ (fun i _ ↦ (hM.quotSeq_pos i).le) fun i hi ↦
        (div_le_iff₀ (Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1)).mp
          (hbd i (Finset.mem_Icc.mp hi).1)
    simpa [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc] using h1
  rw [gevreySeq_one_eq_factorial]
  exact (Real.rpow_le_rpow (div_nonneg (hM.pos p).le (Nat.cast_nonneg _))
    ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos p))).mpr hprod)
    (by positivity)).trans_eq (rpow_inv_nat_pow hC.le hp)

/-- `\label{Intopthm}` (compactness part): 4-way equivalence for compactness of the integration
operator on $H^\infty_{v_M}(\mathbb{C})$ for a log-convex weight sequence `M`. -/
theorem compact_intop_seqWeight_tfae {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    [ IsCompactEntireInt (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      Tendsto (fun t : ℝ ↦ seqWeight M t * ∫ r in (0 : ℝ)..t, (seqWeight M r)⁻¹) atTop (𝓝 0),
      Tendsto (fun r : ℝ ↦
        seqWeight M r * derivWithin (fun t ↦ (seqWeight M t)⁻¹) (Set.Ioi r) r) atTop atTop,
      Tendsto (fun p : ℕ ↦ quotSeq M p / (p : ℝ)) atTop (𝓝 0) ].TFAE := by
  have hv := isEntireWeight_seqWeight hM.isWeightSeq
  have h14 : IsCompactEntireInt (seqWeight M) hv →
      Tendsto (fun p : ℕ ↦ quotSeq M p / (p : ℝ)) atTop (𝓝 0) := fun hJc ↦
    (isCompactEntireInt_implies_quot_tendsto_zero hv hJc).congr fun p ↦ by
      simp [quotSeq_def, assocWeightSeq_seqWeight hM]
  have h43 : Tendsto (fun p : ℕ ↦ quotSeq M p / (p : ℝ)) atTop (𝓝 0) →
      Tendsto (fun r : ℝ ↦
        seqWeight M r * derivWithin (fun t ↦ (seqWeight M t)⁻¹) (Set.Ioi r) r) atTop atTop := by
    intro hq; rw [tendsto_atTop_atTop]; intro B
    let K : ℝ := max B 1; have hK : 0 < K := zero_lt_one.trans_le (le_max_right B 1)
    obtain ⟨P, hP⟩ := eventually_atTop.mp (hq.eventually (Iic_mem_nhds (show (0 : ℝ) < (2 * K)⁻¹ by
      positivity)))
    let p₀ : ℕ := max P 1; have hp₀ : 1 ≤ p₀ := le_max_right P 1
    refine ⟨quotSeq M p₀, fun r hr ↦ ?_⟩
    obtain ⟨p, hpp₀, hlo, hhi⟩ := exists_quotSeq_interval hM hp₀ hr
    have hp1 : 1 ≤ p := hp₀.trans hpp₀
    rw [seqWeight_mul_derivWithin_inv hM hp1 hlo hhi]
    have hr_pos : 0 < r := (hM.quotSeq_pos p).trans_le hlo
    have hq_le : quotSeq M (p + 1) ≤ (2 * K)⁻¹ * ((p + 1 : ℕ) : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos p))).mp
        (hP (p + 1) (by omega))
    have h2p : ((p + 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by norm_cast; omega
    have hKr : K * r ≤ (p : ℝ) := by
      have hr2 : r ≤ (2 * K)⁻¹ * (2 * (p : ℝ)) :=
        hhi.le.trans (hq_le.trans (mul_le_mul_of_nonneg_left h2p (by positivity)))
      calc K * r ≤ K * ((2 * K)⁻¹ * (2 * (p : ℝ))) := mul_le_mul_of_nonneg_left hr2 hK.le
        _ = (p : ℝ) := by field_simp [hK.ne']
    exact (le_max_left B 1).trans ((le_div_iff₀ hr_pos).mpr hKr)
  have h34 : Tendsto (fun r : ℝ ↦
        seqWeight M r * derivWithin (fun t ↦ (seqWeight M t)⁻¹) (Set.Ioi r) r) atTop atTop →
      Tendsto (fun p : ℕ ↦ quotSeq M p / (p : ℝ)) atTop (𝓝 0) := by
    intro htop; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨R₀, hR₀⟩ := tendsto_atTop_atTop.mp htop (2 / ε)
    obtain ⟨p₀, hp₀⟩ := tendsto_atTop_atTop.mp hM.tendsto_quotSeq (max R₀ 1)
    let q₀ : ℕ := max p₀ 1; have hq₀1 : 1 ≤ q₀ := le_max_right p₀ 1
    have hRq₀ : max R₀ 1 ≤ quotSeq M q₀ := hp₀ q₀ (le_max_left p₀ 1)
    obtain ⟨p₁, hp₁⟩ := tendsto_atTop_atTop.mp hM.tendsto_quotSeq (quotSeq M q₀ + 1)
    refine ⟨max p₁ (q₀ + 1), fun p hp ↦ ?_⟩
    have hq₀_lt : quotSeq M q₀ < quotSeq M p :=
      lt_of_lt_of_le (lt_add_one _) (hp₁ p ((le_max_left p₁ (q₀ + 1)).trans hp))
    have hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ p ∧ quotSeq M k = quotSeq M p := ⟨p, by omega, le_rfl, rfl⟩
    let k : ℕ := Nat.find hex; obtain ⟨hk1, hkp, hk_eq⟩ := Nat.find_spec hex
    have hq₀_lt_k : q₀ < k := by
      by_contra hle; linarith [hM.monotoneOn_quotSeq hk1 hq₀1 (not_lt.mp hle)]
    have hkm1 : 1 ≤ k - 1 := by omega
    have hstrict : quotSeq M (k - 1) < quotSeq M k := lt_of_le_of_ne
      (hM.monotoneOn_quotSeq hkm1 hk1 (Nat.sub_le k 1)) fun heq ↦
        Nat.find_min hex (show k - 1 < k by omega) ⟨hkm1, by omega, heq.trans hk_eq⟩
    have hRkm1 : R₀ ≤ quotSeq M (k - 1) :=
      (le_max_left R₀ 1).trans (hRq₀.trans (hM.monotoneOn_quotSeq hq₀1 hkm1 (by omega)))
    have hck : (2 / ε) * quotSeq M k ≤ ((k - 1 : ℕ) : ℝ) := by
      by_contra hlt; push Not at hlt
      let m : ℝ := max (quotSeq M (k - 1)) (((k - 1 : ℕ) : ℝ) / (2 / ε))
      have hm_lt : m < quotSeq M k :=
        max_lt hstrict ((div_lt_iff₀ (by positivity : (0 : ℝ) < 2 / ε)).mpr (by linarith))
      let t : ℝ := (m + quotSeq M k) / 2
      have hlo : quotSeq M (k - 1) ≤ t := by
        have hmt : quotSeq M (k - 1) ≤ m := le_max_left _ _
        have hlt' : m < t := by dsimp only [t]; linarith [hm_lt]
        exact hmt.trans hlt'.le
      have hhi : t < quotSeq M ((k - 1) + 1) := by
        rw [Nat.sub_add_cancel hk1]; dsimp only [t]; linarith [hm_lt]
      have hderiv := hR₀ t (hRkm1.trans hlo)
      rw [seqWeight_mul_derivWithin_inv hM hkm1 hlo hhi] at hderiv
      have ht_pos : 0 < t := (hM.quotSeq_pos (k - 1)).trans_le hlo
      have hlt_c : ((k - 1 : ℕ) : ℝ) < (2 / ε) * t := by
        have hmt : m < t := by dsimp only [t]; linarith [hm_lt]
        exact ((div_lt_iff₀ (by positivity : (0 : ℝ) < 2 / ε)).mp
          (lt_of_le_of_lt (le_max_right _ _) hmt)).trans_eq (mul_comm _ _)
      linarith [(le_div_iff₀ ht_pos).mp hderiv]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hM.quotSeq_pos p).le
      (Nat.cast_nonneg p)), div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
    have hle : quotSeq M p ≤ (ε / 2) * (p : ℝ) := by
      rw [← hk_eq]
      calc quotSeq M k = (ε / 2) * ((2 / ε) * quotSeq M k) := by field_simp [hε.ne']
        _ ≤ (ε / 2) * ((k - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hck (by positivity)
        _ ≤ (ε / 2) * (p : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : k - 1 ≤ p)) (by positivity)
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    linarith [show (0 : ℝ) < (ε / 2) * (p : ℝ) by positivity]
  tfae_have 1 → 4 := h14; tfae_have 4 → 3 := h43; tfae_have 3 → 4 := h34
  tfae_have 3 → 2 :=
    integral_tendsto_of_rightDeriv_atTop (isLogConvexEntireWeight_seqWeight hM.isWeightSeq)
  tfae_have 2 → 1 := isCompactEntireInt_of_integral_tendsto hv; tfae_finish

/-- `\label{Intopthm}` implication `(iv)' ⇒ (v)'`: `μ_p / p → 0` implies
`SeqTriangle M (gevreySeq 1)`. -/
theorem compact_intop_seqWeight_implies_triangle {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    (h : Tendsto (fun p : ℕ ↦ quotSeq M p / (p : ℝ)) atTop (𝓝 0)) :
    SeqTriangle M (gevreySeq 1) := by
  refine (seqTriangle_iff_forall_le hM.pos isLCWeightSeq_gevreyOne.isWeightSeq.pos).mpr
    fun s hs ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (Iic_mem_nhds hs))
  let N₁ : ℕ := max N 1
  let B : ℝ := M N₁ / (s ^ N₁ * (N₁.factorial : ℝ))
  let C : ℝ := max B (1 + ∑ k ∈ Finset.range N₁, M k / (s ^ k * (k.factorial : ℝ)))
  have hC1 : 1 ≤ C := ((le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
    div_nonneg (hM.pos k).le (by positivity)))).trans (le_max_right _ _)
  have hfac_split : ∀ {a b : ℕ}, a ≤ b →
      (a.factorial : ℝ) * ∏ i ∈ Finset.Ioc a b, (i : ℝ) = (b.factorial : ℝ) := by
    intro a b hab
    induction hab with
    | refl => simp
    | @step k hk ih =>
      rw [Finset.prod_Ioc_succ_top hk, ← mul_assoc, ih, Nat.factorial_succ, Nat.cast_mul,
        mul_comm]
  refine ⟨C, hC1, fun p ↦ ?_⟩
  rw [gevreySeq_one_eq_factorial]
  by_cases hp : p < N₁
  · have hle : M p / (s ^ p * (p.factorial : ℝ)) ≤ C :=
      (Finset.single_le_sum (f := fun k ↦ M k / (s ^ k * (k.factorial : ℝ)))
        (fun k _ ↦ div_nonneg (hM.pos k).le (by positivity))
        (Finset.mem_range.mpr hp)).trans ((le_add_of_nonneg_left zero_le_one).trans
          (le_max_right _ _))
    exact ((div_le_iff₀ (mul_pos (pow_pos hs p) (Nat.cast_pos.mpr (Nat.factorial_pos p)))).mp
      hle).trans_eq (by ring)
  · have hNp : N₁ ≤ p := not_lt.mp hp
    have hprod_q : ∏ i ∈ Finset.Ioc N₁ p, quotSeq M i ≤ ∏ i ∈ Finset.Ioc N₁ p, s * (i : ℝ) :=
      Finset.prod_le_prod₀ (fun i _ ↦ (hM.quotSeq_pos i).le) fun i hi ↦ by
        have hiN := (Finset.mem_Ioc.mp hi).1
        exact (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mp
          (hN i ((le_max_left N 1).trans hiN.le))
    have hs_prod : ∏ i ∈ Finset.Ioc N₁ p, s * (i : ℝ) =
        s ^ (p - N₁) * ((p.factorial : ℝ) / (N₁.factorial : ℝ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ioc]
      congr 1
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N₁)), mul_comm, hfac_split hNp]
    calc M p = M N₁ * ∏ i ∈ Finset.Ioc N₁ p, quotSeq M i :=
          (mul_prod_Ioc_quotSeq hM.ne_zero hNp).symm
      _ ≤ M N₁ * (s ^ (p - N₁) * ((p.factorial : ℝ) / (N₁.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left (hprod_q.trans_eq hs_prod) (hM.pos N₁).le
      _ = B * s ^ p * (p.factorial : ℝ) := by
          dsimp only [B]
          have hpow : s ^ p = s ^ N₁ * s ^ (p - N₁) := by rw [← pow_add, Nat.add_sub_of_le hNp]
          rw [hpow]
          field_simp [hs.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N₁)]
      _ ≤ C * s ^ p * (p.factorial : ℝ) := by gcongr; exact le_max_left _ _

/-- `\label{Intopthm}` under moderate growth (continuity): full 5-way equivalence for
continuity of `J` on $H^\infty_{v_M}(\mathbb{C})$. -/
theorem intop_seqWeight_mg_tfae {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    (hmg : HasModerateGrowth M) :
    [ IsContinuousEntireInt (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ), seqWeight M t * ∫ r in (0 : ℝ)..t, (seqWeight M r)⁻¹ ≤ C,
      ∃ c > (0 : ℝ), ∃ R > (0 : ℝ), ∀ r ≥ R,
        c ≤ seqWeight M r * derivWithin (fun t ↦ (seqWeight M t)⁻¹) (Set.Ioi r) r,
      ∃ C > (0 : ℝ), ∀ p ≥ 1, quotSeq M p / (p : ℝ) ≤ C,
      SeqPreceq M (gevreySeq 1) ].TFAE := by
  have hbase := intop_seqWeight_tfae hM
  obtain ⟨B, _, hB⟩ := (hasModerateGrowth_iff_quot_mul_pow_le_root hM).mp hmg (-1)
  have h54 : SeqPreceq M (gevreySeq 1) → ∃ C > (0 : ℝ), ∀ p ≥ 1, quotSeq M p / (p : ℝ) ≤ C := by
    intro hpre; obtain ⟨C, hC, hle⟩ := (seqPreceq_iff M (gevreySeq 1)).mp hpre
    refine ⟨B * C, by positivity, fun p hp ↦ ?_⟩
    have h1 := hB p hp
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
    have h2 := hle p hp; rw [gevreySeq_one_eq_factorial] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  tfae_have 1 ↔ 2 := hbase.out 1 2; tfae_have 1 ↔ 3 := hbase.out 1 3
  tfae_have 1 ↔ 4 := hbase.out 1 4; tfae_have 4 → 5 := intop_seqWeight_implies_preceq hM
  tfae_have 5 → 4 := h54; tfae_finish

/-- `\label{Intopthm}` under moderate growth (compactness): full 5-way equivalence for
compactness of `J` on $H^\infty_{v_M}(\mathbb{C})$. -/
theorem compact_intop_seqWeight_mg_tfae {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    (hmg : HasModerateGrowth M) :
    [ IsCompactEntireInt (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      Tendsto (fun t : ℝ ↦ seqWeight M t * ∫ r in (0 : ℝ)..t, (seqWeight M r)⁻¹) atTop (𝓝 0),
      Tendsto (fun r : ℝ ↦
        seqWeight M r * derivWithin (fun t ↦ (seqWeight M t)⁻¹) (Set.Ioi r) r) atTop atTop,
      Tendsto (fun p : ℕ ↦ quotSeq M p / (p : ℝ)) atTop (𝓝 0),
      SeqTriangle M (gevreySeq 1) ].TFAE := by
  have hbase := compact_intop_seqWeight_tfae hM
  obtain ⟨B, _, hB⟩ := (hasModerateGrowth_iff_quot_mul_pow_le_root hM).mp hmg (-1)
  have h54 : SeqTriangle M (gevreySeq 1) →
      Tendsto (fun p : ℕ ↦ quotSeq M p / (p : ℝ)) atTop (𝓝 0) := fun hT ↦ by
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun p _ ↦
        div_nonneg (hM.quotSeq_pos p).le (Nat.cast_nonneg p)⟩)
      (eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)
      (by simpa [gevreySeq_one_eq_factorial] using
        ((seqTriangle_iff M (gevreySeq 1)).mp hT).const_mul B)
    have h1 := hB p hp
    rwa [Real.rpow_neg_one, ← div_eq_mul_inv, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
  tfae_have 1 ↔ 2 := hbase.out 1 2; tfae_have 1 ↔ 3 := hbase.out 1 3
  tfae_have 1 ↔ 4 := hbase.out 1 4
  tfae_have 4 → 5 := compact_intop_seqWeight_implies_triangle hM
  tfae_have 5 → 4 := h54; tfae_finish

/-- `\label{Intopthm}` under strong log-convexity: `(iv) ↔ M ⪯ G¹` holds, while both
`M ◁ G¹` and `μ_p / p → 0` fail. -/
theorem intop_seqWeight_stronglyLC_iff {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    (hSLC : IsStronglyLogConvexSeq M) :
    ((∃ C > (0 : ℝ), ∀ p ≥ 1, quotSeq M p / (p : ℝ) ≤ C) ↔ SeqPreceq M (gevreySeq 1)) ∧
      ¬ SeqTriangle M (gevreySeq 1) ∧
      ¬ Tendsto (fun p : ℕ ↦ quotSeq M p / (p : ℝ)) atTop (𝓝 0) := by
  have hq1_pos : 0 < quotSeq M 1 := hM.quotSeq_pos 1
  have hiff : (∃ C > (0 : ℝ), ∀ p ≥ 1, quotSeq M p / (p : ℝ) ≤ C) ↔
      SeqPreceq M (gevreySeq 1) := by
    refine ⟨intop_seqWeight_implies_preceq hM, fun hpre ↦ ?_⟩
    obtain ⟨C, _, hle⟩ := (seqPreceq_iff M (gevreySeq 1)).mp hpre
    have hbdd_root : BddAbove (Set.range fun p : ℕ ↦
        if p = 0 then (0 : ℝ) else (M p / (p.factorial : ℝ)) ^ ((p : ℝ)⁻¹)) := by
      refine ⟨max C 0, ?_⟩; rintro _ ⟨p, rfl⟩
      by_cases hp0 : p = 0
      · simp [hp0]
      · simp only [hp0, ↓reduceIte]
        exact ((gevreySeq_one_eq_factorial p ▸ hle p (Nat.one_le_iff_ne_zero.mpr hp0))).trans
          (le_max_left C 0)
    obtain ⟨B, hB⟩ := (hSLC.bddAbove_iff hM.zero_eq).mpr hbdd_root
    refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1), fun p hp ↦ ?_⟩
    have hleB : quotSeq M p / (p : ℝ) ≤ B := by
      simpa [show p ≠ 0 by omega] using hB (Set.mem_range_self p)
    exact hleB.trans (le_max_left B 1)
  have hnt1 : ¬ SeqTriangle M (gevreySeq 1) := fun hT ↦ by
    obtain ⟨p, hp⟩ := eventually_atTop.mp (((seqTriangle_iff M (gevreySeq 1)).mp hT).eventually
      (Iio_mem_nhds hq1_pos))
    have h1 := hp (max p 1) (le_max_left p 1)
    have h2 := hSLC.quotSeq_one_le_root_factorialDiv hM.zero_eq (le_max_right p 1)
    rw [gevreySeq_one_eq_factorial] at h1; linarith
  have hnt2 : ¬ Tendsto (fun p : ℕ ↦ quotSeq M p / (p : ℝ)) atTop (𝓝 0) := fun h0 ↦ by
    obtain ⟨_, hmono⟩ := (isStronglyLogConvexSeq_iff_monotoneOn M).mp hSLC
    obtain ⟨p, hp⟩ := eventually_atTop.mp (h0.eventually (Iio_mem_nhds hq1_pos))
    have h1 := hp (max p 1) (le_max_left p 1)
    have h2 : quotSeq M 1 / (1 : ℕ) ≤ quotSeq M (max p 1) / ((max p 1 : ℕ) : ℝ) :=
      hmono (le_rfl : 1 ≤ 1) (le_max_right p 1) (le_max_right p 1)
    simp only [Nat.cast_one, div_one] at h2; linarith
  exact ⟨hiff, hnt1, hnt2⟩

/-- `\label{Intopthmcor}`: for any strongly log-convex weight sequence `M`, the integration
operator `J` on $H^\infty_{v_M}(\mathbb{C})$ is not compact. -/
theorem not_isCompactEntireInt_of_stronglyLogConvex {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    (hSLC : IsStronglyLogConvexSeq M) :
    ¬ IsCompactEntireInt (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) := fun hJc ↦
  (intop_seqWeight_stronglyLC_iff hM hSLC).2.2
    (((compact_intop_seqWeight_tfae hM).out 1 4).mp hJc)

/-- Dilation scaling formula for the radial weight integral `v_c(t) * ∫_0^t (v_c r)⁻¹ dr`. -/
theorem dilateWeight_integral_eq (v : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    dilateWeight v c t * ∫ r in (0 : ℝ)..t, (dilateWeight v c r)⁻¹ =
      c⁻¹ * (v (c * t) * ∫ s in (0 : ℝ)..(c * t), (v s)⁻¹) := by
  have hint := intervalIntegral.integral_comp_mul_left (f := fun s ↦ (v s)⁻¹) (a := 0) (b := t)
    hc.ne'
  simp only [mul_zero, smul_eq_mul, dilateWeight_apply] at hint ⊢
  rw [hint]; ring

/-! ### Section 4: Surjectivity & Combined Theorems -/

private lemma not_seqTriangle_of_seqPreceq {A B : ℕ → ℝ} (hA : ∀ p, 0 < A p) (hB : ∀ p, 0 < B p)
    (hT : SeqTriangle A B) (hP : SeqPreceq B A) : False := by
  obtain ⟨C, hC, hle⟩ := (seqPreceq_iff B A).mp hP
  have h1 : Tendsto (fun p : ℕ ↦ (A p / B p) ^ ((p : ℝ)⁻¹) * C) atTop (𝓝 0) := by
    simpa using ((seqTriangle_iff A B).mp hT).mul_const C
  obtain ⟨p, hp⟩ := eventually_atTop.mp (h1.eventually (Iio_mem_nhds zero_lt_one))
  have hge : 1 ≤ (A (max p 1) / B (max p 1)) ^ (((max p 1 : ℕ) : ℝ)⁻¹) * C := by
    have hmul : (A (max p 1) / B (max p 1)) ^ (((max p 1 : ℕ) : ℝ)⁻¹) *
        (B (max p 1) / A (max p 1)) ^ (((max p 1 : ℕ) : ℝ)⁻¹) = 1 := by
      rw [← Real.mul_rpow (div_nonneg (hA _).le (hB _).le) (div_nonneg (hB _).le (hA _).le),
        div_mul_div_cancel₀ (hB _).ne', div_self (hA _).ne', Real.one_rpow]
    exact hmul.ge.trans (mul_le_mul_of_nonneg_left (hle _ (le_max_right p 1))
      (Real.rpow_nonneg (div_nonneg (hA _).le (hB _).le) _))
  linarith [hp (max p 1) (le_max_left p 1)]

/-- `\label{DiffIntopthmcor}` (part 1): `D` and `J` are simultaneously continuous on
$H^\infty_{v_M}(\mathbb{C})$ iff `M ≈ G¹`, in which case neither operator is compact. -/
theorem diffIntop_seqWeight_iff {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    ((IsContinuousEntireDiff (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) ∧
        IsContinuousEntireInt (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq)) ↔
      SeqEquiv M (gevreySeq 1)) ∧
    (SeqEquiv M (gevreySeq 1) →
      ¬ IsCompactEntireDiff (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) ∧
      ¬ IsCompactEntireInt (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq)) := by
  have hG1 := isLCWeightSeq_gevreyOne.isLogConvexWeightSeq
  have hiff : (IsContinuousEntireDiff (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) ∧
      IsContinuousEntireInt (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq)) ↔
      SeqEquiv M (gevreySeq 1) := by
    constructor
    · rintro ⟨hD, hJ⟩
      exact (seqEquiv_iff _ _).mpr
        ⟨intop_seqWeight_implies_preceq hM (((intop_seqWeight_tfae hM).out 1 4).mp hJ),
         ((diffop_seqWeight_tfae hM).out 1 4).mp hD⟩
    · intro hEq
      have hmg : HasModerateGrowth M :=
        (hasModerateGrowth_iff_of_seqEquiv hEq hM.pos hG1.pos hM.zero_eq hG1.zero_eq).mpr
          (hasModerateGrowth_gevreySeq zero_lt_one)
      exact ⟨((diffop_seqWeight_tfae hM).out 4 1).mp ((seqEquiv_iff _ _).mp hEq).2,
        ((intop_seqWeight_mg_tfae hM hmg).out 5 1).mp ((seqEquiv_iff _ _).mp hEq).1⟩
  refine ⟨hiff, fun hEq ↦ ⟨fun hDc ↦ ?_, fun hJc ↦ ?_⟩⟩
  · exact not_seqTriangle_of_seqPreceq hG1.pos hM.pos
      (((compact_diffop_seqWeight_tfae hM).out 1 4).mp hDc) ((seqEquiv_iff _ _).mp hEq).1
  · exact not_seqTriangle_of_seqPreceq hM.pos hG1.pos
      (compact_intop_seqWeight_implies_triangle hM
        (((compact_intop_seqWeight_tfae hM).out 1 4).mp hJc))
      ((seqEquiv_iff _ _).mp hEq).2

/-- `\label{DiffIntopthmcor}` (part 2): `D` and `J` on $H^\infty_{v_M}(\mathbb{C})$ can never be
simultaneously compact. -/
theorem not_compact_diff_and_int_seqWeight {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    ¬ (IsCompactEntireDiff (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) ∧
      IsCompactEntireInt (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq)) := by
  rintro ⟨hDc, hJc⟩
  have h1 := ((compact_diffop_seqWeight_tfae hM).out 1 5).mp hDc
  have h2 := ((compact_intop_seqWeight_tfae hM).out 1 4).mp hJc
  obtain ⟨p₁, hp₁⟩ := tendsto_atTop_atTop.mp h1 1
  obtain ⟨p₂, hp₂⟩ := eventually_atTop.mp (h2.eventually (Iio_mem_nhds zero_lt_one))
  linarith [hp₁ (max p₁ p₂) (le_max_left _ _), hp₂ (max p₁ p₂) (le_max_right _ _)]

/-- Banach bounded inverse step: if `D : H^\infty_v(\mathbb{C}) →L[ℂ] H^\infty_v(\mathbb{C})`
is continuous and surjective, then the integration operator `J` is continuous on
$H^\infty_v(\mathbb{C})$ for any entire weight `v`. -/
theorem isContinuousEntireInt_of_isContinuousSurjectiveEntireDiff {v : ℝ → ℝ}
    (hv : IsEntireWeight v) (hD : IsContinuousSurjectiveEntireDiff v hv) :
    IsContinuousEntireInt v hv := by
  obtain ⟨D, hD_eq, hD_surj⟩ := hD
  obtain ⟨C, _, hpre⟩ := D.exists_preimage_norm_le hD_surj
  refine ⟨entirePrimitive_clm_of_bound hv (2 * C) fun f z ↦ ?_, fun _ _ ↦ rfl⟩
  obtain ⟨x, hx_eq, hx_norm⟩ := hpre f
  have hderiv : deriv x = (f : ℂ → ℂ) := by
    ext w; rw [← hD_eq x w, hx_eq]
  have heq : entirePrimitive f z = x z - x 0 := by
    simpa [hderiv] using entirePrimitive_deriv x.differentiable z
  rw [heq]
  have hvz := hv.nonneg (norm_nonneg z)
  have h0 : ‖x 0‖ * v ‖z‖ ≤ ‖x‖ :=
    (mul_le_mul_of_nonneg_left (hv.le_zero (norm_nonneg z)) (norm_nonneg _)).trans
      (by simpa using x.norm_apply_mul_le 0)
  calc ‖x z - x 0‖ * v ‖z‖ ≤ (‖x z‖ + ‖x 0‖) * v ‖z‖ :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) hvz
    _ = ‖x z‖ * v ‖z‖ + ‖x 0‖ * v ‖z‖ := add_mul _ _ _
    _ ≤ ‖x‖ + ‖x‖ := add_le_add (x.norm_apply_mul_le z) h0
    _ ≤ 2 * C * ‖f‖ := by linarith

/-- Universal equivalence: differentiation on $H^\infty_v(\mathbb{C})$ is continuous and
surjective if and only if both `D` and `J` are continuous on $H^\infty_v(\mathbb{C})$. -/
theorem isContinuousSurjectiveEntireDiff_iff {v : ℝ → ℝ} (hv : IsEntireWeight v) :
    IsContinuousSurjectiveEntireDiff v hv ↔
      IsContinuousEntireDiff v hv ∧ IsContinuousEntireInt v hv := by
  constructor
  · intro hDS
    exact ⟨⟨hDS.choose, hDS.choose_spec.1⟩,
      isContinuousEntireInt_of_isContinuousSurjectiveEntireDiff hv hDS⟩
  · rintro ⟨⟨D, hD⟩, ⟨J, hJ⟩⟩
    refine ⟨D, hD, fun g ↦ ⟨J g, WeightedEntireInfty.ext fun z ↦ ?_⟩⟩
    have hJg : (J g : ℂ → ℂ) = entirePrimitive g := funext fun w ↦ hJ g w
    rw [hD (J g) z, hJg, deriv_entirePrimitive g.differentiable z]

/-- `\label{Intopthmcor}`: 3-way characterization of continuity and surjectivity of `D` on
$H^\infty_{v_M}(\mathbb{C})$ for a log-convex weight sequence `M`. -/
theorem isContinuousSurjectiveEntireDiff_seqWeight_tfae {M : ℕ → ℝ}
    (hM : IsLogConvexWeightSeq M) :
    [ IsContinuousSurjectiveEntireDiff (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ R > (0 : ℝ), ∀ r ≥ R,
        c ≤ seqWeight M r * derivWithin (fun t ↦ (seqWeight M t)⁻¹) (Set.Ioi r) r ∧
          seqWeight M r * derivWithin (fun t ↦ (seqWeight M t)⁻¹) (Set.Ioi r) r ≤ C,
      SeqEquiv M (gevreySeq 1) ].TFAE := by
  have hv := isEntireWeight_seqWeight hM.isWeightSeq
  have h13 : IsContinuousSurjectiveEntireDiff (seqWeight M) hv ↔ SeqEquiv M (gevreySeq 1) :=
    (isContinuousSurjectiveEntireDiff_iff hv).trans (diffIntop_seqWeight_iff hM).1
  have h23 := (rightDeriv_bounds_iff_exp_bounds
    (isLogConvexEntireWeight_seqWeight hM.isWeightSeq)).trans
    ((seqEquiv_gevreyOne_tfae hM).out 5 1)
  tfae_have 1 ↔ 3 := h13; tfae_have 2 ↔ 3 := h23; tfae_finish

/-- `\label{Intopthmcoru}`: 4-way characterization of continuity and surjectivity of `D` on
$H^\infty_u(\mathbb{C})$ for a normalized log-convex entire weight `u`. -/
theorem isContinuousSurjectiveEntireDiff_weight_tfae {u : ℝ → ℝ}
    (huNorm : IsNormalizedEntireWeight u) (huLC : IsLogConvexEntireWeight u) :
    [ IsContinuousSurjectiveEntireDiff u huNorm.isEntireWeight,
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ R > (0 : ℝ), ∀ r ≥ R,
        c ≤ u r * derivWithin (fun t ↦ (u t)⁻¹) (Set.Ioi r) r ∧
          u r * derivWithin (fun t ↦ (u t)⁻¹) (Set.Ioi r) r ≤ C,
      ∃ C ≥ (1 : ℝ), ∃ C₁ ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
        C₁⁻¹ * Real.exp (-C * t) ≤ u t ∧ u t ≤ C₁ * Real.exp (-t / C),
      SeqEquiv (assocWeightSeq u) (gevreySeq 1) ].TFAE := by
  obtain ⟨t, _, ht, _⟩ := exists_critical_points_zero_eq huNorm.isEntireWeight
  have hmu := assocWeightSeq_equiv_gevreyOne_tfae huNorm huLC ht
  have hM := isLogConvexWeightSeq_assocWeightSeq huNorm.isEntireWeight
    (huNorm.eq_one ⟨le_rfl, zero_le_one⟩)
  have h14 : IsContinuousSurjectiveEntireDiff u huNorm.isEntireWeight →
      SeqEquiv (assocWeightSeq u) (gevreySeq 1) := fun hDS ↦ by
    obtain ⟨hD, hJ⟩ := (isContinuousSurjectiveEntireDiff_iff huNorm.isEntireWeight).mp hDS
    exact (seqEquiv_iff _ _).mpr
      ⟨intop_seqWeight_implies_preceq hM (isContinuousEntireInt_implies_quot_le
          huNorm.isEntireWeight hJ),
        ((diffop_weight_tfae huNorm huLC ht).out 1 4).mp hD⟩
  have h41 : SeqEquiv (assocWeightSeq u) (gevreySeq 1) →
      IsContinuousSurjectiveEntireDiff u huNorm.isEntireWeight := fun hEq ↦ by
    obtain ⟨c, C, hc, _, R, hR, hbd⟩ := (hmu.out 1 6).mp hEq
    refine (isContinuousSurjectiveEntireDiff_iff huNorm.isEntireWeight).mpr ⟨?_, ?_⟩
    · exact ((diffop_weight_tfae huNorm huLC ht).out 4 1).mp ((seqEquiv_iff _ _).mp hEq).2
    · exact isContinuousEntireInt_of_integral_bound huNorm.isEntireWeight
        (integral_bound_of_rightDeriv_pos huLC ⟨c, hc, R, hR, fun r hr ↦ (hbd r hr).1⟩)
  tfae_have 1 ↔ 4 := ⟨h14, h41⟩; tfae_have 2 ↔ 4 := hmu.out 6 1
  tfae_have 3 ↔ 4 := hmu.out 5 1; tfae_finish

/-- `\label{finalDiffIntcor}` (part I): 3-way equivalence for surjectivity of `D`, simultaneous
continuity of `D` and `J`, and `M ≈ G¹` in the sequence-induced weight setting. -/
theorem final_diff_int_seqWeight_tfae {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    [ IsContinuousSurjectiveEntireDiff (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      IsContinuousEntireDiff (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq) ∧
        IsContinuousEntireInt (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      SeqEquiv M (gevreySeq 1) ].TFAE := by
  have hv := isEntireWeight_seqWeight hM.isWeightSeq
  tfae_have 1 ↔ 2 := isContinuousSurjectiveEntireDiff_iff hv
  tfae_have 2 ↔ 3 := (diffIntop_seqWeight_iff hM).1; tfae_finish

/-- `\label{finalDiffIntcor}` (part II): 5-way equivalence linking `D` and `J` on
$H^\infty_u(\mathbb{C})$ and $H^\infty_{v_{M^u}}(\mathbb{C})$ with `M^u ≈ G¹` for a normalized
log-convex entire weight `u`. -/
theorem final_diff_int_weight_tfae {u : ℝ → ℝ} (huNorm : IsNormalizedEntireWeight u)
    (huLC : IsLogConvexEntireWeight u) :
    [ IsContinuousSurjectiveEntireDiff u huNorm.isEntireWeight,
      IsContinuousEntireDiff u huNorm.isEntireWeight ∧
        IsContinuousEntireInt u huNorm.isEntireWeight,
      SeqEquiv (assocWeightSeq u) (gevreySeq 1),
      IsContinuousSurjectiveEntireDiff (seqWeight (assocWeightSeq u)) (isEntireWeight_seqWeight
        (isLogConvexWeightSeq_assocWeightSeq huNorm.isEntireWeight
          (huNorm.eq_one ⟨le_rfl, zero_le_one⟩)).isWeightSeq),
      IsContinuousEntireDiff (seqWeight (assocWeightSeq u)) (isEntireWeight_seqWeight
        (isLogConvexWeightSeq_assocWeightSeq huNorm.isEntireWeight
          (huNorm.eq_one ⟨le_rfl, zero_le_one⟩)).isWeightSeq) ∧
        IsContinuousEntireInt (seqWeight (assocWeightSeq u)) (isEntireWeight_seqWeight
          (isLogConvexWeightSeq_assocWeightSeq huNorm.isEntireWeight
            (huNorm.eq_one ⟨le_rfl, zero_le_one⟩)).isWeightSeq) ].TFAE := by
  have hM := isLogConvexWeightSeq_assocWeightSeq huNorm.isEntireWeight
    (huNorm.eq_one ⟨le_rfl, zero_le_one⟩)
  have hsurj := isContinuousSurjectiveEntireDiff_weight_tfae huNorm huLC
  have hseq := final_diff_int_seqWeight_tfae hM
  tfae_have 1 ↔ 2 := isContinuousSurjectiveEntireDiff_iff huNorm.isEntireWeight
  tfae_have 1 ↔ 3 := hsurj.out 1 4; tfae_have 3 ↔ 4 := hseq.out 3 1
  tfae_have 4 ↔ 5 := hseq.out 1 2; tfae_finish

end Papers.arxiv_2610_11902
