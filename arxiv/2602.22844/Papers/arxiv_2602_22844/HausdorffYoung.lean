module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruzhansky, Sergo A. Episkoposian,
   Rafik Yeghoyan, "Compactness and Spectral Properties of Multiplier Operators in the Walsh
   System", arXiv:2602.22844, https://arxiv.org/abs/2602.22844. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22844.WalshLp

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Walsh Hausdorff–Young Inequality, Dual Synthesis, and Summable Multipliers

This module establishes the Hausdorff–Young inequality for the Walsh system via Riesz–Thorin
interpolation between the `(L^1, ℓ^∞)` endpoint and Parseval's identity at `(L^2, ℓ^2)`,
together with the dual synthesis operator `ℓ^q → L^{q'}[0, 1]` (`1 ≤ q ≤ 2`), the contractive
`L^p ↪ L^q` embedding (`q ≤ p`) on `[0, 1]`, and unconditional constructions of bounded and
compact Walsh multipliers from `ℓ^p` symbols (`1 ≤ p ≤ 2`), `ℓ^2` symbols (`2 ≤ p ≤ ∞`), and
bounded symbols into `L^2` (`2 ≤ p ≤ ∞`).

## Main declarations

* `Papers.«arxiv-2602.22844».walsh_hausdorffYoung_eLpNorm`,
  `Papers.«arxiv-2602.22844».walshAnalysis`,
  `Papers.«arxiv-2602.22844».walsh_hausdorffYoung`: the Hausdorff–Young inequality for the Walsh
  system (`1 < p ≤ 2`, constant `1`, Lemma 2.3 `\label{lem:HY}`).
* `Papers.«arxiv-2602.22844».norm_finsetSum_walshLp_le`,
  `Papers.«arxiv-2602.22844».walshSynthesis`: dual synthesis map `ℓ^q →L[ℂ] L^{q'}[0, 1]` for
  `1 ≤ q ≤ 2` (correcting `\label{lem:synthesis}`).
* `Papers.«arxiv-2602.22844».lpInclusionCLM`: contractive embedding `L^p[0, 1] →L[ℂ] L^q[0, 1]`
  for `1 ≤ q ≤ p ≤ ∞`.
* `Papers.«arxiv-2602.22844».walshMultiplierOfMemℓp`,
  `Papers.«arxiv-2602.22844».walshMultiplierTwoOfBdd`,
  `Papers.«arxiv-2602.22844».walshMultiplierLpToL2OfBdd`,
  `Papers.«arxiv-2602.22844».walshMultiplierOfMemℓ2`: unconditional Walsh multipliers and
  norm/compactness estimates used across compactness, spectral, and counterexample modules.

## Source correspondence

Formalizes Lemma 2.3 (`\label{lem:HY}`) and provides the repaired synthesis and multiplier tools
for Section 2.3 (`\label{subsec:HYsynthesis}`), Theorem `\label{thm:spectrumL2}`, and Section 5
(`\label{sec:examples}`) of `Compactness_Walsh_System.tex`
(`arXiv:2602.22844`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_22844

section ExponentHelpers

theorem fact_one_le_ofReal {p : ℝ} (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩

theorem holderConjugate_ofReal {p : ℝ} (hp : 1 < p) :
    ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) := by
  rw [ENNReal.holderConjugate_iff]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hp0.le) (inv_nonneg.mpr hq0.le)]
  have hsum : p⁻¹ + (p / (p - 1))⁻¹ = 1 := by
    field_simp [hp0.ne', hp1.ne']
    ring
  rw [hsum, ENNReal.ofReal_one]

end ExponentHelpers

section HausdorffYoung

private noncomputable def walshAnalysisSimple :
    SimpleFunc ℝ ℂ →ₗ[ℂ] (ℕ →ₘ[Measure.count] ℂ) where
  toFun f := AEEqFun.mk (fun n ↦ walshCoeff (⇑f) n)
    (measurable_of_countable _).aestronglyMeasurable
  map_add' f g := by
    rw [AEEqFun.mk_add_mk, AEEqFun.mk_eq_mk]
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hf : Integrable (⇑f) unitIntervalVolume := f.integrable_of_isFiniteMeasure
    have hg : Integrable (⇑g) unitIntervalVolume := g.integrable_of_isFiniteMeasure
    simp only [walshCoeff_def, FunLike.coe_add, Pi.add_apply, add_mul]
    exact integral_add (integrable_mul_walshC hf n) (integrable_mul_walshC hg n)
  map_smul' c f := by
    rw [AEEqFun.smul_mk, AEEqFun.mk_eq_mk]
    refine Filter.Eventually.of_forall fun n ↦ ?_
    simp only [walshCoeff_def, RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      mul_assoc, integral_const_mul]

private theorem eLpNorm_walshAnalysisSimple (f : SimpleFunc ℝ ℂ) (q : ℝ≥0∞) :
    eLpNorm (walshAnalysisSimple f) q Measure.count =
      eLpNorm (fun n ↦ walshCoeff (⇑f) n) q Measure.count :=
  eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)

private theorem eLpNorm_walshCoeff_simpleFunc_top (f : SimpleFunc ℝ ℂ) :
    eLpNorm (fun n ↦ walshCoeff (⇑f) n) ∞ Measure.count ≤
      eLpNorm (⇑f) 1 unitIntervalVolume := by
  rw [eLpNorm_exponent_top .of_discrete]
  have hf : Integrable (⇑f) unitIntervalVolume := f.integrable_of_isFiniteMeasure
  have hbound : eLpNormEssSup (fun n ↦ walshCoeff (⇑f) n) Measure.count ≤
      ENNReal.ofReal (∫ x, ‖f x‖ ∂unitIntervalVolume) := by
    refine eLpNormEssSup_le_of_ae_eNorm_bound
      (C := ENNReal.ofReal (∫ x, ‖f x‖ ∂unitIntervalVolume))
      (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_walshCoeff_le_integral_norm hf n)
  refine hbound.trans_eq ?_
  rw [ofReal_integral_norm_eq_lintegral_eNorm hf,
    eLpNorm_one_eq_lintegral_eNorm f.aestronglyMeasurable]

private theorem eLpNorm_walshCoeff_simpleFunc_two (f : SimpleFunc ℝ ℂ) :
    eLpNorm (fun n ↦ walshCoeff (⇑f) n) 2 Measure.count =
      eLpNorm (⇑f) 2 unitIntervalVolume := by
  have hf2 : MemLp (⇑f) 2 unitIntervalVolume :=
    f.memLp_of_isFiniteMeasure 2 unitIntervalVolume
  let g : Lp ℂ 2 unitIntervalVolume := hf2.toLp (⇑f)
  have hcoeff : (fun n ↦ walshCoeff (⇑f) n) = ⇑(walshHilbertBasisC.repr g) := by
    ext n
    rw [walshHilbertBasisC_repr_apply, walshCoeff_congr_ae hf2.coeFn_toLp]
  rw [hcoeff, lp.eLpNorm_count, ← ofReal_norm, walshHilbertBasisC.repr.norm_map g,
    ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hf2.coeFn_toLp]

private theorem eLpNorm_walshCoeff_simpleFunc_le (f : SimpleFunc ℝ ℂ) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    eLpNorm (fun n ↦ walshCoeff (⇑f) n) p.conjExponent Measure.count ≤
      eLpNorm (⇑f) p unitIntervalVolume := by
  have hc1 : (1 : ℝ≥0∞).conjExponent = ∞ :=
    ENNReal.HolderConjugate.conjExponent_eq (h := .one_top)
  have hc2 : (2 : ℝ≥0∞).conjExponent = 2 := ENNReal.HolderConjugate.conjExponent_eq
  rcases hp1.eq_or_lt with rfl | hp1'
  · rw [hc1]
    exact eLpNorm_walshCoeff_simpleFunc_top f
  rcases hp2.eq_or_lt with rfl | hp2'
  · rw [hc2]
    exact (eLpNorm_walshCoeff_simpleFunc_two f).le
  obtain ⟨θ, hθ, hpθ⟩ := TauCeti.exists_inv_eq_of_mem_Ioo one_ne_zero ⟨hp1', hp2'⟩
  have hqθ : p.conjExponent⁻¹ = ENNReal.ofReal (1 - θ) * (∞ : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal θ * 2⁻¹ := by
    rw [← hc1, ← hc2]
    exact TauCeti.inv_conjExponent_eq_of_inv_eq le_rfl one_le_two (Ioo_subset_Icc_self hθ) hpθ
  have key := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm (μ := unitIntervalVolume)
    (ν := Measure.count) (T := walshAnalysisSimple) (M₀ := 1) (M₁ := 1)
    le_top one_le_two hθ hpθ hqθ
    (fun g ↦ by
      rw [eLpNorm_walshAnalysisSimple, ENNReal.coe_one, one_mul]
      exact eLpNorm_walshCoeff_simpleFunc_top g)
    (fun g ↦ by
      rw [eLpNorm_walshAnalysisSimple, ENNReal.coe_one, one_mul]
      exact (eLpNorm_walshCoeff_simpleFunc_two g).le)
    f
  simpa [eLpNorm_walshAnalysisSimple] using key

private theorem tendsto_sum_atTop {β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (S : Finset ℕ) (u : ℕ → ℕ → β) (v : ℕ → β)
    (hu : ∀ n ∈ S, Tendsto (fun k ↦ u k n) atTop (𝓝 (v n))) :
    Tendsto (fun k ↦ ∑ n ∈ S, u k n) atTop (𝓝 (∑ n ∈ S, v n)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    refine (hu a (Finset.mem_insert_self a s)).add ?_
    exact ih fun n hn ↦ hu n (Finset.mem_insert_of_mem hn)

/-- **Hausdorff–Young inequality in `eLpNorm` form** for the Walsh system (`1 ≤ p ≤ 2`). -/
theorem walsh_hausdorffYoung_eLpNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (f : Lp ℂ p unitIntervalVolume) :
    eLpNorm (fun n ↦ walshCoeff f n) p.conjExponent Measure.count ≤
      eLpNorm (f : ℝ → ℂ) p unitIntervalVolume := by
  have hc1 : (1 : ℝ≥0∞).conjExponent = ∞ :=
    ENNReal.HolderConjugate.conjExponent_eq (h := .one_top)
  have hc2 : (2 : ℝ≥0∞).conjExponent = 2 := ENNReal.HolderConjugate.conjExponent_eq
  rcases hp1.eq_or_lt with rfl | hp1'
  · rw [hc1, eLpNorm_exponent_top .of_discrete]
    have hf : Integrable (f : ℝ → ℂ) unitIntervalVolume := (Lp.memLp f).integrable le_rfl
    have hbound : eLpNormEssSup (fun n ↦ walshCoeff f n) Measure.count ≤
        ENNReal.ofReal (∫ x, ‖(f : ℝ → ℂ) x‖ ∂unitIntervalVolume) := by
      refine eLpNormEssSup_le_of_ae_eNorm_bound
        (C := ENNReal.ofReal (∫ x, ‖(f : ℝ → ℂ) x‖ ∂unitIntervalVolume))
        (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_walshCoeff_le_integral_norm hf n)
    refine hbound.trans_eq ?_
    rw [ofReal_integral_norm_eq_lintegral_eNorm hf,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
  rcases hp2.eq_or_lt with rfl | hp2'
  · rw [hc2]
    have hcoeff : (fun n ↦ walshCoeff f n) = ⇑(walshHilbertBasisC.repr f) := by
      ext n
      rw [walshHilbertBasisC_repr_apply]
    rw [hcoeff, lp.eLpNorm_count, ← ofReal_norm, walshHilbertBasisC.repr.norm_map f,
      ofReal_norm, Lp.eNorm_def]
  let q := p.conjExponent
  have hq_conj : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq_fact : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).mpr hp1'.ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hqr_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hp_top : p ≠ ∞ := (hp2'.trans ENNReal.ofNat_lt_top).ne
  have hf_meas : Measurable (f : ℝ → ℂ) := (Lp.stronglyMeasurable f).measurable
  let s : ℕ → SimpleFunc ℝ ℂ := fun k ↦
    SimpleFunc.approxOn (f : ℝ → ℂ) hf_meas (Set.range (f : ℝ → ℂ) ∪ {0}) 0 (by simp) k
  let g : ℕ → Lp ℂ p unitIntervalVolume := fun k ↦
    (SimpleFunc.memLp_approxOn_range hf_meas (Lp.memLp f) k).toLp (s k)
  have hg_tend : Tendsto g atTop (𝓝 f) := by
    have ht := SimpleFunc.tendsto_approxOn_range_Lp hp_top hf_meas (Lp.memLp f)
    rwa [Lp.toLp_coeFn f (Lp.memLp f)] at ht
  have hfin_bound : ∀ S : Finset ℕ, ∑ n ∈ S, ‖walshCoeff f n‖ ^ q.toReal ≤ ‖f‖ ^ q.toReal := by
    intro S
    have happrox : ∀ k : ℕ, ∑ n ∈ S, ‖walshCoeff (g k) n‖ ^ q.toReal ≤ ‖g k‖ ^ q.toReal := by
      intro k
      have hs_mem := SimpleFunc.memLp_approxOn_range hf_meas (Lp.memLp f) k
      have hhy := eLpNorm_walshCoeff_simpleFunc_le (s k) hp1 hp2
      rw [eLpNorm_count_eq_tsum hq0 hq_top] at hhy
      have hsum_le_e : ∑ n ∈ S, ENNReal.ofReal (‖walshCoeff (s k) n‖ ^ q.toReal) ≤
          ENNReal.ofReal (‖g k‖ ^ q.toReal) := by
        calc ∑ n ∈ S, ENNReal.ofReal (‖walshCoeff (s k) n‖ ^ q.toReal)
            = ∑ n ∈ S, ‖walshCoeff (s k) n‖ₑ ^ q.toReal := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqr_pos.le]
          _ ≤ ∑' n : ℕ, ‖walshCoeff (s k) n‖ₑ ^ q.toReal := sum_le_tsum S
          _ = ((∑' n : ℕ, ‖walshCoeff (s k) n‖ₑ ^ q.toReal) ^ (1 / q.toReal)) ^ q.toReal := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hqr_pos.ne', ENNReal.rpow_one]
          _ ≤ (eLpNorm (⇑(s k)) p unitIntervalVolume) ^ q.toReal :=
              ENNReal.rpow_le_rpow hhy hqr_pos.le
          _ = (ENNReal.ofReal ‖g k‖) ^ q.toReal := by
              rw [ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hs_mem.coeFn_toLp]
          _ = ENNReal.ofReal (‖g k‖ ^ q.toReal) :=
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (g k)) hqr_pos.le
      have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le_e
      rw [ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)] at hle_real
      refine le_trans (le_of_eq ?_) hle_real
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [walshCoeff_congr_ae hs_mem.coeFn_toLp, ENNReal.toReal_ofReal (by positivity)]
    have hlim_lhs : Tendsto (fun k ↦ ∑ n ∈ S, ‖walshCoeff (g k) n‖ ^ q.toReal) atTop
        (𝓝 (∑ n ∈ S, ‖walshCoeff f n‖ ^ q.toReal)) := by
      refine tendsto_sum_atTop S _ _ fun n _ ↦ ?_
      have hn : Tendsto (fun k ↦ walshCoeff (g k) n) atTop (𝓝 (walshCoeff f n)) := by
        have h : Tendsto (fun k ↦ walshCoeffCLM p n (g k)) atTop (𝓝 (walshCoeffCLM p n f)) :=
          (walshCoeffCLM p n).continuous.continuousAt.tendsto.comp hg_tend
        simpa only [walshCoeffCLM_apply] using h
      exact hn.norm.rpow_const (Or.inr hqr_pos.le)
    have hlim_rhs : Tendsto (fun k ↦ ‖g k‖ ^ q.toReal) atTop (𝓝 (‖f‖ ^ q.toReal)) :=
      hg_tend.norm.rpow_const (Or.inr hqr_pos.le)
    exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs happrox
  have hsumm : Summable fun n : ℕ ↦ ‖walshCoeff f n‖ ^ q.toReal :=
    summable_of_sum_le (fun _ ↦ by positivity) hfin_bound
  have hmem : Memℓp (walshCoeff f) q := (memℓp_gen_iff hqr_pos).mpr hsumm
  let c : lp (fun _ : ℕ ↦ ℂ) q := ⟨walshCoeff f, hmem⟩
  have htsum_le : ∑' n : ℕ, ‖walshCoeff f n‖ ^ q.toReal ≤ ‖f‖ ^ q.toReal :=
    Real.tsum_le_of_sum_le (fun _ ↦ by positivity) hfin_bound
  have hc_norm : ‖c‖ ≤ ‖f‖ := by
    rw [lp.norm_eq_tsum_rpow hqr_pos]
    calc (∑' n : ℕ, ‖walshCoeff f n‖ ^ q.toReal) ^ (1 / q.toReal)
        ≤ (‖f‖ ^ q.toReal) ^ (1 / q.toReal) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) htsum_le
            (one_div_pos.mpr hqr_pos).le
      _ = ‖f‖ := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hqr_pos.ne', Real.rpow_one]
  calc eLpNorm (fun n ↦ walshCoeff f n) q Measure.count
      = eLpNorm (⇑c) q Measure.count := rfl
    _ = ‖c‖ₑ := lp.eLpNorm_count c
    _ ≤ ‖f‖ₑ := by rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hc_norm
    _ = eLpNorm (f : ℝ → ℂ) p unitIntervalVolume := Lp.eNorm_def f

theorem memℓp_walshCoeff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (f : Lp ℂ p unitIntervalVolume) : Memℓp (walshCoeff f) p.conjExponent := by
  have hc0 : p.conjExponent ≠ 0 :=
    (ENNReal.HolderConjugate.pos (q := p) p.conjExponent).ne'
  rw [memℓp_iff_eLpNorm_count_lt_top hc0]
  exact (walsh_hausdorffYoung_eLpNorm hp1 hp2 f).trans_lt (Lp.eLpNorm_lt_top f)

theorem memℓp_walshCoeff' {p q : ℝ≥0∞} [Fact (1 ≤ p)] [hpq : p.HolderConjugate q]
    (hp2 : p ≤ 2) (f : Lp ℂ p unitIntervalVolume) : Memℓp (walshCoeff f) q := by
  have hq : q = p.conjExponent :=
    (@ENNReal.HolderConjugate.conjExponent_eq p q hpq).symm
  rw [hq]
  exact memℓp_walshCoeff Fact.out hp2 f

/-- **Walsh–Fourier analysis operator** `ℱ_W : L^p[0, 1] →L[ℂ] ℓ^q` (`1 ≤ p ≤ 2`,
`p.HolderConjugate q`) with operator norm `≤ 1`. -/
noncomputable def walshAnalysis (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp2 : p ≤ 2) :
    Lp ℂ p unitIntervalVolume →L[ℂ] lp (fun _ : ℕ ↦ ℂ) q :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨walshCoeff f, memℓp_walshCoeff' hp2 f⟩
      map_add' := fun f g ↦ by
        ext n
        change walshCoeff (⇑(f + g)) n = walshCoeff (⇑f) n + walshCoeff (⇑g) n
        rw [← walshCoeffCLM_apply p n (f + g), ← walshCoeffCLM_apply p n f,
          ← walshCoeffCLM_apply p n g, map_add]
      map_smul' := fun c f ↦ by
        ext n
        change walshCoeff (⇑(c • f)) n = c * walshCoeff (⇑f) n
        rw [← walshCoeffCLM_apply p n (c • f), ← walshCoeffCLM_apply p n f, map_smul, smul_eq_mul] }
    1 fun f ↦ by
      rw [one_mul, ← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ofReal_norm, ofReal_norm]
      have he := walsh_hausdorffYoung_eLpNorm Fact.out hp2 f
      have hq : p.conjExponent = q := @ENNReal.HolderConjugate.conjExponent_eq p q hpq
      rw [hq] at he
      let c : lp (fun _ : ℕ ↦ ℂ) q := ⟨walshCoeff f, memℓp_walshCoeff' hp2 f⟩
      change ‖c‖ₑ ≤ ‖f‖ₑ
      rw [← lp.eLpNorm_count c, Lp.eNorm_def]
      exact he

@[simp]
theorem walshAnalysis_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp2 : p ≤ 2) (f : Lp ℂ p unitIntervalVolume) (n : ℕ) :
    walshAnalysis p q hp2 f n = walshCoeff f n := by
  rw [walshAnalysis]
  rfl

theorem norm_walshAnalysis_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp2 : p ≤ 2) :
    ‖walshAnalysis p q hp2‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_walshAnalysis_apply_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp2 : p ≤ 2) (f : Lp ℂ p unitIntervalVolume) :
    ‖walshAnalysis p q hp2 f‖ ≤ ‖f‖ := by
  simpa using (walshAnalysis p q hp2).le_opNorm f |>.trans
    (mul_le_of_le_one_left (norm_nonneg f) (norm_walshAnalysis_le p q hp2))

/-- **Lemma 2.3 (`\label{lem:HY}`)**: For `1 < p ≤ 2` and `p' = p / (p - 1)`, there exists
`C_HY(p) > 0` (in fact `C_HY(p) = 1`) such that `‖ℱ_W f‖_{ℓ^{p'}} ≤ C_HY(p) * ‖f‖_{L^p}` for all
`f ∈ L^p[0, 1]`. -/
theorem walsh_hausdorffYoung {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : Lp ℂ (ENNReal.ofReal p) unitIntervalVolume,
        have _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
        have _ : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) :=
          holderConjugate_ofReal hp1
        have _ : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) :=
          ⟨ENNReal.HolderConjugate.one_le _ (ENNReal.ofReal p)⟩
        ‖walshAnalysis (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1)))
          (by simpa using ENNReal.ofReal_le_ofReal hp2) f‖ ≤ C * ‖f‖ := by
  have _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
  have _ : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) :=
    holderConjugate_ofReal hp1
  have _ : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) :=
    ⟨ENNReal.HolderConjugate.one_le _ (ENNReal.ofReal p)⟩
  refine ⟨1, zero_lt_one, fun f ↦ ?_⟩
  rw [one_mul]
  exact norm_walshAnalysis_apply_le (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1)))
    (by simpa using ENNReal.ofReal_le_ofReal hp2) f

end HausdorffYoung

section DualSynthesis

/-- **Repaired synthesis inequality for `1 ≤ q ≤ 2`**: for finite Walsh polynomials,
`‖∑_{n ∈ s} c_n W_n‖_{L^{q'}} ≤ ‖c|_{s}‖_{ℓ^q}`, where `1/q + 1/q' = 1`.
(Note: the paper's Lemma `\label{lem:synthesis}` mistakenly puts `ℓ^{p'}` on `c` for `1 < p < 2`;
see `Errata.lean` for formal counterexamples.) -/
theorem norm_finsetSum_walshLp_le {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [hq : q.HolderConjugate q'] (hq2 : q ≤ 2) (c : ℕ → ℂ) (s : Finset ℕ) :
    ‖∑ n ∈ s, c n • walshLp q' n‖ ≤
      if q = 1 then ∑ n ∈ s, ‖c n‖
      else (∑ n ∈ s, ‖c n‖ ^ q.toReal) ^ (1 / q.toReal) := by
  split_ifs with hq1
  · have hq'top : q' = ∞ :=
      (ENNReal.HolderConjugate.eq_top_iff_eq_one q' q).mpr hq1
    subst hq1
    refine (norm_sum_le s _).trans_eq ?_
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [norm_smul, norm_walshLp, mul_one]
  · have hq_top : q ≠ ∞ := (hq2.trans_lt ENNReal.ofNat_lt_top).ne
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top
    have hqp : q'.HolderConjugate q := hq.symm
    have hq'_top : q' ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q' q).mpr hq1
    have hq'_pos : 0 < q'.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq'_top
    have hreal_hc : q.toReal.HolderConjugate q'.toReal :=
      ENNReal.HolderConjugate.toReal_of_ne_top hq_top hq'_top
    let f : Lp ℂ q' unitIntervalVolume := ∑ n ∈ s, c n • walshLp q' n
    let e := MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ unitIntervalVolume q' q hq_top
    have hrhs_nn : 0 ≤ (∑ n ∈ s, ‖c n‖ ^ q.toReal) ^ (1 / q.toReal) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
    rw [← e.norm_map f]
    refine ContinuousLinearMap.opNorm_le_bound _ hrhs_nn fun g ↦ ?_
    rw [MeasureTheory.Lp.dualEquivOfHolderConjugate_apply]
    have hint_sum : ∫ x, (f : ℝ → ℂ) x * (g : ℝ → ℂ) x ∂unitIntervalVolume =
        ∑ n ∈ s, c n * walshCoeff g n := by
      have hg_int : Integrable (g : ℝ → ℂ) unitIntervalVolume := (Lp.memLp g).integrable Fact.out
      have hterm : ∀ n ∈ s,
          Integrable (fun x ↦ c n * walshC n x * (g : ℝ → ℂ) x) unitIntervalVolume :=
        fun n _ ↦ by
          have hb := (hg_int.bdd_mul (c := 1) (measurable_walshC n).aestronglyMeasurable
            (Filter.Eventually.of_forall fun _ ↦ by rw [norm_walshC])).const_mul (c n)
          exact hb.congr (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
      have hae : (fun x ↦ (f : ℝ → ℂ) x * (g : ℝ → ℂ) x) =ᵐ[unitIntervalVolume]
          fun x ↦ ∑ n ∈ s, c n * walshC n x * (g : ℝ → ℂ) x := by
        have h1 := Lp.coeFn_fun_finsetSum s (fun n ↦ c n • walshLp q' n)
        have h2 : ∀ n ∈ s, (⇑(c n • walshLp q' n) : ℝ → ℂ) =ᵐ[unitIntervalVolume]
            fun x ↦ c n * walshC n x := fun n _ ↦ by
          filter_upwards [Lp.coeFn_smul (c n) (walshLp q' n), coeFn_walshLp q' n] with x hx1 hx2
          rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
        filter_upwards [h1, (ae_ball_iff (Finset.countable_toSet s)).mpr h2] with x hx1 hx2
        dsimp only [f]
        rw [hx1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [hx2 n hn]
      rw [integral_congr_ae hae, integral_finsetSum s hterm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp_rw [walshCoeff_def, mul_assoc, integral_const_mul]
      congr 2
      ext x
      ring
    rw [hint_sum]
    calc ‖∑ n ∈ s, c n * walshCoeff g n‖
        ≤ ∑ n ∈ s, ‖c n‖ * ‖walshCoeff g n‖ := by
          refine (norm_sum_le s _).trans_eq ?_
          exact Finset.sum_congr rfl fun n _ ↦ norm_mul _ _
      _ ≤ (∑ n ∈ s, ‖c n‖ ^ q.toReal) ^ (1 / q.toReal) *
            (∑ n ∈ s, ‖walshCoeff g n‖ ^ q'.toReal) ^ (1 / q'.toReal) := by
          have hhol := Real.inner_le_Lp_mul_Lq_of_nonneg s hreal_hc
            (fun n _ ↦ norm_nonneg (c n)) (fun n _ ↦ norm_nonneg (walshCoeff g n))
          simpa using hhol
      _ ≤ (∑ n ∈ s, ‖c n‖ ^ q.toReal) ^ (1 / q.toReal) * ‖g‖ := by
          gcongr
          have hmem : Memℓp (walshCoeff g) q' := memℓp_walshCoeff' (p := q) (q := q') hq2 g
          have hsumm : Summable fun n ↦ ‖walshCoeff g n‖ ^ q'.toReal :=
            (memℓp_gen_iff hq'_pos).mp hmem
          have hhy : ‖walshAnalysis q q' hq2 g‖ ≤ ‖g‖ :=
            norm_walshAnalysis_apply_le q q' hq2 g
          rw [lp.norm_eq_tsum_rpow hq'_pos] at hhy
          refine le_trans ?_ hhy
          refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
            (one_div_pos.mpr hq'_pos).le
          simpa using hsumm.sum_le_tsum s (fun _ _ ↦ by positivity)

theorem summable_smul_walshLp_of_memℓp {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [hq : q.HolderConjugate q'] (hq2 : q ≤ 2) (c : lp (fun _ : ℕ ↦ ℂ) q) :
    Summable (fun n : ℕ ↦ c n • walshLp q' n) := by
  by_cases hq1 : q = 1
  · subst hq1
    have hnorm : Summable (fun n : ℕ ↦ ‖c n • walshLp q' n‖) := by
      have hc : Summable (fun n : ℕ ↦ ‖c n‖) := by
        simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp c.prop
      refine hc.congr fun n ↦ ?_
      rw [norm_smul, norm_walshLp, mul_one]
    exact hnorm.of_norm
  · have hq_top : q ≠ ∞ := (hq2.trans_lt ENNReal.ofNat_lt_top).ne
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top
    have hsumm : Summable (fun n : ℕ ↦ ‖c n‖ ^ q.toReal) := (memℓp_gen_iff hq_pos).mp c.prop
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hsumm (ε ^ q.toReal)
      (Real.rpow_pos_of_pos hε _)
    refine ⟨s, fun t hdisj ↦ ?_⟩
    have hsum_nonneg : 0 ≤ ∑ n ∈ t, ‖c n‖ ^ q.toReal :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hlt_pow : ∑ n ∈ t, ‖c n‖ ^ q.toReal < ε ^ q.toReal := by
      have hts := hs t hdisj
      rwa [Real.norm_of_nonneg hsum_nonneg] at hts
    have hfin := norm_finsetSum_walshLp_le (q := q) (q' := q') hq2 (⇑c) t
    simp only [hq1, ↓reduceIte] at hfin
    refine hfin.trans_lt ?_
    calc (∑ n ∈ t, ‖c n‖ ^ q.toReal) ^ (1 / q.toReal)
        < (ε ^ q.toReal) ^ (1 / q.toReal) :=
          Real.rpow_lt_rpow hsum_nonneg hlt_pow (one_div_pos.mpr hq_pos)
      _ = ε := by
          rw [← Real.rpow_mul hε.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

theorem norm_tsum_walshLp_le {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [hq : q.HolderConjugate q'] (hq2 : q ≤ 2) (c : lp (fun _ : ℕ ↦ ℂ) q) :
    ‖∑' n : ℕ, c n • walshLp q' n‖ ≤ ‖c‖ := by
  have hsumm := summable_smul_walshLp_of_memℓp (q' := q') hq2 c
  have htend : Tendsto (fun N : ℕ ↦ ‖∑ n ∈ Finset.range N, c n • walshLp q' n‖) atTop
      (𝓝 ‖∑' n : ℕ, c n • walshLp q' n‖) :=
    hsumm.hasSum.tendsto_sum_nat.norm
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun N ↦ ?_)
  have hfin := norm_finsetSum_walshLp_le (q := q) (q' := q') hq2 (⇑c) (Finset.range N)
  refine hfin.trans ?_
  by_cases hq1 : q = 1
  · subst hq1
    simp only [↓reduceIte]
    have hcs : Summable (fun n : ℕ ↦ ‖c n‖) := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp c.prop
    rw [lp.norm_eq_tsum_rpow (by norm_num)]
    simpa using hcs.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)
  · simp only [hq1, ↓reduceIte]
    have hq_top : q ≠ ∞ := (hq2.trans_lt ENNReal.ofNat_lt_top).ne
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top
    have hcs : Summable (fun n : ℕ ↦ ‖c n‖ ^ q.toReal) := (memℓp_gen_iff hq_pos).mp c.prop
    rw [lp.norm_eq_tsum_rpow hq_pos]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (hcs.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)) (one_div_pos.mpr hq_pos).le

/-- **Dual synthesis operator** `ℓ^q →L[ℂ] L^{q'}[0, 1]` for `1 ≤ q ≤ 2` and `q.HolderConjugate q'`,
mapping `c ↦ ∑' n, c n • W_n` with operator norm `≤ 1`. -/
noncomputable def walshSynthesis (q q' : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [hq : q.HolderConjugate q'] (hq2 : q ≤ 2) :
    lp (fun _ : ℕ ↦ ℂ) q →L[ℂ] Lp ℂ q' unitIntervalVolume :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ∑' n : ℕ, c n • walshLp q' n
      map_add' := fun c d ↦ by
        have hc := summable_smul_walshLp_of_memℓp (q' := q') hq2 c
        have hd := summable_smul_walshLp_of_memℓp (q' := q') hq2 d
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact hc.tsum_add hd
      map_smul' := fun α c ↦ by
        have hc := summable_smul_walshLp_of_memℓp (q' := q') hq2 c
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul]
        exact hc.tsum_const_smul α }
    1 fun c ↦ by rw [one_mul]; exact norm_tsum_walshLp_le hq2 c

theorem walshSynthesis_apply (q q' : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [hq : q.HolderConjugate q'] (hq2 : q ≤ 2) (c : lp (fun _ : ℕ ↦ ℂ) q) :
    walshSynthesis q q' hq2 c = ∑' n : ℕ, c n • walshLp q' n := by
  rw [walshSynthesis]
  rfl

theorem norm_walshSynthesis_le (q q' : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [hq : q.HolderConjugate q'] (hq2 : q ≤ 2) :
    ‖walshSynthesis q q' hq2‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_walshSynthesis_apply_le (q q' : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [hq : q.HolderConjugate q'] (hq2 : q ≤ 2) (c : lp (fun _ : ℕ ↦ ℂ) q) :
    ‖walshSynthesis q q' hq2 c‖ ≤ ‖c‖ :=
  norm_tsum_walshLp_le hq2 c

@[simp]
theorem walshCoeff_walshSynthesis (q q' : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [hq : q.HolderConjugate q'] (hq2 : q ≤ 2) (c : lp (fun _ : ℕ ↦ ℂ) q) (m : ℕ) :
    walshCoeff (walshSynthesis q q' hq2 c) m = c m := by
  have hsumm := summable_smul_walshLp_of_memℓp (q' := q') hq2 c
  rw [walshSynthesis_apply, ← walshCoeffCLM_apply q' m,
    (walshCoeffCLM q' m).map_tsum hsumm]
  have hterm : ∀ n : ℕ, walshCoeffCLM q' m (c n • walshLp q' n) = if n = m then c m else 0 := by
    intro n
    rw [map_smul, smul_eq_mul, walshCoeffCLM_apply, walshCoeff_walshLp]
    split_ifs with hnm
    · subst hnm; simp
    · simp
  rw [tsum_congr hterm, tsum_ite_eq m (fun _ ↦ c m)]

@[simp]
theorem walshSynthesis_single (q q' : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [hq : q.HolderConjugate q'] (hq2 : q ≤ 2) (n : ℕ) (z : ℂ) :
    walshSynthesis q q' hq2 (lp.single (E := fun _ : ℕ ↦ ℂ) q n z) = z • walshLp q' n := by
  rw [walshSynthesis_apply]
  refine (tsum_eq_single n fun m hm ↦ ?_).trans ?_
  · rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) q n z hm, zero_smul]
  · rw [lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) q n z]

end DualSynthesis

section LpInclusionAndMultipliers

/-- **Contractive embedding `L^p[0, 1] →L[ℂ] L^q[0, 1]`** for `1 ≤ q ≤ p ≤ ∞`. -/
noncomputable def lpInclusionCLM (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p) :
    Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ q unitIntervalVolume :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent hqp).toLp (f : ℝ → ℂ)
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        let f' : Lp ℂ q unitIntervalVolume := ((Lp.memLp f).mono_exponent hqp).toLp (f : ℝ → ℂ)
        let g' : Lp ℂ q unitIntervalVolume := ((Lp.memLp g).mono_exponent hqp).toLp (g : ℝ → ℂ)
        have hf : (⇑f' : ℝ → ℂ) =ᵐ[unitIntervalVolume] (f : ℝ → ℂ) :=
          ((Lp.memLp f).mono_exponent hqp).coeFn_toLp
        have hg : (⇑g' : ℝ → ℂ) =ᵐ[unitIntervalVolume] (g : ℝ → ℂ) :=
          ((Lp.memLp g).mono_exponent hqp).coeFn_toLp
        have hfg := ((Lp.memLp (f + g)).mono_exponent hqp).coeFn_toLp
        filter_upwards [hfg, Lp.coeFn_add f' g', hf, hg, Lp.coeFn_add f g] with x hx1 hx2 hx3 hx4
          hx5
        rw [hx1, hx5, Pi.add_apply, hx2, Pi.add_apply, hx3, hx4]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff]
        let f' : Lp ℂ q unitIntervalVolume := ((Lp.memLp f).mono_exponent hqp).toLp (f : ℝ → ℂ)
        have hf : (⇑f' : ℝ → ℂ) =ᵐ[unitIntervalVolume] (f : ℝ → ℂ) :=
          ((Lp.memLp f).mono_exponent hqp).coeFn_toLp
        have hcf := ((Lp.memLp (c • f)).mono_exponent hqp).coeFn_toLp
        filter_upwards [hcf, Lp.coeFn_smul c f', hf, Lp.coeFn_smul c f] with x hx1 hx2 hx3 hx4
        dsimp only [RingHom.id_apply] at *
        rw [hx1, hx4, Pi.smul_apply, hx2, Pi.smul_apply, hx3] }
    1 fun f ↦ by
      rw [one_mul, ← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ofReal_norm, ofReal_norm,
        Lp.eNorm_def, Lp.eNorm_def]
      let f' : Lp ℂ q unitIntervalVolume := ((Lp.memLp f).mono_exponent hqp).toLp (f : ℝ → ℂ)
      change eLpNorm (f' : ℝ → ℂ) q unitIntervalVolume ≤ eLpNorm (f : ℝ → ℂ) p unitIntervalVolume
      rw [eLpNorm_congr_ae ((Lp.memLp f).mono_exponent hqp).coeFn_toLp]
      exact eLpNorm_le_eLpNorm_of_exponent_le hqp

theorem coeFn_lpInclusionCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p)
    (f : Lp ℂ p unitIntervalVolume) :
    (⇑(lpInclusionCLM p q hqp f) : ℝ → ℂ) =ᵐ[unitIntervalVolume] (f : ℝ → ℂ) :=
  ((Lp.memLp f).mono_exponent hqp).coeFn_toLp

theorem norm_lpInclusionCLM_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p) :
    ‖lpInclusionCLM p q hqp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_lpInclusionCLM_apply_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p)
    (f : Lp ℂ p unitIntervalVolume) :
    ‖lpInclusionCLM p q hqp f‖ ≤ ‖f‖ := by
  simpa using (lpInclusionCLM p q hqp).le_opNorm f |>.trans
    (mul_le_of_le_one_left (norm_nonneg f) (norm_lpInclusionCLM_le p q hqp))

@[simp]
theorem lpInclusionCLM_walshLp (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p) (n : ℕ) :
    lpInclusionCLM p q hqp (walshLp p n) = walshLp q n := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_lpInclusionCLM hqp (walshLp p n), coeFn_walshLp p n,
    coeFn_walshLp q n] with x h1 h2 h3
  rw [h1, h2, h3]

@[simp]
theorem walshCoeff_lpInclusionCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p)
    (f : Lp ℂ p unitIntervalVolume) (n : ℕ) :
    walshCoeff (lpInclusionCLM p q hqp f) n = walshCoeff f n :=
  walshCoeff_congr_ae (coeFn_lpInclusionCLM hqp f) n

private theorem memℓp_mul_of_memℓp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (a : lp (fun _ : ℕ ↦ ℂ) p) (b : lp (fun _ : ℕ ↦ ℂ) q) :
    Memℓp (fun n ↦ a n * b n) 1 ∧
      (∑' n : ℕ, ‖a n * b n‖) ≤ ‖a‖ * ‖b‖ := by
  have hp_pos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  by_cases hp1 : p = 1
  · subst hp1
    have hqtop : q = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).mpr rfl
    subst hqtop
    have ha_sum : Summable (fun n : ℕ ↦ ‖a n‖) := by
      simpa using (memℓp_gen_iff hp_pos).mp a.prop
    have hb_le : ∀ n : ℕ, ‖b n‖ ≤ ‖b‖ := fun n ↦ lp.norm_apply_le_norm (by simp) b n
    have hprod_sum : Summable (fun n : ℕ ↦ ‖a n * b n‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (ha_sum.mul_right ‖b‖)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb_le n) (norm_nonneg _)
    refine ⟨(memℓp_gen_iff hp_pos).mpr (by simpa using hprod_sum), ?_⟩
    calc ∑' n : ℕ, ‖a n * b n‖
        ≤ ∑' n : ℕ, ‖a n‖ * ‖b‖ := hprod_sum.tsum_le_tsum
          (fun n ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb_le n) (norm_nonneg _))
          (ha_sum.mul_right ‖b‖)
      _ = (∑' n : ℕ, ‖a n‖) * ‖b‖ := tsum_mul_right
      _ = ‖a‖ * ‖b‖ := by
          rw [lp.norm_eq_tsum_rpow hp_pos]
          simp
  · by_cases hptop : p = ∞
    · subst hptop
      have hq1 : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).mp rfl
      subst hq1
      have hb_sum : Summable (fun n : ℕ ↦ ‖b n‖) := by
        simpa using (memℓp_gen_iff hp_pos).mp b.prop
      have ha_le : ∀ n : ℕ, ‖a n‖ ≤ ‖a‖ := fun n ↦ lp.norm_apply_le_norm (by simp) a n
      have hprod_sum : Summable (fun n : ℕ ↦ ‖a n * b n‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (hb_sum.mul_left ‖a‖)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (ha_le n) (norm_nonneg _)
      refine ⟨(memℓp_gen_iff hp_pos).mpr (by simpa using hprod_sum), ?_⟩
      calc ∑' n : ℕ, ‖a n * b n‖
          ≤ ∑' n : ℕ, ‖a‖ * ‖b n‖ := hprod_sum.tsum_le_tsum
            (fun n ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha_le n) (norm_nonneg _))
            (hb_sum.mul_left ‖a‖)
        _ = ‖a‖ * ∑' n : ℕ, ‖b n‖ := tsum_mul_left
        _ = ‖a‖ * ‖b‖ := by
            rw [lp.norm_eq_tsum_rpow hp_pos]
            simp
    · have hqp : q.HolderConjugate p := hpq.symm
      have hqtop : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).mpr hp1
      have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hptop
      have hqr_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hqtop
      have hreal_hc : p.toReal.HolderConjugate q.toReal :=
        ENNReal.HolderConjugate.toReal_of_ne_top hptop hqtop
      have ha_sum : Summable (fun n : ℕ ↦ ‖a n‖ ^ p.toReal) := (memℓp_gen_iff hpr_pos).mp a.prop
      have hb_sum : Summable (fun n : ℕ ↦ ‖b n‖ ^ q.toReal) := (memℓp_gen_iff hqr_pos).mp b.prop
      have hfin : ∀ s : Finset ℕ, ∑ n ∈ s, ‖a n * b n‖ ≤ ‖a‖ * ‖b‖ := by
        intro s
        calc ∑ n ∈ s, ‖a n * b n‖
            = ∑ n ∈ s, ‖a n‖ * ‖b n‖ := Finset.sum_congr rfl fun n _ ↦ norm_mul _ _
          _ ≤ (∑ n ∈ s, ‖a n‖ ^ p.toReal) ^ (1 / p.toReal) *
                (∑ n ∈ s, ‖b n‖ ^ q.toReal) ^ (1 / q.toReal) := by
              simpa using Real.inner_le_Lp_mul_Lq_of_nonneg s hreal_hc
                (fun n _ ↦ norm_nonneg (a n)) (fun n _ ↦ norm_nonneg (b n))
          _ ≤ ‖a‖ * ‖b‖ := by
              rw [lp.norm_eq_tsum_rpow hpr_pos, lp.norm_eq_tsum_rpow hqr_pos]
              have hnn1 : 0 ≤ (∑ n ∈ s, ‖b n‖ ^ q.toReal) ^ (1 / q.toReal) :=
                Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _
              have hnn2 : 0 ≤ (∑' n : ℕ, ‖a n‖ ^ p.toReal) ^ (1 / p.toReal) :=
                Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _
              refine mul_le_mul ?_ ?_ hnn1 hnn2
              · exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
                  (ha_sum.sum_le_tsum s fun _ _ ↦ by positivity) (one_div_pos.mpr hpr_pos).le
              · exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
                  (hb_sum.sum_le_tsum s fun _ _ ↦ by positivity) (one_div_pos.mpr hqr_pos).le
      have hprod_sum : Summable (fun n : ℕ ↦ ‖a n * b n‖) :=
        summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
      exact ⟨(memℓp_gen_iff hp_pos).mpr (by simpa using hprod_sum),
        Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hfin⟩

private noncomputable def lpMulToℓ1 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (a : lp (fun _ : ℕ ↦ ℂ) p) :
    lp (fun _ : ℕ ↦ ℂ) q →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ ⟨fun n ↦ a n * b n, (memℓp_mul_of_memℓp a b).1⟩
      map_add' := fun b c ↦ by
        ext n
        change a n * (b n + c n) = a n * b n + a n * c n
        ring
      map_smul' := fun α b ↦ by
        ext n
        change a n * (α * b n) = α * (a n * b n)
        ring }
    ‖a‖ fun b ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
      exact (memℓp_mul_of_memℓp a b).2

@[simp]
private theorem lpMulToℓ1_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (a : lp (fun _ : ℕ ↦ ℂ) p) (b : lp (fun _ : ℕ ↦ ℂ) q) (n : ℕ) :
    lpMulToℓ1 a b n = a n * b n := by
  rw [lpMulToℓ1]
  rfl

private theorem norm_lpMulToℓ1_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (a : lp (fun _ : ℕ ↦ ℂ) p) :
    ‖lpMulToℓ1 (q := q) a‖ ≤ ‖a‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _

private noncomputable def lpTail {p : ℝ≥0∞} (a : lp (fun _ : ℕ ↦ ℂ) p) (N : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) p :=
  ⟨fun n ↦ if n ≤ N then 0 else a n,
    a.prop.mono' fun n ↦ by dsimp only; split_ifs <;> simp⟩

private theorem lpTail_apply {p : ℝ≥0∞} (a : lp (fun _ : ℕ ↦ ℂ) p) (N n : ℕ) :
    lpTail a N n = if n ≤ N then 0 else a n :=
  rfl

private theorem tsum_lpTail_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (a : lp (fun _ : ℕ ↦ ℂ) p) (N : ℕ) :
    let r := p.toReal
    ∑' n : ℕ, ‖lpTail a N n‖ ^ r =
      (∑' n : ℕ, ‖a n‖ ^ r) - ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ r := by
  intro r
  have hp_pos : 0 < r := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have ha_sum : Summable (fun n : ℕ ↦ ‖a n‖ ^ r) := (memℓp_gen_iff hp_pos).mp a.prop
  have ht_sum : Summable (fun n : ℕ ↦ ‖lpTail a N n‖ ^ r) :=
    (memℓp_gen_iff hp_pos).mp (lpTail a N).prop
  have h1 := ht_sum.sum_add_tsum_nat_add (N + 1)
  have h2 := ha_sum.sum_add_tsum_nat_add (N + 1)
  have hzero : ∑ i ∈ Finset.range (N + 1), ‖lpTail a N i‖ ^ r = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi_le : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have h0 : lpTail a N i = 0 := by simp [lpTail_apply, hi_le]
      rw [h0, norm_zero, Real.zero_rpow hp_pos.ne']
  have hshift : ∑' i : ℕ, ‖lpTail a N (i + (N + 1))‖ ^ r =
      ∑' i : ℕ, ‖a (i + (N + 1))‖ ^ r := by
    refine tsum_congr fun i ↦ ?_
    have hnot : ¬ (i + (N + 1) ≤ N) := by omega
    simp [lpTail_apply, hnot]
  rw [hzero, zero_add, hshift] at h1
  exact h1.symm.trans (eq_sub_of_add_eq' h2)

private theorem tendsto_lpTail_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (a : lp (fun _ : ℕ ↦ ℂ) p) :
    Tendsto (fun N : ℕ ↦ ‖lpTail a N‖) atTop (𝓝 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have ha_sum : Summable (fun n : ℕ ↦ ‖a n‖ ^ p.toReal) := (memℓp_gen_iff hp_pos).mp a.prop
  have hrem := (ha_sum.hasSum.tendsto_sum_nat).const_sub (∑' n : ℕ, ‖a n‖ ^ p.toReal)
  rw [sub_self] at hrem
  have hpow : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, ‖lpTail a N n‖ ^ p.toReal) atTop (𝓝 0) := by
    simp_rw [tsum_lpTail_rpow hp a]
    exact hrem.comp (tendsto_add_atTop_nat 1)
  have hrpow : Tendsto (fun N : ℕ ↦ (∑' n : ℕ, ‖lpTail a N n‖ ^ p.toReal) ^ (1 / p.toReal)) atTop
      (𝓝 ((0 : ℝ) ^ (1 / p.toReal))) :=
    hpow.rpow_const (Or.inr (one_div_pos.mpr hp_pos).le)
  rw [Real.zero_rpow (one_div_pos.mpr hp_pos).ne'] at hrpow
  refine hrpow.congr fun N ↦ ?_
  rw [lp.norm_eq_tsum_rpow hp_pos]

/-- **Walsh multiplier constructed unconditionally from an `ℓ^p` symbol (`1 ≤ p ≤ 2`)**:
maps `f ∈ L^p` to `∑' n, (a n * walshCoeff f n) • W_n` via `L^p → ℓ^{p'} → ℓ^1 → L^∞ ↪ L^p`. -/
noncomputable def walshMultiplierOfMemℓp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp2 : p ≤ 2) (a : lp (fun _ : ℕ ↦ ℂ) p) :
    Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume :=
  ((lpInclusionCLM ∞ p le_top).comp (walshSynthesis 1 ∞ one_le_two)).comp
    ((lpMulToℓ1 (q := q) a).comp (walshAnalysis p q hp2))

theorem isWalshMultiplier_walshMultiplierOfMemℓp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp2 : p ≤ 2) (a : lp (fun _ : ℕ ↦ ℂ) p) :
    IsWalshMultiplier (⇑a) (walshMultiplierOfMemℓp (q := q) hp2 a) := by
  rw [isWalshMultiplier_iff]
  intro n
  have hsingle : lpMulToℓ1 (q := q) a (walshAnalysis p q hp2 (walshLp p n)) =
      lp.single (E := fun _ : ℕ ↦ ℂ) 1 n (a n) := by
    ext m
    rw [lpMulToℓ1_apply, walshAnalysis_apply, walshCoeff_walshLp]
    by_cases hnm : m = n
    · subst hnm
      simp
    · have hmn : ¬ (n = m) := Ne.symm hnm
      simp [hmn]
  simp only [walshMultiplierOfMemℓp, ContinuousLinearMap.comp_apply, hsingle,
    walshSynthesis_single, map_smul, lpInclusionCLM_walshLp]

theorem norm_walshMultiplierOfMemℓp_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp2 : p ≤ 2) (a : lp (fun _ : ℕ ↦ ℂ) p) :
    ‖walshMultiplierOfMemℓp (q := q) hp2 a‖ ≤ ‖a‖ := by
  calc ‖walshMultiplierOfMemℓp (q := q) hp2 a‖
      ≤ ‖(lpInclusionCLM ∞ p le_top).comp (walshSynthesis 1 ∞ one_le_two)‖ *
          ‖(lpMulToℓ1 (q := q) a).comp (walshAnalysis p q hp2)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖lpInclusionCLM ∞ p le_top‖ * ‖walshSynthesis 1 ∞ one_le_two‖) *
          (‖lpMulToℓ1 (q := q) a‖ * ‖walshAnalysis p q hp2‖) := by
        gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 * 1) * (‖a‖ * 1) := by
        gcongr
        · exact norm_lpInclusionCLM_le ∞ p le_top
        · exact norm_walshSynthesis_le 1 ∞ one_le_two
        · exact norm_lpMulToℓ1_le a
        · exact norm_walshAnalysis_le p q hp2
    _ = ‖a‖ := by ring

theorem norm_walshMultiplierOfMemℓp_sub_trunc_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp2 : p ≤ 2) (a aTail : lp (fun _ : ℕ ↦ ℂ) p) (N : ℕ)
    (haTail : ∀ n, aTail n = if n ≤ N then 0 else a n) :
    ‖walshMultiplierOfMemℓp (q := q) hp2 a - walshMultiplierTrunc p p (⇑a) N‖ ≤ ‖aTail‖ := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hdiff : walshMultiplierOfMemℓp (q := q) hp2 a - walshMultiplierTrunc p p (⇑a) N =
      walshMultiplierOfMemℓp (q := q) hp2 aTail := by
    refine IsWalshMultiplier.eq_of_isWalshMultiplier hp_top ?_
      (isWalshMultiplier_walshMultiplierOfMemℓp (q := q) hp2 aTail)
    rw [isWalshMultiplier_iff]
    intro n
    rw [sub_apply, (isWalshMultiplier_walshMultiplierOfMemℓp (q := q) hp2 a).apply_walshLp n,
      walshMultiplierTrunc_apply, haTail n]
    simp only [walshCoeff_walshLp]
    split_ifs with hn
    · have hsum : ∑ m ∈ Finset.range (N + 1), (a m * (if n = m then 1 else 0)) • walshLp p m =
          a n • walshLp p n := by
        rw [Finset.sum_eq_single n]
        · simp
        · intro m _ hmn; simp [hmn.symm]
        · intro hn_mem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hn_mem
      rw [hsum, sub_self, zero_smul]
    · have hsum : ∑ m ∈ Finset.range (N + 1), (a m * (if n = m then 1 else 0)) • walshLp p m =
          0 := Finset.sum_eq_zero fun m hm ↦ by
        have hnm : n ≠ m := fun h ↦ hn (Nat.le_of_lt_succ (h ▸ Finset.mem_range.mp hm))
        simp [hnm]
      rw [hsum, sub_zero]
  rw [hdiff]
  exact norm_walshMultiplierOfMemℓp_le (q := q) hp2 aTail

theorem isCompactOperator_walshMultiplierOfMemℓp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp2 : p ≤ 2) (a : lp (fun _ : ℕ ↦ ℂ) p) :
    IsCompactOperator (walshMultiplierOfMemℓp (q := q) hp2 a) := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have htail := tendsto_lpTail_zero hp_top a
  have htend : Tendsto (fun N : ℕ ↦ walshMultiplierTrunc p p (⇑a) N) atTop
      (𝓝 (walshMultiplierOfMemℓp (q := q) hp2 a)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) htail
    rw [norm_sub_rev]
    exact norm_walshMultiplierOfMemℓp_sub_trunc_le (q := q) hp2 a (lpTail a N) N
      (lpTail_apply a N)
  exact isCompactOperator_of_tendsto htend
    (Eventually.of_forall fun N ↦ isCompactOperator_walshMultiplierTrunc p p (⇑a) N)

private theorem memℓp_mul_of_bdd_memℓp {p : ℝ≥0∞} (a : ℕ → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ n, ‖a n‖ ≤ M) (b : lp (fun _ : ℕ ↦ ℂ) p) :
    Memℓp (fun n ↦ a n * b n) p := by
  refine Memℓp.mono' (b.prop.const_smul (M : ℂ)) fun n ↦ ?_
  change ‖a n * b n‖ ≤ ‖(M : ℂ) * b n‖
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _)

private noncomputable def lpMulOfBddTwo (a : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ n, ‖a n‖ ≤ M) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ ⟨fun n ↦ a n * b n, memℓp_mul_of_bdd_memℓp a M hM ha b⟩
      map_add' := fun b c ↦ by
        ext n
        change a n * (b n + c n) = a n * b n + a n * c n
        ring
      map_smul' := fun α b ↦ by
        ext n
        change a n * (α * b n) = α * (a n * b n)
        ring }
    M fun b ↦ by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hb_sum : Summable (fun n : ℕ ↦ ‖b n‖ ^ (2 : ℝ)) := by
        simpa using (memℓp_gen_iff h2).mp b.prop
      let c : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ a n * b n, memℓp_mul_of_bdd_memℓp a M hM ha b⟩
      change ‖c‖ ≤ M * ‖b‖
      refine lp.norm_le_of_forall_sum_le h2 (mul_nonneg hM (norm_nonneg b)) fun s ↦ ?_
      calc ∑ n ∈ s, ‖c n‖ ^ (2 : ℝ≥0∞).toReal
          ≤ ∑ n ∈ s, M ^ (2 : ℝ) * ‖b n‖ ^ (2 : ℝ) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            change ‖a n * b n‖ ^ (2 : ℝ) ≤ M ^ (2 : ℝ) * ‖b n‖ ^ (2 : ℝ)
            rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) (ha n) (by norm_num)) (by positivity)
        _ = M ^ (2 : ℝ) * ∑ n ∈ s, ‖b n‖ ^ (2 : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ M ^ (2 : ℝ) * ∑' n : ℕ, ‖b n‖ ^ (2 : ℝ) := by
            gcongr
            exact hb_sum.sum_le_tsum s (fun _ _ ↦ by positivity)
        _ = (M * ‖b‖) ^ (2 : ℝ≥0∞).toReal := by
            rw [lp.norm_eq_tsum_rpow h2]
            simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
            rw [mul_pow]
            congr 1
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity)]
            norm_num

@[simp]
private theorem lpMulOfBddTwo_apply (a : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ n, ‖a n‖ ≤ M) (b : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    lpMulOfBddTwo a M hM ha b n = a n * b n := by
  rw [lpMulOfBddTwo]
  rfl

/-- **Walsh multiplier on `L^2[0, 1]` from any bounded symbol `a ∈ ℓ^∞`**:
operator norm is bounded by `M` when `∀ n, ‖a n‖ ≤ M`. -/
noncomputable def walshMultiplierTwoOfBdd (a : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ n, ‖a n‖ ≤ M) :
    Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume :=
  (walshSynthesis 2 2 le_rfl).comp ((lpMulOfBddTwo a M hM ha).comp (walshAnalysis 2 2 le_rfl))

theorem isWalshMultiplier_walshMultiplierTwoOfBdd (a : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ n, ‖a n‖ ≤ M) :
    IsWalshMultiplier a (walshMultiplierTwoOfBdd a M hM ha) := by
  rw [isWalshMultiplier_iff]
  intro n
  have hsingle : lpMulOfBddTwo a M hM ha (walshAnalysis 2 2 le_rfl (walshLp 2 n)) =
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (a n) := by
    ext m
    rw [lpMulOfBddTwo_apply, walshAnalysis_apply, walshCoeff_walshLp]
    by_cases hnm : m = n
    · subst hnm
      simp
    · have hmn : ¬ (n = m) := Ne.symm hnm
      simp [hmn]
  simp only [walshMultiplierTwoOfBdd, ContinuousLinearMap.comp_apply, hsingle,
    walshSynthesis_single]

theorem norm_walshMultiplierTwoOfBdd_le (a : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ n, ‖a n‖ ≤ M) :
    ‖walshMultiplierTwoOfBdd a M hM ha‖ ≤ M := by
  calc ‖walshMultiplierTwoOfBdd a M hM ha‖
      ≤ ‖walshSynthesis 2 2 le_rfl‖ *
          ‖(lpMulOfBddTwo a M hM ha).comp (walshAnalysis 2 2 le_rfl)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖lpMulOfBddTwo a M hM ha‖ * ‖walshAnalysis 2 2 le_rfl‖) := by
        gcongr
        · exact norm_walshSynthesis_le 2 2 le_rfl
        · exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (M * 1) := by
        gcongr
        · exact LinearMap.mkContinuous_norm_le _ hM _
        · exact norm_walshAnalysis_le 2 2 le_rfl
    _ = M := by ring

/-- **Walsh multiplier `L^p[0, 1] →L[ℂ] L^2[0, 1]` from any bounded symbol (`2 ≤ p ≤ ∞`)**. -/
noncomputable def walshMultiplierLpToL2OfBdd (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (a : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ n, ‖a n‖ ≤ M) :
    Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume :=
  (walshMultiplierTwoOfBdd a M hM ha).comp (lpInclusionCLM p 2 hp2)

theorem isWalshMultiplier_walshMultiplierLpToL2OfBdd (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (a : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ n, ‖a n‖ ≤ M) :
    IsWalshMultiplier a (walshMultiplierLpToL2OfBdd p hp2 a M hM ha) := by
  rw [isWalshMultiplier_iff]
  intro n
  simp only [walshMultiplierLpToL2OfBdd, ContinuousLinearMap.comp_apply, lpInclusionCLM_walshLp]
  exact (isWalshMultiplier_walshMultiplierTwoOfBdd a M hM ha).apply_walshLp n

/-- **Walsh multiplier `L^p[0, 1] →L[ℂ] L^p[0, 1]` (`2 ≤ p ≤ ∞`) from an `ℓ^2` symbol**:
maps `f ∈ L^p ↪ L^2 → ℓ^2 → ℓ^1 → L^∞ ↪ L^p`. -/
noncomputable def walshMultiplierOfMemℓ2 (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume :=
  ((lpInclusionCLM ∞ p le_top).comp (walshSynthesis 1 ∞ one_le_two)).comp
    ((lpMulToℓ1 (q := 2) a).comp ((walshAnalysis 2 2 le_rfl).comp (lpInclusionCLM p 2 hp2)))

theorem isWalshMultiplier_walshMultiplierOfMemℓ2 (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    IsWalshMultiplier (⇑a) (walshMultiplierOfMemℓ2 p hp2 a) := by
  rw [isWalshMultiplier_iff]
  intro n
  have hsingle : lpMulToℓ1 (q := 2) a (walshAnalysis 2 2 le_rfl (walshLp 2 n)) =
      lp.single (E := fun _ : ℕ ↦ ℂ) 1 n (a n) := by
    ext m
    rw [lpMulToℓ1_apply, walshAnalysis_apply, walshCoeff_walshLp]
    by_cases hnm : m = n
    · subst hnm
      simp
    · have hmn : ¬ (n = m) := Ne.symm hnm
      simp [hmn]
  simp only [walshMultiplierOfMemℓ2, ContinuousLinearMap.comp_apply, lpInclusionCLM_walshLp,
    hsingle, walshSynthesis_single, map_smul]

theorem norm_walshMultiplierOfMemℓ2_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖walshMultiplierOfMemℓ2 p hp2 a‖ ≤ ‖a‖ := by
  calc ‖walshMultiplierOfMemℓ2 p hp2 a‖
      ≤ ‖(lpInclusionCLM ∞ p le_top).comp (walshSynthesis 1 ∞ one_le_two)‖ *
          ‖(lpMulToℓ1 (q := 2) a).comp
            ((walshAnalysis 2 2 le_rfl).comp (lpInclusionCLM p 2 hp2))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖lpInclusionCLM ∞ p le_top‖ * ‖walshSynthesis 1 ∞ one_le_two‖) *
          (‖lpMulToℓ1 (q := 2) a‖ *
            (‖walshAnalysis 2 2 le_rfl‖ * ‖lpInclusionCLM p 2 hp2‖)) := by
        gcongr
        · exact ContinuousLinearMap.opNorm_comp_le _ _
        · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 * 1) * (‖a‖ * (1 * 1)) := by
        gcongr
        · exact norm_lpInclusionCLM_le ∞ p le_top
        · exact norm_walshSynthesis_le 1 ∞ one_le_two
        · exact norm_lpMulToℓ1_le a
        · exact norm_walshAnalysis_le 2 2 le_rfl
        · exact norm_lpInclusionCLM_le p 2 hp2
    _ = ‖a‖ := by ring

theorem isCompactOperator_walshMultiplierOfMemℓ2 (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (hp_top : p ≠ ∞) (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    IsCompactOperator (walshMultiplierOfMemℓ2 p hp2 a) := by
  have htail := tendsto_lpTail_zero ENNReal.ofNat_ne_top a
  have hdiff : ∀ N : ℕ, walshMultiplierOfMemℓ2 p hp2 a - walshMultiplierTrunc p p (⇑a) N =
      walshMultiplierOfMemℓ2 p hp2 (lpTail a N) := fun N ↦ by
    refine IsWalshMultiplier.eq_of_isWalshMultiplier hp_top ?_
      (isWalshMultiplier_walshMultiplierOfMemℓ2 p hp2 (lpTail a N))
    rw [isWalshMultiplier_iff]
    intro n
    rw [sub_apply, (isWalshMultiplier_walshMultiplierOfMemℓ2 p hp2 a).apply_walshLp n,
      walshMultiplierTrunc_apply, lpTail_apply]
    simp only [walshCoeff_walshLp]
    split_ifs with hn
    · have hsum : ∑ m ∈ Finset.range (N + 1), (a m * (if n = m then 1 else 0)) • walshLp p m =
          a n • walshLp p n := by
        rw [Finset.sum_eq_single n]
        · simp
        · intro m _ hmn; simp [hmn.symm]
        · intro hn_mem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hn_mem
      rw [hsum, sub_self, zero_smul]
    · have hsum : ∑ m ∈ Finset.range (N + 1), (a m * (if n = m then 1 else 0)) • walshLp p m =
          0 := Finset.sum_eq_zero fun m hm ↦ by
        have hnm : n ≠ m := fun h ↦ hn (Nat.le_of_lt_succ (h ▸ Finset.mem_range.mp hm))
        simp [hnm]
      rw [hsum, sub_zero]
  have htend : Tendsto (fun N : ℕ ↦ walshMultiplierTrunc p p (⇑a) N) atTop
      (𝓝 (walshMultiplierOfMemℓ2 p hp2 a)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) htail
    rw [norm_sub_rev, hdiff N]
    exact norm_walshMultiplierOfMemℓ2_le p hp2 (lpTail a N)
  exact isCompactOperator_of_tendsto htend
    (Eventually.of_forall fun N ↦ isCompactOperator_walshMultiplierTrunc p p (⇑a) N)

end LpInclusionAndMultipliers

end Papers.arxiv_2602_22844

end
