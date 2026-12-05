module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import Papers.arxiv_2608_16144.Basic
public import Papers.arxiv_2608_16144.DivergenceBridges
public import Papers.arxiv_2608_16144.LaplaceEstimates
public import Papers.arxiv_2608_16144.RatioAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2608_16144.GaussianMoments
import TauCeti.Probability.Moments.Basic

/-!
# Infinite-Order Rényi Central Limit Theorem for Lattice Random Variables

This module formalizes the complete characterization of infinite-order Rényi entropic convergence
`D_∞(S_n ‖ Z_n) → 0` (`thm:main1`), its `renyiDiv ⊤` and relative Tsallis entropy `T_∞`
corollaries, and the Section 12 proof (`sec:proof`) of Zhen Fu and Jiange Li, *"Central limit
theorem in Rényi divergence for lattice random variables"* (`arXiv:2608.16144`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16144.one_le_mul_quantizedGaussianMassSum_supRatioGamma`,
  `Papers.arxiv_2608_16144.one_le_liminf_supRatioGamma`,
  `Papers.arxiv_2608_16144.tendsto_maxDiv_zero_iff_tendsto_supRatioGamma_one`,
  `Papers.arxiv_2608_16144.tendsto_maxDiv_zero_iff_tendsto_supRatioGamma_one_of_condSG`:
  universal lower bound on `Γ_n` and equivalence `D_∞(S_n ‖ Z_n) → 0 ↔ Γ_n → 1` (`sec:proof`).
* `Papers.arxiv_2608_16144.tendsto_supRatioGamma_one_of_condSG_of_condC_of_condUS`,
  `Papers.arxiv_2608_16144.tendsto_maxDiv_zero_of_condSG_of_condC_of_condUS`:
  sufficiency of `(SG)`, `(C)`, and `(US)` for `Γ_n → 1` and `D_∞(S_n ‖ Z_n) → 0`.
* `Papers.arxiv_2608_16144.condSG_of_tendsto_maxDiv_zero`,
  `Papers.arxiv_2608_16144.condC_of_tendsto_maxDiv_zero`,
  `Papers.arxiv_2608_16144.two_le_liminf_ofReal_supRatioGamma_of_not_condUS`,
  `Papers.arxiv_2608_16144.two_le_liminf_supRatioGamma_of_not_condUS`,
  `Papers.arxiv_2608_16144.ofReal_log_two_le_liminf_maxDiv_of_two_le`,
  `Papers.arxiv_2608_16144.ofReal_log_two_le_liminf_maxDiv_of_not_condUS`,
  `Papers.arxiv_2608_16144.condUS_of_tendsto_maxDiv_zero`:
  necessity of `(SG)`, `(C)`, and `(US)`, together with the universal `log 2` divergence gap
  when `(US)` fails (`sec:proof`).
* `Papers.arxiv_2608_16144.integral_id_eq_zero_of_condSG`,
  `Papers.arxiv_2608_16144.integral_sq_eq_one_of_condSG_of_condC`,
  `Papers.arxiv_2608_16144.tendsto_maxDiv_zero_iff_of_isLatticeLaw`,
  `Papers.arxiv_2608_16144.thm_main1`,
  `Papers.arxiv_2608_16144.thm_main1_renyiDiv_top`,
  `Papers.arxiv_2608_16144.thm_main1_tsallis_top`:
  full infinite-order Rényi and Tsallis central limit theorem (`thm:main1`, `rem:Th1.2`).

## Source correspondence

* Section 1.2 (`thm:main1`, `rem:Th1.2`, lines 267--287 and 329--363) and Section 12
  (`sec:proof`, lines 2523--2661) of `Renyi_CLT.tex`
  (`arXiv:2608.16144`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_16144

/-! ### 0. Shared Helpers -/

private lemma isProbabilityMeasure_of_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) : IsProbabilityMeasure μ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  exact h_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hX 0)).mpr inferInstance

private lemma aemeasurable_normalizedSum_of_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) :
    AEMeasurable (normalizedSum X n) P := by
  rw [show normalizedSum X n = fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n from
    funext (normalizedSum_def X n)]
  exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i).div_const _

private lemma integrable_and_mgf_normalizedSumLaw_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    (hint : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (Real.sqrt n * t * x)) (normalizedSumLaw P X n) ∧
      mgf id (normalizedSumLaw P X n) (Real.sqrt n * t) = (mgf id μ t) ^ n := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hsqn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hint_i : ∀ i, Integrable (fun ω ↦ Real.exp (t * X i ω)) P := fun i ↦ by
    have hi : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (P.map (X i)) := h_law i ▸ hint t
    exact (integrable_map_measure (by fun_prop) (hX i)).mp hi
  have hint_sum : Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ Finset.range n, X i ω)) P :=
    h_indep.integrable_exp_mul_sum_of_aemeasurable (fun i _ ↦ hX i) (fun i _ ↦ hint_i i)
  have hfn : ((fun x : ℝ ↦ Real.exp (Real.sqrt n * t * x)) ∘ normalizedSum X n) =
      fun ω ↦ Real.exp (t * ∑ i ∈ Finset.range n, X i ω) := by
    ext ω; dsimp only [Function.comp_apply]; rw [normalizedSum_def]; congr 1; field_simp [hsqn]
  refine ⟨by
    rw [normalizedSumLaw_def]
    exact (integrable_map_measure (by fun_prop) (aemeasurable_normalizedSum_of_meas hX n)).mpr
      (hfn.symm ▸ hint_sum), ?_⟩
  rw [normalizedSumLaw_def, mgf_id_map (aemeasurable_normalizedSum_of_meas hX n)]
  have hmgf_eq : mgf (normalizedSum X n) P (Real.sqrt n * t) =
      mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P t := by
    simp only [mgf]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ congrFun hfn ω)
  rw [hmgf_eq, h_indep.mgf_sum_of_aemeasurable (fun i _ ↦ hX i)]
  have hterm : ∀ i, mgf (X i) P t = mgf id μ t := fun i ↦ by
    rw [← mgf_id_map (hX i), h_law i]
  simp_rw [hterm, Finset.prod_const, Finset.card_range]

private lemma summable_quantizedGaussianWeight_mul_exp (a t : ℝ) {h : ℝ} (hh : 0 < h)
    {n : ℕ} (hn : 1 ≤ n) :
    Summable fun k : ℤ ↦ quantizedGaussianWeight a h n k *
      Real.exp (t * Real.sqrt n * latticePoint a h n k) := by
  have hfn : (fun k : ℤ ↦ quantizedGaussianWeight a h n k *
      Real.exp (t * Real.sqrt n * latticePoint a h n k)) = fun k : ℤ ↦
      (latticeSpanN h n * Real.exp ((n : ℝ) * t ^ 2 / 2)) *
        stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t) := by
    ext k
    rw [quantizedGaussianWeight_def, stdGaussianPDF_eq, stdGaussianPDF_eq]
    have hsqn : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hexp : Real.exp (-((latticePoint a h n k) ^ 2 / 2)) *
        Real.exp (t * Real.sqrt n * latticePoint a h n k) =
        Real.exp ((n : ℝ) * t ^ 2 / 2) *
          Real.exp (-((latticePoint a h n k - Real.sqrt n * t) ^ 2 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      calc -((latticePoint a h n k) ^ 2 / 2) + t * Real.sqrt n * latticePoint a h n k
          = (Real.sqrt n) ^ 2 * t ^ 2 / 2 -
              ((latticePoint a h n k - Real.sqrt n * t) ^ 2 / 2) := by ring
        _ = (n : ℝ) * t ^ 2 / 2 + -((latticePoint a h n k - Real.sqrt n * t) ^ 2 / 2) := by
            rw [hsqn]; ring
    calc latticeSpanN h n * ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((latticePoint a h n k) ^ 2 / 2))) *
          Real.exp (t * Real.sqrt n * latticePoint a h n k)
        = latticeSpanN h n * (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-((latticePoint a h n k) ^ 2 / 2)) *
              Real.exp (t * Real.sqrt n * latticePoint a h n k)) := by ring
      _ = latticeSpanN h n * (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp ((n : ℝ) * t ^ 2 / 2) *
              Real.exp (-((latticePoint a h n k - Real.sqrt n * t) ^ 2 / 2))) := by rw [hexp]
      _ = latticeSpanN h n * Real.exp ((n : ℝ) * t ^ 2 / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-((latticePoint a h n k - Real.sqrt n * t) ^ 2 / 2))) := by ring
  rw [hfn]
  simpa only [pow_one] using
    (summable_stdGaussianPDF_pow_sub a (Real.sqrt n * t) hh hn (ℓ := 1) le_rfl).mul_left _

private lemma tendsto_exp_neg_mul_div_nhds_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * a / b)) atTop (𝓝 0) := by
  rw [show (fun n : ℕ ↦ Real.exp (-(n : ℝ) * a / b)) = fun n : ℕ ↦ Real.exp (-((n : ℝ) * (a / b)))
    from funext fun n ↦ by ring_nf]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos ha hb))

private lemma tendsto_ch_exp_zero (h : ℝ) (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ (2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2))) *
      Real.exp (-(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2))) atTop (𝓝 0) := by
  have hexp1 := tendsto_exp_neg_mul_div_nhds_zero (pow_pos Real.pi_pos 2) (pow_pos hh 2)
  have hexp2 := tendsto_exp_neg_mul_div_nhds_zero (pow_pos Real.pi_pos 2)
    (mul_pos two_pos (pow_pos hh 2))
  simpa using (tendsto_const_nhds.div (tendsto_const_nhds.sub hexp1) (by norm_num)).mul hexp2

private lemma tendsto_one_add_ch_exp_one (h : ℝ) (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦
      1 + (2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2))) *
        Real.exp (-(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2))) atTop (𝓝 1) := by
  simpa using (tendsto_ch_exp_zero h hh).const_add (1 : ℝ)

/-- Lower bound `ENNReal.ofReal (Real.log 2) ≤ liminf_{n → ∞} D_∞(S_n ‖ Z_n)` whenever `CondSG μ`
holds and `2 ≤ liminf_{n → ∞} ENNReal.ofReal (Γ_n)`. -/
theorem ofReal_log_two_le_liminf_maxDiv_of_two_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) (hSG : CondSG μ)
    (henn : (2 : ℝ≥0∞) ≤ liminf (fun n : ℕ ↦ ENNReal.ofReal (supRatioGamma P X a h n)) atTop) :
    ENNReal.ofReal (Real.log 2) ≤
      liminf (fun n : ℕ ↦ maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n))
        atTop := by
  have hQ := tendsto_quantizedGaussianMassSum_one a hlat.pos_span
  refine le_of_forall_lt fun c hc ↦ ?_
  have hc_lt_top : c < ⊤ := hc.trans_le le_top
  let r : ℝ := c.toReal
  have hr_lt : r < Real.log 2 := by
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hc
    simpa [r, ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le] using h1
  let ε : ℝ := Real.exp r
  have hε_pos : 0 < ε := Real.exp_pos r
  have hε_lt2 : ε < 2 := by
    simpa only [ε, Real.exp_log zero_lt_two] using Real.exp_lt_exp.mpr hr_lt
  let δ : ℝ := (2 - ε) / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have heps_mul : ε < (2 - δ) * (1 - δ) := by dsimp [δ]; nlinarith
  have hev_G : ∀ᶠ n : ℕ in atTop, 2 - δ ≤ supRatioGamma P X a h n := by
    have h2d : ENNReal.ofReal (2 - δ) < (2 : ℝ≥0∞) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr (by dsimp [δ]; linarith)
    refine (eventually_lt_of_lt_liminf (h2d.trans_le henn)).mono fun n hn ↦ ?_
    have hn_pos : 0 < supRatioGamma P X a h n := by
      by_contra hle
      push Not at hle
      rw [ENNReal.ofReal_of_nonpos hle] at hn
      exact not_lt_of_ge zero_le hn
    exact (ENNReal.ofReal_le_ofReal_iff hn_pos.le).mp hn.le
  have hev_Q : ∀ᶠ n : ℕ in atTop, 1 - δ ≤ quantizedGaussianMassSum a h n :=
    hQ.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1)) |>.mono fun _ hn ↦ hn.le
  let ρ : ℝ := (r + Real.log ((2 - δ) * (1 - δ))) / 2
  have hr_lt_log : r < Real.log ((2 - δ) * (1 - δ)) := by
    rw [← Real.log_exp r]; exact Real.log_lt_log hε_pos heps_mul
  have hρ_gt : r < ρ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := lt_of_le_of_lt ENNReal.toReal_nonneg hρ_gt
  have hc_lt_ρ : c < ENNReal.ofReal ρ := by
    rw [← ENNReal.ofReal_toReal hc_lt_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hρ_gt
  refine hc_lt_ρ.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [eventually_ge_atTop 1, hev_G, hev_Q] with n hn hG hQn
  have h1d_pos : 0 < 1 - δ := by dsimp [δ]; linarith
  have hprod_ge : (2 - δ) * (1 - δ) ≤
      supRatioGamma P X a h n * quantizedGaussianMassSum a h n :=
    mul_le_mul hG hQn h1d_pos.le (by linarith)
  have hlog_ge : ρ ≤ Real.log (supRatioGamma P X a h n * quantizedGaussianMassSum a h n) := by
    have h1 := Real.log_le_log (mul_pos (by linarith) h1d_pos) hprod_ge
    dsimp [ρ]; linarith
  rw [maxDiv_normalizedSumLaw_eq_of_condSG h_indep hX h_law hlat hSG hn]
  exact ENNReal.ofReal_le_ofReal hlog_ge

/-! ### 1. Universal Lower Bound and Convergence Equivalence (`sec:proof`, `eq:inf`) -/

/-- Universal lower bound `1 ≤ Γ_n * Q_n` whenever the lattice probability ratio set is
bounded above (`eq:inf`). -/
theorem one_le_mul_quantizedGaussianMassSum_supRatioGamma {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) {n : ℕ} (hn : 1 ≤ n)
    (hbdd : BddAbove (Set.range fun k : ℤ ↦
      sumMass P X a h n k / quantizedGaussianWeight a h n k)) :
    1 ≤ supRatioGamma P X a h n * quantizedGaussianMassSum a h n := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let ν := normalizedSumLaw P X n
  have : IsProbabilityMeasure ν := isProbabilityMeasure_normalizedSumLaw hX n
  have hν : IsLatticeLaw ν ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n) :=
    isLatticeLaw_normalizedSumLaw hX h_law hlat hn
  have hh := hlat.pos_span
  have hsum1 : ∑' k : ℤ, sumMass P X a h n k = 1 := by
    simpa only [sumMass_def, latticePoint_eq_add] using hν.tsum_measureReal_singleton_eq_one
  have hs1 : Summable fun k : ℤ ↦ sumMass P X a h n k := by
    simpa only [sumMass_def, latticePoint_eq_add] using hν.hasSum_measureReal_singleton.summable
  have hle : ∀ k : ℤ, sumMass P X a h n k ≤
      supRatioGamma P X a h n * quantizedGaussianWeight a h n k := fun k ↦ by
    have hk := le_ciSup hbdd k
    rw [← supRatioGamma_def] at hk
    exact (div_le_iff₀ (quantizedGaussianWeight_pos hh hn k)).mp hk
  have hsum_le := hs1.tsum_le_tsum hle
    ((summable_quantizedGaussianWeight hh hn).mul_left (supRatioGamma P X a h n))
  rw [hsum1, tsum_mul_left, ← quantizedGaussianMassSum_def] at hsum_le
  exact hsum_le

private lemma inv_quantizedGaussianMassSum_le_supRatioGamma {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) {n : ℕ} (hn : 1 ≤ n)
    (hbdd : BddAbove (Set.range fun k : ℤ ↦
      sumMass P X a h n k / quantizedGaussianWeight a h n k)) :
    (quantizedGaussianMassSum a h n)⁻¹ ≤ supRatioGamma P X a h n := by
  have hQ_pos := quantizedGaussianMassSum_pos (a := a) hlat.pos_span hn
  have hprod := one_le_mul_quantizedGaussianMassSum_supRatioGamma h_indep hX h_law hlat hn hbdd
  rw [mul_comm] at hprod
  exact (inv_le_iff_one_le_mul₀' hQ_pos).mpr hprod

/-- Universal lower bound `1 ≤ liminf_{n → ∞} Γ_n` (`eq:inf`), assuming eventual upper
boundedness of each ratio sequence and coboundedness of `Γ_n` from above. -/
theorem one_le_liminf_supRatioGamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hlat : IsLatticeLaw μ a h)
    (hbdd : ∀ᶠ n : ℕ in atTop, BddAbove (Set.range fun k : ℤ ↦
      sumMass P X a h n k / quantizedGaussianWeight a h n k))
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop (supRatioGamma P X a h)) :
    1 ≤ liminf (supRatioGamma P X a h) atTop := by
  have hQ_inv : Tendsto (fun n : ℕ ↦ (quantizedGaussianMassSum a h n)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using
      (tendsto_quantizedGaussianMassSum_one a hlat.pos_span).inv₀ one_ne_zero
  rw [← hQ_inv.liminf_eq]
  refine liminf_le_liminf ?_ hQ_inv.isBoundedUnder_ge hcobdd
  filter_upwards [eventually_ge_atTop 1, hbdd] with n hn hbn
  exact inv_quantizedGaussianMassSum_le_supRatioGamma h_indep hX h_law hlat hn hbn

/-- Equivalence `D_∞(S_n ‖ Z_n) → 0` iff eventually `p_{n,k} / q_{n,k}` is bounded above and
`Γ_n → 1` (`eq:infinite divergence`). -/
theorem tendsto_maxDiv_zero_iff_tendsto_supRatioGamma_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) :
    Tendsto (fun n : ℕ ↦ maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n))
        atTop (𝓝 0) ↔
      (∀ᶠ n : ℕ in atTop, BddAbove (Set.range fun k : ℤ ↦
        sumMass P X a h n k / quantizedGaussianWeight a h n k)) ∧
        Tendsto (supRatioGamma P X a h) atTop (𝓝 1) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hh := hlat.pos_span
  have hQ : Tendsto (quantizedGaussianMassSum a h) atTop (𝓝 1) :=
    tendsto_quantizedGaussianMassSum_one a hh
  constructor
  · intro hD
    have hD1 : ∀ᶠ n : ℕ in atTop,
        maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n) ≤ ENNReal.ofReal 1 :=
      (hD.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr zero_lt_one))).mono fun _ hn ↦ hn.le
    have hbdd : ∀ᶠ n : ℕ in atTop, BddAbove (Set.range fun k : ℤ ↦
        sumMass P X a h n k / quantizedGaussianWeight a h n k) := by
      filter_upwards [eventually_ge_atTop 1, hD1] with n hn hDn
      have : IsProbabilityMeasure (normalizedSumLaw P X n) :=
        isProbabilityMeasure_normalizedSumLaw hX n
      have hν := isLatticeLaw_normalizedSumLaw hX h_law hlat hn
      have hbd := (maxDiv_lattice_le_ofReal_iff hh hn hν zero_le_one).mp hDn
      refine ⟨Real.exp 1 / quantizedGaussianMassSum a h n, ?_⟩
      rintro _ ⟨k, rfl⟩
      simpa only [sumMass_def] using hbd k
    refine ⟨hbdd, ?_⟩
    have htoReal : Tendsto (fun n : ℕ ↦
        (maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n)).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hD
    have hexp : Tendsto (fun n : ℕ ↦
        Real.exp (maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n)).toReal)
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp htoReal
    have hprod : Tendsto (fun n : ℕ ↦
        supRatioGamma P X a h n * quantizedGaussianMassSum a h n) atTop (𝓝 1) := by
      refine hexp.congr' ?_
      filter_upwards [eventually_ge_atTop 1, hbdd, hD1] with n hn hbn _
      have : IsProbabilityMeasure (normalizedSumLaw P X n) :=
        isProbabilityMeasure_normalizedSumLaw hX n
      have hν := isLatticeLaw_normalizedSumLaw hX h_law hlat hn
      have hQ_pos := quantizedGaussianMassSum_pos (a := a) hh hn
      have hΓ_pos : 0 < supRatioGamma P X a h n :=
        lt_of_lt_of_le (inv_pos.mpr hQ_pos)
          (inv_quantizedGaussianMassSum_le_supRatioGamma h_indep hX h_law hlat hn hbn)
      have heq := maxDiv_lattice_eq_ofReal_log_supRatio hh hn hν
        (by simpa only [← sumMass_def] using hbn)
      rw [show latticeSupRatio (normalizedSumLaw P X n) a h n = supRatioGamma P X a h n from rfl]
        at heq
      have hlog_nn : 0 ≤ Real.log (supRatioGamma P X a h n) +
          Real.log (quantizedGaussianMassSum a h n) := by
        rw [← Real.log_mul hΓ_pos.ne' hQ_pos.ne']
        exact Real.log_nonneg (one_le_mul_quantizedGaussianMassSum_supRatioGamma
          h_indep hX h_law hlat hn hbn)
      rw [heq, ENNReal.toReal_ofReal hlog_nn, Real.exp_add, Real.exp_log hΓ_pos,
        Real.exp_log hQ_pos]
    simpa only [div_one] using
      (hprod.div hQ one_ne_zero).congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact mul_div_cancel_right₀ _ (quantizedGaussianMassSum_pos (a := a) hh hn).ne')
  · rintro ⟨hbdd, hΓ⟩
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (supRatioGamma P X a h n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hΓ
    have h2 : Tendsto (fun n : ℕ ↦ Real.log (quantizedGaussianMassSum a h n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hQ
    rw [← ENNReal.ofReal_zero]
    refine ((ENNReal.continuous_ofReal.tendsto 0).comp
      (by simpa only [add_zero] using h1.add h2)).congr' ?_
    filter_upwards [eventually_ge_atTop 1, hbdd] with n hn hbn
    have : IsProbabilityMeasure (normalizedSumLaw P X n) :=
      isProbabilityMeasure_normalizedSumLaw hX n
    have hν := isLatticeLaw_normalizedSumLaw hX h_law hlat hn
    have heq := maxDiv_lattice_eq_ofReal_log_supRatio hh hn hν
      (by simpa only [← sumMass_def] using hbn)
    dsimp only [Function.comp_apply]
    rw [heq]; rfl

/-- Under `CondSG μ`, `D_∞(S_n ‖ Z_n) → 0 ↔ Γ_n → 1` (`eq:infinite divergence`). -/
theorem tendsto_maxDiv_zero_iff_tendsto_supRatioGamma_one_of_condSG {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) (hSG : CondSG μ) :
    Tendsto (fun n : ℕ ↦ maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n))
        atTop (𝓝 0) ↔
      Tendsto (supRatioGamma P X a h) atTop (𝓝 1) := by
  have hbdd : ∀ᶠ n : ℕ in atTop, BddAbove (Set.range fun k : ℤ ↦
      sumMass P X a h n k / quantizedGaussianWeight a h n k) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact bddAbove_sumMass_div_quantizedGaussianWeight h_indep hX h_law hSG a hlat.pos_span hn
  simpa [hbdd] using tendsto_maxDiv_zero_iff_tendsto_supRatioGamma_one h_indep hX h_law hlat

/-! ### 2. Sufficiency of `(SG)`, `(C)`, and `(US)` (`sec:proof`, Sufficiency) -/

private lemma tendsto_sqrt_mul_exp_neg_mul {c δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ c * Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * δ))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun y : ℝ ↦ y ^ 1 * Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hcomp := (hpow.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)).const_mul δ⁻¹
  rw [mul_zero] at hcomp
  have hexp_inv : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(n : ℝ) * δ)) atTop (𝓝 0) := by
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_apply]
    rw [pow_one, show -(n : ℝ) * δ = -((n : ℝ) * δ) by ring]
    field_simp [hδ.ne']
  have hsqrt_le : ∀ᶠ n : ℕ in atTop,
      Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * δ) ≤
        Real.sqrt (2 * Real.pi) * ((n : ℝ) * Real.exp (-(n : ℝ) * δ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hsn : (1 : ℝ) ≤ n := by exact_mod_cast hn
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq (by linarith)
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    calc Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * δ)
        = Real.sqrt (2 * Real.pi) * (Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * δ)) := by ring
      _ ≤ Real.sqrt (2 * Real.pi) * ((n : ℝ) * Real.exp (-(n : ℝ) * δ)) := by gcongr
  have h0 : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * δ))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hexp_inv.const_mul (Real.sqrt (2 * Real.pi)))
      (Eventually.of_forall fun _ ↦ by positivity) hsqrt_le
  simpa [mul_assoc] using h0.const_mul c

/-- Sufficiency of `(SG)`, `(C)`, and `(US)` for `Γ_n → 1` (`sec:proof`). -/
theorem tendsto_supRatioGamma_one_of_condSG_of_condC_of_condUS {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) (hSG : CondSG μ) (hC : CondC μ) (hUS : CondUS μ h) :
    Tendsto (supRatioGamma P X a h) atTop (𝓝 1) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_law h_indep hX h_law
  have hh := hlat.pos_span
  obtain ⟨δ₀, hδ₀_pos, C, _, hprop⟩ :=
    prop_uniform_integral_estimate h_indep hX h_law hlat hSG hC hUS
  have hupper : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∀ᶠ n : ℕ in atTop, supRatioGamma P X a h n ≤ 1 / Real.sqrt (1 - ε) + ε := by
    intro ε hε₀ hε₁
    obtain ⟨δ₁, hδ₁_pos, hC₁⟩ := (condC_iff μ).mp hC ε hε₀
    let δ := min δ₀ δ₁
    have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
    have hfar_lim : Tendsto (fun n : ℕ ↦
        (1 / h) * Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * δ)) atTop (𝓝 0) :=
      tendsto_sqrt_mul_exp_neg_mul hδ_pos
    have hsqrt_lim : Tendsto (fun n : ℕ ↦ C / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hfar_ev := hfar_lim.eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / Real.sqrt (1 - ε) + ε))
    have hsqrt_ev := hsqrt_lim.eventually (Iio_mem_nhds hε₀)
    filter_upwards [eventually_ge_atTop 2, hfar_ev, hsqrt_ev] with n hn hfar hsq
    rw [supRatioGamma_def]
    refine ciSup_le fun k ↦ ?_
    let t := latticePoint a h n k / Real.sqrt n
    by_cases ht : laplaceDefectA μ t ≤ δ
    · have hK_gt : 1 - ε ≤ iteratedDeriv 2 (cgf id μ) t := by
        have hA'' := hC₁ t (ht.trans (min_le_right _ _))
        rw [iteratedDeriv_two_laplaceDefectA hSG.integrable_exp t] at hA''
        linarith
      have hsqrt_ge : Real.sqrt (1 - ε) ≤ Real.sqrt (iteratedDeriv 2 (cgf id μ) t) :=
        Real.sqrt_le_sqrt hK_gt
      have hsqrt_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (by linarith)
      have hbd := (hprop n hn).2 k (ht.trans (min_le_left _ _))
      have hσ_pos : 0 < iteratedDeriv 2 (cgf id μ) t := lt_of_lt_of_le (by linarith) hK_gt
      have hexp_le : Real.exp (-(n : ℝ) * laplaceDefectA μ t -
          (n : ℝ) * (deriv (laplaceDefectA μ) t) ^ 2 /
            (2 * iteratedDeriv 2 (cgf id μ) t)) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hA_nn := laplaceDefectA_nonneg hSG t
        have h1 : 0 ≤ (n : ℝ) * laplaceDefectA μ t := mul_nonneg (Nat.cast_nonneg n) hA_nn
        have h2 : 0 ≤ (n : ℝ) * (deriv (laplaceDefectA μ) t) ^ 2 /
            (2 * iteratedDeriv 2 (cgf id μ) t) := by positivity
        linarith
      have hmain_le : Real.exp (-(n : ℝ) * laplaceDefectA μ t -
          (n : ℝ) * (deriv (laplaceDefectA μ) t) ^ 2 /
            (2 * iteratedDeriv 2 (cgf id μ) t)) /
          Real.sqrt (iteratedDeriv 2 (cgf id μ) t) ≤ 1 / Real.sqrt (1 - ε) :=
        div_le_div₀ zero_le_one hexp_le hsqrt_pos hsqrt_ge
      linarith [(abs_le.mp hbd).2, hsq]
    · have ht_gt : δ < laplaceDefectA μ t := lt_of_not_ge ht
      have hpq := (lem_pq_ratio_re h_indep hX h_law hlat hSG (by omega : 1 ≤ n) k).1
      have hIre : (tiltedFourierIntegralI μ h n t).re ≤ 1 :=
        (abs_le.mp ((Complex.abs_re_le_norm _).trans
          (norm_tiltedFourierIntegralI_le_one μ hh n t))).2
      have hexp_le : Real.exp (-(n : ℝ) * laplaceDefectA μ t) ≤ Real.exp (-(n : ℝ) * δ) :=
        Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
      have hpq_le : sumMass P X a h n k / quantizedGaussianWeight a h n k ≤
          (1 / h) * Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * δ) := by
        rw [hpq]
        have hpref : 0 ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) / h *
            Real.exp (-(n : ℝ) * laplaceDefectA μ t) := by positivity
        calc Real.sqrt (2 * Real.pi * (n : ℝ)) / h *
              Real.exp (-(n : ℝ) * laplaceDefectA μ t) * (tiltedFourierIntegralI μ h n t).re
            ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) / h *
                Real.exp (-(n : ℝ) * laplaceDefectA μ t) * 1 :=
              mul_le_mul_of_nonneg_left hIre hpref
          _ ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) / h * Real.exp (-(n : ℝ) * δ) := by
              rw [mul_one]; gcongr
          _ = (1 / h) * Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * δ) := by ring
      exact hpq_le.trans hfar.le
  have hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 1 - ε ≤ supRatioGamma P X a h n := by
    intro ε hε
    have hQ_inv : Tendsto (fun n : ℕ ↦ (quantizedGaussianMassSum a h n)⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using (tendsto_quantizedGaussianMassSum_one a hh).inv₀ one_ne_zero
    filter_upwards [eventually_ge_atTop 1,
      hQ_inv.eventually (Ioi_mem_nhds (by linarith : 1 - ε < 1))] with n hn hQ
    have hbdd := bddAbove_sumMass_div_quantizedGaussianWeight h_indep hX h_law hSG a hh hn
    exact hQ.le.trans (inv_quantizedGaussianMassSum_le_supRatioGamma h_indep hX h_law hlat hn hbdd)
  rw [Metric.tendsto_atTop]
  intro η hη
  have hcont : ContinuousAt (fun ε : ℝ ↦ 1 / Real.sqrt (1 - ε) + ε) 0 := by
    refine ContinuousAt.add ?_ continuousAt_id
    refine ContinuousAt.div continuousAt_const ?_ (by norm_num)
    exact (continuousAt_const.sub continuousAt_id).sqrt
  have hval : 1 / Real.sqrt (1 - (0 : ℝ)) + (0 : ℝ) < 1 + η := by norm_num; exact hη
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hcont.tendsto.eventually (Iio_mem_nhds hval))
  let ε₀ : ℝ := min (min (r / 2) (1 / 4)) (η / 2)
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_half : ε₀ < 1 / 2 :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have hε₀_ball : ε₀ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hε₀_ub : 1 / Real.sqrt (1 - ε₀) + ε₀ < 1 + η := hsub hε₀_ball
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hupper ε₀ hε₀_pos hε₀_half).and (hlower (η / 2) (half_pos hη)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hlt : supRatioGamma P X a h n < 1 + η := (hN n hn).1.trans_lt hε₀_ub
  have hgt : 1 - η / 2 ≤ supRatioGamma P X a h n := (hN n hn).2
  exact ⟨by linarith, by linarith⟩

/-- Sufficiency of `(SG)`, `(C)`, and `(US)` for `D_∞(S_n ‖ Z_n) → 0` (`sec:proof`). -/
theorem tendsto_maxDiv_zero_of_condSG_of_condC_of_condUS {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) (hSG : CondSG μ) (hC : CondC μ) (hUS : CondUS μ h) :
    Tendsto (fun n : ℕ ↦ maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n))
      atTop (𝓝 0) :=
  (tendsto_maxDiv_zero_iff_tendsto_supRatioGamma_one_of_condSG h_indep hX h_law hlat hSG).mpr
    (tendsto_supRatioGamma_one_of_condSG_of_condC_of_condUS h_indep hX h_law hlat hSG hC hUS)

/-! ### 3. Necessity of `(SG)`, `(C)`, and `(US)` and Universal `log 2` Gap (`sec:proof`) -/

private lemma integrable_exp_normalizedSum_of_maxDiv_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) {n : ℕ} (hn : 1 ≤ n)
    (hD : maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n) ≤ ENNReal.ofReal 1)
    (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * Real.sqrt n * x)) (normalizedSumLaw P X n) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let ν := normalizedSumLaw P X n
  have : IsProbabilityMeasure ν := isProbabilityMeasure_normalizedSumLaw hX n
  have hh := hlat.pos_span
  have hν := isLatticeLaw_normalizedSumLaw hX h_law hlat hn
  have hbd := (maxDiv_lattice_le_ofReal_iff hh hn hν zero_le_one).mp hD
  let C : ℝ := Real.exp 1 / quantizedGaussianMassSum a h n
  have hs_p : Summable fun k : ℤ ↦ ν.real {latticePoint a h n k} *
      Real.exp (t * Real.sqrt n * latticePoint a h n k) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
      (fun k ↦ ?_) ((summable_quantizedGaussianWeight_mul_exp a t hh hn).mul_left C)
    have hp_le : ν.real {latticePoint a h n k} ≤ C * quantizedGaussianWeight a h n k :=
      (div_le_iff₀ (quantizedGaussianWeight_pos hh hn k)).mp (hbd k)
    nlinarith [Real.exp_pos (t * Real.sqrt n * latticePoint a h n k)]
  refine ⟨(by fun_prop : Continuous fun x : ℝ ↦
      Real.exp (t * Real.sqrt n * x)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  let R : Set ℝ := Set.range (latticePoint a h n)
  have hR_meas : MeasurableSet R := (Set.countable_range _).measurableSet
  have hrange_eq : (Set.range fun k : ℤ ↦
      ((n : ℝ) * a / Real.sqrt n) + (k : ℝ) * latticeSpanN h n) = R := by
    ext x; simp [R, latticePoint_eq_add]
  have hnull : ν Rᶜ = 0 := by rw [← hrange_eq]; exact ((isLatticeLaw_iff _ _ _).mp hν).2
  have hdisj : Pairwise fun k₁ k₂ ↦ Disjoint ({latticePoint a h n k₁} : Set ℝ)
      ({latticePoint a h n k₂} : Set ℝ) :=
    fun _ _ hne ↦ Set.disjoint_singleton.mpr ((latticePoint_injective hh hn).ne hne)
  have hlin_compl : ∫⁻ x in Rᶜ, ENNReal.ofReal ‖Real.exp (t * Real.sqrt n * x)‖ ∂ν = 0 := by
    simp [Measure.restrict_eq_zero.mpr hnull]
  have hadd := lintegral_add_compl (fun x ↦ ENNReal.ofReal ‖Real.exp (t * Real.sqrt n * x)‖)
    hR_meas (μ := ν)
  rw [hlin_compl, add_zero] at hadd
  rw [← hadd, show R = ⋃ k : ℤ, {latticePoint a h n k} from Set.range_eq_iUnion _,
    lintegral_iUnion (fun _ ↦ measurableSet_singleton _) hdisj]
  have hts : (∑' k : ℤ, ∫⁻ x in {latticePoint a h n k},
      ENNReal.ofReal ‖Real.exp (t * Real.sqrt n * x)‖ ∂ν) =
      ENNReal.ofReal (∑' k : ℤ, ν.real {latticePoint a h n k} *
        Real.exp (t * Real.sqrt n * latticePoint a h n k)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le) hs_p]
    refine tsum_congr fun k ↦ ?_
    rw [lintegral_singleton, Real.norm_of_nonneg (Real.exp_pos _).le,
      show ν {latticePoint a h n k} = ENNReal.ofReal (ν.real {latticePoint a h n k}) by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)],
      mul_comm (ENNReal.ofReal (Real.exp _)), ← ENNReal.ofReal_mul measureReal_nonneg]
  rw [hts]
  exact ENNReal.ofReal_lt_top

/-- Necessity of `(SG)` (`sec:proof`, Step (1)): if `D_∞(S_n ‖ Z_n) → 0`, then `CondSG μ` holds.
-/
theorem condSG_of_tendsto_maxDiv_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hlat : IsLatticeLaw μ a h)
    (hD : Tendsto (fun n : ℕ ↦ maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n))
      atTop (𝓝 0)) :
    CondSG μ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_law h_indep hX h_law
  have hh := hlat.pos_span
  have hD1 : ∀ᶠ n : ℕ in atTop,
      maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n) ≤ ENNReal.ofReal 1 :=
    (hD.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr zero_lt_one))).mono fun _ hn ↦ hn.le
  obtain ⟨N, hN_both⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and hD1)
  have hN1 : 1 ≤ N := (hN_both N le_rfl).1
  have hDN : maxDiv (normalizedSumLaw P X N) (quantizedGaussianMeasure a h N) ≤ ENNReal.ofReal 1 :=
    (hN_both N le_rfl).2
  have hint : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ := fun t ↦ by
    have hint_ν := integrable_exp_normalizedSum_of_maxDiv_le h_indep hX h_law hlat hN1 hDN t
    have hsqn_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)).ne'
    have hlin_sum : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ i ∈ Finset.range N, X i ω)) ∂P < ⊤ := by
      have hfn : ((fun x : ℝ ↦ Real.exp (t * Real.sqrt N * x)) ∘ normalizedSum X N) =
          fun ω ↦ Real.exp (t * ∑ i ∈ Finset.range N, X i ω) := by
        ext ω; dsimp only [Function.comp_apply]
        rw [normalizedSum_def]; congr 1; field_simp [hsqn_ne]
      have hint_pull : Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ Finset.range N, X i ω)) P := by
        rw [← hfn]
        exact (integrable_map_measure (by fun_prop) (aemeasurable_normalizedSum_of_meas hX N)).mp
          hint_ν
      have hfin := hint_pull.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_norm] at hfin
      simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using hfin
    let Y : ℕ → Ω → ℝ≥0∞ := fun i ω ↦ ENNReal.ofReal (Real.exp (t * (hX i).mk (X i) ω))
    have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
      ENNReal.continuous_ofReal.measurable.comp
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
          (hX i).measurable_mk)
    have hY_indep : iIndepFun Y P :=
      (h_indep.congr fun i ↦ (hX i).ae_eq_mk).comp
        (fun _ x ↦ ENNReal.ofReal (Real.exp (t * x)))
        fun _ ↦ ENNReal.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    have hprod_ae : (fun ω ↦ ENNReal.ofReal (Real.exp (t * ∑ i ∈ Finset.range N, X i ω))) =ᵐ[P]
        fun ω ↦ ∏ i ∈ Finset.range N, Y i ω := by
      have hae_fin : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range N, X i ω = (hX i).mk (X i) ω :=
        (ae_ball_iff (Finset.range N).countable_toSet).mpr fun i _ ↦ (hX i).ae_eq_mk
      filter_upwards [hae_fin] with ω hω
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
      exact Finset.prod_congr rfl fun i hi ↦ by dsimp only [Y]; rw [hω i hi]
    have hprod_eq :=
      lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range N) Y hY_indep hY_meas
    rw [← lintegral_congr_ae hprod_ae] at hprod_eq
    have hmap_eq : ∀ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X i ω)) ∂P =
        ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂μ := fun i ↦ by
      have hfm : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (t * x))) (P.map (X i)) :=
        (ENNReal.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).aemeasurable
      rw [← h_law i]
      exact (lintegral_map' hfm (hX i)).symm
    have hterm : ∀ i, ∫⁻ ω, Y i ω ∂P = ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X 0 ω)) ∂P := fun i ↦
      (lintegral_congr_ae ((hX i).ae_eq_mk.symm.mono fun _ hω ↦ by dsimp only [Y]; rw [hω])).trans
        ((hmap_eq i).trans (hmap_eq 0).symm)
    simp_rw [hterm, Finset.prod_const, Finset.card_range] at hprod_eq
    have hpow_lt : (∫⁻ ω, ENNReal.ofReal (Real.exp (t * X 0 ω)) ∂P) ^ N < ⊤ :=
      hprod_eq ▸ hlin_sum
    have hsingle_lt : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X 0 ω)) ∂P < ⊤ := by
      by_contra hnot
      rw [top_le_iff.mp (not_lt.mp hnot), ENNReal.top_pow (by omega : N ≠ 0)] at hpow_lt
      exact (lt_irrefl ⊤) hpow_lt
    refine ⟨(by fun_prop : Continuous fun x : ℝ ↦ Real.exp (t * x)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using (hmap_eq 0).symm.trans_lt hsingle_lt
  obtain ⟨hbdd, hΓ_lim⟩ :=
    (tendsto_maxDiv_zero_iff_tendsto_supRatioGamma_one h_indep hX h_law hlat).mp hD
  refine ⟨hint, fun t ↦ ?_⟩
  have hpow_le : ∀ᶠ n : ℕ in atTop,
      mgf id μ t ≤ (supRatioGamma P X a h n * (modulatedGaussianSumG a h n t 0).re) ^
        ((n : ℝ)⁻¹) * Real.exp (t ^ 2 / 2) := by
    filter_upwards [eventually_ge_atTop 1, hbdd] with n hn hbn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let ν := normalizedSumLaw P X n
    have : IsProbabilityMeasure ν := isProbabilityMeasure_normalizedSumLaw hX n
    have hν := isLatticeLaw_normalizedSumLaw hX h_law hlat hn
    obtain ⟨hint_raw, hmgf_ν⟩ := integrable_and_mgf_normalizedSumLaw_aux h_indep hX h_law hint hn t
    have hint_ν : Integrable (fun x : ℝ ↦ Real.exp (t * Real.sqrt n * x)) ν := by
      simpa only [mul_comm (Real.sqrt n) t] using hint_raw
    have hmgf_sum : (mgf id μ t) ^ n =
        ∑' k : ℤ, sumMass P X a h n k * Real.exp (t * Real.sqrt n * latticePoint a h n k) := by
      rw [← hmgf_ν, mgf]; simp only [id_eq]
      let R : Set ℝ := Set.range (latticePoint a h n)
      have hR_meas : MeasurableSet R := (Set.countable_range _).measurableSet
      have hrange_eq : (Set.range fun k : ℤ ↦
          ((n : ℝ) * a / Real.sqrt n) + (k : ℝ) * latticeSpanN h n) = R := by
        ext x; simp [R, latticePoint_eq_add]
      have hnull : ν Rᶜ = 0 := by rw [← hrange_eq]; exact ((isLatticeLaw_iff _ _ _).mp hν).2
      have hdisj : Pairwise fun k₁ k₂ ↦ Disjoint ({latticePoint a h n k₁} : Set ℝ)
          ({latticePoint a h n k₂} : Set ℝ) :=
        fun _ _ hne ↦ Set.disjoint_singleton.mpr ((latticePoint_injective hh hn).ne hne)
      have h1 : ∫ x : ℝ, Real.exp (Real.sqrt n * t * x) ∂ν =
          ∫ x : ℝ, Real.exp (t * Real.sqrt n * x) ∂ν :=
        integral_congr_ae (ae_of_all _ fun x ↦ by ring_nf)
      rw [h1, ← MeasureTheory.integral_add_compl hR_meas hint_ν,
        Measure.restrict_eq_zero.mpr hnull, integral_zero_measure, add_zero,
        show R = ⋃ k : ℤ, {latticePoint a h n k} from Set.range_eq_iUnion _,
        integral_iUnion (fun _ ↦ measurableSet_singleton _) hdisj
          (by rw [← Set.range_eq_iUnion]; exact hint_ν.integrableOn)]
      refine tsum_congr fun k ↦ ?_
      rw [MeasureTheory.integral_singleton, smul_eq_mul, sumMass_def]
    have hs_q := summable_quantizedGaussianWeight_mul_exp a t hh hn
    have hs_p : Summable fun k : ℤ ↦
        sumMass P X a h n k * Real.exp (t * Real.sqrt n * latticePoint a h n k) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
        (fun k ↦ ?_) (hs_q.mul_left (supRatioGamma P X a h n))
      have hk := le_ciSup hbn k
      rw [← supRatioGamma_def] at hk
      have hp_le := (div_le_iff₀ (quantizedGaussianWeight_pos hh hn k)).mp hk
      nlinarith [Real.exp_pos (t * Real.sqrt n * latticePoint a h n k)]
    have hpow_n_le : (mgf id μ t) ^ n ≤
        (supRatioGamma P X a h n * (modulatedGaussianSumG a h n t 0).re) *
          Real.exp ((n : ℝ) * t ^ 2 / 2) := by
      rw [hmgf_sum]
      have hts_le : (∑' k : ℤ, sumMass P X a h n k *
          Real.exp (t * Real.sqrt n * latticePoint a h n k)) ≤
          supRatioGamma P X a h n * ∑' k : ℤ, quantizedGaussianWeight a h n k *
            Real.exp (t * Real.sqrt n * latticePoint a h n k) := by
        rw [← tsum_mul_left]
        refine hs_p.tsum_le_tsum (fun k ↦ ?_) (hs_q.mul_left _)
        have hk := le_ciSup hbn k
        rw [← supRatioGamma_def] at hk
        have hp_le := (div_le_iff₀ (quantizedGaussianWeight_pos hh hn k)).mp hk
        nlinarith [Real.exp_pos (t * Real.sqrt n * latticePoint a h n k)]
      rw [tsum_quantizedGaussianWeight_mul_exp_eq] at hts_le
      exact hts_le.trans_eq (by ring)
    have hrpow := Real.rpow_le_rpow (pow_nonneg mgf_nonneg n) hpow_n_le (inv_pos.mpr hn_pos).le
    rw [← Real.rpow_natCast (mgf id μ t) n, ← Real.rpow_mul mgf_nonneg,
      mul_inv_cancel₀ hn_pos.ne', Real.rpow_one,
      Real.mul_rpow (mul_nonneg
        (lt_of_lt_of_le (inv_pos.mpr (quantizedGaussianMassSum_pos hh hn))
          (inv_quantizedGaussianMassSum_le_supRatioGamma h_indep hX h_law hlat hn hbn)).le
        (modulatedGaussianSumG_zero_pos a t hh hn).le) (Real.exp_pos _).le,
      ← Real.exp_mul, show ((n : ℝ) * t ^ 2 / 2) * (n : ℝ)⁻¹ = t ^ 2 / 2 by
        field_simp [hn_pos.ne']] at hrpow
    exact hrpow
  have hprod_le : ∀ᶠ n : ℕ in atTop,
      supRatioGamma P X a h n * (modulatedGaussianSumG a h n t 0).re ≤
        supRatioGamma P X a h n * (1 + (2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2))) *
          Real.exp (-(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2))) := by
    filter_upwards [eventually_ge_atTop 1, hbdd] with n hn hbn
    have hΓ_nn : 0 ≤ supRatioGamma P X a h n :=
      (lt_of_lt_of_le (inv_pos.mpr (quantizedGaussianMassSum_pos hh hn))
        (inv_quantizedGaussianMassSum_le_supRatioGamma h_indep hX h_law hlat hn hbn)).le
    exact mul_le_mul_of_nonneg_left (modulatedGaussianSumG_zero_le a t hh hn) hΓ_nn
  have hpow_one : Tendsto (fun n : ℕ ↦
      (supRatioGamma P X a h n * (1 + (2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2))) *
        Real.exp (-(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2)))) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hbase := hΓ_lim.mul (tendsto_one_add_ch_exp_one h hh)
    rw [mul_one] at hbase
    have hexp_inv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [Real.rpow_zero] using hbase.rpow hexp_inv (Or.inl one_ne_zero)
  have hupper_lim : Tendsto (fun n : ℕ ↦
      (supRatioGamma P X a h n * (1 + (2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2))) *
        Real.exp (-(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2)))) ^ ((n : ℝ)⁻¹) *
        Real.exp (t ^ 2 / 2)) atTop (𝓝 (Real.exp (t ^ 2 / 2))) := by
    simpa only [one_mul] using hpow_one.mul_const (Real.exp (t ^ 2 / 2))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hupper_lim ?_
  filter_upwards [hpow_le, hprod_le, eventually_ge_atTop 1, hbdd] with n hn_bd hn_prod hn hbn
  refine hn_bd.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have hΓG_nn : 0 ≤ supRatioGamma P X a h n * (modulatedGaussianSumG a h n t 0).re :=
    mul_nonneg (lt_of_lt_of_le (inv_pos.mpr (quantizedGaussianMassSum_pos hh hn))
      (inv_quantizedGaussianMassSum_le_supRatioGamma h_indep hX h_law hlat hn hbn)).le
      (modulatedGaussianSumG_zero_pos a t hh hn).le
  exact Real.rpow_le_rpow hΓG_nn hn_prod (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Necessity of `(C)` (`sec:proof`, Step (2)): assuming `CondSG μ`, `Var[id; μ] ≠ 0`, and
`D_∞(S_n ‖ Z_n) → 0`, condition `CondC μ` holds. -/
theorem condC_of_tendsto_maxDiv_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hlat : IsLatticeLaw μ a h)
    (hSG : CondSG μ) (hvar : Var[id; μ] ≠ 0)
    (hD : Tendsto (fun n : ℕ ↦ maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n))
      atTop (𝓝 0)) :
    CondC μ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_law h_indep hX h_law
  have hh := hlat.pos_span
  have hΓ_lim : Tendsto (supRatioGamma P X a h) atTop (𝓝 1) :=
    (tendsto_maxDiv_zero_iff_tendsto_supRatioGamma_one_of_condSG h_indep hX h_law hlat hSG).mp hD
  by_contra hnotC
  rw [condC_iff] at hnotC
  push Not at hnotC
  obtain ⟨ε₀, hε₀_pos, hnot_δ⟩ := hnotC
  let ε : ℝ := min ε₀ (1 / 2)
  have hε_pos : 0 < ε := lt_min hε₀_pos (by norm_num)
  have hε_half : ε ≤ 1 / 2 := min_le_right _ _
  have hchoose : ∀ n : ℕ, ∃ t : ℝ,
      laplaceDefectA μ t ≤ 1 / ((n : ℝ) + 1) ^ 2 ∧ ε < iteratedDeriv 2 (laplaceDefectA μ) t := by
    intro n
    obtain ⟨t, htA, htA''⟩ := hnot_δ (1 / ((n : ℝ) + 1) ^ 2) (by positivity)
    exact ⟨t, htA, lt_of_le_of_lt (min_le_left _ _) htA''⟩
  choose t ht_A ht_A'' using hchoose
  have ht_A1 : ∀ n : ℕ, laplaceDefectA μ (t n) ≤ 1 := fun n ↦
    (ht_A n).trans (div_le_one_of_le₀
      (by nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (by positivity))
  have hK_bd : ∀ n : ℕ, 0 < iteratedDeriv 2 (cgf id μ) (t n) ∧
      iteratedDeriv 2 (cgf id μ) (t n) ≤ 1 - ε := fun n ↦ by
    refine ⟨iteratedDeriv_two_cgf_id_pos hSG.integrable_exp hvar (t n), ?_⟩
    have h2 := ht_A'' n
    rw [iteratedDeriv_two_laplaceDefectA hSG.integrable_exp (t n)] at h2
    linarith
  let C_exp : ℝ := 2 * Real.exp (3 / 2 + Real.sqrt 2) + 1 / 8
  have hpsi_bd : ∀ n : ℕ, 1 ≤ n →
      |((‖complexMGF id μ ((t n : ℂ) + ((1 / Real.sqrt n : ℝ) : ℂ) * Complex.I)‖ /
          mgf id μ (t n)) ^ n) -
          Real.exp (-iteratedDeriv 2 (cgf id μ) (t n) / 2)| ≤
        C_exp / Real.sqrt n := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let uₙ : ℝ := 1 / Real.sqrt n
    let z : ℂ := Complex.exp (-Complex.I * (uₙ : ℂ) * deriv (cgf id μ) (t n)) *
      (complexMGF id μ ((t n : ℂ) + (uₙ : ℂ) * Complex.I) / (mgf id μ (t n) : ℂ))
    let w : ℂ := Complex.exp (-((iteratedDeriv 2 (cgf id μ) (t n) * uₙ ^ 2 / 2 : ℝ) : ℂ))
    have hz_norm : ‖z‖ =
        ‖complexMGF id μ ((t n : ℂ) + (uₙ : ℂ) * Complex.I)‖ / mgf id μ (t n) := by
      have hexp1 : ‖Complex.exp (-Complex.I * (uₙ : ℂ) * deriv (cgf id μ) (t n))‖ = 1 := by
        rw [show -Complex.I * (uₙ : ℂ) * deriv (cgf id μ) (t n) =
          ((- (uₙ * deriv (cgf id μ) (t n)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hexp1, one_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg mgf_nonneg]
    have hz_le1 : ‖z‖ ≤ 1 := by
      rw [hz_norm]; exact norm_complexMGF_div_mgf_le_one μ (t n) uₙ
    have hK_nn : 0 ≤ iteratedDeriv 2 (cgf id μ) (t n) := (hK_bd n).1.le
    have hw_le1 : ‖w‖ ≤ 1 := by
      dsimp only [w]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg uₙ])
    have hw_pow : w ^ n =
        ((Real.exp (-iteratedDeriv 2 (cgf id μ) (t n) / 2) : ℝ) : ℂ) := by
      dsimp only [w]
      rw [← Complex.exp_nat_mul, Complex.ofReal_exp]
      congr 1
      have hsqn : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      dsimp only [uₙ]
      rw [div_pow, one_pow, hsqn]
      have hreal : (n : ℝ) * -(iteratedDeriv 2 (cgf id μ) (t n) * (1 / (n : ℝ)) / 2) =
          -iteratedDeriv 2 (cgf id μ) (t n) / 2 := by
        field_simp [hn_pos.ne']
      exact_mod_cast hreal
    have hzw : ‖z - w‖ ≤ C_exp * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hquad := norm_tilted_charFun_sub_gaussian_le hSG (ht_A1 n) uₙ
      have hK_le1 : iteratedDeriv 2 (cgf id μ) (t n) ≤ 1 := by linarith [(hK_bd n).2]
      have hu3 : |uₙ| ^ 3 = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [abs_of_pos (by positivity : 0 < uₙ), show uₙ = 1 / Real.sqrt n from rfl, one_div,
          inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_neg hn_pos.le]
        norm_num
      have hu4 : uₙ ^ 4 ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hu4_eq : uₙ ^ 4 = (n : ℝ) ^ (-2 : ℝ) := by
          dsimp only [uₙ]
          rw [one_div, inv_pow, show (Real.sqrt n) ^ 4 = ((Real.sqrt n) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hn_pos.le, ← Real.rpow_natCast, ← Real.rpow_neg hn_pos.le]
          norm_num
        rw [hu4_eq]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
      have hK2 : (iteratedDeriv 2 (cgf id μ) (t n)) ^ 2 ≤ 1 := by nlinarith
      calc ‖z - w‖
          ≤ (2 * Real.exp (3 / 2 + Real.sqrt 2)) * |uₙ| ^ 3 +
              (iteratedDeriv 2 (cgf id μ) (t n)) ^ 2 * uₙ ^ 4 / 8 := hquad
        _ ≤ (2 * Real.exp (3 / 2 + Real.sqrt 2)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) +
              1 * ((n : ℝ) ^ (-(3 / 2 : ℝ))) / 8 := by rw [hu3]; gcongr
        _ = C_exp * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by dsimp only [C_exp]; ring
    have hsum_bd : ‖∑ j ∈ Finset.range n, z ^ j * w ^ (n - 1 - j)‖ ≤ n := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ : ℕ ↦ (1 : ℝ)) fun j _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]))
      rw [norm_mul, norm_pow, norm_pow, ← mul_one (1 : ℝ)]
      exact mul_le_mul (pow_le_one₀ (norm_nonneg _) hz_le1)
        (pow_le_one₀ (norm_nonneg _) hw_le1) (pow_nonneg (norm_nonneg _) _) zero_le_one
    have hpow_diff : ‖z ^ n - w ^ n‖ ≤ C_exp / Real.sqrt n := by
      rw [← geom_sum₂_mul z w n, norm_mul]
      have hnr : (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) = (Real.sqrt n)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, mul_comm, ← Real.rpow_add_one hn_pos.ne']
        norm_num
      calc ‖∑ j ∈ Finset.range n, z ^ j * w ^ (n - 1 - j)‖ * ‖z - w‖
          ≤ (n : ℝ) * (C_exp * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul hsum_bd hzw (norm_nonneg _) (by positivity)
        _ = C_exp * ((n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
        _ = C_exp / Real.sqrt n := by rw [hnr, div_eq_mul_inv]
    have habs_diff : |‖z‖ ^ n - ‖w ^ n‖| ≤ ‖z ^ n - w ^ n‖ := by
      rw [← norm_pow z n]; exact abs_norm_sub_norm_le _ _
    have hwn_norm : ‖w ^ n‖ = Real.exp (-iteratedDeriv 2 (cgf id μ) (t n) / 2) := by
      rw [hw_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hz_norm, hwn_norm] at habs_diff
    exact habs_diff.trans hpow_diff
  have hlower_ev : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(n : ℝ) * laplaceDefectA μ (t n)) *
          (1 + Real.exp (-(1 - ε) / 2) - C_exp / Real.sqrt n) /
          (1 + Real.exp (-1 / 2) +
            2 * (2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2))) *
              Real.exp (-(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2))) ≤
        supRatioGamma P X a h n := by
    have hsq : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hsq_C : Tendsto (fun n : ℕ ↦ C_exp / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hsqn_ge : ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt n ≤ Real.pi / h :=
      (hsq.eventually (Iio_mem_nhds (by positivity : 0 < Real.pi / h))).mono fun _ hn ↦ hn.le
    have hsqn_C : ∀ᶠ n : ℕ in atTop, C_exp / Real.sqrt n ≤ 1 :=
      (hsq_C.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
    filter_upwards [eventually_ge_atTop 1, hsqn_ge, hsqn_C] with n hn hu_le hC_le
    have htest := lem_test h_indep hX h_law hlat hSG hn (t n) (1 / Real.sqrt n)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hGu := norm_modulatedGaussianSumG_le a (t n) (1 / Real.sqrt n) hh hn
      (by rwa [abs_of_pos (by positivity : 0 < 1 / Real.sqrt n)])
    have hu_sq : (n : ℝ) * (1 / Real.sqrt n) ^ 2 / 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    rw [show -(n : ℝ) * (1 / Real.sqrt n) ^ 2 / 2 = -((n : ℝ) * (1 / Real.sqrt n) ^ 2 / 2) by
      ring, hu_sq] at hGu
    have hdenom_pos : 0 < (modulatedGaussianSumG a h n (t n) 0).re +
        ‖modulatedGaussianSumG a h n (t n) (1 / Real.sqrt n)‖ :=
      add_pos_of_pos_of_nonneg (modulatedGaussianSumG_zero_pos a (t n) hh hn) (norm_nonneg _)
    have hdenom_le : (modulatedGaussianSumG a h n (t n) 0).re +
        ‖modulatedGaussianSumG a h n (t n) (1 / Real.sqrt n)‖ ≤
        1 + Real.exp (-1 / 2) +
          2 * (2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2))) *
            Real.exp (-(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2)) := by
      linarith [modulatedGaussianSumG_zero_le a (t n) hh hn]
    have hK_exp : Real.exp (-(1 - ε) / 2) ≤ Real.exp (-iteratedDeriv 2 (cgf id μ) (t n) / 2) :=
      Real.exp_le_exp.mpr (by linarith [(hK_bd n).2])
    have hnum_ge : 1 + Real.exp (-(1 - ε) / 2) - C_exp / Real.sqrt n ≤
        1 + (‖complexMGF id μ ((t n : ℂ) + ((1 / Real.sqrt n : ℝ) : ℂ) * Complex.I)‖ /
          mgf id μ (t n)) ^ n := by
      linarith [(abs_le.mp (hpsi_bd n hn)).1, hK_exp]
    have hnum_rhs_nn : 0 ≤ Real.exp (-(n : ℝ) * laplaceDefectA μ (t n)) *
        (1 + (‖complexMGF id μ ((t n : ℂ) + ((1 / Real.sqrt n : ℝ) : ℂ) * Complex.I)‖ /
          mgf id μ (t n)) ^ n) :=
      mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one
        (pow_nonneg (div_nonneg (norm_nonneg _) mgf_nonneg) n))
    exact (div_le_div₀ hnum_rhs_nn
      (mul_le_mul_of_nonneg_left hnum_ge (Real.exp_pos _).le) hdenom_pos hdenom_le).trans htest
  have hnA_lim : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * laplaceDefectA μ (t n)))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have hs : (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) =
          fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1) := by
        ext n; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
      rw [← hs]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    have hup : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
      have hrew : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1) ^ 2) =
          fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1)) := by
        ext n; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
      rw [hrew, show (0 : ℝ) = 0 * 1 by ring]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.mul h1
    have hneg : Tendsto (fun n : ℕ ↦ -((n : ℝ) / ((n : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
      simpa only [neg_zero] using hup.neg
    have hexp_0 : Tendsto (fun n : ℕ ↦ -(n : ℝ) * laplaceDefectA μ (t n)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg tendsto_const_nhds
        (fun n ↦ ?_) (fun n ↦ ?_)
      · have hmul := mul_le_mul_of_nonneg_left (ht_A n) (Nat.cast_nonneg n)
        linarith [show (n : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) = (n : ℝ) / ((n : ℝ) + 1) ^ 2 by ring]
      · nlinarith [laplaceDefectA_nonneg hSG (t n), Nat.cast_nonneg (α := ℝ) n]
    rw [← Real.exp_zero]
    exact (Real.continuous_exp.tendsto 0).comp hexp_0
  have hnum_lim : Tendsto (fun n : ℕ ↦
      Real.exp (-(n : ℝ) * laplaceDefectA μ (t n)) *
        (1 + Real.exp (-(1 - ε) / 2) - C_exp / Real.sqrt n)) atTop
      (𝓝 (1 + Real.exp (-(1 - ε) / 2))) := by
    have hsq : Tendsto (fun n : ℕ ↦ C_exp / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [sub_zero, one_mul] using
      hnA_lim.mul ((tendsto_const_nhds (x := 1 + Real.exp (-(1 - ε) / 2))).sub hsq)
  have hden_lim : Tendsto (fun n : ℕ ↦
      1 + Real.exp (-1 / 2) +
        2 * (2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2))) *
          Real.exp (-(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2))) atTop (𝓝 (1 + Real.exp (-1 / 2))) := by
    have hrew : (fun n : ℕ ↦ 1 + Real.exp (-1 / 2) +
        2 * (2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2))) *
          Real.exp (-(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2))) = fun n : ℕ ↦
        1 + Real.exp (-1 / 2) +
          2 * ((2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2))) *
            Real.exp (-(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2))) := funext fun _ ↦ by ring
    rw [hrew]
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := 1 + Real.exp (-1 / 2))).add ((tendsto_ch_exp_zero h hh).const_mul 2)
  have hgap : (1 + Real.exp (-(1 - ε) / 2)) / (1 + Real.exp (-1 / 2)) ≤ 1 :=
    le_of_tendsto_of_tendsto (hnum_lim.div hden_lim (by positivity)) hΓ_lim hlower_ev
  have hstrict : Real.exp (-1 / 2) < Real.exp (-(1 - ε) / 2) := Real.exp_lt_exp.mpr (by linarith)
  have hcontra : 1 < (1 + Real.exp (-(1 - ε) / 2)) / (1 + Real.exp (-1 / 2)) :=
    (one_lt_div (by positivity : 0 < 1 + Real.exp (-1 / 2))).mpr (by linarith)
  linarith

/-- Universal lower bound `2 ≤ liminf (fun n ↦ ENNReal.ofReal (supRatioGamma P X a h n)) atTop`
whenever `CondSG μ` holds and `CondUS μ h` fails (`sec:proof`, Step (3)). -/
theorem two_le_liminf_ofReal_supRatioGamma_of_not_condUS {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) (hSG : CondSG μ) (hnotUS : ¬ CondUS μ h) :
    (2 : ℝ≥0∞) ≤ liminf (fun n : ℕ ↦ ENNReal.ofReal (supRatioGamma P X a h n)) atTop := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_law h_indep hX h_law
  have hh := hlat.pos_span
  rw [condUS_def] at hnotUS
  push Not at hnotUS
  obtain ⟨η₀, ⟨hη₀_pos, hη₀_lt⟩, hfail⟩ := hnotUS
  have hchoose : ∀ j : ℕ, ∃ t u : ℝ,
      laplaceDefectA μ t ≤ 1 / ((j : ℝ) + 2) ∧ η₀ ≤ |u| ∧ |u| ≤ Real.pi / h ∧
        1 - 1 / ((j : ℝ) + 2) <
          ‖complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I)‖ / mgf id μ t := fun j ↦ by
    have hj_pos : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
    have hj_lt : 1 / ((j : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
    obtain ⟨t, htA, u, hu_lo, hu_hi, hgt⟩ :=
      hfail (1 / ((j : ℝ) + 2)) hj_pos (1 - 1 / ((j : ℝ) + 2)) ⟨by linarith, by linarith⟩
    exact ⟨t, u, htA, hu_lo, hu_hi, hgt⟩
  choose t u ht_A hu_lo hu_hi hmod_gt using hchoose
  have hfixed_n : ∀ n : ℕ, 1 ≤ n →
      2 / (1 + (1 + 2 * (2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2)))) *
          Real.exp (-(n : ℝ) * η₀ ^ 2 / 2)) ≤
        supRatioGamma P X a h n := by
    intro n hn
    let Cₕ : ℝ := 2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2))
    have hCh_pos : 0 < Cₕ := by
      have hexp_lt1 : Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2) < 1 :=
        Real.exp_lt_one_iff.mpr (by
          rw [show -(n : ℝ) * Real.pi ^ 2 / h ^ 2 = -((n : ℝ) * Real.pi ^ 2 / h ^ 2) by ring]
          exact neg_lt_zero.mpr (by positivity))
      exact div_pos two_pos (sub_pos.mpr hexp_lt1)
    have hj_bd : ∀ j : ℕ,
        Real.exp (-(n : ℝ) / ((j : ℝ) + 2)) * (1 + (1 - 1 / ((j : ℝ) + 2)) ^ n) /
            (1 + (1 + 2 * Cₕ) * Real.exp (-(n : ℝ) * η₀ ^ 2 / 2)) ≤
          supRatioGamma P X a h n := by
      intro j
      have htest := lem_test h_indep hX h_law hlat hSG hn (t j) (u j)
      have hG0 := modulatedGaussianSumG_zero_le a (t j) hh hn
      have hGu := norm_modulatedGaussianSumG_le a (t j) (u j) hh hn (hu_hi j)
      have hGu_eta : Real.exp (-(n : ℝ) * (u j) ^ 2 / 2) ≤
          Real.exp (-(n : ℝ) * η₀ ^ 2 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : η₀ ^ 2 ≤ (u j) ^ 2 := by
          rw [← sq_abs (u j)]; exact pow_le_pow_left₀ hη₀_pos.le (hu_lo j) 2
        nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hpi_eta : Real.exp (-(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2)) ≤
          Real.exp (-(n : ℝ) * η₀ ^ 2 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : η₀ ^ 2 ≤ (Real.pi / h) ^ 2 := pow_le_pow_left₀ hη₀_pos.le hη₀_lt.le 2
        rw [div_pow] at hsq
        have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) n)
        have hrew : -(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2) =
            -((n : ℝ) * (Real.pi ^ 2 / h ^ 2)) / 2 := by ring
        rw [hrew]; linarith
      have hdenom_pos : 0 < (modulatedGaussianSumG a h n (t j) 0).re +
          ‖modulatedGaussianSumG a h n (t j) (u j)‖ :=
        add_pos_of_pos_of_nonneg (modulatedGaussianSumG_zero_pos a (t j) hh hn) (norm_nonneg _)
      have hdenom_le : (modulatedGaussianSumG a h n (t j) 0).re +
          ‖modulatedGaussianSumG a h n (t j) (u j)‖ ≤
          1 + (1 + 2 * Cₕ) * Real.exp (-(n : ℝ) * η₀ ^ 2 / 2) := by
        dsimp only [Cₕ] at *; nlinarith
      have hexpA : Real.exp (-(n : ℝ) / ((j : ℝ) + 2)) ≤
          Real.exp (-(n : ℝ) * laplaceDefectA μ (t j)) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left (ht_A j) (Nat.cast_nonneg (α := ℝ) n)
        have hrew : -(n : ℝ) / ((j : ℝ) + 2) = -((n : ℝ) * (1 / ((j : ℝ) + 2))) := by ring
        rw [hrew]; linarith
      have h1j_nn : 0 ≤ 1 - 1 / ((j : ℝ) + 2) :=
        sub_nonneg.mpr
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity))
      have hpow_le : (1 - 1 / ((j : ℝ) + 2)) ^ n ≤
          (‖complexMGF id μ ((t j : ℂ) + (u j : ℂ) * Complex.I)‖ / mgf id μ (t j)) ^ n :=
        pow_le_pow_left₀ h1j_nn (hmod_gt j).le n
      have hnum_le : Real.exp (-(n : ℝ) / ((j : ℝ) + 2)) * (1 + (1 - 1 / ((j : ℝ) + 2)) ^ n) ≤
          Real.exp (-(n : ℝ) * laplaceDefectA μ (t j)) *
            (1 + (‖complexMGF id μ ((t j : ℂ) + (u j : ℂ) * Complex.I)‖ / mgf id μ (t j)) ^ n) :=
        mul_le_mul hexpA (by linarith) (by positivity) (Real.exp_pos _).le
      have hnum_rhs_nn : 0 ≤ Real.exp (-(n : ℝ) * laplaceDefectA μ (t j)) *
          (1 + (‖complexMGF id μ ((t j : ℂ) + (u j : ℂ) * Complex.I)‖ / mgf id μ (t j)) ^ n) :=
        mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one
          (pow_nonneg (div_nonneg (norm_nonneg _) mgf_nonneg) n))
      exact (div_le_div₀ hnum_rhs_nn hnum_le hdenom_pos hdenom_le).trans htest
    have hinv_j2 : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim_j : Tendsto (fun j : ℕ ↦
        Real.exp (-(n : ℝ) / ((j : ℝ) + 2)) * (1 + (1 - 1 / ((j : ℝ) + 2)) ^ n) /
          (1 + (1 + 2 * Cₕ) * Real.exp (-(n : ℝ) * η₀ ^ 2 / 2))) atTop
        (𝓝 (2 / (1 + (1 + 2 * Cₕ) * Real.exp (-(n : ℝ) * η₀ ^ 2 / 2)))) := by
      have hexp0 : Tendsto (fun j : ℕ ↦ Real.exp (-(n : ℝ) / ((j : ℝ) + 2))) atTop (𝓝 1) := by
        have hmul0 : Tendsto (fun j : ℕ ↦ -(n : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) := by
          simpa only [mul_zero] using
            ((tendsto_const_nhds (x := -(n : ℝ))).mul hinv_j2).congr fun j ↦ by ring
        simpa only [Function.comp_def, Real.exp_zero] using
          (Real.continuous_exp.tendsto 0).comp hmul0
      have hpow1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) + (1 - 1 / ((j : ℝ) + 2)) ^ n) atTop (𝓝 2) := by
        have hsub : Tendsto (fun j : ℕ ↦ (1 : ℝ) - 1 / ((j : ℝ) + 2)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_j2
        simpa only [one_pow, one_add_one_eq_two] using (hsub.pow n).const_add (1 : ℝ)
      simpa only [one_mul] using (hexp0.mul hpow1).div_const _
    exact le_of_tendsto hlim_j (Eventually.of_forall hj_bd)
  let b : ℕ → ℝ := fun n ↦ 2 /
    (1 + (1 + 2 * (2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2)))) *
      Real.exp (-(n : ℝ) * η₀ ^ 2 / 2))
  have hb_lim : Tendsto b atTop (𝓝 2) := by
    have hexp1 := tendsto_exp_neg_mul_div_nhds_zero (pow_pos Real.pi_pos 2) (pow_pos hh 2)
    have hexp2 := tendsto_exp_neg_mul_div_nhds_zero (pow_pos hη₀_pos 2) two_pos
    have hden : Tendsto (fun n : ℕ ↦
        1 + (1 + 2 * (2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2)))) *
          Real.exp (-(n : ℝ) * η₀ ^ 2 / 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds.add
          ((tendsto_const_nhds.div (tendsto_const_nhds.sub hexp1) (by norm_num)).const_mul 2)).mul
          hexp2)
    have hdiv := (tendsto_const_nhds (x := (2 : ℝ))).div hden one_ne_zero
    simpa only [b, Pi.div_def, div_one] using hdiv
  have hB_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (b n)) atTop (𝓝 (2 : ℝ≥0∞)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.continuous_ofReal.tendsto 2).comp hb_lim
  rw [← hB_enn.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ENNReal.ofReal_le_ofReal (hfixed_n n hn)

/-- Real-valued lower bound `2 ≤ liminf_{n → ∞} Γ_n` under `CondSG μ` and `¬ CondUS μ h`. -/
theorem two_le_liminf_supRatioGamma_of_not_condUS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hlat : IsLatticeLaw μ a h)
    (hSG : CondSG μ) (hnotUS : ¬ CondUS μ h)
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop (supRatioGamma P X a h)) :
    2 ≤ liminf (supRatioGamma P X a h) atTop := by
  have henn := two_le_liminf_ofReal_supRatioGamma_of_not_condUS h_indep hX h_law hlat hSG hnotUS
  by_contra hlt
  push Not at hlt
  let m : ℝ := (liminf (supRatioGamma P X a h) atTop + 2) / 2
  have hm_gt : liminf (supRatioGamma P X a h) atTop < m := by dsimp [m]; linarith
  have hm_lt : m < 2 := by dsimp [m]; linarith
  have hfreq : ∃ᶠ n : ℕ in atTop, supRatioGamma P X a h n < m :=
    frequently_lt_of_liminf_lt hcobdd hm_gt
  have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal m ≤ ENNReal.ofReal (supRatioGamma P X a h n) := by
    have hlt_enn : ENNReal.ofReal m < (2 : ℝ≥0∞) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr hm_lt
    exact (eventually_lt_of_lt_liminf (hlt_enn.trans_le henn)).mono fun _ hn ↦ hn.le
  obtain ⟨n, hnm, hmn⟩ := (hfreq.and_eventually hev).exists
  have hn_pos : 0 < supRatioGamma P X a h n := by
    by_contra hle
    push Not at hle
    have h0 : ENNReal.ofReal (supRatioGamma P X a h n) = 0 := ENNReal.ofReal_of_nonpos hle
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hmn
    have hm_pos : 0 < m := by
      have hnonneg : 0 ≤ liminf (supRatioGamma P X a h) atTop := by
        refine le_liminf_of_le hcobdd ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        exact (supRatioGamma_pos_of_condSG h_indep hX h_law hlat hSG hk).le
      dsimp [m]; linarith
    linarith
  linarith [(ENNReal.ofReal_le_ofReal_iff hn_pos.le).mp hmn]

/-- **Universal `log 2` divergence gap (`sec:proof`, Step (3))**: assuming ONLY `CondSG μ` and
`¬ CondUS μ h`, `ENNReal.ofReal (Real.log 2) ≤ liminf_{n → ∞} D_∞(S_n ‖ Z_n)`. -/
theorem ofReal_log_two_le_liminf_maxDiv_of_not_condUS {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) (hSG : CondSG μ) (hnotUS : ¬ CondUS μ h) :
    ENNReal.ofReal (Real.log 2) ≤
      liminf (fun n : ℕ ↦ maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n))
        atTop :=
  ofReal_log_two_le_liminf_maxDiv_of_two_le h_indep hX h_law hlat hSG
    (two_le_liminf_ofReal_supRatioGamma_of_not_condUS h_indep hX h_law hlat hSG hnotUS)

/-- Necessity of `(US)` (`sec:proof`, Step (3)): assuming `CondSG μ` and `D_∞(S_n ‖ Z_n) → 0`,
condition `CondUS μ h` holds. -/
theorem condUS_of_tendsto_maxDiv_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hlat : IsLatticeLaw μ a h)
    (hSG : CondSG μ)
    (hD : Tendsto (fun n : ℕ ↦ maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n))
      atTop (𝓝 0)) :
    CondUS μ h := by
  by_contra hnotUS
  have hlog2 := ofReal_log_two_le_liminf_maxDiv_of_not_condUS h_indep hX h_law hlat hSG hnotUS
  rw [hD.liminf_eq, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hlog2
  exact not_le_of_gt (Real.log_pos one_lt_two) hlog2

/-! ### 4. Main Characterization (`thm:main1`), Moment Identities, and Tsallis Corollaries -/

/-- Under `CondSG μ` and `IsProbabilityMeasure μ`, `∫ x, x ∂μ = 0`. -/
theorem integral_id_eq_zero_of_condSG {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hSG : CondSG μ) :
    ∫ x : ℝ, x ∂μ = 0 := by
  have ht0 : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
    simp [integrableExpSet_id_eq_univ hSG.integrable_exp]
  have hder0 : deriv (laplaceDefectA μ) 0 = 0 := by
    have hsq := deriv_laplaceDefectA_sq_le hSG 0
    rw [laplaceDefectA_zero, mul_zero] at hsq
    nlinarith [sq_nonneg (deriv (laplaceDefectA μ) 0)]
  rw [deriv_laplaceDefectA hSG.integrable_exp 0, zero_sub, neg_eq_zero] at hder0
  have hK'0 : deriv (cgf id μ) 0 = ∫ x : ℝ, x ∂μ := by
    simpa [mgf_zero, Real.exp_zero] using deriv_cgf ht0
  exact hK'0.symm.trans hder0

/-- Under `CondSG μ`, `CondC μ`, and `IsProbabilityMeasure μ`, `∫ x, x ^ 2 ∂μ = 1`. -/
theorem integral_sq_eq_one_of_condSG_of_condC {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hSG : CondSG μ) (hC : CondC μ) :
    ∫ x : ℝ, x ^ 2 ∂μ = 1 := by
  have ht0 : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
    simp [integrableExpSet_id_eq_univ hSG.integrable_exp]
  have hA''0 : iteratedDeriv 2 (laplaceDefectA μ) 0 = 0 :=
    ((condC_iff_condC1_and_condC2 hSG).mp hC).1 0 (laplaceDefectA_zero μ)
  rw [iteratedDeriv_two_laplaceDefectA hSG.integrable_exp 0, sub_eq_zero] at hA''0
  have hvar : Var[id; expTiltMeasure μ 0] = 1 :=
    (variance_id_expTiltMeasure (μ := μ) ht0).trans hA''0.symm
  have htilt0 : expTiltMeasure μ 0 = μ := by
    rw [expTiltMeasure_def]; simp
  rw [htilt0] at hvar
  have hm2 : MemLp (id : ℝ → ℝ) 2 μ := memLp_of_mem_interior_integrableExpSet ht0 2
  rw [variance_eq_integral hm2.aemeasurable] at hvar
  simpa [id, integral_id_eq_zero_of_condSG hSG] using hvar

/-- General infinite-order Rényi CLT characterization under `IsLatticeLaw μ a h` (`thm:main1`):
`D_∞(S_n ‖ Z_n) → 0 ↔ CondSG μ ∧ CondC μ ∧ CondUS μ h`. -/
theorem tendsto_maxDiv_zero_iff_of_isLatticeLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hlat : IsLatticeLaw μ a h) :
    Tendsto (fun n : ℕ ↦ maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n))
        atTop (𝓝 0) ↔
      CondSG μ ∧ CondC μ ∧ CondUS μ h := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_law h_indep hX h_law
  constructor
  · intro hD
    have hSG := condSG_of_tendsto_maxDiv_zero h_indep hX h_law hlat hD
    have hUS := condUS_of_tendsto_maxDiv_zero h_indep hX h_law hlat hSG hD
    have hvar : Var[id; μ] ≠ 0 := by
      intro hvar0
      have hh := hlat.pos_span
      have hpi_mem : Real.pi / (2 * h) ∈ Set.Ioo (0 : ℝ) (Real.pi / h) :=
        ⟨by positivity, div_lt_div_of_pos_left Real.pi_pos hh (by linarith)⟩
      obtain ⟨δ, hδ_pos, ρ, ⟨_, hρ1⟩, hbd⟩ := hUS (Real.pi / (2 * h)) hpi_mem
      have h0 : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
        simp [integrableExpSet_id_eq_univ hSG.integrable_exp]
      have hm2 : MemLp (id : ℝ → ℝ) 2 μ := memLp_of_mem_interior_integrableExpSet h0 2
      have hvar_eq : ∫ x : ℝ, x ^ 2 ∂μ = 0 := by
        rw [variance_eq_integral hm2.aemeasurable] at hvar0
        simpa [id, integral_id_eq_zero_of_condSG hSG] using hvar0
      have hae : ∀ᵐ x ∂μ, x = 0 :=
        ((integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg x)
          (by simpa using hm2.integrable_sq)).mp hvar_eq).mono fun _ hx ↦ sq_eq_zero_iff.mp hx
      have hL0 : ∀ z : ℂ, complexMGF id μ z = 1 := fun z ↦ by
        rw [complexMGF]; simp only [id_eq]
        rw [integral_congr_ae (g := fun _ : ℝ ↦ (1 : ℂ)) (hae.mono fun x hx ↦ by simp [hx])]
        simp
      have hbad := hbd 0 (by simp [hδ_pos.le]) (Real.pi / (2 * h))
        (by rw [abs_of_pos (by positivity)])
        (by rw [abs_of_pos (by positivity)]
            exact div_le_div_of_nonneg_left Real.pi_pos.le hh (by linarith))
      rw [show ((0 : ℝ) : ℂ) + ((Real.pi / (2 * h) : ℝ) : ℂ) * Complex.I =
        ((Real.pi / (2 * h) : ℝ) : ℂ) * Complex.I by simp, hL0, mgf_zero, norm_one, div_one]
        at hbad
      linarith
    exact ⟨hSG, condC_of_tendsto_maxDiv_zero h_indep hX h_law hlat hSG hvar hD, hUS⟩
  · rintro ⟨hSG, hC, hUS⟩
    exact tendsto_maxDiv_zero_of_condSG_of_condC_of_condUS h_indep hX h_law hlat hSG hC hUS

/-- **Infinite-order Rényi CLT for lattice random variables (`thm:main1`)**:
for i.i.d. `X` with zero mean, unit variance, and maximal span `h > 0`,
`D_∞(S_n ‖ Z_n) → 0` iff `(SG)`, `(C)`, and `(US)` hold. -/
theorem thm_main1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ}
    (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hmax : IsMaximalLatticeSpan μ a h)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hsq : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    Tendsto (fun n : ℕ ↦ maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n))
        atTop (𝓝 0) ↔
      CondSG μ ∧ CondC μ ∧ CondUS μ h := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_law h_indep hX h_law
  have hlat : IsLatticeLaw μ a h := hmax.isLatticeLaw
  constructor
  · intro hD
    have hSG := condSG_of_tendsto_maxDiv_zero h_indep hX h_law hlat hD
    have h0 : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
      simp [integrableExpSet_id_eq_univ hSG.integrable_exp]
    have hm2 : MemLp (id : ℝ → ℝ) 2 μ := memLp_of_mem_interior_integrableExpSet h0 2
    have hvar : Var[id; μ] ≠ 0 := by
      rw [variance_eq_integral hm2.aemeasurable]; simp [id, hmean, hsq]
    exact ⟨hSG, condC_of_tendsto_maxDiv_zero h_indep hX h_law hlat hSG hvar hD,
      condUS_of_tendsto_maxDiv_zero h_indep hX h_law hlat hSG hD⟩
  · rintro ⟨hSG, hC, hUS⟩
    exact tendsto_maxDiv_zero_of_condSG_of_condC_of_condUS h_indep hX h_law hlat hSG hC hUS

/-- Infinite-order Rényi CLT expressed directly with `InformationTheory.renyiDiv ⊤`. -/
theorem thm_main1_renyiDiv_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ}
    (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hmax : IsMaximalLatticeSpan μ a h)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hsq : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    Tendsto (fun n : ℕ ↦ renyiDiv ⊤ (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n))
        atTop (𝓝 0) ↔
      CondSG μ ∧ CondC μ ∧ CondUS μ h := by
  simpa only [renyiDiv_top] using thm_main1 h_indep hX h_law hmax hmean hsq

/-- Infinite-order relative Tsallis entropy CLT (`T_∞(S_n ‖ Z_n) → 0`) for lattice random
variables. -/
theorem thm_main1_tsallis_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ}
    (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hmax : IsMaximalLatticeSpan μ a h)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hsq : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    Tendsto (fun n : ℕ ↦
        tsallisRelEntropy ⊤ (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n))
        atTop (𝓝 0) ↔
      CondSG μ ∧ CondC μ ∧ CondUS μ h := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : ∀ n : ℕ, IsProbabilityMeasure (normalizedSumLaw P X n) :=
    fun n ↦ isProbabilityMeasure_normalizedSumLaw hX n
  have hZ : ∀ n : ℕ, IsProbabilityMeasure (quantizedGaussianMeasure a h (n + 1)) :=
    fun n ↦ isProbabilityMeasure_quantizedGaussianMeasure hmax.isLatticeLaw.pos_span
      (Nat.succ_pos n)
  rw [← tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦
      tsallisRelEntropy ⊤ (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n)) 1,
    tendsto_tsallisRelEntropy_zero_iff (α := ⊤)
      (fun n ↦ normalizedSumLaw P X (n + 1))
      (fun n ↦ quantizedGaussianMeasure a h (n + 1)) WithTop.top_pos,
    tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦
      renyiDiv ⊤ (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n)) 1]
  exact thm_main1_renyiDiv_top h_indep hX h_law hmax hmean hsq

end Papers.arxiv_2608_16144
