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

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2608_16144.GaussianMoments
import Papers.arxiv_2608_16144.ShiftedInversion
import TauCeti.Probability.Moments.Basic

/-!
# Pointwise Lattice Ratio Asymptotics and Supremum Ratio Lower Bound

This module formalizes Remark 1.4(1) (`rem:Th1.2`, `eq:Gamma-finite`), Section 10 (*Uniform
asymptotics for $p_{n,k} / q_{n,k}$*, `lem:p/q-ratio` and `prop:uniform-integral-estimate`), and
Section 11 (*A lower bound for the supremum ratio*, `lem:test`) of Zhen Fu and Jiange Li,
*"Central limit theorem in Rényi divergence for lattice random variables"* (`arXiv:2608.16144`).
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16144.sumMass_le_exp_neg_half_sq`,
  `Papers.arxiv_2608_16144.bddAbove_sumMass_div_quantizedGaussianWeight`,
  `Papers.arxiv_2608_16144.supRatioGamma_le_sqrt_two_pi_mul_div_h`,
  `Papers.arxiv_2608_16144.maxDiv_normalizedSumLaw_eq_of_condSG`,
  `Papers.arxiv_2608_16144.maxDiv_normalizedSumLaw_lt_top_of_condSG`: sub-Gaussian finiteness
  and upper bound on $\Gamma_n$ and $D_\infty(S_n \Vert Z_n)$ (`rem:Th1.2`, `eq:Gamma-finite`).
* `Papers.arxiv_2608_16144.tiltedFourierIntegralI`,
  `Papers.arxiv_2608_16144.norm_tiltedFourierIntegralI_le_one`,
  `Papers.arxiv_2608_16144.lem_pq_ratio`, `Papers.arxiv_2608_16144.lem_pq_ratio_re`,
  `Papers.arxiv_2608_16144.exists_norm_tiltedFourierIntegralI_sub_le`,
  `Papers.arxiv_2608_16144.prop_uniform_integral_estimate`: shifted Fourier representation and
  uniform $O(1/n)$ and $O(1/\sqrt{n})$ asymptotics (`lem:p/q-ratio`,
  `prop:uniform-integral-estimate`).
* `Papers.arxiv_2608_16144.modulatedGaussianSumG`,
  `Papers.arxiv_2608_16144.modulatedGaussianSumG_zero_eq_real`,
  `Papers.arxiv_2608_16144.modulatedGaussianSumG_zero_pos`,
  `Papers.arxiv_2608_16144.modulatedGaussianSumG_zero_le`,
  `Papers.arxiv_2608_16144.norm_modulatedGaussianSumG_le`,
  `Papers.arxiv_2608_16144.norm_modulatedGaussianSumG_le_zero`,
  `Papers.arxiv_2608_16144.lem_test`: modulated Gaussian lattice sums $G_n(t, u)$ and tilted
  test-function lower bound on $\Gamma_n$ (`lem:test`).

## Source correspondence

* Section 1.2 (`rem:Th1.2`, `eq:Gamma-finite`), lines 329--339 of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).
* Section 10 (`sec:pointwise asymptotics`, `lem:p/q-ratio`, `eq:p/q-ratio`, `eq:I`,
  `eq:I_n-bound`, `prop:uniform-integral-estimate`, `eq:uniform-integral-estimate`,
  `eq:uniform-lattice-ratio`), lines 2218--2392 of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).
* Section 11 (`sec:A lower bound for the maximal ratio`, `eq:necessity-gaussian-sum`,
  `eq:G-0-sum`, `eq:G_n-bound`, `lem:test`, `eq:test`), lines 2440--2506 of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_16144

/-! ### 1. Sub-Gaussian Finiteness of `Γ_n` and `D_∞(S_n ‖ Z_n)` (`rem:Th1.2`, `eq:Gamma-finite`) -/

private lemma aemeasurable_normalizedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) :
    AEMeasurable (normalizedSum X n) P := by
  rw [show normalizedSum X n = fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n from
    funext (normalizedSum_def X n)]
  exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i).div_const _

private lemma integrable_and_mgf_normalizedSumLaw {Ω : Type*} [MeasurableSpace Ω]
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
  have hint_map : Integrable (fun x : ℝ ↦ Real.exp (Real.sqrt n * t * x))
      (normalizedSumLaw P X n) := by
    rw [normalizedSumLaw_def]
    exact (integrable_map_measure (by fun_prop) (aemeasurable_normalizedSum hX n)).mpr
      (hfn.symm ▸ hint_sum)
  refine ⟨hint_map, ?_⟩
  rw [normalizedSumLaw_def, mgf_id_map (aemeasurable_normalizedSum hX n)]
  have hmgf_eq : mgf (normalizedSum X n) P (Real.sqrt n * t) =
      mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P t := by
    simp only [mgf]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ congrFun hfn ω)
  rw [hmgf_eq, h_indep.mgf_sum_of_aemeasurable (fun i _ ↦ hX i)]
  have hterm : ∀ i, mgf (X i) P t = mgf id μ t := fun i ↦ by
    rw [← mgf_id_map (hX i), h_law i]
  simp_rw [hterm, Finset.prod_const, Finset.card_range]

/-- Sub-Gaussian Chernoff upper bound `p_{n,k} ≤ exp (-x_{n,k}^2 / 2)` (`rem:Th1.2`,
`eq:Gamma-finite`). -/
theorem sumMass_le_exp_neg_half_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hSG : CondSG μ) (a h : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    sumMass P X a h n k ≤ Real.exp (-(latticePoint a h n k) ^ 2 / 2) := by
  let ν := normalizedSumLaw P X n
  let x := latticePoint a h n k
  let t := x / Real.sqrt n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hxt : Real.sqrt n * t = x := mul_div_cancel₀ x hsqn
  obtain ⟨hint_ν, hmgf_ν⟩ := integrable_and_mgf_normalizedSumLaw h_indep hX h_law
    hSG.integrable_exp hn t
  have hmarkov : ν.real {x} * Real.exp (x ^ 2) ≤ mgf id ν (Real.sqrt n * t) := by
    have hsing : ∫ y in {x}, Real.exp (Real.sqrt n * t * y) ∂ν =
        ν.real {x} * Real.exp (x ^ 2) := by
      rw [MeasureTheory.integral_singleton, smul_eq_mul, hxt, sq]
    rw [← hsing, mgf]
    simpa only [id_eq] using setIntegral_le_integral hint_ν
      (ae_of_all _ fun y ↦ (Real.exp_pos _).le)
  have hmgf_le : (mgf id μ t) ^ n ≤ Real.exp (x ^ 2 / 2) := by
    calc (mgf id μ t) ^ n
        ≤ (Real.exp (t ^ 2 / 2)) ^ n := pow_le_pow_left₀ mgf_nonneg (hSG.mgf_le t) n
      _ = Real.exp ((n : ℝ) * (t ^ 2 / 2)) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (x ^ 2 / 2) := by
          congr 1; dsimp [t]
          rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  have hmul : sumMass P X a h n k * Real.exp (x ^ 2) ≤ Real.exp (x ^ 2 / 2) := by
    rw [sumMass_def]; exact hmarkov.trans (hmgf_ν.trans_le hmgf_le)
  calc sumMass P X a h n k
      = (sumMass P X a h n k * Real.exp (x ^ 2)) * Real.exp (-(x ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2)) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = Real.exp (-x ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring

private lemma sumMass_div_quantizedGaussianWeight_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    (hSG : CondSG μ) (a : ℝ) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    sumMass P X a h n k / quantizedGaussianWeight a h n k ≤
      Real.sqrt (2 * Real.pi * (n : ℝ)) / h := by
  have hq_pos := quantizedGaussianWeight_pos (a := a) hh hn k
  rw [div_le_iff₀ hq_pos]
  refine (sumMass_le_exp_neg_half_sq h_indep hX h_law hSG a h hn k).trans_eq ?_
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [quantizedGaussianWeight_def, latticeSpanN_def, stdGaussianPDF_eq,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [show -(latticePoint a h n k) ^ 2 / 2 = -((latticePoint a h n k) ^ 2 / 2) by ring]
  field_simp [hh.ne', hsqn.ne', h2pi.ne']

/-- Under `CondSG μ` and `0 < h`, the lattice probability ratios `p_{n,k} / q_{n,k}` are bounded
above (`rem:Th1.2`). -/
theorem bddAbove_sumMass_div_quantizedGaussianWeight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    (hSG : CondSG μ) (a : ℝ) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n) :
    BddAbove (Set.range fun k : ℤ ↦
      sumMass P X a h n k / quantizedGaussianWeight a h n k) :=
  ⟨Real.sqrt (2 * Real.pi * (n : ℝ)) / h, by
    rintro _ ⟨k, rfl⟩
    exact sumMass_div_quantizedGaussianWeight_le h_indep hX h_law hSG a hh hn k⟩

/-- Sub-Gaussian upper bound `Γ_n ≤ √(2π n) / h` (`rem:Th1.2`, `eq:Gamma-finite`). -/
theorem supRatioGamma_le_sqrt_two_pi_mul_div_h {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    (hSG : CondSG μ) (a : ℝ) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n) :
    supRatioGamma P X a h n ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) / h := by
  rw [supRatioGamma_def]
  exact ciSup_le (sumMass_div_quantizedGaussianWeight_le h_indep hX h_law hSG a hh hn)

/-- Strict positivity of `supRatioGamma P X a h n` under `CondSG μ` and `IsLatticeLaw μ a h`. -/
theorem supRatioGamma_pos_of_condSG {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) (hSG : CondSG μ) {n : ℕ} (hn : 1 ≤ n) :
    0 < supRatioGamma P X a h n := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let ν := normalizedSumLaw P X n
  have : IsProbabilityMeasure ν := isProbabilityMeasure_normalizedSumLaw hX n
  have hν : IsLatticeLaw ν ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n) :=
    isLatticeLaw_normalizedSumLaw hX h_law hlat hn
  have hh := hlat.pos_span
  have hbdd := bddAbove_sumMass_div_quantizedGaussianWeight h_indep hX h_law hSG a hh hn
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
  exact pos_of_mul_pos_left (zero_lt_one.trans_le hsum_le)
    (quantizedGaussianMassSum_pos hh hn).le

/-- Exact evaluation `D_∞(S_n ‖ Z_n) = ENNReal.ofReal (log (Γ_n * Q_n))` under `CondSG μ`
(`rem:Th1.2`). -/
theorem maxDiv_normalizedSumLaw_eq_of_condSG {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) (hSG : CondSG μ) {n : ℕ} (hn : 1 ≤ n) :
    maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n) =
      ENNReal.ofReal (Real.log (supRatioGamma P X a h n * quantizedGaussianMassSum a h n)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (normalizedSumLaw P X n) :=
    isProbabilityMeasure_normalizedSumLaw hX n
  have hbdd : BddAbove (Set.range fun k : ℤ ↦
      (normalizedSumLaw P X n).real {latticePoint a h n k} / quantizedGaussianWeight a h n k) := by
    simpa only [← sumMass_def] using
      bddAbove_sumMass_div_quantizedGaussianWeight h_indep hX h_law hSG a hlat.pos_span hn
  have heq := maxDiv_lattice_eq_ofReal_log_supRatio hlat.pos_span hn
    (isLatticeLaw_normalizedSumLaw hX h_law hlat hn) hbdd
  have hΓ_eq : latticeSupRatio (normalizedSumLaw P X n) a h n = supRatioGamma P X a h n := by
    simp only [latticeSupRatio_def, supRatioGamma_def, sumMass_def]
  have hΓ_pos := supRatioGamma_pos_of_condSG h_indep hX h_law hlat hSG hn
  have hQ_pos := quantizedGaussianMassSum_pos (a := a) hlat.pos_span hn
  rw [heq, hΓ_eq, ← Real.log_mul hΓ_pos.ne' hQ_pos.ne']

/-- Under `CondSG μ`, `D_∞(S_n ‖ Z_n) < ⊤` for every `n ≥ 1` (`rem:Th1.2`). -/
theorem maxDiv_normalizedSumLaw_lt_top_of_condSG {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ)
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) (hSG : CondSG μ) {n : ℕ} (hn : 1 ≤ n) :
    maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n) < ⊤ ∧
      maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure a h n) =
        ENNReal.ofReal (Real.log (supRatioGamma P X a h n * quantizedGaussianMassSum a h n)) := by
  have heq := maxDiv_normalizedSumLaw_eq_of_condSG h_indep hX h_law hlat hSG hn
  exact ⟨heq ▸ ENNReal.ofReal_lt_top, heq⟩

/-! ### 2. Shifted Fourier Ratio Representation and Uniform Asymptotics (Section 10) -/

/-- Tilted Fourier integral `I_n(t) = (h / (2π)) ∫_{-π/h}^{π/h} e^{-i n t u} (L(t+iu)/L(t))^n du`
(`eq:I`). -/
def tiltedFourierIntegralI (μ : Measure ℝ) (h : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ((h / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ u in (-Real.pi / h)..(Real.pi / h),
      Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ) * (u : ℂ)) *
        (complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I) / (mgf id μ t : ℂ)) ^ n

/-- Definitional unfolding of `tiltedFourierIntegralI`. -/
theorem tiltedFourierIntegralI_def (μ : Measure ℝ) (h : ℝ) (n : ℕ) (t : ℝ) :
    tiltedFourierIntegralI μ h n t =
      ((h / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ u in (-Real.pi / h)..(Real.pi / h),
          Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ) * (u : ℂ)) *
            (complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I) / (mgf id μ t : ℂ)) ^ n := by
  rfl

/-- Uniform unit bound `‖I_n(t)‖ ≤ 1` for `0 < h` (`eq:I_n-bound`). -/
theorem norm_tiltedFourierIntegralI_le_one (μ : Measure ℝ) {h : ℝ} (hh : 0 < h)
    (n : ℕ) (t : ℝ) :
    ‖tiltedFourierIntegralI μ h n t‖ ≤ 1 := by
  rw [tiltedFourierIntegralI_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ h / (2 * Real.pi))]
  have hint_le : ‖∫ u in (-Real.pi / h)..(Real.pi / h),
      Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ) * (u : ℂ)) *
        (complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I) / (mgf id μ t : ℂ)) ^ n‖ ≤
      1 * |Real.pi / h - (-Real.pi / h)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ ?_
    have hexp : ‖Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ) * (u : ℂ))‖ = 1 := by
      rw [show -Complex.I * (n : ℂ) * (t : ℂ) * (u : ℂ) =
        ((-(n : ℝ) * t * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hpow : ‖(complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I) / (mgf id μ t : ℂ)) ^ n‖ ≤
        1 := by
      rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg mgf_nonneg]
      exact pow_le_one₀ (div_nonneg (norm_nonneg _) mgf_nonneg)
        (norm_complexMGF_div_mgf_le_one μ t u)
    rw [norm_mul, hexp, one_mul]
    exact hpow
  have hlen : |Real.pi / h - (-Real.pi / h)| = 2 * Real.pi / h := by
    rw [show Real.pi / h - (-Real.pi / h) = 2 * Real.pi / h by ring,
      abs_of_pos (by positivity)]
  rw [one_mul, hlen] at hint_le
  calc h / (2 * Real.pi) * ‖∫ u in (-Real.pi / h)..(Real.pi / h),
        Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ) * (u : ℂ)) *
          (complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I) / (mgf id μ t : ℂ)) ^ n‖
      ≤ h / (2 * Real.pi) * (2 * Real.pi / h) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = 1 := by field_simp [hh.ne', Real.pi_ne_zero]

/-- Exact complex representation of `p_{n,k} / q_{n,k}` via `tiltedFourierIntegralI`
(`lem:p/q-ratio`, `eq:p/q-ratio`). -/
theorem lem_pq_ratio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hlat : IsLatticeLaw μ a h)
    (hSG : CondSG μ) {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    ((sumMass P X a h n k / quantizedGaussianWeight a h n k : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi * (n : ℝ)) / h *
        Real.exp (-(n : ℝ) * laplaceDefectA μ (latticePoint a h n k / Real.sqrt n)) : ℝ) : ℂ) *
        tiltedFourierIntegralI μ h n (latticePoint a h n k / Real.sqrt n) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ :=
    h_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hX 0)).mpr inferInstance
  let x := latticePoint a h n k
  let t := x / Real.sqrt n
  let δ := latticeSpanN h n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hh : 0 < h := hlat.pos_span
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn_ne : Real.sqrt n ≠ 0 := hsqn_pos.ne'
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hL_pos : 0 < mgf id μ t := mgf_pos (hSG.integrable_exp t)
  have hL_cne : (mgf id μ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
  have hinv := sumMass_eq_shifted_fourier_integral h_indep hX h_law hlat
    hSG.integrable_exp hn k (-x)
  have ha_lim : Real.sqrt n * (-Real.pi / h) = -Real.pi / δ := by
    dsimp [δ]; rw [latticeSpanN_def]; field_simp [hh.ne', hsqn_ne]
  have hb_lim : Real.sqrt n * (Real.pi / h) = Real.pi / δ := by
    dsimp [δ]; rw [latticeSpanN_def]; field_simp [hh.ne', hsqn_ne]
  let g : ℝ → ℂ := fun v ↦
    Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ)) *
      (complexMGF id μ ((Complex.I * (v : ℂ) - ((-x : ℝ) : ℂ)) / (Real.sqrt n : ℂ))) ^ n
  have hsub_int : ∫ v in (-Real.pi / δ)..(Real.pi / δ), g v =
      (Real.sqrt n : ℂ) * ∫ u in (-Real.pi / h)..(Real.pi / h), g (Real.sqrt n * u) := by
    have h1 := intervalIntegral.smul_integral_comp_mul_left (f := g) (a := -Real.pi / h)
      (b := Real.pi / h) (Real.sqrt n)
    rw [ha_lim, hb_lim, Complex.real_smul] at h1
    exact h1.symm
  have hintegrand : (fun u : ℝ ↦ g (Real.sqrt n * u)) = fun u : ℝ ↦
      (((mgf id μ t) ^ n : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ) * (u : ℂ)) *
          (complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I) / (mgf id μ t : ℂ)) ^ n) := by
    ext u; dsimp [g]
    have hx_eq : x = Real.sqrt n * t := (mul_div_cancel₀ x hsqn_ne).symm
    have hsqn2 : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hn_pos.le
    have hexp_arg : -Complex.I * ((Real.sqrt n * u : ℝ) : ℂ) * (x : ℂ) =
        -Complex.I * (n : ℂ) * (t : ℂ) * (u : ℂ) := by
      rw [hx_eq]; push_cast
      calc -Complex.I * ((Real.sqrt n : ℂ) * (u : ℂ)) * ((Real.sqrt n : ℂ) * (t : ℂ))
          = -Complex.I * ((Real.sqrt n : ℂ) * (Real.sqrt n : ℂ)) * (t : ℂ) * (u : ℂ) := by ring
        _ = -Complex.I * (n : ℂ) * (t : ℂ) * (u : ℂ) := by rw [hsqn2]
    have hmgf_arg : (Complex.I * ((Real.sqrt n * u : ℝ) : ℂ) - ((-x : ℝ) : ℂ)) /
        (Real.sqrt n : ℂ) = (t : ℂ) + (u : ℂ) * Complex.I := by
      rw [hx_eq]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hsqn_ne]; ring
    rw [hexp_arg, hmgf_arg, Complex.ofReal_pow, div_pow]
    field_simp [pow_ne_zero n hL_cne]
  rw [Complex.ofReal_div]
  rw [hinv, show (∫ u in (-Real.pi / latticeSpanN h n)..(Real.pi / latticeSpanN h n), _) =
    ∫ v in (-Real.pi / δ)..(Real.pi / δ), g v from rfl, hsub_int, hintegrand,
    intervalIntegral.integral_const_mul]
  have hLn_eq : Real.exp (-x * x) * (mgf id μ t) ^ n =
      Real.exp (-(x ^ 2 / 2)) * Real.exp (-(n : ℝ) * laplaceDefectA μ t) := by
    have hL_exp : mgf id μ t = Real.exp (t ^ 2 / 2 - laplaceDefectA μ t) := by
      rw [laplaceDefectA_def, sub_sub_cancel, exp_cgf (X := id) (hSG.integrable_exp t)]
    rw [hL_exp, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; dsimp [t]
    rw [div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']; ring
  have hq_eq : quantizedGaussianWeight a h n k =
      (h / Real.sqrt n) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) := by
    rw [quantizedGaussianWeight_def, latticeSpanN_def, stdGaussianPDF_eq]
  rw [tiltedFourierIntegralI_def]
  have hreal : Real.exp (-x * x) * (latticeSpanN h n / (2 * Real.pi)) *
      Real.sqrt n * (mgf id μ t) ^ n / quantizedGaussianWeight a h n k =
      (Real.sqrt (2 * Real.pi * (n : ℝ)) / h * Real.exp (-(n : ℝ) * laplaceDefectA μ t)) *
        (h / (2 * Real.pi)) := by
    have h1 : Real.exp (-x * x) * (latticeSpanN h n / (2 * Real.pi)) *
        Real.sqrt n * (mgf id μ t) ^ n =
        (Real.exp (-x * x) * (mgf id μ t) ^ n) *
          ((latticeSpanN h n / (2 * Real.pi)) * Real.sqrt n) := by ring
    rw [h1, hLn_eq, hq_eq, latticeSpanN_def,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    field_simp [hh.ne', hsqn_ne, h2pi_pos.ne', Real.pi_ne_zero, (Real.exp_pos _).ne']
  calc (Real.exp (-x * x) : ℂ) * ((latticeSpanN h n / (2 * Real.pi) : ℝ) : ℂ) *
        ((Real.sqrt n : ℂ) * ((((mgf id μ t) ^ n : ℝ) : ℂ) *
          ∫ u in (-Real.pi / h)..(Real.pi / h),
            Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ) * (u : ℂ)) *
              (complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I) / (mgf id μ t : ℂ)) ^ n)) /
        (quantizedGaussianWeight a h n k : ℂ)
      = ((Real.exp (-x * x) * (latticeSpanN h n / (2 * Real.pi)) *
          Real.sqrt n * (mgf id μ t) ^ n / quantizedGaussianWeight a h n k : ℝ) : ℂ) *
          ∫ u in (-Real.pi / h)..(Real.pi / h),
            Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ) * (u : ℂ)) *
              (complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I) / (mgf id μ t : ℂ)) ^ n := by
          push_cast; ring
    _ = _ := by rw [hreal]; dsimp only [t, x]; push_cast; ring

/-- Real-part form of `lem:p/q-ratio` (`eq:p/q-ratio`), together with vanishing imaginary part of
`I_n(x_{n,k} / √n)`. -/
theorem lem_pq_ratio_re {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hlat : IsLatticeLaw μ a h)
    (hSG : CondSG μ) {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    sumMass P X a h n k / quantizedGaussianWeight a h n k =
      (Real.sqrt (2 * Real.pi * (n : ℝ)) / h) *
        Real.exp (-(n : ℝ) * laplaceDefectA μ (latticePoint a h n k / Real.sqrt n)) *
        (tiltedFourierIntegralI μ h n (latticePoint a h n k / Real.sqrt n)).re ∧
      (tiltedFourierIntegralI μ h n (latticePoint a h n k / Real.sqrt n)).im = 0 := by
  have hc := lem_pq_ratio h_indep hX h_law hlat hSG hn k
  have hre := congrArg Complex.re hc
  have him := congrArg Complex.im hc
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_im, add_zero] at hre him
  have hpos : 0 < Real.sqrt (2 * Real.pi * (n : ℝ)) / h *
      Real.exp (-(n : ℝ) * laplaceDefectA μ (latticePoint a h n k / Real.sqrt n)) :=
    mul_pos (div_pos (Real.sqrt_pos.mpr (mul_pos (by positivity) (Nat.cast_pos.mpr hn)))
      hlat.pos_span) (Real.exp_pos _)
  exact ⟨hre, (mul_eq_zero.mp him.symm).resolve_left hpos.ne'⟩

/-! ### 2B. Uniform Integral and Lattice Ratio Asymptotics (`prop:uniform-integral-estimate`) -/

private def tiltedCenteredCF (μ : Measure ℝ) (t u : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (u : ℂ) * ((deriv (cgf id μ) t : ℝ) : ℂ)) *
    (complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I) / (mgf id μ t : ℂ))

private lemma norm_tiltedCenteredCF (μ : Measure ℝ) (t u : ℝ) :
    ‖tiltedCenteredCF μ t u‖ =
      ‖complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I)‖ / mgf id μ t := by
  dsimp [tiltedCenteredCF]
  have hexp : ‖Complex.exp (-Complex.I * (u : ℂ) * ((deriv (cgf id μ) t : ℝ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * (u : ℂ) * ((deriv (cgf id μ) t : ℝ) : ℂ) =
      ((-u * deriv (cgf id μ) t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hexp, one_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg mgf_nonneg]

private lemma intervalIntegral_abs_cube_mul_exp_le {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∫ u in (-η)..η, |u| ^ 3 * Real.exp (-c * u ^ 2) ≤ 1 / c ^ 2 := by
  let f : ℝ → ℝ := fun u ↦ |u| ^ 3 * Real.exp (-c * u ^ 2)
  have hf_cont : Continuous f := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) (-η) 0)
    (hf_cont.intervalIntegrable (μ := volume) 0 η)).symm
  have hneg : ∫ u in (-η)..0, f u = ∫ u in (0 : ℝ)..η, f u := by
    have h1 := intervalIntegral.integral_comp_neg f (a := 0) (b := η)
    simpa [f] using h1.symm
  let F : ℝ → ℝ := fun u ↦ -((c * u ^ 2 + 1) / (2 * c ^ 2)) * Real.exp (-c * u ^ 2)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) η, HasDerivAt F (u ^ 3 * Real.exp (-c * u ^ 2)) u := by
    intro u _
    have hd1 : HasDerivAt (fun x : ℝ ↦ -((c * x ^ 2 + 1) / (2 * c ^ 2)))
        (-(u / c)) u := by
      convert (((((hasDerivAt_pow 2 u).const_mul c).add_const 1).div_const (2 * c ^ 2)).neg)
        using 1
      field_simp [hc.ne']; ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x ^ 2))
        (Real.exp (-c * u ^ 2) * (-2 * c * u)) u :=
      ((hasDerivAt_pow 2 u).const_mul (-c)).exp.congr_deriv (by ring)
    convert hd1.mul hd2 using 1
    field_simp [hc.ne']; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ u ^ 3 * Real.exp (-c * u ^ 2)).intervalIntegrable 0 η)
  have hpos_eq : ∫ u in (0 : ℝ)..η, f u = ∫ u in (0 : ℝ)..η, u ^ 3 * Real.exp (-c * u ^ 2) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hη.le] at hu
    dsimp [f]; rw [abs_of_nonneg hu.1]
  have hF_eta : F η ≤ 0 := by
    dsimp [F]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
  have hF0 : F 0 = -(1 / c ^ 2) / 2 := by simp [F]; ring
  change ∫ u in (-η)..η, f u ≤ 1 / c ^ 2
  rw [hsplit, hneg, hpos_eq, hftc, hF0]
  linarith

private lemma setIntegral_compl_Icc_exp_neg_mul_sq_le {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∫ u in (Set.Icc (-η) η)ᶜ, Real.exp (-c * u ^ 2) ≤
      (1 / (c * η)) * Real.exp (-c * η ^ 2) := by
  have hint_half : Integrable (fun u : ℝ ↦ Real.exp (-(c / 2) * u ^ 2)) :=
    integrable_exp_neg_mul_sq (half_pos hc)
  have hint_u : Integrable (fun u : ℝ ↦ |u| * Real.exp (-c * u ^ 2)) := by
    refine (hint_half.const_mul (2 / c + 1)).mono (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_abs u]
    have h2 : (c / 2) * u ^ 2 ≤ Real.exp ((c / 2) * u ^ 2) - 1 := by
      linarith [Real.add_one_le_exp ((c / 2) * u ^ 2)]
    have h3 : |u| ≤ (2 / c + 1) * Real.exp ((c / 2) * u ^ 2) := by
      have hu2 : u ^ 2 ≤ (2 / c) * (Real.exp ((c / 2) * u ^ 2) - 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
      have hexp1 : 1 ≤ Real.exp ((c / 2) * u ^ 2) :=
        Real.one_le_exp (by positivity)
      calc |u| ≤ 1 + (2 / c) * (Real.exp ((c / 2) * u ^ 2) - 1) := by linarith
        _ ≤ Real.exp ((c / 2) * u ^ 2) + (2 / c) * Real.exp ((c / 2) * u ^ 2) := by
            linarith [div_nonneg (zero_le_two : (0 : ℝ) ≤ 2) hc.le]
        _ = (2 / c + 1) * Real.exp ((c / 2) * u ^ 2) := by ring
    calc |u| * Real.exp (-c * u ^ 2)
        ≤ (2 / c + 1) * Real.exp ((c / 2) * u ^ 2) * Real.exp (-c * u ^ 2) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = (2 / c + 1) * Real.exp (-(c / 2) * u ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hcompl_eq : (Set.Icc (-η) η)ᶜ = Set.Iio (-η) ∪ Set.Ioi η := by
    ext u; simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union,
      Set.mem_Iio, Set.mem_Ioi]
  have hdisj : Disjoint (Set.Iio (-η)) (Set.Ioi η) :=
    Set.disjoint_left.mpr fun u hu1 hu2 ↦ by linarith [Set.mem_Iio.mp hu1, Set.mem_Ioi.mp hu2]
  have hle_dom : ∫ u in (Set.Icc (-η) η)ᶜ, Real.exp (-c * u ^ 2) ≤
      (1 / η) * ∫ u in (Set.Icc (-η) η)ᶜ, |u| * Real.exp (-c * u ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrable_exp_neg_mul_sq hc).integrableOn
      (hint_u.const_mul _).integrableOn measurableSet_Icc.compl fun u hu ↦ ?_
    have hgt : η < |u| := not_le.mp fun h ↦ hu (abs_le.mp h)
    have h1 : 1 ≤ (1 / η) * |u| := by
      rw [one_div_mul_eq_div]; exact (le_div_iff₀ hη).mpr (by linarith)
    calc Real.exp (-c * u ^ 2) = 1 * Real.exp (-c * u ^ 2) := (one_mul _).symm
      _ ≤ ((1 / η) * |u|) * Real.exp (-c * u ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (1 / η) * (|u| * Real.exp (-c * u ^ 2)) := by ring
  let G : ℝ → ℝ := fun u ↦ -(1 / (2 * c)) * Real.exp (-c * u ^ 2)
  have hG_deriv : ∀ u ∈ Set.Ici η, HasDerivAt G (u * Real.exp (-c * u ^ 2)) u := fun u _ ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x ^ 2))
        (Real.exp (-c * u ^ 2) * (-2 * c * u)) u :=
      ((hasDerivAt_pow 2 u).const_mul (-c)).exp.congr_deriv (by ring)
    convert (hd.const_mul (-(1 / (2 * c)))) using 1
    field_simp [hc.ne']
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ -c * u ^ 2) atTop atBot := by
      simpa only [Function.comp_def, neg_mul] using
        Filter.tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num)).const_mul_atTop hc)
    simpa [G] using (Real.tendsto_exp_atBot.comp h1).const_mul (-(1 / (2 * c)))
  have hint_pos_on : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-c * u ^ 2)) (Set.Ioi η) := by
    refine hint_u.integrableOn.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    dsimp only; rw [abs_of_pos (hη.trans (Set.mem_Ioi.mp hu))]
  have hIoi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv hint_pos_on hG_lim
  have hIoi_abs : ∫ u in Set.Ioi η, |u| * Real.exp (-c * u ^ 2) =
      (1 / (2 * c)) * Real.exp (-c * η ^ 2) := by
    have heq : ∫ u in Set.Ioi η, |u| * Real.exp (-c * u ^ 2) =
        ∫ u in Set.Ioi η, u * Real.exp (-c * u ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        rw [abs_of_pos (hη.trans (Set.mem_Ioi.mp hu))]
    rw [heq, hIoi]
    dsimp [G]; ring
  have hIio_abs : ∫ u in Set.Iio (-η), |u| * Real.exp (-c * u ^ 2) =
      ∫ u in Set.Ioi η, |u| * Real.exp (-c * u ^ 2) := by
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio,
      ← integral_comp_neg_Ioi η (fun u : ℝ ↦ |u| * Real.exp (-c * u ^ 2))]
    simp only [abs_neg, neg_sq]
  have hrhs : ∫ u in (Set.Icc (-η) η)ᶜ, |u| * Real.exp (-c * u ^ 2) =
      (1 / c) * Real.exp (-c * η ^ 2) := by
    rw [hcompl_eq, setIntegral_union hdisj measurableSet_Ioi
      hint_u.integrableOn hint_u.integrableOn, hIio_abs, hIoi_abs]
    ring
  rw [hrhs] at hle_dom
  exact hle_dom.trans_eq (by field_simp [hc.ne', hη.ne'])

private lemma mul_gaussian_fourier_integral {h : ℝ} (n : ℕ) {σ2 : ℝ}
    (hn : 2 ≤ n) (hσ : 0 < σ2) (a' : ℝ) :
    ((h / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ u : ℝ, Complex.exp (-Complex.I * (n : ℂ) * (a' : ℂ) * (u : ℂ)) *
          Complex.exp (-(((n : ℝ) * σ2 * u ^ 2 / 2 : ℝ) : ℂ)) =
      ((h / Real.sqrt (2 * Real.pi * (n : ℝ) * σ2) *
        Real.exp (-(n : ℝ) * a' ^ 2 / (2 * σ2)) : ℝ) : ℂ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let b : ℝ := (n : ℝ) * σ2 / 2
  have hb : 0 < b := by positivity
  have hrew : (fun u : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (a' : ℂ) * (u : ℂ)) *
      Complex.exp (-(((n : ℝ) * σ2 * u ^ 2 / 2 : ℝ) : ℂ))) = fun u : ℝ ↦
      Complex.exp (Complex.I * ((-(n : ℝ) * a' : ℝ) : ℂ) * (u : ℂ)) *
        Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2) := by
    ext u; dsimp [b]; congr 1 <;> (congr 1; push_cast; ring)
  rw [hrew, fourierIntegral_gaussian (by rw [Complex.ofReal_re]; exact hb)
    ((-(n : ℝ) * a' : ℝ) : ℂ)]
  have hcpow : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi / ((n : ℝ) * σ2)) : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / (b : ℂ) = ((2 * Real.pi / ((n : ℝ) * σ2) : ℝ) : ℂ) := by
      dsimp [b]; push_cast; field_simp [hn_pos.ne', hσ.ne']
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  have hexp : Complex.exp (-((-(n : ℝ) * a' : ℝ) : ℂ) ^ 2 / (4 * (b : ℂ))) =
      ((Real.exp (-(n : ℝ) * a' ^ 2 / (2 * σ2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; dsimp [b]
    push_cast; field_simp [hn_pos.ne', hσ.ne']; ring
  rw [hcpow, hexp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hnσ_pos : 0 < Real.sqrt ((n : ℝ) * σ2) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    show 2 * Real.pi * (n : ℝ) * σ2 = (2 * Real.pi) * ((n : ℝ) * σ2) by ring,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have h2pi_sq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  field_simp [Real.pi_ne_zero, h2pi_pos.ne', hnσ_pos.ne']
  rw [show Real.sqrt (2 * Real.pi) ^ 2 = Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)
    from sq _, h2pi_sq]
  ring

private lemma norm_tiltedCenteredCF_pow_sub_gaussian_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hSG : CondSG μ) {t : ℝ} (ht1 : laplaceDefectA μ t ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    {C₀ η : ℝ} (hC₀ : C₀ = 2 * Real.exp (3 / 2 + Real.sqrt 2)) (hC₀_pos : 0 < C₀)
    (hη_le1 : η ≤ 1) (hη_sq_le : (2 * C₀ + 4) * η ^ 2 ≤ 1) (hC₀_η : C₀ * η ≤ 1 / 8)
    (hσ2_ge : 1 / 2 ≤ iteratedDeriv 2 (cgf id μ) t)
    (hσ2_le : iteratedDeriv 2 (cgf id μ) t ≤ 2 * C₀ + 4)
    {u : ℝ} (hu : u ∈ Set.Icc (-η) η) :
    ‖tiltedCenteredCF μ t u ^ n -
        Complex.exp (-(((n : ℝ) * iteratedDeriv 2 (cgf id μ) t * u ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      ((C₀ + (2 * C₀ + 4) ^ 2 / 8) * (n : ℝ)) *
        (|u| ^ 3 * Real.exp (-((n : ℝ) / 16) * u ^ 2)) := by
  let σ2 : ℝ := iteratedDeriv 2 (cgf id μ) t
  have hσ2_pos : 0 < σ2 := by dsimp [σ2]; linarith
  let C₁ : ℝ := C₀ + (2 * C₀ + 4) ^ 2 / 8
  have hu_abs : |u| ≤ η := abs_le.mpr hu
  have hu_le1 : |u| ≤ 1 := hu_abs.trans hη_le1
  let z : ℂ := tiltedCenteredCF μ t u
  let w : ℂ := Complex.exp (-((σ2 * u ^ 2 / 2 : ℝ) : ℂ))
  have hw_pow : w ^ n = Complex.exp (-(((n : ℝ) * σ2 * u ^ 2 / 2 : ℝ) : ℂ)) := by
    dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hzw : ‖z - w‖ ≤ C₁ * |u| ^ 3 := by
    have hg := norm_tilted_charFun_sub_gaussian_le hSG ht1 u
    rw [← hC₀] at hg
    change ‖z - w‖ ≤ C₀ * |u| ^ 3 + σ2 ^ 2 * u ^ 4 / 8 at hg
    have hu4 : u ^ 4 ≤ |u| ^ 3 := by
      rw [show u ^ 4 = |u| ^ 3 * |u| by
        rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← sq_abs u]; ring]
      exact mul_le_of_le_one_right (by positivity) hu_le1
    have hprod : σ2 ^ 2 * u ^ 4 ≤ (2 * C₀ + 4) ^ 2 * |u| ^ 3 :=
      mul_le_mul (pow_le_pow_left₀ hσ2_pos.le hσ2_le 2) hu4 (by positivity) (by positivity)
    dsimp [C₁]; linarith
  have hz_le : ‖z‖ ≤ Real.exp (-u ^ 2 / 8) := by
    have hq := norm_tilted_charFun_sub_quad_le hSG ht1 u
    rw [← hC₀] at hq
    change ‖z - (1 - ((σ2 * u ^ 2 / 2 : ℝ) : ℂ))‖ ≤ C₀ * |u| ^ 3 at hq
    have h1_nn : 0 ≤ 1 - σ2 * u ^ 2 / 2 := by
      have hu2 : u ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
      linarith [mul_le_mul hσ2_le hu2 (sq_nonneg u) (by positivity)]
    have hnorm1 : ‖(1 - ((σ2 * u ^ 2 / 2 : ℝ) : ℂ))‖ = 1 - σ2 * u ^ 2 / 2 := by
      rw [show (1 : ℂ) - ((σ2 * u ^ 2 / 2 : ℝ) : ℂ) =
        ((1 - σ2 * u ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg h1_nn]
    have htri : ‖z‖ ≤ 1 - σ2 * u ^ 2 / 2 + C₀ * |u| ^ 3 := by
      have h := norm_add_le (z - (1 - ((σ2 * u ^ 2 / 2 : ℝ) : ℂ)))
        (1 - ((σ2 * u ^ 2 / 2 : ℝ) : ℂ))
      rw [sub_add_cancel, hnorm1] at h; linarith
    have hu3 : C₀ * |u| ^ 3 ≤ u ^ 2 / 8 := by
      rw [show |u| ^ 3 = |u| * u ^ 2 by rw [pow_succ', sq_abs]]
      calc C₀ * (|u| * u ^ 2) = (C₀ * |u|) * u ^ 2 := by ring
        _ ≤ (C₀ * η) * u ^ 2 := by gcongr
        _ ≤ (1 / 8) * u ^ 2 := by gcongr
        _ = u ^ 2 / 8 := by ring
    have hσu : u ^ 2 / 4 ≤ σ2 * u ^ 2 / 2 := by
      linarith [mul_le_mul_of_nonneg_right hσ2_ge (sq_nonneg u)]
    exact (by linarith : ‖z‖ ≤ 1 - u ^ 2 / 8).trans
      (by linarith [Real.add_one_le_exp (-u ^ 2 / 8)])
  have hw_le : ‖w‖ ≤ Real.exp (-u ^ 2 / 8) := by
    dsimp [w]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr
      (by dsimp [σ2]; linarith [mul_le_mul_of_nonneg_right hσ2_ge (sq_nonneg u), sq_nonneg u])
  change ‖z ^ n - _‖ ≤ (C₁ * (n : ℝ)) * _
  rw [← hw_pow, ← geom_sum₂_mul z w n, norm_mul, mul_comm ‖_‖ ‖z - w‖]
  have hsum_le : ‖∑ j ∈ Finset.range n, z ^ j * w ^ (n - 1 - j)‖ ≤
      (n : ℝ) * Real.exp (-((n : ℝ) / 16) * u ^ 2) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ Real.exp (-((n : ℝ) / 16) * u ^ 2)) fun j hj ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖z‖ ^ j * ‖w‖ ^ (n - 1 - j)
        ≤ (Real.exp (-u ^ 2 / 8)) ^ j * (Real.exp (-u ^ 2 / 8)) ^ (n - 1 - j) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz_le j)
            (pow_le_pow_left₀ (norm_nonneg _) hw_le _) (by positivity) (by positivity)
      _ = Real.exp (-((n - 1 : ℕ) : ℝ) * u ^ 2 / 8) := by
          rw [← pow_add, show j + (n - 1 - j) = n - 1 by omega, ← Real.exp_nat_mul]
          congr 1; ring
      _ ≤ Real.exp (-((n : ℝ) / 16) * u ^ 2) := by
          have hn1 : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          exact Real.exp_le_exp.mpr
            (by linarith [mul_le_mul_of_nonneg_right hn1 (sq_nonneg u), sq_nonneg u])
  exact (mul_le_mul hzw hsum_le (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Uniform $O(1/n)$ Gaussian saddle-point approximation of `tiltedFourierIntegralI` on
`{t | A(t) ≤ δ}` (`prop:uniform-integral-estimate`, `eq:uniform-integral-estimate`). -/
theorem exists_norm_tiltedFourierIntegralI_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℝ} (hh : 0 < h) (hSG : CondSG μ) (hC : CondC μ) (hUS : CondUS μ h) :
    ∃ δ > 0, ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, laplaceDefectA μ t ≤ δ →
      1 / 2 ≤ iteratedDeriv 2 (cgf id μ) t ∧
        ‖tiltedFourierIntegralI μ h n t -
          ((h / Real.sqrt (2 * Real.pi * (n : ℝ) * iteratedDeriv 2 (cgf id μ) t) *
            Real.exp (-(n : ℝ) * (deriv (laplaceDefectA μ) t) ^ 2 /
              (2 * iteratedDeriv 2 (cgf id μ) t)) : ℝ) : ℂ)‖ ≤ C / (n : ℝ) := by
  let C₀ : ℝ := 2 * Real.exp (3 / 2 + Real.sqrt 2)
  have hC₀_pos : 0 < C₀ := by positivity
  let η : ℝ := min (min (1 / 2) (Real.pi / (2 * h))) (min (1 / (2 * C₀ + 4)) (1 / (8 * C₀)))
  have hη_pos : 0 < η := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hη_le_half : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le1 : η ≤ 1 := hη_le_half.trans (by norm_num)
  have hη_lt_pih : η < Real.pi / h := by
    have h1 : η ≤ Real.pi / (2 * h) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : Real.pi / (2 * h) < Real.pi / h := by
      rw [show Real.pi / (2 * h) = (Real.pi / h) / 2 by ring]
      exact half_lt_self (by positivity)
    exact h1.trans_lt h2
  have hη_sq_le : (2 * C₀ + 4) * η ^ 2 ≤ 1 := by
    have h1 : η ≤ 1 / (2 * C₀ + 4) := (min_le_right _ _).trans (min_le_left _ _)
    have hsq : η ^ 2 ≤ η := by nlinarith
    calc (2 * C₀ + 4) * η ^ 2 ≤ (2 * C₀ + 4) * (1 / (2 * C₀ + 4)) :=
          mul_le_mul_of_nonneg_left (hsq.trans h1) (by positivity)
      _ = 1 := by field_simp [show (2 * C₀ + 4 : ℝ) ≠ 0 by positivity]
  have hC₀_η : C₀ * η ≤ 1 / 8 := by
    have h1 : η ≤ 1 / (8 * C₀) := (min_le_right _ _).trans (min_le_right _ _)
    calc C₀ * η ≤ C₀ * (1 / (8 * C₀)) := mul_le_mul_of_nonneg_left h1 hC₀_pos.le
      _ = 1 / 8 := by field_simp [hC₀_pos.ne']
  obtain ⟨δ₀, hδ₀_pos, hδ₀_C⟩ := (condC_iff μ).mp hC (1 / 2) (by norm_num)
  obtain ⟨δ_us, hδ_us_pos, ρ, ⟨hρ_pos, hρ_lt1⟩, hUS_bd⟩ :=
    (condUS_def μ h ▸ hUS) η ⟨hη_pos, hη_lt_pih⟩
  let δ : ℝ := min (min δ₀ 1) δ_us
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos zero_lt_one) hδ_us_pos
  let C₁ : ℝ := C₀ + (2 * C₀ + 4) ^ 2 / 8
  have hC₁_pos : 0 < C₁ := by positivity
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt1
  let C_out : ℝ := 128 * C₁ * h / Real.pi + (-Real.log ρ)⁻¹ + 2 * h / (Real.pi * η)
  have hCout_pos : 0 < C_out := add_pos (add_pos (by positivity)
    (inv_pos.mpr (neg_pos.mpr hlogρ_neg))) (by positivity)
  refine ⟨δ, hδ_pos, C_out, hCout_pos, fun n hn t htδ ↦ ?_⟩
  have ht1 : laplaceDefectA μ t ≤ 1 :=
    htδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht_δ₀ : laplaceDefectA μ t ≤ δ₀ :=
    htδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht_us : laplaceDefectA μ t ≤ δ_us := htδ.trans (min_le_right _ _)
  let σ2 : ℝ := iteratedDeriv 2 (cgf id μ) t
  have hσ2_ge : 1 / 2 ≤ σ2 := by
    have hA2 := hδ₀_C t ht_δ₀
    rw [iteratedDeriv_two_laplaceDefectA hSG.integrable_exp t] at hA2
    dsimp [σ2]; linarith
  refine ⟨hσ2_ge, ?_⟩
  have hσ2_pos : 0 < σ2 := by linarith
  have hσ2_le : σ2 ≤ 2 * C₀ + 4 := by
    have hquad1 : ‖tiltedCenteredCF μ t 1 - (1 - ((σ2 / 2 : ℝ) : ℂ))‖ ≤ C₀ := by
      simpa [tiltedCenteredCF, C₀, σ2] using norm_tilted_charFun_sub_quad_le hSG ht1 1
    have hnorm_psi1 : ‖tiltedCenteredCF μ t 1‖ ≤ 1 := by
      rw [norm_tiltedCenteredCF]; exact norm_complexMGF_div_mgf_le_one μ t 1
    have htri : ‖((σ2 / 2 : ℝ) : ℂ)‖ ≤
        ‖1 - tiltedCenteredCF μ t 1‖ +
          ‖tiltedCenteredCF μ t 1 - (1 - ((σ2 / 2 : ℝ) : ℂ))‖ := by
      simpa only [sub_add_sub_cancel, sub_sub_cancel] using
        norm_add_le (1 - tiltedCenteredCF μ t 1)
          (tiltedCenteredCF μ t 1 - (1 - ((σ2 / 2 : ℝ) : ℂ)))
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ σ2 / 2)] at htri
    have h1m : ‖(1 : ℂ) - tiltedCenteredCF μ t 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by norm_num; linarith)
    linarith
  let a' : ℝ := deriv (laplaceDefectA μ) t
  have hexp_na : ∀ u : ℝ, ‖Complex.exp (-Complex.I * (n : ℂ) * (a' : ℂ) * (u : ℂ))‖ = 1 :=
    fun u ↦ by
      rw [show -Complex.I * (n : ℂ) * (a' : ℂ) * (u : ℂ) =
        ((-(n : ℝ) * a' * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
  let g₁ : ℝ → ℂ := fun u ↦
    Complex.exp (-Complex.I * (n : ℂ) * (a' : ℂ) * (u : ℂ)) * (tiltedCenteredCF μ t u) ^ n
  let g₂ : ℝ → ℂ := fun u ↦
    Complex.exp (-Complex.I * (n : ℂ) * (a' : ℂ) * (u : ℂ)) *
      Complex.exp (-(((n : ℝ) * σ2 * u ^ 2 / 2 : ℝ) : ℂ))
  have hI_eq : tiltedFourierIntegralI μ h n t =
      ((h / (2 * Real.pi) : ℝ) : ℂ) * ∫ u in (-Real.pi / h)..(Real.pi / h), g₁ u := by
    rw [tiltedFourierIntegralI_def]; congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [g₁, tiltedCenteredCF, a']
    rw [deriv_laplaceDefectA hSG.integrable_exp t, mul_pow, ← mul_assoc,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hg₁_cont : Continuous g₁ := by
    have hdiff := differentiable_complexMGF_id hSG.integrable_exp
    have hmc : Continuous fun u : ℝ ↦ complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I) :=
      hdiff.continuous.comp (by fun_prop)
    dsimp [g₁, tiltedCenteredCF]
    exact (by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (-Complex.I * (n : ℂ) * (a' : ℂ) * (u : ℂ))).mul
      (((by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp (-Complex.I * (u : ℂ) * ((deriv (cgf id μ) t : ℝ) : ℂ))).mul
        (hmc.div_const _)).pow n)
  have hg₂_int : Integrable g₂ := by
    refine (integrable_exp_neg_mul_sq (by positivity : 0 < (n : ℝ) * σ2 / 2)).mono
      (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    dsimp [g₂]
    rw [norm_mul, hexp_na u, one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.norm_real]
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact le_of_eq (by congr 1; ring)
  have hsplit_g₁ : ∫ u in (-Real.pi / h)..(Real.pi / h), g₁ u =
      (∫ u in (-Real.pi / h)..(-η), g₁ u) + (∫ u in (-η)..η, g₁ u) +
        (∫ u in η..(Real.pi / h), g₁ u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hg₁_cont.intervalIntegrable (-Real.pi / h) (-η))
      (hg₁_cont.intervalIntegrable (-η) η),
      intervalIntegral.integral_add_adjacent_intervals
      (hg₁_cont.intervalIntegrable (-Real.pi / h) η)
      (hg₁_cont.intervalIntegrable η (Real.pi / h))]
  have hsplit_g₂ : ∫ u : ℝ, g₂ u =
      (∫ u in (-η)..η, g₂ u) + ∫ u in (Set.Icc (-η) η)ᶜ, g₂ u := by
    rw [← MeasureTheory.integral_add_compl measurableSet_Icc hg₂_int,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -η ≤ η)]
  have hdiff_decomp : tiltedFourierIntegralI μ h n t -
      ((h / Real.sqrt (2 * Real.pi * (n : ℝ) * σ2) *
        Real.exp (-(n : ℝ) * a' ^ 2 / (2 * σ2)) : ℝ) : ℂ) =
      ((h / (2 * Real.pi) : ℝ) : ℂ) *
        ((∫ u in (-η)..η, (g₁ u - g₂ u)) + (∫ u in (-Real.pi / h)..(-η), g₁ u) +
          (∫ u in η..(Real.pi / h), g₁ u) - ∫ u in (Set.Icc (-η) η)ᶜ, g₂ u) := by
    rw [hI_eq, ← mul_gaussian_fourier_integral n hn hσ2_pos a', ← mul_sub, hsplit_g₁, hsplit_g₂,
      intervalIntegral.integral_sub (hg₁_cont.intervalIntegrable (-η) η)
        hg₂_int.intervalIntegrable]
    ring
  -- (1) Estimate on |u| ≤ η
  have hterm1 : ‖∫ u in (-η)..η, (g₁ u - g₂ u)‖ ≤ 256 * C₁ / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpt : ∀ u ∈ Set.Icc (-η) η, ‖g₁ u - g₂ u‖ ≤
        (C₁ * (n : ℝ)) * (|u| ^ 3 * Real.exp (-((n : ℝ) / 16) * u ^ 2)) := by
      intro u hu
      dsimp only [g₁, g₂]
      rw [← mul_sub, norm_mul, hexp_na u, one_mul]
      exact norm_tiltedCenteredCF_pow_sub_gaussian_le hSG ht1 hn rfl hC₀_pos hη_le1 hη_sq_le
        hC₀_η hσ2_ge hσ2_le hu
    have hint_norm : ‖∫ u in (-η)..η, (g₁ u - g₂ u)‖ ≤
        ∫ u in (-η)..η, (C₁ * (n : ℝ)) * (|u| ^ 3 * Real.exp (-((n : ℝ) / 16) * u ^ 2)) :=
      (intervalIntegral.norm_integral_le_integral_norm (by linarith : -η ≤ η)).trans <|
        intervalIntegral.integral_mono_on (by linarith)
          ((hg₁_cont.intervalIntegrable (-η) η).sub hg₂_int.intervalIntegrable).norm
          ((by fun_prop : Continuous _).intervalIntegrable (-η) η) hpt
    rw [intervalIntegral.integral_const_mul] at hint_norm
    exact hint_norm.trans <| (mul_le_mul_of_nonneg_left
      (intervalIntegral_abs_cube_mul_exp_le (by positivity) hη_pos) (by positivity)).trans_eq
      (by field_simp [hn_pos.ne']; ring)
  -- (2) Estimate on η < |u| ≤ π/h
  have hneg_pih : -Real.pi / h = -(Real.pi / h) := by ring
  have hterm2L : ‖∫ u in (-Real.pi / h)..(-η), g₁ u‖ ≤ (Real.pi / h) * ρ ^ n := by
    have hbd : ‖∫ u in (-Real.pi / h)..(-η), g₁ u‖ ≤ ρ ^ n * |-η - (-Real.pi / h)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
      rw [Set.uIoc_of_le (by linarith [hneg_pih] : -Real.pi / h ≤ -η)] at hu
      dsimp [g₁]
      rw [norm_mul, hexp_na u, one_mul, norm_pow, norm_tiltedCenteredCF]
      refine pow_le_pow_left₀ (div_nonneg (norm_nonneg _) mgf_nonneg) ?_ n
      exact hUS_bd t ht_us u (by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.2])
        (by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.1, hneg_pih])
    refine hbd.trans ?_
    rw [abs_of_pos (by linarith [hneg_pih] : 0 < -η - (-Real.pi / h)), mul_comm (ρ ^ n)]
    exact mul_le_mul_of_nonneg_right (by linarith [hneg_pih]) (pow_nonneg hρ_pos.le n)
  have hterm2R : ‖∫ u in η..(Real.pi / h), g₁ u‖ ≤ (Real.pi / h) * ρ ^ n := by
    have hbd : ‖∫ u in η..(Real.pi / h), g₁ u‖ ≤ ρ ^ n * |Real.pi / h - η| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
      rw [Set.uIoc_of_le hη_lt_pih.le] at hu
      dsimp [g₁]
      rw [norm_mul, hexp_na u, one_mul, norm_pow, norm_tiltedCenteredCF]
      refine pow_le_pow_left₀ (div_nonneg (norm_nonneg _) mgf_nonneg) ?_ n
      exact hUS_bd t ht_us u (by rw [abs_of_pos (hη_pos.trans hu.1)]; exact hu.1.le)
        (by rw [abs_of_pos (hη_pos.trans hu.1)]; exact hu.2)
    refine hbd.trans ?_
    rw [abs_of_pos (by linarith : 0 < Real.pi / h - η), mul_comm (ρ ^ n)]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hρ_pos.le n)
  -- (3) Estimate on |u| > η
  have hterm3 : ‖∫ u in (Set.Icc (-η) η)ᶜ, g₂ u‖ ≤ 4 / (η * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1 : ‖∫ u in (Set.Icc (-η) η)ᶜ, g₂ u‖ ≤
        ∫ u in (Set.Icc (-η) η)ᶜ, Real.exp (-((n : ℝ) / 4) * u ^ 2) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on hg₂_int.norm.integrableOn
        (integrable_exp_neg_mul_sq (by positivity)).integrableOn
        measurableSet_Icc.compl fun u _ ↦ ?_
      dsimp [g₂]
      rw [norm_mul, hexp_na u, one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hσ2_ge (mul_nonneg hn_pos.le (sq_nonneg u))
      linarith
    refine h1.trans ?_
    refine (setIntegral_compl_Icc_exp_neg_mul_sq_le (by positivity) hη_pos).trans ?_
    have hexp_le1 : Real.exp (-((n : ℝ) / 4) * η ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    calc (1 / ((n : ℝ) / 4 * η)) * Real.exp (-((n : ℝ) / 4) * η ^ 2)
        ≤ (1 / ((n : ℝ) / 4 * η)) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
      _ = 4 / (η * (n : ℝ)) := by field_simp [hn_pos.ne', hη_pos.ne']
  -- Combine all 3 estimates
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hρ_pow_le : ρ ^ n ≤ (-Real.log ρ)⁻¹ / (n : ℝ) := by
    let cρ : ℝ := -Real.log ρ
    have hcρ_pos : 0 < cρ := neg_pos.mpr hlogρ_neg
    have hρ_eq : ρ ^ n = (Real.exp (cρ * (n : ℝ)))⁻¹ := by
      rw [← Real.exp_log hρ_pos, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 2; dsimp [cρ]; ring
    rw [hρ_eq, show cρ⁻¹ / (n : ℝ) = (cρ * (n : ℝ))⁻¹ by
      rw [div_eq_mul_inv, mul_inv]]
    exact inv_anti₀ (by positivity)
      (by linarith [Real.add_one_le_exp (cρ * (n : ℝ))])
  rw [hdiff_decomp, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ h / (2 * Real.pi))]
  have hsum_norm : ‖(∫ u in (-η)..η, (g₁ u - g₂ u)) + (∫ u in (-Real.pi / h)..(-η), g₁ u) +
      (∫ u in η..(Real.pi / h), g₁ u) - ∫ u in (Set.Icc (-η) η)ᶜ, g₂ u‖ ≤
      256 * C₁ / (n : ℝ) + (2 * Real.pi / h) * ρ ^ n + 4 / (η * (n : ℝ)) := by
    have htri1 := norm_sub_le
      ((∫ u in (-η)..η, (g₁ u - g₂ u)) + (∫ u in (-Real.pi / h)..(-η), g₁ u) +
        (∫ u in η..(Real.pi / h), g₁ u))
      (∫ u in (Set.Icc (-η) η)ᶜ, g₂ u)
    have htri2 := norm_add_le
      ((∫ u in (-η)..η, (g₁ u - g₂ u)) + (∫ u in (-Real.pi / h)..(-η), g₁ u))
      (∫ u in η..(Real.pi / h), g₁ u)
    have htri3 := norm_add_le
      (∫ u in (-η)..η, (g₁ u - g₂ u))
      (∫ u in (-Real.pi / h)..(-η), g₁ u)
    have h2pih : (2 * Real.pi / h) * ρ ^ n =
        (Real.pi / h) * ρ ^ n + (Real.pi / h) * ρ ^ n := by ring
    linarith
  calc h / (2 * Real.pi) *
        ‖(∫ u in (-η)..η, (g₁ u - g₂ u)) + (∫ u in (-Real.pi / h)..(-η), g₁ u) +
          (∫ u in η..(Real.pi / h), g₁ u) - ∫ u in (Set.Icc (-η) η)ᶜ, g₂ u‖
      ≤ h / (2 * Real.pi) *
          (256 * C₁ / (n : ℝ) + (2 * Real.pi / h) * ρ ^ n + 4 / (η * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = (128 * C₁ * h / Real.pi) / (n : ℝ) + ρ ^ n +
          (2 * h / (Real.pi * η)) / (n : ℝ) := by
        have hpih : h / (2 * Real.pi) * (2 * Real.pi / h) = 1 := by
          field_simp [hh.ne', Real.pi_ne_zero]
        generalize C₁ = c₁, η = e
        calc h / (2 * Real.pi) *
              (256 * c₁ / (n : ℝ) + (2 * Real.pi / h) * ρ ^ n + 4 / (e * (n : ℝ)))
            = (h / (2 * Real.pi)) * (256 * c₁ / (n : ℝ)) +
                (h / (2 * Real.pi) * (2 * Real.pi / h)) * ρ ^ n +
                (h / (2 * Real.pi)) * (4 / (e * (n : ℝ))) := by ring
          _ = (128 * c₁ * h / Real.pi) / (n : ℝ) + ρ ^ n +
                (2 * h / (Real.pi * e)) / (n : ℝ) := by
              rw [hpih, one_mul]; simp only [div_eq_mul_inv, mul_inv]; ring
    _ ≤ (128 * C₁ * h / Real.pi) / (n : ℝ) + (-Real.log ρ)⁻¹ / (n : ℝ) +
          (2 * h / (Real.pi * η)) / (n : ℝ) := by gcongr
    _ = C_out / (n : ℝ) := by dsimp [C_out]; generalize C₁ = c₁, η = e, (-Real.log ρ)⁻¹ = r; ring

/-- Uniform $O(1/n)$ saddle-point estimate for `I_n(t)` and uniform $O(1/\sqrt{n})$ estimate for
`p_{n,k} / q_{n,k}` on `{A ≤ δ}` under `(SG)`, `(C)`, and `(US)`
(`prop:uniform-integral-estimate`, `eq:uniform-integral-estimate`, `eq:uniform-lattice-ratio`). -/
theorem prop_uniform_integral_estimate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hlat : IsLatticeLaw μ a h)
    (hSG : CondSG μ) (hC : CondC μ) (hUS : CondUS μ h) :
    ∃ δ > 0, ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      (∀ t : ℝ, laplaceDefectA μ t ≤ δ →
        1 / 2 ≤ iteratedDeriv 2 (cgf id μ) t ∧
          ‖tiltedFourierIntegralI μ h n t -
            ((h / Real.sqrt (2 * Real.pi * (n : ℝ) * iteratedDeriv 2 (cgf id μ) t) *
              Real.exp (-(n : ℝ) * (deriv (laplaceDefectA μ) t) ^ 2 /
                (2 * iteratedDeriv 2 (cgf id μ) t)) : ℝ) : ℂ)‖ ≤ C / (n : ℝ)) ∧
      (∀ k : ℤ, laplaceDefectA μ (latticePoint a h n k / Real.sqrt n) ≤ δ →
        |sumMass P X a h n k / quantizedGaussianWeight a h n k -
          Real.exp (-(n : ℝ) * laplaceDefectA μ (latticePoint a h n k / Real.sqrt n) -
            (n : ℝ) * (deriv (laplaceDefectA μ) (latticePoint a h n k / Real.sqrt n)) ^ 2 /
              (2 * iteratedDeriv 2 (cgf id μ) (latticePoint a h n k / Real.sqrt n))) /
            Real.sqrt (iteratedDeriv 2 (cgf id μ) (latticePoint a h n k / Real.sqrt n))| ≤
          C / Real.sqrt n) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ :=
    h_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hX 0)).mpr inferInstance
  have hh : 0 < h := hlat.pos_span
  obtain ⟨δ, hδ_pos, C₁, hC₁_pos, hI_est⟩ :=
    exists_norm_tiltedFourierIntegralI_sub_le hh hSG hC hUS
  let C : ℝ := max C₁ (Real.sqrt (2 * Real.pi) * C₁ / h)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨δ, hδ_pos, C, hC_pos, fun n hn ↦ ⟨fun t ht ↦ ?_, fun k hk ↦ ?_⟩⟩
  · obtain ⟨hσ, hbd⟩ := hI_est n hn t ht
    refine ⟨hσ, hbd.trans ?_⟩
    exact div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)
  · let t : ℝ := latticePoint a h n k / Real.sqrt n
    obtain ⟨hσ, hbd⟩ := hI_est n hn t hk
    have hσ_pos : 0 < iteratedDeriv 2 (cgf id μ) t := by linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have h2pin_pos : 0 < Real.sqrt (2 * Real.pi * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hσ_sqrt_pos : 0 < Real.sqrt (iteratedDeriv 2 (cgf id μ) t) :=
      Real.sqrt_pos.mpr hσ_pos
    have hre_bd : |(tiltedFourierIntegralI μ h n t).re -
        (h / Real.sqrt (2 * Real.pi * (n : ℝ) * iteratedDeriv 2 (cgf id μ) t) *
          Real.exp (-(n : ℝ) * (deriv (laplaceDefectA μ) t) ^ 2 /
            (2 * iteratedDeriv 2 (cgf id μ) t)))| ≤ C₁ / (n : ℝ) := by
      have hre := Complex.abs_re_le_norm (tiltedFourierIntegralI μ h n t -
        ((h / Real.sqrt (2 * Real.pi * (n : ℝ) * iteratedDeriv 2 (cgf id μ) t) *
          Real.exp (-(n : ℝ) * (deriv (laplaceDefectA μ) t) ^ 2 /
            (2 * iteratedDeriv 2 (cgf id μ) t)) : ℝ) : ℂ))
      simpa only [Complex.sub_re, Complex.ofReal_re] using hre.trans hbd
    have hpq := (lem_pq_ratio_re h_indep hX h_law hlat hSG (by omega : 1 ≤ n) k).1
    have hmain_alg : (Real.sqrt (2 * Real.pi * (n : ℝ)) / h) *
        Real.exp (-(n : ℝ) * laplaceDefectA μ t) *
        (h / Real.sqrt (2 * Real.pi * (n : ℝ) * iteratedDeriv 2 (cgf id μ) t) *
          Real.exp (-(n : ℝ) * (deriv (laplaceDefectA μ) t) ^ 2 /
            (2 * iteratedDeriv 2 (cgf id μ) t))) =
        Real.exp (-(n : ℝ) * laplaceDefectA μ t -
          (n : ℝ) * (deriv (laplaceDefectA μ) t) ^ 2 /
            (2 * iteratedDeriv 2 (cgf id μ) t)) /
          Real.sqrt (iteratedDeriv 2 (cgf id μ) t) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * (n : ℝ))]
      have hexp_mul : Real.exp (-(n : ℝ) * laplaceDefectA μ t) *
          Real.exp (-(n : ℝ) * (deriv (laplaceDefectA μ) t) ^ 2 /
            (2 * iteratedDeriv 2 (cgf id μ) t)) =
          Real.exp (-(n : ℝ) * laplaceDefectA μ t -
            (n : ℝ) * (deriv (laplaceDefectA μ) t) ^ 2 /
              (2 * iteratedDeriv 2 (cgf id μ) t)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (Real.sqrt (2 * Real.pi * (n : ℝ)) / h) *
            Real.exp (-(n : ℝ) * laplaceDefectA μ t) *
            (h / (Real.sqrt (2 * Real.pi * (n : ℝ)) *
              Real.sqrt (iteratedDeriv 2 (cgf id μ) t)) *
              Real.exp (-(n : ℝ) * (deriv (laplaceDefectA μ) t) ^ 2 /
                (2 * iteratedDeriv 2 (cgf id μ) t)))
          = ((Real.sqrt (2 * Real.pi * (n : ℝ)) / h) *
              (h / (Real.sqrt (2 * Real.pi * (n : ℝ)) *
                Real.sqrt (iteratedDeriv 2 (cgf id μ) t)))) *
            (Real.exp (-(n : ℝ) * laplaceDefectA μ t) *
              Real.exp (-(n : ℝ) * (deriv (laplaceDefectA μ) t) ^ 2 /
                (2 * iteratedDeriv 2 (cgf id μ) t))) := by ring
        _ = (1 / Real.sqrt (iteratedDeriv 2 (cgf id μ) t)) *
            Real.exp (-(n : ℝ) * laplaceDefectA μ t -
              (n : ℝ) * (deriv (laplaceDefectA μ) t) ^ 2 /
                (2 * iteratedDeriv 2 (cgf id μ) t)) := by
            rw [hexp_mul]; congr 1
            field_simp [hh.ne', h2pin_pos.ne', hσ_sqrt_pos.ne']
        _ = _ := by ring
    change |sumMass P X a h n k / quantizedGaussianWeight a h n k -
        Real.exp (-(n : ℝ) * laplaceDefectA μ t -
          (n : ℝ) * (deriv (laplaceDefectA μ) t) ^ 2 /
            (2 * iteratedDeriv 2 (cgf id μ) t)) /
          Real.sqrt (iteratedDeriv 2 (cgf id μ) t)| ≤ C / Real.sqrt n
    rw [hpq, ← hmain_alg, ← mul_sub, abs_mul,
      abs_of_pos (mul_pos (div_pos h2pin_pos hh) (Real.exp_pos _))]
    have hexp_le1 : Real.exp (-(n : ℝ) * laplaceDefectA μ t) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      nlinarith [laplaceDefectA_nonneg hSG t]
    calc (Real.sqrt (2 * Real.pi * (n : ℝ)) / h) *
          Real.exp (-(n : ℝ) * laplaceDefectA μ t) *
          |(tiltedFourierIntegralI μ h n t).re -
            (h / Real.sqrt (2 * Real.pi * (n : ℝ) * iteratedDeriv 2 (cgf id μ) t) *
              Real.exp (-(n : ℝ) * (deriv (laplaceDefectA μ) t) ^ 2 /
                (2 * iteratedDeriv 2 (cgf id μ) t)))|
        ≤ (Real.sqrt (2 * Real.pi * (n : ℝ)) / h) * 1 * (C₁ / (n : ℝ)) := by
          gcongr
      _ = (Real.sqrt (2 * Real.pi) * C₁ / h) / Real.sqrt n := by
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
          have hsqn_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          field_simp [hh.ne', hn_pos.ne', hsqn_pos.ne']
          rw [show Real.sqrt n ^ 2 = Real.sqrt n * Real.sqrt n from sq _, hsqn_sq]
      _ ≤ C / Real.sqrt n :=
          div_le_div_of_nonneg_right (le_max_right _ _) hsqn_pos.le

/-! ### 3. Modulated Gaussian Sums and Supremum Ratio Lower Bound (Section 11, `lem:test`) -/

/-- Modulated shifted Gaussian lattice sum
`G_n(t, u) = δ_n * ∑' k : ℤ, φ(x_{n,k} - √n * t) * exp(I * √n * u * x_{n,k})`
(`eq:necessity-gaussian-sum`). -/
def modulatedGaussianSumG (a h : ℝ) (n : ℕ) (t u : ℝ) : ℂ :=
  (latticeSpanN h n : ℂ) * ∑' k : ℤ,
    (stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t) : ℂ) *
      Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) * (latticePoint a h n k : ℂ))

/-- Definitional unfolding of `modulatedGaussianSumG`. -/
theorem modulatedGaussianSumG_def (a h : ℝ) (n : ℕ) (t u : ℝ) :
    modulatedGaussianSumG a h n t u =
      (latticeSpanN h n : ℂ) * ∑' k : ℤ,
        (stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t) : ℂ) *
          Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) *
            (latticePoint a h n k : ℂ)) := by
  rfl

private lemma norm_cexp_I_mul_sqrt_mul_latticePoint (a h : ℝ) (n : ℕ) (u : ℝ) (k : ℤ) :
    ‖Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) * (latticePoint a h n k : ℂ))‖ = 1 := by
  rw [show Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) * (latticePoint a h n k : ℂ) =
    ((Real.sqrt n * u * latticePoint a h n k : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma summable_modulatedGaussianSumG_term (a t u : ℝ) {h : ℝ} (hh : 0 < h)
    {n : ℕ} (hn : 1 ≤ n) :
    Summable fun k : ℤ ↦
      (stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t) : ℂ) *
        Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) * (latticePoint a h n k : ℂ)) := by
  have hs := summable_stdGaussianPDF_pow_sub a (Real.sqrt n * t) hh hn (ℓ := 1) le_rfl
  refine Summable.of_norm (hs.congr fun k ↦ ?_)
  rw [pow_one, norm_mul, norm_cexp_I_mul_sqrt_mul_latticePoint a h n u k, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (stdGaussianPDF_nonneg _)]

/-- At `u = 0`, `G_n(t, 0)` is the real shifted Gaussian sum
`δ_n * ∑' k : ℤ, φ(x_{n,k} - √n * t)`. -/
theorem modulatedGaussianSumG_zero_eq_real (a h : ℝ) (n : ℕ) (t : ℝ) :
    modulatedGaussianSumG a h n t 0 =
      ((latticeSpanN h n * ∑' k : ℤ,
        stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t) : ℝ) : ℂ) := by
  rw [modulatedGaussianSumG_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    ← Complex.ofReal_tsum, Complex.ofReal_mul]

/-- Exponentially tilted `q_{n,k}` sum identity
`∑' k, q_{n,k} * exp(t * √n * x_{n,k}) = exp(n * t^2 / 2) * (G_n(t, 0)).re`
(`eq:necessity-gaussian-sum`). -/
theorem tsum_quantizedGaussianWeight_mul_exp_eq (a h : ℝ) (n : ℕ) (t : ℝ) :
    (∑' k : ℤ, quantizedGaussianWeight a h n k *
      Real.exp (t * Real.sqrt n * latticePoint a h n k)) =
      Real.exp ((n : ℝ) * t ^ 2 / 2) * (modulatedGaussianSumG a h n t 0).re := by
  rw [modulatedGaussianSumG_zero_eq_real, Complex.ofReal_re, ← mul_assoc,
    mul_comm (Real.exp _) (latticeSpanN h n), mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [quantizedGaussianWeight_def, stdGaussianPDF_eq, stdGaussianPDF_eq]
  have hexp : Real.exp (-((latticePoint a h n k) ^ 2 / 2)) *
      Real.exp (t * Real.sqrt n * latticePoint a h n k) =
      Real.exp ((n : ℝ) * t ^ 2 / 2) *
        Real.exp (-((latticePoint a h n k - Real.sqrt n * t) ^ 2 / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsqn : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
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
    _ = latticeSpanN h n * (Real.exp ((n : ℝ) * t ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-((latticePoint a h n k - Real.sqrt n * t) ^ 2 / 2)))) := by ring

/-- Strict positivity `0 < (G_n(t, 0)).re` (`eq:G-0-sum`). -/
theorem modulatedGaussianSumG_zero_pos (a t : ℝ) {h : ℝ} (hh : 0 < h)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < (modulatedGaussianSumG a h n t 0).re := by
  rw [modulatedGaussianSumG_zero_eq_real, Complex.ofReal_re]
  have hs : Summable fun k : ℤ ↦ stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t) := by
    simpa only [pow_one] using
      summable_stdGaussianPDF_pow_sub a (Real.sqrt n * t) hh hn (ℓ := 1) le_rfl
  exact mul_pos (latticeSpanN_pos hh hn)
    (Summable.tsum_pos hs (fun k ↦ stdGaussianPDF_nonneg _) 0 (stdGaussianPDF_pos _))

/-- Uniform modulated Gaussian upper bound
`‖G_n(t, u)‖ ≤ exp(-n * u^2 / 2) + (2 / (1 - exp(-n * π^2 / h^2))) * exp(-n * π^2 / (2 * h^2))`
for `|u| ≤ π / h` (`eq:G_n-bound`). -/
theorem norm_modulatedGaussianSumG_le (a t u : ℝ) {h : ℝ} (hh : 0 < h)
    {n : ℕ} (hn : 1 ≤ n) (hu : |u| ≤ Real.pi / h) :
    ‖modulatedGaussianSumG a h n t u‖ ≤
      Real.exp (-(n : ℝ) * u ^ 2 / 2) +
        (2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2))) *
          Real.exp (-(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2)) := by
  let b : ℝ := Real.sqrt n * t
  have hshift : modulatedGaussianSumG a h n t u =
      Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) * (b : ℂ)) *
        ((latticeSpanN h n : ℂ) * ∑' k : ℤ,
          (stdGaussianPDF (latticePoint a h n k - b) : ℂ) *
            Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) *
              ((latticePoint a h n k - b : ℝ) : ℂ))) := by
    rw [modulatedGaussianSumG_def, mul_left_comm (Complex.exp _)]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
    congr 2; push_cast; ring
  have hexp1 : ‖Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) * (b : ℂ))‖ = 1 := by
    rw [show Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) * (b : ℂ) =
      ((Real.sqrt n * u * b : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hshift, norm_mul, hexp1, one_mul]
  have hps := norm_sum_stdGaussianPDF_mul_cexp_sub_le a b u hh hn hu
  simp only [← Complex.ofReal_sub] at hps
  have hn2 : ‖Complex.exp (-(((n : ℝ) * u ^ 2 / 2 : ℝ) : ℂ))‖ =
      Real.exp (-(n : ℝ) * u ^ 2 / 2) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    congr 1; ring
  have htri := norm_add_le
    ((latticeSpanN h n : ℂ) * ∑' k : ℤ,
      (stdGaussianPDF (latticePoint a h n k - b) : ℂ) *
        Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) *
          ((latticePoint a h n k - b : ℝ) : ℂ)) -
      Complex.exp (-(((n : ℝ) * u ^ 2 / 2 : ℝ) : ℂ)))
    (Complex.exp (-(((n : ℝ) * u ^ 2 / 2 : ℝ) : ℂ)))
  rw [sub_add_cancel, hn2] at htri
  linarith

/-- Upper bound `(G_n(t, 0)).re ≤ 1 + (2 / (1 - exp(-n * π^2 / h^2))) * exp(-n * π^2 / (2 * h^2))`
(`eq:G-0-sum`). -/
theorem modulatedGaussianSumG_zero_le (a t : ℝ) {h : ℝ} (hh : 0 < h)
    {n : ℕ} (hn : 1 ≤ n) :
    (modulatedGaussianSumG a h n t 0).re ≤
      1 + (2 / (1 - Real.exp (-(n : ℝ) * Real.pi ^ 2 / h ^ 2))) *
        Real.exp (-(n : ℝ) * Real.pi ^ 2 / (2 * h ^ 2)) := by
  have hbd := norm_modulatedGaussianSumG_le a t 0 hh hn
    (by rw [abs_zero]; positivity)
  simpa only [zero_pow two_ne_zero, mul_zero, zero_div, Real.exp_zero] using
    (Complex.re_le_norm _).trans hbd

/-- Domination `‖G_n(t, u)‖ ≤ (G_n(t, 0)).re` for all `t, u : ℝ`. -/
theorem norm_modulatedGaussianSumG_le_zero (a t u : ℝ) {h : ℝ} (hh : 0 < h)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖modulatedGaussianSumG a h n t u‖ ≤ (modulatedGaussianSumG a h n t 0).re := by
  rw [modulatedGaussianSumG_def, modulatedGaussianSumG_zero_eq_real, Complex.ofReal_re,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (latticeSpanN_pos hh hn).le]
  refine mul_le_mul_of_nonneg_left ?_ (latticeSpanN_pos hh hn).le
  refine (norm_tsum_le_tsum_norm (summable_modulatedGaussianSumG_term a t u hh hn).norm).trans_eq
    (tsum_congr fun k ↦ ?_)
  rw [norm_mul, norm_cexp_I_mul_sqrt_mul_latticePoint a h n u k, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (stdGaussianPDF_nonneg _)]

private lemma complexMGF_normalizedSumLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    complexMGF id (normalizedSumLaw P X n) ((Real.sqrt n : ℂ) * z) =
      (complexMGF id μ z) ^ n := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hsqn_ne : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [normalizedSumLaw_def, complexMGF_id_map (aemeasurable_normalizedSum hX n), complexMGF]
  have hfn : (fun ω ↦ Complex.exp (((Real.sqrt n : ℂ) * z) * (normalizedSum X n ω : ℂ))) =
      fun ω ↦ ∏ i : Fin n, Complex.exp (z * (X i ω : ℂ)) := by
    ext ω
    rw [normalizedSum_def, Fin.prod_univ_eq_prod_range (fun j ↦ Complex.exp (z * (X j ω : ℂ))) n,
      ← Complex.exp_sum, ← Finset.mul_sum]
    congr 1; push_cast; field_simp [hsqn_ne]
  rw [hfn, (h_indep.precomp Fin.val_injective).integral_fun_prod_comp (fun i ↦ hX i)
    (fun _ ↦ (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (z * (x : ℂ))).aestronglyMeasurable)]
  have hterm : ∀ i : Fin n, ∫ ω, Complex.exp (z * (X i ω : ℂ)) ∂P = complexMGF id μ z := fun i ↦ by
    rw [← h_law i, complexMGF_id_map (hX i), complexMGF]
  simp_rw [hterm, Finset.prod_const, Finset.card_fin]

/-- Tilted test-function lower bound for the supremum ratio `Γ_n` (`lem:test`, `eq:test`). -/
theorem lem_test {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) {a h : ℝ} (hlat : IsLatticeLaw μ a h)
    (hSG : CondSG μ) {n : ℕ} (hn : 1 ≤ n) (t u : ℝ) :
    Real.exp (-(n : ℝ) * laplaceDefectA μ t) *
        (1 + (‖complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I)‖ / mgf id μ t) ^ n) /
        ((modulatedGaussianSumG a h n t 0).re + ‖modulatedGaussianSumG a h n t u‖) ≤
      supRatioGamma P X a h n := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ :=
    h_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hX 0)).mpr inferInstance
  let ν := normalizedSumLaw P X n
  have : IsProbabilityMeasure ν := isProbabilityMeasure_normalizedSumLaw hX n
  have hh : 0 < h := hlat.pos_span
  have hν_lat : IsLatticeLaw ν ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n) :=
    isLatticeLaw_normalizedSumLaw hX h_law hlat hn
  obtain ⟨hint_ν, hmgf_ν⟩ := integrable_and_mgf_normalizedSumLaw h_indep hX h_law
    hSG.integrable_exp hn t
  let τ := expTiltMeasure ν (Real.sqrt n * t)
  have : IsProbabilityMeasure τ := isProbabilityMeasure_expTiltMeasure hint_ν
  have hτ_lat : IsLatticeLaw τ ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n) := by
    rw [isLatticeLaw_iff]
    refine ⟨latticeSpanN_pos hh hn, ?_⟩
    dsimp only [τ]
    rw [expTiltMeasure_def, withDensity_apply _ (Set.countable_range _).measurableSet.compl,
      Measure.restrict_eq_zero.mpr ((isLatticeLaw_iff _ _ _).mp hν_lat).2, lintegral_zero_measure]
  have hL_pos : 0 < mgf id μ t := mgf_pos (hSG.integrable_exp t)
  have hLn_pos : 0 < (mgf id μ t) ^ n := pow_pos hL_pos n
  have hτ_mass : ∀ k : ℤ, τ.real {latticePoint a h n k} =
      Real.exp (Real.sqrt n * t * latticePoint a h n k) * sumMass P X a h n k /
        (mgf id μ t) ^ n := fun k ↦ by
    let xk := latticePoint a h n k
    have hsing : τ {xk} =
        ENNReal.ofReal (Real.exp (Real.sqrt n * t * xk) / (mgf id μ t) ^ n) * ν {xk} := by
      dsimp only [τ]
      rw [expTiltMeasure_def, withDensity_apply _ (measurableSet_singleton xk),
        lintegral_singleton, hmgf_ν]
    rw [measureReal_def, hsing, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hLn_pos.le),
      ← measureReal_def, ← sumMass_def]
    ring
  have hbdd := bddAbove_sumMass_div_quantizedGaussianWeight h_indep hX h_law hSG a hh hn
  have hpt_le : ∀ k : ℤ,
      Real.exp (-(n : ℝ) * laplaceDefectA μ t) * τ.real {latticePoint a h n k} ≤
        supRatioGamma P X a h n *
          (latticeSpanN h n * stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t)) := by
    intro k
    let xk := latticePoint a h n k
    have hsup_k : sumMass P X a h n k / quantizedGaussianWeight a h n k ≤
        supRatioGamma P X a h n := by
      rw [supRatioGamma_def]; exact le_ciSup hbdd k
    have hp_le := (div_le_iff₀ (quantizedGaussianWeight_pos hh hn k)).mp hsup_k
    have hLn_exp : (mgf id μ t) ^ n =
        Real.exp ((n : ℝ) * t ^ 2 / 2 - (n : ℝ) * laplaceDefectA μ t) := by
      have h1 : mgf id μ t = Real.exp (t ^ 2 / 2 - laplaceDefectA μ t) := by
        rw [laplaceDefectA_def, sub_sub_cancel, exp_cgf (X := id) (hSG.integrable_exp t)]
      rw [h1, ← Real.exp_nat_mul]; congr 1; ring
    have hpdf_shift : stdGaussianPDF (xk - Real.sqrt n * t) =
        stdGaussianPDF xk * Real.exp (Real.sqrt n * t * xk - (n : ℝ) * t ^ 2 / 2) := by
      rw [stdGaussianPDF_eq, stdGaussianPDF_eq, mul_assoc, ← Real.exp_add]
      congr 2
      have hsqn : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      calc -((xk - Real.sqrt n * t) ^ 2 / 2)
          = -(xk ^ 2 / 2) + Real.sqrt n * t * xk - (Real.sqrt n) ^ 2 * t ^ 2 / 2 := by ring
        _ = -(xk ^ 2 / 2) + (Real.sqrt n * t * xk - (n : ℝ) * t ^ 2 / 2) := by rw [hsqn]; ring
    rw [hτ_mass k, hLn_exp, hpdf_shift, ← mul_assoc (latticeSpanN h n),
      ← quantizedGaussianWeight_def]
    have hfactor : Real.exp (-(n : ℝ) * laplaceDefectA μ t) *
        (Real.exp (Real.sqrt n * t * xk) * sumMass P X a h n k /
          Real.exp ((n : ℝ) * t ^ 2 / 2 - (n : ℝ) * laplaceDefectA μ t)) =
        sumMass P X a h n k * Real.exp (Real.sqrt n * t * xk - (n : ℝ) * t ^ 2 / 2) := by
      rw [show (n : ℝ) * t ^ 2 / 2 - (n : ℝ) * laplaceDefectA μ t =
        (n : ℝ) * t ^ 2 / 2 + (-(n : ℝ) * laplaceDefectA μ t) by ring,
        Real.exp_add, sub_eq_add_neg (Real.sqrt n * t * xk), Real.exp_add, Real.exp_neg]
      field_simp [(Real.exp_pos _).ne']
    rw [hfactor, ← mul_assoc (supRatioGamma P X a h n)]
    exact mul_le_mul_of_nonneg_right hp_le (Real.exp_pos _).le
  -- Define phase factor w and nonnegative test function f
  let Z : ℂ := (complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I)) ^ n
  let w : ℂ := if Z = 0 then 1 else starRingEnd ℂ Z / (‖Z‖ : ℂ)
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]; split_ifs with hZ
    · exact norm_one
    · have hnorm_ne : ‖Z‖ ≠ 0 := norm_ne_zero_iff.mpr hZ
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg Z),
        div_self hnorm_ne]
  have hwZ_re : (w * Z).re = ‖Z‖ := by
    dsimp [w]; split_ifs with hZ
    · simp [hZ]
    · have hnorm_cne : (‖Z‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hZ)
      have hconj : starRingEnd ℂ Z * Z = ((‖Z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow]
      rw [div_mul_eq_mul_div, hconj, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hnorm_cne,
        Complex.ofReal_re]
  let f : ℝ → ℝ := fun x ↦
    1 + (w * Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) * (x : ℂ))).re
  have hf_bounds : ∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 2 := fun x ↦ by
    dsimp [f]
    have hnorm_wx : ‖w * Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) * (x : ℂ))‖ = 1 := by
      have hexp : ‖Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) * (x : ℂ))‖ = 1 := by
        rw [show Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) * (x : ℂ) =
          ((Real.sqrt n * u * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hw_norm, hexp, mul_one]
    have habs := (Complex.abs_re_le_norm
      (w * Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) * (x : ℂ)))).trans_eq hnorm_wx
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  -- Summability and evaluation of LHS (`eq:factor1`)
  have hs_τ : Summable fun k : ℤ ↦ τ.real {latticePoint a h n k} := by
    simpa only [latticePoint_eq_add] using hτ_lat.hasSum_measureReal_singleton.summable
  have hs_τ_one : ∑' k : ℤ, τ.real {latticePoint a h n k} = 1 := by
    simpa only [latticePoint_eq_add] using hτ_lat.tsum_measureReal_singleton_eq_one
  have hs_fτ : Summable fun k : ℤ ↦ f (latticePoint a h n k) * τ.real {latticePoint a h n k} :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hf_bounds _).1 measureReal_nonneg)
      (fun k ↦ mul_le_mul_of_nonneg_right (hf_bounds _).2 measureReal_nonneg)
      (hs_τ.mul_left 2)
  have hcf_τ : ∑' k : ℤ, (τ.real {latticePoint a h n k} : ℂ) *
      Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) * (latticePoint a h n k : ℂ)) =
      Z / (((mgf id μ t) ^ n : ℝ) : ℂ) := by
    have h1 := hτ_lat.charFun_eq_tsum (Real.sqrt n * u)
    simp only [← latticePoint_eq_add] at h1
    have hrhs : (∑' k : ℤ, (τ.real {latticePoint a h n k} : ℂ) *
        Complex.exp (Complex.I * ((Real.sqrt n * u : ℝ) : ℂ) * (latticePoint a h n k : ℂ))) =
        ∑' k : ℤ, (τ.real {latticePoint a h n k} : ℂ) *
          Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) * (latticePoint a h n k : ℂ)) :=
      tsum_congr fun k ↦ by push_cast; ring_nf
    rw [← hrhs, ← h1, charFun_apply_real]
    have hcf_eq : ∫ x : ℝ, Complex.exp (((Real.sqrt n * u : ℝ) : ℂ) * (x : ℂ) * Complex.I) ∂τ =
        complexMGF id τ (((Real.sqrt n * u : ℝ) : ℂ) * Complex.I) := by
      rw [complexMGF]; simp only [id_eq]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring_nf)
    rw [hcf_eq, complexMGF_expTiltMeasure, hmgf_ν,
      show ((Real.sqrt n * t : ℝ) : ℂ) + ((Real.sqrt n * u : ℝ) : ℂ) * Complex.I =
        (Real.sqrt n : ℂ) * ((t : ℂ) + (u : ℂ) * Complex.I) by push_cast; ring,
      complexMGF_normalizedSumLaw h_indep hX h_law hn]
  have hs_cexp_τ : Summable fun k : ℤ ↦
      w * ((τ.real {latticePoint a h n k} : ℂ) *
        Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) *
          (latticePoint a h n k : ℂ))) := by
    refine Summable.of_norm (hs_τ.congr fun k ↦ ?_)
    rw [norm_mul, norm_mul, hw_norm, one_mul,
      norm_cexp_I_mul_sqrt_mul_latticePoint a h n u k, mul_one, Complex.norm_real,
      Real.norm_of_nonneg measureReal_nonneg]
  have hs_re_τ : Summable fun k : ℤ ↦
      (w * ((τ.real {latticePoint a h n k} : ℂ) *
        Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) *
          (latticePoint a h n k : ℂ)))).re :=
    Complex.reCLM.summable hs_cexp_τ
  have hfactor1 : ∑' k : ℤ, f (latticePoint a h n k) * τ.real {latticePoint a h n k} =
      1 + (‖complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I)‖ / mgf id μ t) ^ n := by
    have hsplit : (fun k : ℤ ↦ f (latticePoint a h n k) * τ.real {latticePoint a h n k}) =
        fun k : ℤ ↦ τ.real {latticePoint a h n k} +
          (w * ((τ.real {latticePoint a h n k} : ℂ) *
            Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) *
              (latticePoint a h n k : ℂ)))).re := by
      ext k; dsimp [f]
      have hre : (w * ((τ.real {latticePoint a h n k} : ℂ) *
          Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) *
            (latticePoint a h n k : ℂ)))).re =
          (w * Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) *
            (latticePoint a h n k : ℂ))).re * τ.real {latticePoint a h n k} := by
        rw [← mul_assoc w, mul_right_comm w]; simp [Complex.mul_re]
      rw [hre]; ring
    rw [hsplit, hs_τ.tsum_add hs_re_τ, hs_τ_one,
      ← Complex.re_tsum hs_cexp_τ, tsum_mul_left, hcf_τ, mul_div_assoc',
      Complex.div_ofReal_re, hwZ_re]
    dsimp [Z]; rw [norm_pow, div_pow]
  -- Summability and upper bound of RHS (`eq:factor2`)
  have hs_pdf : Summable fun k : ℤ ↦
      stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t) := by
    simpa only [pow_one] using
      summable_stdGaussianPDF_pow_sub a (Real.sqrt n * t) hh hn (ℓ := 1) le_rfl
  have hs_fpdf : Summable fun k : ℤ ↦
      f (latticePoint a h n k) * stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hf_bounds _).1 (stdGaussianPDF_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (hf_bounds _).2 (stdGaussianPDF_nonneg _))
      (hs_pdf.mul_left 2)
  have hs_cexp_G := (summable_modulatedGaussianSumG_term a t u hh hn).mul_left w
  have hs_re_G : Summable fun k : ℤ ↦
      (w * ((stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t) : ℂ) *
        Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) *
          (latticePoint a h n k : ℂ)))).re :=
    Complex.reCLM.summable hs_cexp_G
  have hfactor2 : latticeSpanN h n *
      ∑' k : ℤ, f (latticePoint a h n k) *
        stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t) ≤
      (modulatedGaussianSumG a h n t 0).re + ‖modulatedGaussianSumG a h n t u‖ := by
    have hsplit : (fun k : ℤ ↦ f (latticePoint a h n k) *
        stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t)) = fun k : ℤ ↦
        stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t) +
          (w * ((stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t) : ℂ) *
            Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) *
              (latticePoint a h n k : ℂ)))).re := by
      ext k; dsimp [f]
      have hre : (w * ((stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t) : ℂ) *
          Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) *
            (latticePoint a h n k : ℂ)))).re =
          (w * Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) *
            (latticePoint a h n k : ℂ))).re *
          stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t) := by
        rw [← mul_assoc w, mul_right_comm w]; simp [Complex.mul_re]
      rw [hre]; ring
    rw [hsplit, hs_pdf.tsum_add hs_re_G, mul_add,
      ← Complex.ofReal_re (latticeSpanN h n * ∑' k : ℤ,
        stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t)),
      ← modulatedGaussianSumG_zero_eq_real, ← Complex.re_tsum hs_cexp_G, tsum_mul_left]
    have hwG : latticeSpanN h n * (w * ∑' k : ℤ,
        (stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t) : ℂ) *
          Complex.exp (Complex.I * (Real.sqrt n : ℂ) * (u : ℂ) *
            (latticePoint a h n k : ℂ))).re =
        (w * modulatedGaussianSumG a h n t u).re := by
      rw [modulatedGaussianSumG_def, ← mul_assoc, mul_comm w (latticeSpanN h n : ℂ), mul_assoc]
      simp [Complex.mul_re]; ring
    rw [hwG]
    have hle_norm : (w * modulatedGaussianSumG a h n t u).re ≤ ‖modulatedGaussianSumG a h n t u‖ :=
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, hw_norm, one_mul])
    linarith
  -- Combine `eq:test-factor`, `eq:factor1`, and `eq:factor2`
  have hsum_ineq : Real.exp (-(n : ℝ) * laplaceDefectA μ t) *
      (∑' k : ℤ, f (latticePoint a h n k) * τ.real {latticePoint a h n k}) ≤
      supRatioGamma P X a h n * (latticeSpanN h n *
        ∑' k : ℤ, f (latticePoint a h n k) *
          stdGaussianPDF (latticePoint a h n k - Real.sqrt n * t)) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine (hs_fτ.mul_left _).tsum_le_tsum (fun k ↦ ?_) ((hs_fpdf.mul_left _).mul_left _)
    linarith [mul_le_mul_of_nonneg_left (hpt_le k) (hf_bounds (latticePoint a h n k)).1]
  have hΓ_pos := supRatioGamma_pos_of_condSG h_indep hX h_law hlat hSG hn
  have hdenom_pos : 0 < (modulatedGaussianSumG a h n t 0).re + ‖modulatedGaussianSumG a h n t u‖ :=
    add_pos_of_pos_of_nonneg (modulatedGaussianSumG_zero_pos a t hh hn) (norm_nonneg _)
  rw [div_le_iff₀ hdenom_pos, ← hfactor1]
  exact hsum_ineq.trans (mul_le_mul_of_nonneg_left hfactor2 hΓ_pos.le)

end Papers.arxiv_2608_16144
