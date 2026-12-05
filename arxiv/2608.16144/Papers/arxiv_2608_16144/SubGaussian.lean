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

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2608_16144.Basic
public import Papers.arxiv_2608_16144.DivergenceBridges

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2608_16144.EnhancedSubGaussian
import Papers.arxiv_2608_16144.GaussianMoments

/-!
# Sub-Gaussianity from Finite Rényi Divergence

Formalizes Section 4 (`sec:sub-Gaussianity`, lines 1012–1146) of Zhen Fu and Jiange Li,
*"Central limit theorem in Rényi divergence for lattice random variables"* (`arXiv:2608.16144`):

* `pow_measureReal_singleton_le_sumMass`, `prop_subGaussian_a`,
  `integrable_exp_mul_sq_normalizedSum_of_renyiDiv_lt_top`, and moment integrability
  (`integrable_abs_rpow_*`, `integrable_pow_*`) (`prop:sub-Gaussian-a`).
* `subGaussianMGFConst` and `prop_subGaussian_b` (`prop:sub-Gaussian-b`).
* `prop_subGaussian_large_t` (`prop:sub-Gaussian-large t`).
* `quantizedGaussianMeasure_one_latticePoint`, `latticeRenyiSumA_one_latticePoint`,
  `remark_subGaussian_a_single`, `remark_subGaussian_b_single`, and
  `remark_subGaussian_large_t_single` (`remark-Proposition4.1-4.3`).

## Formalization Notes

* Proof of `prop:sub-Gaussian-large t` (`Renyi_CLT.tex` line 1107 of `arXiv:2608.16144`) prints
  `3 \beta t^2 / 8` before raising to `1/\beta` instead of `3 \beta^2 t^2 / 8` (line 1108), and
  line 1139 writes `S_{n_0}` in place of `S_n`; the proofs here use `3 \beta^2 t^2 / 8` and `S_n`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_16144

/-! ### 0. Lattice Integrability and Analytic Helpers -/

private lemma aemeasurable_normalizedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) :
    AEMeasurable (normalizedSum X n) P := by
  rw [show normalizedSum X n = fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n from
    funext (normalizedSum_def X n)]
  exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i).div_const _

private lemma holderConjugate_of_one_lt {α β : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) :
    Real.HolderConjugate α β := by
  refine Real.holderConjugate_iff.mpr ⟨hα, ?_⟩
  rw [hβ]; field_simp [(zero_lt_one.trans hα).ne', (sub_pos.mpr hα).ne']; ring

private lemma div_rpow_inv_beta_rpow {α β p q : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    (hp : 0 ≤ p) (hq : 0 < q) : (p / q ^ (1 / β)) ^ α = p ^ α / q ^ (α - 1) := by
  rw [Real.div_rpow hp (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le]
  congr 2; rw [hβ]; field_simp [(zero_lt_one.trans hα).ne', (sub_pos.mpr hα).ne']

private lemma rpow_inv_beta_mul_exp_rpow {β q t x : ℝ} (hβ : 0 < β) (hq : 0 < q) :
    (q ^ (1 / β) * Real.exp (t * x)) ^ β = q * Real.exp (t * β * x) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hq.le _) (Real.exp_pos _).le, ← Real.rpow_mul hq.le,
    one_div_mul_cancel hβ.ne', Real.rpow_one, ← Real.exp_mul]
  congr 2; ring

private lemma summable_exp_neg_mul_sq_lattice (a h c : ℝ) (hh : 0 < h) (hc : 0 < c) :
    Summable fun k : ℤ ↦ Real.exp (-c * (a + (k : ℝ) * h) ^ 2) := by
  have hbigO : (fun x : ℝ ↦ (Real.exp (-c * x ^ 2) : ℂ)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    refine IsBigO.of_bound c⁻¹ ?_
    filter_upwards [(isCompact_closedBall (0 : ℝ) 1).compl_mem_cocompact] with x hx
    have hx0 : 0 < |x| := zero_lt_one.trans (by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hx)
    have hnorm : ‖|x| ^ (-2 : ℝ)‖ = (x ^ 2)⁻¹ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_neg hx0.le,
        Real.rpow_two, sq_abs]
    have hle : c * x ^ 2 ≤ Real.exp (c * x ^ 2) := by linarith [Real.add_one_le_exp (c * x ^ 2)]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hnorm,
      show -c * x ^ 2 = -(c * x ^ 2) by ring, Real.exp_neg, ← mul_inv]
    exact inv_anti₀ (mul_pos hc ((sq_pos_of_pos hx0).trans_eq (sq_abs x))) hle
  exact Complex.summable_ofReal.mp (summable_lattice_of_isBigO hbigO a hh)

private lemma lintegral_ofReal_isLatticeLaw {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) (f : ℝ → ℝ) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ =
      ∑' k : ℤ, ENNReal.ofReal (μ.real {a + (k : ℝ) * h} * f (a + (k : ℝ) * h)) := by
  let g : ℤ → ℝ := fun k ↦ a + (k : ℝ) * h
  have hinj : Function.Injective g := fun _ _ hk ↦
    Int.cast_injective (mul_right_cancel₀ hlat.pos_span.ne' (add_left_cancel hk))
  have hcompl : ∫⁻ x in (Set.range g)ᶜ, ENNReal.ofReal (f x) ∂μ = 0 := by
    simp [g, Measure.restrict_eq_zero.mpr ((isLatticeLaw_iff _ _ _).mp hlat).2]
  have hadd := lintegral_add_compl (fun x ↦ ENNReal.ofReal (f x))
    (Set.countable_range g).measurableSet (μ := μ)
  rw [hcompl, add_zero] at hadd
  rw [← hadd, Set.range_eq_iUnion, lintegral_iUnion (fun _ ↦ measurableSet_singleton _)
    (fun _ _ hne ↦ Set.disjoint_singleton.mpr (hinj.ne hne))]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_singleton,
    show μ {g k} = ENNReal.ofReal (μ.real {g k}) by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)],
    mul_comm, ← ENNReal.ofReal_mul measureReal_nonneg]

private lemma integrable_of_isLatticeLaw_summable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_meas : AEStronglyMeasurable f μ)
    (hf_sum : Summable fun k : ℤ ↦ μ.real {a + (k : ℝ) * h} * f (a + (k : ℝ) * h)) :
    Integrable f μ := by
  refine ⟨hf_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, show (fun x ↦ ‖f x‖ₑ) = fun x ↦ ENNReal.ofReal (f x) by
    ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn x)],
    lintegral_ofReal_isLatticeLaw hlat f, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg measureReal_nonneg (hf_nn _)) hf_sum]
  exact ENNReal.ofReal_lt_top

private lemma summable_and_integral_eq_tsum_of_isLatticeLaw {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a h : ℝ} (hlat : IsLatticeLaw μ a h) {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f μ) :
    Summable (fun k : ℤ ↦ μ.real {a + (k : ℝ) * h} * f (a + (k : ℝ) * h)) ∧
      ∫ x, f x ∂μ = ∑' k : ℤ, μ.real {a + (k : ℝ) * h} * f (a + (k : ℝ) * h) := by
  have hlt : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤ := by
    rw [show (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ ‖f x‖ₑ by
      ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn x)]]
    exact hf_int.hasFiniteIntegral
  rw [lintegral_ofReal_isLatticeLaw hlat f] at hlt
  have hs : Summable fun k : ℤ ↦ μ.real {a + (k : ℝ) * h} * f (a + (k : ℝ) * h) :=
    (ENNReal.summable_toReal hlt.ne).congr fun k ↦
      ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (hf_nn _))
  refine ⟨hs, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf_int.aestronglyMeasurable,
    lintegral_ofReal_isLatticeLaw hlat f, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg measureReal_nonneg (hf_nn _)) hs,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ mul_nonneg measureReal_nonneg (hf_nn _))]

private lemma isLatticeLaw_neg {μ : Measure ℝ} {a h : ℝ} (hlat : IsLatticeLaw μ a h) :
    IsLatticeLaw (μ.map Neg.neg) (-a) h := by
  rw [isLatticeLaw_iff]
  refine ⟨hlat.pos_span, ?_⟩
  rw [Measure.map_apply measurable_neg (Set.countable_range _).measurableSet.compl]
  refine measure_mono_null (fun x hx ↦ ?_) ((isLatticeLaw_iff _ _ _).mp hlat).2
  rintro ⟨k, rfl⟩; exact hx ⟨-k, by simp only [Int.cast_neg]; ring⟩

private lemma latticePoint_neg (a h : ℝ) (n : ℕ) (k : ℤ) :
    latticePoint (-a) h n k = -latticePoint a h n (-k) := by
  simp only [latticePoint_def, Int.cast_neg]; ring

private lemma quantizedGaussianWeight_neg (a h : ℝ) (n : ℕ) (k : ℤ) :
    quantizedGaussianWeight (-a) h n k = quantizedGaussianWeight a h n (-k) := by
  simp only [quantizedGaussianWeight_def, latticePoint_neg, stdGaussianPDF_neg]

/-! ### 1. Subcritical Quadratic-Exponential Integrability (`prop:sub-Gaussian-a`) -/

/-- Diagonal probability mass bound `μ.real {a + k * h} ^ n ≤ p_{n, n * k}` for i.i.d. `X`. -/
theorem pow_measureReal_singleton_le_sumMass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (a h : ℝ) (n : ℕ) (k : ℤ) :
    μ.real {a + (k : ℝ) * h} ^ n ≤ sumMass P X a h n ((n : ℤ) * k) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let xk : ℝ := a + (k : ℝ) * h
  have hsub : (⋂ i ∈ Finset.range n, X i ⁻¹' {xk}) ⊆
      {ω | normalizedSum X n ω = latticePoint a h n ((n : ℤ) * k)} := fun ω hω ↦ by
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp only [Set.mem_ofPred_eq, normalizedSum_def, latticePoint_def]
    rw [Finset.sum_congr rfl fun i hi ↦ hω i hi, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    simp only [xk, Int.cast_mul, Int.cast_natCast]; ring
  have hmeas_inter : P (⋂ i ∈ Finset.range n, X i ⁻¹' {xk}) = (μ {xk}) ^ n := by
    rw [h_indep.measure_inter_preimage_eq_mul (Finset.range n) (sets := fun _ ↦ {xk})
      (fun _ _ ↦ measurableSet_singleton _)]
    have hterm : ∀ i, P (X i ⁻¹' {xk}) = μ {xk} := fun i ↦ by
      rw [← Measure.map_apply_of_aemeasurable (hX i) (measurableSet_singleton _), h_law i]
    simp_rw [hterm, Finset.prod_const, Finset.card_range]
  rw [sumMass_eq_prob hX, measureReal_def, measureReal_def, ← ENNReal.toReal_pow]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hmeas_inter ▸ measure_mono hsub)

private lemma integrable_exp_mul_sq_measure_of_renyiDiv_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤)
    {c : ℝ} (hc : c < 1 / (2 * β)) :
    Integrable (fun x : ℝ ↦ Real.exp (c * x ^ 2)) μ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ :=
    h_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hX 0)).mpr inferInstance
  have : IsProbabilityMeasure (normalizedSumLaw P X n₀) :=
    isProbabilityMeasure_normalizedSumLaw hX n₀
  have hh : 0 < h := hlat.pos_span
  have hs_sub : Summable fun k : ℤ ↦
      (sumMass P X a h n₀ ((n₀ : ℤ) * k)) ^ α /
        (quantizedGaussianWeight a h n₀ ((n₀ : ℤ) * k)) ^ (α - 1) := by
    have hs := (renyiDiv_lt_top_iff_summable hh hn₀
      (isLatticeLaw_normalizedSumLaw hX h_law hlat hn₀) hα).mp h_div
    have hinj : Function.Injective (fun k : ℤ ↦ (n₀ : ℤ) * k) := fun _ _ hk ↦
      Int.eq_of_mul_eq_mul_left (by omega : (n₀ : ℤ) ≠ 0) hk
    simpa only [Function.comp_def, sumMass_def] using hs.comp_injective hinj
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  let γ : ℝ := (n₀ : ℝ) * α
  have hγ_gt1 : 1 < γ := by
    have hn1 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
    nlinarith
  have hpq : Real.HolderConjugate γ (γ / (γ - 1)) := holderConjugate_of_one_lt hγ_gt1 rfl
  let C_n : ℝ := latticeSpanN h n₀ / Real.sqrt (2 * Real.pi)
  have hC_pos : 0 < C_n := div_pos (latticeSpanN_pos hh hn₀) (Real.sqrt_pos.mpr (by positivity))
  have hq_diag : ∀ k : ℤ, (quantizedGaussianWeight a h n₀ ((n₀ : ℤ) * k)) ^ (α - 1) =
      C_n ^ (α - 1) * Real.exp (-(γ * (a + (k : ℝ) * h) ^ 2) / (2 * β)) := fun k ↦ by
    have hx_eq : latticePoint a h n₀ ((n₀ : ℤ) * k) = Real.sqrt n₀ * (a + (k : ℝ) * h) := by
      rw [latticePoint_def]; simp only [Int.cast_mul, Int.cast_natCast]
      rw [show (n₀ : ℝ) * a + (n₀ : ℝ) * (k : ℝ) * h =
          Real.sqrt n₀ * Real.sqrt n₀ * (a + (k : ℝ) * h) by
        rw [Real.mul_self_sqrt hn₀_pos.le]; ring, mul_assoc,
        mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hn₀_pos).ne']
    rw [quantizedGaussianWeight_def, stdGaussianPDF_eq, hx_eq, ← mul_assoc, ← div_eq_mul_inv,
      Real.mul_rpow hC_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; rw [mul_pow, Real.sq_sqrt hn₀_pos.le, hβ]
    dsimp only [γ]; field_simp [hα_pos.ne', hα1.ne']
  have hterm_le : ∀ k : ℤ,
      (μ.real {a + (k : ℝ) * h} * Real.exp ((a + (k : ℝ) * h) ^ 2 / (2 * β))) ^ γ ≤
        C_n ^ (α - 1) * ((sumMass P X a h n₀ ((n₀ : ℤ) * k)) ^ α /
          (quantizedGaussianWeight a h n₀ ((n₀ : ℤ) * k)) ^ (α - 1)) := fun k ↦ by
    have hp_rpow : μ.real {a + (k : ℝ) * h} ^ γ ≤ (sumMass P X a h n₀ ((n₀ : ℤ) * k)) ^ α := by
      rw [show μ.real {a + (k : ℝ) * h} ^ γ = (μ.real {a + (k : ℝ) * h} ^ n₀) ^ α by
        dsimp only [γ]; rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg]]
      exact Real.rpow_le_rpow (pow_nonneg measureReal_nonneg _)
        (pow_measureReal_singleton_le_sumMass h_indep hX h_law a h n₀ k) hα_pos.le
    rw [Real.mul_rpow measureReal_nonneg (Real.exp_pos _).le, ← Real.exp_mul, hq_diag k]
    have hCpow : 0 < C_n ^ (α - 1) := Real.rpow_pos_of_pos hC_pos _
    have hmul_eq : C_n ^ (α - 1) * (μ.real {a + (k : ℝ) * h} ^ γ /
        (C_n ^ (α - 1) * Real.exp (-(γ * (a + (k : ℝ) * h) ^ 2) / (2 * β)))) =
        μ.real {a + (k : ℝ) * h} ^ γ * Real.exp ((a + (k : ℝ) * h) ^ 2 / (2 * β) * γ) := by
      rw [show -(γ * (a + (k : ℝ) * h) ^ 2) / (2 * β) =
          -((a + (k : ℝ) * h) ^ 2 / (2 * β) * γ) by ring, Real.exp_neg]
      field_simp [hCpow.ne', (Real.exp_pos _).ne']
    rw [← hmul_eq]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hp_rpow (mul_pos hCpow (Real.exp_pos _)).le) hCpow.le
  have hfirst_sum : Summable fun k : ℤ ↦
      (μ.real {a + (k : ℝ) * h} * Real.exp ((a + (k : ℝ) * h) ^ 2 / (2 * β))) ^ γ :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg
      (mul_nonneg measureReal_nonneg (Real.exp_pos _).le) _) hterm_le (hs_sub.mul_left _)
  have hsecond_sum : Summable fun k : ℤ ↦
      (Real.exp ((c - 1 / (2 * β)) * (a + (k : ℝ) * h) ^ 2)) ^ (γ / (γ - 1)) :=
    (summable_exp_neg_mul_sq_lattice a h ((γ / (γ - 1)) * (1 / (2 * β) - c)) hh
      (mul_pos hpq.symm.pos (sub_pos.mpr hc))).congr fun k ↦ by
      rw [← Real.exp_mul]; congr 1; ring
  have hsum_c : Summable fun k : ℤ ↦
      μ.real {a + (k : ℝ) * h} * Real.exp (c * (a + (k : ℝ) * h) ^ 2) :=
    (Real.summable_mul_of_Lp_Lq_of_nonneg hpq
      (fun _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
      (fun _ ↦ (Real.exp_pos _).le) hfirst_sum hsecond_sum).congr fun k ↦ by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  exact integrable_of_isLatticeLaw_summable hlat (fun _ ↦ (Real.exp_pos _).le)
    (by fun_prop) hsum_c

/-- **Sub-Gaussian integrability for normalized sums (`prop:sub-Gaussian-a`)**: if
`D_α(S_{n₀} ‖ Z_{n₀}) < ∞` for `n₀ ≥ 1` and `α > 1` with `β = α / (α - 1)`, then
`exp(c * S_m^2)` is `P`-integrable for every `m ≥ 1` and `c < 1 / (2 * β)`. -/
theorem integrable_exp_mul_sq_normalizedSum_of_renyiDiv_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤)
    {c : ℝ} (hc : c < 1 / (2 * β)) {m : ℕ} (hm : 1 ≤ m) :
    Integrable (fun ω ↦ Real.exp (c * (normalizedSum X m ω) ^ 2)) P := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hSm_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (c * (normalizedSum X m ω) ^ 2)) P :=
    (((aemeasurable_normalizedSum hX m).pow_const 2).const_mul c).exp.aestronglyMeasurable
  by_cases hc0 : c ≤ 0
  · refine Integrable.of_bound hSm_meas 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hc0 (sq_nonneg _)
  have hc_pos : 0 < c := lt_of_not_ge hc0
  have hint_μ := integrable_exp_mul_sq_measure_of_renyiDiv_lt_top hα hβ hn₀ h_indep hX h_law
    hlat h_div hc
  let Y : ℕ → Ω → ℝ := fun i ↦ (hX i).mk (X i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hX i).measurable_mk
  have hY_ae : ∀ i, X i =ᵐ[P] Y i := fun i ↦ (hX i).ae_eq_mk
  have hint_Y : ∀ i, Integrable (fun ω ↦ Real.exp (c * (Y i ω) ^ 2)) P := fun i ↦
    ((integrable_map_measure (by fun_prop : Continuous fun x : ℝ ↦
      Real.exp (c * x ^ 2)).aestronglyMeasurable (hX i)).mp (h_law i ▸ hint_μ)).congr
      (by filter_upwards [hY_ae i] with ω hω; dsimp only [Function.comp_def]; rw [hω])
  let Z : ℕ → Ω → ℝ≥0∞ := fun i ω ↦ ENNReal.ofReal (Real.exp (c * (Y i ω) ^ 2))
  have hZ_lint : ∫⁻ ω, ∏ i ∈ Finset.range m, Z i ω ∂P < ⊤ := by
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range m) Z
      (((iIndepFun_congr hY_ae).mp h_indep).comp _ fun _ ↦
        ((measurable_id'.pow_const 2).const_mul c).exp.ennreal_ofReal)
      (fun i ↦ ((hY_meas i).pow_const 2 |>.const_mul c).exp.ennreal_ofReal)]
    refine ENNReal.prod_lt_top fun i _ ↦ ?_
    have hi := (hint_Y i).hasFiniteIntegral
    rwa [hasFiniteIntegral_iff_eNorm, show (fun ω ↦ ‖Real.exp (c * (Y i ω) ^ 2)‖ₑ) = Z i by
      ext ω; simp [Z, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]] at hi
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hSm_Y_int : Integrable (fun ω ↦ Real.exp (c * (normalizedSum Y m ω) ^ 2)) P := by
    refine ⟨(((aemeasurable_normalizedSum (fun i ↦ (hY_meas i).aemeasurable) m).pow_const
      2).const_mul c).exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hZ_lint
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_sum, Real.exp_le_exp, normalizedSum_def, div_pow, Real.sq_sqrt hm_pos.le,
      ← Finset.mul_sum]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range m) (f := fun i ↦ Y i ω)
    rw [Finset.card_range] at hcs
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hm_pos).mpr (by linarith)) hc_pos.le
  refine hSm_Y_int.congr ?_
  filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range m))).mpr
    fun i _ ↦ (hY_ae i).symm] with ω hω
  simp only [normalizedSum_def, Finset.sum_congr rfl hω]

/-- **Subcritical sub-Gaussian integrability (`prop:sub-Gaussian-a`)**: under
`D_α(S_{n₀} ‖ Z_{n₀}) < ∞`, both `exp(c * X₀^2)` and `exp(c * S_{n₀}^2)` are `P`-integrable
for every `c < 1 / (2 * β)`. -/
theorem prop_subGaussian_a {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤)
    {c : ℝ} (hc : c < 1 / (2 * β)) :
    Integrable (fun ω ↦ Real.exp (c * (X 0 ω) ^ 2)) P ∧
      Integrable (fun ω ↦ Real.exp (c * (normalizedSum X n₀ ω) ^ 2)) P :=
  ⟨(integrable_map_measure (by fun_prop : Continuous fun x : ℝ ↦
      Real.exp (c * x ^ 2)).aestronglyMeasurable (hX 0)).mp (h_law 0 ▸
      integrable_exp_mul_sq_measure_of_renyiDiv_lt_top hα hβ hn₀ h_indep hX h_law hlat h_div hc),
    integrable_exp_mul_sq_normalizedSum_of_renyiDiv_lt_top hα hβ hn₀ h_indep hX h_law hlat
      h_div hc hn₀⟩

private lemma abs_rpow_le_const_mul_exp_sq {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c) (x : ℝ) :
    |x| ^ s ≤ (1 + ((Nat.ceil s).factorial : ℝ) / c ^ (Nat.ceil s)) * Real.exp (c * x ^ 2) := by
  let m : ℕ := Nat.ceil s
  have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  by_cases hx : |x| ≤ 1
  · have h1 : |x| ^ s ≤ 1 := Real.rpow_le_one (abs_nonneg x) hx hs
    have h2 : 1 ≤ Real.exp (c * x ^ 2) := Real.one_le_exp (mul_nonneg hc.le (sq_nonneg x))
    have h3 : 1 ≤ 1 + (m.factorial : ℝ) / c ^ m := by
      linarith [div_nonneg hfac.le (pow_pos hc m).le]
    nlinarith
  · have hx1 : 1 < |x| := lt_of_not_ge hx
    have hrpow : |x| ^ s ≤ (x ^ 2) ^ m := by
      calc |x| ^ s ≤ |x| ^ m := by
            rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1.le (Nat.le_ceil s)
        _ ≤ (x ^ 2) ^ m := by rw [← sq_abs x, ← pow_mul]; exact pow_le_pow_right₀ hx1.le (by omega)
    have hexp := Real.pow_div_factorial_le_exp (c * x ^ 2) (mul_nonneg hc.le (sq_nonneg x)) m
    rw [mul_pow, div_le_iff₀ hfac] at hexp
    have hbd : (x ^ 2) ^ m ≤ ((m.factorial : ℝ) / c ^ m) * Real.exp (c * x ^ 2) := by
      calc (x ^ 2) ^ m = (c ^ m * (x ^ 2) ^ m) / c ^ m := by field_simp [(pow_pos hc m).ne']
        _ ≤ (Real.exp (c * x ^ 2) * (m.factorial : ℝ)) / c ^ m :=
            div_le_div_of_nonneg_right hexp (pow_pos hc m).le
        _ = ((m.factorial : ℝ) / c ^ m) * Real.exp (c * x ^ 2) := by ring
    exact hrpow.trans (hbd.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le))

/-- Finiteness of all `μ`-moments `∫ |x|^s dμ` (`0 ≤ s`) under `D_α(S_{n₀} ‖ Z_{n₀}) < ∞`. -/
theorem integrable_abs_rpow_measure_of_renyiDiv_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α a h : ℝ} (hα : 1 < α) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤)
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x : ℝ ↦ |x| ^ s) μ := by
  let β : ℝ := α / (α - 1)
  have hβ_pos : 0 < β := div_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)
  let c : ℝ := 1 / (4 * β)
  have hc_lt : c < 1 / (2 * β) := by
    dsimp only [c]; rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith
  have hint_exp := integrable_exp_mul_sq_measure_of_renyiDiv_lt_top hα rfl hn₀ h_indep hX h_law
    hlat h_div hc_lt
  refine Integrable.mono'
    (hint_exp.const_mul (1 + ((Nat.ceil s).factorial : ℝ) / c ^ (Nat.ceil s)))
    (continuous_abs.rpow_const fun _ ↦ Or.inr hs).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) s)]
  exact abs_rpow_le_const_mul_exp_sq hs (by positivity) x

/-- Finiteness of all `P`-moments `E[|X₀|^s]` (`0 ≤ s`) under `D_α(S_{n₀} ‖ Z_{n₀}) < ∞`. -/
theorem integrable_abs_rpow_of_renyiDiv_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α a h : ℝ} (hα : 1 < α) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤)
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ |X 0 ω| ^ s) P :=
  (integrable_map_measure (continuous_abs.rpow_const fun _ ↦ Or.inr hs).aestronglyMeasurable
    (hX 0)).mp (h_law 0 ▸
      integrable_abs_rpow_measure_of_renyiDiv_lt_top hα hn₀ h_indep hX h_law hlat h_div hs)

/-- Finiteness of all integer `μ`-moments `∫ x^k dμ` under `D_α(S_{n₀} ‖ Z_{n₀}) < ∞`. -/
theorem integrable_pow_measure_of_renyiDiv_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α a h : ℝ} (hα : 1 < α) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤)
    (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) μ :=
  (integrable_abs_rpow_measure_of_renyiDiv_lt_top hα hn₀ h_indep hX h_law hlat h_div
    (Nat.cast_nonneg k)).mono' (by fun_prop : Continuous fun x : ℝ ↦ x ^ k).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, Real.rpow_natCast])

/-- Finiteness of all integer `P`-moments `E[X₀^k]` under `D_α(S_{n₀} ‖ Z_{n₀}) < ∞`. -/
theorem integrable_pow_of_renyiDiv_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α a h : ℝ} (hα : 1 < α) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤)
    (k : ℕ) :
    Integrable (fun ω ↦ (X 0 ω) ^ k) P :=
  (integrable_map_measure (by fun_prop : Continuous fun x : ℝ ↦
    x ^ k).aestronglyMeasurable (hX 0)).mp (h_law 0 ▸
      integrable_pow_measure_of_renyiDiv_lt_top hα hn₀ h_indep hX h_law hlat h_div k)

/-! ### 2. Uniform MGF Sub-Gaussian Bounds (`prop:sub-Gaussian-b`) -/

/-- Universal MGF constant `1 + 2 * exp(-2π² / h²) / (1 - exp(-2π² / h²))` depending only on
the lattice span `h > 0`. -/
@[expose] def subGaussianMGFConst (h : ℝ) : ℝ :=
  1 + 2 * Real.exp (-2 * Real.pi ^ 2 / h ^ 2) / (1 - Real.exp (-2 * Real.pi ^ 2 / h ^ 2))

/-- Definitional unfolding of `subGaussianMGFConst`. -/
theorem subGaussianMGFConst_def (h : ℝ) :
    subGaussianMGFConst h =
      1 + 2 * Real.exp (-2 * Real.pi ^ 2 / h ^ 2) /
        (1 - Real.exp (-2 * Real.pi ^ 2 / h ^ 2)) := rfl

/-- Lower bound `1 ≤ subGaussianMGFConst h` for `0 < h`. -/
theorem one_le_subGaussianMGFConst {h : ℝ} (hh : 0 < h) : 1 ≤ subGaussianMGFConst h := by
  have hr_lt : Real.exp (-2 * Real.pi ^ 2 / h ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by
    rw [show -2 * Real.pi ^ 2 / h ^ 2 = -(2 * Real.pi ^ 2 / h ^ 2) by ring]
    exact neg_lt_zero.mpr (by positivity))
  rw [subGaussianMGFConst_def]
  linarith [div_nonneg (mul_nonneg zero_le_two (Real.exp_pos (-2 * Real.pi ^ 2 / h ^ 2)).le)
    (sub_pos.mpr hr_lt).le]

/-- Strict positivity `0 < subGaussianMGFConst h` for `0 < h`. -/
theorem subGaussianMGFConst_pos {h : ℝ} (hh : 0 < h) : 0 < subGaussianMGFConst h :=
  zero_lt_one.trans_le (one_le_subGaussianMGFConst hh)

private lemma shifted_quantizedGaussianWeight_sum_le (a h : ℝ) (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ1 : 1 < β) (t : ℝ) :
    Summable (fun k : ℤ ↦
      quantizedGaussianWeight a h n k * Real.exp (t * β * latticePoint a h n k)) ∧
    (∑' k : ℤ, quantizedGaussianWeight a h n k * Real.exp (t * β * latticePoint a h n k)) ^
        (1 / β) ≤
      subGaussianMGFConst h * Real.exp (β * t ^ 2 / 2) := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  have hterm_eq : ∀ k : ℤ,
      quantizedGaussianWeight a h n k * Real.exp (t * β * latticePoint a h n k) =
        Real.exp (β ^ 2 * t ^ 2 / 2) *
          (latticeSpanN h n * stdGaussianPDF (latticePoint a h n k - t * β)) := fun k ↦ by
    have hexp : Real.exp (-(latticePoint a h n k ^ 2 / 2)) *
        Real.exp (t * β * latticePoint a h n k) =
        Real.exp (β ^ 2 * t ^ 2 / 2) *
          Real.exp (-((latticePoint a h n k - t * β) ^ 2 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [quantizedGaussianWeight_def, stdGaussianPDF_eq, stdGaussianPDF_eq,
      mul_assoc (latticeSpanN h n), mul_assoc (Real.sqrt (2 * Real.pi))⁻¹, hexp]
    ring
  have hsum_pdf : Summable fun k : ℤ ↦ stdGaussianPDF (latticePoint a h n k - t * β) := by
    simpa only [pow_one] using summable_stdGaussianPDF_pow_sub a (t * β) hh hn (ℓ := 1) le_rfl
  refine ⟨by simp_rw [hterm_eq]; exact (hsum_pdf.mul_left _).mul_left _, ?_⟩
  have hC_n_le : 1 + 2 * Real.exp (-2 * Real.pi ^ 2 * n / h ^ 2) /
      (1 - Real.exp (-2 * Real.pi ^ 2 * n / h ^ 2)) ≤ subGaussianMGFConst h := by
    let r : ℝ := Real.exp (-2 * Real.pi ^ 2 / h ^ 2)
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
      rw [show -2 * Real.pi ^ 2 / h ^ 2 = -(2 * Real.pi ^ 2 / h ^ 2) by ring]
      exact neg_lt_zero.mpr (by positivity))
    have hrn : Real.exp (-2 * Real.pi ^ 2 * n / h ^ 2) = r ^ n := by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hrn_le : r ^ n ≤ r := pow_le_of_le_one (Real.exp_pos _).le hr1.le (by omega)
    rw [subGaussianMGFConst_def, hrn]
    have hdiv_le : 2 * r ^ n / (1 - r ^ n) ≤ 2 * r / (1 - r) :=
      (div_le_div_iff₀ (sub_pos.mpr (hrn_le.trans_lt hr1)) (sub_pos.mpr hr1)).mpr (by nlinarith)
    linarith
  have hsum_le : ∑' k : ℤ,
      quantizedGaussianWeight a h n k * Real.exp (t * β * latticePoint a h n k) ≤
        subGaussianMGFConst h * Real.exp (β ^ 2 * t ^ 2 / 2) := by
    rw [show (∑' k : ℤ, quantizedGaussianWeight a h n k * Real.exp (t * β * latticePoint a h n k)) =
      Real.exp (β ^ 2 * t ^ 2 / 2) *
        (latticeSpanN h n * ∑' k : ℤ, stdGaussianPDF (latticePoint a h n k - t * β)) from by
      simp_rw [hterm_eq, tsum_mul_left], mul_comm (subGaussianMGFConst h)]
    exact mul_le_mul_of_nonneg_left ((sum_stdGaussianPDF_sub_le a (t * β) hh hn).trans hC_n_le)
      (Real.exp_pos _).le
  have hCpow_le : (subGaussianMGFConst h) ^ (1 / β) ≤ subGaussianMGFConst h := by
    conv_rhs => rw [← Real.rpow_one (subGaussianMGFConst h)]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_subGaussianMGFConst hh)
      ((div_le_one hβ_pos).mpr hβ1.le)
  have hexp_pow : (Real.exp (β ^ 2 * t ^ 2 / 2)) ^ (1 / β) = Real.exp (β * t ^ 2 / 2) := by
    rw [← Real.exp_mul]; congr 1; field_simp [hβ_pos.ne']
  calc (∑' k : ℤ, quantizedGaussianWeight a h n k * Real.exp (t * β * latticePoint a h n k)) ^
          (1 / β)
      ≤ (subGaussianMGFConst h * Real.exp (β ^ 2 * t ^ 2 / 2)) ^ (1 / β) :=
        Real.rpow_le_rpow (tsum_nonneg fun _ ↦ mul_nonneg (quantizedGaussianWeight_pos hh hn _).le
          (Real.exp_pos _).le) hsum_le (div_nonneg zero_le_one hβ_pos.le)
    _ = (subGaussianMGFConst h) ^ (1 / β) * (Real.exp (β ^ 2 * t ^ 2 / 2)) ^ (1 / β) :=
        Real.mul_rpow (subGaussianMGFConst_pos hh).le (Real.exp_pos _).le
    _ ≤ subGaussianMGFConst h * Real.exp (β * t ^ 2 / 2) := by
        rw [hexp_pow]; exact mul_le_mul_of_nonneg_right hCpow_le (Real.exp_pos _).le

private lemma integrable_exp_mul_normalizedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α a h : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
      (quantizedGaussianMeasure a h n) < ⊤) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * normalizedSum X n ω)) P := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hint0 := integrable_exp_mul_of_renyiDiv_lt_top hα hn h_indep hX h_law hlat h_div
  let s : ℝ := t / Real.sqrt n
  have hint_Xi : ∀ i : ℕ, Integrable (fun ω ↦ Real.exp (s * X i ω)) P := fun i ↦
    (IdentDistrib.comp ⟨hX i, hX 0, by rw [h_law i, h_law 0]⟩
      (measurable_const_mul s).exp).integrable_iff.mpr (hint0 s)
  have hind' : iIndepFun (fun i ↦ (hX i).mk (X i)) P :=
    (iIndepFun_congr (fun i ↦ (hX i).ae_eq_mk)).mp h_indep
  refine (hind'.integrable_exp_mul_sum (s := Finset.range n) (fun i ↦ (hX i).measurable_mk)
    fun i _ ↦ (hint_Xi i).congr (by filter_upwards [(hX i).ae_eq_mk] with ω hω; rw [hω])).congr
    ?_
  filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun i _ ↦
    (hX i).ae_eq_mk.symm] with ω hω
  simp only [Finset.sum_apply, normalizedSum_def]
  congr 1; dsimp only [s]; rw [Finset.sum_congr rfl hω]; ring

private lemma summable_and_mgf_normalizedSum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α a h : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
      (quantizedGaussianMeasure a h n) < ⊤) (t : ℝ) :
    Summable (fun k : ℤ ↦ sumMass P X a h n k * Real.exp (t * latticePoint a h n k)) ∧
      mgf (normalizedSum X n) P t =
        ∑' k : ℤ, sumMass P X a h n k * Real.exp (t * latticePoint a h n k) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (normalizedSumLaw P X n) :=
    isProbabilityMeasure_normalizedSumLaw hX n
  have hν_int : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (normalizedSumLaw P X n) :=
    (integrable_map_measure (by fun_prop : Continuous fun x : ℝ ↦
      Real.exp (t * x)).aestronglyMeasurable (aemeasurable_normalizedSum hX n)).mpr
      (integrable_exp_mul_normalizedSum hα hn h_indep hX h_law hlat h_div t)
  rw [← mgf_id_map (aemeasurable_normalizedSum hX n), ← normalizedSumLaw_def]
  simpa only [mgf, id_eq, latticePoint_eq_add, sumMass_def] using
    summable_and_integral_eq_tsum_of_isLatticeLaw (isLatticeLaw_normalizedSumLaw hX h_law hlat hn)
      (fun _ ↦ (Real.exp_pos _).le) hν_int

private lemma tsum_indicator_sumMass_mul_exp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n : ℕ} (hn : 1 ≤ n) (hh : 0 < h)
    {X : ℕ → Ω → ℝ}
    (hs : Summable fun k : ℤ ↦
      (sumMass P X a h n k) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1))
    (K : Set ℤ) (t : ℝ) :
    ∑' k : ℤ, K.indicator (fun k ↦ sumMass P X a h n k *
        Real.exp (t * latticePoint a h n k)) k ≤
      subGaussianMGFConst h *
        (∑' k : ℤ, K.indicator (fun k ↦ (sumMass P X a h n k) ^ α /
          (quantizedGaussianWeight a h n k) ^ (α - 1)) k) ^ (1 / α) *
        Real.exp (β * t ^ 2 / 2) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hβ1 : 1 < β := by
    rw [hβ]; exact (one_lt_div (sub_pos.mpr hα)).mpr (sub_lt_self α zero_lt_one)
  have hpq : Real.HolderConjugate α β := holderConjugate_of_one_lt hα hβ
  let u : ℤ → ℝ := K.indicator fun k ↦
    sumMass P X a h n k / (quantizedGaussianWeight a h n k) ^ (1 / β)
  let v : ℤ → ℝ := fun k ↦
    (quantizedGaussianWeight a h n k) ^ (1 / β) * Real.exp (t * latticePoint a h n k)
  have hu_pow : ∀ k : ℤ, (u k) ^ α = K.indicator (fun k ↦
      (sumMass P X a h n k) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)) k := fun k ↦ by
    by_cases hk : k ∈ K
    · simp only [u, Set.indicator_of_mem hk]
      exact div_rpow_inv_beta_rpow hα hβ measureReal_nonneg (quantizedGaussianWeight_pos hh hn k)
    · simp [u, hk, Real.zero_rpow hα_pos.ne']
  have hv_pow : ∀ k : ℤ, (v k) ^ β =
      quantizedGaussianWeight a h n k * Real.exp (t * β * latticePoint a h n k) := fun k ↦
    rpow_inv_beta_mul_exp_rpow hpq.symm.pos (quantizedGaussianWeight_pos hh hn k)
  have hq_bd := shifted_quantizedGaussianWeight_sum_le a h hh hn hβ1 t
  have hhold : ∑' k : ℤ, u k * v k ≤
      (∑' k : ℤ, (u k) ^ α) ^ (1 / α) * (∑' k : ℤ, (v k) ^ β) ^ (1 / β) :=
    Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
      (fun k ↦ Set.indicator_nonneg (fun j _ ↦ div_nonneg measureReal_nonneg
        (Real.rpow_nonneg (quantizedGaussianWeight_pos hh hn j).le _)) k)
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (quantizedGaussianWeight_pos hh hn k).le _)
        (Real.exp_pos _).le)
      ((hs.indicator K).congr fun k ↦ (hu_pow k).symm) (hq_bd.1.congr fun k ↦ (hv_pow k).symm)
  have huv : ∑' k : ℤ, u k * v k = ∑' k : ℤ, K.indicator
      (fun k ↦ sumMass P X a h n k * Real.exp (t * latticePoint a h n k)) k :=
    tsum_congr fun k ↦ by
      by_cases hk : k ∈ K
      · simp only [u, v, Set.indicator_of_mem hk]
        rw [← mul_assoc, div_mul_cancel₀ _
          (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).ne']
      · simp [u, hk]
  have hη_nn : 0 ≤ (∑' k : ℤ, K.indicator (fun k ↦ (sumMass P X a h n k) ^ α /
      (quantizedGaussianWeight a h n k) ^ (α - 1)) k) ^ (1 / α) :=
    Real.rpow_nonneg (tsum_nonneg fun k ↦ Set.indicator_nonneg (fun j _ ↦
      div_nonneg (Real.rpow_nonneg measureReal_nonneg _)
        (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn j) _).le) k) _
  rw [huv, show (∑' k : ℤ, (u k) ^ α) = ∑' k : ℤ, K.indicator (fun k ↦
      (sumMass P X a h n k) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)) k from
    tsum_congr hu_pow] at hhold
  calc ∑' k : ℤ, K.indicator (fun k ↦ sumMass P X a h n k *
          Real.exp (t * latticePoint a h n k)) k
      ≤ _ * (∑' k : ℤ, (v k) ^ β) ^ (1 / β) := hhold
    _ ≤ _ * (subGaussianMGFConst h * Real.exp (β * t ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (by simpa only [hv_pow] using hq_bd.2) hη_nn
    _ = _ := by ring

private lemma mgf_X0_pow_eq_mgf_normalizedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (mgf (X 0) P t) ^ n = mgf (normalizedSum X n) P (t * Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod : ∏ i ∈ Finset.range n, mgf (X i) P t = (mgf (X 0) P t) ^ n := by
    rw [Finset.prod_congr rfl fun i _ ↦
        congrFun (mgf_congr_identDistrib ⟨hX i, hX 0, by rw [h_law i, h_law 0]⟩) t,
      Finset.prod_const, Finset.card_range]
  rw [← hprod, ← h_indep.mgf_sum₀ hX (Finset.range n)]
  simp only [mgf, Finset.sum_apply, normalizedSum_def]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by field_simp [(Real.sqrt_pos.mpr hn_pos).ne'])

/-- **Uniform MGF sub-Gaussian bounds (`prop:sub-Gaussian-b`)**: for every `h > 0`, there exists
`C > 0` depending only on `h` such that for any i.i.d. lattice variables `X` on `a + ℤ * h`,
`α > 1`, `β = α / (α - 1)`, `n ≥ 1` with `D_α(S_n ‖ Z_n) < ∞`, and every `t ∈ ℝ`, both
`exp(t S_n)` and `exp(t X₀)` are `P`-integrable and satisfy
`mgf S_n P t ≤ C * A_{n,α}^{1/α} * exp(β t^2 / 2)` and
`mgf X₀ P t ≤ (C * A_{n,α}^{1/α})^{1/n} * exp(β t^2 / 2)`. -/
theorem prop_subGaussian_b {h : ℝ} (hh : 0 < h) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α β a : ℝ},
      1 < α → β = α / (α - 1) → ∀ {n : ℕ}, 1 ≤ n → ∀ {X : ℕ → Ω → ℝ},
      iIndepFun X P → (∀ i, AEMeasurable (X i) P) →
      ∀ {μ : Measure ℝ}, (∀ i, P.map (X i) = μ) → IsLatticeLaw μ a h →
      renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
        (quantizedGaussianMeasure a h n) < ⊤ →
      ∀ t : ℝ,
        Integrable (fun ω ↦ Real.exp (t * normalizedSum X n ω)) P ∧
        Integrable (fun ω ↦ Real.exp (t * X 0 ω)) P ∧
        mgf (normalizedSum X n) P t ≤
          C * (renyiSumA P X a h n α) ^ (1 / α) * Real.exp (β * t ^ 2 / 2) ∧
        mgf (X 0) P t ≤
          (C * (renyiSumA P X a h n α) ^ (1 / α)) ^ (1 / (n : ℝ)) * Real.exp (β * t ^ 2 / 2) := by
  refine ⟨subGaussianMGFConst h, subGaussianMGFConst_pos hh, fun {Ω} _ {P} {α β a} hα hβ {n} hn
    {X} h_indep hX {μ} h_law hlat h_div t ↦ ?_⟩
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (normalizedSumLaw P X n) :=
    isProbabilityMeasure_normalizedSumLaw hX n
  have hs : Summable fun k : ℤ ↦
      (sumMass P X a h n k) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1) := by
    simpa only [sumMass_def] using (renyiDiv_lt_top_iff_summable hh hn
      (isLatticeLaw_normalizedSumLaw hX h_law hlat hn) hα).mp h_div
  have hSn_bd : ∀ u : ℝ, mgf (normalizedSum X n) P u ≤
      subGaussianMGFConst h * (renyiSumA P X a h n α) ^ (1 / α) * Real.exp (β * u ^ 2 / 2) := by
    intro u
    rw [(summable_and_mgf_normalizedSum_eq hα hn h_indep hX h_law hlat h_div u).2]
    simpa only [Set.indicator_univ, ← renyiSumA_def] using
      tsum_indicator_sumMass_mul_exp_le hα hβ hn hh hs Set.univ u
  refine ⟨integrable_exp_mul_normalizedSum hα hn h_indep hX h_law hlat h_div t,
    integrable_exp_mul_of_renyiDiv_lt_top hα hn h_indep hX h_law hlat h_div t, hSn_bd t, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbd := hSn_bd (t * Real.sqrt n)
  rw [← mgf_X0_pow_eq_mgf_normalizedSum h_indep hX h_law hn t] at hbd
  have hrhs_nn : 0 ≤ subGaussianMGFConst h * (renyiSumA P X a h n α) ^ (1 / α) :=
    mul_nonneg (subGaussianMGFConst_pos hh).le (Real.rpow_nonneg (by
      rw [renyiSumA_def]
      exact tsum_nonneg fun k ↦ div_nonneg (Real.rpow_nonneg measureReal_nonneg _)
        (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).le) _)
  have hexp_eq : (Real.exp (β * (t * Real.sqrt n) ^ 2 / 2)) ^ (1 / (n : ℝ)) =
      Real.exp (β * t ^ 2 / 2) := by
    rw [← Real.exp_mul]; congr 1; rw [mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  calc mgf (X 0) P t
      = ((mgf (X 0) P t) ^ n) ^ (1 / (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul mgf_nonneg, mul_one_div_cancel hn_pos.ne',
          Real.rpow_one]
    _ ≤ (subGaussianMGFConst h * (renyiSumA P X a h n α) ^ (1 / α) *
          Real.exp (β * (t * Real.sqrt n) ^ 2 / 2)) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg mgf_nonneg n) hbd (div_nonneg zero_le_one hn_pos.le)
    _ = (subGaussianMGFConst h * (renyiSumA P X a h n α) ^ (1 / α)) ^ (1 / (n : ℝ)) *
          Real.exp (β * t ^ 2 / 2) := by
        rw [Real.mul_rpow hrhs_nn (Real.exp_pos _).le, hexp_eq]

/-! ### 3. Large-`t` Sub-Gaussian Decay (`prop:sub-Gaussian-large t`) -/

private lemma card_lattice_Ioc_le (x₀ δ M : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M) :
    let s : Finset ℤ := Finset.Icc (⌊-x₀ / δ⌋ + 1) ⌊(M - x₀) / δ⌋
    (∀ k : ℤ, (0 < x₀ + (k : ℝ) * δ ∧ x₀ + (k : ℝ) * δ ≤ M) ↔ k ∈ s) ∧
      δ * (s.card : ℝ) ≤ M + δ := by
  intro s
  have hmem : ∀ k : ℤ, (0 < x₀ + (k : ℝ) * δ ∧ x₀ + (k : ℝ) * δ ≤ M) ↔ k ∈ s := fun k ↦ by
    rw [Finset.mem_Icc]
    have h1 : 0 < x₀ + (k : ℝ) * δ ↔ ⌊-x₀ / δ⌋ + 1 ≤ k := by
      have hdiv : 0 < x₀ + (k : ℝ) * δ ↔ -x₀ / δ < (k : ℝ) := by
        rw [div_lt_iff₀ hδ]; constructor <;> intro h <;> linarith
      rw [hdiv, ← Int.floor_lt]; omega
    have h2 : x₀ + (k : ℝ) * δ ≤ M ↔ k ≤ ⌊(M - x₀) / δ⌋ := by
      rw [Int.le_floor, le_div_iff₀ hδ]; constructor <;> intro h <;> linarith
    exact and_congr h1 h2
  refine ⟨hmem, ?_⟩
  by_cases hLU : ⌊-x₀ / δ⌋ + 1 ≤ ⌊(M - x₀) / δ⌋
  · have hnn : (0 : ℤ) ≤ ⌊(M - x₀) / δ⌋ + 1 - (⌊-x₀ / δ⌋ + 1) := by omega
    have hcard : (s.card : ℝ) = (⌊(M - x₀) / δ⌋ : ℝ) - (⌊-x₀ / δ⌋ : ℝ) := by
      dsimp only [s]; rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]
      push_cast; ring
    have hU : (⌊(M - x₀) / δ⌋ : ℝ) ≤ (M - x₀) / δ := Int.floor_le _
    have hL : -x₀ / δ - 1 < (⌊-x₀ / δ⌋ : ℝ) := Int.sub_one_lt_floor _
    have hsub : (M - x₀) / δ - (-x₀ / δ - 1) = M / δ + 1 := by rw [sub_div, neg_div]; ring
    calc δ * (s.card : ℝ) ≤ δ * (M / δ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = M + δ := by field_simp [hδ.ne']
  · dsimp only [s]; rw [Finset.Icc_eq_empty hLU, Finset.card_empty, Nat.cast_zero, mul_zero]
    linarith

private lemma tendsto_tsum_tail_gt_zero {a : ℤ → ℝ} (ha_nn : ∀ k, 0 ≤ a k) (ha_sum : Summable a)
    (x : ℤ → ℝ) :
    Tendsto (fun M : ℝ ↦ ∑' k : ℤ, Set.indicator {k : ℤ | M < x k} a k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhas := ha_sum.hasSum
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
  obtain ⟨F, hF⟩ := hhas ε hε
  have hF_bd : ∑' k : ℤ, (F : Set ℤ)ᶜ.indicator a k < ε := by
    have hspec := hF F le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (Summable.sum_le_tsum F (fun k _ ↦ ha_nn k) ha_sum))] at hspec
    have hadd := (ha_sum.indicator (F : Set ℤ)).tsum_add (ha_sum.indicator (F : Set ℤ)ᶜ)
    have hsum_ind : (∑' k : ℤ, ((F : Set ℤ).indicator a k + (F : Set ℤ)ᶜ.indicator a k)) =
        ∑' k : ℤ, a k := tsum_congr fun k ↦ by
      by_cases hk : k ∈ (F : Set ℤ) <;> simp [hk]
    rw [hsum_ind] at hadd
    have hfin : ∑' k : ℤ, (F : Set ℤ).indicator a k = ∑ k ∈ F, a k := by
      rw [tsum_eq_sum (s := F) fun k hk ↦ Set.indicator_of_notMem hk a]
      exact Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem hk a
    linarith [hadd, hfin]
  let M₀ : ℝ := if hFn : F.Nonempty then F.sup' hFn x else 0
  refine ⟨M₀, fun M hM ↦ ?_⟩
  have hsub : ∀ k : ℤ, {k : ℤ | M < x k}.indicator a k ≤ (F : Set ℤ)ᶜ.indicator a k := fun k ↦ by
    by_cases hk : M < x k
    · have hkF : k ∉ F := fun hkF ↦ by
        have hle : x k ≤ M₀ := by
          dsimp only [M₀]; split_ifs with hFn
          · exact Finset.le_sup' x hkF
          · exact False.elim (hFn ⟨k, hkF⟩)
        linarith
      rw [Set.indicator_of_mem hk, Set.indicator_of_mem hkF]
    · rw [Set.indicator_of_notMem hk]; exact Set.indicator_nonneg (fun _ _ ↦ ha_nn _) _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k ↦
    Set.indicator_nonneg (fun _ _ ↦ ha_nn _) k)]
  exact ((ha_sum.indicator _).tsum_le_tsum hsub (ha_sum.indicator _)).trans_lt hF_bd

private lemma tendsto_rpow_linear_mul_exp_neg_sq {β δ : ℝ} (hβ1 : 1 < β) (hδ : 0 < δ) :
    Tendsto (fun t : ℝ ↦ (β * t / 2 + δ) ^ (1 / β) * Real.exp (-β * t ^ 2 / 8)) atTop (𝓝 0) := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  let K : ℝ := 8 * (1 + δ + β / 2) / β
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_inv_atTop_zero.const_mul K) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hpos : 0 ≤ β * t / 2 + δ := by positivity
    have hpow_le : (β * t / 2 + δ) ^ (1 / β) ≤ 1 + (β * t / 2 + δ) := by
      by_cases h1 : β * t / 2 + δ ≤ 1
      · linarith [Real.rpow_le_one hpos h1 (div_nonneg zero_le_one hβ_pos.le)]
      · have hr := Real.rpow_le_rpow_of_exponent_le (not_le.mp h1).le
          ((div_le_one hβ_pos).mpr hβ1.le)
        rw [Real.rpow_one] at hr; linarith
    have hexp_le : Real.exp (-β * t ^ 2 / 8) ≤ (β * t ^ 2 / 8)⁻¹ := by
      have hu : β * t ^ 2 / 8 ≤ Real.exp (β * t ^ 2 / 8) := by
        linarith [Real.add_one_le_exp (β * t ^ 2 / 8)]
      rw [show -β * t ^ 2 / 8 = -(β * t ^ 2 / 8) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) hu
    calc (β * t / 2 + δ) ^ (1 / β) * Real.exp (-β * t ^ 2 / 8)
        ≤ (1 + δ + β / 2) * t * (β * t ^ 2 / 8)⁻¹ :=
          mul_le_mul (hpow_le.trans (by nlinarith)) hexp_le (Real.exp_pos _).le (by positivity)
      _ = K * t⁻¹ := by dsimp only [K]; field_simp [hβ_pos.ne', (by linarith : t ≠ 0)]

private lemma tsum_Ioc_sumMass_mul_exp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n : ℕ} (hn : 1 ≤ n) (hh : 0 < h)
    {X : ℕ → Ω → ℝ}
    (hs : Summable fun k : ℤ ↦
      (sumMass P X a h n k) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1))
    {t : ℝ} (ht : 0 < t) :
    ∑' k : ℤ, {k : ℤ | 0 < latticePoint a h n k ∧ latticePoint a h n k ≤ β * t / 2}.indicator
        (fun k ↦ sumMass P X a h n k * Real.exp (t * latticePoint a h n k)) k ≤
      (renyiSumA P X a h n α) ^ (1 / α) * (β * t / 2 + latticeSpanN h n) ^ (1 / β) *
        Real.exp (3 * β * t ^ 2 / 8) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hβ_pos : 0 < β := by rw [hβ]; exact div_pos hα_pos (sub_pos.mpr hα)
  have hpq : Real.HolderConjugate α β := holderConjugate_of_one_lt hα hβ
  let x : ℤ → ℝ := latticePoint a h n
  let q : ℤ → ℝ := quantizedGaussianWeight a h n
  let p : ℤ → ℝ := sumMass P X a h n
  let δ : ℝ := latticeSpanN h n
  have hδ_pos : 0 < δ := latticeSpanN_pos hh hn
  let x₀ : ℝ := (n : ℝ) * a / Real.sqrt n
  have hx_eq : ∀ k : ℤ, x k = x₀ + (k : ℝ) * δ := fun k ↦ latticePoint_eq_add a h n k
  have hcard := card_lattice_Ioc_le x₀ δ (β * t / 2) hδ_pos (by positivity)
  let S : Finset ℤ := Finset.Icc (⌊-x₀ / δ⌋ + 1) ⌊(β * t / 2 - x₀) / δ⌋
  have hK_eq : {k : ℤ | 0 < x k ∧ x k ≤ β * t / 2} = (S : Set ℤ) := by
    ext k; simpa only [S, Set.mem_ofPred_eq, Finset.mem_coe, hx_eq] using hcard.1 k
  let f : ℤ → ℝ := fun k ↦ p k * Real.exp (t * x k)
  rw [tsum_eq_sum (s := S) fun k hk ↦ Set.indicator_of_notMem (by rwa [hK_eq]) f,
    Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem (by rwa [hK_eq]) f]
  let u : ℤ → ℝ := fun k ↦ p k / (q k) ^ (1 / β)
  let v : ℤ → ℝ := fun k ↦ (q k) ^ (1 / β) * Real.exp (t * x k)
  have huv : ∑ k ∈ S, u k * v k = ∑ k ∈ S, f k := Finset.sum_congr rfl fun k _ ↦ by
    dsimp only [u, v, f]
    rw [← mul_assoc, div_mul_cancel₀ _
      (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).ne']
  have hu_bd : (∑ k ∈ S, |u k| ^ α) ^ (1 / α) ≤ (renyiSumA P X a h n α) ^ (1 / α) := by
    have hu_eq : ∀ k : ℤ, |u k| ^ α = (p k) ^ α / (q k) ^ (α - 1) := fun k ↦ by
      have hq_pos := quantizedGaussianWeight_pos (a := a) hh hn k
      dsimp only [u, p, q]
      have hp_nn : 0 ≤ sumMass P X a h n k := measureReal_nonneg
      rw [abs_of_nonneg (div_nonneg hp_nn (Real.rpow_nonneg hq_pos.le _))]
      exact div_rpow_inv_beta_rpow hα hβ hp_nn hq_pos
    simp_rw [hu_eq]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ div_nonneg
      (Real.rpow_nonneg measureReal_nonneg _)
      (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).le) ?_
      (div_nonneg zero_le_one hα_pos.le)
    rw [renyiSumA_def]
    exact Summable.sum_le_tsum S (fun k _ ↦ div_nonneg (Real.rpow_nonneg measureReal_nonneg _)
      (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).le) hs
  have hv_bd : (∑ k ∈ S, |v k| ^ β) ^ (1 / β) ≤
      (β * t / 2 + δ) ^ (1 / β) * Real.exp (3 * β * t ^ 2 / 8) := by
    have h2pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
    have hterm : ∀ k ∈ S, |v k| ^ β ≤ δ * Real.exp (3 * β ^ 2 * t ^ 2 / 8) := fun k hk ↦ by
      have hk2 : 0 < x k ∧ x k ≤ β * t / 2 := by
        simpa only [← hx_eq k] using (hcard.1 k).mpr hk
      have hq_pos := quantizedGaussianWeight_pos (a := a) hh hn k
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hq_pos.le _) (Real.exp_pos _).le),
        rpow_inv_beta_mul_exp_rpow hβ_pos hq_pos]
      change δ * stdGaussianPDF (x k) * Real.exp (t * β * x k) ≤ _
      rw [stdGaussianPDF_eq, mul_assoc δ, mul_assoc _ (Real.exp _), ← Real.exp_add]
      have hquad : -(x k ^ 2 / 2) + t * β * x k ≤ 3 * β ^ 2 * t ^ 2 / 8 := by
        have hfac : 0 ≤ (x k - β * t / 2) * (x k - 3 * β * t / 2) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith [hk2.2])
            (by linarith [hk2.2, ht, hβ_pos])
        linarith
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_of_le_one_right hδ_pos.le (inv_le_one_of_one_le₀ h2pi))
        (Real.exp_le_exp.mpr hquad) (Real.exp_pos _).le hδ_pos.le
    have hv_sum : ∑ k ∈ S, |v k| ^ β ≤ (β * t / 2 + δ) * Real.exp (3 * β ^ 2 * t ^ 2 / 8) :=
      (Finset.sum_le_sum hterm).trans (by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (S.card : ℝ) δ]
        exact mul_le_mul_of_nonneg_right hcard.2 (Real.exp_pos _).le)
    have hexp_pow : (Real.exp (3 * β ^ 2 * t ^ 2 / 8)) ^ (1 / β) =
        Real.exp (3 * β * t ^ 2 / 8) := by
      rw [← Real.exp_mul]; congr 1; field_simp [hβ_pos.ne']
    calc (∑ k ∈ S, |v k| ^ β) ^ (1 / β)
        ≤ ((β * t / 2 + δ) * Real.exp (3 * β ^ 2 * t ^ 2 / 8)) ^ (1 / β) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            hv_sum (div_nonneg zero_le_one hβ_pos.le)
      _ = (β * t / 2 + δ) ^ (1 / β) * Real.exp (3 * β * t ^ 2 / 8) := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, hexp_pow]
  have hA_nn : 0 ≤ (renyiSumA P X a h n α) ^ (1 / α) := Real.rpow_nonneg (by
    rw [renyiSumA_def]; exact tsum_nonneg fun k ↦ div_nonneg
      (Real.rpow_nonneg measureReal_nonneg _)
      (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).le) _
  calc ∑ k ∈ S, f k
      ≤ (∑ k ∈ S, |u k| ^ α) ^ (1 / α) * (∑ k ∈ S, |v k| ^ β) ^ (1 / β) := by
        rw [← huv]; exact Real.inner_le_Lp_mul_Lq S u v hpq
    _ ≤ (renyiSumA P X a h n α) ^ (1 / α) *
          ((β * t / 2 + δ) ^ (1 / β) * Real.exp (3 * β * t ^ 2 / 8)) :=
        mul_le_mul hu_bd hv_bd (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) _) hA_nn
    _ = _ := by ring

private lemma tendsto_mgf_normalizedSum_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n : ℕ} (hn : 1 ≤ n)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
      (quantizedGaussianMeasure a h n) < ⊤) :
    Tendsto (fun t : ℝ ↦ mgf (normalizedSum X n) P t * Real.exp (-β * t ^ 2 / 2))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (normalizedSumLaw P X n) :=
    isProbabilityMeasure_normalizedSumLaw hX n
  have hh : 0 < h := hlat.pos_span
  have hβ_pos : 0 < β := by rw [hβ]; exact div_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)
  have hβ1 : 1 < β := by
    rw [hβ]; exact (one_lt_div (sub_pos.mpr hα)).mpr (sub_lt_self α zero_lt_one)
  have hlat_S := isLatticeLaw_normalizedSumLaw hX h_law hlat hn
  have hs : Summable fun k : ℤ ↦
      (sumMass P X a h n k) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1) := by
    simpa only [sumMass_def] using (renyiDiv_lt_top_iff_summable hh hn hlat_S hα).mp h_div
  let x : ℤ → ℝ := latticePoint a h n
  let q : ℤ → ℝ := quantizedGaussianWeight a h n
  let p : ℤ → ℝ := sumMass P X a h n
  let δ : ℝ := latticeSpanN h n
  let η : ℝ → ℝ := fun t ↦
    (∑' k : ℤ, Set.indicator {k : ℤ | β * t / 2 < x k}
      (fun k ↦ (p k) ^ α / (q k) ^ (α - 1)) k) ^ (1 / α)
  let bnd : ℝ → ℝ := fun t ↦
    Real.exp (-β * t ^ 2 / 2) + (renyiSumA P X a h n α) ^ (1 / α) *
      ((β * t / 2 + δ) ^ (1 / β) * Real.exp (-β * t ^ 2 / 8)) + subGaussianMGFConst h * η t
  have h_η_lim : Tendsto η atTop (𝓝 0) := by
    have htail := tendsto_tsum_tail_gt_zero
      (fun k ↦ div_nonneg (Real.rpow_nonneg measureReal_nonneg _)
        (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _).le) hs x
    have hlin : Tendsto (fun t : ℝ ↦ β * t / 2) atTop atTop :=
      (tendsto_id.const_mul_atTop (by positivity : 0 < β / 2)).congr fun t ↦ by
        dsimp only [id]; ring
    have hrpow : Tendsto (fun u : ℝ ↦ u ^ (1 / α)) (𝓝 0) (𝓝 0) := by
      conv_rhs => rw [← Real.zero_rpow (by positivity : (1 / α : ℝ) ≠ 0)]
      exact (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / α)).continuousAt.tendsto
    exact hrpow.comp (htail.comp hlin)
  have h_bnd_lim : Tendsto bnd atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-β * t ^ 2 / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.mpr (by positivity : 0 < β / 2))
        (tendsto_pow_atTop two_ne_zero)).congr fun t ↦ by ring)
    simpa [bnd] using (h1.add ((tendsto_rpow_linear_mul_exp_neg_sq hβ1
      (latticeSpanN_pos hh hn)).const_mul ((renyiSumA P X a h n α) ^ (1 / α)))).add
      (h_η_lim.const_mul (subGaussianMGFConst h))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_bnd_lim
    (Eventually.of_forall fun _ ↦ mul_nonneg mgf_nonneg (Real.exp_pos _).le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hsum_f := summable_and_mgf_normalizedSum_eq hα hn h_indep hX h_law hlat h_div t
  let K₁ : Set ℤ := {k : ℤ | x k ≤ 0}
  let K₂ : Set ℤ := {k : ℤ | 0 < x k ∧ x k ≤ β * t / 2}
  let K₃ : Set ℤ := {k : ℤ | β * t / 2 < x k}
  let f : ℤ → ℝ := fun k ↦ p k * Real.exp (t * x k)
  have hf_sum : Summable f := hsum_f.1
  have htsum_split : ∑' k : ℤ, f k =
      (∑' k : ℤ, K₁.indicator f k) + (∑' k : ℤ, K₂.indicator f k) +
        (∑' k : ℤ, K₃.indicator f k) := by
    have hsplit : ∀ k : ℤ, f k = K₁.indicator f k + (K₂.indicator f k + K₃.indicator f k) := by
      intro k; by_cases h1 : x k ≤ 0
      · have hk2 : k ∉ K₂ := fun hk2 ↦ (not_lt_of_ge h1) (Set.mem_ofPred_eq.mp hk2).1
        have hk3 : k ∉ K₃ := fun hgt ↦ (not_lt_of_ge (h1.trans (by positivity))) hgt
        rw [Set.indicator_of_mem (show k ∈ K₁ from h1), Set.indicator_of_notMem hk2,
          Set.indicator_of_notMem hk3]; ring
      · by_cases h2 : x k ≤ β * t / 2
        · have hk2 : k ∈ K₂ := ⟨lt_of_not_ge h1, h2⟩
          have hk3 : k ∉ K₃ := fun hgt ↦ (not_lt_of_ge h2) hgt
          rw [Set.indicator_of_notMem (show k ∉ K₁ from h1), Set.indicator_of_mem hk2,
            Set.indicator_of_notMem hk3]; ring
        · have hk2 : k ∉ K₂ := fun hk2 ↦ h2 (Set.mem_ofPred_eq.mp hk2).2
          rw [Set.indicator_of_notMem (show k ∉ K₁ from h1), Set.indicator_of_notMem hk2,
            Set.indicator_of_mem (show k ∈ K₃ from lt_of_not_ge h2)]; ring
    rw [tsum_congr hsplit, (hf_sum.indicator K₁).tsum_add
      ((hf_sum.indicator K₂).add (hf_sum.indicator K₃)),
      (hf_sum.indicator K₂).tsum_add (hf_sum.indicator K₃), ← add_assoc]
  have hI₁ : ∑' k : ℤ, K₁.indicator f k ≤ 1 := by
    have hp_sum : Summable p := hlat_S.hasSum_measureReal_singleton.summable.congr fun k ↦ by
      dsimp only [p]; rw [sumMass_def, latticePoint_eq_add]
    have hp_one : ∑' k : ℤ, p k = 1 := by
      simpa only [p, sumMass_def, latticePoint_eq_add] using
        hlat_S.tsum_measureReal_singleton_eq_one
    have hle : ∀ k : ℤ, K₁.indicator f k ≤ p k := fun k ↦ by
      by_cases hk : k ∈ K₁
      · rw [Set.indicator_of_mem hk]
        exact mul_le_of_le_one_right measureReal_nonneg
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le hk))
      · rw [Set.indicator_of_notMem hk]; exact measureReal_nonneg
    exact ((hf_sum.indicator K₁).tsum_le_tsum hle hp_sum).trans_eq hp_one
  have hI₂ := tsum_Ioc_sumMass_mul_exp_le hα hβ hn hh hs ht
  have hI₃ := tsum_indicator_sumMass_mul_exp_le hα hβ hn hh hs K₃ t
  have hexp_mul1 : Real.exp (3 * β * t ^ 2 / 8) * Real.exp (-β * t ^ 2 / 2) =
      Real.exp (-β * t ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring
  have hexp_mul2 : Real.exp (β * t ^ 2 / 2) * Real.exp (-β * t ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show β * t ^ 2 / 2 + -β * t ^ 2 / 2 = 0 by ring, Real.exp_zero]
  calc mgf (normalizedSum X n) P t * Real.exp (-β * t ^ 2 / 2)
      = ((∑' k : ℤ, K₁.indicator f k) + (∑' k : ℤ, K₂.indicator f k) +
          (∑' k : ℤ, K₃.indicator f k)) * Real.exp (-β * t ^ 2 / 2) := by
          rw [hsum_f.2, show (∑' k : ℤ, sumMass P X a h n k *
            Real.exp (t * latticePoint a h n k)) = ∑' k : ℤ, f k from rfl, htsum_split]
    _ ≤ (1 + (renyiSumA P X a h n α) ^ (1 / α) * (β * t / 2 + δ) ^ (1 / β) *
            Real.exp (3 * β * t ^ 2 / 8) +
          subGaussianMGFConst h * η t * Real.exp (β * t ^ 2 / 2)) *
          Real.exp (-β * t ^ 2 / 2) := by gcongr
    _ = bnd t := by
          dsimp only [bnd]
          rw [add_mul, add_mul, one_mul, mul_assoc ((renyiSumA P X a h n α) ^ (1 / α) * _),
            hexp_mul1, mul_assoc (subGaussianMGFConst h * η t), hexp_mul2, mul_one, mul_assoc]

/-- **Large-`t` sub-Gaussian decay (`prop:sub-Gaussian-large t`)**: if `α > 1`,
`β = α / (α - 1)`, `1 ≤ n`, and i.i.d. lattice random variables `X` on `a + ℤ * h` satisfy
`D_α(S_n ‖ Z_n) < ∞`, then `mgf S_n P t * exp(-β t^2 / 2) → 0` and
`mgf X₀ P t * exp(-β t^2 / 2) → 0` as `|t| → ∞` (`cocompact ℝ`). -/
theorem prop_subGaussian_large_t {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n : ℕ} (hn : 1 ≤ n)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
      (quantizedGaussianMeasure a h n) < ⊤) :
    Tendsto (fun t : ℝ ↦ mgf (normalizedSum X n) P t * Real.exp (-β * t ^ 2 / 2))
        (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ mgf (X 0) P t * Real.exp (-β * t ^ 2 / 2))
        (cocompact ℝ) (𝓝 0) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (normalizedSumLaw P X n) :=
    isProbabilityMeasure_normalizedSumLaw hX n
  have hh : 0 < h := hlat.pos_span
  have hS_top := tendsto_mgf_normalizedSum_atTop hα hβ hn h_indep hX h_law hlat h_div
  have hS_bot :
      Tendsto (fun t : ℝ ↦ mgf (normalizedSum X n) P t * Real.exp (-β * t ^ 2 / 2))
        atBot (𝓝 0) := by
    let Y : ℕ → Ω → ℝ := fun i ω ↦ -(X i ω)
    have hY_indep : iIndepFun Y P := h_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
    have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hX i).neg
    have hY_law : ∀ i, P.map (Y i) = μ.map Neg.neg := fun i ↦ by
      rw [← h_law i]
      exact (AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable (hX i)).symm
    have hY_lat : IsLatticeLaw (μ.map Neg.neg) (-a) h := isLatticeLaw_neg hlat
    have hSn_Y : normalizedSum Y n = -(normalizedSum X n) := by
      ext ω; simp only [Pi.neg_apply, normalizedSum_def, Y, Finset.sum_neg_distrib, neg_div]
    have hmass_Y : ∀ k : ℤ, sumMass P Y (-a) h n k = sumMass P X a h n (-k) := fun k ↦ by
      rw [sumMass_eq_prob hY_meas, sumMass_eq_prob hX, hSn_Y, latticePoint_neg]
      congr 2; ext ω; simp [neg_inj]
    have hs_X := (renyiDiv_lt_top_iff_summable hh hn
      (isLatticeLaw_normalizedSumLaw hX h_law hlat hn) hα).mp h_div
    have hs_Y : Summable fun k : ℤ ↦
        ((normalizedSumLaw P Y n).real {latticePoint (-a) h n k}) ^ α /
          (quantizedGaussianWeight (-a) h n k) ^ (α - 1) := by
      refine (hs_X.comp_injective (Equiv.neg ℤ).injective).congr fun k ↦ ?_
      simp only [Function.comp_apply, Equiv.neg_apply, ← sumMass_def, hmass_Y,
        quantizedGaussianWeight_neg]
    have : IsProbabilityMeasure (normalizedSumLaw P Y n) :=
      isProbabilityMeasure_normalizedSumLaw hY_meas n
    have h_div_Y : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P Y n)
        (quantizedGaussianMeasure (-a) h n) < ⊤ :=
      (renyiDiv_lt_top_iff_summable hh hn
        (isLatticeLaw_normalizedSumLaw hY_meas hY_law hY_lat hn) hα).mpr hs_Y
    have hY_top := tendsto_mgf_normalizedSum_atTop hα hβ hn hY_indep hY_meas hY_law hY_lat h_div_Y
    refine (hY_top.comp tendsto_neg_atBot_atTop).congr fun t ↦ ?_
    simp only [Function.comp_apply, hSn_Y, mgf_neg, neg_neg, neg_sq]
  have hS_co :
      Tendsto (fun t : ℝ ↦ mgf (normalizedSum X n) P t * Real.exp (-β * t ^ 2 / 2))
        (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop]; exact hS_bot.sup hS_top
  refine ⟨hS_co, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have h_eq : ∀ t : ℝ, mgf (X 0) P t * Real.exp (-β * t ^ 2 / 2) =
      (mgf (normalizedSum X n) P (t * Real.sqrt n) *
        Real.exp (-β * (t * Real.sqrt n) ^ 2 / 2)) ^ (1 / (n : ℝ)) := fun t ↦ by
    have hnn : 0 ≤ mgf (X 0) P t * Real.exp (-β * t ^ 2 / 2) :=
      mul_nonneg mgf_nonneg (Real.exp_pos _).le
    rw [← mgf_X0_pow_eq_mgf_normalizedSum h_indep hX h_law hn t,
      show -β * (t * Real.sqrt n) ^ 2 / 2 = (n : ℝ) * (-β * t ^ 2 / 2) by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring,
      Real.exp_nat_mul, ← mul_pow,
      ← Real.rpow_natCast (mgf (X 0) P t * Real.exp (-β * t ^ 2 / 2)) n,
      ← Real.rpow_mul hnn, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  simp_rw [h_eq]
  have hrpow : Tendsto (fun u : ℝ ↦ u ^ (1 / (n : ℝ))) (𝓝 0) (𝓝 0) := by
    conv_rhs => rw [← Real.zero_rpow (by positivity : (1 / (n : ℝ)) ≠ 0)]
    exact (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / (n : ℝ))).continuousAt.tendsto
  exact hrpow.comp (hS_co.comp (Filter.tendsto_cocompact_mul_right₀ hsqn_ne))

/-! ### 4. Single Lattice Random Variable Versions (`remark-Proposition4.1-4.3`) -/

/-- Identification of the `n = 1` quantized Gaussian measure on `(n * a / √n) + ℤ * δ_n`
with `quantizedGaussianMeasure a h n`. -/
theorem quantizedGaussianMeasure_one_latticePoint (a h : ℝ) (n : ℕ) :
    quantizedGaussianMeasure ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n) 1 =
      quantizedGaussianMeasure a h n := by
  have hpt : ∀ k : ℤ, latticePoint ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n) 1 k =
      latticePoint a h n k := fun k ↦ by rw [latticePoint_one, ← latticePoint_eq_add]
  have hwt : ∀ k : ℤ, quantizedGaussianWeight ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n) 1 k =
      quantizedGaussianWeight a h n k := fun k ↦ by
    rw [quantizedGaussianWeight_def, quantizedGaussianWeight_def, latticeSpanN_one, hpt k]
  have hQ : quantizedGaussianMassSum ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n) 1 =
      quantizedGaussianMassSum a h n := by
    rw [quantizedGaussianMassSum_def, quantizedGaussianMassSum_def]; exact tsum_congr hwt
  rw [quantizedGaussianMeasure_def, quantizedGaussianMeasure_def]
  congr 1; funext k; rw [hwt k, hQ, hpt k]

/-- Identification of the `n = 1` Rényi sum `latticeRenyiSumA` on `(n * a / √n) + ℤ * δ_n`
with `latticeRenyiSumA ν a h n α`. -/
theorem latticeRenyiSumA_one_latticePoint (ν : Measure ℝ) (a h : ℝ) (n : ℕ) (α : ℝ) :
    latticeRenyiSumA ν ((n : ℝ) * a / Real.sqrt n) (latticeSpanN h n) 1 α =
      latticeRenyiSumA ν a h n α := by
  rw [latticeRenyiSumA_def, latticeRenyiSumA_def]
  refine tsum_congr fun k ↦ ?_
  rw [latticePoint_one, ← latticePoint_eq_add, quantizedGaussianWeight_def,
    quantizedGaussianWeight_def, latticeSpanN_one, latticePoint_one, ← latticePoint_eq_add]

private lemma infinitePi_coord_setup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) :
    let P' : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ P.map Y)
    let X' : ℕ → (ℕ → ℝ) → ℝ := fun i ω' ↦ ω' i
    iIndepFun X' P' ∧ (∀ i, AEMeasurable (X' i) P') ∧
      (∀ i, P'.map (X' i) = P.map Y) ∧ normalizedSumLaw P' X' 1 = P.map Y := by
  intro P' X'
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hX' : ∀ i, AEMeasurable (X' i) P' := fun i ↦ (measurable_pi_apply i).aemeasurable
  have h_law' : ∀ i, P'.map (X' i) = P.map Y := fun i ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ P.map Y) i
  have hsum1 : normalizedSum X' 1 = X' 0 := by ext ω'; simp [normalizedSum_def, X']
  refine ⟨iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id), hX', h_law', ?_⟩
  rw [normalizedSumLaw_def, hsum1, h_law' 0]

/-- **Single-variable subcritical sub-Gaussianity (`remark-Proposition4.1-4.3`)**: if `α > 1`,
`β = α / (α - 1)`, and `Y` on `a' + ℤ * h'` satisfies `D_α(Y ‖ Z) < ∞`, then `exp(c * Y^2)`
is `P`-integrable for every `c < 1 / (2 * β)`. -/
theorem remark_subGaussian_a_single {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α β a' h' : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hlat : IsLatticeLaw (P.map Y) a' h')
    (h_div : renyiDiv (ENNReal.ofReal α) (P.map Y) (quantizedGaussianMeasure a' h' 1) < ⊤)
    {c : ℝ} (hc : c < 1 / (2 * β)) :
    Integrable (fun ω ↦ Real.exp (c * (Y ω) ^ 2)) P := by
  have setup := infinitePi_coord_setup hY
  have hX0 := (prop_subGaussian_a hα hβ le_rfl setup.1 setup.2.1 setup.2.2.1 hlat
    (by rwa [setup.2.2.2]) hc).1
  have h_id : IdentDistrib Y (fun ω' : ℕ → ℝ ↦ ω' 0) P
      (Measure.infinitePi fun _ : ℕ ↦ P.map Y) := ⟨hY, setup.2.1 0, (setup.2.2.1 0).symm⟩
  exact (IdentDistrib.comp h_id (by fun_prop : Continuous fun x : ℝ ↦
    Real.exp (c * x ^ 2)).measurable).integrable_iff.mpr hX0

/-- **Single-variable uniform MGF bound (`remark-Proposition4.1-4.3`)**: for every `h' > 0`,
there exists `C > 0` depending only on `h'` such that for any lattice variable `Y` on
`a' + ℤ * h'` with `D_α(Y ‖ Z) < ∞`, `exp(t * Y)` is `P`-integrable and
`mgf Y P t ≤ C * (latticeRenyiSumA (P.map Y) a' h' 1 α)^{1/α} * exp(β t^2 / 2)`. -/
theorem remark_subGaussian_b_single {h' : ℝ} (hh' : 0 < h') :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {α β a' : ℝ}, 1 < α → β = α / (α - 1) →
      ∀ {Y : Ω → ℝ}, AEMeasurable Y P → IsLatticeLaw (P.map Y) a' h' →
      renyiDiv (ENNReal.ofReal α) (P.map Y) (quantizedGaussianMeasure a' h' 1) < ⊤ →
      ∀ t : ℝ,
        Integrable (fun ω ↦ Real.exp (t * Y ω)) P ∧
        mgf Y P t ≤
          C * (latticeRenyiSumA (P.map Y) a' h' 1 α) ^ (1 / α) * Real.exp (β * t ^ 2 / 2) := by
  obtain ⟨C, hC_pos, hbd⟩ := prop_subGaussian_b.{0} hh'
  refine ⟨C, hC_pos, fun {Ω} _ {P} _ {α β a'} hα hβ {Y} hY hlat h_div t ↦ ?_⟩
  have setup := infinitePi_coord_setup hY
  have hres := hbd hα hβ le_rfl setup.1 setup.2.1 setup.2.2.1 hlat
    (by rwa [setup.2.2.2]) t
  have h_id : IdentDistrib Y (fun ω' : ℕ → ℝ ↦ ω' 0) P
      (Measure.infinitePi fun _ : ℕ ↦ P.map Y) := ⟨hY, setup.2.1 0, (setup.2.2.1 0).symm⟩
  have hint_Y : Integrable (fun ω ↦ Real.exp (t * Y ω)) P :=
    (IdentDistrib.comp h_id (by fun_prop : Continuous fun x : ℝ ↦
      Real.exp (t * x)).measurable).integrable_iff.mpr hres.2.1
  have hmgf_eq : mgf Y P t = mgf (normalizedSum (fun i ω' ↦ ω' i) 1)
      (Measure.infinitePi fun _ : ℕ ↦ P.map Y) t := by
    rw [congrFun (mgf_congr_identDistrib h_id) t]; congr 1; ext ω'; simp [normalizedSum_def]
  have hA_eq : renyiSumA (Measure.infinitePi fun _ : ℕ ↦ P.map Y) (fun i ω' ↦ ω' i) a' h' 1 α =
      latticeRenyiSumA (P.map Y) a' h' 1 α := by
    rw [renyiSumA_def, latticeRenyiSumA_def]
    refine tsum_congr fun k ↦ ?_
    rw [sumMass_def, setup.2.2.2]
  refine ⟨hint_Y, ?_⟩
  rw [hmgf_eq, ← hA_eq]
  exact hres.2.2.1

/-- **Single-variable large-`t` sub-Gaussian decay (`remark-Proposition4.1-4.3`)**: if `α > 1`,
`β = α / (α - 1)`, and `Y` on `a' + ℤ * h'` satisfies `D_α(Y ‖ Z) < ∞`, then
`mgf Y P t * exp(-β t^2 / 2) → 0` as `|t| → ∞` (`cocompact ℝ`). -/
theorem remark_subGaussian_large_t_single {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α β a' h' : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hlat : IsLatticeLaw (P.map Y) a' h')
    (h_div : renyiDiv (ENNReal.ofReal α) (P.map Y) (quantizedGaussianMeasure a' h' 1) < ⊤) :
    Tendsto (fun t : ℝ ↦ mgf Y P t * Real.exp (-β * t ^ 2 / 2)) (cocompact ℝ) (𝓝 0) := by
  have setup := infinitePi_coord_setup hY
  have hlim := (prop_subGaussian_large_t hα hβ le_rfl setup.1 setup.2.1 setup.2.2.1 hlat
    (by rwa [setup.2.2.2])).2
  have h_id : IdentDistrib Y (fun ω' : ℕ → ℝ ↦ ω' 0) P
      (Measure.infinitePi fun _ : ℕ ↦ P.map Y) := ⟨hY, setup.2.1 0, (setup.2.2.1 0).symm⟩
  exact hlim.congr fun t ↦ by rw [congrFun (mgf_congr_identDistrib h_id) t]

end Papers.arxiv_2608_16144
