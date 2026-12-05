module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, Đorđije Vujadinović,
   "Toeplitz operators on pluriharmonic Fock spaces", arXiv:2605.23256,
   https://arxiv.org/abs/2605.23256. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23256.Berezin

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.DiagonalMeasure
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Analysis.OperatorIdeal.Family.Modulus

/-!
# Schatten $L^p$ Berezin Bounds and Operator Power Inequalities

Formalization of the second half of Subsection 2.3 (*The Berezin transform of operators*) of
`Pluriharmonic-Fock-spaces.tex` (`arXiv:2605.23256`, L230–258),
together with the holomorphic Fock Berezin–Schatten theorem:

1. **Generic Hilbert-space SVD Berezin–Schatten bound**: for any continuous family `k` of unit
   vectors in a complex Hilbert space `H` satisfying the $L^2(\nu)$ reproducing bound
   `∫⁻ z, ENNReal.ofReal (‖⟪u, k z⟫_ℂ‖ ^ 2) ∂ν ≤ ENNReal.ofReal C` on unit vectors, any
   `T ∈ S_p` (`1 ≤ p`) satisfies
   `∫⁻ z, ENNReal.ofReal (‖⟪k z, T (k z)⟫_ℂ‖ ^ p) ∂ν ≤ ENNReal.ofReal C * ∑' m, a_m(T)^p`
   (`tsum_lintegral_berezin_rpow_le`), yielding
   `MemLp (fun z ↦ ⟪k z, T (k z)⟫_ℂ) (ENNReal.ofReal p) ν`
   (`memLp_inner_kernel_of_memSchatten`) via singular-value decomposition and Hölder's inequality.
2. **Explicit $L^1$ bounds and `prop:schatten-class-berezin-transform`**:
   `berezinMeasure α n` with weight `(2 * exp (‖z‖² / α) - 1) * exp (-‖z‖² / α)`, explicit $L^1$
   trace-class bounds via `T⁺`, `T⁻`, `|T|`, `ℜ T`, `ℑ T`,
   `memLp_berezinTransform_berezinMeasure`, and `memLp_berezinTransform_volume`.
3. **Holomorphic Berezin–Schatten theorem**: `normFockKernel`, `holoBerezinTransform`, and
   `memLp_holoBerezinTransform_volume`.
4. **Operator power inequalities and `p = 2` counterexample**: via
   `ContinuousLinearMap.diagMeasure` and Jensen's inequality on `spectrum ℂ T`,
   `(⟪x, (T ^ p) x⟫_ℂ).re ≤ ((⟪x, T x⟫_ℂ).re) ^ p` for `0 ≤ p ≤ 1`
   (`re_inner_rpow_le_rpow_re_inner`, `re_berezinTransform_rpow_le`) and the reversed
   inequality for `1 ≤ p` (`rpow_re_inner_le_re_inner_rpow`, `rpow_re_berezinTransform_le`),
   plus a rank-one counterexample at `p = 2` (`exists_positive_sq_berezinTransform_gt`) where
   the source omits the restriction `0 < p ≤ 1`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate InnerProduct ComplexStarModule
open scoped ContinuousFunctionalCalculus

namespace Papers.arxiv_2605_23256

/-! ### 1. Generic Hilbert-Space SVD Berezin–Schatten Theorem -/

section GenericSVDBerezin

/-- Generic Hilbert-space Berezin–Schatten $L^p$ bound via singular-value decomposition and
unconditional Hölder's inequality (`1 ≤ p`). -/
theorem tsum_lintegral_berezin_rpow_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    (k : EuclideanSpace ℂ (Fin n) → H) (hk_cont : Continuous k)
    (hk_norm : ∀ z, ‖k z‖ = 1) (ν : Measure (EuclideanSpace ℂ (Fin n)))
    {C : ℝ} (hC : 0 ≤ C)
    (hk_int : ∀ u : H, ‖u‖ = 1 →
      ∫⁻ z, ENNReal.ofReal (‖⟪u, k z⟫_ℂ‖ ^ 2) ∂ν ≤ ENNReal.ofReal C)
    {p : ℝ} (hp : 1 ≤ p) {T : H →L[ℂ] H} (hT : T.MemSchatten p) :
    ∫⁻ z, ENNReal.ofReal (‖⟪k z, T (k z)⟫_ℂ‖ ^ p) ∂ν ≤
      ENNReal.ofReal C * ∑' m : ℕ, (T.singularValue m : ℝ≥0∞) ^ p := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hTc : IsCompactOperator T := hT.isCompactOperator
  obtain ⟨ι, e, f, σ, hι, he, hf, hσ_pos, hσ_tend, hsum, hsv⟩ :=
    hTc.exists_orthonormal_hasSum_rankOne
  have : Countable ι := hι
  let w : ι → EuclideanSpace ℂ (Fin n) → ℝ := fun i z ↦ ‖⟪k z, f i⟫_ℂ‖ * ‖⟪e i, k z⟫_ℂ‖
  have hw_nn : ∀ i z, 0 ≤ w i z := fun i z ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hw_le_amgm : ∀ i z, w i z ≤ (1 / 2 : ℝ) * (‖⟪f i, k z⟫_ℂ‖ ^ 2 + ‖⟪e i, k z⟫_ℂ‖ ^ 2) :=
    fun i z ↦ by
      dsimp only [w]
      rw [norm_inner_symm (k z) (f i)]
      linarith [two_mul_le_add_sq ‖⟪f i, k z⟫_ℂ‖ ‖⟪e i, k z⟫_ℂ‖]
  have hw_sum : ∀ z, Summable fun i ↦ w i z := fun z ↦
    Summable.of_nonneg_of_le (fun i ↦ hw_nn i z) (fun i ↦ hw_le_amgm i z)
      (((hf.inner_products_summable (x := k z)).add
        (he.inner_products_summable (x := k z))).mul_left _)
  have hw_tsum_le : ∀ z, (∑' i, w i z) ≤ 1 := fun z ↦ by
    have hrhs : Summable fun i ↦ (1 / 2 : ℝ) * (‖⟪f i, k z⟫_ℂ‖ ^ 2 + ‖⟪e i, k z⟫_ℂ‖ ^ 2) :=
      ((hf.inner_products_summable (x := k z)).add
        (he.inner_products_summable (x := k z))).mul_left _
    have h1 := (hw_sum z).tsum_le_tsum (fun i ↦ hw_le_amgm i z) hrhs
    rw [tsum_mul_left, (hf.inner_products_summable (x := k z)).tsum_add
      (he.inner_products_summable (x := k z))] at h1
    have hf_le : (∑' i, ‖⟪f i, k z⟫_ℂ‖ ^ 2) ≤ 1 := by
      simpa [hk_norm z] using hf.tsum_inner_products_le (x := k z)
    have he_le : (∑' i, ‖⟪e i, k z⟫_ℂ‖ ^ 2) ≤ 1 := by
      simpa [hk_norm z] using he.tsum_inner_products_le (x := k z)
    linarith
  have hw_enn_tsum : ∀ z, (∑' i, ENNReal.ofReal (w i z)) ≤ 1 := fun z ↦ by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hw_nn i z) (hw_sum z)]
    exact ENNReal.ofReal_le_one.mpr (hw_tsum_le z)
  obtain ⟨M, hM⟩ := hσ_tend.bddAbove_range_of_cofinite
  have hpt : ∀ z, ENNReal.ofReal (‖⟪k z, T (k z)⟫_ℂ‖ ^ p) ≤
      ∑' i, ENNReal.ofReal (σ i) ^ p * ENNReal.ofReal (w i z) := fun z ↦ by
    have hseries : HasSum (fun i ↦ (σ i : ℂ) * ⟪k z, f i⟫_ℂ * ⟪e i, k z⟫_ℂ)
        ⟪k z, T (k z)⟫_ℂ := by
      have h1 := hsum.mapL (ContinuousLinearMap.apply ℂ H (k z))
      have h2 := h1.mapL (innerSL ℂ (k z))
      refine h2.congr_fun fun i ↦ ?_
      simp only [ContinuousLinearMap.apply_apply, innerSL_apply_apply]
      rw [smul_apply, rankOne_apply, inner_smul_right, inner_smul_right]
      ac_rfl
    have hnorm_sum : Summable fun i ↦ ‖(σ i : ℂ) * ⟪k z, f i⟫_ℂ * ⟪e i, k z⟫_ℂ‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
        ((hw_sum z).mul_left M)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ_pos i).le, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hM ⟨i, rfl⟩) (hw_nn i z)
    have hnorm_le : ‖⟪k z, T (k z)⟫_ℂ‖ ≤ ∑' i, σ i * w i z := by
      rw [← hseries.tsum_eq]
      refine (norm_tsum_le_tsum_norm hnorm_sum).trans_eq (tsum_congr fun i ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ_pos i).le, mul_assoc]
    have hσω_sum : Summable fun i ↦ σ i * w i z :=
      Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hσ_pos i).le (hw_nn i z))
        (fun i ↦ mul_le_mul_of_nonneg_right (hM ⟨i, rfl⟩) (hw_nn i z)) ((hw_sum z).mul_left M)
    have henn_le : ENNReal.ofReal ‖⟪k z, T (k z)⟫_ℂ‖ ≤
        ∑' i, ENNReal.ofReal (σ i) * ENNReal.ofReal (w i z) := by
      calc ENNReal.ofReal ‖⟪k z, T (k z)⟫_ℂ‖
          ≤ ENNReal.ofReal (∑' i, σ i * w i z) := ENNReal.ofReal_le_ofReal hnorm_le
        _ = ∑' i, ENNReal.ofReal (σ i * w i z) :=
            ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hσ_pos i).le (hw_nn i z)) hσω_sum
        _ = ∑' i, ENNReal.ofReal (σ i) * ENNReal.ofReal (w i z) :=
            tsum_congr fun i ↦ ENNReal.ofReal_mul (hσ_pos i).le
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rcases eq_or_lt_of_le hp with rfl | hp1
    · simpa only [ENNReal.rpow_one] using henn_le
    · let q : ℝ := p / (p - 1)
      have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp1).mpr rfl
      have hholder := ENNReal.inner_le_Lp_mul_Lq_tsum
        (fun i ↦ ENNReal.ofReal (σ i) * ENNReal.ofReal (w i z) ^ (1 / p))
        (fun i ↦ ENNReal.ofReal (w i z) ^ (1 / q)) hpq
      have hlhs : (∑' i, (ENNReal.ofReal (σ i) * ENNReal.ofReal (w i z) ^ (1 / p)) *
          ENNReal.ofReal (w i z) ^ (1 / q)) =
          ∑' i, ENNReal.ofReal (σ i) * ENNReal.ofReal (w i z) := tsum_congr fun i ↦ by
        rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.mpr hpq.nonneg)
          (one_div_nonneg.mpr hpq.symm.nonneg), one_div, one_div, hpq.inv_add_inv_eq_one,
          ENNReal.rpow_one]
      have hfactor1 : (∑' i, (ENNReal.ofReal (σ i) *
          ENNReal.ofReal (w i z) ^ (1 / p)) ^ p) ^ (1 / p) =
          (∑' i, ENNReal.ofReal (σ i) ^ p * ENNReal.ofReal (w i z)) ^ (1 / p) := by
        congr 1; refine tsum_congr fun i ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
          ENNReal.rpow_one]
      have hfactor2 : (∑' i, (ENNReal.ofReal (w i z) ^ (1 / q)) ^ q) ^ (1 / q) ≤ 1 := by
        have heq : (∑' i, (ENNReal.ofReal (w i z) ^ (1 / q)) ^ q) =
            ∑' i, ENNReal.ofReal (w i z) := tsum_congr fun i ↦ by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hpq.symm.ne_zero, ENNReal.rpow_one]
        rw [heq]
        calc (∑' i, ENNReal.ofReal (w i z)) ^ (1 / q) ≤ (1 : ℝ≥0∞) ^ (1 / q) :=
              ENNReal.rpow_le_rpow (hw_enn_tsum z) (one_div_nonneg.mpr hpq.symm.nonneg)
          _ = 1 := ENNReal.one_rpow _
      rw [hlhs, hfactor1] at hholder
      have hstep : ENNReal.ofReal ‖⟪k z, T (k z)⟫_ℂ‖ ≤
          (∑' i, ENNReal.ofReal (σ i) ^ p * ENNReal.ofReal (w i z)) ^ (1 / p) := by
        calc ENNReal.ofReal ‖⟪k z, T (k z)⟫_ℂ‖
            ≤ ∑' i, ENNReal.ofReal (σ i) * ENNReal.ofReal (w i z) := henn_le
          _ ≤ (∑' i, ENNReal.ofReal (σ i) ^ p * ENNReal.ofReal (w i z)) ^ (1 / p) *
              (∑' i, (ENNReal.ofReal (w i z) ^ (1 / q)) ^ q) ^ (1 / q) := hholder
          _ ≤ (∑' i, ENNReal.ofReal (σ i) ^ p * ENNReal.ofReal (w i z)) ^ (1 / p) * 1 := by
              gcongr
          _ = (∑' i, ENNReal.ofReal (σ i) ^ p * ENNReal.ofReal (w i z)) ^ (1 / p) := mul_one _
      calc (ENNReal.ofReal ‖⟪k z, T (k z)⟫_ℂ‖) ^ p
          ≤ ((∑' i, ENNReal.ofReal (σ i) ^ p * ENNReal.ofReal (w i z)) ^ (1 / p)) ^ p :=
            ENNReal.rpow_le_rpow hstep hp0.le
        _ = ∑' i, ENNReal.ofReal (σ i) ^ p * ENNReal.ofReal (w i z) := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hmeas_w : ∀ i, Measurable fun z ↦ ENNReal.ofReal (w i z) := fun i ↦ by
    have hcont : Continuous (w i) :=
      (hk_cont.inner continuous_const).norm.mul (continuous_const.inner hk_cont).norm
    exact hcont.measurable.ennreal_ofReal
  have hw_int : ∀ i, ∫⁻ z, ENNReal.ofReal (w i z) ∂ν ≤ ENNReal.ofReal C := fun i ↦ by
    have hpt_w : ∀ z, ENNReal.ofReal (w i z) ≤ ENNReal.ofReal (1 / 2) *
        (ENNReal.ofReal (‖⟪f i, k z⟫_ℂ‖ ^ 2) + ENNReal.ofReal (‖⟪e i, k z⟫_ℂ‖ ^ 2)) :=
      fun z ↦ by
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (hw_le_amgm i z)
    have hmf : Measurable fun z ↦ ENNReal.ofReal (‖⟪f i, k z⟫_ℂ‖ ^ 2) :=
      ((continuous_const.inner hk_cont).norm.pow 2).measurable.ennreal_ofReal
    have hme : Measurable fun z ↦ ENNReal.ofReal (‖⟪e i, k z⟫_ℂ‖ ^ 2) :=
      ((continuous_const.inner hk_cont).norm.pow 2).measurable.ennreal_ofReal
    have hm_sum : Measurable fun z ↦
        ENNReal.ofReal (‖⟪f i, k z⟫_ℂ‖ ^ 2) + ENNReal.ofReal (‖⟪e i, k z⟫_ℂ‖ ^ 2) :=
      hmf.add hme
    calc ∫⁻ z, ENNReal.ofReal (w i z) ∂ν
        ≤ ∫⁻ z, ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal (‖⟪f i, k z⟫_ℂ‖ ^ 2) + ENNReal.ofReal (‖⟪e i, k z⟫_ℂ‖ ^ 2)) ∂ν :=
          lintegral_mono hpt_w
      _ = ENNReal.ofReal (1 / 2) * ((∫⁻ z, ENNReal.ofReal (‖⟪f i, k z⟫_ℂ‖ ^ 2) ∂ν) +
            ∫⁻ z, ENNReal.ofReal (‖⟪e i, k z⟫_ℂ‖ ^ 2) ∂ν) := by
          rw [lintegral_const_mul _ hm_sum,
            lintegral_add_left (μ := ν) hmf (fun z ↦ ENNReal.ofReal (‖⟪e i, k z⟫_ℂ‖ ^ 2))]
      _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal C + ENNReal.ofReal C) := by
          gcongr
          · exact hk_int (f i) (hf.1 i)
          · exact hk_int (e i) (he.1 i)
      _ = ENNReal.ofReal C := by
          rw [← ENNReal.ofReal_add hC hC, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have hrearr : ∑' i : ι, ENNReal.ofReal (σ i) ^ p =
      ∑' m : ℕ, (T.singularValue m : ℝ≥0∞) ^ p := by
    rw [← TauCeti.tsum_ofReal_decreasingRearrangement_rpow (fun i ↦ (hσ_pos i).le) hσ_tend hp0]
    exact tsum_congr fun m ↦ by rw [← hsv m, ENNReal.ofReal_coe_nnreal]
  calc ∫⁻ z, ENNReal.ofReal (‖⟪k z, T (k z)⟫_ℂ‖ ^ p) ∂ν
      ≤ ∫⁻ z, ∑' i, ENNReal.ofReal (σ i) ^ p * ENNReal.ofReal (w i z) ∂ν :=
        lintegral_mono hpt
    _ = ∑' i, ∫⁻ z, ENNReal.ofReal (σ i) ^ p * ENNReal.ofReal (w i z) ∂ν :=
        lintegral_tsum fun i ↦ (measurable_const.mul (hmeas_w i)).aemeasurable
    _ = ∑' i, ENNReal.ofReal (σ i) ^ p * ∫⁻ z, ENNReal.ofReal (w i z) ∂ν :=
        tsum_congr fun i ↦ lintegral_const_mul _ (hmeas_w i)
    _ ≤ ∑' i, ENNReal.ofReal (σ i) ^ p * ENNReal.ofReal C := by gcongr with i; exact hw_int i
    _ = ENNReal.ofReal C * ∑' i, ENNReal.ofReal (σ i) ^ p := by
        rw [ENNReal.tsum_mul_right, mul_comm]
    _ = ENNReal.ofReal C * ∑' m : ℕ, (T.singularValue m : ℝ≥0∞) ^ p := by rw [hrearr]

/-- Generic Hilbert-space Berezin–Schatten $L^p$ membership (`1 ≤ p`). -/
theorem memLp_inner_kernel_of_memSchatten {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    (k : EuclideanSpace ℂ (Fin n) → H) (hk_cont : Continuous k)
    (hk_norm : ∀ z, ‖k z‖ = 1) (ν : Measure (EuclideanSpace ℂ (Fin n)))
    {C : ℝ} (hC : 0 ≤ C)
    (hk_int : ∀ u : H, ‖u‖ = 1 →
      ∫⁻ z, ENNReal.ofReal (‖⟪u, k z⟫_ℂ‖ ^ 2) ∂ν ≤ ENNReal.ofReal C)
    {p : ℝ} (hp : 1 ≤ p) {T : H →L[ℂ] H} (hT : T.MemSchatten p) :
    MemLp (fun z ↦ ⟪k z, T (k z)⟫_ℂ) (ENNReal.ofReal p) ν := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hmeas : AEStronglyMeasurable (fun z ↦ ⟪k z, T (k z)⟫_ℂ) ν :=
    (hk_cont.inner (T.continuous.comp hk_cont)).aestronglyMeasurable
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hpne ENNReal.ofReal_ne_top hmeas]
  have heq : (fun z ↦ ‖⟪k z, T (k z)⟫_ℂ‖ₑ ^ (ENNReal.ofReal p).toReal) =
      fun z ↦ ENNReal.ofReal (‖⟪k z, T (k z)⟫_ℂ‖ ^ p) := funext fun z ↦ by
    rw [ENNReal.toReal_ofReal hp0.le, ← ofReal_norm,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [heq]
  exact (tsum_lintegral_berezin_rpow_le k hk_cont hk_norm ν hC hk_int hp hT).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT.tsum_ne_top.lt_top)

end GenericSVDBerezin

/-! ### 2. Explicit $L^1$ Berezin Bounds and Schatten $L^p$ Inclusion -/

section PluriharmonicBerezinSchatten

/-- Weighted Lebesgue measure `(2 * exp (‖z‖² / α) - 1) * exp (-‖z‖² / α) dA(z)` on `ℂⁿ`. -/
@[expose] def berezinMeasure (α : ℝ) (n : ℕ) : Measure (EuclideanSpace ℂ (Fin n)) :=
  volume.withDensity fun z ↦
    ENNReal.ofReal ((2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α))

theorem berezinMeasure_def (α : ℝ) (n : ℕ) :
    berezinMeasure α n = volume.withDensity fun z ↦
      ENNReal.ofReal ((2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α)) := rfl

private lemma continuous_berezinWeight (α : ℝ) (n : ℕ) :
    Continuous fun z : EuclideanSpace ℂ (Fin n) ↦
      (2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α) := by
  fun_prop

/-- Lebesgue `volume` is dominated by `berezinMeasure α n` when `0 < α`. -/
theorem volume_le_berezinMeasure {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (volume : Measure (EuclideanSpace ℂ (Fin n))) ≤ berezinMeasure α n := by
  have h1 : (volume : Measure (EuclideanSpace ℂ (Fin n))) = volume.withDensity 1 :=
    withDensity_one.symm
  rw [berezinMeasure_def]
  nth_rw 1 [h1]
  exact withDensity_mono (ae_of_all _ fun z ↦ by
    simpa only [Pi.one_apply, ENNReal.ofReal_one] using
      ENNReal.one_le_ofReal.mpr (berezinWeight_mem_Ico hα z).1)

/-- `berezinMeasure α n` is dominated by `2 • volume` when `0 < α`. -/
theorem berezinMeasure_le_two_smul_volume {α : ℝ} (hα : 0 < α) (n : ℕ) :
    berezinMeasure α n ≤ (2 : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℂ (Fin n))) := by
  have h2 : (2 : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℂ (Fin n))) =
      volume.withDensity (fun _ ↦ 2) := by
    rw [withDensity_const]
  rw [berezinMeasure_def, h2]
  exact withDensity_mono (ae_of_all _ fun z ↦
    ENNReal.ofReal_le_of_le_toReal (by
      simpa using (berezinWeight_mem_Ico hα z).2.le))

/-- Bridge relating `berezinMeasure α n` and `gaussianMeasure α 2 n` in `ℝ≥0∞` integrals. -/
theorem lintegral_berezinMeasure_eq_gaussianMeasure {α : ℝ} (hα : 0 < α) (n : ℕ)
    {g : EuclideanSpace ℂ (Fin n) → ℝ≥0∞} (hg : AEMeasurable g volume) :
    ∫⁻ z, g z ∂berezinMeasure α n =
      ENNReal.ofReal ((α * Real.pi) ^ n) *
        ∫⁻ z, g z * ENNReal.ofReal (2 * Real.exp (‖z‖ ^ 2 / α) - 1) ∂gaussianMeasure α 2 n := by
  have hw_meas : Measurable fun z : EuclideanSpace ℂ (Fin n) ↦
      ENNReal.ofReal ((2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α)) :=
    (continuous_berezinWeight α n).measurable.ennreal_ofReal
  have hk_cont : Continuous fun z : EuclideanSpace ℂ (Fin n) ↦
      2 * Real.exp (‖z‖ ^ 2 / α) - 1 := by fun_prop
  have hk_meas : AEMeasurable (fun z : EuclideanSpace ℂ (Fin n) ↦
      g z * ENNReal.ofReal (2 * Real.exp (‖z‖ ^ 2 / α) - 1)) volume :=
    hg.mul hk_cont.measurable.ennreal_ofReal.aemeasurable
  rw [berezinMeasure_def, lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable hg,
    gaussianMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      (measurable_gaussianDensity α 2 n).aemeasurable hk_meas,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z ↦ ?_
  have h1 : 0 ≤ (α * Real.pi) ^ n := by positivity
  have h2 : 0 ≤ (1 / (Real.pi * α)) ^ n * Real.exp (-‖z‖ ^ 2 / α) := by positivity
  have hgd : gaussianDensity α 2 n z =
      ENNReal.ofReal ((1 / (Real.pi * α)) ^ n * Real.exp (-‖z‖ ^ 2 / α)) := by
    rw [← ENNReal.ofReal_toReal (gaussianDensity_lt_top α 2 n z).ne,
      toReal_gaussianDensity_two hα.le]
  simp only [Pi.mul_apply, hgd]
  calc ENNReal.ofReal ((2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α)) * g z
      = ENNReal.ofReal ((α * Real.pi) ^ n *
          ((1 / (Real.pi * α)) ^ n * Real.exp (-‖z‖ ^ 2 / α)) *
          (2 * Real.exp (‖z‖ ^ 2 / α) - 1)) * g z := by
          congr 2
          field_simp [hα.ne', Real.pi_pos.ne']
          rw [one_div, inv_pow, mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero n (mul_pos hα Real.pi_pos).ne'), mul_one]
    _ = (ENNReal.ofReal ((α * Real.pi) ^ n) *
          ENNReal.ofReal ((1 / (Real.pi * α)) ^ n * Real.exp (-‖z‖ ^ 2 / α)) *
          ENNReal.ofReal (2 * Real.exp (‖z‖ ^ 2 / α) - 1)) * g z := by
          rw [ENNReal.ofReal_mul (mul_nonneg h1 h2), ENNReal.ofReal_mul h1]
    _ = ENNReal.ofReal ((α * Real.pi) ^ n) *
          (ENNReal.ofReal ((1 / (Real.pi * α)) ^ n * Real.exp (-‖z‖ ^ 2 / α)) *
            (g z * ENNReal.ofReal (2 * Real.exp (‖z‖ ^ 2 / α) - 1))) := by ring

/-- Exact $L^1(\text{berezinMeasure})$ identity for positive operators on
`PluriharmonicFock α n`. -/
theorem lintegral_norm_berezinTransform_of_isPositive {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n} (hT : T.IsPositive) :
    ∫⁻ z, ENNReal.ofReal ‖berezinTransform α n T z‖ ∂berezinMeasure α n =
      ENNReal.ofReal ((α * Real.pi) ^ n) * T.nuclearENorm := by
  have hmeas : AEMeasurable (fun z ↦ ENNReal.ofReal ‖berezinTransform α n T z‖) volume :=
    (continuous_berezinTransform α n T).norm.measurable.ennreal_ofReal.aemeasurable
  rw [lintegral_berezinMeasure_eq_gaussianMeasure hα.out n hmeas,
    nuclearENorm_eq_lintegral_berezinTransform_of_isPositive hT]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  have hre : ‖berezinTransform α n T z‖ = (berezinTransform α n T z).re := by
    conv_lhs => rw [← coe_re_berezinTransform_of_isSelfAdjoint α hT.isSelfAdjoint z]
    rw [Complex.norm_real, Real.norm_of_nonneg (re_berezinTransform_nonneg_of_isPositive α hT z)]
  rw [hre, ← ENNReal.ofReal_mul (re_berezinTransform_nonneg_of_isPositive α hT z)]

/-- Explicit $L^1(\text{berezinMeasure})$ bound for self-adjoint operators on
`PluriharmonicFock α n` via positive/negative parts `T⁺`, `T⁻` and `|T| = T⁺ + T⁻`. -/
theorem lintegral_norm_berezinTransform_of_isSelfAdjoint {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n} (hT : IsSelfAdjoint T) :
    ∫⁻ z, ENNReal.ofReal ‖berezinTransform α n T z‖ ∂berezinMeasure α n ≤
      ENNReal.ofReal ((α * Real.pi) ^ n) * T.nuclearENorm := by
  have hp_pos : (T⁺).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.posPart_nonneg T)
  have hn_pos : (T⁻).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.negPart_nonneg T)
  have hm_pos : (T.modulus).IsPositive := T.isPositive_modulus
  have hsub : T⁺ - T⁻ = T := CFC.posPart_sub_negPart T hT
  have hadd : T⁺ + T⁻ = T.modulus := by
    rw [T.modulus_eq_abs]
    exact CFC.posPart_add_negPart T hT
  have hpt : ∀ z, ‖berezinTransform α n T z‖ ≤ ‖berezinTransform α n T.modulus z‖ := fun z ↦ by
    have h1 : berezinTransform α n T z =
        berezinTransform α n T⁺ z - berezinTransform α n T⁻ z := by
      conv_lhs => rw [← hsub, berezinTransform_sub]
    have h2 : ‖berezinTransform α n T⁺ z - berezinTransform α n T⁻ z‖ ≤
        ‖berezinTransform α n T⁺ z‖ + ‖berezinTransform α n T⁻ z‖ := norm_sub_le _ _
    have h3 : ‖berezinTransform α n T⁺ z‖ + ‖berezinTransform α n T⁻ z‖ =
        ‖berezinTransform α n T.modulus z‖ := by
      conv_lhs =>
        rw [← coe_re_berezinTransform_of_isSelfAdjoint α hp_pos.isSelfAdjoint z,
          ← coe_re_berezinTransform_of_isSelfAdjoint α hn_pos.isSelfAdjoint z]
      conv_rhs =>
        rw [← coe_re_berezinTransform_of_isSelfAdjoint α hm_pos.isSelfAdjoint z]
      rw [Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (re_berezinTransform_nonneg_of_isPositive α hp_pos z),
        Real.norm_of_nonneg (re_berezinTransform_nonneg_of_isPositive α hn_pos z),
        Real.norm_of_nonneg (re_berezinTransform_nonneg_of_isPositive α hm_pos z),
        ← Complex.add_re, ← berezinTransform_add, hadd]
    rw [h1]
    exact h2.trans_eq h3
  have hmod : T.modulus.nuclearENorm = T.nuclearENorm := by
    rw [← TauCeti.OperatorIdealFamily.gauge_traceClass (𝕜 := ℂ) T.modulus,
      ← TauCeti.OperatorIdealFamily.gauge_traceClass (𝕜 := ℂ) T]
    exact TauCeti.OperatorIdealFamily.gauge_modulus _ T
  calc ∫⁻ z, ENNReal.ofReal ‖berezinTransform α n T z‖ ∂berezinMeasure α n
      ≤ ∫⁻ z, ENNReal.ofReal ‖berezinTransform α n T.modulus z‖ ∂berezinMeasure α n :=
        lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hpt z)
    _ = ENNReal.ofReal ((α * Real.pi) ^ n) * T.modulus.nuclearENorm :=
        lintegral_norm_berezinTransform_of_isPositive hm_pos
    _ = ENNReal.ofReal ((α * Real.pi) ^ n) * T.nuclearENorm := by rw [hmod]

/-- Explicit $L^1(\text{berezinMeasure})$ Cartesian-part bound for arbitrary operators on
`PluriharmonicFock α n`. -/
theorem lintegral_norm_berezinTransform_le_cartesian {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    (T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n) :
    let _ := StarModule.complexToReal (E := PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n)
    ∫⁻ z, ENNReal.ofReal ‖berezinTransform α n T z‖ ∂berezinMeasure α n ≤
      ENNReal.ofReal ((α * Real.pi) ^ n) *
        ((ℜ T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n).nuclearENorm +
          (ℑ T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n).nuclearENorm) := by
  have hsm := StarModule.complexToReal (E := PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n)
  let T₁ : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n := (ℜ T : _)
  let T₂ : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n := (ℑ T : _)
  have hsplit : T₁ + Complex.I • T₂ = T := realPart_add_I_smul_imaginaryPart T
  have hpt : ∀ z, ENNReal.ofReal ‖berezinTransform α n T z‖ ≤
      ENNReal.ofReal ‖berezinTransform α n T₁ z‖ +
        ENNReal.ofReal ‖berezinTransform α n T₂ z‖ := fun z ↦ by
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖berezinTransform α n T z‖
        = ‖berezinTransform α n (T₁ + Complex.I • T₂) z‖ := by rw [hsplit]
      _ = ‖berezinTransform α n T₁ z + Complex.I * berezinTransform α n T₂ z‖ := by
          rw [berezinTransform_add, berezinTransform_smul]
      _ ≤ ‖berezinTransform α n T₁ z‖ + ‖Complex.I * berezinTransform α n T₂ z‖ :=
          norm_add_le _ _
      _ = ‖berezinTransform α n T₁ z‖ + ‖berezinTransform α n T₂ z‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
  have hm_re : Measurable fun z ↦ ENNReal.ofReal ‖berezinTransform α n T₁ z‖ :=
    (continuous_berezinTransform α n T₁).norm.measurable.ennreal_ofReal
  calc ∫⁻ z, ENNReal.ofReal ‖berezinTransform α n T z‖ ∂berezinMeasure α n
      ≤ ∫⁻ z, (ENNReal.ofReal ‖berezinTransform α n T₁ z‖ +
          ENNReal.ofReal ‖berezinTransform α n T₂ z‖) ∂berezinMeasure α n :=
        lintegral_mono hpt
    _ = (∫⁻ z, ENNReal.ofReal ‖berezinTransform α n T₁ z‖ ∂berezinMeasure α n) +
          ∫⁻ z, ENNReal.ofReal ‖berezinTransform α n T₂ z‖ ∂berezinMeasure α n :=
        lintegral_add_left hm_re _
    _ ≤ ENNReal.ofReal ((α * Real.pi) ^ n) * T₁.nuclearENorm +
          ENNReal.ofReal ((α * Real.pi) ^ n) * T₂.nuclearENorm :=
        add_le_add (lintegral_norm_berezinTransform_of_isSelfAdjoint (ℜ T).2)
          (lintegral_norm_berezinTransform_of_isSelfAdjoint (ℑ T).2)
    _ = ENNReal.ofReal ((α * Real.pi) ^ n) * (T₁.nuclearENorm + T₂.nuclearENorm) :=
        (mul_add _ _ _).symm

/-- Explicit $L^1(\text{berezinMeasure})$ bound `≤ 2 * (α * π) ^ n * ‖T‖₁` for arbitrary operators
on `PluriharmonicFock α n`. -/
theorem lintegral_norm_berezinTransform_le {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n) :
    ∫⁻ z, ENNReal.ofReal ‖berezinTransform α n T z‖ ∂berezinMeasure α n ≤
      2 * ENNReal.ofReal ((α * Real.pi) ^ n) * T.nuclearENorm := by
  have hsm := StarModule.complexToReal (E := PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n)
  let T₁ : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n := (ℜ T : _)
  let T₂ : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n := (ℑ T : _)
  have hre_le : T₁.nuclearENorm ≤ T.nuclearENorm := by
    rw [← TauCeti.OperatorIdealFamily.gauge_traceClass (𝕜 := ℂ) T₁,
      ← TauCeti.OperatorIdealFamily.gauge_traceClass (𝕜 := ℂ) T]
    exact TauCeti.OperatorIdealFamily.gauge_realPart_le _ T
  have him_le : T₂.nuclearENorm ≤ T.nuclearENorm := by
    rw [← TauCeti.OperatorIdealFamily.gauge_traceClass (𝕜 := ℂ) T₂,
      ← TauCeti.OperatorIdealFamily.gauge_traceClass (𝕜 := ℂ) T]
    exact TauCeti.OperatorIdealFamily.gauge_imaginaryPart_le _ T
  calc ∫⁻ z, ENNReal.ofReal ‖berezinTransform α n T z‖ ∂berezinMeasure α n
      ≤ ENNReal.ofReal ((α * Real.pi) ^ n) * (T₁.nuclearENorm + T₂.nuclearENorm) :=
        lintegral_norm_berezinTransform_le_cartesian T
    _ ≤ ENNReal.ofReal ((α * Real.pi) ^ n) * (T.nuclearENorm + T.nuclearENorm) := by gcongr
    _ = 2 * ENNReal.ofReal ((α * Real.pi) ^ n) * T.nuclearENorm := by rw [← two_mul]; ring

/-- Bochner $L^1(\text{berezinMeasure})$ integrability and `≤ 2 * ‖T‖₁` bound for trace-class
operators on `PluriharmonicFock α n`. -/
theorem integrable_berezinTransform_berezinMeasure_of_mem_traceClass {α : ℝ} [hα : Fact (0 < α)]
    {n : ℕ} {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (PluriharmonicFock α n) (PluriharmonicFock α n)).finiteSubmodule) :
    Integrable (berezinTransform α n T) (berezinMeasure α n) ∧
      (α * Real.pi)⁻¹ ^ n * ∫ z, ‖berezinTransform α n T z‖ ∂berezinMeasure α n ≤
        2 * T.nuclearENorm.toReal := by
  have hαpos : 0 < α := hα.out
  have hT_lt : T.nuclearENorm < ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] using hT
  have hmeas : AEStronglyMeasurable (berezinTransform α n T) (berezinMeasure α n) :=
    (continuous_berezinTransform α n T).aestronglyMeasurable
  have hfin : ∫⁻ z, ‖berezinTransform α n T z‖ₑ ∂berezinMeasure α n < ∞ := by
    have heq : (fun z ↦ ‖berezinTransform α n T z‖ₑ) =
        fun z ↦ ENNReal.ofReal ‖berezinTransform α n T z‖ :=
      funext fun z ↦ (ofReal_norm _).symm
    rw [heq]
    exact (lintegral_norm_berezinTransform_le T).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_ne_top.lt_top ENNReal.ofReal_lt_top)
        hT_lt)
  have hint : Integrable (berezinTransform α n T) (berezinMeasure α n) := ⟨hmeas, hfin⟩
  refine ⟨hint, ?_⟩
  have hnorm_int : Integrable (fun z ↦ ‖berezinTransform α n T z‖) (berezinMeasure α n) :=
    hint.norm
  have hle_enn : ENNReal.ofReal (∫ z, ‖berezinTransform α n T z‖ ∂berezinMeasure α n) ≤
      ENNReal.ofReal (2 * (α * Real.pi) ^ n * T.nuclearENorm.toReal) := by
    rw [ofReal_integral_eq_lintegral_ofReal hnorm_int (ae_of_all _ fun _ ↦ norm_nonneg _),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal hT_lt.ne]
    exact lintegral_norm_berezinTransform_le T
  have hle_real : ∫ z, ‖berezinTransform α n T z‖ ∂berezinMeasure α n ≤
      2 * (α * Real.pi) ^ n * T.nuclearENorm.toReal :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  calc (α * Real.pi)⁻¹ ^ n * ∫ z, ‖berezinTransform α n T z‖ ∂berezinMeasure α n
      ≤ (α * Real.pi)⁻¹ ^ n * (2 * (α * Real.pi) ^ n * T.nuclearENorm.toReal) := by gcongr
    _ = 2 * T.nuclearENorm.toReal := by
        have hne : (α * Real.pi) ^ n ≠ 0 := pow_ne_zero n (mul_pos hαpos Real.pi_pos).ne'
        rw [inv_pow]
        field_simp [hne]

/-- Bochner $L^1(\text{berezinMeasure})$ bound `≤ ‖T‖₁` for self-adjoint trace-class operators. -/
theorem integral_norm_berezinTransform_le_of_isSelfAdjoint {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n} (hT_sa : IsSelfAdjoint T)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (PluriharmonicFock α n) (PluriharmonicFock α n)).finiteSubmodule) :
    (α * Real.pi)⁻¹ ^ n * ∫ z, ‖berezinTransform α n T z‖ ∂berezinMeasure α n ≤
      T.nuclearENorm.toReal := by
  have hαpos : 0 < α := hα.out
  have hT_lt : T.nuclearENorm < ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] using hT
  have hint := (integrable_berezinTransform_berezinMeasure_of_mem_traceClass hT).1.norm
  have hle_enn : ENNReal.ofReal (∫ z, ‖berezinTransform α n T z‖ ∂berezinMeasure α n) ≤
      ENNReal.ofReal ((α * Real.pi) ^ n * T.nuclearENorm.toReal) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ norm_nonneg _),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hT_lt.ne]
    exact lintegral_norm_berezinTransform_of_isSelfAdjoint hT_sa
  have hle_real : ∫ z, ‖berezinTransform α n T z‖ ∂berezinMeasure α n ≤
      (α * Real.pi) ^ n * T.nuclearENorm.toReal :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  calc (α * Real.pi)⁻¹ ^ n * ∫ z, ‖berezinTransform α n T z‖ ∂berezinMeasure α n
      ≤ (α * Real.pi)⁻¹ ^ n * ((α * Real.pi) ^ n * T.nuclearENorm.toReal) := by gcongr
    _ = T.nuclearENorm.toReal := by
        have hne : (α * Real.pi) ^ n ≠ 0 := pow_ne_zero n (mul_pos hαpos Real.pi_pos).ne'
        rw [inv_pow]
        field_simp [hne]

/-- Exact $L^2(\text{berezinMeasure})$ norm of `z ↦ ⟪u, normPluriharmonicKernel α n z⟫_ℂ` for a
unit vector `u : PluriharmonicFock α n`. -/
theorem lintegral_norm_inner_normPluriharmonicKernel_sq_berezinMeasure {α : ℝ} [hα : Fact (0 < α)]
    {n : ℕ} {u : PluriharmonicFock α n} (hu : ‖u‖ = 1) :
    ∫⁻ z, ENNReal.ofReal (‖⟪u, normPluriharmonicKernel α n z⟫_ℂ‖ ^ 2) ∂berezinMeasure α n =
      ENNReal.ofReal ((α * Real.pi) ^ n) := by
  have hαpos : 0 < α := hα.out
  have hpt : ∀ z : EuclideanSpace ℂ (Fin n),
      ‖⟪u, normPluriharmonicKernel α n z⟫_ℂ‖ ^ 2 *
          ((2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α)) =
        ‖u z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / α) := fun z ↦ by
    have hK_pos : 0 < 2 * Real.exp (‖z‖ ^ 2 / α) - 1 := by
      linarith [Real.one_le_exp (div_nonneg (sq_nonneg ‖z‖) hαpos.le)]
    have hinner : ‖⟪u, normPluriharmonicKernel α n z⟫_ℂ‖ ^ 2 =
        (2 * Real.exp (‖z‖ ^ 2 / α) - 1)⁻¹ * ‖u z‖ ^ 2 := by
      rw [norm_inner_symm, normPluriharmonicKernel_def, ← Complex.coe_smul, inner_smul_left,
        Complex.conj_ofReal, inner_pluriharmonicKernel_left, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_pow,
        norm_pluriharmonicKernel_sq]
    rw [hinner]
    field_simp [hK_pos.ne']
  have hmeas_g : Measurable fun z : EuclideanSpace ℂ (Fin n) ↦
      ENNReal.ofReal (‖⟪u, normPluriharmonicKernel α n z⟫_ℂ‖ ^ 2) :=
    ((continuous_const.inner (continuous_normPluriharmonicKernel α n)).norm.pow
      2).measurable.ennreal_ofReal
  have hw_meas : Measurable fun z : EuclideanSpace ℂ (Fin n) ↦
      ENNReal.ofReal ((2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α)) :=
    (continuous_berezinWeight α n).measurable.ennreal_ofReal
  have hu_int : Integrable (fun z ↦ ‖u z‖ ^ 2) (gaussianMeasure α 2 n) := by
    have hm : MemLp (u : _ → _) 2 (gaussianMeasure α 2 n) := u.memLp
    simpa [Real.rpow_two] using hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hgauss_one : ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2) ∂gaussianMeasure α 2 n = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hu_int (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← u.norm_sq_eq_integral, hu, one_pow, ENNReal.ofReal_one]
  rw [berezinMeasure_def, lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
    hmeas_g.aemeasurable]
  simp only [Pi.mul_apply]
  have hrew : (∫⁻ z, ENNReal.ofReal ((2 * Real.exp (‖z‖ ^ 2 / α) - 1) *
        Real.exp (-‖z‖ ^ 2 / α)) * ENNReal.ofReal (‖⟪u, normPluriharmonicKernel α n z⟫_ℂ‖ ^ 2)) =
      ENNReal.ofReal ((α * Real.pi) ^ n) *
        ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2) ∂gaussianMeasure α 2 n := by
    have hmu : Measurable fun z : EuclideanSpace ℂ (Fin n) ↦ ENNReal.ofReal (‖u z‖ ^ 2) :=
      ((u.continuous.norm).pow 2).measurable.ennreal_ofReal
    rw [gaussianMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
        (measurable_gaussianDensity α 2 n).aemeasurable hmu.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z ↦ ?_
    have hgd : gaussianDensity α 2 n z =
        ENNReal.ofReal ((1 / (Real.pi * α)) ^ n * Real.exp (-‖z‖ ^ 2 / α)) := by
      rw [← ENNReal.ofReal_toReal (gaussianDensity_lt_top α 2 n z).ne,
        toReal_gaussianDensity_two hαpos.le]
    have h1 : 0 ≤ (α * Real.pi) ^ n := by positivity
    have h2 : 0 ≤ (1 / (Real.pi * α)) ^ n * Real.exp (-‖z‖ ^ 2 / α) := by positivity
    simp only [Pi.mul_apply, hgd]
    calc ENNReal.ofReal ((2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α)) *
          ENNReal.ofReal (‖⟪u, normPluriharmonicKernel α n z⟫_ℂ‖ ^ 2)
        = ENNReal.ofReal (‖⟪u, normPluriharmonicKernel α n z⟫_ℂ‖ ^ 2 *
            ((2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α))) := by
          rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
      _ = ENNReal.ofReal (‖u z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / α)) := by rw [hpt z]
      _ = ENNReal.ofReal (((α * Real.pi) ^ n *
            ((1 / (Real.pi * α)) ^ n * Real.exp (-‖z‖ ^ 2 / α))) * ‖u z‖ ^ 2) := by
          congr 1
          field_simp [hαpos.ne', Real.pi_pos.ne']
          rw [one_div, inv_pow, mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero n (mul_pos hαpos Real.pi_pos).ne'), mul_one]
      _ = ENNReal.ofReal ((α * Real.pi) ^ n) *
            (ENNReal.ofReal ((1 / (Real.pi * α)) ^ n * Real.exp (-‖z‖ ^ 2 / α)) *
              ENNReal.ofReal (‖u z‖ ^ 2)) := by
          rw [ENNReal.ofReal_mul (mul_nonneg h1 h2), ENNReal.ofReal_mul h1, mul_assoc]
  rw [hrew, hgauss_one, mul_one]

/-- **Schatten–Berezin $L^p$ theorem** (`1 ≤ p`): if `T ∈ S_p(PH^2_α)`, then
`berezinTransform α n T` belongs to `L^p(berezinMeasure α n)`. -/
theorem memLp_berezinTransform_berezinMeasure {α : ℝ} [hα : Fact (0 < α)] {n : ℕ} {p : ℝ}
    (hp : 1 ≤ p) {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n} (hT : T.MemSchatten p) :
    MemLp (berezinTransform α n T) (ENNReal.ofReal p) (berezinMeasure α n) := by
  have hαpos : 0 < α := hα.out
  rw [show berezinTransform α n T = fun z ↦
      ⟪normPluriharmonicKernel α n z, T (normPluriharmonicKernel α n z)⟫_ℂ from
    funext (berezinTransform_def α n T)]
  exact memLp_inner_kernel_of_memSchatten (normPluriharmonicKernel α n)
    (continuous_normPluriharmonicKernel α n) (norm_normPluriharmonicKernel α n)
    (berezinMeasure α n) (by positivity)
    (fun _ hu ↦ (lintegral_norm_inner_normPluriharmonicKernel_sq_berezinMeasure hu).le) hp hT

/-- Schatten-ideal version of `memLp_berezinTransform_berezinMeasure`. -/
theorem memLp_berezinTransform_berezinMeasure_of_mem_schatten {α : ℝ} [Fact (0 < α)] {n : ℕ}
    {p : ℝ} (hp : 1 ≤ p) {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).operatorGauge
      (PluriharmonicFock α n) (PluriharmonicFock α n)).finiteSubmodule) :
    MemLp (berezinTransform α n T) (ENNReal.ofReal p) (berezinMeasure α n) :=
  memLp_berezinTransform_berezinMeasure hp
    ((ContinuousLinearMap.memSchatten_iff_mem_finiteSubmodule_schatten hp T).mpr hT)

/-- **Lebesgue $L^p$ corollary**: if `T ∈ S_p(PH^2_α)` (`1 ≤ p`), then `berezinTransform α n T`
belongs to `L^p(volume)`. -/
theorem memLp_berezinTransform_volume {α : ℝ} [hα : Fact (0 < α)] {n : ℕ} {p : ℝ}
    (hp : 1 ≤ p) {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n} (hT : T.MemSchatten p) :
    MemLp (berezinTransform α n T) (ENNReal.ofReal p) volume :=
  (eLpNorm_mono_measure _ (volume_le_berezinMeasure hα.out n)).trans_lt
    (memLp_berezinTransform_berezinMeasure hp hT)

/-- Schatten-ideal version of `memLp_berezinTransform_volume`. -/
theorem memLp_berezinTransform_volume_of_mem_schatten {α : ℝ} [Fact (0 < α)] {n : ℕ}
    {p : ℝ} (hp : 1 ≤ p) {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).operatorGauge
      (PluriharmonicFock α n) (PluriharmonicFock α n)).finiteSubmodule) :
    MemLp (berezinTransform α n T) (ENNReal.ofReal p) volume :=
  memLp_berezinTransform_volume hp
    ((ContinuousLinearMap.memSchatten_iff_mem_finiteSubmodule_schatten hp T).mpr hT)

end PluriharmonicBerezinSchatten

/-! ### 3. Holomorphic Berezin–Schatten Theorem -/

section HolomorphicBerezinSchatten

theorem fockKernel_ne_zero (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : fockKernel α n z ≠ 0 := by
  intro h0
  have hsq := norm_fockKernel_sq (α := α) z
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  linarith [Real.exp_pos (‖z‖ ^ 2 / α)]

/-- Normalized holomorphic Fock reproducing kernel `k_α(·, z) = ‖K_α(·, z)‖⁻¹ • K_α(·, z)`. -/
@[expose] def normFockKernel (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : HolomorphicFock α n :=
  ‖fockKernel α n z‖⁻¹ • fockKernel α n z

theorem normFockKernel_def (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    normFockKernel α n z = ‖fockKernel α n z‖⁻¹ • fockKernel α n z := rfl

@[simp] theorem norm_normFockKernel (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : ‖normFockKernel α n z‖ = 1 := by
  rw [normFockKernel_def, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (fockKernel_ne_zero α n z))]

/-- Continuity of the holomorphic Fock kernel map `z ↦ K_α(·, z)` in `HolomorphicFock α n`. -/
@[fun_prop] theorem continuous_fockKernel (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    Continuous (fockKernel α n) := by
  rw [continuous_iff_continuousAt]
  intro z
  have htend_sq : Tendsto (fun w : EuclideanSpace ℂ (Fin n) ↦
      ‖fockKernel α n w‖ ^ 2 + ‖fockKernel α n z‖ ^ 2 - 2 * (fockKernel α n z w).re) (𝓝 z)
      (𝓝 0) := by
    have hc1 : Continuous (fun w : EuclideanSpace ℂ (Fin n) ↦ Real.exp (‖w‖ ^ 2 / α)) := by
      fun_prop
    have hc2 : Continuous (fun w : EuclideanSpace ℂ (Fin n) ↦ (fockKernel α n z w).re) :=
      Complex.continuous_re.comp (fockKernel α n z).continuous
    have hlim : Tendsto (fun w : EuclideanSpace ℂ (Fin n) ↦
        Real.exp (‖w‖ ^ 2 / α) + Real.exp (‖z‖ ^ 2 / α) - 2 * (fockKernel α n z w).re) (𝓝 z)
        (𝓝 (Real.exp (‖z‖ ^ 2 / α) + Real.exp (‖z‖ ^ 2 / α) -
          2 * (fockKernel α n z z).re)) :=
      ((hc1.tendsto z).add tendsto_const_nhds).sub (tendsto_const_nhds.mul (hc2.tendsto z))
    have hzz : (fockKernel α n z z).re = Real.exp (‖z‖ ^ 2 / α) := by
      have hexp : Complex.exp (⟪z, z⟫_ℂ / (α : ℂ)) = (Real.exp (‖z‖ ^ 2 / α) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_exp]
        congr 1; simp
      rw [fockKernel_apply, hexp, Complex.ofReal_re]
    rw [hzz, show Real.exp (‖z‖ ^ 2 / α) + Real.exp (‖z‖ ^ 2 / α) -
        2 * Real.exp (‖z‖ ^ 2 / α) = 0 by ring] at hlim
    exact hlim.congr fun w ↦ by simp only [norm_fockKernel_sq]
  have hnorm_sq : Tendsto (fun w : EuclideanSpace ℂ (Fin n) ↦
      ‖fockKernel α n w - fockKernel α n z‖ ^ 2) (𝓝 z) (𝓝 0) :=
    htend_sq.congr fun w ↦ by
      rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_fockKernel_left]; ring
  have hnorm : Tendsto (fun w : EuclideanSpace ℂ (Fin n) ↦
      ‖fockKernel α n w - fockKernel α n z‖) (𝓝 z) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun w ↦ by simp [Real.sqrt_sq (norm_nonneg _)]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Continuity of the normalized holomorphic Fock kernel map `z ↦ k_α(·, z)`. -/
@[fun_prop] theorem continuous_normFockKernel (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    Continuous (normFockKernel α n) := by
  rw [show normFockKernel α n = fun z ↦
      ‖fockKernel α n z‖⁻¹ • fockKernel α n z from
    funext (normFockKernel_def α n)]
  exact ((continuous_fockKernel α n).norm.inv₀ fun z ↦
    norm_ne_zero_iff.mpr (fockKernel_ne_zero α n z)).smul (continuous_fockKernel α n)

/-- Holomorphic Berezin transform `S̃(z) = ⟪k_α(·, z), S k_α(·, z)⟫_ℂ` on
`HolomorphicFock α n`. -/
@[expose] def holoBerezinTransform (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (S : HolomorphicFock α n →L[ℂ] HolomorphicFock α n)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ⟪normFockKernel α n z, S (normFockKernel α n z)⟫_ℂ

theorem holoBerezinTransform_def (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (S : HolomorphicFock α n →L[ℂ] HolomorphicFock α n)
    (z : EuclideanSpace ℂ (Fin n)) :
    holoBerezinTransform α n S z = ⟪normFockKernel α n z, S (normFockKernel α n z)⟫_ℂ := rfl

/-- Continuity of `holoBerezinTransform α n S`. -/
@[fun_prop] theorem continuous_holoBerezinTransform (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (S : HolomorphicFock α n →L[ℂ] HolomorphicFock α n) :
    Continuous (holoBerezinTransform α n S) := by
  rw [show holoBerezinTransform α n S = fun z ↦
      ⟪normFockKernel α n z, S (normFockKernel α n z)⟫_ℂ from
    funext (holoBerezinTransform_def α n S)]
  exact (continuous_normFockKernel α n).inner
    (S.continuous.comp (continuous_normFockKernel α n))

/-- Exact `L^2(volume)` identity for `z ↦ ⟪u, normFockKernel α n z⟫_ℂ` on unit vectors
`u : HolomorphicFock α n`. -/
theorem lintegral_norm_inner_normFockKernel_sq_volume {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    {u : HolomorphicFock α n} (hu : ‖u‖ = 1) :
    ∫⁻ z, ENNReal.ofReal (‖⟪u, normFockKernel α n z⟫_ℂ‖ ^ 2) =
      ENNReal.ofReal ((α * Real.pi) ^ n) := by
  have hαpos : 0 < α := hα.out
  have hpt : ∀ z : EuclideanSpace ℂ (Fin n),
      ‖⟪u, normFockKernel α n z⟫_ℂ‖ ^ 2 = ‖u z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / α) := fun z ↦ by
    rw [norm_inner_symm, normFockKernel_def, ← Complex.coe_smul, inner_smul_left,
      Complex.conj_ofReal, inner_fockKernel_left, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_pow, norm_fockKernel_sq,
      ← Real.exp_neg, neg_div, mul_comm]
  have hu_int : Integrable (fun z ↦ ‖u z‖ ^ 2) (gaussianMeasure α 2 n) := by
    have hm : MemLp (u : _ → _) 2 (gaussianMeasure α 2 n) := u.memLp
    simpa [Real.rpow_two] using hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hgauss_one : ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2) ∂gaussianMeasure α 2 n = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hu_int (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← u.norm_sq_eq_integral, hu, one_pow, ENNReal.ofReal_one]
  have hmu : Measurable fun z : EuclideanSpace ℂ (Fin n) ↦ ENNReal.ofReal (‖u z‖ ^ 2) :=
    ((u.continuous.norm).pow 2).measurable.ennreal_ofReal
  have hrew : (∫⁻ z, ENNReal.ofReal (‖⟪u, normFockKernel α n z⟫_ℂ‖ ^ 2)) =
      ENNReal.ofReal ((α * Real.pi) ^ n) *
        ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2) ∂gaussianMeasure α 2 n := by
    rw [gaussianMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
        (measurable_gaussianDensity α 2 n).aemeasurable hmu.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z ↦ ?_
    have hgd : gaussianDensity α 2 n z =
        ENNReal.ofReal ((1 / (Real.pi * α)) ^ n * Real.exp (-‖z‖ ^ 2 / α)) := by
      rw [← ENNReal.ofReal_toReal (gaussianDensity_lt_top α 2 n z).ne,
        toReal_gaussianDensity_two hαpos.le]
    have h1 : 0 ≤ (α * Real.pi) ^ n := by positivity
    have h2 : 0 ≤ (1 / (Real.pi * α)) ^ n * Real.exp (-‖z‖ ^ 2 / α) := by positivity
    simp only [Pi.mul_apply, hgd]
    rw [← mul_assoc, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 h2), hpt z]
    congr 1
    field_simp [hαpos.ne', Real.pi_pos.ne']
    rw [one_div, inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n (mul_pos hαpos Real.pi_pos).ne'), mul_one]
  rw [hrew, hgauss_one, mul_one]

/-- **Holomorphic Berezin–Schatten theorem** (`1 ≤ p`): if `S ∈ S_p(F^2_α)`, then
`holoBerezinTransform α n S` belongs to `L^p(volume)`. -/
theorem memLp_holoBerezinTransform_volume {α : ℝ} [hα : Fact (0 < α)] {n : ℕ} {p : ℝ}
    (hp : 1 ≤ p) {S : HolomorphicFock α n →L[ℂ] HolomorphicFock α n} (hS : S.MemSchatten p) :
    MemLp (holoBerezinTransform α n S) (ENNReal.ofReal p) volume := by
  have hαpos : 0 < α := hα.out
  rw [show holoBerezinTransform α n S = fun z ↦
      ⟪normFockKernel α n z, S (normFockKernel α n z)⟫_ℂ from
    funext (holoBerezinTransform_def α n S)]
  exact memLp_inner_kernel_of_memSchatten (normFockKernel α n)
    (continuous_normFockKernel α n) (norm_normFockKernel α n) volume (by positivity)
    (fun _ hu ↦ (lintegral_norm_inner_normFockKernel_sq_volume hu).le) hp hS

/-- Schatten-ideal version of `memLp_holoBerezinTransform_volume`. -/
theorem memLp_holoBerezinTransform_volume_of_mem_schatten {α : ℝ} [Fact (0 < α)] {n : ℕ}
    {p : ℝ} (hp : 1 ≤ p) {S : HolomorphicFock α n →L[ℂ] HolomorphicFock α n}
    (hS : S ∈ ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).operatorGauge
      (HolomorphicFock α n) (HolomorphicFock α n)).finiteSubmodule) :
    MemLp (holoBerezinTransform α n S) (ENNReal.ofReal p) volume :=
  memLp_holoBerezinTransform_volume hp
    ((ContinuousLinearMap.memSchatten_iff_mem_finiteSubmodule_schatten hp S).mpr hS)

end HolomorphicBerezinSchatten

/-! ### 4. Operator Power Inequalities and `p = 2` Counterexample -/

section OperatorPowerInequalities

private lemma continuous_rpow_const_of_nonneg {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun r : ℝ ↦ r ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simpa only [Real.rpow_zero] using continuous_const
  · exact continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le

private lemma spectrum_re_nonneg_of_isPositive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsPositive)
    (w : spectrum ℂ T) : 0 ≤ (w : ℂ).re := by
  have hT0 : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  have hw : (w : ℂ) ∈ (algebraMap ℝ ℂ) '' spectrum ℝ T :=
    (Set.ext_iff.mp hT.isSelfAdjoint.spectrumRestricts.algebraMap_image (w : ℂ)).mpr w.2
  obtain ⟨y, hy, hy_eq⟩ := hw
  have hy_re : (w : ℂ).re = y := by rw [← hy_eq]; simp
  rw [hy_re]
  exact spectrum_nonneg_of_nonneg hT0 hy

private lemma re_inner_cfc_rpow_eq_integral_diagMeasure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsPositive)
    {p : ℝ} (hp : 0 ≤ p) (x : H) :
    let _ := hT.isSelfAdjoint.isStarNormal
    (⟪x, (T ^ p) x⟫_ℂ).re =
      ∫ w : spectrum ℂ T, ((w : ℂ).re) ^ p ∂(T.diagMeasure x) := by
  have : IsStarNormal T := hT.isSelfAdjoint.isStarNormal
  have hT0 : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  have hcont_c : Continuous fun z : ℂ ↦ (((z.re ^ p : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((continuous_rpow_const_of_nonneg hp).comp Complex.continuous_re)
  have hint_c : Integrable (fun w : spectrum ℂ T ↦ (((w : ℂ).re ^ p : ℝ) : ℂ))
      (T.diagMeasure x) :=
    (hcont_c.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc_eq : T ^ p = cfc (fun z : ℂ ↦ (((z.re ^ p : ℝ) : ℂ))) T := by
    rw [CFC.rpow_eq_cfc_real hT0, cfc_real_eq_complex (fun r ↦ r ^ p) hT.isSelfAdjoint]
  rw [hc_eq, ← T.integral_diagMeasure_eq_inner_cfc x _ hcont_c.continuousOn,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp [Complex.reCLM_apply]

private lemma re_inner_eq_integral_diagMeasure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsPositive) (x : H) :
    let _ := hT.isSelfAdjoint.isStarNormal
    (⟪x, T x⟫_ℂ).re = ∫ w : spectrum ℂ T, (w : ℂ).re ∂(T.diagMeasure x) := by
  have : IsStarNormal T := hT.isSelfAdjoint.isStarNormal
  have hint_c : Integrable (fun w : spectrum ℂ T ↦ (w : ℂ)) (T.diagMeasure x) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hid : ⟪x, T x⟫_ℂ = ∫ w : spectrum ℂ T, (w : ℂ) ∂(T.diagMeasure x) := by
    conv_lhs => rw [← cfc_id' ℂ T]
    exact (T.integral_diagMeasure_eq_inner_cfc x (fun z : ℂ ↦ z) continuous_id.continuousOn).symm
  rw [hid, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
  rfl

/-- Concave Jensen inequality for positive operators (`0 ≤ p ≤ 1`):
`(⟪x, (T ^ p) x⟫_ℂ).re ≤ ((⟪x, T x⟫_ℂ).re) ^ p` for every unit vector `x`. -/
theorem re_inner_rpow_le_rpow_re_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsPositive)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {x : H} (hx : ‖x‖ = 1) :
    (⟪x, (T ^ p) x⟫_ℂ).re ≤ ((⟪x, T x⟫_ℂ).re) ^ p := by
  have : IsStarNormal T := hT.isSelfAdjoint.isStarNormal
  have hprob : IsProbabilityMeasure (T.diagMeasure x) :=
    ⟨by rw [ContinuousLinearMap.diagMeasure_univ, ← ofReal_norm, hx, ENNReal.ofReal_one, one_pow]⟩
  have hcont_r : Continuous fun r : ℝ ↦ r ^ p := continuous_rpow_const_of_nonneg hp0
  have hint_re : Integrable (fun w : spectrum ℂ T ↦ (w : ℂ).re) (T.diagMeasure x) :=
    (Complex.continuous_re.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rpow : Integrable (fun w : spectrum ℂ T ↦ ((w : ℂ).re) ^ p) (T.diagMeasure x) :=
    ((hcont_r.comp Complex.continuous_re).comp
      continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [re_inner_cfc_rpow_eq_integral_diagMeasure hT hp0 x,
    re_inner_eq_integral_diagMeasure hT x]
  exact (Real.concaveOn_rpow hp0 hp1).le_map_integral hcont_r.continuousOn isClosed_Ici
    (Eventually.of_forall fun w ↦ spectrum_re_nonneg_of_isPositive hT w) hint_re hint_rpow

/-- Convex Jensen inequality for positive operators (`1 ≤ p`):
`((⟪x, T x⟫_ℂ).re) ^ p ≤ (⟪x, (T ^ p) x⟫_ℂ).re` for every unit vector `x`. -/
theorem rpow_re_inner_le_re_inner_rpow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : T.IsPositive)
    {p : ℝ} (hp : 1 ≤ p) {x : H} (hx : ‖x‖ = 1) :
    ((⟪x, T x⟫_ℂ).re) ^ p ≤ (⟪x, (T ^ p) x⟫_ℂ).re := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have : IsStarNormal T := hT.isSelfAdjoint.isStarNormal
  have hprob : IsProbabilityMeasure (T.diagMeasure x) :=
    ⟨by rw [ContinuousLinearMap.diagMeasure_univ, ← ofReal_norm, hx, ENNReal.ofReal_one, one_pow]⟩
  have hcont_r : Continuous fun r : ℝ ↦ r ^ p := continuous_rpow_const_of_nonneg hp0
  have hint_re : Integrable (fun w : spectrum ℂ T ↦ (w : ℂ).re) (T.diagMeasure x) :=
    (Complex.continuous_re.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rpow : Integrable (fun w : spectrum ℂ T ↦ ((w : ℂ).re) ^ p) (T.diagMeasure x) :=
    ((hcont_r.comp Complex.continuous_re).comp
      continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [re_inner_cfc_rpow_eq_integral_diagMeasure hT hp0 x,
    re_inner_eq_integral_diagMeasure hT x]
  exact (convexOn_rpow hp).map_integral_le hcont_r.continuousOn isClosed_Ici
    (Eventually.of_forall fun w ↦ spectrum_re_nonneg_of_isPositive hT w) hint_re hint_rpow

/-- For positive `T` on `PluriharmonicFock α n` and `0 ≤ p ≤ 1`,
`(T ^ p)~(z).re ≤ (T~(z).re) ^ p`. -/
theorem re_berezinTransform_rpow_le {α : ℝ} [Fact (0 < α)] {n : ℕ}
    {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n} (hT : T.IsPositive)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : EuclideanSpace ℂ (Fin n)) :
    (berezinTransform α n (T ^ p) z).re ≤ ((berezinTransform α n T z).re) ^ p :=
  re_inner_rpow_le_rpow_re_inner hT hp0 hp1 (norm_normPluriharmonicKernel α n z)

/-- For positive `T` on `PluriharmonicFock α n` and `1 ≤ p`,
`(T~(z).re) ^ p ≤ (T ^ p)~(z).re`. -/
theorem rpow_re_berezinTransform_le {α : ℝ} [Fact (0 < α)] {n : ℕ}
    {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n} (hT : T.IsPositive)
    {p : ℝ} (hp : 1 ≤ p) (z : EuclideanSpace ℂ (Fin n)) :
    ((berezinTransform α n T z).re) ^ p ≤ (berezinTransform α n (T ^ p) z).re :=
  rpow_re_inner_le_re_inner_rpow hT hp (norm_normPluriharmonicKernel α n z)

/-- Counterexample for `p = 2` showing that `((T ^ p)~(z)).re ≤ ((T~(z)).re) ^ p` fails without
the `0 < p ≤ 1` restriction: a rank-one orthogonal projection `T` on `PluriharmonicFock α 1`
satisfies `T ^ 2 = T` and `0 < T~(0) < 1`, hence `(T~(0)).re ^ 2 < ((T ^ 2)~(0)).re`. -/
theorem exists_positive_sq_berezinTransform_gt {α : ℝ} (hα : 0 < α) :
    let : Fact (0 < α) := ⟨hα⟩
    ∃ T : PluriharmonicFock α 1 →L[ℂ] PluriharmonicFock α 1, T.IsPositive ∧
      ∃ z : EuclideanSpace ℂ (Fin 1),
        ((berezinTransform α 1 T z).re) ^ (2 : ℝ) <
          (berezinTransform α 1 (T ^ (2 : ℝ)) z).re := by
  let : Fact (0 < α) := ⟨hα⟩
  let w : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 (1 : ℂ)
  have hw_norm : ‖w‖ = 1 := by simp [w]
  let e : PluriharmonicFock α 1 := normPluriharmonicKernel α 1 w
  have he_norm : ‖e‖ = 1 := norm_normPluriharmonicKernel α 1 w
  let T : PluriharmonicFock α 1 →L[ℂ] PluriharmonicFock α 1 := rankOne ℂ e e
  have hT_pos : T.IsPositive := by
    refine ContinuousLinearMap.isPositive_def.mpr ⟨fun u v ↦ ?_, fun x ↦ ?_⟩
    · simp [T, rankOne_apply, inner_smul_left, inner_smul_right, mul_comm]
    · change 0 ≤ (⟪rankOne ℂ e e x, x⟫_ℂ).re
      rw [rankOne_apply, inner_smul_left, RCLike.conj_mul]
      norm_cast
      exact sq_nonneg _
  have hT0 : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT_pos
  have hT_sq : T ^ (2 : ℝ) = T := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, CFC.rpow_natCast T 2 hT0, sq]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    dsimp only [T]
    rw [rankOne_apply, rankOne_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, he_norm]
    simp
  have h0_norm : ‖pluriharmonicKernel α 1 (0 : EuclideanSpace ℂ (Fin 1))‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_pluriharmonicKernel_sq, norm_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero]
    norm_num
  have hinner_0 : ⟪e, normPluriharmonicKernel α 1 0⟫_ℂ =
      ((‖pluriharmonicKernel α 1 w‖⁻¹ : ℝ) : ℂ) := by
    have hk0 : normPluriharmonicKernel α 1 (0 : EuclideanSpace ℂ (Fin 1)) =
        pluriharmonicKernel α 1 0 := by
      rw [normPluriharmonicKernel_def, h0_norm, inv_one, one_smul]
    rw [hk0]
    dsimp only [e]
    rw [normPluriharmonicKernel_def, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
    rw [inner_pluriharmonicKernel, pluriharmonicKernel_apply]
    simp
  have ht_val : (berezinTransform α 1 T 0).re = (2 * Real.exp (1 / α) - 1)⁻¹ := by
    rw [berezinTransform_def]
    change
      (⟪normPluriharmonicKernel α 1 0, rankOne ℂ e e (normPluriharmonicKernel α 1 0)⟫_ℂ).re = _
    rw [rankOne_apply, inner_smul_right, ← inner_conj_symm (normPluriharmonicKernel α 1 0) e,
      hinner_0, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_inv, ← sq,
      norm_pluriharmonicKernel_sq, hw_norm, one_pow]
  have hexp_gt : 1 < 2 * Real.exp (1 / α) - 1 := by
    have hexp1 : 1 < Real.exp (1 / α) := Real.one_lt_exp_iff.mpr (one_div_pos.mpr hα)
    linarith
  have ht_pos : 0 < (2 * Real.exp (1 / α) - 1)⁻¹ := inv_pos.mpr (by linarith)
  have ht_lt1 : (2 * Real.exp (1 / α) - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hexp_gt
  refine ⟨T, hT_pos, 0, ?_⟩
  rw [hT_sq, ht_val, Real.rpow_two]
  nlinarith

end OperatorPowerInequalities

end Papers.arxiv_2605_23256
