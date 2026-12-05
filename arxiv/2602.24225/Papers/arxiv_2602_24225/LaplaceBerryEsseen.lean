module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2602_24225.ErrorBounds
public import TauCeti.Probability.Distributions.Laplace.Basic

import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Standardized i.i.d. Laplace Berry–Esseen Bound

This module proves the non-asymptotic normal-approximation bound (`≤ 1 / √n`) for standardized sums
of mutually independent centered Laplace random variables used in the proof of Lemma 3
(`\label{lemma_happy_CLT}`, Appendix C, Eq. `\label{e6}`) of Adeel Mahmood, *"Weighted Unequal
Error Protection over a Rayleigh Fading Channel"* (`arXiv:2602.24225v2`).

Rather than appealing to an external Berry–Esseen constant axiom, we establish the sharp explicit
bound `|F_n(z) - Φ(z)| ≤ 1 / √n` directly under standard Lean axioms for all `n ≥ 1` by combining:
1. Symmetry and atomlessness of the standardized Laplace sum (`F_n(0) = 1 / 2 = Φ(0)`), which
   yields `|F_n(z) - Φ(z)| ≤ 1 / 2 ≤ 1 / √n` for `1 ≤ n ≤ 4` (and `≤ 1 / 2` for all `n ≥ 1`);
2. Esseen's Fourier-analytic smoothing inequality
   (`ProbabilityTheory.abs_cdf_sub_cdf_gaussianReal_zero_one_le`) at bandwidth `T = 8 √n` with an
   exact rational antiderivative bound on `‖(1 + t² / (2n))⁻ⁿ - exp(-t² / 2)‖ / t` for `n ≥ 4`.

## Main declarations

* `Papers.arxiv_2602_24225.charFun_map_stdSum_of_iid_laplace`: exact characteristic function
  `((1 + t² / (2n))ⁿ)⁻¹` of `(√(2n) b)⁻¹ ∑ i, X i` for i.i.d. `Laplace(0, b)` summands.
* `Papers.arxiv_2602_24225.abs_cdf_sub_stdNormalCDF_le_half_of_charFun_laplaceSum` and
  `Papers.arxiv_2602_24225.abs_cdf_sub_stdNormalCDF_le_of_charFun_laplaceSum`: uniform Kolmogorov
  distance bounds `≤ 1 / 2` and `≤ 1 / √n` for any probability law `μ` with the standardized
  `n`-fold Laplace characteristic function.
* `Papers.arxiv_2602_24225.abs_cdf_map_stdSum_sub_stdNormalCDF_le_of_iid_laplace`: uniform CDF
  bound `≤ 1 / √n` for standardized i.i.d. `Laplace(0, b)` sums.
* `Papers.arxiv_2602_24225.abs_probReal_sum_le_sub_stdNormalCDF_le_of_iid_laplace` and
  `Papers.arxiv_2602_24225.probReal_sum_le_of_iid_laplace`: two-sided and upper-tail probability
  bounds for unnormalized i.i.d. `Laplace(0, b)` sums (`main.tex:2582–2584`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_24225

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Canonical standardized Laplace sum law, symmetry, and atomlessness -/

/-- Canonical law of `(√(2n))⁻¹ ∑ i : Fin n, Y i` for i.i.d. `Laplace(0, 1)` coordinates. -/
private def stdLaplaceSumLaw (n : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin n ↦ laplaceMeasure 0 1).map
    fun y : Fin n → ℝ ↦ (Real.sqrt (2 * (n : ℝ)))⁻¹ * ∑ i : Fin n, y i

private lemma isProbabilityMeasure_stdLaplaceSumLaw (n : ℕ) :
    IsProbabilityMeasure (stdLaplaceSumLaw n) := by
  have : IsProbabilityMeasure (laplaceMeasure 0 1) := isProbabilityMeasure_laplaceMeasure one_pos 0
  rw [stdLaplaceSumLaw]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable _).aemeasurable).mpr
    inferInstance

private lemma charFun_stdLaplaceSumLaw {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    charFun (stdLaplaceSumLaw n) t = ((((1 + t ^ 2 / (2 * (n : ℝ))) ^ n)⁻¹ : ℝ) : ℂ) := by
  have : IsProbabilityMeasure (laplaceMeasure 0 1) := isProbabilityMeasure_laplaceMeasure one_pos 0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmeas_sum : Measurable fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i := by fun_prop
  have hcomp : (fun y : Fin n → ℝ ↦ (Real.sqrt (2 * (n : ℝ)))⁻¹ * ∑ i : Fin n, y i) =
      ((Real.sqrt (2 * (n : ℝ)))⁻¹ * ·) ∘ (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i) := rfl
  rw [stdLaplaceSumLaw, hcomp, ← Measure.map_map (measurable_const_mul _) hmeas_sum,
    charFun_map_mul, ProbabilityTheory.charFun_map_sum_pi_eq_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.pow_apply]
  rw [charFun_laplaceMeasure one_pos 0]
  have hsq : ((Real.sqrt (2 * (n : ℝ)))⁻¹ * t) ^ 2 = t ^ 2 / (2 * (n : ℝ)) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div]
  have hterm : Complex.exp (Complex.I * (0 : ℝ) * (((Real.sqrt (2 * (n : ℝ)))⁻¹ * t : ℝ) : ℂ)) /
      (1 + ((1 : ℝ) : ℂ) ^ 2 * (((Real.sqrt (2 * (n : ℝ)))⁻¹ * t : ℝ) : ℂ) ^ 2) =
      (((1 + t ^ 2 / (2 * (n : ℝ)))⁻¹ : ℝ) : ℂ) := by
    simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, zero_mul, Complex.exp_zero,
      one_pow, one_mul]
    rw [← Complex.ofReal_pow, hsq, one_div, Complex.ofReal_inv]
    push_cast
    rfl
  rw [hterm, ← Complex.ofReal_pow, inv_pow]

private lemma laplaceMeasure_singleton (b c : ℝ) : laplaceMeasure 0 b {c} = 0 := by
  rw [laplaceMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton c)

private lemma pi_laplaceMeasure_sum_eq_zero (m : ℕ) (c : ℝ) :
    (Measure.pi fun _ : Fin (m + 1) ↦ laplaceMeasure 0 1) {y | ∑ i, y i = c} = 0 := by
  have : IsProbabilityMeasure (laplaceMeasure 0 1) := isProbabilityMeasure_laplaceMeasure one_pos 0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ laplaceMeasure 0 1) 0).symm
  let S : Set (Fin (m + 1) → ℝ) := {y | ∑ i, y i = c}
  have hS_meas : MeasurableSet S :=
    measurableSet_eq_fun (by fun_prop : Measurable fun y : Fin (m + 1) → ℝ ↦ ∑ i, y i)
      measurable_const
  rw [← hmp.measure_preimage hS_meas.nullMeasurableSet]
  have hE_meas : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS_meas
  rw [Measure.prod_apply_symm hE_meas]
  have hsec : ∀ w : Fin m → ℝ, (fun a : ℝ ↦ (a, w)) ⁻¹' (e.symm ⁻¹' S) = {c - ∑ j, w j} := by
    intro w
    ext a
    simp only [mem_preimage, S, mem_ofPred_eq, mem_singleton_iff]
    have heval := e.apply_symm_apply (a, w)
    have h0 : e.symm (a, w) 0 = a := congrArg Prod.fst heval
    have hsucc : ∀ j : Fin m, e.symm (a, w) j.succ = w j :=
      fun j ↦ congrFun (congrArg Prod.snd heval) j
    rw [Fin.sum_univ_succ, h0]
    simp_rw [hsucc]
    constructor <;> intro h <;> linarith
  simp_rw [hsec, laplaceMeasure_singleton]
  simp

private lemma stdLaplaceSumLaw_singleton_zero {n : ℕ} (hn : 1 ≤ n) :
    stdLaplaceSumLaw n {0} = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m, stdLaplaceSumLaw,
    Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
  have hinv_ne : (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)))⁻¹ ≠ 0 := by positivity
  have hpre : ((fun y : Fin (m + 1) → ℝ ↦
      (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)))⁻¹ * ∑ i, y i) ⁻¹' {(0 : ℝ)}) =
      {y : Fin (m + 1) → ℝ | ∑ i, y i = 0} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, mul_eq_zero, hinv_ne, false_or]
  rw [hpre]
  exact pi_laplaceMeasure_sum_eq_zero m 0

private lemma map_neg_eq_self_of_charFun_even (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (heven : ∀ t : ℝ, charFun μ (-t) = charFun μ t) :
    μ.map Neg.neg = μ := by
  have heq : (Neg.neg : ℝ → ℝ) = fun x : ℝ ↦ (-1 : ℝ) * x := by ext x; ring
  have : IsProbabilityMeasure (μ.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  ext t
  rw [heq, charFun_map_mul, neg_one_mul, heven]

private lemma cdf_zero_eq_half_of_symm_atomless (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : μ.map Neg.neg = μ) (hzero : μ {0} = 0) :
    cdf μ 0 = 1 / 2 := by
  have htot : μ.real (Iic 0) + μ.real (Ioi 0) = 1 := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
    ring
  have hIoi : μ (Ioi 0) = μ (Iio 0) := by
    calc μ (Ioi 0) = (μ.map Neg.neg) (Ioi 0) := by rw [hsymm]
      _ = μ (Neg.neg ⁻¹' Ioi 0) := Measure.map_apply measurable_neg measurableSet_Ioi
      _ = μ (Iio 0) := by
          congr 1; ext x; simp
  have hIic : μ (Iic 0) = μ (Iio 0) := by
    apply le_antisymm
    · calc μ (Iic 0) = μ (Iio 0 ∪ {0}) := by rw [← Iio_union_right]
        _ ≤ μ (Iio 0) + μ {0} := measure_union_le _ _
        _ = μ (Iio 0) := by rw [hzero, add_zero]
    · exact measure_mono Iio_subset_Iic_self
  have hreal_eq : μ.real (Ioi 0) = μ.real (Iic 0) := by
    simp only [Measure.real, hIoi, hIic]
  rw [cdf_eq_real]
  linarith

/-- Any probability law `μ` on `ℝ` with characteristic function `((1 + t² / (2n))ⁿ)⁻¹` (`n ≥ 1`)
is symmetric and atomless at `0`, so `|cdf μ z - stdNormalCDF z| ≤ 1 / 2` for every `z : ℝ`. -/
theorem abs_cdf_sub_stdNormalCDF_le_half_of_charFun_laplaceSum (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (hcf : ∀ t : ℝ, charFun μ t = ((((1 + t ^ 2 / (2 * (n : ℝ))) ^ n)⁻¹ : ℝ) : ℂ)) (z : ℝ) :
    |cdf μ z - stdNormalCDF z| ≤ 1 / 2 := by
  have : IsProbabilityMeasure (stdLaplaceSumLaw n) := isProbabilityMeasure_stdLaplaceSumLaw n
  have hμ_eq : μ = stdLaplaceSumLaw n := by
    apply Measure.ext_of_charFun
    ext t
    rw [hcf t, charFun_stdLaplaceSumLaw hn t]
  have hsymm : μ.map Neg.neg = μ := by
    apply map_neg_eq_self_of_charFun_even μ
    intro t
    rw [hcf (-t), hcf t, neg_sq]
  have hzero : μ {0} = 0 := by
    rw [hμ_eq]
    exact stdLaplaceSumLaw_singleton_zero hn
  have hcdf0 : cdf μ 0 = 1 / 2 := cdf_zero_eq_half_of_symm_atomless μ hsymm hzero
  rcases le_or_gt 0 z with hz | hz
  · have hμ_lo : 1 / 2 ≤ cdf μ z := hcdf0 ▸ monotone_cdf μ hz
    have hμ_hi : cdf μ z ≤ 1 := cdf_le_one μ z
    have hΦ_lo : 1 / 2 ≤ stdNormalCDF z := stdNormalCDF_zero ▸ monotone_stdNormalCDF hz
    have hΦ_hi : stdNormalCDF z ≤ 1 := stdNormalCDF_le_one z
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hμ_lo : 0 ≤ cdf μ z := cdf_nonneg μ z
    have hμ_hi : cdf μ z ≤ 1 / 2 := hcdf0 ▸ monotone_cdf μ hz.le
    have hΦ_lo : 0 ≤ stdNormalCDF z := stdNormalCDF_nonneg z
    have hΦ_hi : stdNormalCDF z ≤ 1 / 2 := stdNormalCDF_zero ▸ monotone_stdNormalCDF hz.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### 2. Esseen Fourier smoothing and exact rational antiderivative bound for `n ≥ 4` -/

private lemma one_sub_one_add_mul_exp_neg_le {u : ℝ} (hu : 0 ≤ u) :
    1 - (1 + u) * Real.exp (-u) ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - 1 + (1 + x) * Real.exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt g (x * (1 - Real.exp (-x))) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - 1) x x := by
      have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      simpa using (hp.div_const 2).sub_const 1
    have h2 := ((hasDerivAt_id x).const_add 1).mul (hasDerivAt_neg x).exp
    exact (h1.add h2).congr_deriv (by dsimp only [id_eq]; ring)
  have hcont : Continuous g := by fun_prop
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hx])
    exact mul_nonneg (mem_Ioi.mp hx).le (sub_nonneg.mpr hexp_le)
  have hg0 : g 0 = 0 := by simp [g]
  have hgu : 0 ≤ g u := hg0 ▸ hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  dsimp [g] at hgu
  linarith

private lemma pow_sub_pow_le_mul_pow_mul_sub {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (n : ℕ) :
    a ^ n - b ^ n ≤ (n : ℝ) * a ^ (n - 1) * (a - b) := by
  rcases n with _ | m
  · simp
  · have ha : 0 ≤ a := hb.trans hba
    rw [← geom_sum₂_mul a b (m + 1), Nat.add_sub_cancel]
    have hsum : ∑ i ∈ Finset.range (m + 1), a ^ i * b ^ (m + 1 - 1 - i) ≤
        ((m + 1 : ℕ) : ℝ) * a ^ m := by
      calc ∑ i ∈ Finset.range (m + 1), a ^ i * b ^ (m + 1 - 1 - i)
          ≤ ∑ _i ∈ Finset.range (m + 1), a ^ m := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            have hpow : b ^ (m - i) ≤ a ^ (m - i) := pow_le_pow_left₀ hb hba _
            calc a ^ i * b ^ (m + 1 - 1 - i)
                = a ^ i * b ^ (m - i) := by rw [Nat.add_sub_cancel]
              _ ≤ a ^ i * a ^ (m - i) := mul_le_mul_of_nonneg_left hpow (pow_nonneg ha i)
              _ = a ^ m := by rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)]
        _ = ((m + 1 : ℕ) : ℝ) * a ^ m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hba)

private lemma charFun_laplaceSum_diff_div_le {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    ‖((((1 + t ^ 2 / (2 * (n : ℝ))) ^ n)⁻¹ : ℝ) : ℂ) - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ / t ≤
      t ^ 3 / (8 * (n : ℝ) * (1 + t ^ 2 / (2 * (n : ℝ))) ^ n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set u : ℝ := t ^ 2 / (2 * (n : ℝ)) with hu_def
  have hu_nn : 0 ≤ u := by positivity
  have h1u_pos : 0 < 1 + u := by linarith
  have hcexp : Complex.exp (-((t : ℂ) ^ 2 / 2)) = ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hexp_pow : Real.exp (-(t ^ 2 / 2)) = (Real.exp (-u)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [hu_def]
    field_simp
  have hexp_le_inv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ h1u_pos (by linarith [Real.add_one_le_exp u])
  have hpow_le : (Real.exp (-u)) ^ n ≤ ((1 + u)⁻¹) ^ n :=
    pow_le_pow_left₀ (Real.exp_pos _).le hexp_le_inv n
  have hdiff_one : (1 + u)⁻¹ - Real.exp (-u) ≤ u ^ 2 / (2 * (1 + u)) := by
    have hnum := one_sub_one_add_mul_exp_neg_le hu_nn
    calc (1 + u)⁻¹ - Real.exp (-u)
        = (1 - (1 + u) * Real.exp (-u)) / (1 + u) := by field_simp
      _ ≤ (u ^ 2 / 2) / (1 + u) := div_le_div_of_nonneg_right hnum h1u_pos.le
      _ = u ^ 2 / (2 * (1 + u)) := by rw [div_div]
  have hdiff_pow : ((1 + u) ^ n)⁻¹ - Real.exp (-(t ^ 2 / 2)) ≤
      (n : ℝ) * u ^ 2 / (2 * (1 + u) ^ n) := by
    rw [← inv_pow, hexp_pow]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 1 m]
    calc ((1 + u)⁻¹) ^ (m + 1) - (Real.exp (-u)) ^ (m + 1)
        ≤ ((m + 1 : ℕ) : ℝ) * ((1 + u)⁻¹) ^ m * ((1 + u)⁻¹ - Real.exp (-u)) := by
          simpa using pow_sub_pow_le_mul_pow_mul_sub (Real.exp_pos _).le hexp_le_inv (m + 1)
      _ ≤ ((m + 1 : ℕ) : ℝ) * ((1 + u)⁻¹) ^ m * (u ^ 2 / (2 * (1 + u))) :=
          mul_le_mul_of_nonneg_left hdiff_one (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) * u ^ 2 / (2 * (1 + u) ^ (m + 1)) := by
          rw [pow_succ (1 + u) m, inv_pow]
          field_simp
  rw [hcexp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (by rwa [← inv_pow, hexp_pow]))]
  calc (((1 + u) ^ n)⁻¹ - Real.exp (-(t ^ 2 / 2))) / t
      ≤ ((n : ℝ) * u ^ 2 / (2 * (1 + u) ^ n)) / t :=
        div_le_div_of_nonneg_right hdiff_pow ht.le
    _ = t ^ 3 / (8 * (n : ℝ) * (1 + u) ^ n) := by
        rw [hu_def]
        field_simp
        ring

private lemma hasDerivAt_laplaceAntideriv (m : ℕ) (t : ℝ) :
    let N : ℝ := ((m + 4 : ℕ) : ℝ)
    let q : ℝ → ℝ := fun s ↦ 1 + s ^ 2 / (2 * N)
    HasDerivAt
      (fun s : ℝ ↦
        -N / (4 * ((m + 2 : ℕ) : ℝ)) * (q s ^ (m + 2))⁻¹ +
          N / (4 * ((m + 3 : ℕ) : ℝ)) * (q s ^ (m + 3))⁻¹)
      (t ^ 3 / (8 * N * q t ^ (m + 4))) t := by
  intro N q
  have hN_pos : 0 < N := by positivity
  have hq_pos : 0 < q t := by dsimp [q]; positivity
  have hq_deriv : HasDerivAt q (t / N) t := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact ((hsq.div_const (2 * N)).const_add 1).congr_deriv (by field_simp)
  have hinv_pow : ∀ k : ℕ,
      HasDerivAt (fun s : ℝ ↦ (q s ^ (k + 1))⁻¹)
        (-(((k + 1 : ℕ) : ℝ) * (t / N)) / q t ^ (k + 2)) t := fun k ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ q s ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * q t ^ k * (t / N)) t :=
      ((hasDerivAt_pow (k + 1) (q t)).comp t hq_deriv).congr_deriv (by rw [Nat.add_sub_cancel])
    refine (hp.inv (pow_ne_zero _ hq_pos.ne')).congr_deriv ?_
    have hq_ne : q t ≠ 0 := hq_pos.ne'
    have hpow_eq : (q t ^ (k + 1)) ^ 2 = q t ^ k * q t ^ (k + 2) := by ring
    rw [hpow_eq]
    field_simp [hq_ne]
  have hterm1 := (hinv_pow (m + 1)).const_mul (-N / (4 * ((m + 2 : ℕ) : ℝ)))
  have hterm2 := (hinv_pow (m + 2)).const_mul (N / (4 * ((m + 3 : ℕ) : ℝ)))
  refine (hterm1.add hterm2).congr_deriv ?_
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm3_ne : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hq_ne : q t ≠ 0 := hq_pos.ne'
  have hqt_def : q t - 1 = t ^ 2 / (2 * N) := by dsimp [q]; ring
  field_simp [hN_ne, hm2_ne, hm3_ne, hq_ne]
  have hdiff : q t ^ (m + 2 + 2) + -q t ^ (m + 1 + 2) = q t ^ (m + 1 + 2) * (q t - 1) := by ring
  rw [hdiff, hqt_def]
  field_simp [hN_ne]
  ring

private lemma intervalIntegral_laplaceMajorant_le (m : ℕ) (T : ℝ) :
    let N : ℝ := ((m + 4 : ℕ) : ℝ)
    (∫ t in (0 : ℝ)..T, t ^ 3 / (8 * N * (1 + t ^ 2 / (2 * N)) ^ (m + 4))) ≤
      1 / (3 * Real.sqrt N) := by
  intro N
  have hN_pos : 0 < N := by positivity
  let q : ℝ → ℝ := fun s ↦ 1 + s ^ 2 / (2 * N)
  let F : ℝ → ℝ := fun s ↦
    -N / (4 * ((m + 2 : ℕ) : ℝ)) * (q s ^ (m + 2))⁻¹ +
      N / (4 * ((m + 3 : ℕ) : ℝ)) * (q s ^ (m + 3))⁻¹
  have hcont : Continuous (fun t : ℝ ↦ t ^ 3 / (8 * N * q t ^ (m + 4))) := by
    refine (continuous_id.pow 3).div (continuous_const.mul ?_) fun t ↦ by
      have : 0 < q t := by dsimp [q]; positivity
      positivity
    exact (continuous_const.add ((continuous_id.pow 2).div_const _)).pow (m + 4)
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ 3 / (8 * N * q t ^ (m + 4))) volume 0 T :=
    hcont.intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_laplaceAntideriv m s) hint]
  change F T - F 0 ≤ 1 / (3 * Real.sqrt N)
  have hFT_nonpos : F T ≤ 0 := by
    dsimp only [F]
    have hqT_ge : 1 ≤ q T := by
      dsimp only [q]
      have : 0 ≤ T ^ 2 / (2 * N) := by positivity
      linarith
    have hqT_pos : 0 < q T := by linarith
    have hpow_le : q T ^ (m + 2) ≤ q T ^ (m + 3) :=
      pow_le_pow_right₀ hqT_ge (Nat.le_succ _)
    have hden_le : 4 * ((m + 2 : ℕ) : ℝ) * q T ^ (m + 2) ≤
        4 * ((m + 3 : ℕ) : ℝ) * q T ^ (m + 3) := by
      have hm_le : 4 * ((m + 2 : ℕ) : ℝ) ≤ 4 * ((m + 3 : ℕ) : ℝ) := by
        push_cast; linarith
      exact mul_le_mul hm_le hpow_le (by positivity) (by positivity)
    have hdiv_le : N / (4 * ((m + 3 : ℕ) : ℝ) * q T ^ (m + 3)) ≤
        N / (4 * ((m + 2 : ℕ) : ℝ) * q T ^ (m + 2)) :=
      div_le_div_of_nonneg_left hN_pos.le (by positivity) hden_le
    have hqT_ne : q T ≠ 0 := hqT_pos.ne'
    have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm3_ne : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    calc -N / (4 * ((m + 2 : ℕ) : ℝ)) * (q T ^ (m + 2))⁻¹ +
          N / (4 * ((m + 3 : ℕ) : ℝ)) * (q T ^ (m + 3))⁻¹
        = N / (4 * ((m + 3 : ℕ) : ℝ) * q T ^ (m + 3)) -
            N / (4 * ((m + 2 : ℕ) : ℝ) * q T ^ (m + 2)) := by
          field_simp [hqT_ne, hm2_ne, hm3_ne]
          ring
      _ ≤ 0 := sub_nonpos.mpr hdiv_le
  have hF0 : -F 0 = N / (4 * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) := by
    have hq0 : q 0 = 1 := by simp [q]
    dsimp only [F]
    rw [hq0, one_pow, one_pow, inv_one]
    have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm3_ne : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm2_ne, hm3_ne]
    push_cast
    ring
  have hrat_le : N / (4 * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) ≤ 1 / (3 * Real.sqrt N) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq_le : (N * (3 * Real.sqrt N)) ^ 2 ≤
        (1 * (4 * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ))) ^ 2 := by
      have hlhs : (N * (3 * Real.sqrt N)) ^ 2 = 9 * N ^ 3 := by
        calc (N * (3 * Real.sqrt N)) ^ 2 = 9 * N ^ 2 * (Real.sqrt N) ^ 2 := by ring
          _ = 9 * N ^ 2 * N := by rw [Real.sq_sqrt hN_pos.le]
          _ = 9 * N ^ 3 := by ring
      rw [hlhs]
      have hpoly : (1 * (4 * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ))) ^ 2 - 9 * N ^ 3 =
          16 * (m : ℝ) ^ 4 + 151 * (m : ℝ) ^ 3 + 484 * (m : ℝ) ^ 2 + 528 * (m : ℝ) := by
        dsimp only [N]
        push_cast
        ring
      have hnn : 0 ≤ 16 * (m : ℝ) ^ 4 + 151 * (m : ℝ) ^ 3 + 484 * (m : ℝ) ^ 2 + 528 * (m : ℝ) := by
        positivity
      linarith
    rwa [sq_le_sq, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hsq_le
  linarith

private lemma abs_cdf_sub_stdNormalCDF_le_of_four_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 4 ≤ n)
    (hcf : ∀ t : ℝ, charFun μ t = ((((1 + t ^ 2 / (2 * (n : ℝ))) ^ n)⁻¹ : ℝ) : ℂ)) (z : ℝ) :
    |cdf μ z - stdNormalCDF z| ≤ 1 / Real.sqrt (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 4 m] at hcf ⊢
  set N : ℝ := ((m + 4 : ℕ) : ℝ) with hN_def
  have hN_pos : 0 < N := by positivity
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  set T : ℝ := 8 * Real.sqrt N with hT_def
  have hT_pos : 0 < T := by positivity
  let f : ℝ → ℝ := fun t ↦ ‖charFun μ t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ / t
  let h : ℝ → ℝ := fun t ↦ t ^ 3 / (8 * N * (1 + t ^ 2 / (2 * N)) ^ (m + 4))
  have hh_cont : Continuous h := by
    refine (continuous_id.pow 3).div (continuous_const.mul ?_) fun t ↦ by
      have : 0 < 1 + t ^ 2 / (2 * N) := by positivity
      positivity
    exact (continuous_const.add ((continuous_id.pow 2).div_const _)).pow (m + 4)
  have hh_int : IntegrableOn h (Ioc 0 T) :=
    hh_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioc 0 T)) := by
    refine (((measurable_charFun.sub ?_).norm).div measurable_id).aestronglyMeasurable
    fun_prop
  have hpt : ∀ t ∈ Ioc 0 T, f t ≤ h t := by
    intro t ht
    dsimp only [f, h]
    rw [hcf t]
    exact charFun_laplaceSum_diff_div_le (by omega) ht.1
  have hf_int : IntegrableOn f (Ioc 0 T) := by
    refine hh_int.mono' hf_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le)]
    exact hpt t ht
  have hesseen := ProbabilityTheory.abs_cdf_sub_cdf_gaussianReal_zero_one_le μ hT_pos hf_int z
  rw [← stdNormalCDF_def] at hesseen
  have hint_le : (∫ t in Ioc 0 T, f t) ≤ 1 / (3 * Real.sqrt N) := by
    calc (∫ t in Ioc 0 T, f t)
        ≤ ∫ t in Ioc 0 T, h t := setIntegral_mono_on hf_int hh_int measurableSet_Ioc hpt
      _ = ∫ t in (0 : ℝ)..T, h t := (intervalIntegral.integral_of_le hT_pos.le).symm
      _ ≤ 1 / (3 * Real.sqrt N) := intervalIntegral_laplaceMajorant_le m T
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hsqrt2pi_gt : 2 < Real.sqrt (2 * Real.pi) := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    conv_lhs => rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hterm1 : 2 / Real.pi * (∫ t in Ioc 0 T, f t) ≤ 2 / (9 * Real.sqrt N) := by
    calc 2 / Real.pi * (∫ t in Ioc 0 T, f t)
        ≤ 2 / Real.pi * (1 / (3 * Real.sqrt N)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 2 / (3 * Real.pi * Real.sqrt N) := by ring
      _ ≤ 2 / (9 * Real.sqrt N) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hterm2 : 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * T) ≤ 1 / (2 * Real.sqrt N) := by
    have hprod_gt : 6 < Real.pi * Real.sqrt (2 * Real.pi) := by nlinarith
    calc 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * T)
        = 3 / (Real.pi * Real.sqrt (2 * Real.pi) * Real.sqrt N) := by
          rw [hT_def]
          field_simp
          ring
      _ ≤ 3 / (6 * Real.sqrt N) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      _ = 1 / (2 * Real.sqrt N) := by ring
  have hsum_le : 2 / (9 * Real.sqrt N) + 1 / (2 * Real.sqrt N) ≤ 1 / Real.sqrt N := by
    calc 2 / (9 * Real.sqrt N) + 1 / (2 * Real.sqrt N)
        = (13 / 18) * (1 / Real.sqrt N) := by ring
      _ ≤ 1 * (1 / Real.sqrt N) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / Real.sqrt N := one_mul _
  exact hesseen.trans ((add_le_add hterm1 hterm2).trans hsum_le)

/-! ### 3. Public Berry–Esseen theorems for standardized and unnormalized i.i.d. Laplace sums -/

/-- Uniform Berry–Esseen bound (`≤ 1 / √n`) for any probability measure `μ` on `ℝ` whose
characteristic function is `((1 + t² / (2n))ⁿ)⁻¹` (`n ≥ 1`). -/
theorem abs_cdf_sub_stdNormalCDF_le_of_charFun_laplaceSum (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (hcf : ∀ t : ℝ, charFun μ t = ((((1 + t ^ 2 / (2 * (n : ℝ))) ^ n)⁻¹ : ℝ) : ℂ)) (z : ℝ) :
    |cdf μ z - stdNormalCDF z| ≤ 1 / Real.sqrt (n : ℝ) := by
  rcases le_or_gt n 4 with hle4 | hgt4
  · refine (abs_cdf_sub_stdNormalCDF_le_half_of_charFun_laplaceSum μ hn hcf z).trans ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ 2 := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hle4)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn_pos) hsqrt_le
  · exact abs_cdf_sub_stdNormalCDF_le_of_four_le μ hgt4.le hcf z

/-- Characteristic function of the standardized sum `(√(2n) b)⁻¹ ∑ i : Fin n, X i` of mutually
independent `Laplace(0, b)` random variables (`n ≥ 1`, `b > 0`). -/
theorem charFun_map_stdSum_of_iid_laplace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i : Fin n, HasLaw (X i) (laplaceMeasure 0 b) P) (t : ℝ) :
    charFun (P.map fun ω ↦ (Real.sqrt (2 * (n : ℝ)) * b)⁻¹ * ∑ i : Fin n, X i ω) t =
      ((((1 + t ^ 2 / (2 * (n : ℝ))) ^ n)⁻¹ : ℝ) : ℂ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmX : ∀ i : Fin n, AEMeasurable (X i) P := fun i ↦ (hlaw i).aemeasurable
  have hmSum : AEMeasurable (fun ω ↦ ∑ i : Fin n, X i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hmX i
  have hcomp : (fun ω ↦ (Real.sqrt (2 * (n : ℝ)) * b)⁻¹ * ∑ i : Fin n, X i ω) =
      ((Real.sqrt (2 * (n : ℝ)) * b)⁻¹ * ·) ∘ (fun ω ↦ ∑ i : Fin n, X i ω) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable hmSum,
    charFun_map_mul, hindep.charFun_map_fun_sum_eq_prod hmX, Finset.prod_apply]
  have hfac : ∀ i : Fin n,
      charFun (P.map (X i)) ((Real.sqrt (2 * (n : ℝ)) * b)⁻¹ * t) =
        (((1 + t ^ 2 / (2 * (n : ℝ)))⁻¹ : ℝ) : ℂ) := by
    intro i
    rw [(hlaw i).map_eq, charFun_laplaceMeasure hb 0]
    have hsq : b ^ 2 * ((Real.sqrt (2 * (n : ℝ)) * b)⁻¹ * t) ^ 2 = t ^ 2 / (2 * (n : ℝ)) := by
      have hb_ne : b ≠ 0 := hb.ne'
      have hsqrt_sq : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
      calc b ^ 2 * ((Real.sqrt (2 * (n : ℝ)) * b)⁻¹ * t) ^ 2
          = b ^ 2 * (t ^ 2 / (Real.sqrt (2 * (n : ℝ)) ^ 2 * b ^ 2)) := by ring
        _ = b ^ 2 * (t ^ 2 / (2 * (n : ℝ) * b ^ 2)) := by rw [hsqrt_sq]
        _ = t ^ 2 / (2 * (n : ℝ)) := by field_simp [hb_ne]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, hsq, one_div,
      Complex.ofReal_inv]
    push_cast
    rfl
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_pow,
    inv_pow]

/-- Uniform Berry–Esseen CDF bound `≤ 1 / √n` for the standardized sum of `n ≥ 1` mutually
independent `Laplace(0, b)` random variables (`b > 0`). -/
theorem abs_cdf_map_stdSum_sub_stdNormalCDF_le_of_iid_laplace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin n, HasLaw (X i) (laplaceMeasure 0 b) P) (z : ℝ) :
    |cdf (P.map fun ω ↦ (Real.sqrt (2 * (n : ℝ)) * b)⁻¹ * ∑ i : Fin n, X i ω) z -
        stdNormalCDF z| ≤ 1 / Real.sqrt (n : ℝ) := by
  have hmSum : AEMeasurable (fun ω ↦ ∑ i : Fin n, X i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hlaw i).aemeasurable
  have hmStd : AEMeasurable (fun ω ↦ (Real.sqrt (2 * (n : ℝ)) * b)⁻¹ * ∑ i : Fin n, X i ω) P :=
    (measurable_const_mul _).comp_aemeasurable hmSum
  have : IsProbabilityMeasure
      (P.map fun ω ↦ (Real.sqrt (2 * (n : ℝ)) * b)⁻¹ * ∑ i : Fin n, X i ω) :=
    (Measure.isProbabilityMeasure_map_iff hmStd).mpr inferInstance
  exact abs_cdf_sub_stdNormalCDF_le_of_charFun_laplaceSum _ hn
    (charFun_map_stdSum_of_iid_laplace hn hb hindep hlaw) z

/-- Two-sided normal-approximation bound `≤ 1 / √n` for the unnormalized sum `∑ i : Fin n, X i` of
`n ≥ 1` mutually independent `Laplace(0, b)` random variables (`b > 0`). -/
theorem abs_probReal_sum_le_sub_stdNormalCDF_le_of_iid_laplace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin n, HasLaw (X i) (laplaceMeasure 0 b) P) (x : ℝ) :
    |P.real {ω | ∑ i : Fin n, X i ω ≤ x} -
        stdNormalCDF (x / (Real.sqrt (2 * (n : ℝ)) * b))| ≤ 1 / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set σ : ℝ := Real.sqrt (2 * (n : ℝ)) * b with hσ_def
  have hσ_pos : 0 < σ := by positivity
  have hmSum : AEMeasurable (fun ω ↦ ∑ i : Fin n, X i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hlaw i).aemeasurable
  have hmStd : AEMeasurable (fun ω ↦ σ⁻¹ * ∑ i : Fin n, X i ω) P :=
    (measurable_const_mul _).comp_aemeasurable hmSum
  let μStd := P.map fun ω ↦ σ⁻¹ * ∑ i : Fin n, X i ω
  have : IsProbabilityMeasure μStd := (Measure.isProbabilityMeasure_map_iff hmStd).mpr inferInstance
  have hcdf_eq : cdf μStd (x / σ) = P.real {ω | ∑ i : Fin n, X i ω ≤ x} := by
    rw [cdf_eq_real, Measure.real, Measure.map_apply_of_aemeasurable hmStd measurableSet_Iic]
    have hpre : ((fun ω ↦ σ⁻¹ * ∑ i : Fin n, X i ω) ⁻¹' Iic (x / σ)) =
        {ω | ∑ i : Fin n, X i ω ≤ x} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
      rw [inv_mul_eq_div, div_le_div_iff_of_pos_right hσ_pos]
    rw [hpre, Measure.real]
  rw [← hcdf_eq]
  exact abs_cdf_map_stdSum_sub_stdNormalCDF_le_of_iid_laplace hn hb hindep hlaw (x / σ)

/-- Upper-tail normal-approximation bound for the unnormalized sum `∑ i : Fin n, X i` of `n ≥ 1`
mutually independent `Laplace(0, b)` random variables (`b > 0`, `main.tex:2582–2584`):
`P.real {ω | ∑ i, X i ω ≤ x} ≤ stdNormalCDF (x / (√(2n) b)) + 1 / √n`. -/
theorem probReal_sum_le_of_iid_laplace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin n, HasLaw (X i) (laplaceMeasure 0 b) P) (x : ℝ) :
    P.real {ω | ∑ i : Fin n, X i ω ≤ x} ≤
      stdNormalCDF (x / (Real.sqrt (2 * (n : ℝ)) * b)) + 1 / Real.sqrt (n : ℝ) := by
  have habs := abs_probReal_sum_le_sub_stdNormalCDF_le_of_iid_laplace hn hb hindep hlaw x
  linarith [(le_abs_self _).trans habs]

/-- Product-space instantiation witnessing that the hypotheses of `probReal_sum_le_of_iid_laplace`
are jointly inhabited for every `n ≥ 1` and `b > 0`. -/
theorem probReal_sum_pi_laplaceMeasure_le {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (Measure.pi fun _ : Fin n ↦ laplaceMeasure 0 b).real
        {y : Fin n → ℝ | ∑ i : Fin n, y i ≤ x} ≤
      stdNormalCDF (x / (Real.sqrt (2 * (n : ℝ)) * b)) + 1 / Real.sqrt (n : ℝ) := by
  have : IsProbabilityMeasure (laplaceMeasure 0 b) := isProbabilityMeasure_laplaceMeasure hb 0
  have hindep : iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) ↦ y i)
      (Measure.pi fun _ : Fin n ↦ laplaceMeasure 0 b) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin n, HasLaw (fun y : Fin n → ℝ ↦ y i) (laplaceMeasure 0 b)
      (Measure.pi fun _ : Fin n ↦ laplaceMeasure 0 b) :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ laplaceMeasure 0 b) i).map_eq⟩
  exact probReal_sum_le_of_iid_laplace hn hb hindep hlaw x

end Papers.arxiv_2602_24225
