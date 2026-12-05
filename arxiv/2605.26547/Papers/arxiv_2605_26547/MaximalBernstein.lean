module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2605_26547.MartingaleBounds

/-!
# Maximal Bernstein Inequality for Martingales

Finite-horizon maximal tail inequality for martingale difference sequences satisfying conditional
Bernstein moment bounds, proved via conditional Taylor expansion, exponential supermartingales,
and Ville's maximal inequality.

## Main declarations

* `Papers.arxiv_2605_26547.measureReal_max_martingale_diff_ge_le_bernstein_weights`: maximal
  Bernstein bound with time-dependent weights `v t` (`∑ t < N, (v t) ^ 2 ≤ V`).
* `Papers.arxiv_2605_26547.measureReal_max_martingale_diff_ge_le_bernstein`: uniform-weight
  maximal Bernstein bound for `max_{1 ≤ n ≤ N} ∑ t ∈ Finset.range n, D t ω`.

## Source correspondence

* Bernstein–Ville block maximal estimate inside the proof of `\label{lem:weighted_scan_bounds}`
  (specifically around `\eqref{eq:weighted_block_maximal}`, `L2733-2777`):
  `Papers.arxiv_2605_26547.measureReal_max_martingale_diff_ge_le_bernstein_weights`,
  `Papers.arxiv_2605_26547.measureReal_max_martingale_diff_ge_le_bernstein`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 5. Maximal Bernstein inequality for martingales -/

section MaximalBernstein

private lemma summable_and_integrable_exp_of_bernstein
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (t : ℕ) {X : Ω → ℝ} (hX_int : Integrable X P)
    {v b lam : ℝ} (hb : 0 < b) (hlam0 : 0 < lam) (hlamb : lam * b < 1)
    (hmom : ∀ k ≥ 2, Integrable (fun ω ↦ |X ω| ^ k) P ∧
      (P[fun ω ↦ |X ω| ^ k | ℱ t] ≤ᵐ[P]
        fun _ ↦ (k.factorial : ℝ) / 2 * v ^ 2 * b ^ (k - 2))) :
    (∀ k : ℕ, Integrable (fun ω ↦ (lam * X ω) ^ k / (k.factorial : ℝ)) P) ∧
      (∀ k : ℕ, Integrable (fun ω ↦ (lam * |X ω|) ^ k / (k.factorial : ℝ)) P) ∧
      Summable (fun k : ℕ ↦ ∫ ω, ‖(lam * X ω) ^ k / (k.factorial : ℝ)‖ ∂P) ∧
      Integrable (fun ω ↦ Real.exp (lam * X ω)) P := by
  have hm : ℱ t ≤ mΩ := ℱ.le t
  let F : ℕ → Ω → ℝ := fun k ω ↦ (lam * X ω) ^ k / (k.factorial : ℝ)
  let Fabs : ℕ → Ω → ℝ := fun k ω ↦ (lam * |X ω|) ^ k / (k.factorial : ℝ)
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) P := by
    simpa only [F, div_eq_mul_inv, Pi.pow_apply] using
      ((hX_int.aestronglyMeasurable.const_mul lam).pow k).mul_const ((k.factorial : ℝ)⁻¹)
  have hFabs_int (k : ℕ) : Integrable (Fabs k) P := by
    rcases k with _ | _ | k
    · simp [Fabs]
    · simpa [Fabs, div_one, mul_pow] using hX_int.abs.const_mul lam
    · simpa only [Fabs, mul_pow] using (((hmom (k + 2) (by omega)).1.const_mul
        (lam ^ (k + 2))).div_const ((k + 2).factorial : ℝ))
  have hF_int (k : ℕ) : Integrable (F k) P := by
    refine (hFabs_int k).mono' (hF_meas k) (ae_of_all _ fun ω ↦ ?_)
    simp only [F, Fabs, Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_pos hlam0,
      Nat.abs_cast, le_rfl]
  have hnorm_F_eq (k : ℕ) (ω : Ω) : ‖F k ω‖ = Fabs k ω := by
    simp only [F, Fabs, Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_pos hlam0,
      Nat.abs_cast]
  have hsum_norm : Summable (fun k ↦ ∫ ω, ‖F k ω‖ ∂P) := by
    rw [← summable_nat_add_iff 2]
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hlamb).mul_left (lam ^ 2 * v ^ 2 / 2))
    have heval : ∫ ω, ‖F (k + 2) ω‖ ∂P =
        lam ^ (k + 2) * ((∫ ω, |X ω| ^ (k + 2) ∂P) * ((k + 2).factorial : ℝ)⁻¹) := by
      simp_rw [hnorm_F_eq, Fabs, mul_pow, div_eq_mul_inv]
      have hfn : (fun ω ↦ lam ^ (k + 2) * |X ω| ^ (k + 2) * ((k + 2).factorial : ℝ)⁻¹) =
          fun ω ↦ lam ^ (k + 2) * (|X ω| ^ (k + 2) * ((k + 2).factorial : ℝ)⁻¹) := by
        ext ω; ring
      rw [hfn, integral_const_mul, integral_mul_const]
    have hmom_int : ∫ ω, |X ω| ^ (k + 2) ∂P ≤
        ((k + 2).factorial : ℝ) / 2 * v ^ 2 * b ^ k := by
      rw [← integral_condExp hm]
      have hle := integral_mono_ae integrable_condExp (integrable_const _)
        (hmom (k + 2) (by omega)).2
      simpa [integral_const, probReal_univ] using hle
    rw [heval]
    calc lam ^ (k + 2) * ((∫ ω, |X ω| ^ (k + 2) ∂P) * ((k + 2).factorial : ℝ)⁻¹)
        ≤ lam ^ (k + 2) * ((((k + 2).factorial : ℝ) / 2 * v ^ 2 * b ^ k) *
            ((k + 2).factorial : ℝ)⁻¹) := by gcongr
      _ = lam ^ 2 * v ^ 2 / 2 * (lam * b) ^ k := by
          have hfac_ne : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
          rw [pow_add lam k 2]; field_simp [hfac_ne]; ring
  have hexp_abs_int : Integrable (fun ω ↦ Real.exp (lam * |X ω|)) P := by
    refine ⟨Real.continuous_exp.comp_aestronglyMeasurable
      (hX_int.abs.aestronglyMeasurable.const_mul lam), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    have hofReal (ω : Ω) :
        ENNReal.ofReal (Real.exp (lam * |X ω|)) = ∑' k, ENNReal.ofReal (Fabs k ω) := by
      have hs : HasSum (fun k ↦ Fabs k ω) (Real.exp (lam * |X ω|)) := by
        simpa only [Fabs, Real.exp_eq_exp_ℝ] using
          NormedSpace.expSeries_div_hasSum_exp (lam * |X ω|)
      rw [← hs.tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp [Fabs]; positivity) hs.summable
    simp_rw [hofReal]
    rw [lintegral_tsum fun k ↦ (hFabs_int k).aemeasurable.ennreal_ofReal]
    have hterm_eq (k : ℕ) :
        ∫⁻ ω, ENNReal.ofReal (Fabs k ω) ∂P = ENNReal.ofReal (∫ ω, ‖F k ω‖ ∂P) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hFabs_int k)
        (ae_of_all _ fun _ ↦ by dsimp [Fabs]; positivity)]
      simp_rw [hnorm_F_eq]
    simp_rw [hterm_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_norm).symm.trans_lt ENNReal.ofReal_lt_top
  have hexp_int : Integrable (fun ω ↦ Real.exp (lam * X ω)) P := by
    refine hexp_abs_int.mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hX_int.aestronglyMeasurable.const_mul lam))
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hlam0.le
  exact ⟨hF_int, hFabs_int, hsum_norm, hexp_int⟩

private lemma condExp_exp_mul_le_of_bernstein
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (t : ℕ) {X : Ω → ℝ}
    (hX_int : Integrable X P) (hmean : P[X | ℱ t] =ᵐ[P] 0)
    {v b lam : ℝ} (_hv : 0 ≤ v) (hb : 0 < b) (hlam0 : 0 < lam) (hlamb : lam * b < 1)
    (hmom : ∀ k ≥ 2, Integrable (fun ω ↦ |X ω| ^ k) P ∧
      (P[fun ω ↦ |X ω| ^ k | ℱ t] ≤ᵐ[P]
        fun _ ↦ (k.factorial : ℝ) / 2 * v ^ 2 * b ^ (k - 2))) :
    Integrable (fun ω ↦ Real.exp (lam * X ω)) P ∧
      (P[fun ω ↦ Real.exp (lam * X ω) | ℱ t] ≤ᵐ[P]
        fun _ ↦ Real.exp (lam ^ 2 * v ^ 2 / (2 * (1 - lam * b)))) := by
  have hm : ℱ t ≤ mΩ := ℱ.le t
  let F : ℕ → Ω → ℝ := fun k ω ↦ (lam * X ω) ^ k / (k.factorial : ℝ)
  let Fabs : ℕ → Ω → ℝ := fun k ω ↦ (lam * |X ω|) ^ k / (k.factorial : ℝ)
  have hbnd : (∀ k : ℕ, Integrable (F k) P) ∧ (∀ k : ℕ, Integrable (Fabs k) P) ∧
      Summable (fun k : ℕ ↦ ∫ ω, ‖F k ω‖ ∂P) ∧ Integrable (fun ω ↦ Real.exp (lam * X ω)) P :=
    summable_and_integrable_exp_of_bernstein (ℱ := ℱ) t hX_int hb hlam0 hlamb hmom
  rcases hbnd with ⟨hF_int, hFabs_int, hsum_norm, hexp_int⟩
  refine ⟨hexp_int, ?_⟩
  set g : ℝ := lam ^ 2 * v ^ 2 / (2 * (1 - lam * b))
  have hset_le (s : Set Ω) (hs : MeasurableSet[ℱ t] s) :
      ∫ ω in s, P[fun ω' ↦ Real.exp (lam * X ω') | ℱ t] ω ∂P ≤
        ∫ _ in s, Real.exp g ∂P := by
    have hs0 : MeasurableSet s := hm s hs
    rw [setIntegral_condExp hm hexp_int hs]
    have hsum_norm_s : Summable (fun k ↦ ∫ ω in s, ‖F k ω‖ ∂P) :=
      Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ setIntegral_le_integral (hF_int k).norm (ae_of_all _ fun _ ↦ norm_nonneg _))
        hsum_norm
    have htsum_F (ω : Ω) : ∑' k, F k ω = Real.exp (lam * X ω) :=
      (by simpa only [F, Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp (lam * X ω) : HasSum _ _).tsum_eq
    have hhasSum_s : HasSum (fun k ↦ ∫ ω in s, F k ω ∂P)
        (∫ ω in s, Real.exp (lam * X ω) ∂P) := by
      simpa only [htsum_F] using
        hasSum_integral_of_summable_integral_norm (fun k ↦ (hF_int k).integrableOn) hsum_norm_s
    have h0 : ∫ ω in s, F 0 ω ∂P = P.real s := by simp [F]
    have h1 : ∫ ω in s, F 1 ω ∂P = 0 := by
      simp only [F, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      rw [integral_const_mul, ← setIntegral_condExp hm hX_int hs,
        setIntegral_congr_ae hs0 (hmean.mono fun _ hω _ ↦ hω)]
      simp
    have hhasSum_tail : HasSum (fun k ↦ ∫ ω in s, F (k + 2) ω ∂P)
        ((∫ ω in s, Real.exp (lam * X ω) ∂P) - P.real s) := by
      simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0, h1,
        add_zero] using (hasSum_nat_add_iff' 2).mpr hhasSum_s
    have hgeom_s : HasSum (fun k : ℕ ↦ P.real s * (lam ^ 2 * v ^ 2 / 2 * (lam * b) ^ k))
        (P.real s * g) := by
      convert (((hasSum_geometric_of_lt_one (by positivity) hlamb).mul_left
        (lam ^ 2 * v ^ 2 / 2)).mul_left (P.real s)) using 1
      dsimp [g]; field_simp [sub_ne_zero.mpr hlamb.ne']
    have hterm_s (k : ℕ) :
        ∫ ω in s, F (k + 2) ω ∂P ≤ P.real s * (lam ^ 2 * v ^ 2 / 2 * (lam * b) ^ k) := by
      have hle_abs : ∫ ω in s, F (k + 2) ω ∂P ≤ ∫ ω in s, Fabs (k + 2) ω ∂P :=
        integral_mono (hF_int (k + 2)).integrableOn (hFabs_int (k + 2)).integrableOn fun ω ↦ by
          dsimp [F, Fabs]
          exact div_le_div_of_nonneg_right
            ((le_abs_self _).trans_eq (by rw [abs_pow, abs_mul, abs_of_pos hlam0])) (by positivity)
      have hFabs_eval : ∫ ω in s, Fabs (k + 2) ω ∂P =
          lam ^ (k + 2) / ((k + 2).factorial : ℝ) * ∫ ω in s, |X ω| ^ (k + 2) ∂P := by
        simp only [Fabs, mul_pow, div_eq_mul_inv]
        rw [integral_mul_const, integral_const_mul]; ring
      have hmom_s : ∫ ω in s, |X ω| ^ (k + 2) ∂P ≤
          P.real s * (((k + 2).factorial : ℝ) / 2 * v ^ 2 * b ^ k) := by
        rw [← setIntegral_condExp hm (hmom (k + 2) (by omega)).1 hs]
        have hmono := integral_mono_ae (μ := P.restrict s)
          (integrable_condExp.integrableOn (s := s))
          ((integrable_const _).integrableOn (s := s))
          (ae_restrict_of_ae (s := s) (hmom (k + 2) (by omega)).2)
        simpa [setIntegral_const, smul_eq_mul, mul_comm] using hmono
      calc ∫ ω in s, F (k + 2) ω ∂P
          ≤ lam ^ (k + 2) / ((k + 2).factorial : ℝ) * ∫ ω in s, |X ω| ^ (k + 2) ∂P :=
            hle_abs.trans_eq hFabs_eval
        _ ≤ lam ^ (k + 2) / ((k + 2).factorial : ℝ) *
            (P.real s * (((k + 2).factorial : ℝ) / 2 * v ^ 2 * b ^ k)) := by gcongr
        _ = P.real s * (lam ^ 2 * v ^ 2 / 2 * (lam * b) ^ k) := by
            have hfac_ne : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
            rw [pow_add lam k 2]; field_simp [hfac_ne]; ring
    have htail_le := hasSum_le hterm_s hhasSum_tail hgeom_s
    have hexp_le : P.real s * (1 + g) ≤ ∫ _ in s, Real.exp g ∂P := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp g]) measureReal_nonneg
    exact (by linarith : ∫ ω in s, Real.exp (lam * X ω) ∂P ≤ P.real s * (1 + g)).trans hexp_le
  let u := P[fun ω' ↦ Real.exp (lam * X ω') | ℱ t]
  let B : Set Ω := {ω | Real.exp g < u ω}
  have hB_m : MeasurableSet[ℱ t] B := by
    let _ : MeasurableSpace Ω := ℱ t
    exact measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hB0 : MeasurableSet B := hm B hB_m
  have hdiff_nonpos : ∫ ω in B, (u ω - Real.exp g) ∂P ≤ 0 := by
    rw [integral_sub integrable_condExp.integrableOn (integrable_const _).integrableOn]
    linarith [hset_le B hB_m]
  have hdiff_nonneg : 0 ≤ᵐ[P.restrict B] fun ω ↦ u ω - Real.exp g :=
    (ae_restrict_mem hB0).mono fun ω (hω : Real.exp g < u ω) ↦ sub_nonneg.mpr hω.le
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg
    (integrable_condExp.integrableOn.sub (integrable_const _).integrableOn)).mp
    (le_antisymm hdiff_nonpos (integral_nonneg_of_ae hdiff_nonneg))
  have hPB_zero : P B = 0 := by
    have h1 : ∀ᵐ _ω ∂(P.restrict B), False := by
      filter_upwards [hae_zero, ae_restrict_mem hB0] with ω h0 (hgt : Real.exp g < u ω)
      simp only [Pi.zero_apply] at h0; linarith
    rw [ae_iff] at h1
    simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using h1
  rw [Filter.EventuallyLE, ae_iff]
  convert hPB_zero using 2; ext ω; simp [B, u]

private lemma integrable_mul_of_condExp_le_const
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (t : ℕ) {W G : Ω → ℝ} {C : ℝ}
    (hW_meas : StronglyMeasurable[ℱ t] W) (hW_nonneg : ∀ ω, 0 ≤ W ω) (hW_int : Integrable W P)
    (hG_nonneg : ∀ ω, 0 ≤ G ω) (hG_int : Integrable G P)
    (hG_cond : P[G | ℱ t] ≤ᵐ[P] fun _ ↦ C) :
    Integrable (fun ω ↦ W ω * G ω) P := by
  have hm : ℱ t ≤ mΩ := ℱ.le t
  have hC0 : 0 ≤ C := by
    have h0 : 0 ≤ ∫ ω, P[G | ℱ t] ω ∂P :=
      integral_nonneg_of_ae (condExp_nonneg (ae_of_all _ hG_nonneg))
    have hle := integral_mono_ae integrable_condExp (integrable_const C) hG_cond
    simpa [integral_const, probReal_univ] using h0.trans hle
  refine ⟨(hW_meas.mono hm).aestronglyMeasurable.mul hG_int.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ mul_nonneg (hW_nonneg ω) (hG_nonneg ω))]
  let WL : ℕ → Ω → ℝ := fun L ω ↦ min (W ω) (L : ℝ)
  have hWL_m (L : ℕ) : StronglyMeasurable[ℱ t] (WL L) := by
    let _ : MeasurableSpace Ω := ℱ t
    exact hW_meas.inf stronglyMeasurable_const
  have hmono : Monotone (fun L ω ↦ ENNReal.ofReal (WL L ω * G ω)) := fun L₁ L₂ hL ω ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_min_left _ (Nat.cast_le.mpr hL)) (hG_nonneg ω))
  have hsup (ω : Ω) : (⨆ L : ℕ, ENNReal.ofReal (WL L ω * G ω)) =
      ENNReal.ofReal (W ω * G ω) := by
    refine le_antisymm (iSup_le fun L ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (hG_nonneg ω))) ?_
    obtain ⟨L, hL⟩ := exists_nat_ge (W ω)
    exact le_iSup_of_le L (by rw [show WL L ω = W ω from min_eq_left hL])
  simp_rw [← hsup]
  have haem (L : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (WL L ω * G ω)) P :=
    ((((hWL_m L).mono hm).aestronglyMeasurable.mul
      hG_int.aestronglyMeasurable).aemeasurable).ennreal_ofReal
  rw [lintegral_iSup' haem (ae_of_all _ fun ω L₁ L₂ hL ↦ hmono hL ω)]
  have hbound (L : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (WL L ω * G ω) ∂P ≤ ENNReal.ofReal ((∫ ω, W ω ∂P) * C) := by
    have hWL_nonneg (ω : Ω) : 0 ≤ WL L ω := le_min (hW_nonneg ω) (Nat.cast_nonneg L)
    have hWLG_int : Integrable (WL L * G) P := by
      refine hG_int.bdd_mul (c := (L : ℝ)) ((hWL_m L).mono hm).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hWL_nonneg ω)]
      exact min_le_right _ _
    have hpull : P[WL L * G | ℱ t] =ᵐ[P] WL L * P[G | ℱ t] :=
      condExp_mul_of_stronglyMeasurable_left (hWL_m L) hWLG_int hG_int
    have hcond_le : P[WL L * G | ℱ t] ≤ᵐ[P] fun ω ↦ W ω * C := by
      filter_upwards [hpull, hG_cond] with ω hp hle
      rw [hp, Pi.mul_apply]
      calc WL L ω * P[G | ℱ t] ω ≤ WL L ω * C := mul_le_mul_of_nonneg_left hle (hWL_nonneg ω)
        _ ≤ W ω * C := mul_le_mul_of_nonneg_right (min_le_left _ _) hC0
    have hint_le : ∫ ω, WL L ω * G ω ∂P ≤ (∫ ω, W ω ∂P) * C := by
      have h1 : ∫ ω, (WL L * G) ω ∂P = ∫ ω, P[WL L * G | ℱ t] ω ∂P :=
        (integral_condExp hm).symm
      have h2 := integral_mono_ae integrable_condExp (hW_int.mul_const C) hcond_le
      rw [integral_mul_const] at h2
      exact h1.trans_le h2
    exact (ofReal_integral_eq_lintegral_ofReal hWLG_int
      (ae_of_all _ fun ω ↦ mul_nonneg (hWL_nonneg ω) (hG_nonneg ω))).symm.trans_le
      (ENNReal.ofReal_le_ofReal hint_le)
  exact (iSup_le hbound).trans_lt ENNReal.ofReal_lt_top

/-- Weighted maximal Bernstein inequality for martingales: let `D` be a martingale difference
sequence with respect to `ℱ` on `0 ≤ t < N` (`N ≥ 1`) satisfying `P[D t | ℱ t] =ᵐ[P] 0` and
conditional Bernstein moment bounds `P[|D t| ^ m | ℱ t] ≤ᵐ[P] (m! / 2) * (v t) ^ 2 * b ^ (m - 2)`
for all `m ≥ 2` (`0 ≤ v t`, `∑ t < N, (v t) ^ 2 ≤ V` with `0 < V`, and `0 < b`). Then for every
`x > 0`,
`P.real {ω | x ≤ max_{1 ≤ n ≤ N} ∑ t ∈ range n, D t ω} ≤ exp (-x ^ 2 / (2 * (V + b * x)))`. -/
theorem measureReal_max_martingale_diff_ge_le_bernstein_weights
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ}
    {N : ℕ} (hN : 1 ≤ N) {v : ℕ → ℝ} {V b x : ℝ}
    (hv : ∀ t < N, 0 ≤ v t) (hV : 0 < V)
    (hv_sum : ∑ t ∈ Finset.range N, (v t) ^ 2 ≤ V)
    (hb : 0 < b) (hx : 0 < x)
    (hadp : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (D t))
    (hint : ∀ t < N, Integrable (D t) P)
    (hmean : ∀ t < N, P[D t | ℱ t] =ᵐ[P] 0)
    (hmom : ∀ t < N, ∀ m ≥ 2, Integrable (fun ω ↦ |D t ω| ^ m) P ∧
      (P[fun ω ↦ |D t ω| ^ m | ℱ t] ≤ᵐ[P]
        fun _ ↦ (m.factorial : ℝ) / 2 * (v t) ^ 2 * b ^ (m - 2))) :
    P.real {ω | x ≤ (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN)
        (fun n ↦ ∑ t ∈ Finset.range n, D t ω)} ≤
      Real.exp (-x ^ 2 / (2 * (V + b * x))) := by
  let den : ℝ := V + b * x
  have hden : 0 < den := by dsimp [den]; positivity
  let lam : ℝ := x / den
  have hlam0 : 0 < lam := div_pos hx hden
  have hlamb : lam * b < 1 := by
    dsimp [lam, den]
    rw [div_mul_eq_mul_div, div_lt_one hden]
    linarith
  let g : ℕ → ℝ := fun t ↦ lam ^ 2 * (v t) ^ 2 / (2 * (1 - lam * b))
  have hg0 (t : ℕ) : 0 ≤ g t := by
    dsimp [g]
    have _h1 : 0 < 1 - lam * b := sub_pos.mpr hlamb
    positivity
  have hstep (t : ℕ) (ht : t < N) :=
    condExp_exp_mul_le_of_bernstein (ℱ := ℱ) t (hint t ht) (hmean t ht) (hv t ht) hb hlam0 hlamb
      (hmom t ht)
  let Z : ℕ → Ω → ℝ := fun n ω ↦
    Real.exp (lam * (∑ t ∈ Finset.range (min n N), D t ω) - ∑ t ∈ Finset.range (min n N), g t)
  have hZ_adp : StronglyAdapted ℱ Z := fun n ↦ by
    have hsum_m : StronglyMeasurable[ℱ n]
        (fun ω ↦ ∑ t ∈ Finset.range (min n N), D t ω) := by
      have hfn : (fun ω ↦ ∑ t ∈ Finset.range (min n N), D t ω) =
          ∑ t ∈ Finset.range (min n N), D t := by ext ω; simp
      rw [hfn]
      refine Finset.stronglyMeasurable_sum _ fun t ht ↦ ?_
      have hlt : t < min n N := Finset.mem_range.mp ht
      exact (hadp t (lt_of_lt_of_le hlt (min_le_right n N))).mono
        (ℱ.mono (Nat.succ_le_of_lt (lt_of_lt_of_le hlt (min_le_left n N))))
    exact Real.continuous_exp.comp_stronglyMeasurable ((hsum_m.const_mul lam).sub
      stronglyMeasurable_const)
  have hZ_int : ∀ n, Integrable (Z n) P := fun n ↦ by
    induction n with
    | zero =>
      have hZ0_fn : Z 0 = fun _ ↦ (1 : ℝ) := by ext ω; simp [Z]
      rw [hZ0_fn]
      exact integrable_const 1
    | succ k ih =>
      by_cases hk : k < N
      · have hfact : Z (k + 1) = fun ω ↦
            (Z k ω * Real.exp (-g k)) * Real.exp (lam * D k ω) := by
          ext ω
          simp only [Z, Nat.min_eq_left (Nat.succ_le_of_lt hk), Nat.min_eq_left hk.le,
            Finset.sum_range_succ]
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        rw [hfact]
        exact integrable_mul_of_condExp_le_const (ℱ := ℱ) k
          ((hZ_adp k).mul stronglyMeasurable_const)
          (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
          (ih.mul_const _) (fun _ ↦ Real.exp_nonneg _) (hstep k hk).1 (hstep k hk).2
      · have hNk : N ≤ k := Nat.le_of_not_lt hk
        have heq : Z (k + 1) = Z k := by
          ext ω
          dsimp only [Z]
          rw [Nat.min_eq_right (Nat.le_succ_of_le hNk), Nat.min_eq_right hNk]
        rwa [heq]
  have hZ_super : Supermartingale Z ℱ P := by
    refine supermartingale_nat hZ_adp hZ_int fun k ↦ ?_
    by_cases hk : k < N
    · let W : Ω → ℝ := fun ω ↦ Z k ω * Real.exp (-g k)
      let G : Ω → ℝ := fun ω ↦ Real.exp (lam * D k ω)
      have hW_meas : StronglyMeasurable[ℱ k] W := (hZ_adp k).mul stronglyMeasurable_const
      have hfact : Z (k + 1) = W * G := by
        ext ω
        simp only [Z, W, G, Pi.mul_apply, Nat.min_eq_left (Nat.succ_le_of_lt hk),
          Nat.min_eq_left hk.le, Finset.sum_range_succ]
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      have hWG_int : Integrable (W * G) P := hfact ▸ hZ_int (k + 1)
      have hpull : P[Z (k + 1) | ℱ k] =ᵐ[P] W * P[G | ℱ k] :=
        hfact ▸ condExp_mul_of_stronglyMeasurable_left hW_meas hWG_int (hstep k hk).1
      filter_upwards [hpull, (hstep k hk).2] with ω hp hle
      rw [hp, Pi.mul_apply]
      have hW0 : 0 ≤ W ω := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
      calc W ω * P[G | ℱ k] ω ≤ W ω * Real.exp (g k) := mul_le_mul_of_nonneg_left hle hW0
        _ = Z k ω := by
            dsimp [W]
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · have hNk : N ≤ k := Nat.le_of_not_lt hk
      have heq : Z (k + 1) = Z k := by
        ext ω
        dsimp only [Z]
        rw [Nat.min_eq_right (Nat.le_succ_of_le hNk), Nat.min_eq_right hNk]
      rw [heq]
      exact (condExp_of_stronglyMeasurable (ℱ.le k) (hZ_adp k) (hZ_int k)).eventuallyEq.le
  have hZ0 : ∫ ω, Z 0 ω ∂P = 1 := by
    simp [Z, integral_const, probReal_univ]
  let G_N : ℝ := lam ^ 2 * V / (2 * (1 - lam * b))
  set y : ℝ := Real.exp (lam * x - G_N)
  have hy : 0 < y := Real.exp_pos _
  have hsub : {ω | x ≤ (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN)
        (fun n ↦ ∑ t ∈ Finset.range n, D t ω)} ⊆
      {ω | y ≤ (Finset.Icc 0 N).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le N))
        (fun n ↦ Z n ω)} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨n, hn, hmax⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hN)
      (fun k ↦ ∑ t ∈ Finset.range k, D t ω)
    rw [hmax] at hω
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hn0 : n ∈ Finset.Icc 0 N := Finset.mem_Icc.mpr ⟨Nat.zero_le n, hn_le⟩
    have hG_le : ∑ t ∈ Finset.range n, g t ≤ G_N := by
      calc ∑ t ∈ Finset.range n, g t
          ≤ ∑ t ∈ Finset.range N, g t :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn_le) (fun t _ _ ↦ hg0 t)
        _ = lam ^ 2 / (2 * (1 - lam * b)) * ∑ t ∈ Finset.range N, (v t) ^ 2 := by
            simp only [g, div_eq_mul_inv, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ by ring
        _ ≤ lam ^ 2 / (2 * (1 - lam * b)) * V := by
            have _h1 : 0 < 1 - lam * b := sub_pos.mpr hlamb
            exact mul_le_mul_of_nonneg_left hv_sum (by positivity)
        _ = G_N := by dsimp [G_N]; ring
    have hZn : y ≤ Z n ω := by
      dsimp [y, Z]
      rw [Nat.min_eq_left hn_le, Real.exp_le_exp]
      have h1 : lam * x ≤ lam * ∑ t ∈ Finset.range n, D t ω :=
        mul_le_mul_of_nonneg_left hω hlam0.le
      linarith
    exact hZn.trans (Finset.le_sup' (fun k ↦ Z k ω) hn0)
  have hville := (measureReal_max_supermartingale_ge_le_inv hZ_super
    (fun _ ↦ ae_of_all _ fun _ ↦ Real.exp_nonneg _) hZ0 N hy).1
  refine (measureReal_mono hsub).trans (hville.trans_eq ?_)
  dsimp [y]
  rw [one_div, ← Real.exp_neg]
  congr 1
  have h1mb : 1 - lam * b = V / den := by
    dsimp [lam, den]; field_simp [hden.ne']; ring
  dsimp [G_N]
  rw [h1mb]
  dsimp [lam, den]
  field_simp [hden.ne', hV.ne']
  ring

/-- Maximal Bernstein inequality for martingales: let `D` be a martingale difference sequence with
respect to `ℱ` on `0 ≤ t < N` (`N ≥ 1`) satisfying `P[D t | ℱ t] =ᵐ[P] 0` and conditional
Bernstein moment bounds `P[|D t| ^ m | ℱ t] ≤ᵐ[P] (m! / 2) * v ^ 2 * b ^ (m - 2)` for all `m ≥ 2`
(`v > 0`, `b > 0`). Then for every `x > 0`,
`P.real {ω | x ≤ max_{1 ≤ n ≤ N} ∑ t ∈ range n, D t ω} ≤ exp (-x ^ 2 / (2 * (N * v ^ 2 + b * x)))`.
-/
theorem measureReal_max_martingale_diff_ge_le_bernstein
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ}
    {N : ℕ} (hN : 1 ≤ N) {v b x : ℝ} (hv : 0 < v) (hb : 0 < b) (hx : 0 < x)
    (hadp : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (D t))
    (hint : ∀ t < N, Integrable (D t) P)
    (hmean : ∀ t < N, P[D t | ℱ t] =ᵐ[P] 0)
    (hmom : ∀ t < N, ∀ m ≥ 2, Integrable (fun ω ↦ |D t ω| ^ m) P ∧
      (P[fun ω ↦ |D t ω| ^ m | ℱ t] ≤ᵐ[P]
        fun _ ↦ (m.factorial : ℝ) / 2 * v ^ 2 * b ^ (m - 2))) :
    P.real {ω | x ≤ (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN)
        (fun n ↦ ∑ t ∈ Finset.range n, D t ω)} ≤
      Real.exp (-x ^ 2 / (2 * ((N : ℝ) * v ^ 2 + b * x))) :=
  measureReal_max_martingale_diff_ge_le_bernstein_weights hN
    (fun _ _ ↦ hv.le) (by positivity) (by simp [Finset.sum_const, nsmul_eq_mul])
    hb hx hadp hint hmean hmom

end MaximalBernstein

end Papers.arxiv_2605_26547

end
