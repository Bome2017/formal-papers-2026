module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Li, Raviraj Adve, Israfil Bahceci,
   Yahia Ahmed, "Scalable Distortion-Aware Clustering for Fronthaul-Limited Cell-Free MIMO
   Networks", arXiv:2610.04776 (v1), https://arxiv.org/abs/2610.04776. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_04776.AsymptoticConcentration
public import Papers.arxiv_2610_04776.AsymptoticDE
public import Papers.arxiv_2610_04776.AsymptoticDEConvergence
public import Papers.arxiv_2610_04776.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Expected-Rate Deterministic-Equivalent Convergence and Fronthaul Specialization

This module completes Section 3 of Li, Adve, Bahceci, and Ahmed (`arXiv:2610.04776v1`) by
establishing integrability and expected-rate convergence `E[R_u] - R_u^o → 0`, specializing to
the rate-distortion fronthaul compression parameter `κ_r = Γ_q / (2^{L_r / M} - 1)`, and
constructing a concrete non-vacuous asymptotic witness:

* Integrability of `R_u` and expected-rate convergence `E[R_u] - R_u^o → 0`
  (`tendsto_integral_achievableRate_sub_rateDE`, L507) under a uniform positive thermal-noise
  floor, proved via `TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq`, single-snapshot `L²`
  concentration, and Gaussian norm-square moment bounds.
* Fronthaul-rate specialization `compression_distortionFactor_le` and
  `tendsto_ae_and_integral_rateDE_of_fronthaulRate` under strictly positive per-antenna
  compression rates `0 < Lmin ≤ L_r / M` (L420).
* Non-vacuous asymptotic witness `exists_asymptoticDE_witness` with varying antenna count
  `M n = n + 1`, varying user count `U n = Fin (n + 1)`, and non-scalar PSD channel correlations
  and noise covariances.

## Main declarations

* `Papers.arxiv_2610_04776.tendsto_integral_achievableRate_sub_rateDE`: expected-rate
  convergence `E[R_u] - R_u^o → 0`.
* `Papers.arxiv_2610_04776.compression_distortionFactor_le`,
  `Papers.arxiv_2610_04776.tendsto_ae_and_integral_rateDE_of_fronthaulRate`: fronthaul
  specialization under `L_r / M ≥ Lmin > 0`.
* `Papers.arxiv_2610_04776.exists_asymptoticDE_witness`: joint non-vacuity witness.

## Source correspondence

* `GC2026_FINAL_Oct2.tex`:
  - Section 3 (L420, L507): asymptotic fronthaul compression assumption `L_r / M ≥ Lmin > 0` and
    expected-rate convergence `E[R_u] ≍ R_u^o`.

## Formalization Notes

* Eq. (457) omits `p_u` in `sgnlDE`; Eq. (503) omits `∑_{r ∈ C_u}` in `qn4DE`; all convergence
  theorems use the repaired definitions in `SystemModel.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped ComplexConjugate ComplexOrder ENNReal Matrix.Norms.L2Operator MatrixOrder NNReal
open scoped Topology

namespace Papers.arxiv_2610_04776

section RateHelpers

private lemma achievableRate_mul_add_le {A S : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S) :
    achievableRate (A * S) ≤ achievableRate A + (Real.log 2)⁻¹ * S := by
  have h1A : 0 < 1 + A := by linarith
  have h1S : 0 < 1 + S := by linarith
  have hprod : 1 + A * S ≤ (1 + A) * (1 + S) := by nlinarith
  have hlogb : Real.logb 2 (1 + A * S) ≤ Real.logb 2 ((1 + A) * (1 + S)) :=
    (Real.logb_le_logb (by norm_num) (by nlinarith) (mul_pos h1A h1S)).mpr hprod
  have hS_le : Real.logb 2 (1 + S) ≤ (Real.log 2)⁻¹ * S := by
    rw [Real.logb, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.log_pos (by norm_num)).le)
    simpa using Real.log_le_sub_one_of_pos h1S
  rw [achievableRate_def, achievableRate_def]
  calc
    Real.logb 2 (1 + A * S) ≤ Real.logb 2 ((1 + A) * (1 + S)) := hlogb
    _ = Real.logb 2 (1 + A) + Real.logb 2 (1 + S) :=
        Real.logb_mul h1A.ne' h1S.ne'
    _ ≤ Real.logb 2 (1 + A) + (Real.log 2)⁻¹ * S := by linarith

private lemma tendsto_dim_of_summable_inv_sq {N : ℕ → ℝ} (hN : ∀ n, 0 < N n)
    (hsum : Summable (fun n ↦ (N n ^ 2)⁻¹)) :
    Tendsto N atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  let K : ℝ := max b 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have hlim := (hsum.tendsto_atTop_zero).eventually (gt_mem_nhds (inv_pos.mpr (pow_pos hK_pos 2)))
  rcases eventually_atTop.mp hlim with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hinv := hN₀ n hn
  have hsq : K ^ 2 < N n ^ 2 :=
    (inv_lt_inv₀ (pow_pos (hN n) 2) (pow_pos hK_pos 2)).mp hinv
  have hlt : K < N n := lt_of_pow_lt_pow_left₀ 2 (hN n).le hsq
  exact le_trans (le_max_left b 1) hlt.le

private lemma tendsto_log_add_mul_div_sqrt_zero {C₁ C₂ C₃ : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) {N : ℕ → ℝ} (hN_ge1 : ∀ n, 1 ≤ N n)
    (hN_top : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ (C₂ * Real.logb 2 (1 + C₁ * N n) + C₃) / Real.sqrt (N n)) atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let A : ℝ := C₂ / Real.log 2
  have hA : 0 ≤ A := div_nonneg hC₂ hlog2.le
  let M₀ : ℝ := (4 * A + C₃ + A * Real.log (1 + C₁)) / ε + 1
  have hM₀_pos : 0 < M₀ := by
    have hlog1 : 0 ≤ Real.log (1 + C₁) := Real.log_nonneg (by linarith)
    have hnum : 0 ≤ 4 * A + C₃ + A * Real.log (1 + C₁) := by positivity
    linarith [div_nonneg hnum hε.le]
  rcases eventually_atTop.mp (hN_top.eventually_ge_atTop (M₀ ^ 4)) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hNn : 1 ≤ N n := hN_ge1 n
  have hNn_pos : 0 < N n := lt_of_lt_of_le zero_lt_one hNn
  set s2 : ℝ := Real.sqrt (N n)
  set s4 : ℝ := Real.sqrt s2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr hNn_pos
  have hs4_pos : 0 < s4 := Real.sqrt_pos.mpr hs2_pos
  have hs4_ge1 : 1 ≤ s4 := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hNn)
  have hs4_sq : s4 ^ 2 = s2 := Real.sq_sqrt hs2_pos.le
  have hs4_four : s4 ^ 4 = N n := by
    calc s4 ^ 4 = (s4 ^ 2) ^ 2 := by ring
      _ = s2 ^ 2 := by rw [hs4_sq]
      _ = N n := Real.sq_sqrt hNn_pos.le
  have hM₀_le_s4 : M₀ ≤ s4 := by
    have hB : M₀ ^ 4 ≤ s4 ^ 4 := (hN₀ n hn).trans_eq hs4_four.symm
    exact le_of_pow_le_pow_left₀ (by norm_num) hs4_pos.le hB
  have hlog_Nn : Real.log (N n) ≤ 4 * s4 := by
    rw [← hs4_four, Real.log_pow]
    have hle : Real.log s4 ≤ s4 := (Real.log_le_sub_one_of_pos hs4_pos).trans (by linarith)
    simpa only [Nat.cast_ofNat] using mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 4)
  have hlog_prod : Real.log (1 + C₁ * N n) ≤ Real.log (1 + C₁) + 4 * s4 := by
    have hle1 : 1 + C₁ * N n ≤ (1 + C₁) * N n := by nlinarith
    have h1 : Real.log (1 + C₁ * N n) ≤ Real.log ((1 + C₁) * N n) :=
      Real.log_le_log (by positivity) hle1
    rw [Real.log_mul (by positivity) hNn_pos.ne'] at h1
    linarith
  have hnum_nn : 0 ≤ C₂ * Real.logb 2 (1 + C₁ * N n) + C₃ := by
    have hlb : 0 ≤ Real.logb 2 (1 + C₁ * N n) :=
      Real.logb_nonneg (by norm_num) (by nlinarith)
    positivity
  have hbd : (C₂ * Real.logb 2 (1 + C₁ * N n) + C₃) / s2 ≤
      (4 * A + C₃ + A * Real.log (1 + C₁)) / s4 := by
    have hlogb_eq : C₂ * Real.logb 2 (1 + C₁ * N n) = A * Real.log (1 + C₁ * N n) := by
      dsimp only [A]; rw [Real.logb]; ring
    have hnum_le : C₂ * Real.logb 2 (1 + C₁ * N n) + C₃ ≤
        (4 * A + C₃ + A * Real.log (1 + C₁)) * s4 := by
      rw [hlogb_eq]
      have h1 : A * Real.log (1 + C₁ * N n) ≤ A * (Real.log (1 + C₁) + 4 * s4) :=
        mul_le_mul_of_nonneg_left hlog_prod hA
      have hC₃_le : C₃ ≤ C₃ * s4 := le_mul_of_one_le_right hC₃ hs4_ge1
      have hAlog_nn : 0 ≤ A * Real.log (1 + C₁) := mul_nonneg hA (Real.log_nonneg (by linarith))
      have hAlog_le : A * Real.log (1 + C₁) ≤ (A * Real.log (1 + C₁)) * s4 :=
        le_mul_of_one_le_right hAlog_nn hs4_ge1
      nlinarith
    calc (C₂ * Real.logb 2 (1 + C₁ * N n) + C₃) / s2
        ≤ ((4 * A + C₃ + A * Real.log (1 + C₁)) * s4) / s4 ^ 2 := by
          rw [hs4_sq]; exact div_le_div_of_nonneg_right hnum_le hs2_pos.le
      _ = (4 * A + C₃ + A * Real.log (1 + C₁)) / s4 := by
          field_simp [hs4_pos.ne']
  have hlt : (4 * A + C₃ + A * Real.log (1 + C₁)) / s4 < ε := by
    have hc_nn : 0 ≤ 4 * A + C₃ + A * Real.log (1 + C₁) := by
      have hlog1 : 0 ≤ Real.log (1 + C₁) := Real.log_nonneg (by linarith)
      positivity
    have hdiv_lt : (4 * A + C₃ + A * Real.log (1 + C₁)) / s4 ≤
        (4 * A + C₃ + A * Real.log (1 + C₁)) / M₀ :=
      div_le_div_of_nonneg_left hc_nn hM₀_pos hM₀_le_s4
    refine hdiv_lt.trans_lt ?_
    rw [div_lt_iff₀ hM₀_pos]
    have hM_mul : (4 * A + C₃ + A * Real.log (1 + C₁)) / ε * ε =
        4 * A + C₃ + A * Real.log (1 + C₁) := div_mul_cancel₀ _ hε.ne'
    dsimp only [M₀]
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnum_nn hs2_pos.le)]
  exact hbd.trans_lt hlt

private lemma integral_const_add_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} (hS_mem : MemLp S 2 P)
    (hS_l2 : ∫ ω, S ω ^ 2 ∂P ≤ 2) {c₀ a : ℝ} (hc₀ : 0 ≤ c₀) (ha : 0 ≤ a) :
    ∫ ω, (c₀ + a * S ω) ^ 2 ∂P ≤ (Real.sqrt 2 * c₀ + 2 * a) ^ 2 := by
  have hG_mem : MemLp (fun ω ↦ c₀ + a * S ω) 2 P := (memLp_const c₀).add (hS_mem.const_mul a)
  have hS_sq_int : Integrable (fun ω ↦ S ω ^ 2) P := hS_mem.integrable_sq
  have hG_sq_int : Integrable (fun ω ↦ (c₀ + a * S ω) ^ 2) P := hG_mem.integrable_sq
  have hrhs_int : Integrable (fun ω ↦ 2 * c₀ ^ 2 + 2 * a ^ 2 * S ω ^ 2) P :=
    (integrable_const _).add (hS_sq_int.const_mul _)
  have hpt : ∀ ω, (c₀ + a * S ω) ^ 2 ≤ 2 * c₀ ^ 2 + 2 * a ^ 2 * S ω ^ 2 := fun ω ↦ by
    nlinarith [sq_nonneg (c₀ - a * S ω)]
  have hmono := integral_mono hG_sq_int hrhs_int hpt
  have hint_eq : ∫ ω, 2 * c₀ ^ 2 + 2 * a ^ 2 * S ω ^ 2 ∂P =
      2 * c₀ ^ 2 + 2 * a ^ 2 * ∫ ω, S ω ^ 2 ∂P := by
    rw [integral_add (integrable_const _) (hS_sq_int.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul]
  have hbd1 : ∫ ω, (c₀ + a * S ω) ^ 2 ∂P ≤ 2 * c₀ ^ 2 + 4 * a ^ 2 := by
    have ha2 : 0 ≤ 2 * a ^ 2 := by positivity
    calc ∫ ω, (c₀ + a * S ω) ^ 2 ∂P
        ≤ 2 * c₀ ^ 2 + 2 * a ^ 2 * ∫ ω, S ω ^ 2 ∂P := hmono.trans_eq hint_eq
      _ ≤ 2 * c₀ ^ 2 + 2 * a ^ 2 * 2 := by gcongr
      _ = 2 * c₀ ^ 2 + 4 * a ^ 2 := by ring
  have h2sqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmix : 0 ≤ 2 * (Real.sqrt 2 * c₀) * (2 * a) := by positivity
  calc ∫ ω, (c₀ + a * S ω) ^ 2 ∂P
      ≤ 2 * c₀ ^ 2 + 4 * a ^ 2 := hbd1
    _ = (Real.sqrt 2 * c₀) ^ 2 + (2 * a) ^ 2 := by rw [mul_pow, h2sqrt2]; ring
    _ ≤ (Real.sqrt 2 * c₀) ^ 2 + 2 * (Real.sqrt 2 * c₀) * (2 * a) + (2 * a) ^ 2 := by linarith
    _ = (Real.sqrt 2 * c₀ + 2 * a) ^ 2 := by ring

end RateHelpers

section ExpectedRateConvergence

private lemma posSemidef_of_sub_smul_one_posSemidef {M : ℕ} {c : ℝ} (hc : 0 < c)
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : (A - (c : ℂ) • 1).PosSemidef) : A.PosSemidef := by
  have hc' : (0 : ℂ) ≤ (c : ℂ) := by rw [RCLike.nonneg_iff]; exact ⟨hc.le, by simp⟩
  simpa only [sub_add_cancel] using hA.add (Matrix.PosSemidef.one.smul hc')

private lemma mrc_effectiveNoise_floor_le {R U : Type*} [DecidableEq R] [Fintype U]
    (M : ℕ) (C : Finset R) (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ)
    (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (κ : R → ℝ) (p : U → ℝ) (u : U)
    (z : U → Fin M × ↥C → ℂ) {c_noise : ℝ} (hc_noise : 0 < c_noise)
    (hΨ_psd : ∀ r ∈ C, (Ψ r u).PosSemidef)
    (hΨt_psd : ∀ r ∈ C, ∀ u', (Ψtilde r u').PosSemidef)
    (hN_floor : ∀ r ∈ C, (noiseCov r - (c_noise : ℂ) • 1).PosSemidef)
    (hκ_nn : ∀ r ∈ C, 0 ≤ κ r) (hp_nn : ∀ u', 0 ≤ p u') :
    let N : ℝ := ((M * C.card : ℕ) : ℝ)
    let b_u := mrcNormalizedChannel C (fun r ↦ Ψ r u) (z u)
    let hHat := fun r u' ↦ mrcEstimatedChannel M C (fun r' ↦ Ψ r' u') (z u') r
    let quantCov := fun r ↦ distortionCov (κ r) (fun u' ↦ hHat r u')
      (fun u' ↦ Ψtilde r u') (noiseCov r) p
    c_noise * N * ∑ i, ‖b_u i‖ ^ 2 ≤
      effectiveNoise C (fun r ↦ hHat r u) noiseCov quantCov Ψtilde p := by
  intro N b_u hHat quantCov
  let w_vec : Fin M × ↥C → ℂ := clusterVec C (fun r ↦ hHat r u)
  have hw_eq : w_vec = (Real.sqrt N : ℂ) • b_u :=
    clusterVec_mrcEstimatedChannel M C hΨ_psd (z u)
  have hN_psd : ∀ r ∈ C, (noiseCov r).PosSemidef := fun r hr ↦
    posSemidef_of_sub_smul_one_posSemidef hc_noise (hN_floor r hr)
  rw [effectiveNoise_eq_sum]
  have hfloor_sum : c_noise * N * ∑ i, ‖b_u i‖ ^ 2 =
      ∑ r ∈ C, c_noise * ∑ m : Fin M, ‖hHat r u m‖ ^ 2 := by
    have hnorm_sq : ∑ r ∈ C, ∑ m : Fin M, ‖hHat r u m‖ ^ 2 = N * ∑ i, ‖b_u i‖ ^ 2 := by
      have hre : (star w_vec ⬝ᵥ w_vec).re = ∑ r ∈ C, ∑ m : Fin M, ‖hHat r u m‖ ^ 2 := by
        rw [show w_vec = clusterVec C (fun r ↦ hHat r u) from rfl,
          star_clusterVec_dotProduct_clusterVec, Complex.re_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
          Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hre2 : (star w_vec ⬝ᵥ w_vec).re = N * ∑ i, ‖b_u i‖ ^ 2 := by
        have hdot_b : star b_u ⬝ᵥ b_u = ((∑ i, ‖b_u i‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.ofReal_pow, Complex.ofReal_sum]
        rw [hw_eq, show star ((Real.sqrt N : ℂ) • b_u) = (Real.sqrt N : ℂ) • star b_u by
            ext i; simp,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), hdot_b,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      exact hre.symm.trans hre2
    rw [← Finset.mul_sum, hnorm_sq, mul_assoc]
  rw [hfloor_sum]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  let w_r := hHat r u
  have hrem_psd : ((noiseCov r - (c_noise : ℂ) • 1) + quantCov r +
      ∑ u' : U, (p u' : ℂ) • Ψtilde r u').PosSemidef := by
    refine ((hN_floor r hr).add (distortionCov_posSemidef (hκ_nn r hr) _
      (hΨt_psd r hr) (hN_psd r hr) hp_nn)).add
      (Matrix.posSemidef_sum Finset.univ fun u' _ ↦ ?_)
    exact (hΨt_psd r hr u').smul (by rw [RCLike.nonneg_iff]; exact ⟨hp_nn u', by simp⟩)
  have hrem_nn : 0 ≤ (star w_r ⬝ᵥ
      (((noiseCov r - (c_noise : ℂ) • 1) + quantCov r +
        ∑ u' : U, (p u' : ℂ) • Ψtilde r u') *ᵥ w_r)).re :=
    (RCLike.nonneg_iff.mp (hrem_psd.dotProduct_mulVec_nonneg w_r)).1
  have hfloor_eq : (star w_r ⬝ᵥ (((c_noise : ℂ) •
      (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ w_r)).re =
      c_noise * ∑ m : Fin M, ‖w_r m‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    congr 1
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
  have hsplit : (star w_r ⬝ᵥ ((noiseCov r + quantCov r +
      ∑ u' : U, (p u' : ℂ) • Ψtilde r u') *ᵥ w_r)).re =
      (star w_r ⬝ᵥ (((c_noise : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ w_r)).re +
      (star w_r ⬝ᵥ (((noiseCov r - (c_noise : ℂ) • 1) + quantCov r +
        ∑ u' : U, (p u' : ℂ) • Ψtilde r u') *ᵥ w_r)).re := by
    rw [← Complex.add_re, ← dotProduct_add, ← Matrix.add_mulVec]
    congr 3; abel
  rw [hsplit, hfloor_eq]
  linarith

private lemma mrc_rate_pointwise_le {R U : Type*} [DecidableEq R] [Fintype U] [DecidableEq U]
    (M : ℕ) (C : Finset R) (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ)
    (noiseCov : R → Matrix (Fin M) (Fin M) ℂ) (κ : R → ℝ) (p : U → ℝ) (u : U)
    (z : U → Fin M × ↥C → ℂ) {KΨ Kp c_noise : ℝ} (hM : 0 < M) (hC : C.Nonempty)
    (hKΨ : 0 ≤ KΨ) (hKp : 0 ≤ Kp) (hc_noise : 0 < c_noise)
    (hΨ_psd : ∀ r ∈ C, (Ψ r u).PosSemidef) (hΨ_op : ∀ r ∈ C, ‖Ψ r u‖ ≤ KΨ)
    (hΨt_psd : ∀ r ∈ C, ∀ u', (Ψtilde r u').PosSemidef)
    (hN_floor : ∀ r ∈ C, (noiseCov r - (c_noise : ℂ) • 1).PosSemidef)
    (hκ_nn : ∀ r ∈ C, 0 ≤ κ r) (hp_nn : ∀ u', 0 ≤ p u') (hp_le : p u ≤ Kp) :
    let N : ℝ := ((M * C.card : ℕ) : ℝ)
    let hHat := fun r u' ↦ mrcEstimatedChannel M C (fun r' ↦ Ψ r' u') (z u') r
    let quantCov := fun r ↦ distortionCov (κ r) (fun u' ↦ hHat r u')
      (fun u' ↦ Ψtilde r u') (noiseCov r) p
    let S : ℝ := ∑ i : Fin M × ↥C, ‖z u i‖ ^ 2
    achievableRate (siqnr C (fun r ↦ hHat r u) hHat noiseCov quantCov Ψtilde p u) ≤
      achievableRate ((Kp * KΨ / c_noise) * N) + (Real.log 2)⁻¹ * S := by
  intro N hHat quantCov S
  have hN_pos : 0 < N := Nat.cast_pos.mpr (mul_pos hM hC.card_pos)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hC₀_nn : 0 ≤ Kp * KΨ / c_noise := by positivity
  have hN_psd : ∀ r ∈ C, (noiseCov r).PosSemidef := fun r hr ↦
    posSemidef_of_sub_smul_one_posSemidef hc_noise (hN_floor r hr)
  let b_u : Fin M × ↥C → ℂ := mrcNormalizedChannel C (fun r ↦ Ψ r u) (z u)
  let w_vec : Fin M × ↥C → ℂ := clusterVec C (fun r ↦ hHat r u)
  have hw_eq : w_vec = (Real.sqrt N : ℂ) • b_u :=
    clusterVec_mrcEstimatedChannel M C hΨ_psd (z u)
  have hdot_norm : ‖star w_vec ⬝ᵥ w_vec‖ = N * ∑ i, ‖b_u i‖ ^ 2 := by
    have hdot_b : star b_u ⬝ᵥ b_u = ((∑ i, ‖b_u i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_pow, Complex.ofReal_sum]
    rw [hw_eq, show star ((Real.sqrt N : ℂ) • b_u) = (Real.sqrt N : ℂ) • star b_u by
        ext i; simp,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hN_pos.le, hdot_b, ← Complex.ofReal_mul,
      Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hN_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  have hb_le : ∑ i, ‖b_u i‖ ^ 2 ≤ KΨ * S := by
    let B := clusterBlockDiag C (fun r ↦ Ψ r u)
    have hB_psd : B.PosSemidef := clusterBlockDiag_posSemidef C hΨ_psd
    have hB_op : ‖B‖ ≤ KΨ := clusterBlockDiag_l2_opNorm_le C hKΨ hΨ_op
    have hsq : ‖CFC.sqrt B‖ ^ 2 ≤ KΨ := by rw [l2_opNorm_cfcSqrt_sq hB_psd]; exact hB_op
    have hsum := sum_norm_sq_mulVec_le (CFC.sqrt B) (z u)
    rw [show b_u = CFC.sqrt B *ᵥ z u by dsimp only [b_u, B]; rw [mrcNormalizedChannel_def]]
    exact hsum.trans (mul_le_mul_of_nonneg_right hsq hS_nn)
  have hen_ge := mrc_effectiveNoise_floor_le M C Ψ Ψtilde noiseCov κ p u z hc_noise hΨ_psd
    hΨt_psd hN_floor hκ_nn hp_nn
  have hintf_nn := interference_nonneg C (fun r ↦ hHat r u) hHat hp_nn u
  have hden_ge : c_noise * N * ∑ i, ‖b_u i‖ ^ 2 ≤
      effectiveNoise C (fun r ↦ hHat r u) noiseCov quantCov Ψtilde p +
        interference C (fun r ↦ hHat r u) hHat p u := by linarith
  have hsiq_le : siqnr C (fun r ↦ hHat r u) hHat noiseCov quantCov Ψtilde p u ≤
      (Kp * KΨ / c_noise) * N * S := by
    rw [siqnr_def]
    change p u * ‖star w_vec ⬝ᵥ w_vec‖ ^ 2 / _ ≤ _
    by_cases hb0 : ∑ i, ‖b_u i‖ ^ 2 = 0
    · have hdot0 : ‖star w_vec ⬝ᵥ w_vec‖ = 0 := by rw [hdot_norm, hb0, mul_zero]
      rw [hdot0, sq, zero_mul, mul_zero, zero_div]
      exact mul_nonneg (mul_nonneg hC₀_nn hN_pos.le) hS_nn
    · have hb_pos : 0 < ∑ i, ‖b_u i‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hb0)
      have hden_pos : 0 < c_noise * N * ∑ i, ‖b_u i‖ ^ 2 :=
        mul_pos (mul_pos hc_noise hN_pos) hb_pos
      have hnum_le : p u * ‖star w_vec ⬝ᵥ w_vec‖ ^ 2 ≤ Kp * N ^ 2 * (∑ i, ‖b_u i‖ ^ 2) ^ 2 := by
        calc p u * ‖star w_vec ⬝ᵥ w_vec‖ ^ 2
            = p u * (N * ∑ i, ‖b_u i‖ ^ 2) ^ 2 := by rw [hdot_norm]
          _ ≤ Kp * (N * ∑ i, ‖b_u i‖ ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hp_le (sq_nonneg _)
          _ = Kp * N ^ 2 * (∑ i, ‖b_u i‖ ^ 2) ^ 2 := by ring
      calc p u * ‖star w_vec ⬝ᵥ w_vec‖ ^ 2 / _
          ≤ (Kp * N ^ 2 * (∑ i, ‖b_u i‖ ^ 2) ^ 2) / (c_noise * N * ∑ i, ‖b_u i‖ ^ 2) :=
            div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
        _ = (Kp / c_noise) * N * ∑ i, ‖b_u i‖ ^ 2 := by
            field_simp [hc_noise.ne', hN_pos.ne', hb_pos.ne']
        _ ≤ (Kp / c_noise) * N * (KΨ * S) :=
            mul_le_mul_of_nonneg_left hb_le (mul_nonneg (div_nonneg hKp hc_noise.le) hN_pos.le)
        _ = (Kp * KΨ / c_noise) * N * S := by ring
  have hmono : achievableRate (siqnr C (fun r ↦ hHat r u) hHat noiseCov quantCov Ψtilde p u) ≤
      achievableRate ((Kp * KΨ / c_noise) * N * S) := by
    rw [achievableRate_def, achievableRate_def]
    refine (Real.logb_le_logb (by norm_num) ?_ ?_).mpr (by linarith [hsiq_le])
    · have hnn := siqnr_nonneg C (fun r ↦ hHat r u) hHat hN_psd (fun r hr ↦
        distortionCov_posSemidef (hκ_nn r hr) (fun u' ↦ hHat r u') (hΨt_psd r hr)
          (hN_psd r hr) hp_nn)
        hΨt_psd hp_nn u
      linarith
    · exact lt_of_lt_of_le zero_lt_one
        (by linarith [mul_nonneg (mul_nonneg hC₀_nn hN_pos.le) hS_nn])
  exact hmono.trans (achievableRate_mul_add_le (mul_nonneg hC₀_nn hN_pos.le) hS_nn)

private lemma mrc_rate_aestronglyMeasurable {Ω R U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq R] [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R)
    (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (noiseCov : R → Matrix (Fin M) (Fin M) ℂ)
    (κ : R → ℝ) (p : U → ℝ) (u : U) (z : U → Ω → Fin M × ↥C → ℂ) {KΨ KΨt Kn Kκ Kp ρ : ℝ}
    (hM : 0 < M) (hC : C.Nonempty) (hKΨ : 0 ≤ KΨ) (hKΨt : 0 ≤ KΨt) (hKn : 0 ≤ Kn)
    (hKκ : 0 ≤ Kκ) (hKp : 0 ≤ Kp) (hΨ_psd : ∀ r ∈ C, ∀ u', (Ψ r u').PosSemidef)
    (hΨ_op : ∀ r ∈ C, ∀ u', ‖Ψ r u'‖ ≤ KΨ) (hΨt_op : ∀ r ∈ C, ∀ u', ‖Ψtilde r u'‖ ≤ KΨt)
    (hN_op : ∀ r ∈ C, ‖noiseCov r‖ ≤ Kn) (hκ_abs : ∀ r ∈ C, |κ r| ≤ Kκ)
    (hp_nn : ∀ u', 0 ≤ p u') (hp_le : ∀ u', p u' ≤ Kp)
    (hcard : (Fintype.card U : ℝ) ≤ ρ * ((M * C.card : ℕ) : ℝ))
    (hindep : iIndepFun z P)
    (hz : ∀ u', HasLaw (z u') (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • 1)) P) :
    let hHat := fun ω r u' ↦ mrcEstimatedChannel M C (fun r' ↦ Ψ r' u') (z u' ω) r
    let w := fun ω r ↦ hHat ω r u
    let quantCov := fun ω r ↦ distortionCov (κ r) (fun u' ↦ hHat ω r u')
      (fun u' ↦ Ψtilde r u') (noiseCov r) p
    AEStronglyMeasurable (fun ω ↦ achievableRate (siqnr C (w ω) (hHat ω) noiseCov
      (quantCov ω) Ψtilde p u)) P := by
  intro hHat w quantCov
  have hbounds := mrc_num_den_l2_bounds M C Ψ Ψtilde noiseCov κ p u z hM hC hKΨ hKΨt hKn hKκ
    hKp hΨ_psd hΨ_op hΨt_op hN_op hκ_abs hp_nn hp_le hcard hindep hz
  have hnum_m : AEMeasurable (fun ω ↦ sgnlStoch C (fun u' ↦ mrcNormalizedChannel C
      (fun r ↦ Ψ r u') (z u' ω)) p u) P :=
    (hbounds.1.aestronglyMeasurable.aemeasurable.add_const
      (sgnlDE M C Ψ p u)).congr (ae_of_all _ fun ω ↦ by dsimp only; ring)
  have hden_m : AEMeasurable (fun ω ↦ nsStoch M C
      (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) noiseCov u +
    impfStoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) Ψtilde p u +
    intfStoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) p u +
    qn1Stoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) κ noiseCov u +
    qn2Stoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) Ψtilde κ p u +
    qn3Stoch C (fun u' ↦ mrcNormalizedChannel (M := M) C (fun r ↦ Ψ r u') (z u' ω)) κ p u +
    qn4Stoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) κ p u) P :=
    (hbounds.2.2.1.aestronglyMeasurable.aemeasurable.add_const
      (nsDE M C Ψ noiseCov u + impfDE M C Ψ Ψtilde p u + intfDE M C Ψ p u +
        qn1DE M C Ψ κ noiseCov u + qn2DE M C Ψ Ψtilde κ p u + qn3DE M C Ψ κ p u +
        qn4DE M C Ψ κ p u)).congr (ae_of_all _ fun ω ↦ by dsimp only; ring)
  have hsiq_m : AEMeasurable (fun ω ↦ siqnr C (w ω) (hHat ω) noiseCov (quantCov ω) Ψtilde p u)
      P := by
    have heq : (fun ω ↦ siqnr C (w ω) (hHat ω) noiseCov (quantCov ω) Ψtilde p u) =
        fun ω ↦ sgnlStoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) p u /
          (nsStoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) noiseCov u +
          impfStoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) Ψtilde p u +
          intfStoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) p u +
          qn1Stoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) κ noiseCov u +
          qn2Stoch M C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) Ψtilde κ p u +
          qn3Stoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) κ p u +
          qn4Stoch C (fun u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)) κ p u) := by
      ext ω
      exact siqnr_mrc_eq_stochasticRatio M C Ψ Ψtilde noiseCov κ p u (fun u' ↦ z u' ω) hM hC hΨ_psd
    rw [heq]; exact hnum_m.div hden_m
  have hlog_m : AEMeasurable (fun ω ↦ achievableRate (siqnr C (w ω) (hHat ω) noiseCov
      (quantCov ω) Ψtilde p u)) P := by
    have heq : (fun ω ↦ achievableRate (siqnr C (w ω) (hHat ω) noiseCov (quantCov ω)
        Ψtilde p u)) =
        fun ω ↦ Real.log (1 + siqnr C (w ω) (hHat ω) noiseCov (quantCov ω) Ψtilde p u) /
          Real.log 2 := by
      ext ω; simp [achievableRate_def, Real.logb]
    rw [heq]
    exact (Real.measurable_log.comp_aemeasurable (aemeasurable_const.add hsiq_m)).div_const _
  exact hlog_m.aestronglyMeasurable

private lemma mrc_siqnr_lip_gap_lt {num numDE den denDE c_den Kp KΨ ε : ℝ}
    (hc_den : 0 < c_den) (hden_lb : c_den ≤ denDE) (hnumDE_ub : |numDE| ≤ Kp * KΨ ^ 2)
    (hKp : 0 ≤ Kp) (hε : 0 < ε) (hsiq_nn : 0 ≤ num / den)
    (hsiqDE_nn : 0 ≤ numDE / denDE)
    (hnum_lt : |num - numDE| < ε * Real.log 2 * c_den / 8)
    (hden_lt : |den - denDE| < min (c_den / 2)
      (ε * Real.log 2 * c_den ^ 2 / (8 * (Kp * KΨ ^ 2 + 1)))) :
    |achievableRate (num / den) - achievableRate (numDE / denDE)| < ε / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdn_ge : c_den / 2 ≤ den := by
    have h1 : |den - denDE| ≤ c_den / 2 := hden_lt.le.trans (min_le_left _ _)
    linarith [(abs_le.mp h1).1]
  have hdn_pos : 0 < den := lt_of_lt_of_le (half_pos hc_den) hdn_ge
  have hdd_pos : 0 < denDE := lt_of_lt_of_le hc_den hden_lb
  have hsiq_gap : |num / den - numDE / denDE| ≤
      (2 / c_den) * |num - numDE| + (2 * (Kp * KΨ ^ 2) / c_den ^ 2) * |den - denDE| := by
    have heq : num / den - numDE / denDE =
        (num - numDE) / den - (numDE / denDE) * (den - denDE) / den := by
      field_simp [hdn_pos.ne', hdd_pos.ne']; ring
    rw [heq]
    have h1 : |(num - numDE) / den| ≤ (2 / c_den) * |num - numDE| := by
      rw [abs_div, abs_of_pos hdn_pos, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((inv_anti₀ (half_pos hc_den) hdn_ge).trans_eq (by ring)) (abs_nonneg _)
    have h2 : |(numDE / denDE) * (den - denDE) / den| ≤
        (2 * (Kp * KΨ ^ 2) / c_den ^ 2) * |den - denDE| := by
      rw [abs_div, abs_mul, abs_div, abs_of_pos hdn_pos, abs_of_pos hdd_pos]
      have hq : |numDE| / denDE ≤ Kp * KΨ ^ 2 / c_den :=
        div_le_div₀ (by positivity) hnumDE_ub hc_den hden_lb
      have hi : den⁻¹ ≤ 2 / c_den := (inv_anti₀ (half_pos hc_den) hdn_ge).trans_eq (by ring)
      rw [div_eq_mul_inv]
      calc (|numDE| / denDE * |den - denDE|) * den⁻¹
          ≤ ((Kp * KΨ ^ 2 / c_den) * |den - denDE|) * (2 / c_den) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hq (abs_nonneg _)) hi
              (inv_nonneg.mpr hdn_pos.le) (mul_nonneg (by positivity) (abs_nonneg _))
        _ = (2 * (Kp * KΨ ^ 2) / c_den ^ 2) * |den - denDE| := by ring
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hterm1 : (2 / c_den) * |num - numDE| < (Real.log 2) * (ε / 4) := by
    have hmul : (2 / c_den) * |num - numDE| < (2 / c_den) * (ε * Real.log 2 * c_den / 8) :=
      mul_lt_mul_of_pos_left hnum_lt (by positivity)
    refine hmul.trans_eq ?_; field_simp [hc_den.ne']; ring
  have hterm2 : (2 * (Kp * KΨ ^ 2) / c_den ^ 2) * |den - denDE| < (Real.log 2) * (ε / 4) := by
    have hden_le2 : |den - denDE| ≤ ε * Real.log 2 * c_den ^ 2 / (8 * (Kp * KΨ ^ 2 + 1)) :=
      hden_lt.le.trans (min_le_right _ _)
    have hmul : (2 * (Kp * KΨ ^ 2) / c_den ^ 2) * |den - denDE| ≤
        (2 * (Kp * KΨ ^ 2) / c_den ^ 2) *
          (ε * Real.log 2 * c_den ^ 2 / (8 * (Kp * KΨ ^ 2 + 1))) :=
      mul_le_mul_of_nonneg_left hden_le2 (by positivity)
    have hlt2 : (2 * (Kp * KΨ ^ 2) / c_den ^ 2) *
          (ε * Real.log 2 * c_den ^ 2 / (8 * (Kp * KΨ ^ 2 + 1))) <
        (Real.log 2) * (ε / 4) := by
      have heq : (2 * (Kp * KΨ ^ 2) / c_den ^ 2) *
            (ε * Real.log 2 * c_den ^ 2 / (8 * (Kp * KΨ ^ 2 + 1))) =
          ((Kp * KΨ ^ 2) / (Kp * KΨ ^ 2 + 1)) * (Real.log 2 * (ε / 4)) := by
        field_simp [hc_den.ne']; ring
      rw [heq]
      have hfrac : Kp * KΨ ^ 2 / (Kp * KΨ ^ 2 + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      calc (Kp * KΨ ^ 2 / (Kp * KΨ ^ 2 + 1)) * (Real.log 2 * (ε / 4))
          < 1 * (Real.log 2 * (ε / 4)) := mul_lt_mul_of_pos_right hfrac (by positivity)
        _ = Real.log 2 * (ε / 4) := one_mul _
    exact hmul.trans_lt hlt2
  have habs := abs_achievableRate_sub_le hsiq_nn hsiqDE_nn
  have hlt_tot : (Real.log 2)⁻¹ * |num / den - numDE / denDE| <
      (Real.log 2)⁻¹ * (Real.log 2 * (ε / 4) + Real.log 2 * (ε / 4)) :=
    mul_lt_mul_of_pos_left (hsiq_gap.trans_lt (add_lt_add hterm1 hterm2)) (inv_pos.mpr hlog2)
  refine habs.trans_lt (hlt_tot.trans_eq ?_)
  field_simp [hlog2.ne']; ring

private lemma mrc_badEvent_prob_le {Ω R U : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq R] [Fintype U] [DecidableEq U] (M : ℕ) (C : Finset R)
    (Ψ Ψtilde : R → U → Matrix (Fin M) (Fin M) ℂ) (noiseCov : R → Matrix (Fin M) (Fin M) ℂ)
    (κ : R → ℝ) (p : U → ℝ) (u : U) (z : U → Ω → Fin M × ↥C → ℂ)
    {KΨ KΨt Kn Kκ Kp ρ c_den ε : ℝ} (hM : 0 < M) (hC : C.Nonempty)
    (hKΨ : 0 ≤ KΨ) (hKΨt : 0 ≤ KΨt) (hKn : 0 ≤ Kn) (hKκ : 0 ≤ Kκ) (hKp : 0 ≤ Kp)
    (hΨ_psd : ∀ r ∈ C, ∀ u', (Ψ r u').PosSemidef)
    (hΨt_psd : ∀ r ∈ C, ∀ u', (Ψtilde r u').PosSemidef)
    (hN_psd : ∀ r ∈ C, (noiseCov r).PosSemidef)
    (hΨ_op : ∀ r ∈ C, ∀ u', ‖Ψ r u'‖ ≤ KΨ) (hΨt_op : ∀ r ∈ C, ∀ u', ‖Ψtilde r u'‖ ≤ KΨt)
    (hN_op : ∀ r ∈ C, ‖noiseCov r‖ ≤ Kn) (hκ_nn : ∀ r ∈ C, 0 ≤ κ r)
    (hκ_abs : ∀ r ∈ C, |κ r| ≤ Kκ) (hp_nn : ∀ u', 0 ≤ p u') (hp_le : ∀ u', p u' ≤ Kp)
    (hcard : (Fintype.card U : ℝ) ≤ ρ * ((M * C.card : ℕ) : ℝ))
    (hindep : iIndepFun z P)
    (hz : ∀ u', HasLaw (z u') (properComplexGaussianMeasure (0 : Fin M × ↥C → ℂ)
      ((Complex.ofReal ((M * C.card : ℕ) : ℝ)⁻¹) • 1)) P)
    (hc_den : 0 < c_den) (hden_lb : c_den ≤ nsDE M C Ψ noiseCov u +
      impfDE M C Ψ Ψtilde p u + intfDE M C Ψ p u + qn1DE M C Ψ κ noiseCov u +
      qn2DE M C Ψ Ψtilde κ p u + qn3DE M C Ψ κ p u + qn4DE M C Ψ κ p u)
    (hε : 0 < ε) (R_m : Ω → ℝ)
    (hR_m_ae : (fun ω ↦ achievableRate (siqnr C
      (fun r ↦ mrcEstimatedChannel M C (fun r' ↦ Ψ r' u) (z u ω) r)
      (fun r u' ↦ mrcEstimatedChannel M C (fun r' ↦ Ψ r' u') (z u' ω) r)
      noiseCov (fun r ↦ distortionCov (κ r)
        (fun u' ↦ mrcEstimatedChannel M C (fun r' ↦ Ψ r' u') (z u' ω) r)
        (fun u' ↦ Ψtilde r u') (noiseCov r) p)
      Ψtilde p u)) =ᵐ[P] R_m) :
    let δ_den := min (c_den / 2) (ε * Real.log 2 * c_den ^ 2 / (8 * (Kp * KΨ ^ 2 + 1)))
    let δ_num := ε * Real.log 2 * c_den / 8
    let Cnum := 265688 * Kp ^ 2 * KΨ ^ 4
    let Cden := 7 * (363 * (KΨ * Kn) ^ 2 + 363 * (KΨ * (ρ * Kp * KΨt)) ^ 2 +
      2 * (Real.sqrt (24 * (131392 * ρ * (Kp * KΨ ^ 2) ^ 4 +
        48 * ρ ^ 2 * (Kp * KΨ ^ 2) ^ 4)) + 363 * (KΨ * (ρ * Kp * KΨ)) ^ 2) +
      363 * (KΨ * (Kκ * Kn)) ^ 2 + 363 * (KΨ * (ρ * Kp * (Kκ * KΨt))) ^ 2 +
      2 * (Real.sqrt (24 * (131392 * ρ * (Kp * (Kκ * KΨ ^ 2)) ^ 4 +
        48 * ρ ^ 2 * (Kp * (Kκ * KΨ ^ 2)) ^ 4)) +
        363 * (KΨ * (ρ * Kp * (Kκ * KΨ))) ^ 2) +
      20 * Kp ^ 2 * Kκ ^ 2 * KΨ ^ 4)
    P.real {ω | ε / 2 < |R_m ω - rateDE M C Ψ Ψtilde κ noiseCov p u|} ≤
      (Cnum / δ_num ^ 2 + Cden / δ_den ^ 2) / ((M * C.card : ℕ) : ℝ) := by
  intro δ_den δ_num Cnum Cden
  let Rω : Ω → ℝ := fun ω ↦ achievableRate (siqnr C
    (fun r ↦ mrcEstimatedChannel M C (fun r' ↦ Ψ r' u) (z u ω) r)
    (fun r u' ↦ mrcEstimatedChannel M C (fun r' ↦ Ψ r' u') (z u' ω) r)
    noiseCov (fun r ↦ distortionCov (κ r)
      (fun u' ↦ mrcEstimatedChannel M C (fun r' ↦ Ψ r' u') (z u' ω) r)
      (fun u' ↦ Ψtilde r u') (noiseCov r) p)
    Ψtilde p u)
  let R₀ := rateDE M C Ψ Ψtilde κ noiseCov p u
  let B : Set Ω := {ω | ε / 2 < |R_m ω - R₀|}
  let b := fun ω u' ↦ mrcNormalizedChannel C (fun r ↦ Ψ r u') (z u' ω)
  let num := fun ω ↦ sgnlStoch C (b ω) p u
  let numDE := sgnlDE M C Ψ p u
  let den := fun ω ↦ nsStoch M C (b ω) noiseCov u + impfStoch M C (b ω) Ψtilde p u +
    intfStoch C (b ω) p u + qn1Stoch M C (b ω) κ noiseCov u +
    qn2Stoch M C (b ω) Ψtilde κ p u + qn3Stoch C (b ω) κ p u + qn4Stoch C (b ω) κ p u
  let denDE := nsDE M C Ψ noiseCov u + impfDE M C Ψ Ψtilde p u + intfDE M C Ψ p u +
    qn1DE M C Ψ κ noiseCov u + qn2DE M C Ψ Ψtilde κ p u + qn3DE M C Ψ κ p u + qn4DE M C Ψ κ p u
  obtain ⟨hnm, hn2, hdm, hd2, hnumDE_le⟩ := mrc_num_den_l2_bounds M C Ψ Ψtilde noiseCov κ p u z
    hM hC hKΨ hKΨt hKn hKκ hKp hΨ_psd hΨ_op hΨt_op hN_op hκ_abs hp_nn hp_le hcard hindep hz
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ_den : 0 < δ_den := lt_min (half_pos hc_den) (by positivity)
  have hδ_num : 0 < δ_num := by positivity
  have hsub : B ⊆ ({ω | δ_num ≤ |num ω - numDE|} ∪ {ω | δ_den ≤ |den ω - denDE|}) ∪
      {ω | Rω ω ≠ R_m ω} := by
    intro ω hω
    by_cases heq : Rω ω = R_m ω
    swap
    · exact Or.inr heq
    left
    have hωR : ε / 2 < |Rω ω - R₀| := by simpa only [B, Set.mem_ofPred_eq, heq] using hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hnum_lt : |num ω - numDE| < δ_num := lt_of_not_ge hnot.1
    have hden_lt : |den ω - denDE| < δ_den := lt_of_not_ge hnot.2
    have hnumDE_ub : |numDE| ≤ Kp * KΨ ^ 2 := by
      rwa [abs_of_nonneg (sgnlDE_nonneg M C Ψ u (hp_nn u))]
    have hsiq_eq : siqnr C (fun r ↦ mrcEstimatedChannel M C (fun r' ↦ Ψ r' u) (z u ω) r)
        (fun r u' ↦ mrcEstimatedChannel M C (fun r' ↦ Ψ r' u') (z u' ω) r)
        noiseCov (fun r ↦ distortionCov (κ r)
          (fun u' ↦ mrcEstimatedChannel M C (fun r' ↦ Ψ r' u') (z u' ω) r)
          (fun u' ↦ Ψtilde r u') (noiseCov r) p)
        Ψtilde p u = num ω / den ω :=
      siqnr_mrc_eq_stochasticRatio M C Ψ Ψtilde noiseCov κ p u (fun u' ↦ z u' ω) hM hC hΨ_psd
    have hsiq_nn : 0 ≤ num ω / den ω := by
      rw [← hsiq_eq]
      exact siqnr_nonneg C _ _ hN_psd (fun r hr ↦ distortionCov_posSemidef (hκ_nn r hr) _
        (hΨt_psd r hr) (hN_psd r hr) hp_nn) hΨt_psd hp_nn u
    have hsiqDE_nn : 0 ≤ numDE / denDE := by
      simpa only [numDE, denDE, siqnrDE_def] using
        siqnrDE_nonneg M C u hΨ_psd hΨt_psd hN_psd hκ_nn hp_nn
    have hrate_lt := mrc_siqnr_lip_gap_lt hc_den hden_lb hnumDE_ub hKp hε hsiq_nn
      hsiqDE_nn hnum_lt hden_lt
    have hr_lt' : |Rω ω - R₀| < ε / 2 := by
      simpa only [Rω, R₀, rateDE_def, hsiq_eq, siqnrDE_def] using hrate_lt
    exact hr_lt'.not_ge hωR.le
  have hnum_p : P.real {ω | δ_num ≤ |num ω - numDE|} ≤
      (Cnum / ((M * C.card : ℕ) : ℝ)) / δ_num ^ 2 := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      hnm.integrable_sq (δ_num ^ 2)
    have hset : {ω | δ_num ^ 2 ≤ (num ω - numDE) ^ 2} = {ω | δ_num ≤ |num ω - numDE|} := by
      ext ω; simp only [Set.mem_ofPred_eq, sq_le_sq, abs_of_pos hδ_num]
    rw [hset] at hmk
    exact (le_div_iff₀' (pow_pos hδ_num 2)).mpr (hmk.trans hn2)
  have hden_p : P.real {ω | δ_den ≤ |den ω - denDE|} ≤
      (Cden / ((M * C.card : ℕ) : ℝ)) / δ_den ^ 2 := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      hdm.integrable_sq (δ_den ^ 2)
    have hset : {ω | δ_den ^ 2 ≤ (den ω - denDE) ^ 2} = {ω | δ_den ≤ |den ω - denDE|} := by
      ext ω; simp only [Set.mem_ofPred_eq, sq_le_sq, abs_of_pos hδ_den]
    rw [hset] at hmk
    exact (le_div_iff₀' (pow_pos hδ_den 2)).mpr (hmk.trans hd2)
  have hm1 : P.real B ≤ P.real ({ω | δ_num ≤ |num ω - numDE|} ∪
      {ω | δ_den ≤ |den ω - denDE|}) + P.real {ω | Rω ω ≠ R_m ω} :=
    (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hm2 : P.real ({ω | δ_num ≤ |num ω - numDE|} ∪ {ω | δ_den ≤ |den ω - denDE|}) ≤
      P.real {ω | δ_num ≤ |num ω - numDE|} + P.real {ω | δ_den ≤ |den ω - denDE|} :=
    measureReal_union_le _ _
  have hnull_real : P.real {ω | Rω ω ≠ R_m ω} = 0 := by
    rw [measureReal_def, ae_iff.mp hR_m_ae, ENNReal.toReal_zero]
  have hm_tot : P.real B ≤
      P.real {ω | δ_num ≤ |num ω - numDE|} + P.real {ω | δ_den ≤ |den ω - denDE|} := by linarith
  refine hm_tot.trans ((add_le_add hnum_p hden_p).trans_eq ?_)
  ring

private lemma mrc_badEvent_integral_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Rω S : Ω → ℝ} {R₀ N CB C₀ K_R ε : ℝ} {B : Set Ω}
    (hB_meas : MeasurableSet B) (hB_int : Integrable (B.indicator (fun ω ↦ |Rω ω - R₀|)) P)
    (hR_nn : ∀ ω, 0 ≤ Rω ω) (hR_pt : ∀ ω, Rω ω ≤ achievableRate (C₀ * N) + (Real.log 2)⁻¹ * S ω)
    (hR₀_nn : 0 ≤ R₀) (hR₀_le : R₀ ≤ K_R) (hC₀_nn : 0 ≤ C₀) (hN_pos : 0 < N)
    (hK_R_nn : 0 ≤ K_R) (hS_mem : MemLp S 2 P) (hS_l2 : ∫ ω, S ω ^ 2 ∂P ≤ 2) (hCB_nn : 0 ≤ CB)
    (hB_prob : P.real B ≤ CB / N)
    (htail_lt : (Real.sqrt CB * (Real.sqrt 2 * (achievableRate (C₀ * N) + K_R) +
      2 * (Real.log 2)⁻¹)) / Real.sqrt N < ε / 2) :
    ∫ ω, B.indicator (fun ω ↦ |Rω ω - R₀|) ω ∂P < ε / 2 := by
  let c₀ : ℝ := achievableRate (C₀ * N) + K_R
  have hc₀_nn : 0 ≤ c₀ := add_nonneg (achievableRate_nonneg (mul_nonneg hC₀_nn hN_pos.le)) hK_R_nn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let G : Ω → ℝ := fun ω ↦ c₀ + (Real.log 2)⁻¹ * S ω
  have hG_mem : MemLp G 2 P := (memLp_const c₀).add (hS_mem.const_mul (Real.log 2)⁻¹)
  have hB_ind_mem : MemLp (B.indicator (1 : Ω → ℝ)) 2 P :=
    MemLp.indicator hB_meas.nullMeasurableSet (memLp_const (1 : ℝ))
  have hB_pt : ∀ ω, B.indicator (fun ω ↦ |Rω ω - R₀|) ω ≤ B.indicator (1 : Ω → ℝ) ω * G ω := by
    intro ω
    by_cases hω : ω ∈ B
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, one_mul]
      have hsub : |Rω ω - R₀| ≤ Rω ω + R₀ := by
        rw [abs_le]; exact ⟨by linarith [hR_nn ω, hR₀_nn], by linarith [hR₀_nn]⟩
      exact hsub.trans (by dsimp only [G, c₀]; linarith [hR_pt ω, hR₀_le])
    · simp [hω]
  have hmul_int : Integrable (fun ω ↦ B.indicator (1 : Ω → ℝ) ω * G ω) P :=
    hB_ind_mem.integrable_mul hG_mem
  have hB_cs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hB_ind_mem hG_mem
  have hind_sq : ∫ ω, (B.indicator (1 : Ω → ℝ) ω) ^ 2 ∂P = P.real B := by
    have heq : (fun ω ↦ (B.indicator (1 : Ω → ℝ) ω) ^ 2) = B.indicator 1 := by
      ext ω; by_cases hω : ω ∈ B <;> simp [hω]
    rw [heq, integral_indicator_one hB_meas]
  have hG_sq : ∫ ω, G ω ^ 2 ∂P ≤ (Real.sqrt 2 * c₀ + 2 * (Real.log 2)⁻¹) ^ 2 :=
    integral_const_add_mul_sq_le hS_mem hS_l2 hc₀_nn (inv_nonneg.mpr hlog2.le)
  rw [hind_sq] at hB_cs
  have hmul_sq : (∫ ω, B.indicator (1 : Ω → ℝ) ω * G ω ∂P) ^ 2 ≤
      (CB / N) * (Real.sqrt 2 * c₀ + 2 * (Real.log 2)⁻¹) ^ 2 :=
    hB_cs.trans (mul_le_mul hB_prob hG_sq (integral_nonneg fun _ ↦ sq_nonneg _)
      (div_nonneg hCB_nn hN_pos.le))
  have hsqrt_le := Real.le_sqrt_of_sq_le hmul_sq
  have hG_c_nn : 0 ≤ Real.sqrt 2 * c₀ + 2 * (Real.log 2)⁻¹ :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hc₀_nn)
      (mul_nonneg (by norm_num) (inv_nonneg.mpr hlog2.le))
  have hprod_eq : Real.sqrt ((CB / N) * (Real.sqrt 2 * c₀ + 2 * (Real.log 2)⁻¹) ^ 2) =
      (Real.sqrt CB * (Real.sqrt 2 * c₀ + 2 * (Real.log 2)⁻¹)) / Real.sqrt N := by
    rw [Real.sqrt_mul (div_nonneg hCB_nn hN_pos.le), Real.sqrt_div hCB_nn,
      Real.sqrt_sq hG_c_nn]
    ring
  exact (integral_mono hB_int hmul_int hB_pt).trans_lt
    ((hsqrt_le.trans_eq hprod_eq).trans_lt htail_lt)

/-- Integrability of the instantaneous MRC rate `R_u` and convergence of the expected rate
`E[R_u] - R_u^o → 0` (Section 3, L507) under a uniform positive thermal-noise floor
`noiseCov n r ≥ c_noise • 1` and diverging combining dimension `M n * (C n).card → ∞`. -/
theorem tendsto_integral_achievableRate_sub_rateDE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R U : ℕ → Type*} [∀ n, DecidableEq (R n)]
    [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)] (M : ℕ → ℕ) (C : ∀ n, Finset (R n))
    (Ψ Ψtilde : ∀ n, R n → U n → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (noiseCov : ∀ n, R n → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (κ : ∀ n, R n → ℝ) (p : ∀ n, U n → ℝ) (u : ∀ n, U n)
    (z : ∀ n, U n → Ω → Fin (M n) × ↥(C n) → ℂ)
    {KΨ KΨt Kn Kκ Kp ρ c_den c_noise : ℝ} (hM : ∀ n, 0 < M n) (hC : ∀ n, (C n).Nonempty)
    (hKΨ : 0 ≤ KΨ) (hKΨt : 0 ≤ KΨt) (hKn : 0 ≤ Kn) (hKκ : 0 ≤ Kκ) (hKp : 0 ≤ Kp)
    (hΨ_psd : ∀ n, ∀ r ∈ C n, ∀ u', (Ψ n r u').PosSemidef)
    (hΨt_psd : ∀ n, ∀ r ∈ C n, ∀ u', (Ψtilde n r u').PosSemidef)
    (hc_noise : 0 < c_noise)
    (hN_floor : ∀ n, ∀ r ∈ C n, (noiseCov n r - (c_noise : ℂ) • 1).PosSemidef)
    (hΨ_op : ∀ n, ∀ r ∈ C n, ∀ u', ‖Ψ n r u'‖ ≤ KΨ)
    (hΨt_op : ∀ n, ∀ r ∈ C n, ∀ u', ‖Ψtilde n r u'‖ ≤ KΨt)
    (hN_op : ∀ n, ∀ r ∈ C n, ‖noiseCov n r‖ ≤ Kn)
    (hκ_nn : ∀ n, ∀ r ∈ C n, 0 ≤ κ n r)
    (hκ_abs : ∀ n, ∀ r ∈ C n, |κ n r| ≤ Kκ)
    (hp_nn : ∀ n u', 0 ≤ p n u') (hp_le : ∀ n u', p n u' ≤ Kp)
    (hcard : ∀ n, (Fintype.card (U n) : ℝ) ≤ ρ * ((M n * (C n).card : ℕ) : ℝ))
    (hindep : ∀ n, iIndepFun (z n) P)
    (hz : ∀ n u', HasLaw (z n u') (properComplexGaussianMeasure (0 : Fin (M n) × ↥(C n) → ℂ)
      ((Complex.ofReal ((M n * (C n).card : ℕ) : ℝ)⁻¹) • 1)) P)
    (hdim : Tendsto (fun n ↦ ((M n * (C n).card : ℕ) : ℝ)) atTop atTop)
    (hc_den : 0 < c_den)
    (hden_lb : ∀ n, c_den ≤ nsDE (M n) (C n) (Ψ n) (noiseCov n) (u n) +
      impfDE (M n) (C n) (Ψ n) (Ψtilde n) (p n) (u n) +
      intfDE (M n) (C n) (Ψ n) (p n) (u n) +
      qn1DE (M n) (C n) (Ψ n) (κ n) (noiseCov n) (u n) +
      qn2DE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (p n) (u n) +
      qn3DE (M n) (C n) (Ψ n) (κ n) (p n) (u n) +
      qn4DE (M n) (C n) (Ψ n) (κ n) (p n) (u n)) :
    let hHat := fun n ω r u' ↦
      mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r
    let w := fun n ω r ↦ hHat n ω r (u n)
    let quantCov := fun n ω r ↦ distortionCov (κ n r) (fun u' ↦ hHat n ω r u')
      (fun u' ↦ Ψtilde n r u') (noiseCov n r) (p n)
    (∀ n, Integrable (fun ω ↦
      achievableRate (siqnr (C n) (w n ω) (hHat n ω) (noiseCov n) (quantCov n ω)
        (Ψtilde n) (p n) (u n))) P) ∧
    Tendsto (fun n ↦
      (∫ ω, achievableRate (siqnr (C n) (w n ω) (hHat n ω) (noiseCov n) (quantCov n ω)
        (Ψtilde n) (p n) (u n)) ∂P) -
        rateDE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (noiseCov n) (p n) (u n))
      atTop (𝓝 0) := by
  classical
  dsimp only
  let N : ℕ → ℝ := fun n ↦ ((M n * (C n).card : ℕ) : ℝ)
  have hN_ge1 : ∀ n, 1 ≤ N n := fun n ↦ by
    dsimp only [N]; exact_mod_cast Nat.succ_le_of_lt (mul_pos (hM n) (hC n).card_pos)
  have hN_pos : ∀ n, 0 < N n := fun n ↦ lt_of_lt_of_le zero_lt_one (hN_ge1 n)
  have hN_psd : ∀ n, ∀ r ∈ C n, (noiseCov n r).PosSemidef := fun n r hr ↦
    posSemidef_of_sub_smul_one_posSemidef hc_noise (hN_floor n r hr)
  let Rω : ∀ n, Ω → ℝ := fun n ω ↦ achievableRate (siqnr (C n)
    (fun r ↦ mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' (u n)) (z n (u n) ω) r)
    (fun r u' ↦ mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r)
    (noiseCov n) (fun r ↦ distortionCov (κ n r)
      (fun u' ↦ mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r)
      (fun u' ↦ Ψtilde n r u') (noiseCov n r) (p n))
    (Ψtilde n) (p n) (u n))
  let S : ∀ n, Ω → ℝ := fun n ω ↦ ∑ i : Fin (M n) × ↥(C n), ‖z n (u n) ω i‖ ^ 2
  have hC₀_nn : 0 ≤ Kp * KΨ / c_noise := by positivity
  have hR_nonneg : ∀ n ω, 0 ≤ Rω n ω := fun n ω ↦
    achievableRate_nonneg (siqnr_nonneg _ _ _ (hN_psd n) (fun r hr ↦
      distortionCov_posSemidef (hκ_nn n r hr) _ (hΨt_psd n r hr) (hN_psd n r hr) (hp_nn n))
      (hΨt_psd n) (hp_nn n) (u n))
  have hR_pt_bd : ∀ n ω, Rω n ω ≤
      achievableRate ((Kp * KΨ / c_noise) * N n) + (Real.log 2)⁻¹ * S n ω := fun n ω ↦
    mrc_rate_pointwise_le (M n) (C n) (Ψ n) (Ψtilde n) (noiseCov n) (κ n) (p n) (u n)
      (fun u' ↦ z n u' ω) (hM n) (hC n) hKΨ hKp hc_noise
      (fun r hr ↦ hΨ_psd n r hr (u n)) (fun r hr ↦ hΨ_op n r hr (u n)) (hΨt_psd n)
      (hN_floor n) (hκ_nn n) (hp_nn n) (hp_le n (u n))
  have hS_mem : ∀ n, MemLp (S n) 2 P := fun n ↦ by
    have hmem_sq (i : Fin (M n) × ↥(C n)) : MemLp (fun ω ↦ ‖z n (u n) ω i‖ ^ 2) 2 P := by
      have hi : MemLp (fun ω ↦ z n (u n) ω i) 4 P :=
        (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
          (hz n (u n)).aemeasurable).mp ((hz n (u n)).map_eq ▸
            memLp_apply_properComplexGaussianMeasure 0 _ i 4 (by norm_num))
      let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
      simpa only [sq] using hi.norm.fun_mul hi.norm
    have hsum_eq : S n = ∑ i : Fin (M n) × ↥(C n), fun ω ↦ ‖z n (u n) ω i‖ ^ 2 := by
      ext ω; simp [S]
    rw [hsum_eq]; exact memLp_finsetSum' Finset.univ fun i _ ↦ hmem_sq i
  have hS_l2 : ∀ n, ∫ ω, S n ω ^ 2 ∂P ≤ 2 := fun n ↦ by
    have hz' : HasLaw (z n (u n)) (properComplexGaussianMeasure (0 : Fin (M n) × ↥(C n) → ℂ)
        ((Complex.ofReal (Fintype.card (Fin (M n) × ↥(C n)) : ℝ)⁻¹) • 1)) P := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]; exact hz n (u n)
    exact integral_sum_norm_sq_pow_two_le hz'
  have hR_ae : ∀ n, AEStronglyMeasurable (Rω n) P := fun n ↦
    mrc_rate_aestronglyMeasurable (M n) (C n) (Ψ n) (Ψtilde n) (noiseCov n) (κ n) (p n)
      (u n) (z n) (hM n) (hC n) hKΨ hKΨt hKn hKκ hKp (hΨ_psd n) (hΨ_op n) (hΨt_op n)
      (hN_op n) (hκ_abs n) (hp_nn n) (hp_le n) (hcard n) (hindep n) (hz n)
  have hR_int : ∀ n, Integrable (Rω n) P := fun n ↦ by
    have hdom : MemLp (fun ω ↦ achievableRate ((Kp * KΨ / c_noise) * N n) +
        (Real.log 2)⁻¹ * S n ω) 2 P := (memLp_const _).add ((hS_mem n).const_mul _)
    exact (hdom.integrable (by norm_num)).mono' (hR_ae n) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hR_nonneg n ω)]; exact hR_pt_bd n ω)
  refine ⟨hR_int, ?_⟩
  let R₀ : ℕ → ℝ := fun n ↦ rateDE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (noiseCov n) (p n) (u n)
  let K_R : ℝ := achievableRate (Kp * KΨ ^ 2 / c_den)
  have hR₀_le : ∀ n, R₀ n ≤ K_R := fun n ↦ by
    have hbd := mrc_num_den_l2_bounds (M n) (C n) (Ψ n) (Ψtilde n) (noiseCov n) (κ n) (p n)
      (u n) (z n) (hM n) (hC n) hKΨ hKΨt hKn hKκ hKp (hΨ_psd n) (hΨ_op n) (hΨt_op n) (hN_op n)
      (hκ_abs n) (hp_nn n) (hp_le n) (hcard n) (hindep n) (hz n)
    have hsiq_le : siqnrDE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (noiseCov n) (p n) (u n) ≤
        Kp * KΨ ^ 2 / c_den := by
      rw [siqnrDE_def]; exact div_le_div₀ (by positivity) hbd.2.2.2.2 hc_den (hden_lb n)
    dsimp only [R₀, K_R]; rw [rateDE_def, achievableRate_def, achievableRate_def]
    refine (Real.logb_le_logb (by norm_num) ?_ ?_).mpr (by linarith)
    · have hnn := siqnrDE_nonneg (M n) (C n) (u n) (hΨ_psd n) (hΨt_psd n) (hN_psd n)
        (hκ_nn n) (hp_nn n)
      linarith
    · have hfrac_nn : 0 ≤ Kp * KΨ ^ 2 / c_den :=
        div_nonneg (mul_nonneg hKp (sq_nonneg KΨ)) hc_den.le
      linarith
  have hR₀_nn : ∀ n, 0 ≤ R₀ n := fun n ↦ by
    dsimp only [R₀]; rw [rateDE_def]
    exact achievableRate_nonneg (siqnrDE_nonneg (M n) (C n) (u n) (hΨ_psd n) (hΨt_psd n)
      (hN_psd n) (hκ_nn n) (hp_nn n))
  have hK_R_nn : 0 ≤ K_R := achievableRate_nonneg (by positivity)
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ_den := min (c_den / 2) (ε * Real.log 2 * c_den ^ 2 / (8 * (Kp * KΨ ^ 2 + 1)))
  let δ_num := ε * Real.log 2 * c_den / 8
  let Cnum := 265688 * Kp ^ 2 * KΨ ^ 4
  let Cden := 7 * (363 * (KΨ * Kn) ^ 2 + 363 * (KΨ * (ρ * Kp * KΨt)) ^ 2 +
    2 * (Real.sqrt (24 * (131392 * ρ * (Kp * KΨ ^ 2) ^ 4 +
      48 * ρ ^ 2 * (Kp * KΨ ^ 2) ^ 4)) + 363 * (KΨ * (ρ * Kp * KΨ)) ^ 2) +
    363 * (KΨ * (Kκ * Kn)) ^ 2 + 363 * (KΨ * (ρ * Kp * (Kκ * KΨt))) ^ 2 +
    2 * (Real.sqrt (24 * (131392 * ρ * (Kp * (Kκ * KΨ ^ 2)) ^ 4 +
      48 * ρ ^ 2 * (Kp * (Kκ * KΨ ^ 2)) ^ 4)) +
      363 * (KΨ * (ρ * Kp * (Kκ * KΨ))) ^ 2) +
    20 * Kp ^ 2 * Kκ ^ 2 * KΨ ^ 4)
  let CB : ℝ := Cnum / δ_num ^ 2 + Cden / δ_den ^ 2
  have hCB_nn : 0 ≤ CB := by have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  have hlim_tail : Tendsto (fun n ↦
      (Real.sqrt CB * (Real.sqrt 2 * (achievableRate ((Kp * KΨ / c_noise) * N n) + K_R) +
        2 * (Real.log 2)⁻¹)) / Real.sqrt (N n)) atTop (𝓝 0) := by
    have heq : (fun n ↦
        (Real.sqrt CB * (Real.sqrt 2 * (achievableRate ((Kp * KΨ / c_noise) * N n) + K_R) +
          2 * (Real.log 2)⁻¹)) / Real.sqrt (N n)) =
        fun n ↦ ((Real.sqrt CB * Real.sqrt 2) * Real.logb 2 (1 + (Kp * KΨ / c_noise) * N n) +
          Real.sqrt CB * (Real.sqrt 2 * K_R + 2 * (Real.log 2)⁻¹)) / Real.sqrt (N n) := by
      ext n; rw [achievableRate_def]; ring
    rw [heq]
    exact tendsto_log_add_mul_div_sqrt_zero hC₀_nn (by positivity) (by positivity) hN_ge1 hdim
  rcases eventually_atTop.mp (hlim_tail.eventually (gt_mem_nhds (half_pos hε))) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hint_sub : Integrable (fun ω ↦ Rω n ω - R₀ n) P := (hR_int n).sub (integrable_const _)
  have hint_abs : Integrable (fun ω ↦ |Rω n ω - R₀ n|) P := hint_sub.abs
  have hmean_eq : (∫ ω, Rω n ω ∂P) - R₀ n = ∫ ω, Rω n ω - R₀ n ∂P := by
    rw [integral_sub (hR_int n) (integrable_const _), integral_const, probReal_univ, one_smul]
  have hmean_le : |(∫ ω, Rω n ω ∂P) - R₀ n| ≤ ∫ ω, |Rω n ω - R₀ n| ∂P := by
    rw [hmean_eq]; exact abs_integral_le_integral_abs
  let R_m : Ω → ℝ := (hR_ae n).mk (Rω n)
  have hR_m_meas : Measurable R_m := (hR_ae n).stronglyMeasurable_mk.measurable
  have hR_m_ae : Rω n =ᵐ[P] R_m := (hR_ae n).ae_eq_mk
  let B : Set Ω := {ω | ε / 2 < |R_m ω - R₀ n|}
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hR_m_meas.sub measurable_const))
  have hAc_int : Integrable (Bᶜ.indicator (fun ω ↦ |Rω n ω - R₀ n|)) P :=
    hint_abs.indicator hB_meas.compl
  have hB_int : Integrable (B.indicator (fun ω ↦ |Rω n ω - R₀ n|)) P :=
    hint_abs.indicator hB_meas
  have hAc_bd : ∫ ω, Bᶜ.indicator (fun ω ↦ |Rω n ω - R₀ n|) ω ∂P ≤ ε / 2 := by
    have hae : Bᶜ.indicator (fun ω ↦ |Rω n ω - R₀ n|) ≤ᵐ[P] fun _ ↦ ε / 2 := by
      filter_upwards [hR_m_ae] with ω hωeq
      by_cases hω : ω ∈ B
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω)]; exact (half_pos hε).le
      · rw [Set.indicator_of_mem (Set.mem_compl hω), hωeq]; exact not_lt.mp hω
    refine (integral_mono_ae hAc_int (integrable_const (ε / 2)) hae).trans ?_
    simp [integral_const, probReal_univ]
  have hB_prob : P.real B ≤ CB / N n :=
    mrc_badEvent_prob_le (M n) (C n) (Ψ n) (Ψtilde n) (noiseCov n) (κ n) (p n) (u n) (z n)
      (hM n) (hC n) hKΨ hKΨt hKn hKκ hKp (hΨ_psd n) (hΨt_psd n) (hN_psd n) (hΨ_op n) (hΨt_op n)
      (hN_op n) (hκ_nn n) (hκ_abs n) (hp_nn n) (hp_le n) (hcard n) (hindep n) (hz n)
      hc_den (hden_lb n) hε R_m hR_m_ae
  have hB_int_bd : ∫ ω, B.indicator (fun ω ↦ |Rω n ω - R₀ n|) ω ∂P < ε / 2 :=
    mrc_badEvent_integral_lt hB_meas hB_int (hR_nonneg n) (hR_pt_bd n) (hR₀_nn n) (hR₀_le n)
      hC₀_nn (hN_pos n) hK_R_nn (hS_mem n) (hS_l2 n) hCB_nn hB_prob (hN₀ n hn)
  have hsum_bd : ∫ ω, |Rω n ω - R₀ n| ∂P < ε := by
    have heq : ∫ ω, |Rω n ω - R₀ n| ∂P =
        ∫ ω, Bᶜ.indicator (fun ω ↦ |Rω n ω - R₀ n|) ω ∂P +
          ∫ ω, B.indicator (fun ω ↦ |Rω n ω - R₀ n|) ω ∂P := by
      rw [← integral_add hAc_int hB_int]
      exact integral_congr_ae (.of_forall fun ω ↦
        (congr_fun (Set.indicator_compl_add_self B (fun ω ↦ |Rω n ω - R₀ n|)) ω).symm)
    rw [heq]; linarith [hAc_bd, hB_int_bd]
  exact hmean_le.trans_lt hsum_bd

end ExpectedRateConvergence

section FronthaulSpecializationAndWitness

/-- Monotonicity upper bound on the rate-distortion quantization factor
`κ_r = Γ_q / (2^{L_r / M} - 1)` when `L_r / M ≥ Lmin > 0` and `0 ≤ Γ_q ≤ KΓ` (Section 3, L420). -/
theorem compression_distortionFactor_le {Γq KΓ L Lmin : ℝ} {M : ℕ}
    (hΓ_nn : 0 ≤ Γq) (hΓ_le : Γq ≤ KΓ) (hLmin : 0 < Lmin) (hL_ge : Lmin ≤ L / (M : ℝ))
    (hM : 0 < M) :
    0 ≤ distortionFactor Γq L M ∧ distortionFactor Γq L M ≤ KΓ / ((2 : ℝ) ^ Lmin - 1) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hL_pos : 0 < L := by
    have hdiv : 0 < L / (M : ℝ) := lt_of_lt_of_le hLmin hL_ge
    exact (div_pos_iff_of_pos_right hM_pos).mp hdiv
  refine ⟨distortionFactor_nonneg hΓ_nn hL_pos hM, ?_⟩
  have hexp_min : 1 < (2 : ℝ) ^ Lmin := Real.one_lt_rpow (by norm_num) hLmin
  have hexp_le : (2 : ℝ) ^ Lmin ≤ (2 : ℝ) ^ (L / (M : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hL_ge
  rw [distortionFactor_def]
  exact div_le_div₀ (hΓ_nn.trans hΓ_le) hΓ_le (sub_pos.mpr hexp_min) (sub_le_sub_right hexp_le 1)

/-- Full Section 3 asymptotic convergence under fronthaul compression
`κ n r = Γ_q / (2^{L_r / M} - 1)` with uniformly positive per-antenna fronthaul rate
`0 < Lmin ≤ L n r / M n`: almost-sure rate convergence `R_u - R_u^o → 0`, integrability of
`R_u`, and expected-rate convergence `E[R_u] - R_u^o → 0`. -/
theorem tendsto_ae_and_integral_rateDE_of_fronthaulRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R U : ℕ → Type*} [∀ n, DecidableEq (R n)]
    [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)] (M : ℕ → ℕ) (C : ∀ n, Finset (R n))
    (Ψ Ψtilde : ∀ n, R n → U n → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (noiseCov : ∀ n, R n → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (Γq : ℕ → ℝ) (L : ∀ n, R n → ℝ) (p : ∀ n, U n → ℝ) (u : ∀ n, U n)
    (z : ∀ n, U n → Ω → Fin (M n) × ↥(C n) → ℂ)
    {KΨ KΨt Kn KΓ Lmin Kp ρ c_den c_noise : ℝ}
    (hM : ∀ n, 0 < M n) (hC : ∀ n, (C n).Nonempty)
    (hKΨ : 0 ≤ KΨ) (hKΨt : 0 ≤ KΨt) (hKn : 0 ≤ Kn) (hKΓ : 0 ≤ KΓ) (hKp : 0 ≤ Kp)
    (hLmin : 0 < Lmin)
    (hΓ_nn : ∀ n, 0 ≤ Γq n) (hΓ_le : ∀ n, Γq n ≤ KΓ)
    (hL_ge : ∀ n, ∀ r ∈ C n, Lmin ≤ L n r / (M n : ℝ))
    (hΨ_psd : ∀ n, ∀ r ∈ C n, ∀ u', (Ψ n r u').PosSemidef)
    (hΨt_psd : ∀ n, ∀ r ∈ C n, ∀ u', (Ψtilde n r u').PosSemidef)
    (hc_noise : 0 < c_noise)
    (hN_floor : ∀ n, ∀ r ∈ C n, (noiseCov n r - (c_noise : ℂ) • 1).PosSemidef)
    (hΨ_op : ∀ n, ∀ r ∈ C n, ∀ u', ‖Ψ n r u'‖ ≤ KΨ)
    (hΨt_op : ∀ n, ∀ r ∈ C n, ∀ u', ‖Ψtilde n r u'‖ ≤ KΨt)
    (hN_op : ∀ n, ∀ r ∈ C n, ‖noiseCov n r‖ ≤ Kn)
    (hp_nn : ∀ n u', 0 ≤ p n u') (hp_le : ∀ n u', p n u' ≤ Kp)
    (hcard : ∀ n, (Fintype.card (U n) : ℝ) ≤ ρ * ((M n * (C n).card : ℕ) : ℝ))
    (hindep : ∀ n, iIndepFun (z n) P)
    (hz : ∀ n u', HasLaw (z n u') (properComplexGaussianMeasure (0 : Fin (M n) × ↥(C n) → ℂ)
      ((Complex.ofReal ((M n * (C n).card : ℕ) : ℝ)⁻¹) • 1)) P)
    (hsum : Summable (fun n ↦ (((M n * (C n).card : ℕ) : ℝ) ^ 2)⁻¹))
    (hc_den : 0 < c_den)
    (hden_lb : ∀ n, c_den ≤
      nsDE (M n) (C n) (Ψ n) (noiseCov n) (u n) +
      impfDE (M n) (C n) (Ψ n) (Ψtilde n) (p n) (u n) +
      intfDE (M n) (C n) (Ψ n) (p n) (u n) +
      qn1DE (M n) (C n) (Ψ n) (fun r ↦ distortionFactor (Γq n) (L n r) (M n))
        (noiseCov n) (u n) +
      qn2DE (M n) (C n) (Ψ n) (Ψtilde n) (fun r ↦ distortionFactor (Γq n) (L n r) (M n))
        (p n) (u n) +
      qn3DE (M n) (C n) (Ψ n) (fun r ↦ distortionFactor (Γq n) (L n r) (M n)) (p n) (u n) +
      qn4DE (M n) (C n) (Ψ n) (fun r ↦ distortionFactor (Γq n) (L n r) (M n)) (p n) (u n)) :
    let κ := fun n r ↦ distortionFactor (Γq n) (L n r) (M n)
    let hHat := fun n ω r u' ↦
      mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r
    let w := fun n ω r ↦ hHat n ω r (u n)
    let quantCov := fun n ω r ↦ distortionCov (κ n r) (fun u' ↦ hHat n ω r u')
      (fun u' ↦ Ψtilde n r u') (noiseCov n r) (p n)
    (∀ᵐ ω ∂P, Tendsto (fun n ↦
      achievableRate (siqnr (C n) (w n ω) (hHat n ω) (noiseCov n) (quantCov n ω)
        (Ψtilde n) (p n) (u n)) -
        rateDE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (noiseCov n) (p n) (u n))
      atTop (𝓝 0)) ∧
    (∀ n, Integrable (fun ω ↦
      achievableRate (siqnr (C n) (w n ω) (hHat n ω) (noiseCov n) (quantCov n ω)
        (Ψtilde n) (p n) (u n))) P) ∧
    Tendsto (fun n ↦
      (∫ ω, achievableRate (siqnr (C n) (w n ω) (hHat n ω) (noiseCov n) (quantCov n ω)
        (Ψtilde n) (p n) (u n)) ∂P) -
        rateDE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (noiseCov n) (p n) (u n))
      atTop (𝓝 0) := by
  dsimp only
  let κ : ∀ n, R n → ℝ := fun n r ↦ distortionFactor (Γq n) (L n r) (M n)
  let Kκ : ℝ := KΓ / ((2 : ℝ) ^ Lmin - 1)
  have hexp_min : 1 < (2 : ℝ) ^ Lmin := Real.one_lt_rpow (by norm_num) hLmin
  have hKκ : 0 ≤ Kκ := div_nonneg hKΓ (sub_pos.mpr hexp_min).le
  have hκ_nn : ∀ n, ∀ r ∈ C n, 0 ≤ κ n r := fun n r hr ↦
    (compression_distortionFactor_le (hΓ_nn n) (hΓ_le n) hLmin (hL_ge n r hr) (hM n)).1
  have hκ_abs : ∀ n, ∀ r ∈ C n, |κ n r| ≤ Kκ := fun n r hr ↦ by
    have hbd := compression_distortionFactor_le (hΓ_nn n) (hΓ_le n) hLmin (hL_ge n r hr) (hM n)
    rw [abs_of_nonneg hbd.1]
    exact hbd.2
  have hN_psd : ∀ n, ∀ r ∈ C n, (noiseCov n r).PosSemidef := fun n r hr ↦ by
    have hc : (0 : ℂ) ≤ (c_noise : ℂ) := by
      rw [RCLike.nonneg_iff]; exact ⟨hc_noise.le, by simp⟩
    simpa only [sub_add_cancel] using (hN_floor n r hr).add (Matrix.PosSemidef.one.smul hc)
  have hN_pos : ∀ n, (0 : ℝ) < ((M n * (C n).card : ℕ) : ℝ) := fun n ↦
    Nat.cast_pos.mpr (mul_pos (hM n) (hC n).card_pos)
  have hdim : Tendsto (fun n ↦ ((M n * (C n).card : ℕ) : ℝ)) atTop atTop :=
    tendsto_dim_of_summable_inv_sq hN_pos hsum
  have hae := tendsto_ae_achievableRate_sub_rateDE M C Ψ Ψtilde noiseCov κ p u z hM hC hKΨ
    hKΨt hKn hKκ hKp hΨ_psd hΨt_psd hN_psd hΨ_op hΨt_op hN_op hκ_nn hκ_abs hp_nn hp_le
    hcard hindep hz hsum hc_den hden_lb
  obtain ⟨hint, hexp⟩ := tendsto_integral_achievableRate_sub_rateDE M C Ψ Ψtilde noiseCov κ p u z
    hM hC hKΨ hKΨt hKn hKκ hKp hΨ_psd hΨt_psd hc_noise hN_floor hΨ_op hΨt_op hN_op hκ_nn hκ_abs
    hp_nn hp_le hcard hindep hz hdim hc_den hden_lb
  exact ⟨hae, hint, hexp⟩

private lemma witness_infinitePi_indep_hasLaw (ι U : ℕ → Type) [∀ n, Fintype (U n)]
    (μ : ∀ n, Measure (ι n → ℂ)) [∀ n, IsProbabilityMeasure (μ n)] :
    let Ω := ∀ n : ℕ, U n → (ι n → ℂ)
    let P : Measure Ω := Measure.infinitePi (fun n ↦ Measure.pi fun _ : U n ↦ μ n)
    let z : ∀ n, U n → Ω → ι n → ℂ := fun n u' ω ↦ ω n u'
    (∀ n, iIndepFun (z n) P) ∧ (∀ n u', HasLaw (z n u') (μ n) P) := by
  intro Ω P z
  refine ⟨fun n ↦ ?_, fun n u' ↦ ?_⟩
  · have hind_row : iIndepFun (fun (u' : U n) (r : U n → ι n → ℂ) ↦ r u')
        (Measure.pi fun _ : U n ↦ μ n) :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    have hmap : P.map (fun ω ↦ ω n) = Measure.pi fun _ : U n ↦ μ n :=
      Measure.infinitePi_map_eval (fun k ↦ Measure.pi fun _ : U k ↦ μ k) n
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s S hS ↦ ?_
    have hmeas_n : Measurable (fun ω : Ω ↦ ω n) := measurable_pi_apply n
    have hm_pre : ∀ u' ∈ s, MeasurableSet ((fun r : U n → ι n → ℂ ↦ r u') ⁻¹' S u') :=
      fun u' hu' ↦ (measurable_pi_apply u') (hS u' hu')
    have hm_inter : MeasurableSet
        (⋂ u' ∈ s, (fun r : U n → ι n → ℂ ↦ r u') ⁻¹' S u') :=
      Finset.measurableSet_biInter s hm_pre
    have hpre : (⋂ u' ∈ s, (fun ω : Ω ↦ z n u' ω) ⁻¹' S u') =
        (fun ω : Ω ↦ ω n) ⁻¹' (⋂ u' ∈ s, (fun r : U n → ι n → ℂ ↦ r u') ⁻¹' S u') := by
      ext ω; simp [z]
    have hmap_inter := Measure.map_apply hmeas_n hm_inter (μ := P)
    rw [hmap] at hmap_inter
    rw [hpre, ← hmap_inter]
    have h_each : ∀ u' ∈ s, P ((fun ω ↦ z n u' ω) ⁻¹' S u') =
        (Measure.pi fun _ : U n ↦ μ n)
          ((fun r : U n → ι n → ℂ ↦ r u') ⁻¹' S u') := fun u' hu' ↦ by
      have hmap_i := Measure.map_apply hmeas_n (hm_pre u' hu') (μ := P)
      rw [hmap] at hmap_i
      rw [show (fun ω : Ω ↦ z n u' ω) ⁻¹' S u' =
          (fun ω : Ω ↦ ω n) ⁻¹' ((fun r : U n → ι n → ℂ ↦ r u') ⁻¹' S u') from rfl,
        ← hmap_i]
    rw [Finset.prod_congr rfl h_each]
    exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_row s hS
  · have hmeas_u' : Measurable (z n u') := (measurable_pi_apply u').comp (measurable_pi_apply n)
    refine ⟨hmeas_u'.aemeasurable, ?_⟩
    rw [show z n u' = (fun r : U n → ι n → ℂ ↦ r u') ∘ (fun ω : Ω ↦ ω n) from rfl,
      ← Measure.map_map (measurable_pi_apply u') (measurable_pi_apply n),
      Measure.infinitePi_map_eval (fun k ↦ Measure.pi fun _ : U k ↦ μ k) n,
      (measurePreserving_eval _ u').map_eq]

private lemma witness_de_den_lb (n : ℕ) :
    let M : ℕ → ℕ := fun n ↦ n + 1
    let C : ∀ _n : ℕ, Finset (Fin 2) := fun _ ↦ Finset.univ
    let Ψ : ∀ n, Fin 2 → Fin (n + 1) → Matrix (Fin (M n)) (Fin (M n)) ℂ := fun _ _ _ ↦
      Matrix.diagonal (fun m ↦ if m.1 % 2 = 0 then (2 : ℂ) else 1)
    let Ψtilde : ∀ n, Fin 2 → Fin (n + 1) → Matrix (Fin (M n)) (Fin (M n)) ℂ := fun _ _ _ ↦
      (1 / 2 : ℂ) • 1
    let noiseCov : ∀ n, Fin 2 → Matrix (Fin (M n)) (Fin (M n)) ℂ := fun _ _ ↦
      Matrix.diagonal (fun m ↦ if m.1 % 2 = 0 then (2 : ℂ) else 1)
    let Γq : ℕ → ℝ := fun _ ↦ 1
    let L : ℕ → Fin 2 → ℝ := fun n _ ↦ 2 * (M n : ℝ)
    let p : ∀ n, Fin (n + 1) → ℝ := fun _ _ ↦ 1
    let u : ∀ n, Fin (n + 1) := fun _ ↦ 0
    1 / 4 ≤ nsDE (M n) (C n) (Ψ n) (noiseCov n) (u n) +
      impfDE (M n) (C n) (Ψ n) (Ψtilde n) (p n) (u n) +
      intfDE (M n) (C n) (Ψ n) (p n) (u n) +
      qn1DE (M n) (C n) (Ψ n) (fun r ↦ distortionFactor (Γq n) (L n r) (M n))
        (noiseCov n) (u n) +
      qn2DE (M n) (C n) (Ψ n) (Ψtilde n) (fun r ↦ distortionFactor (Γq n) (L n r) (M n))
        (p n) (u n) +
      qn3DE (M n) (C n) (Ψ n) (fun r ↦ distortionFactor (Γq n) (L n r) (M n)) (p n) (u n) +
      qn4DE (M n) (C n) (Ψ n) (fun r ↦ distortionFactor (Γq n) (L n r) (M n)) (p n) (u n) := by
  intro M C Ψ Ψtilde noiseCov Γq L p u
  have hM : 0 < M n := Nat.succ_pos n
  have hC_card : (C n).card = 2 := by simp [C]
  have hΨ_psd : ∀ r ∈ C n, ∀ u', (Ψ n r u').PosSemidef := fun _ _ _ ↦ by
    rw [Matrix.posSemidef_diagonal_iff]
    intro m; split_ifs <;> rw [RCLike.nonneg_iff] <;> exact ⟨by norm_num, by simp⟩
  have hΨt_psd : ∀ r ∈ C n, ∀ u', (Ψtilde n r u').PosSemidef := fun _ _ _ ↦
    Matrix.PosSemidef.one.smul (by rw [RCLike.nonneg_iff]; exact ⟨by norm_num, by simp⟩)
  have hN_psd : ∀ r ∈ C n, (noiseCov n r).PosSemidef := fun r hr ↦ hΨ_psd r hr 0
  have hL_ge : ∀ r ∈ C n, 2 ≤ L n r / (M n : ℝ) := fun _ _ ↦ by
    have hM_ne : (M n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    dsimp only [L]; field_simp [hM_ne]; rfl
  let κn : Fin 2 → ℝ := fun r ↦ distortionFactor (Γq n) (L n r) (M n)
  have hκ_nn : ∀ r ∈ C n, 0 ≤ κn r := fun r hr ↦
    (compression_distortionFactor_le (Γq := Γq n) (KΓ := 1) (L := L n r) (Lmin := 2)
      (by norm_num) (le_refl 1) (by norm_num) (hL_ge r hr) hM).1
  have hns_nn := nsDE_nonneg (M n) (C n) (u n) (fun r hr ↦ hΨ_psd r hr (u n)) hN_psd
  have hintf_nn : 0 ≤ intfDE (M n) (C n) (Ψ n) (p n) (u n) :=
    intfDE_nonneg (M n) (C n) (u n) hΨ_psd (fun _ ↦ by norm_num)
  have hqn1_nn := qn1DE_nonneg (M n) (C n) (u n) (fun r hr ↦ hΨ_psd r hr (u n)) hκ_nn hN_psd
  have hqn2_nn : 0 ≤ qn2DE (M n) (C n) (Ψ n) (Ψtilde n) κn (p n) (u n) :=
    qn2DE_nonneg (M n) (C n) (u n) (fun r hr ↦ hΨ_psd r hr (u n)) hΨt_psd
      hκ_nn (fun _ ↦ by norm_num)
  have hqn3_nn : 0 ≤ qn3DE (M n) (C n) (Ψ n) κn (p n) (u n) :=
    qn3DE_nonneg (M n) (C n) (u n) hΨ_psd hκ_nn (fun _ ↦ by norm_num)
  have hqn4_nn : 0 ≤ qn4DE (M n) (C n) (Ψ n) κn (p n) (u n) :=
    qn4DE_nonneg (M n) (C n) (u n) (fun r hr ↦ hΨ_psd r hr (u n)) hκ_nn (by norm_num)
  have himpf_lb : 1 / 4 ≤ impfDE (M n) (C n) (Ψ n) (Ψtilde n) (p n) (u n) := by
    rw [impfDE_def]
    have htr_ge : ∀ r u', (((M n : ℝ) / 2) ≤ ((Ψ n r (u n) * Ψtilde n r u').trace).re) := by
      intro r u'
      have hmul : Ψ n r (u n) * Ψtilde n r u' =
          Matrix.diagonal (fun m : Fin (M n) ↦
            if m.1 % 2 = 0 then (1 : ℂ) else (1 / 2 : ℂ)) := by
        ext i j
        simp only [Ψ, Ψtilde, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases hij : i = j <;> simp [hij]
      rw [hmul, Matrix.trace_diagonal, Complex.re_sum]
      have hsum_ge : ∑ _m : Fin (M n), (1 / 2 : ℝ) ≤
          ∑ m : Fin (M n), (if m.1 % 2 = 0 then (1 : ℂ) else (1 / 2 : ℂ)).re := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        split_ifs <;> norm_num
      refine le_trans ?_ hsum_ge
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring_nf; rfl
    have hterm_ge : ∀ u' : Fin (n + 1),
        (1 / 4 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
          (p n u' / ((M n * (C n).card : ℕ) : ℝ) ^ 2) *
            ∑ r ∈ C n, ((Ψ n r (u n) * Ψtilde n r u').trace).re := fun u' ↦ by
      have hC_sum : (M n : ℝ) ≤ ∑ r ∈ C n, ((Ψ n r (u n) * Ψtilde n r u').trace).re := by
        have h2 : ∑ _r ∈ C n, ((M n : ℝ) / 2) ≤
            ∑ r ∈ C n, ((Ψ n r (u n) * Ψtilde n r u').trace).re :=
          Finset.sum_le_sum fun r _ ↦ htr_ge r u'
        rw [Finset.sum_const, hC_card, nsmul_eq_mul] at h2
        linarith
      have hM_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hcalc : (1 / 4 : ℝ) / ((n + 1 : ℕ) : ℝ) =
          (1 / ((M n * (C n).card : ℕ) : ℝ) ^ 2) * (M n : ℝ) := by
        rw [hC_card]; dsimp only [M]; push_cast; field_simp [hM_ne]; ring
      rw [hcalc]
      dsimp only [p]
      exact mul_le_mul_of_nonneg_left hC_sum (by positivity)
    have hsum_u := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n + 1))))
      fun u' _ ↦ hterm_ge u'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_u
    have hM_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have htot : ((n + 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 / 4 := by
      field_simp [hM_ne]
    linarith
  change 1 / 4 ≤ nsDE (M n) (C n) (Ψ n) (noiseCov n) (u n) +
    impfDE (M n) (C n) (Ψ n) (Ψtilde n) (p n) (u n) +
    intfDE (M n) (C n) (Ψ n) (p n) (u n) +
    qn1DE (M n) (C n) (Ψ n) κn (noiseCov n) (u n) +
    qn2DE (M n) (C n) (Ψ n) (Ψtilde n) κn (p n) (u n) +
    qn3DE (M n) (C n) (Ψ n) κn (p n) (u n) +
    qn4DE (M n) (C n) (Ψ n) κn (p n) (u n)
  linarith

/-- Concrete non-vacuity witness jointly satisfying every hypothesis of
`tendsto_ae_and_integral_rateDE_of_fronthaulRate` on `2` APs (`R = Fin 2`), growing antenna count
`M n = n + 1`, growing user count `U n = Fin (n + 1)`, non-scalar PSD channel correlations `Ψ` and
thermal noise covariances `noiseCov`, positive fronthaul rates `L n r = 2 * (n + 1)`, and an
infinite product proper complex Gaussian space. -/
theorem exists_asymptoticDE_witness :
    let M : ℕ → ℕ := fun n ↦ n + 1
    let C : ∀ _n : ℕ, Finset (Fin 2) := fun _ ↦ Finset.univ
    let Ψ : ∀ n, Fin 2 → Fin (n + 1) → Matrix (Fin (M n)) (Fin (M n)) ℂ := fun _ _ _ ↦
      Matrix.diagonal (fun m ↦ if m.1 % 2 = 0 then (2 : ℂ) else 1)
    let Ψtilde : ∀ n, Fin 2 → Fin (n + 1) → Matrix (Fin (M n)) (Fin (M n)) ℂ := fun _ _ _ ↦
      (1 / 2 : ℂ) • 1
    let noiseCov : ∀ n, Fin 2 → Matrix (Fin (M n)) (Fin (M n)) ℂ := fun _ _ ↦
      Matrix.diagonal (fun m ↦ if m.1 % 2 = 0 then (2 : ℂ) else 1)
    let Γq : ℕ → ℝ := fun _ ↦ 1
    let L : ℕ → Fin 2 → ℝ := fun n _ ↦ 2 * (M n : ℝ)
    let p : ∀ n, Fin (n + 1) → ℝ := fun _ _ ↦ 1
    let u : ∀ n, Fin (n + 1) := fun _ ↦ 0
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (z : ∀ n, Fin (n + 1) → Ω → Fin (M n) × ↥(C n) → ℂ),
      (∀ n, iIndepFun (z n) P) ∧
      (∀ n u', HasLaw (z n u') (properComplexGaussianMeasure (0 : Fin (M n) × ↥(C n) → ℂ)
        ((Complex.ofReal ((M n * (C n).card : ℕ) : ℝ)⁻¹) • 1)) P) ∧
      (∀ n, ∀ r ∈ C n, ∀ u',
        (Ψ n r u').PosSemidef ∧ ‖Ψ n r u'‖ ≤ 2) ∧
      (∀ n, ∀ r ∈ C n,
        (noiseCov n r - (1 : ℂ) • 1).PosSemidef ∧ ‖noiseCov n r‖ ≤ 2) ∧
      (∀ n, 1 / 4 ≤ nsDE (M n) (C n) (Ψ n) (noiseCov n) (u n) +
        impfDE (M n) (C n) (Ψ n) (Ψtilde n) (p n) (u n) +
        intfDE (M n) (C n) (Ψ n) (p n) (u n) +
        qn1DE (M n) (C n) (Ψ n) (fun r ↦ distortionFactor (Γq n) (L n r) (M n))
          (noiseCov n) (u n) +
        qn2DE (M n) (C n) (Ψ n) (Ψtilde n) (fun r ↦ distortionFactor (Γq n) (L n r) (M n))
          (p n) (u n) +
        qn3DE (M n) (C n) (Ψ n) (fun r ↦ distortionFactor (Γq n) (L n r) (M n)) (p n) (u n) +
        qn4DE (M n) (C n) (Ψ n) (fun r ↦ distortionFactor (Γq n) (L n r) (M n)) (p n) (u n)) ∧
      (let κ := fun n r ↦ distortionFactor (Γq n) (L n r) (M n)
      let hHat := fun n ω r u' ↦
        mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r
      let w := fun n ω r ↦ hHat n ω r (u n)
      let quantCov := fun n ω r ↦ distortionCov (κ n r) (fun u' ↦ hHat n ω r u')
        (fun u' ↦ Ψtilde n r u') (noiseCov n r) (p n)
      let Rω := fun n ω ↦ achievableRate (siqnr (C n) (w n ω) (hHat n ω) (noiseCov n)
        (quantCov n ω) (Ψtilde n) (p n) (u n))
      let R₀ := fun n ↦ rateDE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (noiseCov n) (p n) (u n)
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ Rω n ω - R₀ n) atTop (𝓝 0)) ∧
      (∀ n, Integrable (Rω n) P) ∧
      Tendsto (fun n ↦ (∫ ω, Rω n ω ∂P) - R₀ n) atTop (𝓝 0)) := by
  intro M C Ψ Ψtilde noiseCov Γq L p u
  let ι : ℕ → Type := fun n ↦ Fin (M n) × ↥(C n)
  let μ : ∀ n, Measure (ι n → ℂ) := fun n ↦
    properComplexGaussianMeasure (0 : ι n → ℂ)
      ((Complex.ofReal ((M n * (C n).card : ℕ) : ℝ)⁻¹) • 1)
  let Ω := ∀ n : ℕ, Fin (n + 1) → (ι n → ℂ)
  let P : Measure Ω := Measure.infinitePi (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ n)
  let z : ∀ n, Fin (n + 1) → Ω → ι n → ℂ := fun n u' ω ↦ ω n u'
  have hM : ∀ n, 0 < M n := fun n ↦ Nat.succ_pos n
  have hC : ∀ n, (C n).Nonempty := fun _ ↦ ⟨0, Finset.mem_univ 0⟩
  have hC_card : ∀ n, (C n).card = 2 := fun _ ↦ by simp [C]
  obtain ⟨hindep, hz⟩ := witness_infinitePi_indep_hasLaw ι (fun n ↦ Fin (n + 1)) μ
  have hΨ_psd : ∀ n, ∀ r ∈ C n, ∀ u', (Ψ n r u').PosSemidef := fun n _ _ _ ↦ by
    rw [Matrix.posSemidef_diagonal_iff]
    intro m; split_ifs <;> rw [RCLike.nonneg_iff] <;> exact ⟨by norm_num, by simp⟩
  have hΨ_op : ∀ n, ∀ r ∈ C n, ∀ u', ‖Ψ n r u'‖ ≤ 2 := fun n _ _ _ ↦ by
    rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
    have hsup : Finset.univ.sup (fun m : Fin (M n) ↦
        ‖if m.1 % 2 = 0 then (2 : ℂ) else 1‖₊) ≤ 2 :=
      Finset.sup_le fun m _ ↦ by split_ifs <;> norm_num
    exact NNReal.coe_le_coe.mpr hsup
  have hΨt_psd : ∀ n, ∀ r ∈ C n, ∀ u', (Ψtilde n r u').PosSemidef := fun n _ _ _ ↦
    Matrix.PosSemidef.one.smul (by rw [RCLike.nonneg_iff]; exact ⟨by norm_num, by simp⟩)
  have hΨt_op : ∀ n, ∀ r ∈ C n, ∀ u', ‖Ψtilde n r u'‖ ≤ 1 / 2 := fun n _ _ _ ↦ by
    dsimp only [Ψtilde]
    rw [show (1 / 2 : ℂ) • (1 : Matrix (Fin (M n)) (Fin (M n)) ℂ) =
        ((1 / 2 : ℝ) : ℂ) • 1 by norm_num, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖(1 : Matrix (Fin (M n)) (Fin (M n)) ℂ)‖ ≤ (1 / 2 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (by norm_num)
      _ = 1 / 2 := mul_one _
  have hN_floor : ∀ n, ∀ r ∈ C n, (noiseCov n r - (1 : ℂ) • 1).PosSemidef := fun n _ _ ↦ by
    have hdiag : noiseCov n 0 - (1 : ℂ) • 1 =
        Matrix.diagonal (fun m : Fin (M n) ↦ if m.1 % 2 = 0 then (1 : ℂ) else 0) := by
      ext i j
      by_cases hij : i = j
      · simp [noiseCov, hij]; split_ifs <;> norm_num
      · simp [noiseCov, hij]
    dsimp only [noiseCov]
    rw [show Matrix.diagonal (fun m : Fin (M n) ↦ if m.1 % 2 = 0 then (2 : ℂ) else 1) -
        (1 : ℂ) • 1 = Matrix.diagonal (fun m : Fin (M n) ↦ if m.1 % 2 = 0 then (1 : ℂ) else 0)
        from hdiag, Matrix.posSemidef_diagonal_iff]
    intro m; split_ifs <;> rw [RCLike.nonneg_iff] <;> exact ⟨by norm_num, by simp⟩
  have hN_op : ∀ n, ∀ r ∈ C n, ‖noiseCov n r‖ ≤ 2 := fun n r hr ↦ hΨ_op n r hr 0
  have hL_ge : ∀ n, ∀ r ∈ C n, 2 ≤ L n r / (M n : ℝ) := fun n _ _ ↦ by
    have hM_ne : (M n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM n).ne'
    dsimp only [L]; field_simp [hM_ne]; rfl
  have hcard : ∀ n, (Fintype.card (Fin (n + 1)) : ℝ) ≤ 1 * ((M n * (C n).card : ℕ) : ℝ) :=
    fun n ↦ by
      rw [Fintype.card_fin, hC_card n, one_mul]
      exact_mod_cast Nat.le_mul_of_pos_right (n + 1) (by decide)
  have hsum : Summable (fun n ↦ (((M n * (C n).card : ℕ) : ℝ) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hshift : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h2
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hshift
    rw [hC_card n, one_div]
    refine inv_anti₀ (by positivity) ?_
    have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp only [M]; push_cast; nlinarith
  have hden_lb : ∀ n, 1 / 4 ≤ nsDE (M n) (C n) (Ψ n) (noiseCov n) (u n) +
      impfDE (M n) (C n) (Ψ n) (Ψtilde n) (p n) (u n) +
      intfDE (M n) (C n) (Ψ n) (p n) (u n) +
      qn1DE (M n) (C n) (Ψ n) (fun r ↦ distortionFactor (Γq n) (L n r) (M n))
        (noiseCov n) (u n) +
      qn2DE (M n) (C n) (Ψ n) (Ψtilde n) (fun r ↦ distortionFactor (Γq n) (L n r) (M n))
        (p n) (u n) +
      qn3DE (M n) (C n) (Ψ n) (fun r ↦ distortionFactor (Γq n) (L n r) (M n)) (p n) (u n) +
      qn4DE (M n) (C n) (Ψ n) (fun r ↦ distortionFactor (Γq n) (L n r) (M n)) (p n) (u n) :=
    witness_de_den_lb
  have hmain := tendsto_ae_and_integral_rateDE_of_fronthaulRate M C Ψ Ψtilde noiseCov Γq L p u z
    (KΨ := 2) (KΨt := 1 / 2) (Kn := 2) (KΓ := 1) (Lmin := 2) (Kp := 1) (ρ := 1)
    (c_den := 1 / 4) (c_noise := 1)
    hM hC (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ le_refl 1) hL_ge hΨ_psd hΨt_psd (by norm_num) hN_floor
    hΨ_op hΨt_op hN_op (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_refl 1) hcard hindep hz hsum
    (by norm_num) hden_lb
  exact ⟨Ω, inferInstance, P, inferInstance, z, hindep, hz,
    fun n r hr u' ↦ ⟨hΨ_psd n r hr u', hΨ_op n r hr u'⟩,
    fun n r hr ↦ ⟨hN_floor n r hr, hN_op n r hr⟩,
    hden_lb, hmain⟩

end FronthaulSpecializationAndWitness

end Papers.arxiv_2610_04776
