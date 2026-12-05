module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Öykü Sıla Güner, Yanxiao
   Liu, Deniz Gündüz, "Scalable Differentially Private Data Compression via Diffusion and
   Stochastic Codes", arXiv:2607.03392, https://arxiv.org/abs/2607.03392. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03392.PPRExactness
public import Papers.arxiv_2607_03392.ZetaCode

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.MeanInequalities
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exact PPR Index and Codelength Bounds — Liu et al. (2024) Theorem 4.3 (`arXiv:2607.03392`)

Proves from first principles under standard Lean axioms the uniform fractional moment bound,
Liu et al. (2024) Theorem 4.3 (`E[log₂(K + 1)] ≤ D_KL[P ‖ Q] + log₂(3.56) / min((α - 1)/2, 1)`),
and the exact PPR zeta-code expected codelength bound (`eq:ppr_codelength`, `main.tex:944-947,
1100-1103`).

## Main results

- `exactPPR_rpow_moment_le`: uniform `s`-th moment bound `E[((K+1)/r(M_K))^s] ≤ 3.56` with
  `s = min((α - 1) / 2, 1)`.
- `exactPPR_expected_log_le`: Liu et al. (2024) Theorem 4.3
  `E[log₂(K + 1)] ≤ D_KL[P ‖ Q] + log₂(3.56) / min((α - 1) / 2, 1)` (`main.tex:1100-1103`).
- `exactPPR_expected_codelength_le`: exact PPR expected zeta-code length bound
  `E[|zetaCode (1 + 1 / ℓ) K|] ≤ ℓ + log₂(ℓ + 1) + 2` (`eq:ppr_codelength`, `main.tex:947`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_03392

private lemma measurable_prod_snd' {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α × β → γ} (hf : Measurable f) (a : α) :
    Measurable (fun b : β ↦ f (a, b)) :=
  hf.comp (measurable_const.prodMk measurable_id)

private lemma expNeg_ofReal' {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hx, ENNReal.expNeg_coe,
    ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
  congr 1; ext
  simp [Real.coe_toNNReal _ (Real.exp_pos _).le]

private lemma tsum_poisson_rpow_le {φ : ℝ≥0∞} (hφ : φ ≠ ∞) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ s) *
        ((φ ^ k / (Nat.factorial k : ℝ≥0∞)) * (ENNReal.expNeg φ : ℝ≥0∞)) ≤
      ENNReal.ofReal (φ.toReal ^ s + 1) := by
  set x : ℝ := φ.toReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hφ_eq : φ = ENNReal.ofReal x := (ENNReal.ofReal_toReal hφ).symm
  set a : ℝ := x + 1
  have ha : 0 < a := by simp only [a]; linarith
  have hterm_le (k : ℕ) :
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ s) *
          ((φ ^ k / (Nat.factorial k : ℝ≥0∞)) * (ENNReal.expNeg φ : ℝ≥0∞)) ≤
        ENNReal.ofReal ((s * a ^ (s - 1) * ((k + 1 : ℕ) : ℝ) + (1 - s) * a ^ s) *
          ((x ^ k / (Nat.factorial k : ℝ)) * Real.exp (-x))) := by
    have hfk : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hp_eq : (φ ^ k / (Nat.factorial k : ℝ≥0∞)) * (ENNReal.expNeg φ : ℝ≥0∞) =
        ENNReal.ofReal ((x ^ k / (Nat.factorial k : ℝ)) * Real.exp (-x)) := by
      rw [hφ_eq, expNeg_ofReal' hx, ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_div_of_pos hfk,
        ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hx k) hfk.le)]
    rw [hp_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) s)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (div_nonneg (pow_nonneg hx k) hfk.le) (Real.exp_pos _).le))
    have hyoung := Real.geom_mean_le_arith_mean2_weighted hs0.le (show 0 ≤ 1 - s by linarith)
      (div_nonneg (Nat.cast_nonneg (k + 1)) ha.le) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow (Nat.cast_nonneg _) ha.le] at hyoung
    have hmul := mul_le_mul_of_nonneg_right hyoung (Real.rpow_pos_of_pos ha s).le
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha s).ne'] at hmul
    refine hmul.trans_eq ?_
    have ha_pow : a ^ s / a = a ^ (s - 1) := by
      rw [Real.rpow_sub ha, Real.rpow_one]
    calc
      (s * (((k + 1 : ℕ) : ℝ) / a) + (1 - s)) * a ^ s
        = s * (a ^ s / a) * ((k + 1 : ℕ) : ℝ) + (1 - s) * a ^ s := by ring
      _ = s * a ^ (s - 1) * ((k + 1 : ℕ) : ℝ) + (1 - s) * a ^ s := by rw [ha_pow]
  have hsum_k :
      HasSum (fun k : ℕ ↦ ((k : ℝ) * (x ^ k / (Nat.factorial k : ℝ))) * Real.exp (-x)) x := by
    have hshift :
        HasSum (fun m : ℕ ↦ (x * (x ^ m / (Nat.factorial m : ℝ))) * Real.exp (-x)) x := by
      have h := hasSum_poisson_weight (x := x)
      simpa only [mul_assoc, mul_one] using h.mul_left x
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine hshift.congr_fun fun m ↦ ?_
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hm1]
  have hsum_k1 : HasSum (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) *
      ((x ^ k / (Nat.factorial k : ℝ)) * Real.exp (-x)))) a := by
    have hadd := hsum_k.add (hasSum_poisson_weight (x := x))
    refine hadd.congr_fun fun k ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hsum_rhs : HasSum (fun k : ℕ ↦
      (s * a ^ (s - 1) * ((k + 1 : ℕ) : ℝ) + (1 - s) * a ^ s) *
        ((x ^ k / (Nat.factorial k : ℝ)) * Real.exp (-x))) (a ^ s) := by
    have h1 := hsum_k1.mul_left (s * a ^ (s - 1))
    have h2 := (hasSum_poisson_weight (x := x)).mul_left ((1 - s) * a ^ s)
    have htot := h1.add h2
    have hval : s * a ^ (s - 1) * a + (1 - s) * a ^ s * 1 = a ^ s := by
      have hap : a ^ (s - 1) * a = a ^ s := by
        rw [Real.rpow_sub ha, Real.rpow_one, div_mul_cancel₀ _ ha.ne']
      calc
        s * a ^ (s - 1) * a + (1 - s) * a ^ s * 1
          = s * (a ^ (s - 1) * a) + (1 - s) * a ^ s := by ring
        _ = s * a ^ s + (1 - s) * a ^ s := by rw [hap]
        _ = a ^ s := by ring
    rw [hval] at htot
    refine htot.congr_fun fun k ↦ by ring
  have hsum_bound : ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ s) *
        ((φ ^ k / (Nat.factorial k : ℝ≥0∞)) * (ENNReal.expNeg φ : ℝ≥0∞)) ≤
      ENNReal.ofReal (a ^ s) := by
    calc
      ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ s) *
            ((φ ^ k / (Nat.factorial k : ℝ≥0∞)) * (ENNReal.expNeg φ : ℝ≥0∞))
        ≤ ∑' k : ℕ, ENNReal.ofReal
            ((s * a ^ (s - 1) * ((k + 1 : ℕ) : ℝ) + (1 - s) * a ^ s) *
              ((x ^ k / (Nat.factorial k : ℝ)) * Real.exp (-x))) :=
            tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (a ^ s) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
              refine mul_nonneg (add_nonneg ?_ ?_)
                (mul_nonneg (div_nonneg (pow_nonneg hx k) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
              · exact mul_nonneg (mul_nonneg hs0.le (Real.rpow_nonneg ha.le _)) (Nat.cast_nonneg _)
              · exact mul_nonneg (by linarith) (Real.rpow_nonneg ha.le _))
            hsum_rhs.summable, hsum_rhs.tsum_eq]
  refine hsum_bound.trans (ENNReal.ofReal_le_ofReal ?_)
  rcases hx.eq_or_lt with hx0 | hx_pos
  · simp [a, ← hx0, Real.zero_rpow hs0.ne']
  · have h1 : x / a ≤ x ^ s / a ^ s := by
      have hle : x / a ≤ 1 := (div_le_one ha).mpr (by simp only [a]; linarith)
      have h' := Real.rpow_le_rpow_of_exponent_ge (div_pos hx_pos ha) hle hs1
      rw [Real.rpow_one, Real.div_rpow hx_pos.le ha.le] at h'
      exact h'
    have h2 : 1 / a ≤ 1 / a ^ s := by
      have hle : 1 / a ≤ 1 := (div_le_one ha).mpr (by simp only [a]; linarith)
      have h' := Real.rpow_le_rpow_of_exponent_ge (div_pos one_pos ha) hle hs1
      rw [Real.rpow_one, Real.div_rpow zero_le_one ha.le, Real.one_rpow] at h'
      exact h'
    have hsum1 : x / a + 1 / a = 1 := by
      simp only [a]; field_simp [ha.ne']
    have h3 : (1 : ℝ) ≤ (x ^ s + 1) / a ^ s := by
      rw [add_div]
      linarith
    exact (one_le_div (Real.rpow_pos_of_pos ha s)).mp h3

private lemma lintegral_rpow_one_sub_le_one {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜)
    [IsProbabilityMeasure Q] {r : 𝓜 → ℝ≥0∞} (hr : Measurable r) (hr1 : ∫⁻ m, r m ∂Q = 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫⁻ m, r m ^ (1 - s) ∂Q ≤ 1 := by
  have hpt (m : 𝓜) : r m ^ (1 - s) ≤ ENNReal.ofReal (1 - s) * r m + ENNReal.ofReal s := by
    have h := ENNReal.geom_mean_le_arith_mean2_weighted_ofReal hs0 hs1 (r m) 1
    simpa only [ENNReal.one_rpow, mul_one] using h
  calc
    ∫⁻ m, r m ^ (1 - s) ∂Q
      ≤ ∫⁻ m, (ENNReal.ofReal (1 - s) * r m + ENNReal.ofReal s) ∂Q := lintegral_mono hpt
    _ = ENNReal.ofReal (1 - s) * ∫⁻ m, r m ∂Q + ENNReal.ofReal s * Q Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hr, lintegral_const]
    _ = 1 := by
        rw [hr1, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) hs0]
        simp

/-- **Uniform `s`-th moment bound for exact PPR**: with `s = min ((α - 1) / 2) 1`,
`E[((K + 1) / r(M_K))^s] ≤ 1 + pprGammaConst α ≤ 3.56` under `pprMeasure Q`. -/
theorem exactPPR_rpow_moment_le {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜)
    [IsProbabilityMeasure Q] {α : ℝ} (hα : 1 < α) {r : 𝓜 → ℝ≥0∞} (hr : Measurable r)
    (hr1 : ∫⁻ m, r m ∂Q = 1) :
    let s := min ((α - 1) / 2) 1
    let K := exactPPRIndex α r (fun k (ω : PPRSpace 𝓜) ↦ ω.1 k)
      (fun k ω ↦ ω.2.1 k) (fun k ω ↦ ω.2.2 k)
    ∫⁻ ω, ENNReal.ofReal (((K ω + 1 : ℕ) : ℝ) ^ s) / r (ω.1 (K ω)) ^ s ∂pprMeasure Q ≤
      ENNReal.ofReal (3.56 : ℝ) := by
  intro s K
  have hα0 : 0 < α := by linarith
  have hs0 : 0 < s := lt_min (by linarith) zero_lt_one
  have hs1 : s ≤ 1 := min_le_right _ _
  have hs_half : s ≤ (α - 1) / 2 := min_le_left _ _
  have h1α_pos : 0 < 1 - 1 / α := by rw [sub_pos, div_lt_one hα0]; exact hα
  have h1sα_pos : 0 < 1 - (1 + s) / α := by
    rw [sub_pos, div_lt_one hα0]
    linarith
  have hG_pos : 0 < Real.Gamma (1 - 1 / α) := Real.Gamma_pos_of_pos h1α_pos
  have : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hdecomp :
      ∫⁻ ω, ENNReal.ofReal (((K ω + 1 : ℕ) : ℝ) ^ s) / r (ω.1 (K ω)) ^ s ∂pprMeasure Q =
        ∑' k : ℕ, ∫⁻ ω in exactPPRStrictMinAt α r k,
          (ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ s) / r (ω.1 k) ^ s) ∂pprMeasure Q := by
    have hdisj := pairwise_disjoint_exactPPRStrictMinAt (𝓜 := 𝓜) α r
    have hmeas_s (k : ℕ) := measurableSet_exactPPRStrictMinAt α hr k
    have hunion : (⋃ k : ℕ, exactPPRStrictMinAt α r k) =ᵐ[pprMeasure Q] Set.univ := by
      filter_upwards [ae_exists_strict_min_exactPPR Q hα hr hr1] with ω hω
      simp [hω]
    rw [← setLIntegral_univ, ← setLIntegral_congr hunion, lintegral_iUnion hmeas_s hdisj]
    refine tsum_congr fun k ↦ setLIntegral_congr_fun (hmeas_s k) fun ω hω ↦ ?_
    have hKe : K ω = k := exactPPRIndex_eq_of_strict_min hω
    rw [hKe]
  rw [hdecomp]
  have hterm (k : ℕ) :
      ∫⁻ ω in exactPPRStrictMinAt α r k,
          (ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ s) / r (ω.1 k) ^ s) ∂pprMeasure Q =
        ∫⁻ m, (ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ s) / r m ^ s) *
          (if 0 < r m ∧ r m ≠ ∞ then
            ∫⁻ v, (∫⁻ t in Ioi (0 : ℝ), pprPoissonKernel Q α r k m v t) ∂expMeasure 1
          else 0) ∂Q :=
    lintegral_exactPPR_strictMin_at Q hα hr hr1 k (measurable_const.div (hr.pow_const s))
  simp_rw [hterm]
  let g : ℕ → 𝓜 → ℝ≥0∞ := fun k m ↦
    (ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ s) / r m ^ s) *
      (if 0 < r m ∧ r m ≠ ∞ then
        ∫⁻ v, (∫⁻ t in Ioi (0 : ℝ), pprPoissonKernel Q α r k m v t) ∂expMeasure 1
      else 0)
  have hg_meas (k : ℕ) : Measurable (g k) :=
    (measurable_const.div (hr.pow_const s)).mul (Measurable.ite
      ((measurableSet_lt measurable_const hr).inter
        (measurableSet_eq_fun hr measurable_const).compl)
      (measurable_lintegral_pprPoissonKernel Q α hr k) measurable_const)
  rw [← lintegral_tsum (fun k ↦ (hg_meas k).aemeasurable)]
  have hpt_le : ∀ᵐ m ∂Q,
      (∑' k : ℕ, g k m) ≤ r m ^ (1 - s) + ENNReal.ofReal (pprGammaConst α) * r m := by
    have hr_fin : ∀ᵐ m ∂Q, r m ≠ ∞ :=
      (ae_lt_top hr (by rw [hr1]; exact ENNReal.one_ne_top)).mono fun _ hx ↦ hx.ne
    filter_upwards [hr_fin] with m hrmtop
    rcases eq_or_ne (r m) 0 with hrm0 | hrm0
    · simp [g, hrm0]
    have hrm : 0 < r m ∧ r m ≠ ∞ := ⟨pos_iff_ne_zero.mpr hrm0, hrmtop⟩
    have hrm_pos : 0 < (r m).toReal := ENNReal.toReal_pos hrm0 hrmtop
    simp only [g, ite_eq_left hrm]
    let hterm_k : ℕ → ℝ → ℝ → ℝ≥0∞ := fun k v t ↦
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ s) * pprPoissonKernel Q α r k m v t
    have hpull (k : ℕ) :
        (ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ s) / r m ^ s) *
            (∫⁻ v, (∫⁻ t in Ioi (0 : ℝ), pprPoissonKernel Q α r k m v t) ∂expMeasure 1) =
          (r m ^ s)⁻¹ * ∫⁻ v, (∫⁻ t in Ioi (0 : ℝ), hterm_k k v t) ∂expMeasure 1 := by
      rw [ENNReal.div_eq_inv_mul, mul_assoc]
      congr 1
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun v ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [hpull]
    rw [ENNReal.tsum_mul_left]
    have hterm_meas (k : ℕ) : Measurable (fun vt : ℝ × ℝ ↦ hterm_k k vt.1 vt.2) :=
      measurable_const.mul (measurable_prod_snd' (measurable_pprPoissonKernel Q α hr k) m)
    have hterm_v (k : ℕ) : Measurable (fun v : ℝ ↦ ∫⁻ t in Ioi (0 : ℝ), hterm_k k v t) :=
      Measurable.lintegral_prod_right' (hterm_meas k)
    rw [← lintegral_tsum (fun k ↦ (hterm_v k).aemeasurable)]
    have hv_le : ∀ᵐ v ∂expMeasure 1,
        (∑' k : ℕ, ∫⁻ t in Ioi (0 : ℝ), hterm_k k v t) ≤
          ENNReal.ofReal ((r m).toReal / (Real.Gamma (1 - 1 / α) * v ^ (1 / α))) +
          ENNReal.ofReal (Real.Gamma (1 + s) * (r m).toReal ^ (1 + s) /
            (Real.Gamma (1 - 1 / α) ^ (1 + s) * v ^ ((1 + s) / α))) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with v hv
      rw [← lintegral_tsum (fun k ↦ (measurable_prod_snd' (hterm_meas k) v).aemeasurable)]
      set lam : ℝ := Real.Gamma (1 - 1 / α) * v ^ (1 / α) / (r m).toReal
      have hlam : 0 < lam := by positivity
      have ht_pt : ∀ t ∈ Ioi (0 : ℝ),
          (∑' k : ℕ, hterm_k k v t) ≤
            ENNReal.ofReal (t ^ (0 : ℝ) * Real.exp (-(lam * t))) +
            ENNReal.ofReal (t ^ s * Real.exp (-(lam * t))) := by
        intro t ht
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        set Φ := pprPoissonPhi Q α r m v t
        have hΦ_le : Φ ≤ ENNReal.ofReal t := pprPoissonPhi_le Q α r m v t
        have hΦ_ne_top : Φ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΦ_le
        have hΦ_toReal : Φ.toReal ≤ t := by
          simpa [ENNReal.toReal_ofReal ht0.le] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hΦ_le
        have hexp_eq :
            (ENNReal.expNeg (ENNReal.ofReal
              (Real.Gamma (1 - 1 / α) * v ^ (1 / α) * t / (r m).toReal)) : ℝ≥0∞) =
            ENNReal.ofReal (Real.exp (-(lam * t))) := by
          have harg : Real.Gamma (1 - 1 / α) * v ^ (1 / α) * t / (r m).toReal = lam * t := by
            simp only [lam]; ring
          rw [harg, expNeg_ofReal' (mul_nonneg hlam.le ht0.le)]
        have hsum_rew :
            (∑' k : ℕ, hterm_k k v t) =
              (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ s) *
                ((Φ ^ k / (Nat.factorial k : ℝ≥0∞)) * (ENNReal.expNeg Φ : ℝ≥0∞))) *
                ENNReal.ofReal (Real.exp (-(lam * t))) := by
          simp only [hterm_k, pprPoissonKernel_eq_mul_tail, ← mul_assoc, hexp_eq]
          rw [ENNReal.tsum_mul_right]
        rw [hsum_rew]
        have hsum_le :
            (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ s) *
              ((Φ ^ k / (Nat.factorial k : ℝ≥0∞)) * (ENNReal.expNeg Φ : ℝ≥0∞))) ≤
            ENNReal.ofReal (t ^ s + 1) :=
          (tsum_poisson_rpow_le hΦ_ne_top hs0 hs1).trans (ENNReal.ofReal_le_ofReal (by gcongr))
        calc
          (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ s) *
              ((Φ ^ k / (Nat.factorial k : ℝ≥0∞)) * (ENNReal.expNeg Φ : ℝ≥0∞))) *
              ENNReal.ofReal (Real.exp (-(lam * t)))
            ≤ ENNReal.ofReal (t ^ s + 1) * ENNReal.ofReal (Real.exp (-(lam * t))) := by gcongr
          _ = ENNReal.ofReal (t ^ (0 : ℝ) * Real.exp (-(lam * t))) +
                ENNReal.ofReal (t ^ s * Real.exp (-(lam * t))) := by
              rw [← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity), Real.rpow_zero]
              congr 1; ring
      calc
        ∫⁻ t in Ioi (0 : ℝ), (∑' k : ℕ, hterm_k k v t)
          ≤ ∫⁻ t in Ioi (0 : ℝ),
              (ENNReal.ofReal (t ^ (0 : ℝ) * Real.exp (-(lam * t))) +
                ENNReal.ofReal (t ^ s * Real.exp (-(lam * t)))) :=
            setLIntegral_mono' measurableSet_Ioi ht_pt
        _ = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (0 : ℝ) * Real.exp (-(lam * t)))) +
              (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ s * Real.exp (-(lam * t)))) :=
            lintegral_add_left (by fun_prop) _
        _ = ENNReal.ofReal (Real.Gamma (1 + 0) / lam ^ (1 + (0 : ℝ))) +
              ENNReal.ofReal (Real.Gamma (1 + s) / lam ^ (1 + s)) := by
            rw [lintegral_exp_rpow_Ioi hlam (by norm_num),
              lintegral_exp_rpow_Ioi hlam (by linarith)]
        _ = ENNReal.ofReal ((r m).toReal / (Real.Gamma (1 - 1 / α) * v ^ (1 / α))) +
              ENNReal.ofReal (Real.Gamma (1 + s) * (r m).toReal ^ (1 + s) /
                (Real.Gamma (1 - 1 / α) ^ (1 + s) * v ^ ((1 + s) / α))) := by
            congr 2
            · simp only [add_zero, Real.Gamma_one, Real.rpow_one, lam]
              field_simp [hG_pos.ne', (Real.rpow_pos_of_pos hv (1 / α)).ne', hrm_pos.ne']
            · simp only [lam]
              rw [Real.div_rpow (by positivity) hrm_pos.le,
                Real.mul_rpow hG_pos.le (Real.rpow_nonneg hv.le _),
                ← Real.rpow_mul hv.le, show (1 / α) * (1 + s) = (1 + s) / α by ring]
              have h1 : Real.Gamma (1 - 1 / α) ^ (1 + s) ≠ 0 :=
                (Real.rpow_pos_of_pos hG_pos _).ne'
              have h2 : v ^ ((1 + s) / α) ≠ 0 := (Real.rpow_pos_of_pos hv _).ne'
              have h3 : (r m).toReal ^ (1 + s) ≠ 0 := (Real.rpow_pos_of_pos hrm_pos _).ne'
              field_simp [h1, h2, h3]
    have hv_int_le :
        (∫⁻ v, (∑' k : ℕ, ∫⁻ t in Ioi (0 : ℝ), hterm_k k v t) ∂expMeasure 1) ≤
          r m + ENNReal.ofReal (pprGammaConst α) * r m ^ (1 + s) := by
      calc
        (∫⁻ v, (∑' k : ℕ, ∫⁻ t in Ioi (0 : ℝ), hterm_k k v t) ∂expMeasure 1)
          ≤ ∫⁻ v, (ENNReal.ofReal ((r m).toReal / (Real.Gamma (1 - 1 / α) * v ^ (1 / α))) +
              ENNReal.ofReal (Real.Gamma (1 + s) * (r m).toReal ^ (1 + s) /
                (Real.Gamma (1 - 1 / α) ^ (1 + s) * v ^ ((1 + s) / α)))) ∂expMeasure 1 :=
            lintegral_mono_ae hv_le
        _ = (∫⁻ v, ENNReal.ofReal ((r m).toReal / (Real.Gamma (1 - 1 / α) * v ^ (1 / α)))
              ∂expMeasure 1) +
            (∫⁻ v, ENNReal.ofReal (Real.Gamma (1 + s) * (r m).toReal ^ (1 + s) /
              (Real.Gamma (1 - 1 / α) ^ (1 + s) * v ^ ((1 + s) / α))) ∂expMeasure 1) :=
            lintegral_add_left (by fun_prop) _
        _ = r m + ENNReal.ofReal (pprGammaConst α) * r m ^ (1 + s) := by
            congr 1
            · have hrew : ∀ᵐ v ∂expMeasure 1,
                  ENNReal.ofReal ((r m).toReal / (Real.Gamma (1 - 1 / α) * v ^ (1 / α))) =
                    ENNReal.ofReal ((r m).toReal / Real.Gamma (1 - 1 / α)) *
                      ENNReal.ofReal (v ^ (-1 / α)) := by
                filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with v hv
                rw [← ENNReal.ofReal_mul (div_nonneg hrm_pos.le hG_pos.le)]
                congr 1; rw [neg_div, Real.rpow_neg hv.le]; ring
              rw [lintegral_congr_ae hrew, lintegral_const_mul _ (by fun_prop),
                lintegral_expMeasure_rpow (show -1 < -1 / α by rw [neg_div]; linarith),
                ← ENNReal.ofReal_mul (div_nonneg hrm_pos.le hG_pos.le),
                show 1 + -1 / α = 1 - 1 / α by ring, div_mul_cancel₀ _ hG_pos.ne',
                ENNReal.ofReal_toReal hrmtop]
            · have hrew : ∀ᵐ v ∂expMeasure 1,
                  ENNReal.ofReal (Real.Gamma (1 + s) * (r m).toReal ^ (1 + s) /
                    (Real.Gamma (1 - 1 / α) ^ (1 + s) * v ^ ((1 + s) / α))) =
                  ENNReal.ofReal (Real.Gamma (1 + s) * (r m).toReal ^ (1 + s) /
                    Real.Gamma (1 - 1 / α) ^ (1 + s)) *
                    ENNReal.ofReal (v ^ (-(1 + s) / α)) := by
                filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with v hv
                have hGs : 0 < Real.Gamma (1 + s) := Real.Gamma_pos_of_pos (by linarith)
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1; rw [neg_div, Real.rpow_neg hv.le]; ring
              rw [lintegral_congr_ae hrew, lintegral_const_mul _ (by fun_prop),
                lintegral_expMeasure_rpow (show -1 < -(1 + s) / α by rw [neg_div]; linarith)]
              have hGs : 0 < Real.Gamma (1 + s) := Real.Gamma_pos_of_pos (by linarith)
              have hG1s : 0 < Real.Gamma (1 - (1 + s) / α) := Real.Gamma_pos_of_pos h1sα_pos
              have hCpos : 0 < pprGammaConst α := pprGammaConst_pos hα
              rw [← ENNReal.ofReal_mul (by positivity)]
              conv_rhs =>
                rw [← ENNReal.ofReal_toReal hrmtop, ENNReal.ofReal_rpow_of_pos hrm_pos,
                  ← ENNReal.ofReal_mul hCpos.le]
              congr 1
              have hGmul := pprGammaConst_mul_gamma_rpow hα
              dsimp only at hGmul
              have hG1α : 0 < Real.Gamma (1 - 1 / α) :=
                Real.Gamma_pos_of_pos (by rw [sub_pos, div_lt_one (by linarith)]; exact hα)
              have hGpow_ne : Real.Gamma (1 - 1 / α) ^ (1 + s) ≠ 0 :=
                (Real.rpow_pos_of_pos hG1α _).ne'
              have hC_eq : pprGammaConst α =
                  Real.Gamma (1 + s) * Real.Gamma (1 - (1 + s) / α) /
                    Real.Gamma (1 - 1 / α) ^ (1 + s) :=
                eq_div_of_mul_eq hGpow_ne hGmul
              rw [hC_eq, show 1 + -(1 + s) / α = 1 - (1 + s) / α by ring]
              ring
    have hrm_s_ne0 : r m ^ s ≠ 0 := (ENNReal.rpow_pos hrm.1 hrm.2).ne'
    have hrm_s_netop : r m ^ s ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hs0.le hrm.2
    calc
      (r m ^ s)⁻¹ * (∫⁻ v, (∑' k : ℕ, ∫⁻ t in Ioi (0 : ℝ), hterm_k k v t) ∂expMeasure 1)
        ≤ (r m ^ s)⁻¹ * (r m + ENNReal.ofReal (pprGammaConst α) * r m ^ (1 + s)) :=
          mul_le_mul_right hv_int_le _
      _ = (r m ^ s)⁻¹ * r m + ENNReal.ofReal (pprGammaConst α) * ((r m ^ s)⁻¹ * r m ^ (1 + s)) := by
          ring
      _ = r m ^ (1 - s) + ENNReal.ofReal (pprGammaConst α) * r m := by
          congr 1
          · rw [← ENNReal.ofReal_toReal hrmtop, ENNReal.ofReal_rpow_of_pos hrm_pos,
              ENNReal.ofReal_rpow_of_pos hrm_pos, ← ENNReal.ofReal_inv_of_pos (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Real.rpow_sub hrm_pos, Real.rpow_one]
            ring
          · congr 1
            rw [ENNReal.rpow_add 1 s hrm0 hrmtop, ENNReal.rpow_one, mul_comm (r m),
              ← mul_assoc, ENNReal.inv_mul_cancel hrm_s_ne0 hrm_s_netop, one_mul]
  calc
    ∫⁻ m, ∑' k : ℕ, g k m ∂Q
      ≤ ∫⁻ m, (r m ^ (1 - s) + ENNReal.ofReal (pprGammaConst α) * r m) ∂Q :=
        lintegral_mono_ae hpt_le
    _ = (∫⁻ m, r m ^ (1 - s) ∂Q) + ENNReal.ofReal (pprGammaConst α) * ∫⁻ m, r m ∂Q := by
        rw [lintegral_add_left (hr.pow_const (1 - s)), lintegral_const_mul _ hr]
    _ ≤ 1 + ENNReal.ofReal (pprGammaConst α) * 1 := by
        rw [hr1]
        exact add_le_add_left (lintegral_rpow_one_sub_le_one Q hr hr1 hs0.le hs1) _
    _ = ENNReal.ofReal (1 + pprGammaConst α) := by
        rw [mul_one, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (pprGammaConst_pos hα).le]
    _ ≤ ENNReal.ofReal (3.56 : ℝ) := ENNReal.ofReal_le_ofReal (one_add_pprGammaConst_le hα)

/-- **Liu et al. (2024) Theorem 4.3 — Exact PPR logarithmic index bound**
(`main.tex:944, 1100-1103`): for any valid PPR process `(M, E, V)` with proposal `Q`, any `α > 1`,
and any probability measure `P` with finite KL divergence `klDiv P Q ≠ ∞`, `log₂(K + 1)` is
integrable and satisfies `E[log₂(K + 1)] ≤ D_KL[P ‖ Q] + log₂(3.56) / min((α - 1) / 2, 1)`. -/
theorem exactPPR_expected_log_le {Ω 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {μ : Measure Ω} {P Q : Measure 𝓜} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hkl : InformationTheory.klDiv P Q ≠ ∞) {α : ℝ} (hα : 1 < α)
    {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} (hproc : IsPPRProcess μ Q M E V) :
    let K := exactPPRIndex α (P.rnDeriv Q) M E V
    Integrable (fun ω ↦ Real.logb 2 ((K ω : ℝ) + 1)) μ ∧
      ∫ ω, Real.logb 2 ((K ω : ℝ) + 1) ∂μ ≤ pprLogBound α P Q := by
  intro K
  have : IsProbabilityMeasure μ := hproc.1
  obtain ⟨hPQ, hint_llr⟩ := InformationTheory.klDiv_ne_top_iff.mp hkl
  have hr : Measurable (P.rnDeriv Q) := Measure.measurable_rnDeriv P Q
  have hr1 : ∫⁻ m, P.rnDeriv Q m ∂Q = 1 := by
    rw [Measure.lintegral_rnDeriv hPQ, measure_univ]
  set s : ℝ := min ((α - 1) / 2) 1
  have hs0 : 0 < s := lt_min (by linarith) zero_lt_one
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Φ : Ω → PPRSpace 𝓜 := fun ω ↦ (fun k ↦ M k ω, fun k ↦ E k ω, fun k ↦ V k ω)
  let K₀ : PPRSpace 𝓜 → ℕ :=
    exactPPRIndex α (P.rnDeriv Q) (fun k p ↦ p.1 k) (fun k p ↦ p.2.1 k) (fun k p ↦ p.2.2 k)
  let out : PPRSpace 𝓜 → 𝓜 := fun p ↦ p.1 (K₀ p)
  have hK₀_meas : Measurable K₀ :=
    measurable_exactPPRIndex hr (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
      (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
      (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
  have hout_meas : Measurable out := by
    intro S hS
    have hpre : out ⁻¹' S = ⋃ k : ℕ, (K₀ ⁻¹' {k}) ∩ {p : PPRSpace 𝓜 | p.1 k ∈ S} := by
      ext p; simp only [out, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      (hK₀_meas (measurableSet_singleton k)).inter
        (((measurable_pi_apply k).comp measurable_fst) hS)
  have hΦ_aem : AEMeasurable Φ μ := hproc.2.aemeasurable
  have hK_eq : K = K₀ ∘ Φ := by
    funext ω
    exact exactPPRIndex_comp α (P.rnDeriv Q) (fun k p ↦ p.1 k) (fun k p ↦ p.2.1 k)
      (fun k p ↦ p.2.2 k) Φ ω
  have hMK_eq : (fun ω ↦ M (K ω) ω) = out ∘ Φ := by
    funext ω
    simp only [out, Φ, Function.comp_apply]
    rw [congrFun hK_eq ω]
    rfl
  have hMK_law : μ.map (fun ω ↦ M (K ω) ω) = P := exactPPR_hasLaw hPQ hα hproc
  have hMK_aem : AEMeasurable (fun ω ↦ M (K ω) ω) μ := hMK_eq ▸ hout_meas.comp_aemeasurable hΦ_aem
  have hK_aem : AEMeasurable K μ := hK_eq ▸ hK₀_meas.comp_aemeasurable hΦ_aem
  let Y₀ : PPRSpace 𝓜 → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (((K₀ p + 1 : ℕ) : ℝ) ^ s) / (P.rnDeriv Q (out p)) ^ s
  have hY₀_meas : Measurable Y₀ :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_from_top (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ))).comp hK₀_meas |>.pow_const s)).div
      ((hr.comp hout_meas).pow_const s)
  have hY_lint : ∫⁻ ω, Y₀ (Φ ω) ∂μ ≤ ENNReal.ofReal (3.56 : ℝ) := by
    rw [← lintegral_map' hY₀_meas.aemeasurable hΦ_aem, hproc.2.map_eq]
    exact exactPPR_rpow_moment_le Q hα hr hr1
  have hr_ae_pos : ∀ᵐ m ∂P, 0 < P.rnDeriv Q m ∧ P.rnDeriv Q m ≠ ∞ := by
    have h1 : ∀ᵐ m ∂P, P.rnDeriv Q m ≠ 0 := by
      have h0 : P {m | P.rnDeriv Q m = 0} = 0 := by
        rw [← Measure.setLIntegral_rnDeriv hPQ]
        exact (setLIntegral_eq_zero_iff' (measurableSet_eq_fun hr measurable_const)
          hr.aemeasurable).mpr (ae_of_all _ fun m hm ↦ hm)
      exact compl_mem_ae_iff.mpr h0
    have h2 : ∀ᵐ m ∂P, P.rnDeriv Q m ≠ ∞ :=
      hPQ ((ae_lt_top hr (by rw [hr1]; exact ENNReal.one_ne_top)).mono fun _ hx ↦ hx.ne)
    filter_upwards [h1, h2] with m h1 h2 using ⟨pos_iff_ne_zero.mpr h1, h2⟩
  have hr_MK_ae : ∀ᵐ ω ∂μ, 0 < P.rnDeriv Q (M (K ω) ω) ∧ P.rnDeriv Q (M (K ω) ω) ≠ ∞ := by
    have hmeas_good : MeasurableSet {m : 𝓜 | 0 < P.rnDeriv Q m ∧ P.rnDeriv Q m ≠ ∞} :=
      (measurableSet_lt measurable_const hr).inter
        (measurableSet_eq_fun hr measurable_const).compl
    exact (ae_map_iff hMK_aem hmeas_good).mp (hMK_law.symm ▸ hr_ae_pos)
  let Y_real : Ω → ℝ := fun ω ↦ (Y₀ (Φ ω)).toReal
  have hY_int : Integrable Y_real μ := by
    refine integrable_toReal_of_lintegral_ne_top (hY₀_meas.comp_aemeasurable hΦ_aem) ?_
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hY_lint
  have hY_int_le : ∫ ω, Y_real ω ∂μ ≤ 3.56 := by
    have h1 : ENNReal.ofReal (∫ ω, Y_real ω ∂μ) ≤ ENNReal.ofReal (3.56 : ℝ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hY_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
      refine (lintegral_mono fun ω ↦ ENNReal.ofReal_toReal_le).trans hY_lint
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h1
  have hllr_int : Integrable (fun ω ↦ llr P Q (M (K ω) ω)) μ := by
    have h1 : Integrable (llr P Q) (μ.map (fun ω ↦ M (K ω) ω)) := by
      rwa [hMK_law]
    exact (integrable_map_measure h1.aestronglyMeasurable hMK_aem).mp h1
  have hllr_val : ∫ ω, llr P Q (M (K ω) ω) ∂μ =
      (InformationTheory.klDiv P Q).toReal := by
    have h1 : Integrable (llr P Q) (μ.map (fun ω ↦ M (K ω) ω)) := by
      rwa [hMK_law]
    rw [← integral_map hMK_aem h1.aestronglyMeasurable, hMK_law,
      InformationTheory.toReal_klDiv_of_measure_eq hPQ (by simp)]
  let upper : Ω → ℝ := fun ω ↦
    llr P Q (M (K ω) ω) / Real.log 2 +
      (Real.logb 2 (3.56 : ℝ) + (Y_real ω / 3.56 - 1) / Real.log 2) / s
  have hupper_int : Integrable upper μ :=
    (hllr_int.div_const (Real.log 2)).add
      (((integrable_const _).add (((hY_int.div_const 3.56).sub (integrable_const 1)).div_const
        (Real.log 2))).div_const s)
  have hlogK_le : ∀ᵐ ω ∂μ, Real.logb 2 ((K ω : ℝ) + 1) ≤ upper ω := by
    filter_upwards [hr_MK_ae] with ω ⟨hr0, hrtop⟩
    have hr_pos : 0 < (P.rnDeriv Q (M (K ω) ω)).toReal := ENNReal.toReal_pos hr0.ne' hrtop
    have hk_pos : (0 : ℝ) < (K ω : ℝ) + 1 := by positivity
    have hY_eq : Y_real ω = (((K ω : ℝ) + 1) / (P.rnDeriv Q (M (K ω) ω)).toReal) ^ s := by
      simp only [Y_real, Y₀]
      have hK_pt : K₀ (Φ ω) = K ω := (congrFun hK_eq ω).symm
      have hMK_pt : out (Φ ω) = M (K ω) ω := (congrFun hMK_eq ω).symm
      rw [hK_pt, hMK_pt, Nat.cast_add, Nat.cast_one]
      conv_lhs =>
        rw [← ENNReal.ofReal_toReal hrtop, ENNReal.ofReal_rpow_of_pos hr_pos,
          ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hr_pos s),
          ENNReal.toReal_ofReal (by positivity)]
      rw [Real.div_rpow hk_pos.le hr_pos.le]
    have hY_pos : 0 < Y_real ω := by rw [hY_eq]; positivity
    have hlogY_le : Real.log (Y_real ω) ≤ Real.log 3.56 + (Y_real ω / 3.56 - 1) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hY_pos (by norm_num : (0 : ℝ) < 3.56))
      rw [Real.log_div hY_pos.ne' (by norm_num : (3.56 : ℝ) ≠ 0)] at h1
      linarith
    have hlog_split : Real.log (Y_real ω) =
        s * (Real.log ((K ω : ℝ) + 1) - Real.log (P.rnDeriv Q (M (K ω) ω)).toReal) := by
      rw [hY_eq, Real.log_rpow (div_pos hk_pos hr_pos), Real.log_div hk_pos.ne' hr_pos.ne']
    have hlog_K : Real.log ((K ω : ℝ) + 1) ≤
        Real.log (P.rnDeriv Q (M (K ω) ω)).toReal +
          (Real.log 3.56 + (Y_real ω / 3.56 - 1)) / s := by
      have h1 : s * (Real.log ((K ω : ℝ) + 1) - Real.log (P.rnDeriv Q (M (K ω) ω)).toReal) ≤
          Real.log 3.56 + (Y_real ω / 3.56 - 1) := by linarith
      have h2 := (le_div_iff₀' hs0).mpr h1
      linarith
    have hllr_eq : llr P Q (M (K ω) ω) =
        Real.log (P.rnDeriv Q (M (K ω) ω)).toReal := rfl
    simp only [upper, Real.logb, hllr_eq]
    have hdiv := div_le_div_of_nonneg_right hlog_K hlog2.le
    refine hdiv.trans_eq ?_
    field_simp [hlog2.ne', hs0.ne']
  have hlogK_nn : ∀ ω : Ω, 0 ≤ Real.logb 2 ((K ω : ℝ) + 1) := fun ω ↦
    Real.logb_nonneg one_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) (K ω)])
  have hlogK_int : Integrable (fun ω ↦ Real.logb 2 ((K ω : ℝ) + 1)) μ := by
    refine Integrable.mono' hupper_int ?_ ?_
    · exact ((measurable_from_top (f := fun n : ℕ ↦ Real.logb 2 ((n : ℝ) + 1))).comp_aemeasurable
        hK_aem).aestronglyMeasurable
    · filter_upwards [hlogK_le] with ω hω
      rw [Real.norm_of_nonneg (hlogK_nn ω)]
      exact hω
  refine ⟨hlogK_int, ?_⟩
  have hupper_val : ∫ ω, upper ω ∂μ ≤ pprLogBound α P Q := by
    have h1 : ∫ ω, upper ω ∂μ =
        (∫ ω, llr P Q (M (K ω) ω) ∂μ) / Real.log 2 +
          (Real.logb 2 (3.56 : ℝ) + ((∫ ω, Y_real ω ∂μ) / 3.56 - 1) / Real.log 2) / s := by
      have hint1 : Integrable (fun ω ↦ llr P Q (M (K ω) ω) / Real.log 2) μ :=
        hllr_int.div_const (Real.log 2)
      have hint_sub : Integrable (fun ω ↦ Y_real ω / 3.56 - 1) μ :=
        (hY_int.div_const 3.56).sub (integrable_const 1)
      have hint_div2 : Integrable (fun ω ↦ (Y_real ω / 3.56 - 1) / Real.log 2) μ :=
        hint_sub.div_const (Real.log 2)
      have hint_num : Integrable
          (fun ω ↦ Real.logb 2 (3.56 : ℝ) + (Y_real ω / 3.56 - 1) / Real.log 2) μ :=
        (integrable_const _).add hint_div2
      have hint2 : Integrable
          (fun ω ↦ (Real.logb 2 (3.56 : ℝ) + (Y_real ω / 3.56 - 1) / Real.log 2) / s) μ :=
        hint_num.div_const s
      calc
        ∫ ω, upper ω ∂μ
          = (∫ ω, llr P Q (M (K ω) ω) / Real.log 2 ∂μ) +
              ∫ ω, (Real.logb 2 (3.56 : ℝ) + (Y_real ω / 3.56 - 1) / Real.log 2) / s ∂μ :=
            integral_add hint1 hint2
        _ = (∫ ω, llr P Q (M (K ω) ω) ∂μ) / Real.log 2 +
              (∫ ω, (Real.logb 2 (3.56 : ℝ) + (Y_real ω / 3.56 - 1) / Real.log 2) ∂μ) / s := by
            rw [integral_div, integral_div]
        _ = (∫ ω, llr P Q (M (K ω) ω) ∂μ) / Real.log 2 +
              ((∫ _ : Ω, Real.logb 2 (3.56 : ℝ) ∂μ) +
                ∫ ω, (Y_real ω / 3.56 - 1) / Real.log 2 ∂μ) / s := by
            rw [integral_add (integrable_const _) hint_div2]
        _ = (∫ ω, llr P Q (M (K ω) ω) ∂μ) / Real.log 2 +
              (Real.logb 2 (3.56 : ℝ) + ((∫ ω, Y_real ω ∂μ) / 3.56 - 1) / Real.log 2) / s := by
            rw [integral_const, probReal_univ, one_smul, integral_div,
              integral_sub (hY_int.div_const 3.56) (integrable_const 1), integral_div,
              integral_const, probReal_univ, one_smul]
    rw [h1, hllr_val]
    have hkl_eq : (InformationTheory.klDiv P Q).toReal / Real.log 2 = klDivBits P Q := by
      rw [← klDivBits_mul_log_two, mul_div_cancel_right₀ _ hlog2.ne']
    have hC_eq : Real.logb 2 (3.56 : ℝ) / s = pprLogConst α := by
      rw [← pprLogConst_mul_min hα, mul_div_cancel_right₀ _ hs0.ne']
    have hdiv1 : (∫ ω, Y_real ω ∂μ) / 3.56 ≤ 1 := (div_le_one (by norm_num)).mpr hY_int_le
    have hnonpos : ((∫ ω, Y_real ω ∂μ) / 3.56 - 1) / Real.log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hlog2.le
    have hdiv_le : (Real.logb 2 (3.56 : ℝ) + ((∫ ω, Y_real ω ∂μ) / 3.56 - 1) / Real.log 2) / s ≤
        Real.logb 2 (3.56 : ℝ) / s :=
      div_le_div_of_nonneg_right (by linarith) hs0.le
    linarith [pprLogBound_sub_klDivBits α P Q]
  exact (integral_mono_ae hlogK_int hupper_int hlogK_le).trans hupper_val

/-- **Exact PPR expected zeta-code length bound** (`eq:ppr_codelength`, `main.tex:947`):
for any valid PPR process `(M, E, V)` with proposal `Q`, `α > 1`, and `klDiv P Q ≠ ∞`, encoding
`K` with the prefix-free zeta code `zetaCode (1 + 1 / ℓ)` (`ℓ = pprLogBound α P Q`) yields
`E[|zetaCode (1 + 1 / ℓ) K|] ≤ ℓ + log₂(ℓ + 1) + 2`. -/
theorem exactPPR_expected_codelength_le {Ω 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {μ : Measure Ω} {P Q : Measure 𝓜} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hkl : InformationTheory.klDiv P Q ≠ ∞) {α : ℝ} (hα : 1 < α)
    {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ} (hproc : IsPPRProcess μ Q M E V) :
    let ℓ := pprLogBound α P Q
    let K := exactPPRIndex α (P.rnDeriv Q) M E V
    Integrable (fun ω ↦ ((zetaCode (1 + 1 / ℓ) (K ω)).length : ℝ)) μ ∧
      ∫ ω, ((zetaCode (1 + 1 / ℓ) (K ω)).length : ℝ) ∂μ ≤ ℓ + Real.logb 2 (ℓ + 1) + 2 := by
  intro ℓ K
  have : IsProbabilityMeasure μ := hproc.1
  have hℓ : 0 < ℓ := pprLogBound_pos hα P Q
  obtain ⟨hint, hle⟩ := exactPPR_expected_log_le hkl hα hproc
  have hr : Measurable (P.rnDeriv Q) := Measure.measurable_rnDeriv P Q
  let Φ : Ω → PPRSpace 𝓜 := fun ω ↦ (fun k ↦ M k ω, fun k ↦ E k ω, fun k ↦ V k ω)
  let K₀ : PPRSpace 𝓜 → ℕ :=
    exactPPRIndex α (P.rnDeriv Q) (fun k p ↦ p.1 k) (fun k p ↦ p.2.1 k) (fun k p ↦ p.2.2 k)
  have hK₀_meas : Measurable K₀ :=
    measurable_exactPPRIndex hr (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
      (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
      (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
  have hK_eq : K = K₀ ∘ Φ := by
    funext ω
    exact exactPPRIndex_comp α (P.rnDeriv Q) (fun k p ↦ p.1 k) (fun k p ↦ p.2.1 k)
      (fun k p ↦ p.2.2 k) Φ ω
  have hK_aem : AEMeasurable K μ := hK_eq ▸ hK₀_meas.comp_aemeasurable hproc.2.aemeasurable
  exact expected_length_zetaCode_le hK_aem hℓ hint hle

end Papers.arxiv_2607_03392
