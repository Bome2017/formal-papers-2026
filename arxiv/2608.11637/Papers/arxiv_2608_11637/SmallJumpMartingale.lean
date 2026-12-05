module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, Wei Xu, "Uniform Local Asymptotics
   for Lévy Processes with Subexponential Jumps", arXiv:2608.11637,
   https://arxiv.org/abs/2608.11637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11637.SmallJumpMoments

import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Exponential Small-Jump Tail Decay and Short-Time Tightness

Formalizes Lemma 3.1(3)–(4) (`\label{Lemma.302}`) and the short-time two-sided tightness estimate
used at lines 762 and 802 of `Main.Thm` in `arXiv:2608.11637`:
- `lemma_302_part3`: linear-drift exponential tail bound
  $\mathbf{P}(M_t > y) \le C_\eta e^{-c_\eta y}$ for $y \ge \eta t$.
- `eventually_smallJumpLaw_Ioi_div_le`, `lemma_302_part4`: short-time super-exponential tail decay
  $e^{\varepsilon y \log y} \sup_{0 < s \le T} \mathbf{P}(M_s > y) / s \to 0$ as $y \to \infty$.
- `tendsto_smallJumpLaw_abs_ge_shortTime`: uniform short-time tightness
  $\sup_{0 < s \le T} \mathbf{P}(|M_s| \ge u) \to 0$ as $u \to \infty$.

## Main declarations

- `Papers.«arxiv-2608.11637».lemma_302_part3`
- `Papers.«arxiv-2608.11637».eventually_smallJumpLaw_Ioi_div_le`
- `Papers.«arxiv-2608.11637».lemma_302_part4`
- `Papers.«arxiv-2608.11637».tendsto_smallJumpLaw_abs_ge_shortTime`

## Source correspondence

- `26LocalProbSub1001.tex` (`arXiv:2608.11637`), Section 3 (lines 666–675, 762, 802) and
  Section 3.1 (lines 1249–1293).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_11637

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology Asymptotics

/-- **Lemma 3.1(3)** (`\label{Lemma.302}`, L666–669, L1249–1273): linear-drift exponential upper
tail bound for `smallJumpLaw`. -/
theorem lemma_302_part3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
    {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν) :
    ∀ η > 0, ∃ c > 0, ∃ C > 0, ∀ t ≥ 0, ∀ y ≥ η * t,
      (smallJumpLaw σ ν t).real (Ioi y) ≤ C * Real.exp (-c * y) := by
  intro η hη; let θ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hθ_pos : ∀ k : ℕ, 0 < θ k := fun k ↦ by dsimp [θ]; positivity
  have hθ_le1 : ∀ k : ℕ, θ k ≤ 1 :=
    fun k ↦ inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hθ_tend : Tendsto θ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdct : Tendsto (fun k : ℕ ↦
      ∫ y in Iic (1 : ℝ), (Real.exp (θ k * y) - 1 - θ k * y) / θ k ∂ν) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ in Iic (1 : ℝ), (0 : ℝ) ∂ν by simp]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun y ↦ Real.exp 2 * min |y| (y ^ 2))
      (fun k ↦ ((integrableOn_exp_sub_one_sub_Iic hX.integrable_min_abs_sq
        (hθ_pos k).le).div_const (θ k)).aestronglyMeasurable)
      (hX.integrable_min_abs_sq.integrableOn.const_mul (Real.exp 2))
      (fun k ↦ ae_restrict_of_forall_mem measurableSet_Iic fun y (hy : y ≤ 1) ↦ ?_)
      (ae_restrict_of_forall_mem measurableSet_Iic fun y _ ↦ ?_)
    · have hk_pos := hθ_pos k
      rw [Real.norm_of_nonneg
          (div_nonneg (by linarith [Real.add_one_le_exp (θ k * y)]) hk_pos.le),
        div_le_iff₀' hk_pos]
      have hub := exp_sub_one_sub_le_of_le (u := θ k * y) (M := 1) zero_le_one
        (by nlinarith [hθ_le1 k, hk_pos])
      rw [show (1 : ℝ) + 1 = 2 by norm_num] at hub
      refine hub.trans ?_; rw [← mul_assoc, mul_comm (θ k) (Real.exp 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 2).le
      rw [abs_mul, abs_of_pos hk_pos, mul_pow]
      by_cases hy1 : |y| ≤ 1
      · rw [min_eq_sq_of_abs_le hy1]
        exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
          (by simpa [sq] using mul_le_mul_of_nonneg_left (hθ_le1 k) hk_pos.le) (sq_nonneg y))
      · rw [min_eq_abs_of_not_le hy1]; exact min_le_left _ _
    · by_cases hy0 : y = 0
      · subst hy0; simp
      · have hslope : Tendsto (fun u : ℝ ↦ (Real.exp u - 1) / u - 1) (𝓝[≠] 0) (𝓝 0) := by
          have hd' := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)
          rw [Real.exp_zero] at hd'
          simpa [smul_eq_mul, inv_mul_eq_div] using hd'.sub_const (1 : ℝ)
        have harg : Tendsto (fun k : ℕ ↦ θ k * y) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨by simpa using hθ_tend.mul_const y,
            Eventually.of_forall fun k ↦ mul_ne_zero (hθ_pos k).ne' hy0⟩
        have hlim : Tendsto (fun k : ℕ ↦ ((Real.exp (θ k * y) - 1) / (θ k * y) - 1) * y) atTop
            (𝓝 0) := by
          simpa using (hslope.comp harg).mul_const y
        exact hlim.congr fun k ↦ by
          have hk_ne := (hθ_pos k).ne'; field_simp [hk_ne, hy0]
  have hpsi_tend : Tendsto (fun k : ℕ ↦ σ ^ 2 * θ k / 2 +
      ∫ y in Iic (1 : ℝ), (Real.exp (θ k * y) - 1 - θ k * y) / θ k ∂ν) atTop (𝓝 0) := by
    simpa using ((hθ_tend.const_mul (σ ^ 2)).div_const 2).add hdct
  obtain ⟨k₀, hk₀⟩ := (hpsi_tend.eventually (gt_mem_nhds (half_pos hη))).exists
  set c : ℝ := θ k₀ / 2; have hc_pos : 0 < c := half_pos (hθ_pos k₀)
  have hpsi_le : σ ^ 2 * (2 * c) ^ 2 / 2 +
      ∫ y in Iic (1 : ℝ), (Real.exp (2 * c * y) - 1 - 2 * c * y) ∂ν ≤ c * η := by
    rw [show 2 * c = θ k₀ by dsimp [c]; ring]
    have hmul := mul_le_mul_of_nonneg_left hk₀.le (hθ_pos k₀).le
    rw [mul_add, ← integral_const_mul, show
      (∫ y in Iic (1 : ℝ), θ k₀ * ((Real.exp (θ k₀ * y) - 1 - θ k₀ * y) / θ k₀) ∂ν) =
        ∫ y in Iic (1 : ℝ), (Real.exp (θ k₀ * y) - 1 - θ k₀ * y) ∂ν from
      integral_congr_ae (ae_of_all _ fun y ↦ mul_div_cancel₀ _ (hθ_pos k₀).ne')] at hmul
    dsimp [c] at *; linarith
  refine ⟨c, hc_pos, 1, zero_lt_one, fun t ht y hy ↦ ?_⟩; rw [one_mul]
  have hmark_real := markov_real_ofReal_le (S := Ioi y) (Real.exp_pos (2 * c * y))
    (by fun_prop : Measurable fun w : ℝ ↦ Real.exp (2 * c * w)) (fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_mul_smallJumpLaw hX ht (by positivity))
    (fun w (hw : y < w) ↦ Real.exp_le_exp.mpr (by nlinarith))
    ((integral_exp_mul_smallJumpLaw hX ht (lam := 2 * c) (by positivity)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpsi_le ht)))
  calc (smallJumpLaw σ ν t).real (Ioi y)
      = Real.exp (-(2 * c * y)) * (Real.exp (2 * c * y) * (smallJumpLaw σ ν t).real (Ioi y)) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(2 * c * y)) * Real.exp (t * (c * η)) :=
        mul_le_mul_of_nonneg_left hmark_real (Real.exp_pos _).le
    _ = Real.exp (-(2 * c * y) + t * (c * η)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-c * y) := Real.exp_le_exp.mpr (by nlinarith)

private lemma eventually_smallJumpLaw_Ioi_div_le_strong {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} {σ : ℝ} {ν : Measure ℝ}
    (hX : IsCenteredLevyProcess P X σ ν) {T : ℝ} (hT : 0 < T) {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ y in atTop, ∀ s ∈ Ioc (0 : ℝ) T,
      (smallJumpLaw σ ν s).real (Ioi y) / s ≤ Real.exp (-((1 + ε) / 2 * y * Real.log y)) := by
  set η : ℝ := (1 - ε) / 4
  have hη_pos : 0 < η := by dsimp [η]; linarith [hε.2]
  have h1η_pos : 0 < 1 - η := by dsimp [η]; linarith [hε.1]
  set C_psi : ℝ := σ ^ 2 / 2 + Real.exp 1 * (2 * ∫ y in Iic (1 : ℝ), min |y| (y ^ 2) ∂ν)
  have hC_psi_nn : 0 ≤ C_psi := add_nonneg (by positivity)
    (mul_nonneg (Real.exp_pos 1).le (mul_nonneg zero_le_two
      (integral_nonneg fun _ ↦ le_min (abs_nonneg _) (sq_nonneg _))))
  have hcgf_le : ∀ lam ≥ (1 : ℝ),
      σ ^ 2 * lam ^ 2 / 2 + ∫ y in Iic (1 : ℝ), (Real.exp (lam * y) - 1 - lam * y) ∂ν ≤
        C_psi * lam ^ 2 * Real.exp lam := fun lam hlam1 ↦ by
    have hlam0 : 0 ≤ lam := zero_le_one.trans hlam1
    have hint_le : ∫ y in Iic (1 : ℝ), (Real.exp (lam * y) - 1 - lam * y) ∂ν ≤
        Real.exp (lam + 1) * (2 * lam ^ 2) * ∫ y in Iic (1 : ℝ), min |y| (y ^ 2) ∂ν := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (integrableOn_exp_sub_one_sub_Iic hX.integrable_min_abs_sq hlam0)
        (hX.integrable_min_abs_sq.integrableOn.const_mul _) measurableSet_Iic
        fun y (hy : y ≤ 1) ↦ ?_
      refine (exp_sub_one_sub_le_of_le hlam0 (by nlinarith)).trans ?_
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [abs_mul, abs_of_nonneg hlam0, mul_pow]
      by_cases hy1 : |y| ≤ 1
      · rw [min_eq_sq_of_abs_le hy1]
        exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
          (by linarith [sq_nonneg lam]) (sq_nonneg y))
      · rw [min_eq_abs_of_not_le hy1]
        exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg y))
    rw [Real.exp_add] at hint_le; dsimp [C_psi]
    nlinarith [Real.one_le_exp hlam0, sq_nonneg σ, mul_nonneg (sq_nonneg σ) (sq_nonneg lam)]
  set C' : ℝ := C_psi * (16 / η ^ 2) * T ^ (η / 2) + max 0 (Real.log T) + 1
  have hC'_pos : 0 < C' := by positivity
  filter_upwards [eventually_ge_atTop (max 2 (max (T * Real.exp (1 / (1 - η)))
    (Real.exp (C' / η))))] with y hy s hs
  have hy_pos : 0 < y := by linarith [(le_max_left 2 _).trans hy]
  have hs_pos : 0 < s := hs.1
  have hy_div_s : Real.exp (1 / (1 - η)) ≤ y / s := by
    rw [le_div_iff₀ hs_pos]
    calc Real.exp (1 / (1 - η)) * s = s * Real.exp (1 / (1 - η)) := mul_comm _ _
      _ ≤ T * Real.exp (1 / (1 - η)) := mul_le_mul_of_nonneg_right hs.2 (Real.exp_pos _).le
      _ ≤ y := ((le_max_left _ _).trans (le_max_right 2 _)).trans hy
  set lam : ℝ := (1 - η) * Real.log (y / s)
  have hlam_ge1 : 1 ≤ lam := by
    have hlog := Real.log_le_log (Real.exp_pos _) hy_div_s; rw [Real.log_exp] at hlog
    dsimp [lam]; exact (div_le_iff₀' h1η_pos).mp hlog
  have hlam_nn : 0 ≤ lam := zero_le_one.trans hlam_ge1
  have hmark := markov_real_ofReal_le (S := Ioi y) (Real.exp_pos (lam * y))
    (by fun_prop : Measurable fun w : ℝ ↦ Real.exp (lam * w)) (fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_mul_smallJumpLaw hX hs_pos.le hlam_nn)
    (fun w (hw : y < w) ↦ Real.exp_le_exp.mpr (by nlinarith))
    ((integral_exp_mul_smallJumpLaw hX hs_pos.le hlam_nn).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hcgf_le lam hlam_ge1) hs_pos.le)))
  have htail : (smallJumpLaw σ ν s).real (Ioi y) / s ≤
      Real.exp (-Real.log s - lam * y + s * (C_psi * lam ^ 2 * Real.exp lam)) := by
    have h1 : (smallJumpLaw σ ν s).real (Ioi y) ≤
        Real.exp (-lam * y + s * (C_psi * lam ^ 2 * Real.exp lam)) :=
      calc (smallJumpLaw σ ν s).real (Ioi y)
          = Real.exp (-(lam * y)) * (Real.exp (lam * y) * (smallJumpLaw σ ν s).real (Ioi y)) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-(lam * y)) * Real.exp (s * (C_psi * lam ^ 2 * Real.exp lam)) :=
            mul_le_mul_of_nonneg_left hmark (Real.exp_pos _).le
        _ = Real.exp (-lam * y + s * (C_psi * lam ^ 2 * Real.exp lam)) := by
            rw [← Real.exp_add]; congr 1; ring
    rw [div_eq_inv_mul, show s⁻¹ = Real.exp (-Real.log s) by rw [Real.exp_neg, Real.exp_log hs_pos]]
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  refine htail.trans (Real.exp_le_exp.mpr ?_)
  have hlog_pow : Real.log (y / s) ≤ (4 / η) * (y / s) ^ (η / 4) := by
    have h1 := Real.add_one_le_exp (Real.log (y / s) * (η / 4))
    rw [Real.exp_mul, Real.exp_log (div_pos hy_pos hs_pos)] at h1
    calc Real.log (y / s) = (4 / η) * ((η / 4) * Real.log (y / s)) := by field_simp [hη_pos.ne']
      _ ≤ (4 / η) * (y / s) ^ (η / 4) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hlam2_exp : s * (C_psi * lam ^ 2 * Real.exp lam) ≤
      C_psi * (16 / η ^ 2) * T ^ (η / 2) * y := by
    have hlog_pos : 0 < Real.log (y / s) := lt_of_lt_of_le (by positivity : 0 < 1 / (1 - η))
      (by have := Real.log_le_log (Real.exp_pos _) hy_div_s; rwa [Real.log_exp] at this)
    have hlam_ub : lam ≤ (4 / η) * (y / s) ^ (η / 4) :=
      (mul_le_mul_of_nonneg_right (by linarith : 1 - η ≤ 1) hlog_pos.le).trans
        (by rw [one_mul]; exact hlog_pow)
    have hlam_sq : lam ^ 2 ≤ (16 / η ^ 2) * (y / s) ^ (η / 2) :=
      (pow_le_pow_left₀ hlam_nn hlam_ub 2).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast ((y / s) ^ (η / 4)) 2,
          ← Real.rpow_mul (div_nonneg hy_pos.le hs_pos.le)]; ring_nf)
    have hys_prod : s * ((y / s) ^ (η / 2) * (y / s) ^ (1 - η)) ≤ T ^ (η / 2) * y := by
      rw [← Real.rpow_add (div_pos hy_pos hs_pos), show η / 2 + (1 - η) = 1 - η / 2 by ring,
        Real.div_rpow hy_pos.le hs_pos.le, show s * (y ^ (1 - η / 2) / s ^ (1 - η / 2)) =
          s ^ (η / 2) * y ^ (1 - η / 2) by
          rw [mul_div_assoc', div_eq_iff (Real.rpow_pos_of_pos hs_pos _).ne', mul_right_comm,
            ← Real.rpow_add hs_pos, show η / 2 + (1 - η / 2) = 1 by ring, Real.rpow_one]]
      exact mul_le_mul (Real.rpow_le_rpow hs_pos.le hs.2 (by positivity))
        ((Real.rpow_le_rpow_of_exponent_le (by linarith [(le_max_left 2 _).trans hy] : 1 ≤ y)
          (by linarith : 1 - η / 2 ≤ 1)).trans_eq (Real.rpow_one y))
        (Real.rpow_nonneg hy_pos.le _) (Real.rpow_nonneg hT.le _)
    have hexp_lam : Real.exp lam = (y / s) ^ (1 - η) := by
      dsimp [lam]; rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos hy_pos hs_pos)]
    rw [hexp_lam]
    calc s * (C_psi * lam ^ 2 * (y / s) ^ (1 - η))
        = C_psi * (lam ^ 2 * (s * (y / s) ^ (1 - η))) := by ring
      _ ≤ C_psi * ((16 / η ^ 2 * (y / s) ^ (η / 2)) * (s * (y / s) ^ (1 - η))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlam_sq
            (mul_nonneg hs_pos.le (Real.rpow_nonneg (div_nonneg hy_pos.le hs_pos.le) _)))
            hC_psi_nn
      _ = C_psi * (16 / η ^ 2) * (s * ((y / s) ^ (η / 2) * (y / s) ^ (1 - η))) := by ring
      _ ≤ C_psi * (16 / η ^ 2) * (T ^ (η / 2) * y) :=
          mul_le_mul_of_nonneg_left hys_prod (by positivity)
      _ = C_psi * (16 / η ^ 2) * T ^ (η / 2) * y := by ring
  have hlog_split : -Real.log s - lam * y ≤ -(1 - η) * y * Real.log y + max 0 (Real.log T) * y := by
    dsimp only [lam]; rw [Real.log_div hy_pos.ne' hs_pos.ne']
    have h2y : 2 ≤ y := (le_max_left 2 _).trans hy
    have hcoef : 0 ≤ (1 - η) * y - 1 := by
      have : (1 - η) * 2 ≥ 3 / 2 := by dsimp [η]; linarith [hε.1, hε.2]
      nlinarith
    have hlogs : Real.log s ≤ max 0 (Real.log T) :=
      (Real.log_le_log hs_pos hs.2).trans (le_max_right 0 _)
    have hle_y : (1 - η) * y - 1 ≤ y := by nlinarith
    calc -Real.log s - (1 - η) * (Real.log y - Real.log s) * y
        = -(1 - η) * y * Real.log y + ((1 - η) * y - 1) * Real.log s := by ring
      _ ≤ -(1 - η) * y * Real.log y + ((1 - η) * y - 1) * max 0 (Real.log T) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hlogs hcoef) _
      _ ≤ -(1 - η) * y * Real.log y + max 0 (Real.log T) * y := by
          rw [mul_comm (max 0 (Real.log T)) y]
          exact add_le_add_right (mul_le_mul_of_nonneg_right hle_y (le_max_left 0 _)) _
  have hC'_log : C' * y ≤ η * y * Real.log y := by
    have hlog_ge :=
      Real.log_le_log (Real.exp_pos _) (((le_max_right _ _).trans (le_max_right 2 _)).trans hy)
    rw [Real.log_exp, div_le_iff₀' hη_pos] at hlog_ge
    calc C' * y ≤ (η * Real.log y) * y := mul_le_mul_of_nonneg_right hlog_ge hy_pos.le
      _ = η * y * Real.log y := by ring
  have h12η : 1 - 2 * η = (1 + ε) / 2 := by dsimp [η]; ring
  calc -Real.log s - lam * y + s * (C_psi * lam ^ 2 * Real.exp lam)
      ≤ -(1 - η) * y * Real.log y + max 0 (Real.log T) * y +
          C_psi * (16 / η ^ 2) * T ^ (η / 2) * y := add_le_add hlog_split hlam2_exp
    _ ≤ -(1 - η) * y * Real.log y + C' * y := by dsimp only [C']; linarith [hy_pos]
    _ ≤ -(1 - η) * y * Real.log y + η * y * Real.log y := by linarith
    _ = -((1 + ε) / 2 * y * Real.log y) := by rw [← h12η]; ring

/-- Ergonomic eventual form of Lemma 3.1(4) (used at L781 of `Main.Thm`). -/
theorem eventually_smallJumpLaw_Ioi_div_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ y in atTop, ∀ s ∈ Ioc (0 : ℝ) T,
      (smallJumpLaw σ ν s).real (Ioi y) / s ≤ Real.exp (-(ε * y * Real.log y)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_smallJumpLaw_Ioi_div_le_strong hX hT hε] with y hy1 hs s hmem
  exact (hs s hmem).trans (Real.exp_le_exp.mpr
    (by nlinarith [hε.2, mul_nonneg (zero_le_one.trans hy1) (Real.log_nonneg hy1)]))

/-- **Lemma 3.1(4)** (`\label{Lemma.302}`, L671–675, L1275–1293): super-exponential short-time
upper tail decay of `smallJumpLaw`. -/
theorem lemma_302_part4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
    {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν) :
    ∀ T > 0, ∀ ε ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (ε * y * Real.log y)) *
        ⨆ s ∈ Ioc (0 : ℝ) T, ENNReal.ofReal ((smallJumpLaw σ ν s).real (Ioi y) / s))
        atTop (𝓝 0) := by
  intro T hT ε hε
  have hbound : ∀ᶠ y : ℝ in atTop, ENNReal.ofReal (Real.exp (ε * y * Real.log y)) *
      (⨆ s ∈ Ioc (0 : ℝ) T, ENNReal.ofReal ((smallJumpLaw σ ν s).real (Ioi y) / s)) ≤
      ENNReal.ofReal (Real.exp (-((1 - ε) / 2 * y))) := by
    filter_upwards [eventually_ge_atTop (Real.exp 1),
      eventually_smallJumpLaw_Ioi_div_le_strong hX hT hε] with y hy_e hs
    refine (mul_le_mul_of_nonneg_left (iSup₂_le fun s hmem ↦ ENNReal.ofReal_le_ofReal (hs s hmem))
      zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hlog_ge1 : 1 ≤ Real.log y := by
      have := Real.log_le_log (Real.exp_pos 1) hy_e; rwa [Real.log_exp] at this
    have hy_pos : 0 < y := (Real.exp_pos 1).trans_le hy_e
    nlinarith [mul_pos (by linarith [hε.2] : 0 < (1 - ε) / 2) hy_pos]
  have ht0 : Tendsto (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-((1 - ε) / 2 * y)))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by linarith [hε.2] : 0 < (1 - ε) / 2))))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
    (Eventually.of_forall fun _ ↦ zero_le) hbound

/-- **Short-time two-sided tightness of `smallJumpLaw`** (used at L762 & L802 of `Main.Thm`):
for every $T > 0$, $\sup_{s \in (0, T]} \mathbf{P}(|M_s| \ge u) \to 0$ as $u \to \infty$. -/
theorem tendsto_smallJumpLaw_abs_ge_shortTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ : ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν) :
    ∀ T > 0, Tendsto (fun u : ℝ ↦ ⨆ s ∈ Ioc (0 : ℝ) T, smallJumpLaw σ ν s {y | u ≤ |y|})
      atTop (𝓝 0) := by
  intro T hT; set ν_mid := ν.restrict (Ioc (-1) 1); set ν_neg := ν.restrict (Iic (-1))
  let := isFiniteMeasure_restrict_Iic_neg hX.isLevyMeasure zero_lt_one
  have hsq_mid : IntegrableOn (fun y : ℝ ↦ y ^ 2) (Iic 1) ν_mid := by
    rw [IntegrableOn, show ν_mid.restrict (Iic 1) = ν.restrict (Ioc (-1) 1) by
      rw [Measure.restrict_restrict measurableSet_Iic, inter_eq_right.mpr Ioc_subset_Iic_self]]
    exact (hX.integrable_min_abs_sq.integrableOn.mono_set (subset_univ _)).congr_fun
      (fun y hy ↦ min_eq_sq_of_abs_le (abs_le.mpr ⟨hy.1.le, hy.2⟩)) measurableSet_Ioc
  set M₁ : ℝ := T * ∫ y in Iic (-1 : ℝ), |y| ∂ν
  set V₁ : ℝ := T * (σ ^ 2 + ∫ y in Iic (1 : ℝ), y ^ 2 ∂ν_mid)
  have hM₁_nn : 0 ≤ M₁ := mul_nonneg hT.le (integral_nonneg fun _ ↦ abs_nonneg _)
  have hV₁_nn : 0 ≤ V₁ :=
    mul_nonneg hT.le (add_nonneg (sq_nonneg σ) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hbound : ∀ᶠ u : ℝ in atTop,
      (⨆ s ∈ Ioc (0 : ℝ) T, smallJumpLaw σ ν s {y | u ≤ |y|}) ≤
        ENNReal.ofReal (9 * V₁ / u ^ 2 + 3 * M₁ / u) := by
    filter_upwards [eventually_gt_atTop (max 1 (3 * M₁))] with u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hu.le)
    have h3M : 3 * M₁ < u := (le_max_right 1 _).trans_lt hu
    refine iSup₂_le fun s hs ↦ ?_; have hs_nn : 0 ≤ s := hs.1.le
    rw [smallJumpLaw_split_neg hX.sigma_nonneg hX.isLevyMeasure hX.integrable_min_abs_sq le_rfl
      hs_nn]
    set ms : ℝ := -(s * ∫ y, y ∂ν_neg); set ξs := smallJumpLaw σ ν_mid s
    set μJs := compoundPoissonSemigroup ν_neg s.toNNReal
    have hms_abs : |ms| ≤ u / 3 := by
      have hms_eq : ms = s * ∫ y in Iic (-1 : ℝ), |y| ∂ν := by
        dsimp only [ms, ν_neg]
        rw [show -(s * ∫ y in Iic (-1 : ℝ), y ∂ν) = s * ∫ y in Iic (-1 : ℝ), (-y) ∂ν by
          rw [integral_neg]; ring]
        congr 1; exact setIntegral_congr_fun measurableSet_Iic fun y (hy : y ≤ -1) ↦
          (abs_of_neg (by linarith)).symm
      rw [hms_eq, abs_of_nonneg (mul_nonneg hs_nn (integral_nonneg fun _ ↦ abs_nonneg _))]
      have hle_M₁ : s * ∫ y in Iic (-1 : ℝ), |y| ∂ν ≤ M₁ :=
        mul_le_mul_of_nonneg_right hs.2 (integral_nonneg fun _ ↦ abs_nonneg _)
      linarith
    have hm_set : MeasurableSet {y : ℝ | u ≤ |y|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hconv_union : ((Measure.dirac ms ∗ ξs) ∗ μJs) {y | u ≤ |y|} ≤
        ξs {z | u / 3 ≤ |z|} + μJs {w | u / 3 ≤ |w|} := by
      rw [Measure.conv_assoc, Measure.conv, Measure.map_apply measurable_add hm_set,
        Measure.dirac_prod, Measure.map_apply measurable_prodMk_left (measurable_add hm_set),
        Measure.conv,
        Measure.map_apply measurable_add (measurable_prodMk_left (measurable_add hm_set))]
      have hsub : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' (Prod.mk ms ⁻¹'
          ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {y : ℝ | u ≤ |y|})) ⊆
          ({z : ℝ | u / 3 ≤ |z|} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {w : ℝ | u / 3 ≤ |w|}) := by
        intro ⟨z, w⟩ hzw; simp only [mem_preimage, mem_ofPred_eq] at hzw; by_contra hnot
        simp only [mem_union, mem_prod, mem_ofPred_eq, mem_univ, and_true, true_and,
          not_or, not_le] at hnot
        have htri1 := abs_add_le ms (z + w); have htri2 := abs_add_le z w; linarith
      calc (ξs.prod μJs) ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' _)
          ≤ (ξs.prod μJs) (({z | u / 3 ≤ |z|} ×ˢ Set.univ) ∪
              (Set.univ ×ˢ {w | u / 3 ≤ |w|})) := measure_mono hsub
        _ ≤ (ξs.prod μJs) ({z | u / 3 ≤ |z|} ×ˢ Set.univ) +
              (ξs.prod μJs) (Set.univ ×ˢ {w | u / 3 ≤ |w|}) := measure_union_le _ _
        _ = ξs {z | u / 3 ≤ |z|} + μJs {w | u / 3 ≤ |w|} := by
            rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
    obtain ⟨hξ_int, hξ_le⟩ := secondMoment_smallJumpLaw_le hX.sigma_nonneg
      (hX.isLevyMeasure.restrict _) hX.integrable_min_abs_sq.integrableOn hsq_mid hs_nn
    have hξ_markov : ξs {z | u / 3 ≤ |z|} ≤ ENNReal.ofReal (9 * V₁ / u ^ 2) := by
      have hV_s : ∫ z, z ^ 2 ∂ξs ≤ V₁ := hξ_le.trans (mul_le_mul_of_nonneg_right hs.2
        (add_nonneg (sq_nonneg σ) (integral_nonneg fun _ ↦ sq_nonneg _)))
      exact (markov_ofReal_le (S := {z : ℝ | u / 3 ≤ |z|}) (by positivity : 0 < (u / 3) ^ 2)
        (by fun_prop : Measurable fun z : ℝ ↦ z ^ 2) (fun _ ↦ sq_nonneg _) hξ_int
        (fun z (hz : u / 3 ≤ |z|) ↦ by rw [← sq_abs z]; nlinarith) hV_s).trans_eq
        (by rw [show 9 * V₁ / u ^ 2 = V₁ / (u / 3) ^ 2 by field_simp [hu_pos.ne']; ring])
    have hJ_markov : μJs {w | u / 3 ≤ |w|} ≤ ENNReal.ofReal (3 * M₁ / u) := by
      have hlint : ∫⁻ w, ENNReal.ofReal |w| ∂μJs ≤ ENNReal.ofReal (s * ∫ y, |y| ∂ν_neg) := by
        by_cases h0 : ν_neg Set.univ = 0
        · simp [μJs, Measure.measure_univ_eq_zero.mp h0]
        rw [← Real.coe_toNNReal s hs_nn]
        dsimp only [μJs]; rw [compoundPoissonSemigroup_def]
        set q := ProbabilityTheory.cond ν_neg Set.univ
        let : IsProbabilityMeasure q := cond_isProbabilityMeasure h0
        have hq_int : Integrable (fun y : ℝ ↦ |y|) q := by
          dsimp only [q]; unfold ProbabilityTheory.cond; rw [Measure.restrict_univ]
          exact (hX.integrableOn_abs_Iic_neg le_rfl).smul_measure (ENNReal.inv_ne_top.mpr h0)
        set A : ℝ := ∫ y, |y| ∂q; have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ abs_nonneg _
        have hq_lint : ∫⁻ y, ENNReal.ofReal |y| ∂q = ENNReal.ofReal A :=
          (ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
        have hpow : ∀ n : ℕ, ∫⁻ z, ENNReal.ofReal |z| ∂(q.convolutionPower n) ≤
            ENNReal.ofReal ((n : ℝ) * A) := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Measure.lintegral_convolutionPower_succ q n _ (by fun_prop)]
            have hinner : ∀ x : ℝ,
                ∫⁻ y, ENNReal.ofReal |x + y| ∂q ≤ ENNReal.ofReal |x| + ENNReal.ofReal A := fun x ↦
              (lintegral_mono fun y ↦ (ENNReal.ofReal_le_ofReal (abs_add_le x y)).trans_eq
                (ENNReal.ofReal_add (abs_nonneg x) (abs_nonneg y))).trans_eq
                (by rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                  hq_lint])
            calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal |x + y| ∂q ∂(q.convolutionPower n)
                ≤ ∫⁻ x, (ENNReal.ofReal |x| + ENNReal.ofReal A) ∂(q.convolutionPower n) :=
                  lintegral_mono hinner
              _ = (∫⁻ x, ENNReal.ofReal |x| ∂(q.convolutionPower n)) + ENNReal.ofReal A := by
                  rw [lintegral_add_right _ measurable_const, lintegral_const,
                    measure_univ, mul_one]
              _ ≤ ENNReal.ofReal ((n : ℝ) * A) + ENNReal.ofReal A := add_le_add ih le_rfl
              _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * A) := by
                  rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n) hA_nn) hA_nn]
                  push_cast; ring_nf
        rw [TauCeti.Probability.lintegral_compoundPoissonMeasure]
        set r : ℝ≥0 := (ν_neg Set.univ).toNNReal * s.toNNReal
        have h1 := integrable_natCast_rpow_poissonMeasure r (p := 1) zero_le_one
        simp only [Real.rpow_one] at h1
        calc ∫⁻ n, ∫⁻ z, ENNReal.ofReal |z| ∂(q.convolutionPower n) ∂(poissonMeasure r)
            ≤ ∫⁻ n, ENNReal.ofReal ((n : ℝ) * A) ∂(poissonMeasure r) := lintegral_mono hpow
          _ = ENNReal.ofReal ((r : ℝ) * A) := by
              rw [← ofReal_integral_eq_lintegral_ofReal (h1.mul_const A)
                (ae_of_all _ fun n ↦ mul_nonneg (Nat.cast_nonneg n) hA_nn),
                integral_mul_const, integral_natCast_poissonMeasure]
          _ = ENNReal.ofReal ((s.toNNReal : ℝ) * ∫ y, |y| ∂ν_neg) := by
              congr 1
              have hmass : ν_neg.real Set.univ ≠ 0 := by
                rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨h0, measure_ne_top ν_neg _⟩
              have hAq : A = (ν_neg.real Set.univ)⁻¹ * ∫ y, |y| ∂ν_neg := by
                simp [A, q, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
                  ← measureReal_def]
              rw [show (r : ℝ) = ν_neg.real Set.univ * (s.toNNReal : ℝ) by
                simp [r, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal, measureReal_def], hAq]
              field_simp [hmass]
      have hsub_w : {w : ℝ | u / 3 ≤ |w|} ⊆
          {w | ENNReal.ofReal (u / 3) ≤ ENNReal.ofReal |w|} :=
        fun _ hw ↦ ENNReal.ofReal_le_ofReal hw
      have hm := (mul_le_mul_of_nonneg_left (measure_mono hsub_w) zero_le).trans
        ((mul_meas_ge_le_lintegral₀ (by fun_prop : Measurable fun w : ℝ ↦
          ENNReal.ofReal |w|).aemeasurable _).trans hlint)
      have hden_pos : 0 < u / 3 := by positivity
      have hM_s : s * ∫ y, |y| ∂ν_neg ≤ M₁ :=
        mul_le_mul_of_nonneg_right hs.2 (integral_nonneg fun _ ↦ abs_nonneg _)
      have hdiv : μJs {w | u / 3 ≤ |w|} ≤
          ENNReal.ofReal ((s * ∫ y, |y| ∂ν_neg) / (u / 3)) := by
        rw [ENNReal.ofReal_div_of_pos hden_pos]
        exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hden_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
      exact hdiv.trans (ENNReal.ofReal_le_ofReal (by
        rw [show 3 * M₁ / u = M₁ / (u / 3) by field_simp [hu_pos.ne']]
        exact div_le_div_of_nonneg_right hM_s hden_pos.le))
    exact hconv_union.trans ((add_le_add hξ_markov hJ_markov).trans_eq
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm)
  have ht0 : Tendsto (fun u : ℝ ↦ ENNReal.ofReal (9 * V₁ / u ^ 2 + 3 * M₁ / u)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]; refine ENNReal.tendsto_ofReal ?_
    rw [show (0 : ℝ) = 0 + 0 by simp]
    exact (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).add
      (tendsto_const_nhds.div_atTop tendsto_id)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
    (Eventually.of_forall fun _ ↦ zero_le) hbound

end Papers.arxiv_2608_11637
