module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Dong, Prakirt Raj Jhunjhunwala, Yash
   Kanoria, "Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search",
   arXiv:2605.23944 (v1), https://arxiv.org/abs/2605.23944v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23944.AsymptoticOpt
public import Papers.arxiv_2605_23944.Concentration
public import Papers.arxiv_2605_23944.TiltedOptimality
import Papers.arxiv_2605_23944.PosteriorUtilityLimit

/-!
# Asymptotic Tilted Limit, Phase Transitions, and Comparison with Posterior Sampling

Formalizes Theorem 8 (`thm:tilt`, Appendix G.2 `app:proof_thm_tilt`) and Section 4.0.1
(`sec:post_tilt_comparision`) of Dong, Jhunjhunwala, and Kanoria, *Right-Sizing Communication and
Recommendation Set Size in AI-Assisted Search* (`arXiv:2605.23944v1`), under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_23944

open Filter MeasureTheory Set
open scoped Topology

/-! ### Part 1: Finite- and High-Dimensional Tilted Objectives -/

/-- Finite-dimensional tilted joint payoff $\mathcal{T}_d(\kappa, n, v)$. -/
def tiltedPayoff (d : ℕ) (lam_s lam_c κ : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  v * (∫ w, w ∂fidelityMeasure d κ) + Real.sqrt (1 - v ^ 2) *
    (∫ w, Real.sqrt (1 - w ^ 2) ∂fidelityMeasure d κ) *
    (∫ xs, orthMax n xs ∂orthTupleMeasure d n) -
    lam_s * Real.log (n : ℝ) - lam_c * expectedCommKL d κ

theorem tiltedPayoff_def : tiltedPayoff = fun d lam_s lam_c κ n v ↦
    v * (∫ w, w ∂fidelityMeasure d κ) + Real.sqrt (1 - v ^ 2) *
      (∫ w, Real.sqrt (1 - w ^ 2) ∂fidelityMeasure d κ) *
      (∫ xs, orthMax n xs ∂orthTupleMeasure d n) -
      lam_s * Real.log (n : ℝ) - lam_c * expectedCommKL d κ := by rfl

@[simp] theorem tiltedPayoff_apply (d : ℕ) (lam_s lam_c κ : ℝ) (n : ℕ) (v : ℝ) :
    tiltedPayoff d lam_s lam_c κ n v = v * (∫ w, w ∂fidelityMeasure d κ) +
      Real.sqrt (1 - v ^ 2) * (∫ w, Real.sqrt (1 - w ^ 2) ∂fidelityMeasure d κ) *
        (∫ xs, orthMax n xs ∂orthTupleMeasure d n) -
      lam_s * Real.log (n : ℝ) - lam_c * expectedCommKL d κ := by rfl

/-- For `3 ≤ d`, `0 ≤ κ`, `1 ≤ n`, and `v ∈ [-1, 1]`, `tiltedPayoff` coincides with the net payoff
under the deterministic-tilt sampling kernel `fun m ↦ tiltedKernel m v ∈ tiltedSamplingClass d`. -/
theorem tiltedPayoff_eq_expectedSamplingUtility {d n : ℕ} (hd : 3 ≤ d) (lam_s lam_c : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hn : 1 ≤ n) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    tiltedPayoff d lam_s lam_c κ n v =
      expectedSamplingUtility d κ (fun m ↦ tiltedKernel m v) n -
        lam_s * Real.log (n : ℝ) - lam_c * expectedCommKL d κ := by
  rw [tiltedPayoff_apply, expectedSamplingUtility_tiltedKernel hd hκ hn hv]

/-- Asymptotic tilted payoff $\mathcal{T}_\infty(\rho, \alpha, v)$ defined as the constrained
supremum over orthogonal alignment $x \in (-1, 1)$ satisfying $I(x) \le \alpha$. -/
def asympTiltedPayoff (c_s c_c ρ α v : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ ρ * v + Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - v ^ 2) * x -
    c_s * α + (1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2)) ''
    {x : ℝ | x ∈ Ioo (-1) 1 ∧ orthRateFun x ≤ α})

theorem asympTiltedPayoff_def : asympTiltedPayoff = fun c_s c_c ρ α v ↦
    sSup ((fun x : ℝ ↦ ρ * v + Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - v ^ 2) * x -
      c_s * α + (1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2)) ''
      {x : ℝ | x ∈ Ioo (-1) 1 ∧ orthRateFun x ≤ α}) := by rfl

theorem asympTiltedPayoff_apply (c_s c_c ρ α v : ℝ) : asympTiltedPayoff c_s c_c ρ α v =
    sSup ((fun x : ℝ ↦ ρ * v + Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - v ^ 2) * x -
      c_s * α + (1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2)) ''
      {x : ℝ | x ∈ Ioo (-1) 1 ∧ orthRateFun x ≤ α}) := by rfl

/-- Closed-form evaluation of $\mathcal{T}_\infty(\rho, \alpha, v)$ for $\alpha \ge 0$. -/
theorem asympTiltedPayoff_eq (c_s c_c ρ : ℝ) {α : ℝ} (hα : 0 ≤ α) (v : ℝ) :
    asympTiltedPayoff c_s c_c ρ α v =
      ρ * v + Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - v ^ 2) *
        Real.sqrt (1 - Real.exp (-2 * α)) -
        c_s * α + (1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2) := by
  let xStar := Real.sqrt (1 - Real.exp (-2 * α))
  let S : Set ℝ := {x : ℝ | x ∈ Ioo (-1) 1 ∧ orthRateFun x ≤ α}
  let g : ℝ → ℝ := fun x ↦ ρ * v + Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - v ^ 2) * x -
    c_s * α + (1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2)
  have hexp_pos := Real.exp_pos (-2 * α)
  have hexp_le : Real.exp (-2 * α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hxStar_sq : xStar ^ 2 = 1 - Real.exp (-2 * α) := Real.sq_sqrt (by linarith)
  have hxStar_mem : xStar ∈ S := ⟨⟨by linarith [Real.sqrt_nonneg (1 - Real.exp (-2 * α))],
    (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq Real.sqrt_one⟩, by
    rw [orthRateFun_apply, show 1 - xStar ^ 2 = Real.exp (-2 * α) by linarith, Real.log_exp]
    linarith⟩
  have hcoeff_nn : 0 ≤ Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - v ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hub : ∀ y ∈ g '' S, y ≤ g xStar := by
    rintro _ ⟨x, hx, rfl⟩
    have hexp_x : Real.exp (-2 * α) ≤ 1 - x ^ 2 := by
      have hlog : -2 * α ≤ Real.log (1 - x ^ 2) := by
        have := hx.2; rw [orthRateFun_apply] at this; linarith
      simpa only [Real.exp_log (by nlinarith [hx.1.1, hx.1.2] : 0 < 1 - x ^ 2)] using
        Real.exp_le_exp.mpr hlog
    have hx_le : x ≤ xStar := (le_abs_self x).trans <| by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have := mul_le_mul_of_nonneg_left hx_le hcoeff_nn; dsimp only [g]; linarith
  rw [asympTiltedPayoff_apply]
  exact le_antisymm (csSup_le ⟨g xStar, xStar, hxStar_mem, rfl⟩ hub)
    (le_csSup ⟨g xStar, hub⟩ ⟨xStar, hxStar_mem, rfl⟩)

/-! ### Part 2: Convergence of Finite-Dimensional Tilted Payoff (Theorem 8) -/

private lemma ae_mem_Ioo_fidelity {d : ℕ} (κ : ℝ) :
    ∀ᵐ w ∂fidelityMeasure d κ, w ∈ Ioo (-1 : ℝ) 1 := by
  rw [ae_iff, fidelityMeasure_def, show {w : ℝ | w ∉ Ioo (-1 : ℝ) 1} = (Ioo (-1) 1)ᶜ from rfl,
    withDensity_apply _ measurableSet_Ioo.compl, setLIntegral_congr_fun measurableSet_Ioo.compl
      (fun w hw ↦ by rw [fidelityPDF_of_notMem_Ioo hw, ENNReal.ofReal_zero]), lintegral_zero]

private lemma integrable_fidelity {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) {g : ℝ → ℝ}
    (hg : Continuous g) : Integrable g (fidelityMeasure d κ) := by
  have := isProbabilityMeasure_fidelityMeasure hd hκ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Ioo_fidelity κ] with w hw using hC w (Ioo_subset_Icc_self hw)

private lemma tendsto_of_abs_sub_le {f B : ℕ → ℝ} {L : ℝ}
    (hb : ∀ᶠ d : ℕ in atTop, |f d - L| ≤ B d) (hlim : Tendsto B atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero, zero_add] using hlim.neg.add_const L)
    (by simpa only [zero_add] using hlim.add_const L)
    (hb.mono fun _ h ↦ by linarith [(abs_le.mp h).1])
    (hb.mono fun _ h ↦ by linarith [(abs_le.mp h).2])

private lemma tendsto_inv_sqrt_real_sub (c : ℝ) (hc : 0 < c) (k : ℝ) :
    Tendsto (fun d : ℕ ↦ 1 / Real.sqrt (((d : ℝ) - k) * c)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ((tendsto_atTop.mpr fun b ↦
    ((Filter.tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) (b + k)).mono fun _ h ↦
      by linarith)).atTop_mul_const hc))

private lemma tendsto_fidelity_integral_of_lip {ρ : ℝ} (L C : ℝ) (hρ : ρ ∈ Ico 0 1) (hC : 0 ≤ C)
    {g : ℝ → ℝ} (hg : Continuous g) (hpt : ∀ w ∈ Ioo (-1 : ℝ) 1, |g w - L| ≤ C * |w - ρ|) :
    Tendsto (fun d : ℕ ↦ ∫ w, g w ∂fidelityMeasure d (kappaOfRho d ρ)) atTop (𝓝 L) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hB : Tendsto (fun d : ℕ ↦ C * wDevConst / Real.sqrt (((d : ℝ) - 3) * (1 - ρ ^ 2)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_inv_sqrt_real_sub (1 - ρ ^ 2) h1ρ 3).const_mul (C * wDevConst)).congr
        (fun d ↦ by ring)
  refine tendsto_of_abs_sub_le
    (B := fun d ↦ C * wDevConst / Real.sqrt (((d : ℝ) - 3) * (1 - ρ ^ 2)))
    (eventually_atTop.mpr ⟨4, fun d hd ↦ ?_⟩) hB
  have hκ := kappaOfRho_nonneg (by omega : 3 ≤ d) hρ
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) hκ
  let μ := fidelityMeasure d (kappaOfRho d ρ)
  have h1 := integrable_fidelity (by omega : 2 ≤ d) hκ hg
  have h2 := integrable_fidelity (by omega : 2 ≤ d) hκ (by fun_prop : Continuous fun w ↦ |w - ρ|)
  rw [show (∫ w, g w ∂μ) - L = ∫ w, (g w - L) ∂μ by
    rw [integral_sub h1 (integrable_const L), integral_const, probReal_univ, one_smul]]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (h1.sub
    (integrable_const L)).abs (h2.const_mul C) ?_).trans ?_)
  · filter_upwards [ae_mem_Ioo_fidelity (kappaOfRho d ρ)] with w hw using hpt w hw
  · rw [integral_const_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (fidelity_abs_sub_rho_le hd hρ) hC

private lemma tendsto_fidelity_sqrt_one_sub_sq {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    Tendsto (fun d : ℕ ↦ ∫ w, Real.sqrt (1 - w ^ 2) ∂fidelityMeasure d (kappaOfRho d ρ))
      atTop (𝓝 (Real.sqrt (1 - ρ ^ 2))) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  let b := Real.sqrt (1 - ρ ^ 2); have hb : 0 < b := Real.sqrt_pos.mpr h1ρ
  refine tendsto_fidelity_integral_of_lip b (2 / b) hρ (by positivity) (by fun_prop) fun w hw ↦ ?_
  let a := Real.sqrt (1 - w ^ 2)
  have hsq : a ^ 2 - b ^ 2 = -(w - ρ) * (w + ρ) := by
    dsimp [a, b]; rw [Real.sq_sqrt (by nlinarith [hw.1, hw.2]), Real.sq_sqrt h1ρ.le]; ring
  have hmul : |a - b| * b ≤ 2 * |w - ρ| := calc
    |a - b| * b ≤ |a - b| * (a + b) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (1 - w ^ 2)]) (abs_nonneg _)
    _ = |w - ρ| * |w + ρ| := by
        rw [← abs_of_nonneg (by linarith [Real.sqrt_nonneg (1 - w ^ 2)] : 0 ≤ a + b), ← abs_mul,
          show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring, hsq, abs_mul, abs_neg]
    _ ≤ 2 * |w - ρ| := (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hw.1, hρ.1], by linarith [hw.2, hρ.2]⟩)
        (abs_nonneg _)).trans_eq (mul_comm _ _)
  exact ((le_div_iff₀ hb).mpr hmul).trans_eq (by ring)

private lemma tendsto_log_floor_exp_div {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun d : ℕ ↦ Real.log (⌊Real.exp ((d : ℝ) * α)⌋₊ : ℝ) / (d : ℝ)) atTop (𝓝 α) := by
  have hbound : ∀ᶠ d : ℕ in atTop, α - Real.log 2 / (d : ℝ) ≤
      Real.log (⌊Real.exp ((d : ℝ) * α)⌋₊ : ℝ) / (d : ℝ) ∧
      Real.log (⌊Real.exp ((d : ℝ) * α)⌋₊ : ℝ) / (d : ℝ) ≤ α :=
    eventually_atTop.mpr ⟨1, fun d hd ↦ by
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have hn_ge1 : (1 : ℝ) ≤ (⌊Real.exp ((d : ℝ) * α)⌋₊ : ℝ) := by
        exact_mod_cast Nat.floor_pos.mpr (Real.one_le_exp (mul_nonneg hd_pos.le hα))
      have hexp_lt : Real.exp ((d : ℝ) * α) ≤ 2 * (⌊Real.exp ((d : ℝ) * α)⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (Real.exp ((d : ℝ) * α))]
      have hlo := Real.log_le_log (Real.exp_pos _) hexp_lt
      rw [Real.log_exp, Real.log_mul two_ne_zero (by linarith)] at hlo
      have hhi : Real.log (⌊Real.exp ((d : ℝ) * α)⌋₊ : ℝ) ≤ (d : ℝ) * α := by
        simpa only [Real.log_exp] using
          Real.log_le_log (by linarith) (Nat.floor_le (Real.exp_pos _).le)
      exact ⟨(le_div_iff₀ hd_pos).mpr (by rw [sub_mul, div_mul_cancel₀ _ hd_pos.ne']; linarith),
        (div_le_iff₀ hd_pos).mpr (by linarith)⟩⟩
  have hlo_lim : Tendsto (fun d : ℕ ↦ α - Real.log 2 / (d : ℝ)) atTop (𝓝 α) := by
    have h0 : Tendsto (fun d : ℕ ↦ Real.log 2 / (d : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

private lemma tendsto_expectedCommKL_div {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    Tendsto (fun d : ℕ ↦ expectedCommKL d (kappaOfRho d ρ) / (d : ℝ)) atTop
      (𝓝 (-(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2))) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  let L := Real.log (1 / (1 - ρ ^ 2))
  rw [show -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) = (1 / 2 : ℝ) * L by
    dsimp [L]; rw [Real.log_div one_ne_zero h1ρ.ne', Real.log_one, zero_sub]; ring]
  have hB1 : Tendsto (fun d : ℕ ↦ klApproxConst / Real.sqrt ((d : ℝ) * (1 - ρ ^ 2) ^ 3))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_inv_sqrt_real_sub ((1 - ρ ^ 2) ^ 3) (pow_pos h1ρ 3) 0).const_mul
        klApproxConst).congr (fun d ↦ by simp only [sub_zero, mul_one_div])
  have hB2 : Tendsto (fun d : ℕ ↦ |L| / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hB : Tendsto (fun d : ℕ ↦ klApproxConst / Real.sqrt ((d : ℝ) * (1 - ρ ^ 2) ^ 3) +
      |L| / (d : ℝ)) atTop (𝓝 0) := by simpa only [add_zero] using hB1.add hB2
  refine tendsto_of_abs_sub_le
    (B := fun d ↦ klApproxConst / Real.sqrt ((d : ℝ) * (1 - ρ ^ 2) ^ 3) + |L| / (d : ℝ))
    (eventually_atTop.mpr ⟨4, fun d hd ↦ ?_⟩) hB
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hrhs : klApproxConst * Real.sqrt ((d : ℝ) / (1 - ρ ^ 2) ^ 3) / (d : ℝ) =
      klApproxConst / Real.sqrt ((d : ℝ) * (1 - ρ ^ 2) ^ 3) := by
    rw [Real.sqrt_div hd_pos.le, Real.sqrt_mul hd_pos.le]
    field_simp [hd_pos.ne', (Real.sqrt_pos.mpr hd_pos).ne',
      (Real.sqrt_pos.mpr (pow_pos h1ρ 3)).ne']
    rw [Real.sq_sqrt hd_pos.le]
  have h1 : |(expectedCommKL d (kappaOfRho d ρ) - ((d : ℝ) - 2) / 2 * L) / (d : ℝ)| ≤
      klApproxConst / Real.sqrt ((d : ℝ) * (1 - ρ ^ 2) ^ 3) := by
    rw [abs_div, abs_of_pos hd_pos, ← hrhs]
    exact div_le_div_of_nonneg_right (expectedCommKL_approx hd hρ) hd_pos.le
  rw [show expectedCommKL d (kappaOfRho d ρ) / (d : ℝ) - (1 / 2 : ℝ) * L =
    (expectedCommKL d (kappaOfRho d ρ) - ((d : ℝ) - 2) / 2 * L) / (d : ℝ) - L / (d : ℝ) by
      field_simp [hd_pos.ne']; ring,
    show |L| / (d : ℝ) = |L / (d : ℝ)| by rw [abs_div, abs_of_pos hd_pos]]
  exact (abs_sub _ _).trans (add_le_add h1 le_rfl)

/-- General high-dimensional convergence of $\mathcal{T}_d(\kappa_d, n_d, v)$ to
$\mathcal{T}_\infty(\rho, \alpha, v)$ for cost sequences satisfying
$d \lambda_{s, d} \to c_s$ and $d \lambda_{c, d} \to c_c$. -/
theorem tendsto_tiltedPayoff_of_scaling (c_s c_c : ℝ) {lam_s lam_c : ℕ → ℝ}
    (hs : Tendsto (fun d : ℕ ↦ (d : ℝ) * lam_s d) atTop (𝓝 c_s))
    (hc : Tendsto (fun d : ℕ ↦ (d : ℝ) * lam_c d) atTop (𝓝 c_c))
    {ρ α : ℝ} (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) (v : ℝ) :
    Tendsto (fun d : ℕ ↦ tiltedPayoff d (lam_s d) (lam_c d)
      (kappaOfRho d ρ) ⌊Real.exp ((d : ℝ) * α)⌋₊ v)
      atTop (𝓝 (asympTiltedPayoff c_s c_c ρ α v)) := by
  rw [asympTiltedPayoff_eq c_s c_c ρ hα v]
  have h1 : Tendsto (fun d : ℕ ↦ v * ∫ w, w ∂fidelityMeasure d (kappaOfRho d ρ))
      atTop (𝓝 (ρ * v)) := by
    simpa only [mul_comm v ρ] using (tendsto_fidelity_integral_of_lip ρ 1 hρ zero_le_one
      continuous_id' fun w _ ↦ by rw [one_mul]).const_mul v
  have h2 : Tendsto (fun d : ℕ ↦ Real.sqrt (1 - v ^ 2) *
      (∫ w, Real.sqrt (1 - w ^ 2) ∂fidelityMeasure d (kappaOfRho d ρ)) *
      (∫ xs, orthMax ⌊Real.exp ((d : ℝ) * α)⌋₊ xs ∂orthTupleMeasure d ⌊Real.exp ((d : ℝ) * α)⌋₊))
      atTop (𝓝 (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - v ^ 2) *
        Real.sqrt (1 - Real.exp (-2 * α)))) := by
    have hp := ((tendsto_fidelity_sqrt_one_sub_sq hρ).const_mul (Real.sqrt (1 - v ^ 2))).mul
      (tendsto_integral_orthMax hα)
    rwa [mul_comm (Real.sqrt (1 - v ^ 2)) (Real.sqrt (1 - ρ ^ 2))] at hp
  have hcancel (f g : ℕ → ℝ) :
      (fun d : ℕ ↦ ((d : ℝ) * f d) * (g d / (d : ℝ))) =ᶠ[atTop] fun d ↦ f d * g d :=
    eventually_atTop.mpr ⟨1, fun d hd ↦ by
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hd_ne]⟩
  have h3 := (hs.mul (tendsto_log_floor_exp_div hα)).congr' (hcancel lam_s _)
  have h4 := (hc.mul (tendsto_expectedCommKL_div hρ)).congr' (hcancel lam_c _)
  rw [show c_c * (-(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2)) =
    -((1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2)) by ring] at h4
  simpa only [tiltedPayoff_apply, sub_neg_eq_add] using ((h1.add h2).sub h3).sub h4

/-- Convergence of $\mathcal{T}_d(\kappa_d, n_d, v)$ to $\mathcal{T}_\infty(\rho, \alpha, v)$
under exact $1 / d$ cost scaling (`lam_s d = c_s / d`, `lam_c d = c_c / d`). -/
theorem tendsto_tiltedPayoff (c_s c_c : ℝ) {ρ α : ℝ}
    (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) (v : ℝ) :
    Tendsto (fun d : ℕ ↦ tiltedPayoff d (c_s / (d : ℝ)) (c_c / (d : ℝ))
      (kappaOfRho d ρ) ⌊Real.exp ((d : ℝ) * α)⌋₊ v)
      atTop (𝓝 (asympTiltedPayoff c_s c_c ρ α v)) :=
  let hdiv (c : ℝ) : Tendsto (fun d : ℕ ↦ (d : ℝ) * (c / (d : ℝ))) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun d hd ↦ by
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hd_ne]⟩)
  tendsto_tiltedPayoff_of_scaling c_s c_c (hdiv c_s) (hdiv c_c) hρ hα v

/-! ### Part 3: Optimal Tilt Parameter (Theorem 8(1)) -/

/-- Optimal tilt parameter $v^*(\rho, \alpha) = \rho / \sqrt{1 - (1 - \rho^2) e^{-2\alpha}}$. -/
def optTilt (ρ α : ℝ) : ℝ := ρ / Real.sqrt (1 - (1 - ρ ^ 2) * Real.exp (-2 * α))

theorem optTilt_def :
    optTilt = fun ρ α ↦ ρ / Real.sqrt (1 - (1 - ρ ^ 2) * Real.exp (-2 * α)) := by rfl

@[simp] theorem optTilt_apply (ρ α : ℝ) :
    optTilt ρ α = ρ / Real.sqrt (1 - (1 - ρ ^ 2) * Real.exp (-2 * α)) := by rfl

/-- Asymptotic tilted payoff evaluated at the optimal tilt $v^*(\rho, \alpha)$. -/
def asympTiltedMaxPayoff (c_s c_c ρ α : ℝ) : ℝ :=
  Real.sqrt (1 - (1 - ρ ^ 2) * Real.exp (-2 * α)) - c_s * α +
    (1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2)

theorem asympTiltedMaxPayoff_def : asympTiltedMaxPayoff = fun c_s c_c ρ α ↦
    Real.sqrt (1 - (1 - ρ ^ 2) * Real.exp (-2 * α)) - c_s * α +
      (1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2) := by rfl

@[simp] theorem asympTiltedMaxPayoff_apply (c_s c_c ρ α : ℝ) :
    asympTiltedMaxPayoff c_s c_c ρ α = Real.sqrt (1 - (1 - ρ ^ 2) * Real.exp (-2 * α)) -
      c_s * α + (1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2) := by rfl

theorem optTilt_zero_left (α : ℝ) : optTilt 0 α = 0 := by rw [optTilt_apply, zero_div]

theorem optTilt_pos_zero {ρ : ℝ} (hρ : 0 < ρ) : optTilt ρ 0 = 1 := by
  rw [optTilt_apply, mul_zero, Real.exp_zero, mul_one,
    show 1 - (1 - ρ ^ 2) = ρ ^ 2 by ring, Real.sqrt_sq hρ.le, div_self hρ.ne']

private lemma tiltDenom_sq {ρ α : ℝ} (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) :
    ρ ^ 2 + (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - Real.exp (-2 * α))) ^ 2 =
      1 - (1 - ρ ^ 2) * Real.exp (-2 * α) := by
  have hexp : 0 ≤ 1 - Real.exp (-2 * α) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * α ≤ 0)]
  rw [mul_pow, Real.sq_sqrt (by nlinarith [hρ.1, hρ.2]), Real.sq_sqrt hexp]; ring

private lemma tiltDenom_nonneg {ρ α : ℝ} (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) :
    0 ≤ 1 - (1 - ρ ^ 2) * Real.exp (-2 * α) := by rw [← tiltDenom_sq hρ hα]; positivity

private lemma tiltDenom_pos {ρ α : ℝ} (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) (hpos : 0 < ρ ∨ 0 < α) :
    0 < 1 - (1 - ρ ^ 2) * Real.exp (-2 * α) := by
  rw [← tiltDenom_sq hρ hα]
  rcases hpos with hρ0 | hα0
  · positivity
  · have hexp : Real.exp (-2 * α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hB : 0 < Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - Real.exp (-2 * α)) :=
      mul_pos (Real.sqrt_pos.mpr (by nlinarith [hρ.1, hρ.2])) (Real.sqrt_pos.mpr (by linarith))
    positivity

/-- For $\rho \in [0, 1)$ and $\alpha \ge 0$, `optTilt ρ α` lies in $[-1, 1]$. -/
theorem optTilt_mem_Icc {ρ α : ℝ} (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) :
    optTilt ρ α ∈ Icc (-1) 1 := by
  rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
  · rw [optTilt_zero_left]; exact ⟨by norm_num, by norm_num⟩
  · have hD_pos := Real.sqrt_pos.mpr (tiltDenom_pos hρ hα (Or.inl hρ_pos))
    have hρ_le : ρ ≤ Real.sqrt (1 - (1 - ρ ^ 2) * Real.exp (-2 * α)) :=
      Real.le_sqrt_of_sq_le (by
        rw [← tiltDenom_sq hρ hα]
        linarith [sq_nonneg (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - Real.exp (-2 * α)))])
    rw [optTilt_apply]
    exact ⟨by linarith [div_nonneg hρ_pos.le hD_pos.le], (div_le_one hD_pos).mpr hρ_le⟩

/-- Substituting $v = v^*(\rho, \alpha)$ into $\mathcal{T}_\infty(\rho, \alpha, v)$ yields
`asympTiltedMaxPayoff`. -/
theorem asympTiltedPayoff_optTilt (c_s c_c : ℝ) {ρ α : ℝ} (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) :
    asympTiltedPayoff c_s c_c ρ α (optTilt ρ α) = asympTiltedMaxPayoff c_s c_c ρ α := by
  rw [asympTiltedPayoff_eq c_s c_c ρ hα (optTilt ρ α), asympTiltedMaxPayoff_apply]
  by_cases hpos : 0 < ρ ∨ 0 < α
  · let A := ρ; let B := Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - Real.exp (-2 * α))
    let D := Real.sqrt (1 - (1 - ρ ^ 2) * Real.exp (-2 * α))
    have hD_pos : 0 < D := Real.sqrt_pos.mpr (tiltDenom_pos hρ hα hpos)
    have hD_sq : D ^ 2 = A ^ 2 + B ^ 2 :=
      (Real.sq_sqrt (tiltDenom_nonneg hρ hα)).trans (tiltDenom_sq hρ hα).symm
    have hsqrt_v : Real.sqrt (1 - (A / D) ^ 2) = B / D :=
      (show 1 - (A / D) ^ 2 = (B / D) ^ 2 by field_simp [hD_pos.ne']; linarith) ▸
        Real.sqrt_sq (div_nonneg (by positivity) hD_pos.le)
    have hmain : A * (A / D) + B * Real.sqrt (1 - (A / D) ^ 2) = D := by
      rw [hsqrt_v]; field_simp [hD_pos.ne']; linarith
    change A * (A / D) + Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - (A / D) ^ 2) *
      Real.sqrt (1 - Real.exp (-2 * α)) - _ + _ = D - _ + _
    linarith [show Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - (A / D) ^ 2) *
      Real.sqrt (1 - Real.exp (-2 * α)) = B * Real.sqrt (1 - (A / D) ^ 2) by dsimp [B]; ring]
  · push Not at hpos; rw [le_antisymm hpos.1 hρ.1, le_antisymm hpos.2 hα, optTilt_zero_left]
    simp only [mul_zero, mul_one, zero_pow two_ne_zero, sub_zero, Real.log_one, Real.exp_zero,
      sub_self, Real.sqrt_zero, add_zero]

/-- Theorem 8(1): $v^*(\rho, \alpha)$ maximizes $\mathcal{T}_\infty(\rho, \alpha, v)$ over
$v \in [-1, 1]$, uniquely whenever $\rho > 0$ or $\alpha > 0$. -/
theorem asympTiltedPayoff_le_optTilt (c_s c_c : ℝ) {ρ α v : ℝ}
    (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) (hv : v ∈ Icc (-1) 1) :
    asympTiltedPayoff c_s c_c ρ α v ≤ asympTiltedMaxPayoff c_s c_c ρ α ∧
      ((0 < ρ ∨ 0 < α) →
        (asympTiltedPayoff c_s c_c ρ α v = asympTiltedMaxPayoff c_s c_c ρ α ↔
          v = optTilt ρ α)) := by
  let A := ρ; let B := Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - Real.exp (-2 * α))
  let D := Real.sqrt (1 - (1 - ρ ^ 2) * Real.exp (-2 * α)); let u := Real.sqrt (1 - v ^ 2)
  have hvu : v ^ 2 + u ^ 2 = 1 := by
    dsimp [u]; rw [Real.sq_sqrt (by nlinarith [hv.1, hv.2])]; ring
  have hD : D ^ 2 = A ^ 2 + B ^ 2 :=
    (Real.sq_sqrt (tiltDenom_nonneg hρ hα)).trans (tiltDenom_sq hρ hα).symm
  have hlag : (A * v + B * u) ^ 2 + (A * u - B * v) ^ 2 = D ^ 2 := by
    linear_combination (A ^ 2 + B ^ 2) * hvu - hD
  have hmain_le : A * v + B * u ≤ D := Real.le_sqrt_of_sq_le (by
    rw [← Real.sq_sqrt (tiltDenom_nonneg hρ hα)]; linarith [sq_nonneg (A * u - B * v)])
  have hpay : asympTiltedPayoff c_s c_c ρ α v =
      (A * v + B * u) - c_s * α + (1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2) := by
    rw [asympTiltedPayoff_eq c_s c_c ρ hα v]; dsimp [A, B, u]; ring
  refine ⟨by rw [hpay, asympTiltedMaxPayoff_apply]; linarith, fun hpos ↦ ⟨fun heq ↦ ?_,
    fun hveq ↦ hveq ▸ asympTiltedPayoff_optTilt c_s c_c hρ hα⟩⟩
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (tiltDenom_pos hρ hα hpos)
  have hsum : A * v + B * u = D := by rw [hpay, asympTiltedMaxPayoff_apply] at heq; linarith
  have hcross : A * u = B * v :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hsum] at hlag; linarith))
  have hDv : D ^ 2 * v = A * D := by linear_combination v * hD + A * hsum - B * hcross
  exact mul_left_cancel₀ (pow_ne_zero 2 hD_pos.ne')
    (by rw [hDv]; change A * D = D ^ 2 * (A / D); field_simp [hD_pos.ne'])

/-- For $\rho \in (0, 1)$ and $\alpha \ge 0$, $\rho < v^*(\rho, \alpha)$. -/
theorem rho_lt_optTilt {ρ α : ℝ} (hρ : ρ ∈ Ioo 0 1) (hα : 0 ≤ α) : ρ < optTilt ρ α := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hD_pos := Real.sqrt_pos.mpr (tiltDenom_pos ⟨hρ.1.le, hρ.2⟩ hα (Or.inl hρ.1))
  have hD_lt_one : Real.sqrt (1 - (1 - ρ ^ 2) * Real.exp (-2 * α)) < 1 :=
    (Real.sqrt_lt_sqrt (tiltDenom_nonneg ⟨hρ.1.le, hρ.2⟩ hα)
      (by linarith [mul_pos h1ρ (Real.exp_pos (-2 * α))])).trans_eq Real.sqrt_one
  rw [optTilt_apply]; exact (lt_div_iff₀ hD_pos).mpr (by nlinarith [hρ.1])

/-! ### Part 4: Phase Transitions and Equal-Cost Frontier (Theorem 8(2)) -/

/-- Optimal residual uncertainty $z^* = \frac{1}{2}(\sqrt{c_{\min}^4 + 4 c_{\min}^2} - c_{\min}^2)$
from Eq. `eq:rho_alpha_under_tilt`. -/
def tiltOptZ (c_min : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt (c_min ^ 4 + 4 * c_min ^ 2) - c_min ^ 2)

theorem tiltOptZ_def : tiltOptZ = fun c_min ↦
    (1 / 2 : ℝ) * (Real.sqrt (c_min ^ 4 + 4 * c_min ^ 2) - c_min ^ 2) := by rfl

@[simp] theorem tiltOptZ_apply (c_min : ℝ) :
    tiltOptZ c_min = (1 / 2 : ℝ) * (Real.sqrt (c_min ^ 4 + 4 * c_min ^ 2) - c_min ^ 2) := by rfl

/-- Optimal asymptotic payoff $\mathrm{OPT}_{\mathrm{Tilt}}(c_s, c_c)$ under tilted
recommendations. -/
def optTiltedPayoff (c_s c_c : ℝ) : ℝ :=
  Real.sqrt (1 - tiltOptZ (min c_s c_c)) +
    (1 / 2 : ℝ) * min c_s c_c * Real.log (tiltOptZ (min c_s c_c))

theorem optTiltedPayoff_def : optTiltedPayoff = fun c_s c_c ↦
    Real.sqrt (1 - tiltOptZ (min c_s c_c)) +
      (1 / 2 : ℝ) * min c_s c_c * Real.log (tiltOptZ (min c_s c_c)) := by rfl

@[simp] theorem optTiltedPayoff_apply (c_s c_c : ℝ) : optTiltedPayoff c_s c_c =
    Real.sqrt (1 - tiltOptZ (min c_s c_c)) +
      (1 / 2 : ℝ) * min c_s c_c * Real.log (tiltOptZ (min c_s c_c)) := by rfl

/-- For $c > 0$, `tiltOptZ c` lies in $(0, 1)$. -/
theorem tiltOptZ_mem_Ioo {c : ℝ} (hc : 0 < c) : tiltOptZ c ∈ Ioo 0 1 := by
  have hlo : c ^ 2 < Real.sqrt (c ^ 4 + 4 * c ^ 2) := (Real.sqrt_sq (sq_nonneg c)).symm.trans_lt
    (Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hc]))
  have hhi : Real.sqrt (c ^ 4 + 4 * c ^ 2) < c ^ 2 + 2 := (Real.sqrt_lt_sqrt (by positivity)
    (by rw [show (c ^ 2 + 2) ^ 2 = c ^ 4 + 4 * c ^ 2 + 4 by ring]; linarith)).trans_eq
    (Real.sqrt_sq (by positivity))
  rw [tiltOptZ_apply]; exact ⟨by linarith, by linarith⟩

private lemma tiltOptZ_eq_mul_sqrt {c : ℝ} (hc : 0 < c) :
    tiltOptZ c = c * Real.sqrt (1 - tiltOptZ c) := by
  have hz := tiltOptZ_mem_Ioo hc
  have hsq2 : c ^ 4 + 4 * c ^ 2 = (2 * tiltOptZ c + c ^ 2) ^ 2 := by
    rw [show 2 * tiltOptZ c + c ^ 2 = Real.sqrt (c ^ 4 + 4 * c ^ 2) by rw [tiltOptZ_apply]; ring,
      Real.sq_sqrt (by positivity)]
  have hdiff : (tiltOptZ c - c * Real.sqrt (1 - tiltOptZ c)) *
      (tiltOptZ c + c * Real.sqrt (1 - tiltOptZ c)) = 0 := by
    rw [mul_comm, ← sq_sub_sq, mul_pow, Real.sq_sqrt (by linarith [hz.2])]; linarith
  exact (mul_eq_zero.mp hdiff).elim sub_eq_zero.mp fun h ↦ by
    exfalso; linarith [hz.1, mul_nonneg hc.le (Real.sqrt_nonneg (1 - tiltOptZ c))]

private lemma exp_neg_two_mul_optSearchAlpha {c : ℝ} (hc : 0 < c) :
    Real.exp (-2 * optSearchAlpha c) = tiltOptZ c := by
  let R := 1 / 2 + Real.sqrt (1 / 4 + 1 / c ^ 2)
  have hR_sq : R * (R - 1) = 1 / c ^ 2 := by
    have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / 4 + 1 / c ^ 2)
    dsimp [R]; linear_combination hsq
  have hexp : Real.exp (-2 * optSearchAlpha c) = 1 / R := by
    rw [optSearchAlpha_def]; dsimp only
    rw [show -2 * ((1 / 2 : ℝ) * Real.log R) = -Real.log R by ring, Real.exp_neg,
      Real.exp_log (by dsimp [R]; positivity), one_div]
  have hz := tiltOptZ_mem_Ioo hc
  have hz_sq : tiltOptZ c ^ 2 = c ^ 2 * (1 - tiltOptZ c) := by
    have h := congrArg (· ^ 2) (tiltOptZ_eq_mul_sqrt hc)
    rwa [mul_pow, Real.sq_sqrt (by linarith [hz.2])] at h
  have hinv_eq : (1 / tiltOptZ c) * (1 / tiltOptZ c - 1) = 1 / c ^ 2 := by
    rw [div_sub_one hz.1.ne', div_mul_div_comm, one_mul, ← sq,
      div_eq_div_iff (pow_ne_zero 2 hz.1.ne') (pow_ne_zero 2 hc.ne')]
    linear_combination -hz_sq
  have hR_eq : R = 1 / tiltOptZ c :=
    (mul_eq_zero.mp (by linear_combination hR_sq - hinv_eq :
      (R - 1 / tiltOptZ c) * (R + 1 / tiltOptZ c - 1) = 0)).elim sub_eq_zero.mp fun h ↦ by
      exfalso; dsimp [R] at h
      have : (1 / 2 : ℝ) < Real.sqrt (1 / 4 + 1 / c ^ 2) :=
        (Real.sqrt_sq (by norm_num)).symm.trans_lt
        (Real.sqrt_lt_sqrt (by positivity) (by linarith [show 0 < 1 / c ^ 2 by positivity]))
      linarith [(one_lt_div hz.1).mpr hz.2]
  rw [hexp, hR_eq, one_div_one_div]

private lemma z_objective_le_tiltOptZ {c z : ℝ} (hc : 0 < c) (hz : z ∈ Ioc 0 1) :
    Real.sqrt (1 - z) + (1 / 2 : ℝ) * c * Real.log z ≤
      Real.sqrt (1 - tiltOptZ c) + (1 / 2 : ℝ) * c * Real.log (tiltOptZ c) ∧
      (Real.sqrt (1 - z) + (1 / 2 : ℝ) * c * Real.log z =
        Real.sqrt (1 - tiltOptZ c) + (1 / 2 : ℝ) * c * Real.log (tiltOptZ c) ↔
        z = tiltOptZ c) := by
  let zStar := tiltOptZ c; have hzStar := tiltOptZ_mem_Ioo hc
  let s := Real.sqrt (1 - z); let sStar := Real.sqrt (1 - zStar)
  have hsStar_pos : 0 < sStar := Real.sqrt_pos.mpr (by linarith [hzStar.2])
  have h1s : 1 - s ^ 2 = z := by dsimp [s]; rw [Real.sq_sqrt (by linarith [hz.2])]; ring
  have h1sStar : 1 - sStar ^ 2 = zStar := by
    dsimp [sStar]; rw [Real.sq_sqrt (by linarith [hzStar.2])]; ring
  have hz_eq : zStar = c * sStar := tiltOptZ_eq_mul_sqrt hc
  have hquad : (s - sStar) + (c / 2) * (z / zStar - 1) = -((s - sStar) ^ 2 / (2 * sStar)) := by
    rw [show z / zStar - 1 = (z - zStar) / zStar by rw [sub_div, div_self hzStar.1.ne'],
      show z - zStar = sStar ^ 2 - s ^ 2 by linarith, hz_eq]
    field_simp [hc.ne', hsStar_pos.ne']; ring
  have hub : (s + (1 / 2 : ℝ) * c * Real.log z) - (sStar + (1 / 2 : ℝ) * c * Real.log zStar) ≤
      -((s - sStar) ^ 2 / (2 * sStar)) := by
    rw [show (s + (1 / 2 : ℝ) * c * Real.log z) - (sStar + (1 / 2 : ℝ) * c * Real.log zStar) =
      (s - sStar) + (c / 2) * Real.log (z / zStar) by
        rw [Real.log_div hz.1.ne' hzStar.1.ne']; ring, ← hquad]
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hz.1 hzStar.1))
      (by positivity : 0 ≤ c / 2)]
  refine ⟨by change s + _ ≤ sStar + _; linarith [show 0 ≤
    (s - sStar) ^ 2 / (2 * sStar) by positivity],
    ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  have hs_eq : s = sStar := by
    by_contra hne
    have hpos := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by linarith : 0 < 2 * sStar)
    change s + _ = sStar + _ at heq; linarith
  linarith [h1s, h1sStar, congrArg (· ^ 2) hs_eq]

private lemma tilted_chain_ineq {c_s c_c ρ α v : ℝ}
    (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) (hv : v ∈ Icc (-1) 1) :
    let c_min := min c_s c_c; let z := (1 - ρ ^ 2) * Real.exp (-2 * α)
    z ∈ Ioc 0 1 ∧ asympTiltedPayoff c_s c_c ρ α v ≤ asympTiltedMaxPayoff c_s c_c ρ α ∧
      asympTiltedMaxPayoff c_s c_c ρ α ≤
        Real.sqrt (1 - z) + (1 / 2 : ℝ) * c_min * Real.log z ∧
      (asympTiltedMaxPayoff c_s c_c ρ α =
        Real.sqrt (1 - z) + (1 / 2 : ℝ) * c_min * Real.log z ↔
        (c_s - c_min) * α = 0 ∧ (c_c - c_min) * Real.log (1 - ρ ^ 2) = 0) := by
  intro c_min z
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have h1ρ_le : 1 - ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
  have hexp_pos := Real.exp_pos (-2 * α)
  have hexp_le : Real.exp (-2 * α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hs_diff_nn : 0 ≤ (c_s - c_min) * α := mul_nonneg (by linarith [min_le_left c_s c_c]) hα
  have hc_diff_nn : (c_c - c_min) * Real.log (1 - ρ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (min_le_right c_s c_c))
      (Real.log_nonpos h1ρ.le h1ρ_le)
  have hgap : (Real.sqrt (1 - z) + (1 / 2 : ℝ) * c_min * Real.log z) -
      asympTiltedMaxPayoff c_s c_c ρ α =
      (c_s - c_min) * α - (1 / 2 : ℝ) * ((c_c - c_min) * Real.log (1 - ρ ^ 2)) := by
    rw [asympTiltedMaxPayoff_apply, show Real.log z = -2 * α + Real.log (1 - ρ ^ 2) by
      dsimp only [z]; rw [Real.log_mul h1ρ.ne' hexp_pos.ne', Real.log_exp]; ring]
    dsimp only [z]; ring
  refine ⟨⟨mul_pos h1ρ hexp_pos, by nlinarith⟩, (asympTiltedPayoff_le_optTilt c_s c_c hρ hα hv).1,
    by linarith, ⟨fun heq ↦ ⟨by linarith, by linarith⟩, fun ⟨hs0, hc0⟩ ↦ by linarith⟩⟩

/-- Global upper bound $\mathcal{T}_\infty(\rho, \alpha, v) \le \mathrm{OPT}_{\mathrm{Tilt}}(c_s,
c_c)$ for all $\rho \in [0, 1)$, $\alpha \ge 0$, and $v \in [-1, 1]$. -/
theorem asympTiltedPayoff_le_optTiltedPayoff {c_s c_c ρ α v : ℝ}
    (hs : 0 < c_s) (hc : 0 < c_c) (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) (hv : v ∈ Icc (-1) 1) :
    asympTiltedPayoff c_s c_c ρ α v ≤ optTiltedPayoff c_s c_c := by
  obtain ⟨hz_mem, h1, h2, -⟩ := tilted_chain_ineq (c_s := c_s) (c_c := c_c) hρ hα hv
  exact h1.trans (h2.trans ((z_objective_le_tiltOptZ (lt_min hs hc) hz_mem).1.trans_eq
    (optTiltedPayoff_apply c_s c_c).symm))

private lemma tilted_maximizer_invariants {c_s c_c ρ α v : ℝ}
    (hs : 0 < c_s) (hc : 0 < c_c) (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) (hv : v ∈ Icc (-1) 1)
    (heq : asympTiltedPayoff c_s c_c ρ α v = optTiltedPayoff c_s c_c) :
    (1 - ρ ^ 2) * Real.exp (-2 * α) = tiltOptZ (min c_s c_c) ∧ v = optTilt ρ α ∧
      (c_s - min c_s c_c) * α = 0 ∧ (c_c - min c_s c_c) * Real.log (1 - ρ ^ 2) = 0 := by
  have hcmin := lt_min hs hc
  obtain ⟨hz_mem, h1, h2, h2_iff⟩ := tilted_chain_ineq (c_s := c_s) (c_c := c_c) hρ hα hv
  have h3 := (z_objective_le_tiltOptZ hcmin hz_mem).1; rw [← optTiltedPayoff_apply c_s c_c] at h3
  have hz_eq : (1 - ρ ^ 2) * Real.exp (-2 * α) = tiltOptZ (min c_s c_c) :=
    (z_objective_le_tiltOptZ hcmin hz_mem).2.mp (by rw [← optTiltedPayoff_apply c_s c_c]; linarith)
  have hz_lt1 : (1 - ρ ^ 2) * Real.exp (-2 * α) < 1 := hz_eq ▸ (tiltOptZ_mem_Ioo hcmin).2
  have hpos : 0 < ρ ∨ 0 < α := by
    by_contra hnp; push Not at hnp
    rw [le_antisymm hnp.1 hρ.1, le_antisymm hnp.2 hα] at hz_lt1; norm_num at hz_lt1
  obtain ⟨hs0, hc0⟩ := h2_iff.mp (by linarith)
  exact ⟨hz_eq, ((asympTiltedPayoff_le_optTilt c_s c_c hρ hα hv).2 hpos).mp (by linarith),
    hs0, hc0⟩

/-- Theorem 8(2), Pure Communication Regime ($0 < c_c < c_s$): the unique maximizer of
$\mathcal{T}_\infty$ is $(\sqrt{1 - z^*}, 0, 1)$, with $\alpha^* = 0$ and $v^* = 1$. -/
theorem tilted_pure_comm_regime {c_s c_c : ℝ} (hc : 0 < c_c) (hlt : c_c < c_s) :
    let ρStar := Real.sqrt (1 - tiltOptZ c_c)
    0 < ρStar ∧ ρStar ∈ Ico 0 1 ∧
      (1 - ρStar ^ 2) * Real.exp (-2 * (0 : ℝ)) = tiltOptZ (min c_s c_c) ∧
      asympTiltedPayoff c_s c_c ρStar 0 1 = optTiltedPayoff c_s c_c ∧
      ∀ {ρ α v : ℝ}, ρ ∈ Ico 0 1 → 0 ≤ α → v ∈ Icc (-1) 1 →
        (asympTiltedPayoff c_s c_c ρ α v = optTiltedPayoff c_s c_c ↔
          ρ = ρStar ∧ α = 0 ∧ v = 1) := by
  intro ρStar; have hs := hc.trans hlt; have hmin : min c_s c_c = c_c := min_eq_right hlt.le
  have hz := tiltOptZ_mem_Ioo hc; have hρ_pos : 0 < ρStar := Real.sqrt_pos.mpr (by linarith [hz.2])
  have hρ_mem : ρStar ∈ Ico 0 1 := ⟨hρ_pos.le,
    (Real.sqrt_lt_sqrt (by linarith [hz.2]) (by linarith [hz.1])).trans_eq Real.sqrt_one⟩
  have hρ_sq : 1 - ρStar ^ 2 = tiltOptZ c_c := by
    dsimp [ρStar]; rw [Real.sq_sqrt (by linarith [hz.2])]; ring
  have heq_opt : asympTiltedPayoff c_s c_c ρStar 0 1 = optTiltedPayoff c_s c_c := by
    rw [asympTiltedPayoff_eq c_s c_c ρStar le_rfl 1,
      optTiltedPayoff_apply, hmin, hρ_sq, mul_one, mul_zero, Real.exp_zero, sub_self,
      Real.sqrt_zero, mul_zero, add_zero, mul_zero, sub_zero]
  refine ⟨hρ_pos, hρ_mem, by rw [hρ_sq, hmin, mul_zero, Real.exp_zero, mul_one], heq_opt,
    fun {ρ α v} hρ hα hv ↦ ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; exact heq_opt⟩⟩
  obtain ⟨hz_eq, hv_eq, hs_eq, -⟩ := tilted_maximizer_invariants hs hc hρ hα hv heq
  rw [hmin] at hz_eq hs_eq
  have hα0 : α = 0 := (mul_eq_zero.mp hs_eq).resolve_left (sub_ne_zero.mpr hlt.ne')
  have h1ρ_eq : 1 - ρ ^ 2 = tiltOptZ c_c := by
    simpa only [hα0, mul_zero, Real.exp_zero, mul_one] using hz_eq
  have hρ_eq : ρ = ρStar := by
    dsimp [ρStar]; rw [← h1ρ_eq, show 1 - (1 - ρ ^ 2) = ρ ^ 2 by ring, Real.sqrt_sq hρ.1]
  exact ⟨hρ_eq, hα0, by rw [hv_eq, hα0, optTilt_pos_zero (hρ_eq ▸ hρ_pos)]⟩

/-- Theorem 8(2), Pure Search Regime ($0 < c_s < c_c$): the unique maximizer of
$\mathcal{T}_\infty$ is $(0, \alpha^*(c_s), 0)$, with $\rho^* = 0$ and $v^* = 0$. -/
theorem tilted_pure_search_regime {c_s c_c : ℝ} (hs : 0 < c_s) (hlt : c_s < c_c) :
    let αStar := optSearchAlpha c_s
    0 < αStar ∧
      (1 - (0 : ℝ) ^ 2) * Real.exp (-2 * αStar) = tiltOptZ (min c_s c_c) ∧
      asympTiltedPayoff c_s c_c 0 αStar 0 = optTiltedPayoff c_s c_c ∧
      ∀ {ρ α v : ℝ}, ρ ∈ Ico 0 1 → 0 ≤ α → v ∈ Icc (-1) 1 →
        (asympTiltedPayoff c_s c_c ρ α v = optTiltedPayoff c_s c_c ↔
          ρ = 0 ∧ α = αStar ∧ v = 0) := by
  intro αStar; have hc := hs.trans hlt; have hmin : min c_s c_c = c_s := min_eq_left hlt.le
  have hα_pos := optSearchAlpha_pos hs; have hexp := exp_neg_two_mul_optSearchAlpha hs
  have heq_opt : asympTiltedPayoff c_s c_c 0 αStar 0 = optTiltedPayoff c_s c_c := by
    rw [asympTiltedPayoff_eq c_s c_c 0 hα_pos.le 0,
      optTiltedPayoff_apply, hmin, hexp, show Real.log (tiltOptZ c_s) = -2 * αStar by
        rw [← hexp, Real.log_exp]]
    norm_num; ring
  refine ⟨hα_pos, by rw [hmin, hexp]; ring, heq_opt,
    fun {ρ α v} hρ hα hv ↦ ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; exact heq_opt⟩⟩
  obtain ⟨hz_eq, hv_eq, -, hc_eq⟩ := tilted_maximizer_invariants hs hc hρ hα hv heq
  rw [hmin] at hz_eq hc_eq
  have hlog0 : Real.log (1 - ρ ^ 2) = 0 :=
    (mul_eq_zero.mp hc_eq).resolve_left (sub_ne_zero.mpr hlt.ne')
  have h1ρ_eq : 1 - ρ ^ 2 = 1 := by
    have := congrArg Real.exp hlog0
    rwa [Real.exp_log (by nlinarith [hρ.1, hρ.2]), Real.exp_zero] at this
  have hρ0 : ρ = 0 := by nlinarith [hρ.1]
  have hexp_eq : Real.exp (-2 * α) = Real.exp (-2 * αStar) := by
    rw [hexp]; simpa only [hρ0, zero_pow two_ne_zero, sub_zero, one_mul] using hz_eq
  exact ⟨hρ0, by linarith [Real.exp_injective hexp_eq], by rw [hv_eq, hρ0, optTilt_zero_left]⟩

/-- Theorem 8(2), Equal-Cost Frontier ($c_s = c_c = c > 0$): maximizers of $\mathcal{T}_\infty$
are precisely triples $(\rho, \alpha, v^*(\rho, \alpha))$ satisfying
$(1 - \rho^2) e^{-2\alpha} = z^*(c)$. -/
theorem tilted_equal_cost_regime {c : ℝ} (hc : 0 < c) {ρ α v : ℝ}
    (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) (hv : v ∈ Icc (-1) 1) :
    asympTiltedPayoff c c ρ α v = optTiltedPayoff c c ↔
      (1 - ρ ^ 2) * Real.exp (-2 * α) = tiltOptZ c ∧ v = optTilt ρ α := by
  refine ⟨fun heq ↦ ?_, fun ⟨hz, hv_eq⟩ ↦ ?_⟩
  · obtain ⟨hz_eq, hv_eq, -, -⟩ := tilted_maximizer_invariants hc hc hρ hα hv heq
    simpa only [min_self] using And.intro hz_eq hv_eq
  · have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    rw [hv_eq, asympTiltedPayoff_optTilt c c hρ hα, asympTiltedMaxPayoff_apply,
      optTiltedPayoff_apply, min_self, hz, ← hz,
      Real.log_mul h1ρ.ne' (Real.exp_pos (-2 * α)).ne', Real.log_exp]
    ring

/-- Monotonicity of `tiltOptZ`: $z^*(c)$ is strictly increasing in $c > 0$. -/
theorem strictMonoOn_tiltOptZ : StrictMonoOn tiltOptZ (Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt; by_contra! hle
  have hz₁ := tiltOptZ_mem_Ioo hc₁; have hz₂ := tiltOptZ_mem_Ioo hc₂
  have h1 := congrArg (· ^ 2) (tiltOptZ_eq_mul_sqrt hc₁)
  have h2 := congrArg (· ^ 2) (tiltOptZ_eq_mul_sqrt hc₂)
  rw [mul_pow, Real.sq_sqrt (by linarith [hz₁.2])] at h1
  rw [mul_pow, Real.sq_sqrt (by linarith [hz₂.2])] at h2
  have hsq : tiltOptZ c₂ ^ 2 ≤ tiltOptZ c₁ ^ 2 := pow_le_pow_left₀ hz₂.1.le hle 2
  have hlt1 : c₁ ^ 2 * (1 - tiltOptZ c₁) < c₂ ^ 2 * (1 - tiltOptZ c₁) :=
    mul_lt_mul_of_pos_right (by nlinarith [hc₁.out]) (by linarith [hz₁.2])
  have hle2 : c₂ ^ 2 * (1 - tiltOptZ c₁) ≤ c₂ ^ 2 * (1 - tiltOptZ c₂) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c₂)
  linarith

/-- Unified Theorem 8 (`thm:tilt`): high-dimensional convergence, (1) optimal tilt and
overweighting, and (2) sharp phase transition at $c_s = c_c$ with Eq. `eq:rho_alpha_under_tilt`. -/
theorem theorem_tilt {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) :
    (∀ {ρ α v : ℝ}, ρ ∈ Ico 0 1 → 0 ≤ α → v ∈ Icc (-1) 1 →
      Tendsto (fun d : ℕ ↦ tiltedPayoff d (c_s / (d : ℝ)) (c_c / (d : ℝ))
        (kappaOfRho d ρ) ⌊Real.exp ((d : ℝ) * α)⌋₊ v)
        atTop (𝓝 (asympTiltedPayoff c_s c_c ρ α v))) ∧
    (∀ {ρ α : ℝ}, ρ ∈ Ico 0 1 → 0 ≤ α →
      optTilt ρ α ∈ Icc (-1) 1 ∧
        asympTiltedPayoff c_s c_c ρ α (optTilt ρ α) = asympTiltedMaxPayoff c_s c_c ρ α ∧
        (∀ {v : ℝ}, v ∈ Icc (-1) 1 →
          asympTiltedPayoff c_s c_c ρ α v ≤ asympTiltedMaxPayoff c_s c_c ρ α) ∧
        (0 < ρ → ρ < optTilt ρ α)) ∧
    (∃ ρStar ∈ Ico (0 : ℝ) 1, ∃ αStar : ℝ, 0 ≤ αStar ∧ ∃ vStar ∈ Icc (-1 : ℝ) 1,
      asympTiltedPayoff c_s c_c ρStar αStar vStar = optTiltedPayoff c_s c_c) ∧
    (∀ {ρ α v : ℝ}, ρ ∈ Ico 0 1 → 0 ≤ α → v ∈ Icc (-1) 1 →
      asympTiltedPayoff c_s c_c ρ α v ≤ optTiltedPayoff c_s c_c ∧
        (asympTiltedPayoff c_s c_c ρ α v = optTiltedPayoff c_s c_c →
          (1 - ρ ^ 2) * Real.exp (-2 * α) = tiltOptZ (min c_s c_c) ∧ v = optTilt ρ α)) ∧
    (c_c < c_s → ∀ {ρ α v : ℝ}, ρ ∈ Ico 0 1 → 0 ≤ α → v ∈ Icc (-1) 1 →
      (asympTiltedPayoff c_s c_c ρ α v = optTiltedPayoff c_s c_c ↔
        ρ = Real.sqrt (1 - tiltOptZ c_c) ∧ α = 0 ∧ v = 1)) ∧
    (c_s < c_c → ∀ {ρ α v : ℝ}, ρ ∈ Ico 0 1 → 0 ≤ α → v ∈ Icc (-1) 1 →
      (asympTiltedPayoff c_s c_c ρ α v = optTiltedPayoff c_s c_c ↔
        ρ = 0 ∧ α = optSearchAlpha c_s ∧ v = 0)) := by
  refine ⟨fun {_ _ v} hρ hα _ ↦ tendsto_tiltedPayoff c_s c_c hρ hα v,
    fun hρ hα ↦ ⟨optTilt_mem_Icc hρ hα, asympTiltedPayoff_optTilt c_s c_c hρ hα,
      fun hv ↦ (asympTiltedPayoff_le_optTilt c_s c_c hρ hα hv).1,
      fun hρ_pos ↦ rho_lt_optTilt ⟨hρ_pos, hρ.2⟩ hα⟩, ?_,
    fun hρ hα hv ↦ ⟨asympTiltedPayoff_le_optTiltedPayoff hs hc hρ hα hv, fun heq ↦
      let ⟨hinv, hv_eq, _, _⟩ := tilted_maximizer_invariants hs hc hρ hα hv heq
      ⟨hinv, hv_eq⟩⟩,
    fun hlt {_ _ _} hρ hα hv ↦ (tilted_pure_comm_regime hc hlt).2.2.2.2 hρ hα hv,
    fun hlt {_ _ _} hρ hα hv ↦ (tilted_pure_search_regime hs hlt).2.2.2 hρ hα hv⟩
  rcases lt_trichotomy c_c c_s with hlt | heq | hgt
  · obtain ⟨_, hρ_mem, _, hopt, _⟩ := tilted_pure_comm_regime hc hlt
    exact ⟨_, hρ_mem, 0, le_rfl, 1, ⟨by norm_num, by norm_num⟩, hopt⟩
  · subst heq
    exact ⟨0, ⟨le_rfl, zero_lt_one⟩, optSearchAlpha c_c, (optSearchAlpha_pos hc).le,
      0, ⟨by norm_num, by norm_num⟩, (tilted_equal_cost_regime hc ⟨le_rfl, zero_lt_one⟩
        (optSearchAlpha_pos hc).le ⟨by norm_num, by norm_num⟩).mpr
        ⟨by rw [zero_pow two_ne_zero, sub_zero, one_mul, exp_neg_two_mul_optSearchAlpha hc],
          by rw [optTilt_zero_left]⟩⟩
  · obtain ⟨hα_pos, _, hopt, _⟩ := tilted_pure_search_regime hs hgt
    exact ⟨0, ⟨le_rfl, zero_lt_one⟩, optSearchAlpha c_s, hα_pos.le, 0,
      ⟨by norm_num, by norm_num⟩, hopt⟩

/-! ### Part 5: Posterior Sampling vs. Tilted Distributions (Section 4.0.1) -/

/-- Strict gap $f(\rho, \alpha) < \sqrt{1 - (1 - \rho^2) e^{-2\alpha}}$ whenever $\rho \in (0, 1)$
and $\alpha \ge 0$. -/
theorem asympUtility_lt_tilted_bound {ρ α : ℝ} (hρ : ρ ∈ Ioo 0 1) (hα : 0 ≤ α) :
    asympUtility ρ α < Real.sqrt (1 - (1 - ρ ^ 2) * Real.exp (-2 * α)) := by
  have hρ_ico : ρ ∈ Ico 0 1 := ⟨hρ.1.le, hρ.2⟩
  refine lt_of_le_of_ne (asympUtility_le_tilted_bound hρ_ico hα) fun heq ↦ ?_
  obtain ⟨⟨w, x⟩, hw, hx, hI, hval⟩ := asympUtility_attained hρ_ico hα
  dsimp only at hw hx hI hval; rw [rateFun_eq_add] at hI
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have h1w : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hIx : orthRateFun x ≤ α := by linarith [rateFun1D_nonneg hρ_ico hw]
  have hexpx : Real.exp (-2 * α) ≤ 1 - x ^ 2 := by
    have h := Real.exp_le_exp.mpr (show -2 * α ≤ Real.log (1 - x ^ 2) by
      simp only [orthRateFun_apply] at hIx; linarith)
    rwa [Real.exp_log (by nlinarith [hx.1, hx.2])] at h
  have hlag : (simplifiedUtil ρ w x) ^ 2 +
      (ρ * Real.sqrt (1 - w ^ 2) - Real.sqrt (1 - ρ ^ 2) * x * w) ^ 2 =
      ρ ^ 2 + (1 - ρ ^ 2) * x ^ 2 := by
    simp only [simplifiedUtil_apply]
    linear_combination x ^ 2 * Real.sq_sqrt h1ρ.le +
      (ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2 * x ^ 2) * Real.sq_sqrt h1w.le
  have hutil_sq : (simplifiedUtil ρ w x) ^ 2 = ρ ^ 2 + (1 - ρ ^ 2) * (1 - Real.exp (-2 * α)) := by
    rw [hval, heq, Real.sq_sqrt (tiltDenom_nonneg hρ_ico hα)]; ring
  have hmul := mul_le_mul_of_nonneg_left (by linarith : x ^ 2 ≤ 1 - Real.exp (-2 * α)) h1ρ.le
  have hcross_sq : (ρ * Real.sqrt (1 - w ^ 2) - Real.sqrt (1 - ρ ^ 2) * x * w) ^ 2 = 0 := by
    linarith [sq_nonneg (ρ * Real.sqrt (1 - w ^ 2) - Real.sqrt (1 - ρ ^ 2) * x * w)]
  have hx_sq : 1 - x ^ 2 = Real.exp (-2 * α) := by
    have := mul_left_cancel₀ h1ρ.ne' (by linarith :
      (1 - ρ ^ 2) * x ^ 2 = (1 - ρ ^ 2) * (1 - Real.exp (-2 * α)))
    linarith
  have hw_eq : w = ρ := (rateFun1D_eq_zero_iff hρ_ico hw).mp (le_antisymm (by
    have : orthRateFun x = α := by rw [orthRateFun_apply, hx_sq, Real.log_exp]; ring
    linarith) (rateFun1D_nonneg hρ_ico hw))
  have hcross := sq_eq_zero_iff.mp hcross_sq
  rw [hw_eq] at hcross
  linarith [mul_pos (mul_pos hρ.1 (Real.sqrt_pos.mpr h1ρ)) (sub_pos.mpr hx.2),
    show ρ * Real.sqrt (1 - ρ ^ 2) * (1 - x) = 0 by linarith]

/-- Weak dominance of tilted sampling over posterior sampling for all $c_s, c_c > 0$:
$\mathrm{OPT}_{\mathrm{Joint}}(c_s, c_c) \le \mathrm{OPT}_{\mathrm{Tilt}}(c_s, c_c)$. -/
theorem optJoint_le_optTiltedPayoff {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) :
    optJoint c_s c_c ≤ optTiltedPayoff c_s c_c := by
  let ρ := optRho c_s c_c; let α := optAlpha c_s c_c
  have hρ := optRho_mem_Ico hs hc; have hα := optAlpha_nonneg c_s c_c
  have hle : asympPayoff c_s c_c ρ α ≤ asympTiltedMaxPayoff c_s c_c ρ α := by
    rw [asympPayoff_apply,
      asympTiltedMaxPayoff_apply]; linarith [asympUtility_le_tilted_bound hρ hα]
  rw [← asympPayoff_optRho_optAlpha hs hc]
  exact hle.trans ((asympTiltedPayoff_optTilt c_s c_c hρ hα).symm.trans_le
    (asympTiltedPayoff_le_optTiltedPayoff hs hc hρ hα (optTilt_mem_Icc hρ hα)))

/-- Section 4.0.1 strict gain: whenever $0 < c_c < c_s$, optimal tilted sampling strictly
outperforms optimal posterior sampling. -/
theorem optJoint_lt_optTiltedPayoff_of_lt {c_s c_c : ℝ} (hc : 0 < c_c) (hlt : c_c < c_s) :
    optJoint c_s c_c < optTiltedPayoff c_s c_c := by
  have hs := hc.trans hlt; set ρ := optRho c_s c_c; set α := optAlpha c_s c_c
  have hρ := optRho_mem_Ico hs hc; have hα_pos := optAlpha_pos hs hc
  rw [← asympPayoff_optRho_optAlpha hs hc]
  rcases eq_or_lt_of_le hρ.1 with hρ0 | hρ_pos
  · have hpay : asympPayoff c_s c_c ρ α = asympTiltedPayoff c_s c_c 0 α 0 := by
      rw [show ρ = 0 from hρ0.symm, asympPayoff_apply, asympUtility_zero_left hα_pos.le,
        asympTiltedPayoff_eq c_s c_c 0 hα_pos.le 0]
      dsimp only [α]; norm_num
    have hlt_opt : asympTiltedPayoff c_s c_c 0 α 0 < optTiltedPayoff c_s c_c :=
      lt_of_le_of_ne (asympTiltedPayoff_le_optTiltedPayoff hs hc ⟨le_rfl, zero_lt_one⟩ hα_pos.le
        ⟨by norm_num, by norm_num⟩) fun heq ↦ by
        have hα0 := ((tilted_pure_comm_regime hc hlt).2.2.2.2 ⟨le_rfl, zero_lt_one⟩ hα_pos.le
          ⟨by norm_num, by norm_num⟩).mp heq |>.2.1
        linarith
    linarith
  · have hlt_max : asympPayoff c_s c_c ρ α < asympTiltedMaxPayoff c_s c_c ρ α := by
      rw [asympPayoff_apply, asympTiltedMaxPayoff_apply]
      linarith [asympUtility_lt_tilted_bound ⟨hρ_pos, hρ.2⟩ hα_pos.le]
    exact hlt_max.trans_le ((asympTiltedPayoff_optTilt c_s c_c hρ hα_pos.le).symm.trans_le
      (asympTiltedPayoff_le_optTiltedPayoff hs hc hρ hα_pos.le (optTilt_mem_Icc hρ hα_pos.le)))

/-- Section 4.0.1 payoff coincidence: whenever $0 < c_s \le c_c$, posterior sampling and tilted
sampling achieve the exact same optimal payoff ($\mathrm{OPT}_{\mathrm{Search}}(c_s)$). -/
theorem optJoint_eq_optTiltedPayoff_of_le {c_s c_c : ℝ} (hs : 0 < c_s) (hle : c_s ≤ c_c) :
    optJoint c_s c_c = optTiltedPayoff c_s c_c := by
  have hcomm : commThreshold c_s ≤ c_c := (commThreshold_lt_self hs).le.trans hle
  rw [(optAlpha_eq_optSearchAlpha_of_le hs hcomm).2, optSearch_def]; dsimp only
  rw [optTiltedPayoff_apply, min_eq_left hle, exp_neg_two_mul_optSearchAlpha hs]
  rw [show Real.log (tiltOptZ c_s) = -2 * optSearchAlpha c_s by
    rw [← exp_neg_two_mul_optSearchAlpha hs, Real.log_exp]]
  ring

/-- Section 4.0.1 policy comparison between posterior sampling and tilted sampling for all
$c_s, c_c > 0$:
(a) every maximizer $(\rho, \alpha, v)$ of $\mathcal{T}_\infty$ uses a search exponent no larger
than posterior sampling ($\alpha \le \alpha^*(c_s, c_c)$, with strict inequality when $c_c < c_s$);
(b) in the intermediate band $\bar c_c(c_s) \le c_c < c_s$, posterior sampling uses zero
communication ($\rho^*(c_s, c_c) = 0$) whereas tilted sampling uses strictly positive communication
precision $\rho_{\mathrm{Tilt}} = \sqrt{1 - z^*(c_c)} > 0$;
(c) when $c_s \le c_c$, posterior sampling coincides with pure search
($\rho^*(c_s, c_c) = 0$ and $\alpha^*(c_s, c_c) = \alpha^*(c_s)$). -/
theorem tilted_policy_comparison {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) :
    (∀ {ρ α v : ℝ}, ρ ∈ Ico 0 1 → 0 ≤ α → v ∈ Icc (-1) 1 →
      asympTiltedPayoff c_s c_c ρ α v = optTiltedPayoff c_s c_c →
        α ≤ optAlpha c_s c_c ∧ (c_c < c_s → α < optAlpha c_s c_c)) ∧
    (commThreshold c_s ≤ c_c → c_c < c_s →
      optRho c_s c_c = 0 ∧ 0 < Real.sqrt (1 - tiltOptZ c_c)) ∧
    (c_s ≤ c_c → optRho c_s c_c = 0 ∧ optAlpha c_s c_c = optSearchAlpha c_s) := by
  refine ⟨fun {ρ α v} hρ hα hv heq ↦ ?_, fun hle hlt ↦ ?_, fun hle ↦ ?_⟩
  · rcases lt_trichotomy c_c c_s with hlt | rfl | hgt
    · obtain ⟨_, hα0, _⟩ :=
        ((tilted_pure_comm_regime hc hlt).2.2.2.2 hρ hα hv).mp heq
      have hpos := optAlpha_pos hs hc
      exact ⟨hα0 ▸ hpos.le, fun _ ↦ hα0 ▸ hpos⟩
    · have hinv := ((tilted_equal_cost_regime hc hρ hα hv).mp heq).1
      have hcomm : commThreshold c_c ≤ c_c := (commThreshold_lt_self hc).le
      have hα_eq := (optAlpha_eq_optSearchAlpha_of_le hc hcomm).1
      have hexp_eq : (1 - ρ ^ 2) * Real.exp (-2 * α) = Real.exp (-2 * optSearchAlpha c_c) := by
        rw [hinv, exp_neg_two_mul_optSearchAlpha hc]
      have h1ρ_le : 1 - ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
      have hexp_le : Real.exp (-2 * optSearchAlpha c_c) ≤ Real.exp (-2 * α) := by
        nlinarith [Real.exp_pos (-2 * α)]
      have hα_le : α ≤ optSearchAlpha c_c := by
        linarith [Real.exp_le_exp.mp hexp_le]
      exact ⟨hα_eq ▸ hα_le, fun hlt ↦ absurd rfl hlt.ne⟩
    · obtain ⟨_, hα_eq, _⟩ :=
        ((tilted_pure_search_regime hs hgt).2.2.2 hρ hα hv).mp heq
      have hcomm : commThreshold c_s ≤ c_c := (commThreshold_lt_self hs).le.trans hgt.le
      rw [hα_eq, (optAlpha_eq_optSearchAlpha_of_le hs hcomm).1]
      exact ⟨le_rfl, fun hlt ↦ absurd hlt (not_lt_of_ge hgt.le)⟩
  · exact ⟨(optRho_eq_zero_iff hs hc).mpr hle, (tilted_pure_comm_regime hc hlt).1⟩
  · have hcomm : commThreshold c_s ≤ c_c := (commThreshold_lt_self hs).le.trans hle
    exact ⟨(optRho_eq_zero_iff hs hc).mpr hcomm,
      (optAlpha_eq_optSearchAlpha_of_le hs hcomm).1⟩

end Papers.arxiv_2605_23944

end
end
