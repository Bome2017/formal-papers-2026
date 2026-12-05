module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Liu, Fabrice Deluzet, Chang Yang, "An
   Asymptotic-Preserving Micro--Macro Scheme for Plasma Simulations in Quasi-Neutral and
   Low-Mach-Number Regimes with Kinetic Upgrades", arXiv:2608.07197,
   https://arxiv.org/abs/2608.07197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07197.KineticBootstrap1D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 1D-1V Kinetic Pressure Estimate Under Coupled Fluid and Low-Mach Scaling

Formalization of Lemma `lem:ge_estimate_1d` (`\eqref{eq:ge_bound_condensed}`,
`\eqref{eq:ge_order_kappa}`, `\eqref{eq:dxge_order_kappa}`), initial-layer relaxation
(`initial_layer_compatibility_1d`, `ill_prepared_dt_blowup`, `ill_prepared_dt_blowup_tendsto`),
and a non-degenerate spatial profile witness (`microSource1D_nontrivial_witness`) from Section
2.4.2 and Appendix A of `arXiv:2608.07197` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `lem_ge_estimate_1d`: uniform `O(κ) = o(M^2)` bounds for `g_e`, `∂_x g_e`, and
  `∂_x ⟨v^2 g_e⟩` on `ℝ` and on every bounded velocity interval `[-V_max, V_max]`.
- `initial_layer_compatibility_1d`, `ill_prepared_dt_blowup`, `ill_prepared_dt_blowup_tendsto`.
- `microSource1D_nontrivial_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07197

open KineticTransport MeasureTheory Filter Real Topology
open scoped ContDiff Interval

section MainEstimate

/-- Lemma 2.1 (`lem:ge_estimate_1d`): under uniform-in-`M` regularity and positivity bounds
`(i)`--`(iii)` and the coupled scaling `κ / M^2 → 0`, the microscopic correction satisfies
`g_e = O(κ) = o(M^2)` and `∂_x g_e = O(κ)`, and the kinetic pressure gradient `∂_x ⟨v^2 g_e⟩`
satisfies `O(κ) = o(M^2)` both on `ℝ` and on every bounded velocity domain `[-Vmax, Vmax]`. -/
theorem lem_ge_estimate_1d {eta T0 nStar nuStar Mmax Bn Bu Bphi Bnu Bg Vmax : ℝ}
    (hT : 0 < T0) (hnStar : 0 < nStar) (hnuStar : 0 < nuStar) (hMmax : 0 ≤ Mmax) (hBn : 0 ≤ Bn)
    (hBu : 0 ≤ Bu) (hBphi : 0 ≤ Bphi) (hBnu : 0 ≤ Bnu) (hBg : 0 ≤ Bg) (hV : 0 ≤ Vmax)
    {M lam kappa : ℕ → ℝ} {nE uE phi : ℕ → ℝ → ℝ → ℝ} {gE : ℕ → ℝ → ℝ → ℝ → ℝ}
    {nuEE : ℕ → ℝ → ℝ → ℝ} {nI : ℕ → ℝ → ℝ}
    (hM_ne : ∀ k, M k ≠ 0) (hM_le : ∀ k, |M k| ≤ Mmax)
    (hkm : Tendsto (fun k ↦ kappa k / (M k) ^ 2) atTop (𝓝 0))
    (hsol : ∀ k, SolvesMicroMacro1D (M k) (lam k) eta (kappa k) T0
      (nE k) (uE k) (phi k) (gE k) (nuEE k) (nI k))
    (hzm : ∀ k, HasZeroMoments1D (gE k))
    (hn_cd : ∀ k t, ContDiff ℝ 2 (nE k t)) (hn_lo : ∀ k t x, nStar ≤ nE k t x)
    (hn_bd : ∀ k t x, ∀ m ≤ 2, ‖iteratedFDeriv ℝ m (nE k t) x‖ ≤ Bn)
    (hu_cd : ∀ k t, ContDiff ℝ 3 (uE k t))
    (hu_bd : ∀ k t x, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m (uE k t) x‖ ≤ Bu)
    (hphi_cd : ∀ k t, ContDiff ℝ 3 (phi k t))
    (hphi_bd : ∀ k t x, ∀ m, 1 ≤ m → m ≤ 3 → ‖iteratedFDeriv ℝ m (phi k t) x‖ ≤ Bphi)
    (hnu_cd : ∀ k t, ContDiff ℝ 2 (nuEE k t)) (hnu_lo : ∀ k t x, nuStar ≤ nuEE k t x)
    (hnu_bd : ∀ k t x, ∀ m, 1 ≤ m → m ≤ 2 → ‖iteratedFDeriv ℝ m (nuEE k t) x‖ ≤ Bnu)
    (hG_cd : ∀ k t, ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ gE k t p.1 p.2))
    (hdt_cd : ∀ k t, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ gE k τ p.1 p.2) t))
    (hG_bd : ∀ k t x v, ∀ m ≤ 3,
      (1 + v ^ 2) ^ 4 * ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ gE k t p.1 p.2) (x, v)‖ ≤ Bg)
    (hdt_bd : ∀ k t x v, ∀ m ≤ 2, (1 + v ^ 2) ^ 4 *
      ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ gE k τ p.1 p.2) t) (x, v)‖ ≤ Bg) :
    ∃ Cg ≥ 0, ∃ Cdx ≥ 0,
      (∀ᶠ k in atTop, ∀ t x v, (1 + v ^ 2) ^ 2 * |gE k t x v| ≤ Cg * |kappa k|) ∧
      (∀ ε > 0, ∀ᶠ k in atTop, ∀ t x v, |gE k t x v| ≤ ε * (M k) ^ 2) ∧
      (∀ᶠ k in atTop, ∀ t x v,
        (1 + v ^ 2) ^ 2 * |spatialDeriv1D (gE k t) x v| ≤ Cdx * |kappa k|) ∧
      (∀ᶠ k in atTop, ∀ t x,
        |deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x| ≤ Real.pi * Cdx * |kappa k|) ∧
      (∀ ε > 0, ∀ᶠ k in atTop, ∀ t x,
        |deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x| ≤ ε * (M k) ^ 2) ∧
      (∀ᶠ k in atTop, ∀ t x,
        |deriv (fun y ↦ ∫ v in (-Vmax)..Vmax, v ^ 2 * gE k t y v) x| ≤
          2 * Vmax ^ 3 * Cdx * |kappa k|) ∧
      (∀ ε > 0, ∀ᶠ k in atTop, ∀ t x,
        |deriv (fun y ↦ ∫ v in (-Vmax)..Vmax, v ^ 2 * gE k t y v) x| ≤ ε * (M k) ^ 2) := by
  obtain ⟨C1, hC1_nn, C2, hC2_nn, hEst⟩ := kineticEstimate1D_weighted
    hT hnStar hnuStar hMmax hBn hBu hBphi hBnu hBg
  have hall : ∀ k t,
      (∀ x v, (1 + v ^ 2) ^ 2 * |gE k t x v| ≤ C1 * (|kappa k| + (|kappa k| / |M k|) ^ 2)) ∧
      (∀ x v, (1 + v ^ 2) ^ 2 * |spatialDeriv1D (gE k t) x v| ≤
        C2 * (|kappa k| + (|kappa k| / |M k|) ^ 2)) :=
    fun k t ↦ hEst t (hM_ne k) (hM_le k) (hsol k) (hzm k) (hn_cd k t) (hn_lo k t) (hn_bd k t)
      (hu_cd k t) (hu_bd k t) (hphi_cd k t) (hphi_bd k t) (hnu_cd k t) (hnu_lo k t) (hnu_bd k t)
      (hG_cd k t) (hdt_cd k t) (hG_bd k t) (hdt_bd k t)
  obtain ⟨hg_k, hg_M⟩ := o_M_sq_of_bound hC1_nn hM_ne hkm
  obtain ⟨hdx_k, _⟩ := o_M_sq_of_bound hC2_nn hM_ne hkm
  obtain ⟨_, hpx_M⟩ := o_M_sq_of_bound (mul_nonneg Real.pi_pos.le hC2_nn) hM_ne hkm
  obtain ⟨_, hpv_M⟩ := o_M_sq_of_bound (show 0 ≤ 2 * Vmax ^ 3 * C2 by positivity) hM_ne hkm
  have hnu2_x : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  have hderiv_all : ∀ k t x,
      deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x =
        ∫ v : ℝ, v ^ 2 * spatialDeriv1D (gE k t) x v ∧
      deriv (fun y ↦ ∫ v in (-Vmax)..Vmax, v ^ 2 * gE k t y v) x =
        ∫ v in (-Vmax)..Vmax, v ^ 2 * spatialDeriv1D (gE k t) x v ∧
      AEStronglyMeasurable (spatialDeriv1D (gE k t) x) volume := by
    intro k t x
    let G : ℝ × ℝ → ℝ := fun p ↦ gE k t p.1 p.2
    have hG1 : ContDiff ℝ 1 G := (hG_cd k t).of_le (by decide)
    have hGx_cd : ContDiff ℝ 1 (dirDeriv1 G (1, 0)) :=
      contDiff_fderiv_dir (m := 1) ((hG_cd k t).of_le (by decide)) (1, 0)
    have hgx_eq : ∀ y w, spatialDeriv1D (gE k t) y w = dirDeriv1 G (1, 0) (y, w) := fun y w ↦ by
      rw [spatialDeriv1D_apply]; exact (hasDerivAt_prod_x hG1 y w).deriv
    have hgx_c : Continuous (fun p : ℝ × ℝ ↦ spatialDeriv1D (gE k t) p.1 p.2) := by
      convert hGx_cd.continuous using 1; ext ⟨y, w⟩; exact hgx_eq y w
    have hdiff : ∀ y w, HasDerivAt (fun z ↦ gE k t z w) (spatialDeriv1D (gE k t) y w) y :=
      fun y w ↦ by rw [hgx_eq y w]; exact hasDerivAt_prod_x hG1 y w
    have hG_m : ∀ y, AEStronglyMeasurable (gE k t y) volume := fun y ↦
      ((hG_cd k t).continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hgx_m : AEStronglyMeasurable (spatialDeriv1D (gE k t) x) volume :=
      (hgx_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hG_b : ∀ w, (1 + w ^ 2) ^ 2 * |gE k t x w| ≤ Bg := fun w ↦
      weighted_pow_down (by decide : 2 ≤ 4)
        ((mul_le_mul_of_nonneg_left (abs_le_norm_iteratedFDeriv0 G (x, w)) (by positivity)).trans
          (hG_bd k t x w 0 (by decide)))
    have hgx_b : ∀ y w, (1 + w ^ 2) ^ 2 * |spatialDeriv1D (gE k t) y w| ≤ Bg := fun y w ↦ by
      rw [hgx_eq]
      exact weighted_pow_down (by decide : 2 ≤ 4)
        ((mul_le_mul_of_nonneg_left (abs_dirDeriv1_le hnu2_x (y, w)) (by positivity)).trans
          (hG_bd k t y w 1 (by decide)))
    have hint_G := (abs_integral_pow_mul_le_pi (hG_m x) hG_b (k := 2) le_rfl).1
    refine ⟨(hasDerivAt_integral_pow_mul_of_weighted hG_m hgx_m hdiff hgx_b (k := 2) le_rfl
      hint_G).deriv, (hasDerivAt_intervalIntegral_sq_mul (hG_cd k t).continuous hgx_c hdiff).deriv,
      hgx_m⟩
  have hw1 : ∀ w : ℝ, (1 : ℝ) ≤ (1 + w ^ 2) ^ 2 :=
    fun w ↦ one_le_pow₀ (by linarith [sq_nonneg w])
  refine ⟨2 * C1, by positivity, 2 * C2, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hg_k] with k hk t x v
    exact (hall k t).1 x v |>.trans hk
  · intro ε hε
    filter_upwards [hg_M ε hε] with k hk t x v
    exact (le_mul_of_one_le_left (abs_nonneg _) (hw1 v)).trans ((hall k t).1 x v |>.trans hk)
  · filter_upwards [hdx_k] with k hk t x v
    exact (hall k t).2 x v |>.trans hk
  · filter_upwards [hdx_k] with k hk t x
    obtain ⟨hd, _, hm⟩ := hderiv_all k t x
    rw [hd]
    calc |∫ v : ℝ, v ^ 2 * spatialDeriv1D (gE k t) x v|
        ≤ Real.pi * (2 * C2 * |kappa k|) :=
          (abs_integral_pow_mul_le_pi hm (fun w ↦ (hall k t).2 x w |>.trans hk)
            (k := 2) le_rfl).2
      _ = Real.pi * (2 * C2) * |kappa k| := by ring
  · intro ε hε
    filter_upwards [hpx_M ε hε] with k hk t x
    obtain ⟨hd, _, hm⟩ := hderiv_all k t x
    rw [hd]
    have hbd := (abs_integral_pow_mul_le_pi hm (fun w ↦ (hall k t).2 x w) (k := 2) le_rfl).2
    exact hbd.trans ((by ring : Real.pi * (C2 * (|kappa k| + (|kappa k| / |M k|) ^ 2)) =
      Real.pi * C2 * (|kappa k| + (|kappa k| / |M k|) ^ 2)).trans_le hk)
  · filter_upwards [hdx_k] with k hk t x
    obtain ⟨_, hd, _⟩ := hderiv_all k t x
    rw [hd]
    have hpt : ∀ w ∈ Set.Icc (-Vmax) Vmax, |spatialDeriv1D (gE k t) x w| ≤ 2 * C2 * |kappa k| :=
      fun w _ ↦ (le_mul_of_one_le_left (abs_nonneg _) (hw1 w)).trans ((hall k t).2 x w |>.trans hk)
    exact (abs_intervalIntegral_sq_mul_le hV hpt).trans_eq (by ring)
  · intro ε hε
    filter_upwards [hpv_M ε hε] with k hk t x
    obtain ⟨_, hd, _⟩ := hderiv_all k t x
    rw [hd]
    have hpt : ∀ w ∈ Set.Icc (-Vmax) Vmax,
        |spatialDeriv1D (gE k t) x w| ≤ C2 * (|kappa k| + (|kappa k| / |M k|) ^ 2) :=
      fun w _ ↦ (le_mul_of_one_le_left (abs_nonneg _) (hw1 w)).trans ((hall k t).2 x w)
    exact (abs_intervalIntegral_sq_mul_le hV hpt).trans ((by ring :
      2 * Vmax ^ 3 * (C2 * (|kappa k| + (|kappa k| / |M k|) ^ 2)) =
      2 * Vmax ^ 3 * C2 * (|kappa k| + (|kappa k| / |M k|) ^ 2)).trans_le hk)

/-- Homogeneous collisional relaxation solution `h(t) = g_0 exp(-(ν/κ) t)` solving
`κ ∂_t h + ν h = 0`, `h(0) = g_0` on the initial layer timescale `t ~ κ / ν`. -/
theorem initial_layer_compatibility_1d {kappa nu g0 : ℝ} (hkap : kappa ≠ 0) (t : ℝ) :
    let h : ℝ → ℝ := fun τ ↦ g0 * Real.exp (-(nu / kappa) * τ)
    h 0 = g0 ∧ kappa * deriv h t + nu * h t = 0 := by
  intro h
  refine ⟨by simp [h], ?_⟩
  have harg : HasDerivAt (fun τ ↦ -(nu / kappa) * τ) (-(nu / kappa)) t := by
    have hd := (hasDerivAt_id t).const_mul (-(nu / kappa))
    simpa [mul_comm] using hd
  have hd : HasDerivAt h (g0 * (Real.exp (-(nu / kappa) * t) * -(nu / kappa))) t :=
    harg.exp.const_mul g0
  rw [hd.deriv]; dsimp only [h]; field_simp [hkap]; ring

/-- Lower bound on `|∂_t g_e|` from the microscopic balance equation:
`(ν_ee |g_e| - |κ| (|T(g_e)| / |M| + |Σ|)) / |κ| ≤ |∂_t g_e|`. -/
theorem ill_prepared_dt_blowup {M kappa nuEE g dtG Th sig : ℝ}
    (hM : M ≠ 0) (hkap : kappa ≠ 0) (hnu : 0 ≤ nuEE)
    (hbal : nuEE * g + kappa * dtG - (kappa / M) * Th = -kappa * sig) :
    (nuEE * |g| - |kappa| * (|Th| / |M| + |sig|)) / |kappa| ≤ |dtG| := by
  have hka : 0 < |kappa| := abs_pos.mpr hkap
  have hMa : 0 < |M| := abs_pos.mpr hM
  have heq : nuEE * g = -kappa * dtG + (kappa / M) * Th - kappa * sig := by linarith
  have htri : |nuEE * g| ≤ |kappa| * |dtG| + |kappa| * (|Th| / |M| + |sig|) := by
    rw [heq]
    calc |-kappa * dtG + (kappa / M) * Th - kappa * sig|
        ≤ |-kappa * dtG| + |(kappa / M) * Th| + |kappa * sig| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |kappa| * |dtG| + |kappa| * (|Th| / |M| + |sig|) := by
          simp only [abs_mul, abs_neg, abs_div]; ring
  rw [abs_mul, abs_of_nonneg hnu] at htri
  rw [div_le_iff₀ hka]; linarith

/-- Divergence `|∂_t g_k| → ∞` for ill-prepared initial data `|g_k| ≥ c0 > 0` as `κ_k → 0`
whenever `ν_ee,k ≥ ν_* > 0` and `|T_k| / |M_k| + |Σ_k| ≤ B` uniformly. -/
theorem ill_prepared_dt_blowup_tendsto {nuStar c0 B : ℝ} (hnu_pos : 0 < nuStar)
    (hc0_pos : 0 < c0) {M kappa nuEE g dtG Th sig : ℕ → ℝ}
    (hM : ∀ k, M k ≠ 0) (hkap_ne : ∀ k, kappa k ≠ 0) (hkap0 : Tendsto kappa atTop (𝓝 0))
    (hnu : ∀ k, nuStar ≤ nuEE k)
    (hbal : ∀ k, nuEE k * g k + kappa k * dtG k - (kappa k / M k) * Th k = -(kappa k) * sig k)
    (hc0 : ∀ k, c0 ≤ |g k|) (hB : ∀ k, |Th k| / |M k| + |sig k| ≤ B) :
    Tendsto (fun k ↦ |dtG k|) atTop atTop := by
  have hlow : ∀ k, (nuStar * c0) / |kappa k| - B ≤ |dtG k| := fun k ↦ by
    have hk_pos : 0 < |kappa k| := abs_pos.mpr (hkap_ne k)
    have h1 := ill_prepared_dt_blowup (hM k) (hkap_ne k) (hnu_pos.le.trans (hnu k)) (hbal k)
    have h2 : nuStar * c0 ≤ nuEE k * |g k| := mul_le_mul (hnu k) (hc0 k) hc0_pos.le
      (hnu_pos.le.trans (hnu k))
    have h3 : (nuStar * c0 - |kappa k| * B) / |kappa k| ≤
        (nuEE k * |g k| - |kappa k| * (|Th k| / |M k| + |sig k|)) / |kappa k| :=
      div_le_div_of_nonneg_right (sub_le_sub h2 (mul_le_mul_of_nonneg_left (hB k) hk_pos.le))
        hk_pos.le
    calc (nuStar * c0) / |kappa k| - B = (nuStar * c0 - |kappa k| * B) / |kappa k| := by
          field_simp [hk_pos.ne']
      _ ≤ _ := h3.trans h1
  have ht : Tendsto (fun k ↦ |kappa k|) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [abs_zero] using hkap0.abs,
      Eventually.of_forall fun k ↦ abs_pos.mpr (hkap_ne k)⟩
  have hi : Tendsto (fun k ↦ (|kappa k|)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp ht
  exact tendsto_atTop_mono hlow (by
    simpa [div_eq_mul_inv, sub_eq_add_neg] using
      (Filter.Tendsto.const_mul_atTop (mul_pos hnu_pos hc0_pos) hi).atTop_add
        (tendsto_const_nhds (x := -B)))

/-- Non-degenerate 1D profile witness with spatially varying `u(x) = sin x`, `microSigma1D ≠ 0`,
`microSource1D ≠ 0`, exact zero moments `HasZeroMoments1D g`, and nonzero kinetic pressure gradient
`∂_x ⟨v^2 g⟩ ≠ 0`. -/
theorem microSource1D_nontrivial_witness :
    let u : ℝ → ℝ := Real.sin
    let g : ℝ → ℝ → ℝ → ℝ := fun _ x v ↦ (2 + Real.sin x) * ((v ^ 2 - 1) * maxwellian1D 1 0 1 v)
    microSigma1D 1 1 1 (u 0) (deriv u 0) 0 ≠ 0 ∧
      microSource1D 1 1 1 (u 0) 0 (deriv u 0) 0 ≠ 0 ∧
      HasZeroMoments1D g ∧
      deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * g 0 y v) 0 ≠ 0 := by
  intro u g
  have hdu0 : deriv u 0 = 1 := by
    change deriv Real.sin 0 = 1
    simp [(Real.hasDerivAt_sin 0).deriv]
  have hsig : microSigma1D 1 1 1 (u 0) (deriv u 0) 0 ≠ 0 := by
    rw [microSigma1D_apply, hdu0]
    simp only [u, Real.sin_zero, mul_zero, sub_zero, ne_eq, zero_pow two_ne_zero]
    have hm := (maxwellian1D_pos zero_lt_one zero_lt_one 0 0).ne'
    intro h0
    have h1 : (1 / 1 : ℝ) * (0 - 1) * maxwellian1D 1 0 1 0 = -maxwellian1D 1 0 1 0 := by ring
    exact hm (by linarith)
  have hsrc : microSource1D 1 1 1 (u 0) 0 (deriv u 0) 0 ≠ 0 := by
    rw [microSource1D_eq_sigma 1 zero_lt_one one_ne_zero]
    simpa using hsig
  let φ : ℝ → ℝ := fun v ↦ (v ^ 2 - 1) * maxwellian1D 1 0 1 v
  have hφ_i0 : Integrable φ volume := by
    have h := (integrable_pow_mul_maxwellian1D 1 0 zero_lt_one 2).sub
      (integrable_maxwellian1D 1 0 zero_lt_one)
    exact h.congr (Eventually.of_forall fun _ ↦ by dsimp only [φ, Pi.sub_apply]; ring)
  have hφ_i1 : Integrable (fun w ↦ w * φ w) volume := by
    have h := (integrable_pow_mul_maxwellian1D 1 0 zero_lt_one 3).sub
      ((integrable_pow_mul_maxwellian1D 1 0 zero_lt_one 1).congr
        (Eventually.of_forall fun _ ↦ by simp only [pow_one]; rfl))
    exact h.congr (Eventually.of_forall fun _ ↦ by dsimp only [φ, Pi.sub_apply]; ring)
  have hw := maxwellianProj1D_microProfile_witness zero_lt_one zero_lt_one 0
  simp only [sub_zero, mul_one, one_pow] at hw
  have hmom := (maxwellianProj1D_eq_zero_iff_moments zero_lt_one zero_lt_one 0 hφ_i0 hφ_i1).mp hw.1
  have hzm : HasZeroMoments1D g := (hasZeroMoments1D_iff g).mpr ⟨fun t x ↦ by
    rw [show (fun v ↦ g t x v) = fun v ↦ (2 + Real.sin x) * φ v from rfl,
      integral_const_mul, hmom.1, mul_zero], fun t x ↦ by
    rw [show (fun v ↦ v * g t x v) = fun v ↦ (2 + Real.sin x) * (v * φ v) from
      funext fun _ ↦ by dsimp only [g, φ]; ring, integral_const_mul, hmom.2, mul_zero]⟩
  have hpress : (fun y ↦ ∫ v : ℝ, v ^ 2 * g 0 y v) = fun y ↦ (2 + Real.sin y) * 2 := by
    funext y
    rw [show (fun v ↦ v ^ 2 * g 0 y v) = fun v ↦ (2 + Real.sin y) * (v ^ 2 * φ v) from
      funext fun _ ↦ by dsimp only [g, φ]; ring, integral_const_mul, hw.2.2.1]
  have hd_p : deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * g 0 y v) 0 = 2 := by
    rw [hpress]
    have hsin : HasDerivAt (fun y ↦ (2 + Real.sin y) * 2) (Real.cos 0 * 2) 0 :=
      (((hasDerivAt_const 0 (2 : ℝ)).add (Real.hasDerivAt_sin 0)).congr_deriv
        (by simp)).mul_const 2
    simp [hsin.deriv]
  exact ⟨hsig, hsrc, hzm, by rw [hd_p]; norm_num⟩

end MainEstimate

end Papers.arxiv_2608_07197
