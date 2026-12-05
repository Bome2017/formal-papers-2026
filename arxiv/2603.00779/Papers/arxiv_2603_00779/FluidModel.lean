module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogna Jaszczak-Dyka, Łukasz Płociniczak,
   "A Unified Model for Blood and Lymph Flow with Coupled Nonsmooth Biochemical Dynamics",
   arXiv:2603.00779, https://arxiv.org/abs/2603.00779. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_00779.CylindricalFlow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Leading-Order Lubrication Approximation and Fourth-Order Radius PDE

Formalization of Section 2.3 of Jaszczak-Dyka and Płociniczak,
*A Unified Model for Blood and Lymph Flow with Coupled Nonsmooth Biochemical Dynamics*
(`arXiv:2603.00779v1`), building on `Papers.«arxiv-2603.00779».CylindricalFlow`.

## Main declarations

1. **Leading-order lubrication model (`ε = 0`)**: `SatisfiesLeadingLubrication`,
   `SatisfiesLeadingLubrication_def`, and `satisfiesLeadingLubrication_iff_scaledZero`.
2. **Parabolic Poiseuille velocity profile**: `poiseuilleAxialVel`, `poiseuilleAxialVel_wall`,
   `poiseuilleAxialVel_hasDerivAt`, `poiseuilleAxialVel_centerline`,
   `poiseuilleAxialVel_solves_ode`, `poiseuilleAxialVel_unique`, and `integral_poiseuilleAxialVel`.
3. **Leibniz differentiation and moving-boundary mass conservation**:
   `hasDerivAt_intervalIntegral_upper` and `movingBoundary_mass_conservation`.
4. **Fourth-order nonlinear dispersive radius PDE and endpoint BCs**:
   `scaledPressure_dx_eq`, `leadingOrderRadiusPDE_of_poiseuille`,
   `leadingOrderRadiusPDE_from_lubrication`, `SatisfiesLeadingOrderRadiusBC`,
   `leadingOrderRadiusBC_dx2_eq`, `satisfiesLeadingOrderRadiusBC_iff_expanded`,
   `expProfile_solves_leadingOrderRadiusPDE`, and `expProfile_satisfiesLeadingOrderRadiusBC`.

## Source correspondence

- Specification source: `main.tex` (`arXiv:2603.00779v1`),
  Section 2.3.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_00779

open Filter MeasureTheory Metric Set Topology
open scoped Interval

/-! ### 1. Leading-Order Lubrication Model and Parabolic Poiseuille Profile -/

/-- Leading-order lubrication system (`ε = 0`): `p_x = (1/r)(r u_r)_r`, `p_r = 0`,
`u_x + (1/r)(r v)_r = 0`, guarded by positive radius `0 < R x t` and classical differentiability of
all occurring derivatives. -/
def SatisfiesLeadingLubrication (Ω : Set (ℝ × ℝ))
    (u v p : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t, (x, t) ∈ Ω → 0 < R x t) ∧
  (∀ x t, (x, t) ∈ Ω → ∀ r, 0 < r → r < R x t →
    DifferentiableAt ℝ (fun s ↦ u s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ u x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ dr u x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ s * dr u x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ v x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ s * v x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ p s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ p x t s) r ∧
    dx p x t r = (1 / r) * deriv (fun s ↦ s * dr u x t s) r ∧
    dr p x t r = 0 ∧
    dx u x t r + (1 / r) * deriv (fun s ↦ s * v x t s) r = 0)

theorem SatisfiesLeadingLubrication_def (Ω : Set (ℝ × ℝ))
    (u v p : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) :
    SatisfiesLeadingLubrication Ω u v p R ↔
      (∀ x t, (x, t) ∈ Ω → 0 < R x t) ∧
      (∀ x t, (x, t) ∈ Ω → ∀ r, 0 < r → r < R x t →
        DifferentiableAt ℝ (fun s ↦ u s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ u x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ dr u x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ s * dr u x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ v x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ s * v x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ p s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ p x t s) r ∧
        dx p x t r = (1 / r) * deriv (fun s ↦ s * dr u x t s) r ∧
        dr p x t r = 0 ∧
        dx u x t r + (1 / r) * deriv (fun s ↦ s * v x t s) r = 0) := Iff.rfl

/-- Setting `ε = 0` in `SatisfiesScaledCylindricalNS` recovers `SatisfiesLeadingLubrication` under
smoothness of the higher-order terms whose coefficients vanish at `ε = 0`. -/
theorem satisfiesLeadingLubrication_iff_scaledZero (Re : ℝ) {Ω : Set (ℝ × ℝ)}
    {u v p : ℝ → ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    (h_reg : ∀ x t, (x, t) ∈ Ω → ∀ r, 0 < r → r < R x t →
      DifferentiableAt ℝ (fun s ↦ u x s r) t ∧
      DifferentiableAt ℝ (fun s ↦ dx u s t r) x ∧
      DifferentiableAt ℝ (fun s ↦ v x s r) t ∧
      DifferentiableAt ℝ (fun s ↦ v s t r) x ∧
      DifferentiableAt ℝ (fun s ↦ dx v s t r) x ∧
      DifferentiableAt ℝ (fun s ↦ dr v x t s) r) :
    SatisfiesScaledCylindricalNS 0 Re Ω u v p R ↔ SatisfiesLeadingLubrication Ω u v p R := by
  rw [SatisfiesScaledCylindricalNS_def, SatisfiesLeadingLubrication_def]
  constructor
  · rintro ⟨hR_pos, hNS⟩
    refine ⟨hR_pos, fun x t hxt r hr0 hrR ↦ ?_⟩
    obtain ⟨_, d2, _, d4, d5, d6, _, _, _, d10, _, d12, d13, d14, e1, e2, e3⟩ :=
      hNS x t hxt r hr0 hrR
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero] at e1 e2
    exact ⟨d2, d4, d5, d6, d10, d12, d13, d14, by linarith, by linarith, e3⟩
  · rintro ⟨hR_pos, hLub⟩
    refine ⟨hR_pos, fun x t hxt r hr0 hrR ↦ ?_⟩
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := h_reg x t hxt r hr0 hrR
    obtain ⟨d2, d4, d5, d6, d10, d12, d13, d14, e1, e2, e3⟩ := hLub x t hxt r hr0 hrR
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    exact ⟨r1, d2, r2, d4, d5, d6, r3, r4, r5, d10, r6, d12, d13, d14,
      by linarith, by linarith, e3⟩

/-- Poiseuille parabolic axial velocity profile `u(r) = -(p_x / 4) * R^2 * (1 - (r / R)^2)`. -/
def poiseuilleAxialVel (px R r : ℝ) : ℝ := -(px / 4) * R ^ 2 * (1 - (r / R) ^ 2)

@[simp, grind =]
theorem poiseuilleAxialVel_apply (px R r : ℝ) :
    poiseuilleAxialVel px R r = -(px / 4) * R ^ 2 * (1 - (r / R) ^ 2) := rfl

/-- Poiseuille profile satisfies no-slip `u(R) = 0` at `r = R` for `R ≠ 0`. -/
theorem poiseuilleAxialVel_wall (px : ℝ) {R : ℝ} (hR : R ≠ 0) :
    poiseuilleAxialVel px R R = 0 := by
  rw [poiseuilleAxialVel_apply, div_self hR, one_pow, sub_self, mul_zero]

/-- Exact radial derivative `HasDerivAt (poiseuilleAxialVel px R) (px * r / 2) r` for `R ≠ 0`. -/
theorem poiseuilleAxialVel_hasDerivAt (px : ℝ) {R : ℝ} (hR : R ≠ 0) (r : ℝ) :
    HasDerivAt (poiseuilleAxialVel px R) (px * r / 2) r := by
  have hfun : poiseuilleAxialVel px R = fun s ↦ -(px / 4) * (R ^ 2 - s ^ 2) := by
    ext s; rw [poiseuilleAxialVel_apply]; field_simp
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ ↦ R ^ 2 - s ^ 2) (0 - 2 * r) r := by
    simpa using (hasDerivAt_const r (R ^ 2)).fun_sub (hasDerivAt_pow 2 r)
  convert hd.const_mul (-(px / 4)) using 1; ring

/-- Poiseuille profile satisfies centerline symmetry `u_r(0) = 0`. -/
theorem poiseuilleAxialVel_centerline (px R : ℝ) :
    deriv (poiseuilleAxialVel px R) 0 = 0 := by
  by_cases hR : R = 0
  · subst hR
    have h0 : poiseuilleAxialVel px 0 = fun _ ↦ 0 := by ext r; simp [poiseuilleAxialVel_apply]
    rw [h0, deriv_const]
  · rw [(poiseuilleAxialVel_hasDerivAt px hR 0).deriv, mul_zero, zero_div]

/-- Poiseuille profile solves `(1 / r) * ∂_r (r * u_r) = p_x` for `R ≠ 0` and `r ≠ 0`. -/
theorem poiseuilleAxialVel_solves_ode (px : ℝ) {R r : ℝ} (hR : R ≠ 0) (hr : r ≠ 0) :
    (1 / r) * deriv (fun s ↦ s * deriv (poiseuilleAxialVel px R) s) r = px := by
  have hfun : (fun s ↦ s * deriv (poiseuilleAxialVel px R) s) = fun s ↦ (px / 2) * s ^ 2 := by
    ext s; rw [(poiseuilleAxialVel_hasDerivAt px hR s).deriv]; ring
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ ↦ (px / 2) * s ^ 2) ((px / 2) * (2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_mul (px / 2)
  rw [hd.deriv]; field_simp

/-- Uniqueness of the Poiseuille radial velocity profile on `[0, R]` among profiles solving
`(1 / r) * ∂_r (r * u_r) = p_x` on `(0, R)` with `u(R) = 0` and `lim_{r → 0+} r u_r(r) = 0`. -/
theorem poiseuilleAxialVel_unique {px R : ℝ} (hR : 0 < R) {U : ℝ → ℝ}
    (hU_cont : ContinuousOn U (Set.Icc 0 R))
    (hU_diff : ∀ r ∈ Set.Ioo 0 R, DifferentiableAt ℝ U r)
    (hU_ode : ∀ r ∈ Set.Ioo 0 R, HasDerivAt (fun s ↦ s * deriv U s) (r * px) r)
    (hU_zero : Tendsto (fun r ↦ r * deriv U r) (𝓝[>] 0) (𝓝 0))
    (hU_wall : U R = 0) :
    ∀ r ∈ Set.Icc 0 R, U r = poiseuilleAxialVel px R r := by
  let g : ℝ → ℝ := fun s ↦ s * deriv U s - px * s ^ 2 / 2
  have hg_deriv : ∀ y ∈ Set.Ioo 0 R, HasDerivAt g 0 y := by
    intro y hy
    have h2 : HasDerivAt (fun s : ℝ ↦ px * s ^ 2 / 2) (y * px) y := by
      convert ((hasDerivAt_pow 2 y).const_mul px).div_const 2 using 1; ring
    simpa [g] using (hU_ode y hy).fun_sub h2
  have hg_const : ∀ x ∈ Set.Ioo 0 R, ∀ y ∈ Set.Ioo 0 R, g x = g y :=
    fun x hx y hy ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hg_deriv z hz).deriv) hx hy
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa [g] using hU_zero.sub
      (((continuous_id.pow 2).const_mul px |>.div_const 2).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
  have hg_zero : ∀ r ∈ Set.Ioo 0 R, g r = 0 := by
    intro r hr
    have hconst_tendsto : Tendsto g (𝓝[>] 0) (𝓝 (g r)) :=
      tendsto_const_nhds.congr'
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hR) fun s hs ↦ hg_const r hr s hs)
    exact tendsto_nhds_unique hconst_tendsto hg_lim
  let W : ℝ → ℝ := fun r ↦ U r - poiseuilleAxialVel px R r
  have hW_deriv : ∀ r ∈ Set.Ioo 0 R, HasDerivAt W 0 r := by
    intro r hr
    have hgr := hg_zero r hr
    have hUr : deriv U r = px * r / 2 := by
      have hmul : r * deriv U r = r * (px * r / 2) := by dsimp [g] at hgr; linarith
      exact mul_left_cancel₀ hr.1.ne' hmul
    simpa [W, hUr] using
      (hU_diff r hr).hasDerivAt.fun_sub (poiseuilleAxialVel_hasDerivAt px hR.ne' r)
  have hW_const : ∀ x ∈ Set.Ioo 0 R, ∀ y ∈ Set.Ioo 0 R, W x = W y :=
    fun x hx y hy ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz ↦ (hW_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hW_deriv z hz).deriv) hx hy
  have hW_cont : ContinuousOn W (Set.Icc 0 R) := hU_cont.sub
    (fun r _ ↦ (poiseuilleAxialVel_hasDerivAt px hR.ne' r).continuousAt.continuousWithinAt)
  have hWR : W R = 0 := by
    rw [show W R = U R - poiseuilleAxialVel px R R from rfl, hU_wall,
      poiseuilleAxialVel_wall px hR.ne', sub_self]
  have hW_zero_Ioo : ∀ r ∈ Set.Ioo 0 R, W r = 0 := by
    intro r hr
    have ht1 : Tendsto W (𝓝[<] R) (𝓝 (W r)) :=
      tendsto_const_nhds.congr'
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hR) fun s hs ↦ hW_const r hr s hs)
    have ht2 : Tendsto W (𝓝[<] R) (𝓝 (W R)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hR]
      exact (hW_cont R ⟨hR.le, le_rfl⟩).mono_left (nhdsWithin_mono R Ioo_subset_Icc_self)
    exact (tendsto_nhds_unique ht1 ht2).trans hWR
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · have ht1 : Tendsto W (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hR) fun s hs ↦ (hW_zero_Ioo s hs).symm)
    have ht2 : Tendsto W (𝓝[>] 0) (𝓝 (W 0)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
      exact (hW_cont 0 ⟨le_rfl, hR.le⟩).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    exact sub_eq_zero.mp (tendsto_nhds_unique ht2 ht1)
  · rcases eq_or_lt_of_le hr.2 with rfl | hrR
    · exact sub_eq_zero.mp hWR
    · exact sub_eq_zero.mp (hW_zero_Ioo r ⟨hr0, hrR⟩)

/-- Exact radial flux integral `∫ r in 0..R, r * poiseuilleAxialVel px R r = -px * R^4 / 16`. -/
theorem integral_poiseuilleAxialVel (px R : ℝ) :
    ∫ r in (0 : ℝ)..R, r * poiseuilleAxialVel px R r = -px * R ^ 4 / 16 := by
  by_cases hR : R = 0
  · subst hR; simp
  · let F : ℝ → ℝ := fun r ↦ -(px / 4) * (R ^ 2 / 2 * r ^ 2 - r ^ 4 / 4)
    have hF : ∀ r ∈ [[(0 : ℝ), R]], HasDerivAt F (r * poiseuilleAxialVel px R r) r := by
      intro r _
      have h1 : HasDerivAt (fun s : ℝ ↦ R ^ 2 / 2 * s ^ 2 - s ^ 4 / 4)
          (R ^ 2 / 2 * (2 * r) - (4 * r ^ 3) / 4) r := by
        simpa using ((hasDerivAt_pow 2 r).const_mul (R ^ 2 / 2)).fun_sub
          ((hasDerivAt_pow 4 r).div_const 4)
      have h_eq : -(px / 4) * (R ^ 2 / 2 * (2 * r) - (4 * r ^ 3) / 4) =
          r * poiseuilleAxialVel px R r := by rw [poiseuilleAxialVel_apply]; field_simp
      rw [← h_eq]; exact h1.const_mul (-(px / 4))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (ContinuousOn.intervalIntegrable (fun r _ ↦ (continuous_id.continuousAt.mul
        (poiseuilleAxialVel_hasDerivAt px hR r).continuousAt).continuousWithinAt))]
    dsimp [F]; ring

/-! ### 2. Leibniz Differentiation and Moving-Boundary Mass Conservation -/

/-- Leibniz differentiation under the integral sign for a moving upper limit
`x ↦ ∫ r in a..R x, f x r`, assuming `a` and `R x₀` lie inside `[0, M]` with `R x₀ < M`. -/
theorem hasDerivAt_intervalIntegral_upper
    {f fx : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {a M x₀ R' : ℝ} {u : Set ℝ}
    (hu : u ∈ 𝓝 x₀) (ha0 : 0 ≤ a) (haR : a ≤ R x₀) (hRx₀_pos : 0 < R x₀) (hRM : R x₀ < M)
    (hR : HasDerivAt R R' x₀)
    (hf_cont : ContinuousOn f.uncurry (u ×ˢ Set.Icc 0 M))
    (hfx_cont : ContinuousOn fx.uncurry (u ×ˢ Set.Icc 0 M))
    (h_deriv : ∀ x ∈ u, ∀ r ∈ Set.Icc 0 M, HasDerivAt (fun y ↦ f y r) (fx x r) x) :
    HasDerivAt (fun x ↦ ∫ r in a..R x, f x r)
      (f x₀ (R x₀) * R' + ∫ r in a..R x₀, fx x₀ r) x₀ := by
  have haM : a ≤ M := haR.trans hRM.le
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hu
  set δ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  have h_cball_sub : Metric.closedBall x₀ δ ⊆ u :=
    (Metric.closedBall_subset_ball (half_lt_self hε_pos)).trans hε_sub
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ δ).prod isCompact_Icc).exists_bound_of_continuousOn
    (hfx_cont.mono (Set.prod_mono h_cball_sub Subset.rfl))
  set B' := max B 0
  have hB'_nonneg : 0 ≤ B' := le_max_right B 0
  have h_mvt : ∀ x ∈ Metric.closedBall x₀ δ, ∀ r ∈ Set.Icc 0 M,
      ‖f x r - f x₀ r‖ ≤ B' * ‖x - x₀‖ := fun x hx r hr ↦
    (convex_closedBall x₀ δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy ↦ (h_deriv y (h_cball_sub hy) r hr).hasDerivWithinAt)
      (fun y hy ↦ (hB (y, r) ⟨hy, hr⟩).trans (le_max_left B 0))
      (mem_closedBall_self hδ_pos.le) hx
  have hint_f : ∀ x ∈ Metric.closedBall x₀ δ, ∀ u₁ u₂,
      u₁ ∈ Set.Icc 0 M → u₂ ∈ Set.Icc 0 M → IntervalIntegrable (f x) volume u₁ u₂ :=
    fun x hx u₁ u₂ hu₁ hu₂ ↦ ContinuousOn.intervalIntegrable
      (hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun r hr ↦ ⟨h_cball_sub hx, uIcc_subset_Icc hu₁ hu₂ hr⟩))
  have h_fixed : HasDerivAt (fun x ↦ ∫ r in a..R x₀, f x r) (∫ r in a..R x₀, fx x₀ r) x₀ := by
    have hIcc_sub : [[a, R x₀]] ⊆ Set.Icc 0 M := uIcc_subset_Icc ⟨ha0, haM⟩ ⟨hRx₀_pos.le, hRM.le⟩
    have hfx_slice : ContinuousOn (fx x₀) [[a, R x₀]] :=
      hfx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun r hr ↦ ⟨h_cball_sub (mem_closedBall_self hδ_pos.le), hIcc_sub hr⟩)
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds x₀ hδ_pos)
      (Eventually.mono (Metric.closedBall_mem_nhds x₀ hδ_pos) fun x hx ↦ by
        rw [uIoc_of_le haR]
        exact (hint_f x hx a (R x₀) ⟨ha0, haM⟩ ⟨hRx₀_pos.le, hRM.le⟩).aestronglyMeasurable)
      (hint_f x₀ (mem_closedBall_self hδ_pos.le) a (R x₀) ⟨ha0, haM⟩ ⟨hRx₀_pos.le, hRM.le⟩)
      (ContinuousOn.intervalIntegrable hfx_slice).aestronglyMeasurable_restrict_uIoc
      (Eventually.of_forall fun r hr x hx ↦
        (hB (x, r) ⟨hx, hIcc_sub (uIoc_subset_uIcc hr)⟩).trans (le_max_left B 0))
      (intervalIntegrable_const (c := B'))
      (Eventually.of_forall fun r hr x hx ↦
        h_deriv x (h_cball_sub hx) r (hIcc_sub (uIoc_subset_uIcc hr)))).2
  have h_nhds_M : Set.Icc 0 M ∈ 𝓝 (R x₀) := Icc_mem_nhds hRx₀_pos hRM
  have h_ftc : HasDerivAt (fun x ↦ ∫ r in R x₀..R x, f x₀ r) (f x₀ (R x₀) * R') x₀ := by
    have hf0_cont : ContinuousOn (f x₀) (Set.Ioo 0 M) :=
      hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun r hr ↦ ⟨h_cball_sub (mem_closedBall_self hδ_pos.le), Ioo_subset_Icc_self hr⟩)
    exact (intervalIntegral.integral_hasDerivAt_right
      (hint_f x₀ (mem_closedBall_self hδ_pos.le) (R x₀) (R x₀) ⟨hRx₀_pos.le, hRM.le⟩
        ⟨hRx₀_pos.le, hRM.le⟩)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hf0_cont (R x₀)
        (mem_Ioo.mpr ⟨hRx₀_pos, hRM⟩))
      (hf0_cont.continuousAt (Ioo_mem_nhds hRx₀_pos hRM))).comp x₀ hR
  let E : ℝ → ℝ := fun x ↦ ∫ r in R x₀..R x, (f x r - f x₀ r)
  have h_err : HasDerivAt E 0 x₀ := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨C, hC⟩ := hR.isBigO_sub.bound
    set C' := max C 0
    set K := B' * C' + 1
    have hK_pos : 0 < K := by positivity
    have h_small : ∀ᶠ x in 𝓝 x₀, ‖x - x₀‖ < c / K :=
      Metric.eventually_nhds_iff.mpr ⟨c / K, div_pos hc hK_pos,
        fun y hy ↦ by simpa [Real.dist_eq] using hy⟩
    filter_upwards [Metric.closedBall_mem_nhds x₀ hδ_pos, hR.continuousAt.tendsto h_nhds_M, hC,
      h_small] with x hx hRx hCR hxs
    have hEx₀ : E x₀ = 0 := by simp [E]
    rw [hEx₀, sub_zero, smul_zero, sub_zero]
    have h_int_le : ‖E x‖ ≤ (B' * ‖x - x₀‖) * ‖R x - R x₀‖ := by
      simpa [E, Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (fun r hr ↦ h_mvt x hx r (uIcc_subset_Icc ⟨hRx₀_pos.le, hRM.le⟩ hRx (uIoc_subset_uIcc hr)))
    have hCR' : ‖R x - R x₀‖ ≤ C' * ‖x - x₀‖ :=
      hCR.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
    have h4 : K * ‖x - x₀‖ ≤ c := (le_div_iff₀' hK_pos).mp hxs.le
    have hBCK : B' * C' * ‖x - x₀‖ ≤ K * ‖x - x₀‖ :=
      mul_le_mul_of_nonneg_right (by change B' * C' ≤ B' * C' + 1; linarith) (norm_nonneg _)
    calc ‖E x‖ ≤ B' * ‖x - x₀‖ * ‖R x - R x₀‖ := h_int_le
      _ ≤ B' * ‖x - x₀‖ * (C' * ‖x - x₀‖) :=
          mul_le_mul_of_nonneg_left hCR' (mul_nonneg hB'_nonneg (norm_nonneg _))
      _ = (B' * C' * ‖x - x₀‖) * ‖x - x₀‖ := by ring
      _ ≤ (K * ‖x - x₀‖) * ‖x - x₀‖ :=
          mul_le_mul_of_nonneg_right hBCK (norm_nonneg _)
      _ ≤ c * ‖x - x₀‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  have h_ev : (fun x ↦ (∫ r in a..R x₀, f x r) + (∫ r in R x₀..R x, f x₀ r) + E x) =ᶠ[𝓝 x₀]
      (fun x ↦ ∫ r in a..R x, f x r) := by
    filter_upwards [Metric.closedBall_mem_nhds x₀ hδ_pos,
      hR.continuousAt.tendsto h_nhds_M] with x hx hRx
    have h1 := hint_f x hx a (R x₀) ⟨ha0, haM⟩ ⟨hRx₀_pos.le, hRM.le⟩
    have h2 := hint_f x hx (R x₀) (R x) ⟨hRx₀_pos.le, hRM.le⟩ hRx
    have h3 := hint_f x₀ (mem_closedBall_self hδ_pos.le) (R x₀) (R x) ⟨hRx₀_pos.le, hRM.le⟩ hRx
    have h_sub_int := intervalIntegral.integral_sub h2 h3
    have h_adj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    change (∫ r in a..R x₀, f x r) + (∫ r in R x₀..R x, f x₀ r) +
      ∫ r in R x₀..R x, (f x r - f x₀ r) = _; linarith
  convert ((h_fixed.fun_add h_ftc).fun_add h_err).congr_of_eventuallyEq h_ev.symm using 1; ring

/-- Moving-boundary radial mass conservation `R * R_t + ∂_x (∫ r in 0..R, r * u) = 0` derived
from cylindrical continuity `u_x + (1/r)(r v)_r = 0` and the kinematic boundary condition. -/
theorem movingBoundary_mass_conservation
    {u v : ℝ → ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ} {x₀ t₀ M : ℝ} {ux : Set ℝ}
    (hux : ux ∈ 𝓝 x₀) (hR_pos : 0 < R x₀ t₀) (hRM : R x₀ t₀ < M)
    (hRx : HasDerivAt (fun x ↦ R x t₀) (dx2 R x₀ t₀) x₀)
    (hu_cont : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 t₀ q.2) (ux ×ˢ Set.Icc 0 M))
    (hux_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dx u q.1 t₀ q.2) (ux ×ˢ Set.Icc 0 M))
    (hu_deriv : ∀ x ∈ ux, ∀ r ∈ Set.Icc 0 M, HasDerivAt (fun y ↦ u y t₀ r) (dx u x t₀ r) x)
    (hv_cont : ContinuousOn (fun r ↦ v x₀ t₀ r) (Set.Icc 0 (R x₀ t₀)))
    (hv_deriv : ∀ r ∈ Set.Ioo 0 (R x₀ t₀), DifferentiableAt ℝ (fun s ↦ s * v x₀ t₀ s) r)
    (h_cont_eq : ∀ r ∈ Set.Ioo 0 (R x₀ t₀),
      dx u x₀ t₀ r + (1 / r) * deriv (fun s ↦ s * v x₀ t₀ s) r = 0)
    (h_kin : dt2 R x₀ t₀ + u x₀ t₀ (R x₀ t₀) * dx2 R x₀ t₀ = v x₀ t₀ (R x₀ t₀)) :
    R x₀ t₀ * dt2 R x₀ t₀ + deriv (fun x ↦ ∫ r in (0 : ℝ)..R x t₀, r * u x t₀ r) x₀ = 0 := by
  have h_leibniz := hasDerivAt_intervalIntegral_upper
    (f := fun x r ↦ r * u x t₀ r) (fx := fun x r ↦ r * dx u x t₀ r)
    hux le_rfl hR_pos.le hR_pos hRM hRx
    (continuousOn_snd.fun_mul hu_cont) (continuousOn_snd.fun_mul hux_cont)
    (fun x hx r hr ↦ (hu_deriv x hx r hr).const_mul r)
  have h_eq : Set.EqOn (fun r ↦ r * dx u x₀ t₀ r)
      (fun r ↦ -deriv (fun s ↦ s * v x₀ t₀ s) r) (Set.Ioo 0 (R x₀ t₀)) := by
    intro r hr
    have hc := congrArg (fun z ↦ r * z) (h_cont_eq r hr)
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hr.1.ne', one_mul, mul_zero] at hc; linarith
  have hint1 : IntervalIntegrable (fun r ↦ r * dx u x₀ t₀ r) volume 0 (R x₀ t₀) :=
    ContinuousOn.intervalIntegrable (continuous_id.continuousOn.mul
      (hux_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun r hr ↦ ⟨mem_of_mem_nhds hux,
          uIcc_subset_Icc ⟨le_rfl, hR_pos.le.trans hRM.le⟩ ⟨hR_pos.le, hRM.le⟩ hr⟩)))
  have hint2 : IntervalIntegrable (fun r ↦ deriv (fun s ↦ s * v x₀ t₀ s) r) volume 0 (R x₀ t₀) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le,
      integrableOn_Ioc_iff_integrableOn_Ioo] at hint1
    exact hint1.neg.congr_fun
      (fun r hr ↦ by change -(r * dx u x₀ t₀ r) = _; linarith [h_eq hr]) measurableSet_Ioo
  have h_int_rv : ∫ r in (0 : ℝ)..R x₀ t₀, deriv (fun s ↦ s * v x₀ t₀ s) r =
      R x₀ t₀ * v x₀ t₀ (R x₀ t₀) := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR_pos.le
      (continuous_id.continuousOn.mul hv_cont) (fun r hr ↦ (hv_deriv r hr).hasDerivAt) hint2
  have h_ftc : ∫ r in (0 : ℝ)..R x₀ t₀, r * dx u x₀ t₀ r = -(R x₀ t₀ * v x₀ t₀ (R x₀ t₀)) := by
    have h_int_eq : ∫ r in (0 : ℝ)..R x₀ t₀, r * dx u x₀ t₀ r =
        ∫ r in (0 : ℝ)..R x₀ t₀, -deriv (fun s ↦ s * v x₀ t₀ s) r := by
      simp_rw [intervalIntegral.integral_of_le hR_pos.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h_eq
    rw [h_int_eq, intervalIntegral.integral_neg, h_int_rv]
  rw [h_leibniz.deriv, h_ftc]; linear_combination R x₀ t₀ * h_kin

/-! ### 3. Fourth-Order Dispersive Radius PDE and Boundary Conditions -/

/-- Axial pressure gradient `p_x = τ * φ'(R) * R_x - σ * (R_x * R_xx + R * R_xxx)` from the
scaled constitutive law. -/
theorem scaledPressure_dx_eq
    {c₀ τ σ : ℝ} {φ : ℝ → ℝ} {p : ℝ → ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ} {x₀ t₀ r₀ : ℝ}
    (hp_eq : ∀ᶠ x in 𝓝 x₀, p x t₀ r₀ = c₀ + τ * φ (R x t₀) - σ * R x t₀ * dxx2 R x t₀)
    (hφ : DifferentiableAt ℝ φ (R x₀ t₀))
    (hR1 : HasDerivAt (fun x ↦ R x t₀) (dx2 R x₀ t₀) x₀)
    (hR3 : HasDerivAt (fun x ↦ dxx2 R x t₀) (dxxx2 R x₀ t₀) x₀) :
    dx p x₀ t₀ r₀ =
      τ * deriv φ (R x₀ t₀) * dx2 R x₀ t₀ -
        σ * (dx2 R x₀ t₀ * dxx2 R x₀ t₀ + R x₀ t₀ * dxxx2 R x₀ t₀) := by
  have h1 : HasDerivAt (fun x ↦ c₀ + τ * φ (R x t₀))
      (τ * (deriv φ (R x₀ t₀) * dx2 R x₀ t₀)) x₀ := by
    simpa using ((hφ.hasDerivAt.comp x₀ hR1).const_mul τ).const_add c₀
  have h2 : HasDerivAt (fun x ↦ σ * R x t₀ * dxx2 R x t₀)
      (σ * (dx2 R x₀ t₀ * dxx2 R x₀ t₀ + R x₀ t₀ * dxxx2 R x₀ t₀)) x₀ := by
    have hfun : (fun x ↦ σ * R x t₀ * dxx2 R x t₀) = fun x ↦ σ * (R x t₀ * dxx2 R x t₀) := by
      ext x; ring
    rw [hfun]; exact (hR1.fun_mul hR3).const_mul σ
  have hsub := (h1.fun_sub h2).congr_of_eventuallyEq hp_eq
  rw [dx_apply, hsub.deriv]; ring

/-- Fourth-order dispersive radius PDE
`R * R_t = (1 / 16) * ∂_x (R^4 * (τ * φ'(R) * R_x - σ * R_x * R_xx - σ * R * R_xxx))`
derived from moving-boundary mass conservation, Poiseuille velocity, and scaled constitutive law. -/
theorem leadingOrderRadiusPDE_of_poiseuille
    {τ σ : ℝ} {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ} {x₀ t₀ : ℝ}
    (h_mass : R x₀ t₀ * dt2 R x₀ t₀ +
      deriv (fun y ↦ ∫ r in (0 : ℝ)..R y t₀, r * u y t₀ r) x₀ = 0)
    (h_pois : ∀ᶠ x in 𝓝 x₀, ∀ r ∈ Set.Icc 0 (R x t₀),
      u x t₀ r = poiseuilleAxialVel
        (τ * deriv φ (R x t₀) * dx2 R x t₀ -
          σ * (dx2 R x t₀ * dxx2 R x t₀ + R x t₀ * dxxx2 R x t₀))
        (R x t₀) r)
    (hR_nonneg : ∀ᶠ x in 𝓝 x₀, 0 ≤ R x t₀) :
    R x₀ t₀ * dt2 R x₀ t₀ =
      (1 / 16 : ℝ) * deriv (fun x ↦ R x t₀ ^ 4 *
        (τ * deriv φ (R x t₀) * dx2 R x t₀ -
          σ * dx2 R x t₀ * dxx2 R x t₀ - σ * R x t₀ * dxxx2 R x t₀)) x₀ := by
  have h_int_ev : (fun x ↦ ∫ r in (0 : ℝ)..R x t₀, r * u x t₀ r) =ᶠ[𝓝 x₀]
      (fun x ↦ -(1 / 16 : ℝ) * (R x t₀ ^ 4 *
        (τ * deriv φ (R x t₀) * dx2 R x t₀ -
          σ * dx2 R x t₀ * dxx2 R x t₀ - σ * R x t₀ * dxxx2 R x t₀))) := by
    filter_upwards [h_pois, hR_nonneg] with x hx hx0
    have hcongr : ∫ r in (0 : ℝ)..R x t₀, r * u x t₀ r =
        ∫ r in (0 : ℝ)..R x t₀, r * poiseuilleAxialVel
          (τ * deriv φ (R x t₀) * dx2 R x t₀ -
            σ * (dx2 R x t₀ * dxx2 R x t₀ + R x t₀ * dxxx2 R x t₀))
          (R x t₀) r :=
      intervalIntegral.integral_congr (fun r hr ↦ by rw [uIcc_of_le hx0] at hr; rw [hx r hr])
    rw [hcongr, integral_poiseuilleAxialVel]; ring
  rw [h_int_ev.deriv_eq, deriv_const_mul_field] at h_mass; linarith

/-- Full derivation of the fourth-order dispersive radius PDE directly from the leading-order
lubrication PDEs, axial wall no-slip, kinematic boundary condition, and scaled constitutive law. -/
theorem leadingOrderRadiusPDE_from_lubrication
    {c₀ τ σ M x₀ t₀ : ℝ} {ux : Set ℝ} {φ : ℝ → ℝ}
    {u v p : ℝ → ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    (hux : ux ∈ 𝓝 x₀)
    (hR_pos : ∀ x ∈ ux, 0 < R x t₀) (hRM : R x₀ t₀ < M)
    (hR1 : ∀ x ∈ ux, HasDerivAt (fun y ↦ R y t₀) (dx2 R x t₀) x)
    (hR3 : ∀ x ∈ ux, HasDerivAt (fun y ↦ dxx2 R y t₀) (dxxx2 R x t₀) x)
    (hφ : ∀ x ∈ ux, DifferentiableAt ℝ φ (R x t₀))
    (hu_cont : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 t₀ q.2) (ux ×ˢ Set.Icc 0 M))
    (hux_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dx u q.1 t₀ q.2) (ux ×ˢ Set.Icc 0 M))
    (hu_deriv : ∀ x ∈ ux, ∀ r ∈ Set.Icc 0 M, HasDerivAt (fun y ↦ u y t₀ r) (dx u x t₀ r) x)
    (hu_r_diff : ∀ x ∈ ux, ∀ r ∈ Set.Ioo 0 (R x t₀), DifferentiableAt ℝ (u x t₀) r)
    (hur_cont : ∀ x ∈ ux, ContinuousOn (dr u x t₀) (Set.Icc 0 (R x t₀)))
    (hur_deriv : ∀ x ∈ ux, ∀ r ∈ Set.Ioo 0 (R x t₀),
      DifferentiableAt ℝ (fun s ↦ s * dr u x t₀ s) r)
    (hv_cont : ContinuousOn (v x₀ t₀) (Set.Icc 0 (R x₀ t₀)))
    (hv_deriv : ∀ r ∈ Set.Ioo 0 (R x₀ t₀), DifferentiableAt ℝ (fun s ↦ s * v x₀ t₀ s) r)
    (h_lub : ∀ x ∈ ux, SatisfiesLeadingLubrication {(x, t₀)} u v p R)
    (h_wall : ∀ x ∈ ux, u x t₀ (R x t₀) = 0)
    (h_kin : dt2 R x₀ t₀ + u x₀ t₀ (R x₀ t₀) * dx2 R x₀ t₀ = v x₀ t₀ (R x₀ t₀))
    (h_const : ∀ x ∈ ux, ∀ r, 0 < r → r < R x t₀ →
      p x t₀ r = c₀ + τ * φ (R x t₀) - σ * R x t₀ * dxx2 R x t₀) :
    R x₀ t₀ * dt2 R x₀ t₀ =
      (1 / 16 : ℝ) * deriv (fun x ↦ R x t₀ ^ 4 *
        (τ * deriv φ (R x t₀) * dx2 R x t₀ -
          σ * dx2 R x t₀ * dxx2 R x t₀ - σ * R x t₀ * dxxx2 R x t₀)) x₀ := by
  obtain ⟨u₀, hu₀_sub, hu₀_open, hx₀_u₀⟩ := _root_.mem_nhds_iff.mp hux
  have hx₀_mem : x₀ ∈ ux := hu₀_sub hx₀_u₀
  have h_mass := movingBoundary_mass_conservation hux (hR_pos x₀ hx₀_mem) hRM
    (hR1 x₀ hx₀_mem) hu_cont hux_cont hu_deriv hv_cont hv_deriv
    (fun r hr ↦ by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, h_c⟩ := (h_lub x₀ hx₀_mem).2 x₀ t₀ rfl r hr.1 hr.2
      exact h_c) h_kin
  have h_pois : ∀ᶠ x in 𝓝 x₀, ∀ r ∈ Set.Icc 0 (R x t₀),
      u x t₀ r = poiseuilleAxialVel
        (τ * deriv φ (R x t₀) * dx2 R x t₀ -
          σ * (dx2 R x t₀ * dxx2 R x t₀ + R x t₀ * dxxx2 R x t₀))
        (R x t₀) r := by
    filter_upwards [hu₀_open.mem_nhds hx₀_u₀,
      (hR1 x₀ hx₀_mem).continuousAt.tendsto (Iio_mem_nhds hRM)] with x hxu₀ hRxM
    have hx : x ∈ ux := hu₀_sub hxu₀
    set px_val := τ * deriv φ (R x t₀) * dx2 R x t₀ -
      σ * (dx2 R x t₀ * dxx2 R x t₀ + R x t₀ * dxxx2 R x t₀)
    have hU_ode : ∀ r ∈ Set.Ioo 0 (R x t₀),
        HasDerivAt (fun s ↦ s * deriv (u x t₀) s) (r * px_val) r := by
      intro r hr
      have hp_ev : ∀ᶠ y in 𝓝 x, p y t₀ r = c₀ + τ * φ (R y t₀) - σ * R y t₀ * dxx2 R y t₀ := by
        filter_upwards [hu₀_open.mem_nhds hxu₀,
          (hR1 x hx).continuousAt.tendsto (Ioi_mem_nhds hr.2)] with y hy hyr
        exact h_const y (hu₀_sub hy) r hr.1 hyr
      have h_dxp : dx p x t₀ r = px_val :=
        scaledPressure_dx_eq hp_ev (hφ x hx) (hR1 x hx) (hR3 x hx)
      have h_lub_m : dx p x t₀ r = (1 / r) * deriv (fun s ↦ s * dr u x t₀ s) r := by
        obtain ⟨_, _, _, _, _, _, _, _, h_m, _, _⟩ := (h_lub x hx).2 x t₀ rfl r hr.1 hr.2
        exact h_m
      have h_d : deriv (fun s ↦ s * dr u x t₀ s) r = r * px_val := by
        have hm := congrArg (fun z ↦ r * z) h_lub_m
        rw [← mul_assoc, mul_one_div_cancel hr.1.ne', one_mul, h_dxp] at hm; exact hm.symm
      have hd : HasDerivAt (fun s ↦ s * deriv (u x t₀) s) (deriv (fun s ↦ s * dr u x t₀ s) r) r :=
        (hur_deriv x hx r hr).hasDerivAt
      rwa [h_d] at hd
    have hU_zero : Tendsto (fun r ↦ r * deriv (u x t₀) r) (𝓝[>] 0) (𝓝 0) := by
      have hcont0 : Tendsto (fun r ↦ r * dr u x t₀ r)
          (𝓝[Set.Ioo 0 (R x t₀)] 0) (𝓝 (0 * dr u x t₀ 0)) :=
        ((continuous_id.continuousWithinAt).mul
          (hur_cont x hx 0 ⟨le_rfl, (hR_pos x hx).le⟩)).mono_left
          (nhdsWithin_mono 0 Ioo_subset_Icc_self)
      rw [nhdsWithin_Ioo_eq_nhdsGT (hR_pos x hx), zero_mul] at hcont0
      exact hcont0
    exact poiseuilleAxialVel_unique (hR_pos x hx)
      (hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun r hr ↦ ⟨hx, hr.1, hr.2.trans hRxM.le⟩))
      (hu_r_diff x hx) hU_ode hU_zero (h_wall x hx)
  exact leadingOrderRadiusPDE_of_poiseuille h_mass h_pois
    (Eventually.mono hux (fun x hx ↦ (hR_pos x hx).le))

/-- Leading-order boundary conditions at the vessel endpoints `x ∈ {0, 1}` prescribing the radius
`R(x, t) = R_{1,2}(t)` and axial pressure gradient
`τ * φ'(R(x, t)) * R_x(x, t) - σ * (R * R_xx)_x(x, t) = (p_x)_{1,2}(t)`, guarded by
differentiability of `φ` at `R x t` and up to third-order axial differentiability of `R`. -/
def SatisfiesLeadingOrderRadiusBC (τ σ : ℝ) (φ : ℝ → ℝ) (R : ℝ → ℝ → ℝ)
    (R₀ R₁ px₀ px₁ : ℝ → ℝ) : Prop :=
  ∀ x ∈ ({0, 1} : Set ℝ), ∀ t : ℝ,
    DifferentiableAt ℝ φ (R x t) ∧
    DifferentiableAt ℝ (fun a ↦ R a t) x ∧
    DifferentiableAt ℝ (fun a ↦ dx2 R a t) x ∧
    DifferentiableAt ℝ (fun a ↦ dxx2 R a t) x ∧
    DifferentiableAt ℝ (fun a ↦ R a t * dxx2 R a t) x ∧
    R x t = (if x = 0 then R₀ t else R₁ t) ∧
    τ * deriv φ (R x t) * dx2 R x t - σ * dx2 (fun a b ↦ R a b * dxx2 R a b) x t =
      (if x = 0 then px₀ t else px₁ t)

theorem SatisfiesLeadingOrderRadiusBC_def (τ σ : ℝ) (φ : ℝ → ℝ) (R : ℝ → ℝ → ℝ)
    (R₀ R₁ px₀ px₁ : ℝ → ℝ) :
    SatisfiesLeadingOrderRadiusBC τ σ φ R R₀ R₁ px₀ px₁ ↔
      ∀ x ∈ ({0, 1} : Set ℝ), ∀ t : ℝ,
        DifferentiableAt ℝ φ (R x t) ∧
        DifferentiableAt ℝ (fun a ↦ R a t) x ∧
        DifferentiableAt ℝ (fun a ↦ dx2 R a t) x ∧
        DifferentiableAt ℝ (fun a ↦ dxx2 R a t) x ∧
        DifferentiableAt ℝ (fun a ↦ R a t * dxx2 R a t) x ∧
        R x t = (if x = 0 then R₀ t else R₁ t) ∧
        τ * deriv φ (R x t) * dx2 R x t - σ * dx2 (fun a b ↦ R a b * dxx2 R a b) x t =
          (if x = 0 then px₀ t else px₁ t) := Iff.rfl

/-- Product-rule expansion `(R * R_xx)_x = R_x * R_xx + R * R_xxx` at `(x, t)`. -/
theorem leadingOrderRadiusBC_dx2_eq {R : ℝ → ℝ → ℝ} {x t : ℝ}
    (hR1 : HasDerivAt (fun a ↦ R a t) (dx2 R x t) x)
    (hR3 : HasDerivAt (fun a ↦ dxx2 R a t) (dxxx2 R x t) x) :
    dx2 (fun a b ↦ R a b * dxx2 R a b) x t =
      dx2 R x t * dxx2 R x t + R x t * dxxx2 R x t := by
  rw [dx2_apply]
  exact (hR1.fun_mul hR3).deriv

/-- Equivalence between `SatisfiesLeadingOrderRadiusBC` and its expanded form in terms of
`R_x * R_xx + R * R_xxx` under explicit endpoint regularity hypotheses. -/
theorem satisfiesLeadingOrderRadiusBC_iff_expanded {τ σ : ℝ} {φ : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    {R₀ R₁ px₀ px₁ : ℝ → ℝ}
    (hφ : ∀ x ∈ ({0, 1} : Set ℝ), ∀ t : ℝ, DifferentiableAt ℝ φ (R x t))
    (hR1 : ∀ x ∈ ({0, 1} : Set ℝ), ∀ t : ℝ, HasDerivAt (fun a ↦ R a t) (dx2 R x t) x)
    (hR2 : ∀ x ∈ ({0, 1} : Set ℝ), ∀ t : ℝ, DifferentiableAt ℝ (fun a ↦ dx2 R a t) x)
    (hR3 : ∀ x ∈ ({0, 1} : Set ℝ), ∀ t : ℝ, HasDerivAt (fun a ↦ dxx2 R a t) (dxxx2 R x t) x) :
    SatisfiesLeadingOrderRadiusBC τ σ φ R R₀ R₁ px₀ px₁ ↔
      ∀ x ∈ ({0, 1} : Set ℝ), ∀ t : ℝ,
        R x t = (if x = 0 then R₀ t else R₁ t) ∧
        τ * deriv φ (R x t) * dx2 R x t -
          σ * (dx2 R x t * dxx2 R x t + R x t * dxxx2 R x t) =
          (if x = 0 then px₀ t else px₁ t) := by
  rw [SatisfiesLeadingOrderRadiusBC_def]
  constructor
  · intro h x hx t
    obtain ⟨_, _, _, _, _, hreq, hbc⟩ := h x hx t
    rw [leadingOrderRadiusBC_dx2_eq (hR1 x hx t) (hR3 x hx t)] at hbc
    exact ⟨hreq, hbc⟩
  · intro h x hx t
    obtain ⟨hreq, hbc⟩ := h x hx t
    refine ⟨hφ x hx t, (hR1 x hx t).differentiableAt, hR2 x hx t, (hR3 x hx t).differentiableAt,
      ((hR1 x hx t).fun_mul (hR3 x hx t)).differentiableAt, hreq, ?_⟩
    rwa [leadingOrderRadiusBC_dx2_eq (hR1 x hx t) (hR3 x hx t)]

/-- Non-constant exponential steady solution `R(x, t) = exp(κ x)` (`κ = √(τ / σ)`) of the
fourth-order dispersive radius PDE under quadratic power-law compliance `φ(z) = z^2 - 1`. -/
theorem expProfile_solves_leadingOrderRadiusPDE {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    let κ := Real.sqrt (τ / σ)
    let R : ℝ → ℝ → ℝ := fun x _ ↦ Real.exp (κ * x)
    ∀ x t, R x t * dt2 R x t =
      (1 / 16 : ℝ) * deriv (fun y ↦ R y t ^ 4 *
        (τ * deriv (powerLawCompliance 2) (R y t) * dx2 R y t -
          σ * dx2 R y t * dxx2 R y t - σ * R y t * dxxx2 R y t)) x := by
  intro κ R x t
  have hκ2 : κ ^ 2 = τ / σ := Real.sq_sqrt (div_pos hτ hσ).le
  have h_dx : ∀ y, dx2 R y t = κ * R y t := fun y ↦ by
    rw [dx2_apply]; exact (by simpa [mul_comm] using ((hasDerivAt_id y).const_mul κ).exp :
      HasDerivAt (fun s ↦ Real.exp (κ * s)) (κ * Real.exp (κ * y)) y).deriv
  have h_dxx : ∀ y, dxx2 R y t = κ ^ 2 * R y t := fun y ↦ by
    have hfun : (fun s ↦ dx2 R s t) = fun s ↦ κ * R s t := funext h_dx
    rw [dxx2_apply, dx2_apply, hfun, deriv_const_mul_field, ← dx2_apply, h_dx]; ring
  have h_dxxx : ∀ y, dxxx2 R y t = κ ^ 3 * R y t := fun y ↦ by
    have hfun : (fun s ↦ dxx2 R s t) = fun s ↦ κ ^ 2 * R s t := funext h_dxx
    rw [dxxx2_apply, dx2_apply, hfun, deriv_const_mul_field, ← dx2_apply, h_dx]; ring
  have h_dφ : ∀ y, deriv (powerLawCompliance 2) (R y t) = 2 * R y t := fun y ↦ by
    have hfun : powerLawCompliance 2 = fun z : ℝ ↦ z ^ 2 - 1 := by
      ext z; norm_num [powerLawCompliance_apply]
    rw [hfun, (by simpa using (hasDerivAt_pow 2 (R y t)).sub_const 1 :
      HasDerivAt (fun z : ℝ ↦ z ^ 2 - 1) (2 * R y t) (R y t)).deriv]
  have h_zero : (fun y ↦ R y t ^ 4 *
      (τ * deriv (powerLawCompliance 2) (R y t) * dx2 R y t -
        σ * dx2 R y t * dxx2 R y t - σ * R y t * dxxx2 R y t)) = fun _ ↦ 0 := by
    ext y; rw [h_dφ y, h_dx y, h_dxx y, h_dxxx y]
    have hbracket : τ * (2 * R y t) * (κ * R y t) -
        σ * (κ * R y t) * (κ ^ 2 * R y t) - σ * R y t * (κ ^ 3 * R y t) =
        2 * κ * R y t ^ 2 * (τ - σ * κ ^ 2) := by ring
    rw [hbracket, hκ2]; field_simp; ring
  rw [dt2_apply, deriv_const, h_zero, deriv_const, mul_zero, mul_zero]

/-- The steady exponential solution `R(x, t) = exp(√(τ / σ) * x)` satisfies
`SatisfiesLeadingOrderRadiusBC` on `{0, 1}` with zero prescribed pressure gradients and
endpoint radii `1` and `exp(√(τ / σ))`. -/
theorem expProfile_satisfiesLeadingOrderRadiusBC {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    let κ := Real.sqrt (τ / σ)
    let R : ℝ → ℝ → ℝ := fun x _ ↦ Real.exp (κ * x)
    SatisfiesLeadingOrderRadiusBC τ σ (powerLawCompliance 2) R
      (fun _ ↦ 1) (fun _ ↦ Real.exp κ) (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro κ R
  have hκ2 : κ ^ 2 = τ / σ := Real.sq_sqrt (div_pos hτ hσ).le
  have h_dx : ∀ y t, dx2 R y t = κ * R y t := fun y t ↦ by
    rw [dx2_apply]; exact (by simpa [mul_comm] using ((hasDerivAt_id y).const_mul κ).exp :
      HasDerivAt (fun s ↦ Real.exp (κ * s)) (κ * Real.exp (κ * y)) y).deriv
  have h_dxx : ∀ y t, dxx2 R y t = κ ^ 2 * R y t := fun y t ↦ by
    have hfun : (fun s ↦ dx2 R s t) = fun s ↦ κ * R s t := funext (fun s ↦ h_dx s t)
    rw [dxx2_apply, dx2_apply, hfun, deriv_const_mul_field, ← dx2_apply, h_dx]; ring
  have h_dxxx : ∀ y t, dxxx2 R y t = κ ^ 3 * R y t := fun y t ↦ by
    have hfun : (fun s ↦ dxx2 R s t) = fun s ↦ κ ^ 2 * R s t := funext (fun s ↦ h_dxx s t)
    rw [dxxx2_apply, dx2_apply, hfun, deriv_const_mul_field, ← dx2_apply, h_dx]; ring
  have hR1_all : ∀ x t, HasDerivAt (fun a ↦ R a t) (dx2 R x t) x := fun x t ↦ by
    rw [h_dx]
    have hlin : HasDerivAt (fun s : ℝ ↦ κ * s) κ x := by
      simpa [mul_comm] using (hasDerivAt_id x).const_mul κ
    convert hlin.exp using 1
    simp [R, mul_comm]
  have hφ : ∀ x ∈ ({0, 1} : Set ℝ), ∀ t : ℝ,
      DifferentiableAt ℝ (powerLawCompliance 2) (R x t) := fun x _ t ↦ by
    have hfun : powerLawCompliance 2 = fun z : ℝ ↦ z ^ 2 - 1 := by
      ext z; norm_num [powerLawCompliance_apply]
    rw [hfun]
    exact ((hasDerivAt_pow 2 (R x t)).sub_const 1).differentiableAt
  have hR1 : ∀ x ∈ ({0, 1} : Set ℝ), ∀ t : ℝ, HasDerivAt (fun a ↦ R a t) (dx2 R x t) x :=
    fun x _ t ↦ hR1_all x t
  have hR2 : ∀ x ∈ ({0, 1} : Set ℝ), ∀ t : ℝ, DifferentiableAt ℝ (fun a ↦ dx2 R a t) x :=
    fun x _ t ↦ by
      have hfun : (fun s ↦ dx2 R s t) = fun s ↦ κ * R s t := funext (fun s ↦ h_dx s t)
      rw [hfun]
      exact ((hR1_all x t).const_mul κ).differentiableAt
  have hR3 : ∀ x ∈ ({0, 1} : Set ℝ), ∀ t : ℝ, HasDerivAt (fun a ↦ dxx2 R a t) (dxxx2 R x t) x :=
    fun x _ t ↦ by
      have hfun : (fun s ↦ dxx2 R s t) = fun s ↦ κ ^ 2 * R s t := funext (fun s ↦ h_dxx s t)
      rw [hfun, h_dxxx]
      convert (hR1_all x t).const_mul (κ ^ 2) using 1
      rw [h_dx]; ring
  rw [satisfiesLeadingOrderRadiusBC_iff_expanded hφ hR1 hR2 hR3]
  intro x hx t
  have h_dφ : deriv (powerLawCompliance 2) (R x t) = 2 * R x t := by
    have hfun : powerLawCompliance 2 = fun z : ℝ ↦ z ^ 2 - 1 := by
      ext z; norm_num [powerLawCompliance_apply]
    rw [hfun, (by simpa using (hasDerivAt_pow 2 (R x t)).sub_const 1 :
      HasDerivAt (fun z : ℝ ↦ z ^ 2 - 1) (2 * R x t) (R x t)).deriv]
  refine ⟨?_, ?_⟩
  · rcases hx with rfl | rfl <;> simp [R]
  · rw [h_dφ, h_dx, h_dxx, h_dxxx]
    have h_lhs : τ * (2 * R x t) * (κ * R x t) -
        σ * (κ * R x t * (κ ^ 2 * R x t) + R x t * (κ ^ 3 * R x t)) =
        2 * κ * R x t ^ 2 * (τ - σ * κ ^ 2) := by ring
    rw [h_lhs, hκ2]
    have hzero : τ - σ * (τ / σ) = 0 := by field_simp; ring
    rw [hzero, mul_zero]
    split_ifs <;> rfl

end Papers.arxiv_2603_00779

end
