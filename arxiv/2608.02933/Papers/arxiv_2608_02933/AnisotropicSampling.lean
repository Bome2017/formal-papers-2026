module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, "From Flows to
   Maps: Sampling Laws for Attractor Intensity and Bounded-Noise Escape", arXiv:2608.02933,
   https://arxiv.org/abs/2608.02933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_02933.Anisotropic
public import Papers.arxiv_2608_02933.Reachability
public import Papers.arxiv_2608_02933.Sampling

import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# First-Order Sampling Rates, Anisotropic Inward Trapping, and Gauge Sampling Laws

Factor expansions, sharp first-order sampling rates, anisotropic inward-pointing trapping, and
disturbance-body sampling laws for `arXiv:2608.02933` (*From Flows to Maps: Sampling Laws for
Attractor Intensity and Bounded-Noise Escape*).

## Main declarations

* `Papers.«arxiv-2608.02933».sampledIntensity_div_sub_isBigO_id`,
  `exists_isBigO_sq_sampledIntensity_div_sub_bounds`, `anisotropic_inward_trapping`
* `Papers.«arxiv-2608.02933».IsDisturbanceBody.gauge_intervalIntegral_le`,
  `sampledAnisotropicIntensity_bounds_of_gauge_lipschitz`, `sampledAnisotropicIntensity_bounds`,
  `tendsto_sampledAnisotropicIntensity_div`, `sampledAnisotropicIntensity_div_sub_isBigO_id`
-/

@[expose] public section
noncomputable section
open Asymptotics Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology
namespace Papers.arxiv_2608_02933

/-! ## 1. Factor Expansions and First-Order Sampling Convergence -/
section FactorExpansions
/-- Quadratic Taylor expansion $(1 + L h)^{-1} - (1 - L h + L^2 h^2) = O(h^3)$ (`L ≥ 0`). -/
theorem inv_one_add_mul_sub_quadratic_isBigO_cube {L : ℝ} (hL : 0 ≤ L) :
    (fun h : ℝ ↦ (1 + L * h)⁻¹ - (1 - L * h + L ^ 2 * h ^ 2)) =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  refine IsBigO.of_bound (L ^ 3) ?_; filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hden : 1 ≤ 1 + L * h := le_add_of_nonneg_right (mul_nonneg hL hh.le)
  have hpos : 0 < 1 + L * h := zero_lt_one.trans_le hden
  rw [show (1 + L * h)⁻¹ - (1 - L * h + L ^ 2 * h ^ 2) = -(L ^ 3 * h ^ 3) / (1 + L * h) by
    field_simp [hpos.ne']; ring, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_mul,
    abs_of_nonneg (pow_nonneg hL 3), abs_of_pos hpos]
  exact div_le_of_le_mul₀ hpos.le (by positivity) (le_mul_of_one_le_right (by positivity) hden)
/-- Quadratic Taylor expansion $\frac{e^{L h} - 1}{L h} - (1 + \frac{L h}{2} + \frac{L^2 h^2}{6}) =
O(h^3)$ (`L > 0`). -/
theorem exp_mul_sub_one_div_sub_quadratic_isBigO_cube {L : ℝ} (hL : 0 < L) :
    (fun h : ℝ ↦ (Real.exp (L * h) - 1) / (L * h) - (1 + L * h / 2 + L ^ 2 * h ^ 2 / 6))
      =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  refine IsBigO.of_bound (5 / 96 * L ^ 3) ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos zero_lt_one hL)] with h hh
  have hx0 : 0 < L * h := mul_pos hL hh.1
  have hx1 : |L * h| ≤ 1 := by rw [abs_of_pos hx0]; exact ((lt_div_iff₀' hL).mp hh.2).le
  have hexp : |Real.exp (L * h) - (1 + L * h + L ^ 2 * h ^ 2 / 2 + L ^ 3 * h ^ 3 / 6)| ≤
      (L * h) ^ 4 * (5 / 96) := by
    have h0 := Real.exp_bound hx1 (n := 4) (by decide)
    rw [show (∑ m ∈ Finset.range 4, (L * h) ^ m / (m.factorial : ℝ)) =
      1 + L * h + L ^ 2 * h ^ 2 / 2 + L ^ 3 * h ^ 3 / 6 by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num; ring,
      abs_of_pos hx0] at h0; exact h0.trans_eq (by norm_num [Nat.factorial])
  rw [show (Real.exp (L * h) - 1) / (L * h) - (1 + L * h / 2 + L ^ 2 * h ^ 2 / 6) =
    (Real.exp (L * h) - (1 + L * h + L ^ 2 * h ^ 2 / 2 + L ^ 3 * h ^ 3 / 6)) / (L * h) by
      field_simp [hL.ne', hh.1.ne']; ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hx0, abs_of_pos (pow_pos hh.1 3)]
  exact (div_le_div_of_nonneg_right hexp hx0.le).trans_eq (by field_simp [hL.ne', hh.1.ne'])
private lemma cube_isBigO_sq : (fun h : ℝ ↦ h ^ 3) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  refine IsBigO.of_bound 1 ?_; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hh.1 3),
    abs_of_pos (pow_pos hh.1 2)]; nlinarith [hh.1, hh.2]
/-- Converts two-sided step-factor bounds into a first-order `O(h)` convergence rate. -/
theorem div_sub_isBigO_id_of_step_bounds {g : ℝ → ℝ} {L μ : ℝ} (hL : 0 ≤ L) (hμ : 0 ≤ μ)
    (hbd : ∀ h > 0, h * μ / (1 + L * h) ≤ g h ∧ g h ≤ alphaStep L h μ) :
    (fun h : ℝ ↦ g h / h - μ) =O[𝓝[>] 0] id := by
  have hlow_o : (fun h : ℝ ↦ μ / (1 + L * h) - μ) =O[𝓝[>] 0] id := by
    refine IsBigO.of_bound (μ * L) ?_; filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hden : 1 ≤ 1 + L * h := le_add_of_nonneg_right (mul_nonneg hL hh.le)
    have hpos : 0 < 1 + L * h := zero_lt_one.trans_le hden
    rw [show μ / (1 + L * h) - μ = -(μ * L * h) / (1 + L * h) by field_simp [hpos.ne']; ring,
      Real.norm_eq_abs, id_eq, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg hμ hL) hh.le), abs_of_pos hpos, abs_of_pos hh]
    exact div_le_of_le_mul₀ hpos.le (by positivity) (le_mul_of_one_le_right (by positivity) hden)
  obtain ⟨c₁, hc₁⟩ := hlow_o.bound; obtain ⟨c₂, hc₂⟩ := (alphaStep_div_sub_isBigO_id hL hμ).bound
  refine IsBigO.of_bound (max c₁ c₂) ?_
  filter_upwards [self_mem_nhdsWithin, hc₁, hc₂] with h (hh : 0 < h) hb₁ hb₂
  obtain ⟨hlow, hupp⟩ := hbd h hh
  have h1 : μ / (1 + L * h) ≤ g h / h := (le_div_iff₀' hh).mpr
    ((by ring : h * (μ / (1 + L * h)) = h * μ / (1 + L * h)).trans_le hlow)
  have h2 : g h / h ≤ alphaStep L h μ / h := div_le_div_of_nonneg_right hupp hh.le
  rw [Real.norm_eq_abs] at hb₁ hb₂ ⊢; rw [abs_le]
  exact ⟨by linarith [(abs_le.mp hb₁).1,
      mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) (norm_nonneg (id h))],
    by linarith [(abs_le.mp hb₂).2,
      mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (norm_nonneg (id h))]⟩
section SampledFirstOrder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
/-- **First-order convergence of sampled intensity**: $\mu_h(A) / h - \mu(A) = O(h)$. -/
theorem sampledIntensity_div_sub_isBigO_id {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f)
    {A : Set E} (hA : IsAttractor f A) (hfin : continuousIntensityENNReal f A ≠ ⊤) :
    (fun h ↦ sampledIntensity f h A / h - continuousIntensity f A) =O[𝓝[>] 0] id :=
  div_sub_isBigO_id_of_step_bounds L.coe_nonneg (continuousIntensity_nonneg f A)
    fun _ hh ↦ sampledIntensity_bounds hf hA hfin hh
/-- **Sharp two-sided first-order remainder bracket**: $O(h^2)$ remainders $r_1, r_2$ bracketing
$\mu_h(A) / h - \mu(A)$ between $-\mu(A) L h + r_1(h)$ and $\frac{1}{2} \mu(A) L h + r_2(h)$. -/
theorem exists_isBigO_sq_sampledIntensity_div_sub_bounds {f : E → E} {L : ℝ≥0}
    (hf : LipschitzWith L f) {A : Set E} (hA : IsAttractor f A)
    (hfin : continuousIntensityENNReal f A ≠ ⊤) :
    ∃ r₁ r₂ : ℝ → ℝ, r₁ =O[𝓝[>] 0] (fun h ↦ h ^ 2) ∧ r₂ =O[𝓝[>] 0] (fun h ↦ h ^ 2) ∧
      ∀ h > 0, -continuousIntensity f A * (L : ℝ) * h + r₁ h ≤
          sampledIntensity f h A / h - continuousIntensity f A ∧
        sampledIntensity f h A / h - continuousIntensity f A ≤
          (continuousIntensity f A * (L : ℝ) / 2) * h + r₂ h := by
  let μ : ℝ := continuousIntensity f A
  let r₁ : ℝ → ℝ := fun h ↦ μ * ((1 + (L : ℝ) * h)⁻¹ - 1 + (L : ℝ) * h)
  let r₂ : ℝ → ℝ := fun h ↦ alphaStep L h μ / h - μ - (μ * (L : ℝ) / 2) * h
  have hr₁ : r₁ =O[𝓝[>] 0] (fun h ↦ h ^ 2) :=
    (((isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0)).const_mul_left ((L : ℝ) ^ 2)).add
      ((inv_one_add_mul_sub_quadratic_isBigO_cube L.coe_nonneg).trans
        cube_isBigO_sq)).const_mul_left μ |>.congr'
      (Eventually.of_forall fun h ↦ by dsimp only [r₁]; ring) EventuallyEq.rfl
  have hr₂ : r₂ =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
    rcases L.coe_nonneg.eq_or_lt with hL0 | hL_pos
    · refine IsBigO.of_bound 0 ?_; filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      simp [r₂, ← hL0, mul_div_cancel_right₀ μ hh.ne']
    · refine (((isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0)).const_mul_left ((L : ℝ) ^ 2 / 6)).add
        ((exp_mul_sub_one_div_sub_quadratic_isBigO_cube hL_pos).trans
          cube_isBigO_sq)).const_mul_left μ |>.congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      dsimp only [r₂]; rw [alphaStep_of_ne_zero hL_pos.ne']; field_simp [hL_pos.ne', hh.ne']; ring
  refine ⟨r₁, r₂, hr₁, hr₂, fun h hh ↦ ?_⟩
  obtain ⟨hlow, hupp⟩ := sampledIntensity_bounds hf hA hfin hh
  have hlow' : μ / (1 + (L : ℝ) * h) ≤ sampledIntensity f h A / h := (le_div_iff₀' hh).mpr
    ((by ring : h * (μ / (1 + (L : ℝ) * h)) = h * μ / (1 + (L : ℝ) * h)).trans_le hlow)
  have hupp' : sampledIntensity f h A / h ≤ alphaStep L h μ / h :=
    div_le_div_of_nonneg_right hupp hh.le
  have heq₁ : -μ * (L : ℝ) * h + r₁ h = μ / (1 + (L : ℝ) * h) - μ := by
    dsimp only [r₁]; rw [div_eq_mul_inv]; ring
  exact ⟨by linarith, by dsimp only [r₂]; linarith⟩
end SampledFirstOrder
end FactorExpansions

/-! ## 2. Anisotropic Inward-Pointing Trapping Criterion -/

section AnisotropicInwardTrapping
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Continuity of $h_C(n) = \sup_{c \in C} \langle n, c \rangle$ for nonempty compact `C`. -/
theorem continuous_supportFun {C : Set E} (hC_comp : IsCompact C) (hC_ne : C.Nonempty) :
    Continuous (supportFun C) := by
  obtain ⟨M, hM_sub⟩ := hC_comp.isBounded.subset_closedBall (0 : E); let K : ℝ := max M 0
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun n₁ n₂ ↦ ?_).continuous
  rw [Real.dist_eq, Real.coe_toNNReal', dist_eq_norm, abs_le]
  have hhalf : ∀ u v : E, supportFun C u - supportFun C v ≤ K * ‖u - v‖ := fun u v ↦ by
    obtain ⟨c, hc, hc_eq⟩ := exists_mem_inner_eq_supportFun hC_comp hC_ne u
    have hvc : ⟪v, c⟫_ℝ ≤ supportFun C v := inner_le_supportFun hC_comp hc v
    have hc_norm : ‖c‖ ≤ K := (mem_closedBall_zero_iff.mp (hM_sub hc)).trans (le_max_left M 0)
    calc supportFun C u - supportFun C v ≤ ⟪u - v, c⟫_ℝ := by rw [inner_sub_left]; linarith
      _ ≤ ‖u - v‖ * ‖c‖ := real_inner_le_norm (u - v) c
      _ ≤ K * ‖u - v‖ := (mul_le_mul_of_nonneg_left hc_norm (norm_nonneg _)).trans_eq (mul_comm _ _)
  exact ⟨by have h := hhalf n₂ n₁; rw [norm_sub_rev] at h; linarith, hhalf n₁ n₂⟩
private lemma defining_zero_on_frontier {B U : Set E} {g : E → ℝ} {x : E} (hU : IsOpen U)
    (hxU : x ∈ U) (hxf : x ∈ frontier B) (hg : ContDiffOn ℝ 1 g U)
    (hUB : U ∩ B = { y ∈ U | g y ≤ 0 }) : g x = 0 := by
  have hg_c : ContinuousAt g x := (hg.contDiffAt (hU.mem_nhds hxU)).continuousAt
  refine le_antisymm (by_contra fun h ↦ ?_) (by_contra fun h ↦ ?_)
  · obtain ⟨y, ⟨hyU, hy_pos⟩, hyB⟩ := mem_closure_iff_nhds.mp hxf.1 _ <|
      Filter.inter_mem (hU.mem_nhds hxU) (hg_c.preimage_mem_nhds (Ioi_mem_nhds (lt_of_not_ge h)))
    linarith [((Set.ext_iff.mp hUB y).mp ⟨hyU, hyB⟩).2, mem_Ioi.mp hy_pos]
  · exact hxf.2 <| mem_interior.mpr ⟨U ∩ g ⁻¹' Iio 0,
      fun y ⟨hyU, hy_lt⟩ ↦ ((Set.ext_iff.mp hUB y).mpr ⟨hyU, (mem_Iio.mp hy_lt).le⟩).2,
      hg.continuousOn.isOpen_inter_preimage hU isOpen_Iio, hxU, lt_of_not_ge h⟩
/-- **Anisotropic inward-pointing trajectory invariance**: if `B` has $C^1$ boundary, `C` is a
disturbance body, and $\langle n_B(x), f(x) \rangle + r h_C(n_B(x)) \le -\gamma$ on `frontier B`
(`r, γ > 0`), every `C`-controlled trajectory starting in `B` stays in `B`. -/
theorem mem_of_anisotropic_inward_trapping [CompleteSpace E] {f : E → E} (hf_cont : Continuous f)
    {B C : Set E} {r γ : ℝ} (hB_c1 : HasC1Boundary B) (hC : IsDisturbanceBody C) (hr : 0 < r)
    (hγ : 0 < γ) (hinw : ∀ x ∈ frontier B,
      ⟪outwardUnitNormal B x, f x⟫_ℝ + r * supportFun C (outwardUnitNormal B x) ≤ -γ)
    {x₀ : E} (hx₀ : x₀ ∈ B) {T : ℝ} (hT : 0 ≤ T) {u σ : ℝ → E}
    (hu : u ∈ anisotropicAdmissibleControls C r T) (hσ : IsControlledTrajectoryOn f u x₀ T σ)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) : σ t₁ ∈ B := by
  by_contra hnot; let S_stay : Set ℝ := { s ∈ Icc 0 t₁ | ∀ θ ∈ Icc 0 s, σ θ ∈ B }
  have h0_mem : (0 : ℝ) ∈ S_stay := ⟨⟨le_rfl, ht₁.1⟩, fun θ hθ ↦ by
    obtain rfl : θ = 0 := le_antisymm hθ.2 hθ.1; simpa [hσ.apply_zero] using hx₀⟩
  have hS_bdd : BddAbove S_stay := ⟨t₁, fun _ hs ↦ hs.1.2⟩; let τ : ℝ := sSup S_stay
  have hτ0 : 0 ≤ τ := le_csSup hS_bdd h0_mem
  have hτ_le : τ ≤ t₁ := csSup_le ⟨0, h0_mem⟩ fun _ hs ↦ hs.1.2
  have hσ_cont : ContinuousOn σ (Icc 0 t₁) := hσ.continuousOn.mono (Icc_subset_Icc_right ht₁.2)
  have hstay_lt : ∀ θ ∈ Ico 0 τ, σ θ ∈ B := fun θ hθ ↦
    let ⟨_, hs, hθs⟩ := (lt_csSup_iff hS_bdd ⟨0, h0_mem⟩).mp hθ.2; hs.2 θ ⟨hθ.1, hθs.le⟩
  have hστ_B : σ τ ∈ B := hτ0.eq_or_lt.elim (fun h ↦ by rw [← h, hσ.apply_zero]; exact hx₀)
    fun hτ_pos ↦ hB_c1.1.closure_subset <|
      ((hσ_cont τ ⟨hτ0, hτ_le⟩).mono (s := Ico 0 τ) fun _ h ↦ ⟨h.1, h.2.le.trans hτ_le⟩).mem_closure
        (by rw [closure_Ico hτ_pos.ne]; exact ⟨hτ0, le_rfl⟩) hstay_lt
  have hτ_mem : τ ∈ S_stay := ⟨⟨hτ0, hτ_le⟩, fun θ hθ ↦
    hθ.2.eq_or_lt.elim (· ▸ hστ_B) (fun hlt ↦ hstay_lt θ ⟨hθ.1, hlt⟩)⟩
  have hτ_lt : τ < t₁ := hτ_le.lt_of_ne fun heq ↦ hnot (heq ▸ hστ_B)
  have hz_front : σ τ ∈ frontier B := ⟨subset_closure hστ_B, fun hint ↦ by
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hσ_cont τ ⟨hτ0, hτ_le⟩).preimage_mem_nhdsWithin (isOpen_interior.mem_nhds hint))
    have hs₁_gt : τ < min t₁ (τ + δ₁ / 2) := lt_min hτ_lt (by linarith)
    refine (le_csSup hS_bdd ⟨⟨hτ0.trans hs₁_gt.le, min_le_left _ _⟩, fun θ hθ ↦ ?_⟩).not_gt hs₁_gt
    exact (le_or_gt θ τ).elim (fun hle ↦ hτ_mem.2 θ ⟨hθ.1, hle⟩) fun hgt ↦ interior_subset <|
      hball ⟨by rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
                linarith [hθ.2.trans (min_le_right _ _)], ⟨hθ.1, hθ.2.trans (min_le_left _ _)⟩⟩⟩
  obtain ⟨U, hU_open, hzU, g, hg_cd, hUB, hdf_ne⟩ := hB_c1.2.2 (σ τ) hz_front
  let w : E → E := fun y ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g y)
  have hw₀_pos : 0 < ‖w (σ τ)‖ := norm_pos_iff.mpr fun h0 ↦
    hdf_ne (by simpa [w] using congrArg (InnerProductSpace.toDual ℝ E) h0)
  have hinw_z := hinw (σ τ) hz_front
  rw [outwardUnitNormal_eq_of_defining hU_open hzU hz_front hg_cd hUB hdf_ne] at hinw_z
  let Ψ : E → ℝ := fun y ↦ (fderiv ℝ g y) (f y) + r * supportFun C (w y)
  have hΨ_neg : Ψ (σ τ) < 0 := by
    have h1 : ⟪‖w (σ τ)‖⁻¹ • w (σ τ), f (σ τ)⟫_ℝ = ‖w (σ τ)‖⁻¹ * (fderiv ℝ g (σ τ)) (f (σ τ)) := by
      simp [w, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
    have h2 := supportFun_smul_right C (inv_nonneg.mpr hw₀_pos.le) (w (σ τ))
    dsimp only [w] at h1 h2; dsimp only at hinw_z; rw [h1, h2] at hinw_z
    have hmul := mul_le_mul_of_nonneg_left hinw_z hw₀_pos.le
    rw [show ‖w (σ τ)‖ * (‖w (σ τ)‖⁻¹ * (fderiv ℝ g (σ τ)) (f (σ τ)) +
      r * (‖w (σ τ)‖⁻¹ * supportFun C (w (σ τ)))) = Ψ (σ τ) by
        dsimp only [Ψ]; field_simp [hw₀_pos.ne']] at hmul; linarith [mul_pos hw₀_pos hγ]
  have hfd_c : ContinuousOn (fderiv ℝ g) U := hg_cd.continuousOn_fderiv_of_isOpen hU_open le_rfl
  have hΨ_cont : ContinuousOn Ψ U := (isBoundedBilinearMap_apply.continuous.comp_continuousOn
    (hfd_c.prodMk hf_cont.continuousOn)).add (continuousOn_const.mul ((continuous_supportFun
      hC.isCompact hC.nonempty).comp_continuousOn
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn hfd_c)))
  obtain ⟨δ₂, hδ₂, hσ_nhds⟩ := Metric.mem_nhdsWithin_iff.mp <|
    (hσ_cont τ ⟨hτ0, hτ_le⟩).preimage_mem_nhdsWithin <| Filter.inter_mem (hU_open.mem_nhds hzU)
      ((hΨ_cont.continuousAt (hU_open.mem_nhds hzU)).preimage_mem_nhds (Iio_mem_nhds hΨ_neg))
  let s₂ : ℝ := min t₁ (τ + δ₂ / 2); have hs₂_gt : τ < s₂ := lt_min hτ_lt (by linarith)
  obtain ⟨sStar, hsStar, hnot_B⟩ : ∃ sStar ∈ Icc τ s₂, σ sStar ∉ B := by
    by_contra! hall; exact (le_csSup hS_bdd ⟨⟨hτ0.trans hs₂_gt.le, min_le_left _ _⟩, fun θ hθ ↦
      (le_or_gt θ τ).elim (fun hle ↦ hτ_mem.2 θ ⟨hθ.1, hle⟩)
        (fun hgt ↦ hall θ ⟨hgt.le, hθ.2⟩)⟩).not_gt hs₂_gt
  have hsStar_gt : τ < sStar := hsStar.1.lt_of_ne fun heq ↦ hnot_B (heq ▸ hστ_B)
  have hsub_V : ∀ θ ∈ Icc τ sStar, σ θ ∈ U ∧ Ψ (σ θ) < 0 := fun θ hθ ↦ hσ_nhds
    ⟨by rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hθ.1)]
        linarith [hθ.2.trans (hsStar.2.trans (min_le_right _ _))],
      ⟨hτ0.trans hθ.1, (hθ.2.trans hsStar.2).trans (min_le_left _ _)⟩⟩
  have hg_pos : 0 < g (σ sStar) := by_contra fun hle ↦
    hnot_B (((Set.ext_iff.mp hUB _).mpr ⟨(hsub_V sStar ⟨hsStar.1, le_rfl⟩).1, not_lt.mp hle⟩).2)
  have hg_zero : g (σ τ) = 0 := defining_zero_on_frontier hU_open hzU hz_front hg_cd hUB
  obtain ⟨-, hσ_ac0, hσ_der0⟩ := (isControlledTrajectoryOn_iff_ac hf_cont hT
    (integrableOn_of_mem_anisotropicAdmissibleControls hC hu)).mp hσ
  have hsub_t : Icc τ sStar ⊆ Icc 0 T :=
    fun _ hθ ↦ ⟨hτ0.trans hθ.1, (hθ.2.trans hsStar.2).trans ((min_le_left _ _).trans ht₁.2)⟩
  have hgσ_ac : AbsolutelyContinuousOnInterval (g ∘ σ) τ sStar :=
    (hσ_ac0.mono (by rw [uIcc_of_le hsStar_gt.le, uIcc_of_le hT]; exact hsub_t)).comp_of_contDiffAt
      fun _ ⟨θ, hθ, hθy⟩ ↦ by
        rw [uIcc_of_le hsStar_gt.le] at hθ
        exact hθy ▸ hg_cd.contDiffAt (hU_open.mem_nhds (hsub_V θ hθ).1)
  have hd_nonpos : ∀ᵐ θ ∂volume.restrict (Icc τ sStar), deriv (g ∘ σ) θ ≤ 0 := by
    have hu_bd := ae_restrict_of_ae_restrict_of_subset hsub_t
      (ae_gauge_le_of_mem_anisotropicAdmissibleControls hr.le hu)
    have hder := ae_restrict_of_ae_restrict_of_subset hsub_t hσ_der0
    rw [ae_restrict_iff' measurableSet_Icc] at hu_bd hder ⊢
    filter_upwards [hu_bd, hder] with θ hθu hθd hθ
    rw [((((hg_cd.contDiffAt (hU_open.mem_nhds (hsub_V θ hθ).1)).differentiableAt
      one_ne_zero).hasFDerivAt).comp_hasDerivAt θ (hθd hθ)).deriv, map_add]
    have hsupp : (fderiv ℝ g (σ θ)) (u θ) ≤ r * supportFun C (w (σ θ)) := by
      rw [show (fderiv ℝ g (σ θ)) (u θ) = ⟪w (σ θ), u θ⟫_ℝ by
        simp [w, InnerProductSpace.toDual_symm_apply]]
      exact hC.inner_le_mul_supportFun_of_gauge_le (hθu hθ) (w (σ θ))
    linarith [(hsub_V θ hθ).2]
  have hint_le : (g ∘ σ) sStar - (g ∘ σ) τ ≤ 0 := by
    rw [← hgσ_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := τ) (b := sStar)]
    exact intervalIntegral.integral_mono_ae_restrict hsStar_gt.le hgσ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hd_nonpos
  simp only [Function.comp_apply, hg_zero, sub_zero] at hint_le; linarith
section InwardProper
variable [ProperSpace E] {f : E → E} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f)
  {A B C : Set E} (hA : IsAttractor f A) {r γ : ℝ} (hB_comp : IsCompact B)
  (hB_c1 : HasC1Boundary B) (hAB : A ⊆ interior B) (hB_bas : B ⊆ basin f A)
  (hC : IsDisturbanceBody C) (hr : 0 < r) (hγ : 0 < γ)
include hlip hf hA hB_comp hB_c1 hAB hB_bas hC hr hγ
/-- **Anisotropic inward-pointing trapping criterion**: $\langle n_B(x), f(x) \rangle +
r h_C(n_B(x)) \le -\gamma$ on `frontier B` yields trajectory invariance,
`closure (anisotropicReachableSet f C r A) ⊆ B`, and `ofReal r ≤ anisotropicIntensityENNReal`. -/
theorem anisotropic_inward_trapping (hinw : ∀ x ∈ frontier B,
      ⟪outwardUnitNormal B x, f x⟫_ℝ + r * supportFun C (outwardUnitNormal B x) ≤ -γ) :
    (∀ x₀ ∈ B, ∀ T ≥ 0, ∀ u ∈ anisotropicAdmissibleControls C r T, ∀ σ,
      IsControlledTrajectoryOn f u x₀ T σ → ∀ s ∈ Icc 0 T, σ s ∈ B) ∧
      closure (anisotropicReachableSet f C r A) ⊆ B ∧
      CompactlyContained B (basin f A) ∧ ENNReal.ofReal r ≤ anisotropicIntensityENNReal f C A := by
  have hinv : ∀ x₀ ∈ B, ∀ T ≥ 0, ∀ u ∈ anisotropicAdmissibleControls C r T, ∀ σ,
      IsControlledTrajectoryOn f u x₀ T σ → ∀ s ∈ Icc 0 T, σ s ∈ B := fun _ hx₀ _ hT _ hu _ hσ _ ↦
    mem_of_anisotropic_inward_trapping hlip.continuous hB_c1 hC hr hγ hinw hx₀ hT hu hσ
  have hcl : closure (anisotropicReachableSet f C r A) ⊆ B := hB_c1.1.closure_subset_iff.mpr
    fun _ hz ↦ let ⟨_, ht, _, hx₀, _, hu, _, hσ, hy⟩ := mem_anisotropicReachableSet_iff.mp hz
      hy ▸ hinv _ (interior_subset (hAB hx₀)) _ ht _ hu _ hσ _ ⟨ht, le_rfl⟩
  have hcc := (compactlyContained_of_isOpen (hA.isOpen_basin hlip hf)).mpr ⟨hB_comp, hB_bas⟩
  exact ⟨hinv, hcl, hcc, ofReal_le_anisotropicIntensityENNReal hr.le ⟨B, hcc, hcl⟩⟩
/-- Real-valued anisotropic inward-pointing intensity bound `r ≤ anisotropicIntensity f C A`. -/
theorem le_anisotropicIntensity_of_inward (hfin : anisotropicIntensityENNReal f C A ≠ ⊤)
    (hinw : ∀ x ∈ frontier B,
      ⟪outwardUnitNormal B x, f x⟫_ℝ + r * supportFun C (outwardUnitNormal B x) ≤ -γ) :
    r ≤ anisotropicIntensity f C A :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (anisotropic_inward_trapping hlip hf hA hB_comp hB_c1 hAB hB_bas hC hr hγ hinw).2.2.2
end InwardProper
end AnisotropicInwardTrapping

/-! ## 3. Anisotropic Disturbance-Body Sampling Laws -/
section AnisotropicSamplingLaws
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Composition of `gauge C` with an integrable curve on `s` is integrable on `s`. -/
theorem IsDisturbanceBody.integrableOn_gauge_comp {C : Set E} (hC : IsDisturbanceBody C)
    {s : Set ℝ} {w : ℝ → E} (hw : IntegrableOn w s) : IntegrableOn (fun τ ↦ gauge C (w τ)) s := by
  obtain ⟨ρ, R, hρ, hρR, hρC, hCR⟩ := hC.exists_ball_sandwich
  refine (hw.norm.const_mul ρ⁻¹).mono' (hC.aestronglyMeasurable_gauge_comp hw.aestronglyMeasurable)
    (Eventually.of_forall fun τ ↦ ?_)
  rw [Real.norm_of_nonneg (gauge_nonneg _), inv_mul_eq_div]
  exact (gauge_bounds_of_ball_sandwich hρ hρR hρC hCR (w τ)).2
/-- **Hahn–Banach sublinear Bochner-integral inequality** for `gauge C`:
$\gamma_C\bigl(\int_0^t w(s)\,ds\bigr) \le \int_0^t \gamma_C(w(s))\,ds$. -/
theorem IsDisturbanceBody.gauge_intervalIntegral_le [CompleteSpace E] {C : Set E}
    (hC : IsDisturbanceBody C) {t : ℝ} (ht : 0 ≤ t) {w : ℝ → E} (hw : IntegrableOn w (Icc 0 t)) :
    gauge C (∫ s in 0..t, w s) ≤ ∫ s in 0..t, gauge C (w s) := by
  let z : E := ∫ s in 0..t, w s
  rcases eq_or_ne z 0 with hz0 | hzne
  · change gauge C z ≤ _; rw [hz0, gauge_zero]
    exact intervalIntegral.integral_nonneg ht fun _ _ ↦ gauge_nonneg _
  · obtain ⟨ρ, R, hρ, hρR, hρC, hCR⟩ := hC.exists_ball_sandwich
    let f₀ : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton z (gauge C z) hzne
    have hf₀_le : ∀ x : f₀.domain, f₀ x ≤ gauge C (x : E) := by
      rintro ⟨_, hx⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [show f₀ ⟨c • z, hx⟩ = c * gauge C z by
        simpa [f₀, smul_eq_mul] using LinearPMap.mkSpanSingleton'_apply z (gauge C z) _ c hx]
      exact (le_or_gt 0 c).elim (fun hc ↦ (hC.gauge_smul_of_nonneg hc z).symm.le) fun hc ↦
        (mul_nonpos_of_nonpos_of_nonneg hc.le (gauge_nonneg z)).trans (gauge_nonneg _)
    obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear f₀ (gauge C)
      (fun c hc x ↦ hC.gauge_smul_of_nonneg hc.le x) hC.gauge_add_le hf₀_le
    have hg_norm : ∀ v : E, ‖g v‖ ≤ ρ⁻¹ * ‖v‖ := fun v ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have h1 := (hg_le v).trans <|
        ((gauge_bounds_of_ball_sandwich hρ hρR hρC hCR v).2).trans_eq (div_eq_inv_mul ‖v‖ ρ)
      have h2 := (hg_le (-v)).trans <|
        ((gauge_bounds_of_ball_sandwich hρ hρR hρC hCR (-v)).2).trans_eq
          (by rw [norm_neg, div_eq_inv_mul])
      rw [map_neg] at h2; exact ⟨by linarith, h1⟩
    let ℓ : E →L[ℝ] ℝ := g.mkContinuous ρ⁻¹ hg_norm
    have hℓ_z : ℓ z = gauge C z := by
      have hmem : z ∈ f₀.domain := Submodule.mem_span_singleton_self z
      change g z = gauge C z; rw [hg_ext ⟨z, hmem⟩]
      exact LinearPMap.mkSpanSingleton'_apply_self z (gauge C z) _ hmem
    change gauge C z ≤ _; rw [← hℓ_z, ← ℓ.intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hw)]
    exact intervalIntegral.integral_mono_on ht
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (ℓ.integrable_comp hw))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (hC.integrableOn_gauge_comp hw))
      fun s _ ↦ hg_le (w s)
/-- Two-orientation gauge-Lipschitz distortion bound under
$\rho\,\overline{B_1(0)} \subseteq C \subseteq R\,\overline{B_1(0)}$ (`0 < ρ ≤ R`). -/
theorem gauge_sub_bounds_of_ball_sandwich {C : Set E} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hρC : ρ • closedBall (0 : E) 1 ⊆ C) (hCR : C ⊆ R • closedBall (0 : E) 1) {f : E → E}
    {L : ℝ≥0} (hf : LipschitzWith L f) (x y : E) :
    gauge C (f x - f y) ≤ ((L : ℝ) * (R / ρ)) * gauge C (x - y) ∧
      gauge C (f y - f x) ≤ ((L : ℝ) * (R / ρ)) * gauge C (x - y) :=
  ⟨gauge_apply_sub_le_of_lipschitzWith hρ hρR hρC hCR hf x y, by
    have hfy := (gauge_bounds_of_ball_sandwich hρ hρR hρC hCR (f y - f x)).2
    have hxy := (div_le_iff₀ (hρ.trans_le hρR)).mp
      (gauge_bounds_of_ball_sandwich hρ hρR hρC hCR (x - y)).1
    have hlip : ‖f y - f x‖ ≤ (L : ℝ) * ‖x - y‖ := by
      rw [norm_sub_rev]; simpa [dist_eq_norm] using hf.dist_le_mul x y
    calc gauge C (f y - f x) ≤ ‖f y - f x‖ / ρ := hfy
      _ ≤ ((L : ℝ) * (gauge C (x - y) * R)) / ρ :=
          div_le_div_of_nonneg_right (hlip.trans (mul_le_mul_of_nonneg_left hxy L.coe_nonneg)) hρ.le
      _ = ((L : ℝ) * (R / ρ)) * gauge C (x - y) := by ring⟩
private lemma mp_sub_Icc (T₁ T₂ : ℝ) : MeasurePreserving (fun s : ℝ ↦ s - T₁)
    (volume.restrict (Icc T₁ (T₁ + T₂))) (volume.restrict (Icc 0 T₂)) := by
  have hpre : (fun s : ℝ ↦ s - T₁) ⁻¹' Icc 0 T₂ = Icc T₁ (T₁ + T₂) := by
    ext s; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  exact hpre ▸ (measurePreserving_sub_right (volume : Measure ℝ) T₁).restrict_preimage
    measurableSet_Icc
private lemma mp_add_Icc (a d : ℝ) : MeasurePreserving (fun s : ℝ ↦ s + a)
    (volume.restrict (Icc 0 d)) (volume.restrict (Icc a (d + a))) := by
  have hpre : (fun s : ℝ ↦ s + a) ⁻¹' Icc a (d + a) = Icc 0 d := by
    ext s; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  exact hpre ▸ (measurePreserving_add_right (volume : Measure ℝ) a).restrict_preimage
    measurableSet_Icc
private lemma restrict_Icc_Iic {T₁ T₂ : ℝ} (hT₂ : 0 ≤ T₂) :
    (volume.restrict (Icc 0 (T₁ + T₂))).restrict (Iic T₁) = volume.restrict (Icc 0 T₁) := by
  rw [Measure.restrict_restrict measurableSet_Iic]; congr 1; ext s; simp only [mem_inter_iff,
    mem_Iic, mem_Icc]; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩
private lemma restrict_Icc_compl_Iic {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) :
    (volume.restrict (Icc 0 (T₁ + T₂))).restrict (Iic T₁)ᶜ =
      volume.restrict (Icc T₁ (T₁ + T₂)) := by
  have hi : Ioi T₁ ∩ Icc 0 (T₁ + T₂) = Ioc T₁ (T₁ + T₂) := by
    ext s; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hT₁.trans h1.le, h2⟩⟩
  rw [compl_Iic, Measure.restrict_restrict measurableSet_Ioi, hi]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc
private lemma eLpNorm_top_gauge_glueForward {C : Set E} (hC : IsDisturbanceBody C) {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) {u₁ u₂ : ℝ → E}
    (hu₂ : AEStronglyMeasurable u₂ (volume.restrict (Icc 0 T₂))) :
    eLpNorm (fun s ↦ gauge C (ODE.glueForward T₁ u₁ u₂ s)) ⊤ (volume.restrict (Icc 0 (T₁ + T₂))) =
      max (eLpNorm (fun s ↦ gauge C (u₁ s)) ⊤ (volume.restrict (Icc 0 T₁)))
        (eLpNorm (fun s ↦ gauge C (u₂ s)) ⊤ (volume.restrict (Icc 0 T₂))) := by
  have hcomp : (fun s ↦ gauge C (ODE.glueForward T₁ u₁ u₂ s)) =
      (Iic T₁).piecewise (fun s ↦ gauge C (u₁ s)) (fun s ↦ gauge C (u₂ (s - T₁))) := by
    ext s; simp only [ODE.glueForward_def, Set.piecewise, mem_Iic]; split_ifs <;> rfl
  rw [hcomp, eLpNorm_top_piecewise _ _ measurableSet_Iic.nullMeasurableSet,
    restrict_Icc_Iic hT₂, restrict_Icc_compl_Iic hT₁]
  congr 1; exact eLpNorm_comp_measurePreserving (hC.aestronglyMeasurable_gauge_comp hu₂)
    (mp_sub_Icc T₁ T₂)
private lemma glueForward_mem_anisotropicAdmissibleControls {C : Set E} (hC : IsDisturbanceBody C)
    {r T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) {u₁ u₂ : ℝ → E}
    (hu₁ : u₁ ∈ anisotropicAdmissibleControls C r T₁)
    (hu₂ : u₂ ∈ anisotropicAdmissibleControls C r T₂) :
    ODE.glueForward T₁ u₁ u₂ ∈ anisotropicAdmissibleControls C r (T₁ + T₂) := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [anisotropicAdmissibleControls_of_neg _ hneg] at hu₁; exact hu₁.elim
  · rw [anisotropicAdmissibleControls_zero, mem_singleton_iff] at hu₁ hu₂ ⊢
    subst hu₁ hu₂; ext s; simp [ODE.glueForward_def]
  · rw [mem_anisotropicAdmissibleControls_of_pos hpos] at hu₁ hu₂ ⊢
    have hpw : ODE.glueForward T₁ u₁ u₂ = (Iic T₁).piecewise u₁ (fun s ↦ u₂ (s - T₁)) := by
      ext s; simp [ODE.glueForward_def, Set.piecewise, mem_Iic]
    refine ⟨hpw ▸ AEStronglyMeasurable.piecewise measurableSet_Iic.nullMeasurableSet
      (by rw [restrict_Icc_Iic hT₂]; exact hu₁.1)
      (by rw [restrict_Icc_compl_Iic hT₁]
          exact hu₂.1.comp_quasiMeasurePreserving (mp_sub_Icc T₁ T₂).quasiMeasurePreserving), ?_⟩
    rw [eLpNorm_top_gauge_glueForward hC hT₁ hT₂ hu₂.1]; exact max_lt hu₁.2 hu₂.2
private lemma shift_mem_anisotropicAdmissibleControls {C : Set E} (hC : IsDisturbanceBody C)
    {r T a d : ℝ} (ha : 0 ≤ a) (had : a + d ≤ T) {u : ℝ → E}
    (hu : u ∈ anisotropicAdmissibleControls C r T) :
    (fun s ↦ u (s + a)) ∈ anisotropicAdmissibleControls C r d := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [anisotropicAdmissibleControls_of_neg _ hneg] at hu; exact hu.elim
  · rw [anisotropicAdmissibleControls_zero, mem_singleton_iff] at hu ⊢; subst hu; rfl
  · rw [mem_anisotropicAdmissibleControls_of_pos hpos] at hu ⊢
    have hsub : Icc a (d + a) ⊆ Icc 0 T := fun _ hs ↦ ⟨ha.trans hs.1, hs.2.trans (by linarith)⟩
    have hu_sub : AEStronglyMeasurable u (volume.restrict (Icc a (d + a))) :=
      hu.1.mono_measure (Measure.restrict_mono hsub le_rfl)
    exact ⟨hu_sub.comp_quasiMeasurePreserving (mp_add_Icc a d).quasiMeasurePreserving,
      (eLpNorm_comp_measurePreserving (hC.aestronglyMeasurable_gauge_comp hu_sub)
        (mp_add_Icc a d)).trans_lt
        ((eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans_lt hu.2)⟩

/-! ### 3.1 Anisotropic Step Interpolation and Discrete-to-Continuous Reachability -/
/-- Refined and uniform gauge bounds on `stepInterpolationControl` on `[0, h]`. -/
theorem gauge_stepInterpolationControl_bounds {C : Set E} (hC : IsDisturbanceBody C) {f : E → E}
    {L_C : ℝ} (hLC : 0 ≤ L_C) (hfC_rev : ∀ x y : E, gauge C (f y - f x) ≤ L_C * gauge C (x - y))
    {h : ℝ} (hh : 0 < h) (x e : E) {s : ℝ} (hs : s ∈ Icc 0 h) :
    gauge C (stepInterpolationControl f h x e s) ≤ (1 / h + L_C * s / h) * gauge C e ∧
      (1 / h + L_C * s / h) * gauge C e ≤ betaStep L_C h (gauge C e) := by
  have hlip_s : gauge C (f (forwardFlow f s x) - f (stepInterpolation f h x e s)) ≤
      L_C * (s / h * gauge C e) :=
    (hfC_rev (stepInterpolation f h x e s) (forwardFlow f s x)).trans_eq <| by
      rw [stepInterpolation_sub_forwardFlow, hC.gauge_smul_of_nonneg (div_nonneg hs.1 hh.le) e]
  refine ⟨calc gauge C (stepInterpolationControl f h x e s)
      _ ≤ gauge C (f (forwardFlow f s x) - f (stepInterpolation f h x e s)) + gauge C (h⁻¹ • e) :=
          hC.gauge_add_le _ _
      _ ≤ L_C * (s / h * gauge C e) + h⁻¹ * gauge C e := by
          gcongr; rw [hC.gauge_smul_of_nonneg (inv_nonneg.mpr hh.le) e]
      _ = (1 / h + L_C * s / h) * gauge C e := by ring, ?_⟩
  rw [betaStep_def]; refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) (gauge_nonneg e)
  exact (div_le_iff₀ hh).mpr (mul_le_mul_of_nonneg_left hs.2 hLC)
/-- If `gauge C e < ε` (`ε, h > 0`), `stepInterpolationControl f h x e` belongs to
`anisotropicAdmissibleControls C (betaStep L_C h ε) h`. -/
theorem stepInterpolationControl_mem_anisotropicAdmissibleControls {C : Set E}
    (hC : IsDisturbanceBody C) {f : E → E} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f)
    {L_C : ℝ} (hLC : 0 ≤ L_C) (hfC_rev : ∀ x y : E, gauge C (f y - f x) ≤ L_C * gauge C (x - y))
    {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (x : E) {e : E} (he : gauge C e < ε) :
    stepInterpolationControl f h x e ∈ anisotropicAdmissibleControls C (betaStep L_C h ε) h := by
  have hbeta_pos : 0 < betaStep L_C h ε := betaStep_pos hLC hh hε
  have hu_cont : ContinuousOn (stepInterpolationControl f h x e) (Icc 0 h) :=
    ((hlip.continuous.comp_continuousOn ((continuousOn_forwardFlow_time hf x).mono
      Icc_subset_Ici_self)).sub (hlip.continuous.comp_continuousOn
      (((continuousOn_forwardFlow_time hf x).mono Icc_subset_Ici_self).add
        ((continuous_id.div_const h).smul continuous_const).continuousOn))).add continuousOn_const
  have hu_m : AEStronglyMeasurable (stepInterpolationControl f h x e)
      (volume.restrict (Icc 0 h)) := hu_cont.aestronglyMeasurable measurableSet_Icc
  rw [mem_anisotropicAdmissibleControls_of_pos hbeta_pos]; refine ⟨hu_m, ?_⟩
  rw [eLpNorm_exponent_top (hC.aestronglyMeasurable_gauge_comp hu_m)]
  have hae : ∀ᵐ s ∂volume.restrict (Icc 0 h),
      ‖gauge C (stepInterpolationControl f h x e s)‖ ≤ betaStep L_C h (gauge C e) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (gauge_nonneg _)]
    exact (gauge_stepInterpolationControl_bounds hC hLC hfC_rev hh x e hs).1.trans
      (gauge_stepInterpolationControl_bounds hC hLC hfC_rev hh x e hs).2
  exact (eLpNormEssSup_le_of_ae_bound hae).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hbeta_pos).mpr (betaStep_strictMono hLC hh he))
/-- **Anisotropic discrete-to-continuous reachability**:
$\mathcal{P}_{\varepsilon, C}^{F_h}(S) \subseteq \mathcal{P}_{\beta_h(\varepsilon), C}(S)$. -/
theorem discreteAnisotropicReachableSet_forwardFlow_subset_anisotropicReachableSet
    [CompleteSpace E] {C : Set E} (hC : IsDisturbanceBody C) {f : E → E}
    (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) {L_C : ℝ} (hLC : 0 ≤ L_C)
    (hfC_rev : ∀ x y : E, gauge C (f y - f x) ≤ L_C * gauge C (x - y)) {h ε : ℝ} (hh : 0 < h)
    (hε : 0 < ε) (S : Set E) : discreteAnisotropicReachableSet (forwardFlow f h) C ε S ⊆
      anisotropicReachableSet f C (betaStep L_C h ε) S := by
  have hexact : ∀ k : ℕ, discreteAnisotropicExactReachable (forwardFlow f h) C ε S k ⊆
      anisotropicExactReachableSet f C (betaStep L_C h ε) S (k * h) := fun k ↦ by
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_mul, discreteAnisotropicExactReachable_zero]; intro y hy
      refine ⟨y, hy, 0, zero_mem_anisotropicAdmissibleControls C (betaStep_nonneg hLC hh hε.le) 0,
        fun _ ↦ y, ⟨le_rfl, continuousOn_const, fun s hs ↦ ?_⟩, rfl⟩
      obtain rfl : s = 0 := le_antisymm hs.2 hs.1; simp
    | succ k ih =>
      rw [discreteAnisotropicExactReachable_succ_of_pos _ C hε]; rintro y ⟨xk, hxk, hy_lt⟩
      obtain ⟨x₀, hx₀, u₁, hu₁, γ₁, hγ₁, rfl⟩ := ih hxk
      let e : E := y - forwardFlow f h (γ₁ (k * h))
      have hkh : 0 ≤ (k : ℝ) * h := mul_nonneg k.cast_nonneg hh.le
      have hu₂ := stepInterpolationControl_mem_anisotropicAdmissibleControls hC hlip hf hLC
        hfC_rev hh hε (γ₁ (k * h)) hy_lt
      have hγ₂ : IsControlledTrajectoryOn f (stepInterpolationControl f h (γ₁ (k * h)) e)
          (γ₁ (k * h)) h (stepInterpolation f h (γ₁ (k * h)) e) := by
        refine ⟨hh.le, ((continuousOn_forwardFlow_time hf _).mono Icc_subset_Ici_self).add
          ((continuous_id.div_const h).smul continuous_const).continuousOn, fun s hs ↦ ?_⟩
        have hi_f : IntervalIntegrable (fun τ ↦ f (forwardFlow f τ (γ₁ (k * h)))) volume 0 s :=
          (hlip.continuous.comp_continuousOn ((continuousOn_forwardFlow_time hf _).mono
            (uIcc_of_le hs.1 ▸ Icc_subset_Ici_self))).intervalIntegrable
        simp_rw [show ∀ τ, f (stepInterpolation f h (γ₁ (k * h)) e τ) +
          stepInterpolationControl f h (γ₁ (k * h)) e τ =
          f (forwardFlow f τ (γ₁ (k * h))) + h⁻¹ • e from fun _ ↦ by
            rw [stepInterpolationControl_def]; abel]
        rw [intervalIntegral.integral_add hi_f intervalIntegrable_const, ← add_assoc,
          ← forwardFlow_eq_add_intervalIntegral hlip hf hs.1 (γ₁ (k * h)),
          intervalIntegral.integral_const, sub_zero, smul_smul, ← div_eq_mul_inv]; rfl
      have hg₁ := (hlip.continuous.comp_continuousOn hγ₁.continuousOn).integrableOn_Icc.add
        (integrableOn_of_mem_anisotropicAdmissibleControls hC hu₁)
      have hg₂ := (hlip.continuous.comp_continuousOn hγ₂.continuousOn).integrableOn_Icc.add
        (integrableOn_of_mem_anisotropicAdmissibleControls hC hu₂)
      rw [show ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h by push_cast; ring]
      refine ⟨x₀, hx₀, ODE.glueForward (k * h) u₁ (stepInterpolationControl f h (γ₁ (k * h)) e),
        glueForward_mem_anisotropicAdmissibleControls hC hkh hh.le hu₁ hu₂,
        ODE.glueForward (k * h) γ₁ (stepInterpolation f h (γ₁ (k * h)) e), hγ₁.glue hγ₂ hg₁ hg₂, ?_⟩
      rw [ODE.glueForward_of_gt _ _ (lt_add_of_pos_right _ hh), add_sub_cancel_left,
        stepInterpolation_step f hh.ne']; simp [e]
  rintro y hy; obtain ⟨k, hyk⟩ := mem_discreteAnisotropicReachableSet_iff.mp hy
  exact mem_anisotropicReachableSet_iff.mpr ⟨k * h, mul_nonneg k.cast_nonneg hh.le, hexact k hyk⟩

/-! ### 3.2 One-Step Gauge Error, Grid Alignment, and Continuous-to-Discrete Reachability -/
private lemma le_alphaStep_of_integral_ineq {w : ℝ → ℝ} {L_C r' h : ℝ} (hLC : 0 ≤ L_C)
    (hr' : 0 ≤ r') (hh : 0 ≤ h) (hw_cont : ContinuousOn w (Icc 0 h))
    (hw_nn : ∀ t ∈ Icc 0 h, 0 ≤ w t)
    (hw_le : ∀ t ∈ Icc 0 h, w t ≤ L_C * (∫ s in 0..t, w s) + r' * t) :
    w h ≤ alphaStep L_C h r' := by
  let g : ℝ → ℝ := IccExtend hh ((Icc 0 h).domRestrict w)
  have hg_cont : Continuous g :=
    Continuous.Icc_extend' (continuousOn_iff_continuous_domRestrict.mp hw_cont)
  have hg_eq : EqOn g w (Icc 0 h) := fun _ ht ↦ IccExtend_of_mem hh _ ht
  let Φ : ℝ → ℝ := fun t ↦ L_C * (∫ s in 0..t, g s) + r' * t
  have hΦ_cont : Continuous Φ := (continuous_const.mul (intervalIntegral.continuous_primitive
    (fun a b ↦ hg_cont.intervalIntegrable a b) 0)).add (continuous_const.mul continuous_id)
  have hΦ_deriv : ∀ t ∈ Ico 0 h, HasDerivWithinAt Φ (L_C * g t + r') (Ici t) t := fun t _ ↦
    (((hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul L_C).add
      ((hasDerivAt_id t).const_mul r' |>.congr_deriv (mul_one r'))).hasDerivWithinAt
  have hΦ_eq : ∀ t ∈ Icc 0 h, Φ t = L_C * (∫ s in 0..t, w s) + r' * t := fun t ht ↦ by
    dsimp only [Φ]; congr 2; refine intervalIntegral.integral_congr_ae (Eventually.of_forall
      fun s hs ↦ ?_); rw [uIoc_of_le ht.1] at hs; exact hg_eq ⟨hs.1.le, hs.2.trans ht.2⟩
  have hΦ_nn : ∀ t ∈ Icc 0 h, 0 ≤ Φ t := fun t ht ↦
    (hw_nn t ht).trans ((hw_le t ht).trans_eq (hΦ_eq t ht).symm)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hΦ_cont.continuousOn hΦ_deriv
    (δ := 0) (K := L_C) (ε := r') (by simp [Φ]) (fun t ht ↦ by
      have ht_icc : t ∈ Icc 0 h := Ico_subset_Icc_self ht
      rw [Real.norm_of_nonneg (hg_eq ht_icc ▸ add_nonneg (mul_nonneg hLC (hw_nn t ht_icc)) hr'),
        Real.norm_of_nonneg (hΦ_nn t ht_icc), hg_eq ht_icc]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        ((hw_le t ht_icc).trans_eq (hΦ_eq t ht_icc).symm) hLC) r') h ⟨hh, le_rfl⟩
  rw [Real.norm_of_nonneg (hΦ_nn h ⟨hh, le_rfl⟩), sub_zero, show gronwallBound 0 L_C r' h =
    alphaStep L_C h r' by rw [alphaStep_def]; unfold gronwallBound; split_ifs <;> ring] at hgron
  exact (hw_le h ⟨hh, le_rfl⟩).trans ((hΦ_eq h ⟨hh, le_rfl⟩).symm.le.trans hgron)
/-- **One-step anisotropic control error**: if `γ` solves $\dot{x} = f(x) + u(t)$ on `[0, h]`
with `u ∈ anisotropicAdmissibleControls C r h` (`h, r > 0`), then
`gauge C (γ h - forwardFlow f h x) < alphaStep L_C h r`. -/
theorem gauge_sub_forwardFlow_lt_alphaStep [CompleteSpace E] {C : Set E} (hC : IsDisturbanceBody C)
    {f : E → E} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) {L_C : ℝ} (hLC : 0 ≤ L_C)
    (hfC_fwd : ∀ x y : E, gauge C (f x - f y) ≤ L_C * gauge C (x - y)) {h r : ℝ} (hh : 0 < h)
    (hr : 0 < r) {u γ : ℝ → E} {x : E} (hu : u ∈ anisotropicAdmissibleControls C r h)
    (hγ : IsControlledTrajectoryOn f u x h γ) :
    gauge C (γ h - forwardFlow f h x) < alphaStep L_C h r := by
  obtain ⟨r', hr', hu_ae⟩ := exists_lt_ae_gauge_le_of_mem_anisotropicAdmissibleControls hr hu
  have hu_int := integrableOn_of_mem_anisotropicAdmissibleControls hC hu
  let z : ℝ → E := fun t ↦ γ t - forwardFlow f t x; let w : ℝ → ℝ := fun t ↦ gauge C (z t)
  have hw_cont : ContinuousOn w (Icc 0 h) := hC.continuous_gauge.comp_continuousOn
    (hγ.continuousOn.sub ((continuousOn_forwardFlow_time hf x).mono Icc_subset_Ici_self))
  refine (le_alphaStep_of_integral_ineq hLC hr'.1 hh.le hw_cont (fun _ _ ↦ gauge_nonneg _)
    fun t ht ↦ ?_).trans_lt (alphaStep_strictMono hLC hh hr'.2)
  have hsub : Icc 0 t ⊆ Icc 0 h := Icc_subset_Icc_right ht.2
  have hfγ_c : ContinuousOn (fun s ↦ f (γ s)) (Icc 0 t) :=
    hlip.continuous.comp_continuousOn (hγ.continuousOn.mono hsub)
  have hffl_c : ContinuousOn (fun s ↦ f (forwardFlow f s x)) (Icc 0 t) :=
    hlip.continuous.comp_continuousOn
      ((continuousOn_forwardFlow_time hf x).mono Icc_subset_Ici_self)
  have hi_fγ : IntervalIntegrable (fun s ↦ f (γ s)) volume 0 t :=
    (hfγ_c.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
  have hi_fl : IntervalIntegrable (fun s ↦ f (forwardFlow f s x)) volume 0 t :=
    (hffl_c.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
  have hi_u : IntervalIntegrable u volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hu_int.mono_set hsub)
  have hz_eq : z t = (∫ s in 0..t, (f (γ s) - f (forwardFlow f s x))) + ∫ s in 0..t, u s := by
    dsimp only [z]; rw [hγ.eq_add_intervalIntegral ht,
      forwardFlow_eq_add_intervalIntegral hlip hf ht.1 x, intervalIntegral.integral_add hi_fγ hi_u,
      intervalIntegral.integral_sub hi_fγ hi_fl]; abel
  have hfdiff_int : IntegrableOn (fun s ↦ f (γ s) - f (forwardFlow f s x)) (Icc 0 t) :=
    (hfγ_c.sub hffl_c).integrableOn_Icc
  have hLw_ii : IntervalIntegrable (fun s ↦ L_C * w s) volume 0 t :=
    (continuousOn_const.mul (hw_cont.mono (uIcc_of_le ht.1 ▸ hsub))).intervalIntegrable
  have h1 : gauge C (∫ s in 0..t, (f (γ s) - f (forwardFlow f s x))) ≤ L_C * ∫ s in 0..t, w s := by
    rw [← intervalIntegral.integral_const_mul]
    exact (hC.gauge_intervalIntegral_le ht.1 hfdiff_int).trans (intervalIntegral.integral_mono_on
      ht.1 ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hC.integrableOn_gauge_comp hfdiff_int)) hLw_ii fun s _ ↦ hfC_fwd (γ s) (forwardFlow f s x))
  have h2 : gauge C (∫ s in 0..t, u s) ≤ r' * t :=
    (hC.gauge_intervalIntegral_le ht.1 (hu_int.mono_set hsub)).trans <|
      (intervalIntegral.integral_mono_ae_restrict ht.1
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hC.integrableOn_gauge_comp (hu_int.mono_set hsub))) intervalIntegrable_const
        (ae_restrict_of_ae_restrict_of_subset hsub hu_ae)).trans_eq <| by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  dsimp only [w]; rw [hz_eq]; exact (hC.gauge_add_le _ _).trans (add_le_add h1 h2)
/-- **Anisotropic grid alignment**: aligns any $C$-controlled trajectory on an invariant set `A`
with `[0, N * h]` while preserving both endpoint and gauge $L^\infty$ norm. -/
theorem exists_aligned_anisotropicControlledTrajectory [CompleteSpace E] {C : Set E}
    (hC : IsDisturbanceBody C) {f : E → E} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f)
    {A : Set E} (hA_inv : ∀ t ≥ 0, forwardFlow f t '' A = A) {a : E} (ha : a ∈ A) {T r h : ℝ}
    {u γ : ℝ → E} (hT : 0 ≤ T) (hu : u ∈ anisotropicAdmissibleControls C r T)
    (hγ : IsControlledTrajectoryOn f u a T γ) (hh : 0 < h) :
    ∃ (N : ℕ) (a_minus : E) (u_hat γ_hat : ℝ → E), a_minus ∈ A ∧
      u_hat ∈ anisotropicAdmissibleControls C r (N * h) ∧
      IsControlledTrajectoryOn f u_hat a_minus (N * h) γ_hat ∧ γ_hat (N * h) = γ T ∧
      eLpNorm (fun s ↦ gauge C (u_hat s)) ⊤ (volume.restrict (Icc 0 (N * h))) =
        eLpNorm (fun s ↦ gauge C (u s)) ⊤ (volume.restrict (Icc 0 T)) := by
  have hr_nn : 0 ≤ r := by_contra fun h ↦ by
    rw [anisotropicAdmissibleControls_of_neg _ (not_le.mp h)] at hu; exact hu
  let N : ℕ := ⌈T / h⌉₊; let δ : ℝ := (N : ℝ) * h - T
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr ((div_le_iff₀ hh).mp (Nat.le_ceil (T / h)))
  have hNh_eq : (N : ℝ) * h = δ + T := by dsimp only [δ]; ring
  obtain ⟨a_minus, ha_minus, hflow_a⟩ : ∃ a_minus ∈ A, forwardFlow f δ a_minus = a := by
    simpa only [mem_image] using (hA_inv δ hδ_nn).symm.subset ha
  let u_hat : ℝ → E := ODE.glueForward δ 0 u
  have hu_hat : u_hat ∈ anisotropicAdmissibleControls C r (N * h) := hNh_eq ▸
    glueForward_mem_anisotropicAdmissibleControls hC hδ_nn hT
      (zero_mem_anisotropicAdmissibleControls C hr_nn δ) hu
  let γ₁ : ℝ → E := fun s ↦ forwardFlow f s a_minus
  have hγ₁ := isControlledTrajectoryOn_zero_forwardFlow hlip hf a_minus hδ_nn
  have hγ₂ : IsControlledTrajectoryOn f u (γ₁ δ) T γ := by dsimp only [γ₁]; rwa [hflow_a]
  have hu_int := integrableOn_of_mem_anisotropicAdmissibleControls hC hu
  let γ_hat := ODE.glueForward δ γ₁ γ
  refine ⟨N, a_minus, u_hat, γ_hat, ha_minus, hu_hat, hNh_eq ▸ hγ₁.glue hγ₂
    ((hlip.continuous.comp_continuousOn hγ₁.continuousOn).integrableOn_Icc.add integrableOn_zero)
    ((hlip.continuous.comp_continuousOn hγ.continuousOn).integrableOn_Icc.add hu_int), ?_, ?_⟩
  · dsimp only [γ_hat]; rw [hNh_eq, ODE.glueForward_eq_right hγ₂.apply_zero
      (le_add_of_nonneg_right hT), add_sub_cancel_left]
  · rw [hNh_eq, eLpNorm_top_gauge_glueForward hC hδ_nn hT hu_int.aestronglyMeasurable]
    simp [gauge_zero]
/-- **Anisotropic continuous-to-discrete reachability**:
$\mathcal{P}_{r, C}(A) \subseteq \mathcal{P}_{\alpha_h(r), C}^{F_h}(A)$ (`r, h > 0`). -/
theorem anisotropicReachableSet_subset_discreteAnisotropicReachableSet_forwardFlow
    [CompleteSpace E] {C : Set E} (hC : IsDisturbanceBody C) {f : E → E}
    (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) {L_C : ℝ} (hLC : 0 ≤ L_C)
    (hfC_fwd : ∀ x y : E, gauge C (f x - f y) ≤ L_C * gauge C (x - y))
    {A : Set E} (hA_inv : ∀ t ≥ 0, forwardFlow f t '' A = A) {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    anisotropicReachableSet f C r A ⊆
      discreteAnisotropicReachableSet (forwardFlow f h) C (alphaStep L_C h r) A := by
  rintro y hy; obtain ⟨T, hT, a, ha, u, hu, γ, hγ, rfl⟩ := mem_anisotropicReachableSet_iff.mp hy
  obtain ⟨N, a_minus, u_hat, γ_hat, ha_minus, hu_hat, hγ_hat, hend, -⟩ :=
    exists_aligned_anisotropicControlledTrajectory hC hlip hf hA_inv ha hT hu hγ hh
  have hg_hat := (hlip.continuous.comp_continuousOn hγ_hat.continuousOn).integrableOn_Icc.add
    (integrableOn_of_mem_anisotropicAdmissibleControls hC hu_hat)
  refine mem_discreteAnisotropicReachableSet_iff.mpr ⟨N,
    (mem_discreteAnisotropicExactReachable_iff_orbit (alphaStep_pos hLC hh hr)).mpr
      ⟨fun k ↦ γ_hat (k * h), by simpa [hγ_hat.apply_zero] using ha_minus, hend, fun k hk ↦ ?_⟩⟩
  have hkh_nn : 0 ≤ (k : ℝ) * h := mul_nonneg k.cast_nonneg hh.le
  have hk1_le : (k : ℝ) * h + h ≤ (N : ℝ) * h :=
    (by push_cast; ring : (k : ℝ) * h + h = ((k + 1 : ℕ) : ℝ) * h).trans_le
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hk)) hh.le)
  simpa only [show h + (k : ℝ) * h = ((k + 1 : ℕ) : ℝ) * h by push_cast; ring] using
    gauge_sub_forwardFlow_lt_alphaStep hC hlip hf hLC hfC_fwd hh hr
      (shift_mem_anisotropicAdmissibleControls hC hkh_nn hk1_le hu_hat)
      (hγ_hat.shift hkh_nn hh.le hk1_le hg_hat)

/-! ### 3.3 Anisotropic Sampling Bounds, Convergence, and First-Order Rates -/
section ProperAnisotropicSampling
variable [ProperSpace E]
section GaugeLipschitz
variable {C : Set E} (hC : IsDisturbanceBody C) {f : E → E} (hlip : LocallyLipschitz f)
  (hf : IsForwardComplete f) {L_C : ℝ} (hLC : 0 ≤ L_C)
  (hfC_fwd : ∀ x y : E, gauge C (f x - f y) ≤ L_C * gauge C (x - y))
  (hfC_rev : ∀ x y : E, gauge C (f y - f x) ≤ L_C * gauge C (x - y))
  {A : Set E} (hA : IsAttractor f A) (hfin : anisotropicIntensityENNReal f C A ≠ ⊤)
include hC hlip hf hLC hfC_fwd hfC_rev hA hfin
/-- **Two-sided anisotropic sampling bounds under direct gauge-Lipschitz constants**:
$\frac{h\,\mu_C(A)}{1 + L_C h} \le \mu_{h, C}(A) \le \alpha_h(\mu_C(A))$. -/
theorem sampledAnisotropicIntensity_bounds_of_gauge_lipschitz {h : ℝ} (hh : 0 < h) :
    h * anisotropicIntensity f C A / (1 + L_C * h) ≤ sampledAnisotropicIntensity f h C A ∧
      sampledAnisotropicIntensity f h C A ≤ alphaStep L_C h (anisotropicIntensity f C A) := by
  have hbasin := discreteBasin_forwardFlow_eq_basin hlip hf hA hh
  have hs_le : sampledAnisotropicIntensityENNReal f h C A ≤
      ENNReal.ofReal (alphaStep L_C h (anisotropicIntensity f C A)) := by
    refine sSup_le fun _ ⟨ε, hε, h_eq, K, hK, hsubK⟩ ↦ ?_; subst h_eq; rw [hbasin] at hK
    rcases hε.eq_or_lt with rfl | hε_pos; · simp
    let r : ℝ := ε / alphaStep L_C h 1
    have hr_pos : 0 < r := div_pos hε_pos (alphaStep_pos hLC hh zero_lt_one)
    have halpha_r : alphaStep L_C h r = ε := alphaStep_div_one hLC hh ε
    have hinc : anisotropicReachableSet f C r A ⊆
        discreteAnisotropicReachableSet (forwardFlow f h) C ε A := halpha_r ▸
      anisotropicReachableSet_subset_discreteAnisotropicReachableSet_forwardFlow
        hC hlip hf hLC hfC_fwd (fun _ ht ↦ hA.image_eq ht) hr_pos hh
    have hr_le : r ≤ anisotropicIntensity f C A := (ENNReal.ofReal_le_iff_le_toReal hfin).mp <|
      ofReal_le_anisotropicIntensityENNReal hr_pos.le ⟨K, hK, (closure_mono hinc).trans hsubK⟩
    exact ENNReal.ofReal_le_ofReal (halpha_r ▸ alphaStep_mono hLC hh.le hr_le)
  have hs_fin : sampledAnisotropicIntensityENNReal f h C A ≠ ⊤ :=
    (hs_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hupp : sampledAnisotropicIntensity f h C A ≤
      alphaStep L_C h (anisotropicIntensity f C A) := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs_le
    rwa [ENNReal.toReal_ofReal
      (alphaStep_nonneg hLC hh.le (anisotropicIntensity_nonneg f C A))] at hle
  refine ⟨?_, hupp⟩
  rcases (anisotropicIntensity_nonneg f C A).eq_or_lt with h0 | hμ_pos
  · rw [← h0, mul_zero, zero_div]; exact discreteAnisotropicIntensity_nonneg _ C A
  have hden : 0 < 1 + L_C * h := by positivity
  let B : ℝ := h * anisotropicIntensity f C A / (1 + L_C * h)
  refine le_of_forall_lt_imp_le_of_dense fun ε hεB ↦ ?_
  rcases le_or_gt ε 0 with hε_np | hε_pos
  · exact hε_np.trans (discreteAnisotropicIntensity_nonneg _ C A)
  have hbeta_lt : betaStep L_C h ε < anisotropicIntensity f C A := by
    calc betaStep L_C h ε = ((1 + L_C * h) / h) * ε := by rw [betaStep_def]; field_simp [hh.ne']
      _ < ((1 + L_C * h) / h) * B := mul_lt_mul_of_pos_left hεB (div_pos hden hh)
      _ = anisotropicIntensity f C A := by dsimp only [B]; field_simp [hh.ne', hden.ne']
  obtain ⟨K, hK, hsubK⟩ :=
    admissible_of_lt_anisotropicIntensity (betaStep_nonneg hLC hh hε_pos.le) hbeta_lt
  rw [← hbasin] at hK
  exact (ENNReal.ofReal_le_iff_le_toReal hs_fin).mp
    (ofReal_le_discreteAnisotropicIntensityENNReal hε_pos.le ⟨K, hK, (closure_mono
      (discreteAnisotropicReachableSet_forwardFlow_subset_anisotropicReachableSet hC hlip hf hLC
        hfC_rev hh hε_pos A)).trans hsubK⟩)
/-- **Small-step convergence of sampled anisotropic intensity** under direct gauge-Lipschitz
constants: $\lim_{h \downarrow 0} \mu_{h, C}(A) / h = \mu_C(A)$. -/
theorem tendsto_sampledAnisotropicIntensity_div_of_gauge_lipschitz :
    Tendsto (fun h ↦ sampledAnisotropicIntensity f h C A / h)
      (𝓝[>] 0) (𝓝 (anisotropicIntensity f C A)) := by
  let μ := anisotropicIntensity f C A
  have hlow_lim : Tendsto (fun h : ℝ ↦ μ / (1 + L_C * h)) (𝓝[>] 0) (𝓝 μ) := by
    have hc : ContinuousAt (fun h : ℝ ↦ μ / (1 + L_C * h)) 0 :=
      continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        (by simp)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim
    (tendsto_alphaStep_div_nhdsGT_zero L_C μ hLC) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hbd := (sampledAnisotropicIntensity_bounds_of_gauge_lipschitz hC hlip hf hLC hfC_fwd
      hfC_rev hA hfin hh).1
    exact (le_div_iff₀' hh).mpr
      ((by ring : h * (μ / (1 + L_C * h)) = h * μ / (1 + L_C * h)).trans_le hbd)
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact div_le_div_of_nonneg_right
      (sampledAnisotropicIntensity_bounds_of_gauge_lipschitz hC hlip hf hLC hfC_fwd hfC_rev hA
        hfin hh).2 hh.le
/-- **First-order convergence rate of sampled anisotropic intensity** under direct gauge-Lipschitz
constants: $\mu_{h, C}(A) / h - \mu_C(A) = O(h)$ as $h \to 0^+$. -/
theorem sampledAnisotropicIntensity_div_sub_isBigO_id_of_gauge_lipschitz :
    (fun h ↦ sampledAnisotropicIntensity f h C A / h - anisotropicIntensity f C A)
      =O[𝓝[>] 0] id :=
  div_sub_isBigO_id_of_step_bounds hLC (anisotropicIntensity_nonneg f C A) fun _ hh ↦
    sampledAnisotropicIntensity_bounds_of_gauge_lipschitz hC hlip hf hLC hfC_fwd hfC_rev hA hfin hh
end GaugeLipschitz
section BallSandwich
variable {C : Set E} (hC : IsDisturbanceBody C) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
  (hρC : ρ • closedBall (0 : E) 1 ⊆ C) (hCR : C ⊆ R • closedBall (0 : E) 1) {f : E → E}
  {L : ℝ≥0} (hf : LipschitzWith L f) {A : Set E} (hA : IsAttractor f A)
  (hfin : anisotropicIntensityENNReal f C A ≠ ⊤)
include hC hρ hρR hρC hCR hf hA hfin
/-- **Anisotropic sampling bounds under ball-sandwich distortion** (`L_C = L * (R / ρ)`). -/
theorem sampledAnisotropicIntensity_bounds {h : ℝ} (hh : 0 < h) :
    h * anisotropicIntensity f C A / (1 + ((L : ℝ) * (R / ρ)) * h) ≤
        sampledAnisotropicIntensity f h C A ∧
      sampledAnisotropicIntensity f h C A ≤
        alphaStep ((L : ℝ) * (R / ρ)) h (anisotropicIntensity f C A) :=
  sampledAnisotropicIntensity_bounds_of_gauge_lipschitz hC hf.locallyLipschitz
    (isForwardComplete_of_lipschitzWith hf)
    (mul_nonneg L.coe_nonneg (div_nonneg (hρ.trans_le hρR).le hρ.le))
    (fun x y ↦ (gauge_sub_bounds_of_ball_sandwich hρ hρR hρC hCR hf x y).1)
    (fun x y ↦ (gauge_sub_bounds_of_ball_sandwich hρ hρR hρC hCR hf x y).2) hA hfin hh
/-- **Small-step convergence of sampled anisotropic intensity** under `LipschitzWith L f` and
$\rho\,\overline{B_1(0)} \subseteq C \subseteq R\,\overline{B_1(0)}$. -/
theorem tendsto_sampledAnisotropicIntensity_div :
    Tendsto (fun h ↦ sampledAnisotropicIntensity f h C A / h)
      (𝓝[>] 0) (𝓝 (anisotropicIntensity f C A)) :=
  tendsto_sampledAnisotropicIntensity_div_of_gauge_lipschitz hC hf.locallyLipschitz
    (isForwardComplete_of_lipschitzWith hf)
    (mul_nonneg L.coe_nonneg (div_nonneg (hρ.trans_le hρR).le hρ.le))
    (fun x y ↦ (gauge_sub_bounds_of_ball_sandwich hρ hρR hρC hCR hf x y).1)
    (fun x y ↦ (gauge_sub_bounds_of_ball_sandwich hρ hρR hρC hCR hf x y).2) hA hfin
/-- **First-order convergence rate of sampled anisotropic intensity** under `LipschitzWith L f` and
$\rho\,\overline{B_1(0)} \subseteq C \subseteq R\,\overline{B_1(0)}$. -/
theorem sampledAnisotropicIntensity_div_sub_isBigO_id :
    (fun h ↦ sampledAnisotropicIntensity f h C A / h - anisotropicIntensity f C A)
      =O[𝓝[>] 0] id :=
  sampledAnisotropicIntensity_div_sub_isBigO_id_of_gauge_lipschitz hC hf.locallyLipschitz
    (isForwardComplete_of_lipschitzWith hf)
    (mul_nonneg L.coe_nonneg (div_nonneg (hρ.trans_le hρR).le hρ.le))
    (fun x y ↦ (gauge_sub_bounds_of_ball_sandwich hρ hρR hρC hCR hf x y).1)
    (fun x y ↦ (gauge_sub_bounds_of_ball_sandwich hρ hρR hρC hCR hf x y).2) hA hfin
end BallSandwich
end ProperAnisotropicSampling

/-- **Sharpness of two-sided gauge-Lipschitz hypothesis for step interpolation**
(`\label{rem:anisotropic-sampling-constants}`): on the asymmetric disturbance body
$C = [-1, 4] \subset \mathbb{R}$, the linear field $f(z) = 2 z$ satisfies the forward gauge
inequality $\gamma_C(f(u) - f(v)) \le 2 \gamma_C(u - v)$ for all $u, v \in \mathbb{R}$, yet at
$h = 1, x = 0, e = 1, s = 1$ the linear step-interpolation control satisfies
$\beta_1(1) = 3 / 4 < 1 = \gamma_C(\widetilde{u}(1))$. -/
theorem exists_oneSided_gauge_lipschitz_stepInterpolationControl_gt :
    ∃ (C : Set ℝ) (f : ℝ → ℝ), IsDisturbanceBody C ∧ ContDiff ℝ ⊤ f ∧ IsForwardComplete f ∧
      (∀ u v : ℝ, gauge C (f u - f v) ≤ 2 * gauge C (u - v)) ∧
      betaStep 2 1 (gauge C 1) < gauge C (stepInterpolationControl f 1 0 1 1) := by
  let C : Set ℝ := Icc (-1) 4
  have hC : IsDisturbanceBody C := ⟨isCompact_Icc, convex_Icc (-1) 4, by
    rw [interior_Icc]; exact ⟨by norm_num, by norm_num⟩⟩
  let f : ℝ → ℝ := fun z ↦ 2 * z
  have hlip : LipschitzWith 2 f := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp only [f, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (zero_lt_two' ℝ), NNReal.coe_two]
    exact le_rfl
  have hf_fwd : ∀ u v : ℝ, gauge C (f u - f v) ≤ 2 * gauge C (u - v) := fun u v ↦ by
    have heq : f u - f v = (2 : ℝ) • (u - v) := by dsimp [f]; ring
    rw [heq, hC.gauge_smul_of_nonneg zero_le_two]
  have hg1 : gauge C 1 ≤ 1 / 4 :=
    gauge_le_of_mem (by norm_num) ⟨4, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hgm1 : 1 ≤ gauge C (-1) := by
    rw [← sInf_nonneg_mem_smul_eq_gauge hC.zero_mem (-1)]
    refine le_csInf ⟨1, zero_le_one, -1, ⟨le_rfl, by norm_num⟩, one_smul ℝ (-1)⟩ ?_
    rintro ρ ⟨hρ0, c, hc, hρc⟩; dsimp only [smul_eq_mul] at hρc; nlinarith [hc.1]
  have hu1 : stepInterpolationControl f 1 0 1 1 = -1 := by
    have hf0 : forwardFlow f 1 0 = 0 := by
      refine (eq_forwardFlow_of_isGlobalForwardODESol (γ := fun _ ↦ 0) hlip.locallyLipschitz
        ⟨rfl, fun _ _ ↦ trivial, fun s _ ↦ ?_⟩ zero_le_one).symm
      simpa [f] using (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt
    rw [stepInterpolationControl_def, stepInterpolation_step f one_ne_zero, hf0]
    dsimp [f]; norm_num
  refine ⟨C, f, hC, contDiff_const.mul contDiff_id, isForwardComplete_of_lipschitzWith hlip,
    hf_fwd, ?_⟩
  rw [betaStep_def, hu1]
  linarith

end AnisotropicSamplingLaws
end Papers.arxiv_2608_02933
