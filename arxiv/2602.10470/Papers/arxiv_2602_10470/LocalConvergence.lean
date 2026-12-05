module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-pei Lee, Stephen J. Wright,
   "Revisiting Superlinear Convergence of Proximal Newton-Like Methods to Degenerate Solutions",
   arXiv:2602.10470, https://arxiv.org/abs/2602.10470v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10470.LocalRates
public import PaperLib.Optimization.SteepestDescent.RootConvergence
public import PaperLib.Optimization.TrustRegion.ConvergenceRate

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Local Superlinear Convergence of Inexact Forward-Backward Newton Methods

Local Q-superlinear, R-superlinear, and strong iterate convergence for the damped inexact
forward-backward Newton-like method (`eq:local`, `eq:Bmono`, `eq:stopmono`) on `0 ∈ (A + B)(x)`
under an order-`q` Hölderian error bound (`eq:qmetricmono`) and `p`-Hölder `DA` (`eq:DAholder`).

## Main declarations

- `oneStep_superlinear_holder_pos`, `oneStep_superlinear_holder`,
  `oneStep_superlinear_holder2_pos`, `oneStep_superlinear_holder2`: single-step contraction and
  superlinear decay on non-convex sublevel sets `V = {z | r(z) ≤ ε}`.
- `thm_supermono`, `thm_supermono2`, `ineqmono2_of_ineqmono`, `thm_iterate`: Q-superlinear (`1+s`),
  R-superlinear (`1+s̄`), and strong iterate convergence (`thm:supermono`, `thm:supermono2`,
  `thm:iterate`).
- `ex_ratesmono_item1`, `ex_ratesmono_item1_quadratic`, `ex_ratesmono_item2_equiv`,
  `ex_ratesmono_item2_opt_rho`, `ex_ratesmono_item2_rsuper`, `ex_ratesmono_item3`: convergence
  regimes and parameter equivalences (`ex:ratesmono` Items 1–3).

## Source correspondence

- `degeneratePN_new.tex` (`arXiv:2602.10470`, `CC BY 4.0`, Sec. 2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_10470

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal Asymptotics

section PrivateHelpers

private lemma rpow_le_mul_rpow_of_le {r M e₁ e₂ : ℝ} (hr0 : 0 ≤ r) (hrM : r ≤ M) (hM : 0 < M)
    (he2 : 0 ≤ e₂) (he12 : e₂ ≤ e₁) : r ^ e₁ ≤ M ^ (e₁ - e₂) * r ^ e₂ := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · rcases eq_or_lt_of_le he2 with rfl | he2_pos
    · rcases eq_or_lt_of_le he12 with rfl | he1_pos
      · simp
      · rw [Real.zero_rpow he1_pos.ne']; positivity
    · rw [Real.zero_rpow (lt_of_lt_of_le he2_pos he12).ne', Real.zero_rpow he2_pos.ne', mul_zero]
  · conv_lhs => rw [show e₁ = (e₁ - e₂) + e₂ by ring]
    rw [Real.rpow_add hr_pos]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hr0 hrM (sub_nonneg.mpr he12)) (Real.rpow_nonneg hr0 e₂)

private lemma exists_pos_le_mul_rpow_lt {B C α ε : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (hα : 0 < α)
    (hε : 0 < ε) : ∃ δ ∈ Set.Ioc 0 ε, ∀ r : ℝ, 0 ≤ r → r ≤ δ → C * r ^ α < B := by
  have hden : 0 < 2 * (C + 1) := by linarith [hC]
  let δ₀ : ℝ := (B / (2 * (C + 1))) ^ (1 / α)
  refine ⟨min ε δ₀, ⟨lt_min hε (Real.rpow_pos_of_pos (div_pos hB hden) _), min_le_left _ _⟩,
    fun r hr0 hrδ ↦ ?_⟩
  have hδ₀_pow : δ₀ ^ α = B / (2 * (C + 1)) := by
    dsimp [δ₀]; rw [← Real.rpow_mul (div_pos hB hden).le, one_div_mul_cancel hα.ne', Real.rpow_one]
  calc C * r ^ α ≤ C * (B / (2 * (C + 1))) := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow hr0 (hrδ.trans (min_le_right _ _)) hα.le).trans_eq hδ₀_pow) hC
    _ ≤ (C + 1) * (B / (2 * (C + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_pos hB hden).le
    _ = B / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
    _ < B := half_lt_self hB

private lemma rpow_neg_le_of_le_mul_rpow {d r κ q ρ : ℝ} (hd : 0 < d) (hr : 0 < r) (hκ : 0 < κ)
    (hq : 0 < q) (hρ : 0 ≤ ρ) (hle : d ≤ κ * r ^ q) :
    r ^ (-ρ) ≤ κ ^ (ρ / q) * d ^ (-ρ / q) := by
  have h1 : d ^ (ρ / q) ≤ κ ^ (ρ / q) * r ^ ρ :=
    (Real.rpow_le_rpow hd.le hle (div_nonneg hρ hq.le)).trans_eq (by
      rw [Real.mul_rpow hκ.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
        mul_div_cancel₀ _ hq.ne'])
  rw [Real.rpow_neg hr.le, show -ρ / q = -(ρ / q) by ring, Real.rpow_neg hd.le]
  calc (r ^ ρ)⁻¹ = κ ^ (ρ / q) * (κ ^ (ρ / q) * r ^ ρ)⁻¹ := by
        rw [mul_inv]; field_simp [(Real.rpow_pos_of_pos hκ (ρ / q)).ne']
    _ ≤ κ ^ (ρ / q) * (d ^ (ρ / q))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hd _) h1) (by positivity)

private lemma hasHolderDerivOn_mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p ζ : ℝ} {A : H → H} {DA : H → H →L[ℝ] H} {U₀ V : Set H}
    (hsub : U₀ ⊆ V) (hDA : HasHolderDerivOn p ζ A DA V) : HasHolderDerivOn p ζ A DA U₀ :=
  hasHolderDerivOn_iff.mpr (let h := hasHolderDerivOn_iff.mp hDA; ⟨h.1, h.2.1, h.2.2.1,
    fun z hz ↦ h.2.2.2.1 z (hsub hz), fun x hx y hy ↦ h.2.2.2.2 x (hsub hx) y (hsub hy)⟩)

private lemma isBigO_of_forall_le {f g : ℕ → ℝ} (C : ℝ) (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t)
    (hle : ∀ᶠ t in atTop, f t ≤ C * g t) : f =O[atTop] g := by
  rw [Asymptotics.isBigO_iff]; refine ⟨C, hle.mono fun t ht ↦ ?_⟩
  rw [Real.norm_of_nonneg (hf t), Real.norm_of_nonneg (hg t)]; exact ht

private lemma tendsto_mul_rpow_zero {u : ℕ → ℝ} (hu_nn : ∀ t, 0 ≤ u t) {C α : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hα : 0 < α) : Tendsto (fun t ↦ C * u t ^ α) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t ↦ u t ^ α) atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu
      ((ε / 2) ^ (1 / α)) (Real.rpow_pos_of_pos (half_pos hε) _)
    refine ⟨N, fun t ht ↦ ?_⟩
    have hlt := hN t ht; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn t)] at hlt
    have hle := (Real.rpow_le_rpow (hu_nn t) hlt.le hα.le).trans_eq (by
      rw [← Real.rpow_mul (half_pos hε).le, one_div_mul_cancel hα.ne', Real.rpow_one])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (hu_nn t) α)]; linarith
  simpa using h1.const_mul C

private lemma convergesQSuperlinearlyTo_zero_of_le_mul_rpow {u : ℕ → ℝ} {C s : ℝ}
    (hu_nn : ∀ t, 0 ≤ u t) (hu_lim : Tendsto u atTop (𝓝 0)) (hs : 0 < s)
    (hstep : ∀ t, u (t + 1) ≤ C * u t ^ (1 + s)) :
    Optimization.ConvergesQSuperlinearlyTo u 0 := by
  refine Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul (ε := fun t ↦ C * u t ^ s)
    (tendsto_mul_rpow_zero hu_nn hu_lim hs) (Eventually.of_forall fun t ↦ ?_)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn (t + 1)), Real.dist_eq, sub_zero,
    abs_of_nonneg (hu_nn t)]
  refine (hstep t).trans_eq ?_
  rcases eq_or_lt_of_le (hu_nn t) with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow hs.ne', mul_zero, mul_zero]
  · rw [Real.rpow_add hpos, Real.rpow_one]; ring

private lemma tendsto_fbResNorm_and_infDist_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H → H} {B : H → Set H} {κ ε q ε₁ : ℝ}
    (heb : HasHolderErrorBound A B κ ε q) (hε₁ : ε₁ ≤ ε) {x : ℕ → H}
    (hr_le : ∀ t : ℕ, fbResNorm A B (x t) ≤ ε₁)
    (hr_contr : ∀ t : ℕ, fbResNorm A B (x (t + 1)) ≤ (99 / 100 : ℝ) * fbResNorm A B (x t)) :
    Tendsto (fun t ↦ fbResNorm A B (x t)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ Metric.infDist (x t) (solSet A B)) atTop (𝓝 0) := by
  rw [hasHolderErrorBound_iff] at heb; rcases heb with ⟨hκ, _, hq_pos, heb_bd⟩
  have hgeom : ∀ t : ℕ, fbResNorm A B (x t) ≤ (99 / 100 : ℝ) ^ t * fbResNorm A B (x 0) :=
    Nat.rec (by simp) fun t ih ↦ ((hr_contr t).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))).trans_eq (by rw [pow_succ']; ring)
  have hr_lim := squeeze_zero (fun _ ↦ fbResNorm_nonneg _ _ _) hgeom <| by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 99 / 100)
      (by norm_num : (99 / 100 : ℝ) < 1)).mul_const (fbResNorm A B (x 0))
  exact ⟨hr_lim, squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
    (fun t ↦ heb_bd (x t) ((hr_le t).trans hε₁))
    (tendsto_mul_rpow_zero (fun _ ↦ fbResNorm_nonneg _ _ _) hr_lim hq_pos)⟩

private lemma seq_contraction_of_oneStep {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    {c ρ θ C_J ν ε₁ : ℝ} {x : ℕ → H} {J : ℕ → H →L[ℝ] H} {P : H → H → Prop}
    (hstep : ∀ {xt xnext : H} {Jt : H →L[ℝ] H},
      (fbResNorm A B xt = 0 → xnext = xt) → fbResNorm A B xt ≤ ε₁ →
      (∀ v : H, 0 ≤ ⟪v, Jt v⟫_ℝ) → ‖Jt - DA xt‖ ≤ C_J * fbResNorm A B xt ^ θ →
      inexactResNorm B ((c * fbResNorm A B xt ^ ρ) • ContinuousLinearMap.id ℝ H + Jt) A xt xnext ≤
        ν * fbResNorm A B xt ^ (1 + ρ) →
      fbResNorm A B xnext ≤ (99 / 100 : ℝ) * fbResNorm A B xt ∧ P xt xnext)
    (hseq : IsInexactFBSeq A DA B c ρ θ C_J ν x J)
    (hstop : ∀ t : ℕ, fbResNorm A B (x t) = 0 → x (t + 1) = x t)
    (hr0 : fbResNorm A B (x 0) ≤ ε₁) :
    (∀ t : ℕ, fbResNorm A B (x t) ≤ ε₁) ∧
    (∀ t : ℕ, fbResNorm A B (x (t + 1)) ≤ (99 / 100 : ℝ) * fbResNorm A B (x t)) ∧
    (∀ t : ℕ, P (x t) (x (t + 1))) := by
  rw [isInexactFBSeq_def] at hseq; rcases hseq with ⟨_, _, _, _, _, hseq_t⟩
  have hε₁ : 0 ≤ ε₁ := (fbResNorm_nonneg A B (x 0)).trans hr0
  have hr_le : ∀ t : ℕ, fbResNorm A B (x t) ≤ ε₁ := Nat.rec hr0 fun t ih ↦
    (hstep (hstop t) ih (hseq_t t).1 (hseq_t t).2.1 (hseq_t t).2.2).1.trans (by linarith)
  have h := fun t ↦ hstep (hstop t) (hr_le t) (hseq_t t).1 (hseq_t t).2.1 (hseq_t t).2.2
  exact ⟨hr_le, fun t ↦ (h t).1, fun t ↦ (h t).2⟩

end PrivateHelpers

section OneStepSuperlinear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single-step contraction and superlinear decay under `eq:ineqmono` (`0 < r(x_t) ≤ ε₁`). -/
theorem oneStep_superlinear_holder_pos {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B) (hS : (solSet A B).Nonempty)
    {κ ε q L p ζ : ℝ} (heb : HasHolderErrorBound A B κ ε q) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ {z : H | fbResNorm A B z ≤ ε},
      ∀ y ∈ {z : H | fbResNorm A B z ≤ ε}, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hDA : HasHolderDerivOn p ζ A DA {z : H | fbResNorm A B z ≤ ε})
    {c ρ θ C_J ν : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ) (hCJ : 0 ≤ C_J) (hν : 0 ≤ ν)
    (hIneq : (1 + ρ) * q > 1 ∧ (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1) :
    let s : ℝ := min ((1 + ρ) * q) (min ((1 + p) * q) ((q + p * q - ρ) * (1 + p))) - 1
    0 < s ∧ ∃ ε₁ ∈ Set.Ioc 0 ε, ∃ C_d ≥ 0, ∃ C_r ≥ 0, ∃ C_final ≥ 0,
      ∀ {xt xnext : H} {Jt : H →L[ℝ] H},
        0 < fbResNorm A B xt → fbResNorm A B xt ≤ ε₁ →
        (∀ v : H, 0 ≤ ⟪v, Jt v⟫_ℝ) → ‖Jt - DA xt‖ ≤ C_J * fbResNorm A B xt ^ θ →
        inexactResNorm B ((c * fbResNorm A B xt ^ ρ) • ContinuousLinearMap.id ℝ H + Jt) A xt xnext ≤
          ν * fbResNorm A B xt ^ (1 + ρ) →
        fbResNorm A B xnext ≤ (99 / 100 : ℝ) * fbResNorm A B xt ∧
        fbResNorm A B xnext ≤ C_final * Metric.infDist xt (solSet A B) ^ ((1 + s) / q) ∧
        fbResNorm A B xnext ≤ C_r * fbResNorm A B xt ^ (1 + s) ∧
        Metric.infDist xnext (solSet A B) ≤ C_d * Metric.infDist xt (solSet A B) ^ (1 + s) := by
  intro s
  have hs_pos : 0 < s := by dsimp [s]; linarith [lt_min hIneq.1 (lt_min hIneq.2.1 hIneq.2.2)]
  obtain ⟨_, ε_trap, hε_trap, _, _, htrap⟩ :=
    ball_trap_holder_pos hA hB hS heb hL hlip hDA hc hρ hθ hCJ hν hIneq.2.2
  rw [hasHolderErrorBound_iff] at heb; have hDA' := (hasHolderDerivOn_iff).mp hDA
  rcases heb with ⟨hκ, hε, hq_pos, heb_bd⟩
  have hsq_pos : 0 < (1 + s) / q := div_pos (by linarith) hq_pos
  have hs_eq : 1 + s = min ((1 + ρ) * q) (min ((1 + p) * q) ((q + p * q - ρ) * (1 + p))) := by
    dsimp [s]; ring
  have he1 : (1 + s) / q ≤ 1 + ρ := (div_le_iff₀ hq_pos).mpr (hs_eq ▸ min_le_left _ _)
  have he2 : (1 + s) / q ≤ 1 + p :=
    (div_le_iff₀ hq_pos).mpr (hs_eq ▸ le_trans (min_le_right _ _) (min_le_left _ _))
  have he3 : (1 + s) / q ≤ (1 + p - ρ / q) * (1 + p) := by
    rw [div_le_iff₀ hq_pos, show (1 + p - ρ / q) * (1 + p) * q = (q + p * q - ρ) * (1 + p) by
      field_simp [hq_pos.ne']]
    exact hs_eq ▸ le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨K₁, hK₁, K₂, hK₂, K₃, hK₃, hyt⟩ :=
    oneStep_ytmono hB hS hDA'.1 hDA'.2.2.1 hL hc hρ hθ hCJ hν hε
  let D : ℝ := max 1 (κ * ε ^ q); have hD_pos : 0 < D := by positivity
  let C_final : ℝ := K₁ * D ^ (1 + ρ - (1 + s) / q) + K₂ * D ^ (1 + p - (1 + s) / q) +
    K₃ * (κ ^ (ρ / q)) ^ (1 + p) * D ^ ((1 + p - ρ / q) * (1 + p) - (1 + s) / q)
  have hC_final : 0 ≤ C_final := by positivity
  let C_r : ℝ := C_final * κ ^ ((1 + s) / q); let C_d : ℝ := κ * C_final ^ q
  have hC_r : 0 ≤ C_r := by positivity
  obtain ⟨ε₁, ⟨hε₁_pos, hε₁_trap⟩, hε₁_lt⟩ :=
    exists_pos_le_mul_rpow_lt (by norm_num : (0 : ℝ) < 99 / 100) hC_r hs_pos hε_trap.1
  refine ⟨hs_pos, ε₁, ⟨hε₁_pos, hε₁_trap.trans hε_trap.2⟩, C_d, by positivity, C_r, hC_r,
    C_final, hC_final, ?_⟩
  intro xt xnext Jt hrt_pos hrt_le hJ_psd hJ_err hstop_step
  obtain ⟨xBar, hxBar, happrox, hxt_mem, hxnext_mem, hDA_xt, _⟩ :=
    htrap hrt_pos (hrt_le.trans hε₁_trap) hJ_psd hJ_err hstop_step
  have hrt_eps : fbResNorm A B xt ≤ ε := hrt_le.trans (hε₁_trap.trans hε_trap.2)
  have hsub := ball_subset_resLevel_of_lipschitzOn hA hB hε hL hlip hxBar
  have hlip_sol : ∀ z ∈ solSet A B, ‖A xt - A z‖ ≤ L * ‖xt - z‖ := fun z hz ↦
    hlip xt (hsub hxt_mem) z
      (by simpa [fbResNorm_eq_zero_iff.mpr (mem_solSet_iff.mp hz)] using hε.le)
  have hyt_step := hyt (convex_ball xBar (ε / (L + 2))) (hasHolderDerivOn_mono hsub hDA) hxBar
    (Metric.mem_ball_self (div_pos hε (by linarith))) hxt_mem hxnext_mem happrox hDA_xt
    hlip_sol hrt_pos hrt_eps hJ_psd hJ_err hstop_step
  let rt : ℝ := fbResNorm A B xt; let dt : ℝ := Metric.infDist xt (solSet A B)
  have hLip : rt ≤ (L + 2) * dt := fbResNorm_le_mul_infDist hB hS hL hlip_sol
  have hdt_pos : 0 < dt := by nlinarith
  have hdt_le : dt ≤ κ * rt ^ q := heb_bd xt hrt_eps
  have hdt_D : dt ≤ D := hdt_le.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hrt_pos.le hrt_eps hq_pos.le) hκ.le).trans (le_max_right _ _))
  have hrt_neg := rpow_neg_le_of_le_mul_rpow hdt_pos hrt_pos hκ hq_pos hρ hdt_le
  have h3_pow : (rt ^ (-ρ) * dt ^ (1 + p)) ^ (1 + p) ≤
      (κ ^ (ρ / q)) ^ (1 + p) * dt ^ ((1 + p - ρ / q) * (1 + p)) := by
    have hmul : rt ^ (-ρ) * dt ^ (1 + p) ≤ κ ^ (ρ / q) * dt ^ (1 + p - ρ / q) :=
      (mul_le_mul_of_nonneg_right hrt_neg (Real.rpow_nonneg hdt_pos.le _)).trans_eq (by
        rw [mul_assoc, ← Real.rpow_add hdt_pos, show -ρ / q + (1 + p) = 1 + p - ρ / q by ring])
    exact (Real.rpow_le_rpow (by positivity) hmul (by linarith [hDA'.1])).trans_eq (by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hdt_pos.le])
  have hb : fbResNorm A B xnext ≤ C_final * dt ^ ((1 + s) / q) := by
    have hrp {e : ℝ} (he : (1 + s) / q ≤ e) :
        dt ^ e ≤ D ^ (e - (1 + s) / q) * dt ^ ((1 + s) / q) :=
      rpow_le_mul_rpow_of_le (e₁ := e) (e₂ := (1 + s) / q) hdt_pos.le hdt_D hD_pos hsq_pos.le he
    have h1 : K₁ * dt ^ (1 + ρ) ≤ K₁ * D ^ (1 + ρ - (1 + s) / q) * dt ^ ((1 + s) / q) :=
      (mul_le_mul_of_nonneg_left (hrp he1) hK₁).trans_eq (by ring)
    have h2 : K₂ * dt ^ (1 + p) ≤ K₂ * D ^ (1 + p - (1 + s) / q) * dt ^ ((1 + s) / q) :=
      (mul_le_mul_of_nonneg_left (hrp he2) hK₂).trans_eq (by ring)
    have h3 : K₃ * (rt ^ (-ρ) * dt ^ (1 + p)) ^ (1 + p) ≤ K₃ * (κ ^ (ρ / q)) ^ (1 + p) *
        D ^ ((1 + p - ρ / q) * (1 + p) - (1 + s) / q) * dt ^ ((1 + s) / q) :=
      (mul_le_mul_of_nonneg_left (h3_pow.trans (mul_le_mul_of_nonneg_left (hrp he3)
        (by positivity))) hK₃).trans_eq (by ring)
    dsimp [C_final]; linarith
  have hc_bd : fbResNorm A B xnext ≤ C_r * rt ^ (1 + s) := by
    have hp : dt ^ ((1 + s) / q) ≤ κ ^ ((1 + s) / q) * rt ^ (1 + s) :=
      (Real.rpow_le_rpow hdt_pos.le hdt_le hsq_pos.le).trans_eq (by
        rw [Real.mul_rpow hκ.le (Real.rpow_nonneg hrt_pos.le _), ← Real.rpow_mul hrt_pos.le,
          mul_div_cancel₀ _ hq_pos.ne'])
    exact (hb.trans (mul_le_mul_of_nonneg_left hp hC_final)).trans_eq (by dsimp [C_r]; ring)
  have ha : fbResNorm A B xnext ≤ (99 / 100 : ℝ) * rt := by
    rw [show rt ^ (1 + s) = rt ^ s * rt by
      rw [add_comm, Real.rpow_add hrt_pos, Real.rpow_one], ← mul_assoc] at hc_bd
    exact hc_bd.trans (mul_le_mul_of_nonneg_right (hε₁_lt rt hrt_pos.le hrt_le).le hrt_pos.le)
  have hd : Metric.infDist xnext (solSet A B) ≤ C_d * dt ^ (1 + s) := by
    have hp : fbResNorm A B xnext ^ q ≤ C_final ^ q * dt ^ (1 + s) :=
      (Real.rpow_le_rpow (fbResNorm_nonneg _ _ _) hb hq_pos.le).trans_eq (by
        rw [Real.mul_rpow hC_final (Real.rpow_nonneg hdt_pos.le _),
          ← Real.rpow_mul hdt_pos.le, div_mul_cancel₀ _ hq_pos.ne'])
    exact ((heb_bd xnext (by linarith [ha, hrt_eps])).trans
      (mul_le_mul_of_nonneg_left hp hκ.le)).trans_eq (by dsimp [C_d]; ring)
  exact ⟨ha, hb, hc_bd, hd⟩

/-- Single-step contraction and superlinear decay bounds under `eq:ineqmono` with explicit
zero-residual guard (`fbResNorm A B x_t = 0 → x_{t+1} = x_t`). -/
theorem oneStep_superlinear_holder {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B) (hS : (solSet A B).Nonempty)
    {κ ε q L p ζ : ℝ} (heb : HasHolderErrorBound A B κ ε q) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ {z : H | fbResNorm A B z ≤ ε},
      ∀ y ∈ {z : H | fbResNorm A B z ≤ ε}, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hDA : HasHolderDerivOn p ζ A DA {z : H | fbResNorm A B z ≤ ε})
    {c ρ θ C_J ν : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ) (hCJ : 0 ≤ C_J) (hν : 0 ≤ ν)
    (hIneq : (1 + ρ) * q > 1 ∧ (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1) :
    let s : ℝ := min ((1 + ρ) * q) (min ((1 + p) * q) ((q + p * q - ρ) * (1 + p))) - 1
    0 < s ∧ ∃ ε₁ ∈ Set.Ioc 0 ε, ∃ C_d ≥ 0, ∃ C_r ≥ 0, ∃ C_final ≥ 0,
      ∀ {xt xnext : H} {Jt : H →L[ℝ] H},
        (fbResNorm A B xt = 0 → xnext = xt) → fbResNorm A B xt ≤ ε₁ →
        (∀ v : H, 0 ≤ ⟪v, Jt v⟫_ℝ) → ‖Jt - DA xt‖ ≤ C_J * fbResNorm A B xt ^ θ →
        inexactResNorm B ((c * fbResNorm A B xt ^ ρ) • ContinuousLinearMap.id ℝ H + Jt) A xt xnext ≤
          ν * fbResNorm A B xt ^ (1 + ρ) →
        fbResNorm A B xnext ≤ (99 / 100 : ℝ) * fbResNorm A B xt ∧
        fbResNorm A B xnext ≤ C_final * Metric.infDist xt (solSet A B) ^ ((1 + s) / q) ∧
        fbResNorm A B xnext ≤ C_r * fbResNorm A B xt ^ (1 + s) ∧
        Metric.infDist xnext (solSet A B) ≤ C_d * Metric.infDist xt (solSet A B) ^ (1 + s) := by
  intro s
  obtain ⟨hs_pos, ε₁, hε₁, C_d, hC_d, C_r, hC_r, C_final, hC_final, hstep⟩ :=
    oneStep_superlinear_holder_pos hA hB hS heb hL hlip hDA hc hρ hθ hCJ hν hIneq
  refine ⟨hs_pos, ε₁, hε₁, C_d, hC_d, C_r, hC_r, C_final, hC_final, ?_⟩
  intro xt xnext Jt hstop hrt_le hJ_psd hJ_err hstop_step
  rcases eq_or_lt_of_le (fbResNorm_nonneg A B xt) with h0 | hpos
  · have hdt0 : Metric.infDist xt (solSet A B) = 0 :=
      Metric.infDist_zero_of_mem (mem_solSet_iff.mpr (fbResNorm_eq_zero_iff.mp h0.symm))
    rw [hstop h0.symm, ← h0, hdt0]
    exact ⟨by positivity, by positivity, by positivity, by positivity⟩
  · exact hstep hpos hrt_le hJ_psd hJ_err hstop_step

/-- Single-step contraction and `1 + s̄` residual decay under `eq:ineqmono2` (`0 < r(x_t) ≤ ε₁`). -/
theorem oneStep_superlinear_holder2_pos {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B) (hS : (solSet A B).Nonempty)
    {κ ε q L p ζ : ℝ} (heb : HasHolderErrorBound A B κ ε q) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ {z : H | fbResNorm A B z ≤ ε},
      ∀ y ∈ {z : H | fbResNorm A B z ≤ ε}, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hDA : HasHolderDerivOn p ζ A DA {z : H | fbResNorm A B z ≤ ε})
    {c ρ θ C_J ν : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ) (hCJ : 0 ≤ C_J) (hν : 0 ≤ ν)
    (hIneq2 : (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1 ∧ ρ + q > 1 ∧ ρ > 0) :
    let sBar : ℝ :=
      min ((1 + p) * q) (min ((q + p * q - ρ) * (1 + p)) (min (ρ + q) (1 + ρ))) - 1
    0 < sBar ∧ ∃ ε₁ ∈ Set.Ioc 0 ε, ∃ C_r ≥ 0,
      ∀ {xt xnext : H} {Jt : H →L[ℝ] H},
        0 < fbResNorm A B xt → fbResNorm A B xt ≤ ε₁ →
        (∀ v : H, 0 ≤ ⟪v, Jt v⟫_ℝ) → ‖Jt - DA xt‖ ≤ C_J * fbResNorm A B xt ^ θ →
        inexactResNorm B ((c * fbResNorm A B xt ^ ρ) • ContinuousLinearMap.id ℝ H + Jt) A xt xnext ≤
          ν * fbResNorm A B xt ^ (1 + ρ) →
        fbResNorm A B xnext ≤ (99 / 100 : ℝ) * fbResNorm A B xt ∧
        fbResNorm A B xnext ≤ C_r * fbResNorm A B xt ^ (1 + sBar) := by
  intro sBar
  have hsBar_pos : 0 < sBar := by
    have h1ρ : (1 : ℝ) < 1 + ρ := by linarith [hIneq2.2.2.2]
    dsimp [sBar]; linarith [lt_min hIneq2.1 (lt_min hIneq2.2.1 (lt_min hIneq2.2.2.1 h1ρ))]
  obtain ⟨_, ε_trap, hε_trap, _, _, htrap⟩ :=
    ball_trap_holder_pos hA hB hS heb hL hlip hDA hc hρ hθ hCJ hν hIneq2.2.1
  obtain ⟨ε_pb, hε_pb, C_p, hC_p, hpb⟩ :=
    oneStep_pbmono hA hB hS heb hL hlip hDA hc hρ hθ hCJ hν hIneq2.2.1
  rw [hasHolderErrorBound_iff] at heb; have hDA' := (hasHolderDerivOn_iff).mp hDA
  rcases heb with ⟨hκ, hε, hq_pos, heb_bd⟩
  let ε₀ : ℝ := min ε_trap ε_pb; have hε₀_le : ε₀ ≤ ε := (min_le_left _ _).trans hε_trap.2
  let m : ℝ := min 1 (1 + p - ρ / q); have h1p_pos : 0 < 1 + p := by linarith [hDA'.1]
  have hm_pos : 0 < m := lt_min zero_lt_one (by
    rw [show 1 + p - ρ / q = ((1 + p) * q - ρ) / q by field_simp [hq_pos.ne']]
    exact div_pos (by nlinarith [hIneq2.2.1, h1p_pos]) hq_pos)
  have hs1_pos : 0 < 1 + sBar := by linarith
  have hsBar_eq : 1 + sBar =
      min ((1 + p) * q) (min ((q + p * q - ρ) * (1 + p)) (min (ρ + q) (1 + ρ))) := by
    dsimp [sBar]; ring
  have he_p : 1 + sBar ≤ q * m * (1 + p) := by
    dsimp [m]; rcases le_total 1 (1 + p - ρ / q) with hm | hm
    · rw [min_eq_left hm, mul_one, mul_comm q]; exact hsBar_eq ▸ min_le_left _ _
    · rw [min_eq_right hm, show q * (1 + p - ρ / q) * (1 + p) = (q + p * q - ρ) * (1 + p) by
        field_simp [hq_pos.ne']]
      exact hsBar_eq ▸ le_trans (min_le_right _ _) (min_le_left _ _)
  have he_ρ : 1 + sBar ≤ ρ + q * m := by
    dsimp [m]; rcases le_total 1 (1 + p - ρ / q) with hm | hm
    · rw [min_eq_left hm, mul_one]
      exact hsBar_eq ▸ le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    · rw [min_eq_right hm, show ρ + q * (1 + p - ρ / q) = (1 + p) * q by
        field_simp [hq_pos.ne']; ring]
      exact hsBar_eq ▸ min_le_left _ _
  have he_ν : 1 + sBar ≤ 1 + ρ :=
    hsBar_eq ▸ le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  let K : ℝ := C_J * ε ^ (θ - ρ) / c; have hK : 0 ≤ K := by positivity
  let C_r : ℝ := (ζ / (1 + p)) * (C_p * κ ^ m) ^ (1 + p) * ε ^ (q * m * (1 + p) - (1 + sBar)) +
    (1 + K) * c * (C_p * κ ^ m) * ε ^ (ρ + q * m - (1 + sBar)) + ν * ε ^ (1 + ρ - (1 + sBar))
  have hC_r : 0 ≤ C_r := by positivity [hDA'.2.2.1]
  obtain ⟨ε₁, ⟨hε₁_pos, hε₁_le⟩, hε₁_lt⟩ := exists_pos_le_mul_rpow_lt
    (by norm_num : (0 : ℝ) < 99 / 100) hC_r hsBar_pos (lt_min hε_trap.1 hε_pb.1)
  refine ⟨hsBar_pos, ε₁, ⟨hε₁_pos, hε₁_le.trans hε₀_le⟩, C_r, hC_r, ?_⟩
  intro xt xnext Jt hrt_pos hrt_le hJ_psd hJ_err hstop_step
  have hrt_eps : fbResNorm A B xt ≤ ε := hrt_le.trans (hε₁_le.trans hε₀_le)
  obtain ⟨xBar, hxBar, _, hxt_mem, hxnext_mem, _, _⟩ :=
    htrap hrt_pos (hrt_le.trans (hε₁_le.trans (min_le_left _ _))) hJ_psd hJ_err hstop_step
  have hpb_step := hpb hrt_pos (hrt_le.trans (hε₁_le.trans (min_le_right _ _)))
    hJ_psd hJ_err hstop_step
  have hrs := oneStep_rsuper hB (convex_ball xBar (ε / (L + 2)))
    (hasHolderDerivOn_mono (ball_subset_resLevel_of_lipschitzOn hA hB hε hL hlip hxBar) hDA)
    hc hρ hθ hCJ hε hxt_mem hxnext_mem hrt_eps hJ_err hstop_step
  let rt : ℝ := fbResNorm A B xt; let dt : ℝ := Metric.infDist xt (solSet A B)
  have hstep_r : ‖xnext - xt‖ ≤ C_p * κ ^ m * rt ^ (q * m) := by
    have hdt_m : dt ^ m ≤ κ ^ m * rt ^ (q * m) :=
      (Real.rpow_le_rpow Metric.infDist_nonneg (heb_bd xt hrt_eps) hm_pos.le).trans_eq (by
        rw [Real.mul_rpow hκ.le (Real.rpow_nonneg hrt_pos.le _), ← Real.rpow_mul hrt_pos.le])
    exact (hpb_step.trans (mul_le_mul_of_nonneg_left hdt_m hC_p)).trans_eq (by ring)
  have h1 : (ζ / (1 + p)) * ‖xnext - xt‖ ^ (1 + p) ≤ (ζ / (1 + p)) * (C_p * κ ^ m) ^ (1 + p) *
      ε ^ (q * m * (1 + p) - (1 + sBar)) * rt ^ (1 + sBar) := by
    have hp1 : ‖xnext - xt‖ ^ (1 + p) ≤ (C_p * κ ^ m) ^ (1 + p) * rt ^ (q * m * (1 + p)) :=
      (Real.rpow_le_rpow (norm_nonneg _) hstep_r h1p_pos.le).trans_eq (by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hrt_pos.le _),
          ← Real.rpow_mul hrt_pos.le])
    exact (mul_le_mul_of_nonneg_left (hp1.trans (mul_le_mul_of_nonneg_left
      (rpow_le_mul_rpow_of_le hrt_pos.le hrt_eps hε hs1_pos.le he_p) (by positivity)))
      (div_nonneg hDA'.2.2.1 h1p_pos.le)).trans_eq (by ring)
  have h2 : (1 + K) * (c * rt ^ ρ) * ‖xnext - xt‖ ≤
      (1 + K) * c * (C_p * κ ^ m) * ε ^ (ρ + q * m - (1 + sBar)) * rt ^ (1 + sBar) :=
    calc (1 + K) * (c * rt ^ ρ) * ‖xnext - xt‖
        ≤ (1 + K) * (c * rt ^ ρ) * (C_p * κ ^ m * rt ^ (q * m)) := by gcongr
      _ = (1 + K) * c * (C_p * κ ^ m) * rt ^ (ρ + q * m) := by
          rw [show (1 + K) * (c * rt ^ ρ) * (C_p * κ ^ m * rt ^ (q * m)) =
            (1 + K) * c * (C_p * κ ^ m) * (rt ^ ρ * rt ^ (q * m)) by ring,
            ← Real.rpow_add hrt_pos]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (rpow_le_mul_rpow_of_le hrt_pos.le hrt_eps hε hs1_pos.le
          he_ρ) (by positivity)).trans_eq (by ring)
  have h3 : ν * rt ^ (1 + ρ) ≤ ν * ε ^ (1 + ρ - (1 + sBar)) * rt ^ (1 + sBar) :=
    (mul_le_mul_of_nonneg_left
      (rpow_le_mul_rpow_of_le hrt_pos.le hrt_eps hε hs1_pos.le he_ν) hν).trans_eq (by ring)
  have hr_bd : fbResNorm A B xnext ≤ C_r * rt ^ (1 + sBar) := by dsimp [C_r]; linarith [hrs]
  refine ⟨hr_bd.trans ?_, hr_bd⟩
  rw [show rt ^ (1 + sBar) = rt ^ sBar * rt by
    rw [add_comm, Real.rpow_add hrt_pos, Real.rpow_one], ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hε₁_lt rt hrt_pos.le hrt_le).le hrt_pos.le

/-- Single-step contraction and `1 + s̄` residual decay under `eq:ineqmono2` with zero-residual
guard (`fbResNorm A B x_t = 0 → x_{t+1} = x_t`). -/
theorem oneStep_superlinear_holder2 {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B) (hS : (solSet A B).Nonempty)
    {κ ε q L p ζ : ℝ} (heb : HasHolderErrorBound A B κ ε q) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ {z : H | fbResNorm A B z ≤ ε},
      ∀ y ∈ {z : H | fbResNorm A B z ≤ ε}, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hDA : HasHolderDerivOn p ζ A DA {z : H | fbResNorm A B z ≤ ε})
    {c ρ θ C_J ν : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ) (hCJ : 0 ≤ C_J) (hν : 0 ≤ ν)
    (hIneq2 : (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1 ∧ ρ + q > 1 ∧ ρ > 0) :
    let sBar : ℝ :=
      min ((1 + p) * q) (min ((q + p * q - ρ) * (1 + p)) (min (ρ + q) (1 + ρ))) - 1
    0 < sBar ∧ ∃ ε₁ ∈ Set.Ioc 0 ε, ∃ C_r ≥ 0,
      ∀ {xt xnext : H} {Jt : H →L[ℝ] H},
        (fbResNorm A B xt = 0 → xnext = xt) → fbResNorm A B xt ≤ ε₁ →
        (∀ v : H, 0 ≤ ⟪v, Jt v⟫_ℝ) → ‖Jt - DA xt‖ ≤ C_J * fbResNorm A B xt ^ θ →
        inexactResNorm B ((c * fbResNorm A B xt ^ ρ) • ContinuousLinearMap.id ℝ H + Jt) A xt xnext ≤
          ν * fbResNorm A B xt ^ (1 + ρ) →
        fbResNorm A B xnext ≤ (99 / 100 : ℝ) * fbResNorm A B xt ∧
        fbResNorm A B xnext ≤ C_r * fbResNorm A B xt ^ (1 + sBar) := by
  intro sBar
  obtain ⟨hsBar_pos, ε₁, hε₁, C_r, hC_r, hstep⟩ :=
    oneStep_superlinear_holder2_pos hA hB hS heb hL hlip hDA hc hρ hθ hCJ hν hIneq2
  refine ⟨hsBar_pos, ε₁, hε₁, C_r, hC_r, ?_⟩
  intro xt xnext Jt hstop hrt_le hJ_psd hJ_err hstop_step
  rcases eq_or_lt_of_le (fbResNorm_nonneg A B xt) with h0 | hpos
  · rw [hstop h0.symm, ← h0]; exact ⟨by linarith, by positivity⟩
  · exact hstep hpos hrt_le hJ_psd hJ_err hstop_step

end OneStepSuperlinear

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Local Q-superlinear convergence of order `1 + s` for both `{r_t}` and `{d_t}`
(`thm:supermono`, `eq:ineqmono`, `eq:superconvmono`). -/
theorem thm_supermono {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B) (hS : (solSet A B).Nonempty)
    {κ ε q L p ζ : ℝ} (heb : HasHolderErrorBound A B κ ε q) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ {z : H | fbResNorm A B z ≤ ε},
      ∀ y ∈ {z : H | fbResNorm A B z ≤ ε}, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hDA : HasHolderDerivOn p ζ A DA {z : H | fbResNorm A B z ≤ ε})
    {c ρ θ C_J ν : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ) (hCJ : 0 ≤ C_J) (hν : 0 ≤ ν)
    (hIneq : (1 + ρ) * q > 1 ∧ (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1) :
    let s : ℝ := min ((1 + ρ) * q) (min ((1 + p) * q) ((q + p * q - ρ) * (1 + p))) - 1
    0 < s ∧ ∃ ε₁ ∈ Set.Ioc 0 ε, ∃ C_r ≥ 0, ∃ C_d ≥ 0,
      ∀ {x : ℕ → H} {J : ℕ → H →L[ℝ] H},
        IsInexactFBSeq A DA B c ρ θ C_J ν x J →
        (∀ t : ℕ, fbResNorm A B (x t) = 0 → x (t + 1) = x t) →
        fbResNorm A B (x 0) ≤ ε₁ →
        (∀ t : ℕ, fbResNorm A B (x t) ≤ ε₁) ∧
        (∀ t : ℕ, fbResNorm A B (x (t + 1)) ≤ (99 / 100 : ℝ) * fbResNorm A B (x t)) ∧
        Tendsto (fun t ↦ fbResNorm A B (x t)) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ Metric.infDist (x t) (solSet A B)) atTop (𝓝 0) ∧
        (∀ t : ℕ, fbResNorm A B (x (t + 1)) ≤ C_r * fbResNorm A B (x t) ^ (1 + s)) ∧
        (∀ t : ℕ, Metric.infDist (x (t + 1)) (solSet A B) ≤
          C_d * Metric.infDist (x t) (solSet A B) ^ (1 + s)) ∧
        ((fun t ↦ fbResNorm A B (x (t + 1))) =O[atTop] (fun t ↦ fbResNorm A B (x t) ^ (1 + s))) ∧
        ((fun t ↦ Metric.infDist (x (t + 1)) (solSet A B)) =O[atTop]
          (fun t ↦ Metric.infDist (x t) (solSet A B) ^ (1 + s))) ∧
        Optimization.ConvergesQSuperlinearlyTo (fun t ↦ fbResNorm A B (x t)) 0 ∧
        Optimization.ConvergesQSuperlinearlyTo (fun t ↦ Metric.infDist (x t) (solSet A B)) 0 := by
  intro s
  obtain ⟨hs_pos, ε₁, hε₁, C_d, hC_d, C_r, hC_r, _, _, hstep⟩ :=
    oneStep_superlinear_holder hA hB hS heb hL hlip hDA hc hρ hθ hCJ hν hIneq
  refine ⟨hs_pos, ε₁, hε₁, C_r, hC_r, C_d, hC_d, fun hseq hstop hr0 ↦ ?_⟩
  obtain ⟨hr_le, hr_contr, hdec⟩ := seq_contraction_of_oneStep (P := fun xt xnext ↦
    fbResNorm A B xnext ≤ C_r * fbResNorm A B xt ^ (1 + s) ∧
      Metric.infDist xnext (solSet A B) ≤ C_d * Metric.infDist xt (solSet A B) ^ (1 + s))
    (fun h0 h1 h2 h3 h4 ↦ let h := hstep h0 h1 h2 h3 h4; ⟨h.1, h.2.2.1, h.2.2.2⟩)
    hseq hstop hr0
  have hr_sup := fun t ↦ (hdec t).1; have hd_sup := fun t ↦ (hdec t).2
  obtain ⟨hr_lim, hd_lim⟩ := tendsto_fbResNorm_and_infDist_zero heb hε₁.2 hr_le hr_contr
  exact ⟨hr_le, hr_contr, hr_lim, hd_lim, hr_sup, hd_sup,
    isBigO_of_forall_le C_r (fun _ ↦ fbResNorm_nonneg _ _ _)
      (fun _ ↦ Real.rpow_nonneg (fbResNorm_nonneg _ _ _) _) (Eventually.of_forall hr_sup),
    isBigO_of_forall_le C_d (fun _ ↦ Metric.infDist_nonneg)
      (fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg _) (Eventually.of_forall hd_sup),
    convergesQSuperlinearlyTo_zero_of_le_mul_rpow (fun _ ↦ fbResNorm_nonneg _ _ _)
      hr_lim hs_pos hr_sup,
    convergesQSuperlinearlyTo_zero_of_le_mul_rpow (fun _ ↦ Metric.infDist_nonneg)
      hd_lim hs_pos hd_sup⟩

/-- For `q ≤ 1` and `ρ ≥ 0`, `eq:ineqmono` implies `eq:ineqmono2` (`L790–791`). -/
theorem ineqmono2_of_ineqmono {p q ρ : ℝ} (hq : q ≤ 1) (hρ : 0 ≤ ρ)
    (hIneq : (1 + ρ) * q > 1 ∧ (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1) :
    (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1 ∧ ρ + q > 1 ∧ ρ > 0 := by
  have hρ_pos : 0 < ρ := by
    by_contra hle; have hρ0 : ρ = 0 := le_antisymm (not_lt.mp hle) hρ
    rw [hρ0, add_zero, one_mul] at hIneq; linarith [hIneq.1, hq]
  exact ⟨hIneq.2.1, hIneq.2.2, by linarith [hIneq.1, mul_le_of_le_one_right hρ hq], hρ_pos⟩

/-- Local Q-superlinear convergence of `{r_t}` (`1 + s̄`) and R-superlinear convergence of
`{d_t}` (`thm:supermono2`, `eq:ineqmono2`, `eq:superconvmono2`, `eq:s2`). -/
theorem thm_supermono2 {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B) (hS : (solSet A B).Nonempty)
    {κ ε q L p ζ : ℝ} (heb : HasHolderErrorBound A B κ ε q) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ {z : H | fbResNorm A B z ≤ ε},
      ∀ y ∈ {z : H | fbResNorm A B z ≤ ε}, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hDA : HasHolderDerivOn p ζ A DA {z : H | fbResNorm A B z ≤ ε})
    {c ρ θ C_J ν : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ) (hCJ : 0 ≤ C_J) (hν : 0 ≤ ν)
    (hIneq2 : (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1 ∧ ρ + q > 1 ∧ ρ > 0) :
    let sBar : ℝ :=
      min ((1 + p) * q) (min ((q + p * q - ρ) * (1 + p)) (min (ρ + q) (1 + ρ))) - 1
    0 < sBar ∧ ∃ ε₁ ∈ Set.Ioc 0 ε, ∃ C_r ≥ 0,
      ∀ {x : ℕ → H} {J : ℕ → H →L[ℝ] H},
        IsInexactFBSeq A DA B c ρ θ C_J ν x J →
        (∀ t : ℕ, fbResNorm A B (x t) = 0 → x (t + 1) = x t) →
        fbResNorm A B (x 0) ≤ ε₁ →
        (∀ t : ℕ, fbResNorm A B (x t) ≤ ε₁) ∧
        (∀ t : ℕ, fbResNorm A B (x (t + 1)) ≤ (99 / 100 : ℝ) * fbResNorm A B (x t)) ∧
        Tendsto (fun t ↦ fbResNorm A B (x t)) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ Metric.infDist (x t) (solSet A B)) atTop (𝓝 0) ∧
        (∀ t : ℕ, fbResNorm A B (x (t + 1)) ≤ C_r * fbResNorm A B (x t) ^ (1 + sBar)) ∧
        ((fun t ↦ fbResNorm A B (x (t + 1))) =O[atTop] (fun t ↦ fbResNorm A B (x t) ^ (1 + sBar))) ∧
        Optimization.ConvergesQSuperlinearlyTo (fun t ↦ fbResNorm A B (x t)) 0 ∧
        Optimization.ConvergesRSuperlinearlyTo (fun t ↦ Metric.infDist (x t) (solSet A B)) 0 := by
  intro sBar
  obtain ⟨hsBar_pos, ε₁, hε₁, C_r, hC_r, hstep⟩ :=
    oneStep_superlinear_holder2 hA hB hS heb hL hlip hDA hc hρ hθ hCJ hν hIneq2
  refine ⟨hsBar_pos, ε₁, hε₁, C_r, hC_r, fun {x _} hseq hstop hr0 ↦ ?_⟩
  obtain ⟨hr_le, hr_contr, hr_sup⟩ := seq_contraction_of_oneStep (P := fun xt xnext ↦
    fbResNorm A B xnext ≤ C_r * fbResNorm A B xt ^ (1 + sBar)) hstep hseq hstop hr0
  obtain ⟨hr_lim, hd_lim⟩ := tendsto_fbResNorm_and_infDist_zero heb hε₁.2 hr_le hr_contr
  have hd_rsup : Optimization.ConvergesRSuperlinearlyTo
      (fun t ↦ Metric.infDist (x t) (solSet A B)) 0 := by
    rw [Optimization.convergesRSuperlinearlyTo_iff_exists_nonneg_qSuperlinear_majorant]
    rw [hasHolderErrorBound_iff] at heb; rcases heb with ⟨hκ, _, hq_pos, heb_bd⟩
    let dHat : ℕ → ℝ := fun t ↦ κ * fbResNorm A B (x t) ^ q
    refine ⟨dHat, fun t ↦ mul_nonneg hκ.le (Real.rpow_nonneg (fbResNorm_nonneg _ _ _) _), ?_,
      fun t ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
        exact heb_bd _ ((hr_le t).trans hε₁.2)⟩
    refine convergesQSuperlinearlyTo_zero_of_le_mul_rpow (C := C_r ^ q * κ ^ (-sBar))
      (fun t ↦ mul_nonneg hκ.le (Real.rpow_nonneg (fbResNorm_nonneg _ _ _) _))
      (tendsto_mul_rpow_zero (fun _ ↦ fbResNorm_nonneg _ _ _) hr_lim hq_pos)
      hsBar_pos fun t ↦ ?_
    have hpow : fbResNorm A B (x (t + 1)) ^ q ≤
        C_r ^ q * fbResNorm A B (x t) ^ (q * (1 + sBar)) :=
      (Real.rpow_le_rpow (fbResNorm_nonneg _ _ _) (hr_sup t) hq_pos.le).trans_eq (by
        rw [Real.mul_rpow hC_r (Real.rpow_nonneg (fbResNorm_nonneg _ _ _) _),
          ← Real.rpow_mul (fbResNorm_nonneg _ _ _), mul_comm (1 + sBar) q])
    calc dHat (t + 1) ≤ κ * (C_r ^ q * fbResNorm A B (x t) ^ (q * (1 + sBar))) := by
          dsimp [dHat]; gcongr
      _ = C_r ^ q * κ ^ (-sBar) * dHat t ^ (1 + sBar) := by
          dsimp [dHat]; rw [Real.mul_rpow hκ.le (Real.rpow_nonneg (fbResNorm_nonneg _ _ _) _),
            ← Real.rpow_mul (fbResNorm_nonneg _ _ _), ← mul_assoc,
            show κ * C_r ^ q = C_r ^ q * (κ ^ (-sBar) * κ ^ (1 + sBar)) by
              rw [← Real.rpow_add hκ, show -sBar + (1 + sBar) = 1 by ring, Real.rpow_one,
                mul_comm]]; ring
  exact ⟨hr_le, hr_contr, hr_lim, hd_lim, hr_sup,
    isBigO_of_forall_le C_r (fun _ ↦ fbResNorm_nonneg _ _ _)
      (fun _ ↦ Real.rpow_nonneg (fbResNorm_nonneg _ _ _) _) (Eventually.of_forall hr_sup),
    convergesQSuperlinearlyTo_zero_of_le_mul_rpow (fun _ ↦ fbResNorm_nonneg _ _ _)
      hr_lim hsBar_pos hr_sup,
    hd_rsup⟩

/-- Strong iterate convergence `{x_t} → x^* ∈ solSet A B` (`thm:iterate`). -/
theorem thm_iterate {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B) (hS : (solSet A B).Nonempty)
    {κ ε q L p ζ : ℝ} (heb : HasHolderErrorBound A B κ ε q) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ {z : H | fbResNorm A B z ≤ ε},
      ∀ y ∈ {z : H | fbResNorm A B z ≤ ε}, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hDA : HasHolderDerivOn p ζ A DA {z : H | fbResNorm A B z ≤ ε})
    {c ρ θ C_J ν : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ) (hCJ : 0 ≤ C_J) (hν : 0 ≤ ν)
    (hIneq : ((1 + ρ) * q > 1 ∧ (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1) ∨
      ((1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1 ∧ ρ + q > 1 ∧ ρ > 0)) :
    ∃ ε₁ ∈ Set.Ioc 0 ε, ∀ {x : ℕ → H} {J : ℕ → H →L[ℝ] H},
      IsInexactFBSeq A DA B c ρ θ C_J ν x J →
      (∀ t : ℕ, fbResNorm A B (x t) = 0 → x (t + 1) = x t) →
      fbResNorm A B (x 0) ≤ ε₁ →
      ∃ xStar ∈ solSet A B, Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨hτ_pos, ε_trap, hε_trap, C_step, hC_step, htrap⟩ := ball_trap_holder_pos hA hB hS heb hL
    hlip hDA hc hρ hθ hCJ hν (hIneq.elim (fun h ↦ h.2.2) (fun h ↦ h.2.1))
  obtain ⟨ε_rate, hε_rate, hrate⟩ : ∃ ε₁ ∈ Set.Ioc 0 ε, ∀ {x : ℕ → H} {J : ℕ → H →L[ℝ] H},
      IsInexactFBSeq A DA B c ρ θ C_J ν x J → (∀ t, fbResNorm A B (x t) = 0 → x (t + 1) = x t) →
      fbResNorm A B (x 0) ≤ ε₁ → (∀ t, fbResNorm A B (x t) ≤ ε₁) ∧
        (∀ t, fbResNorm A B (x (t + 1)) ≤ (99 / 100 : ℝ) * fbResNorm A B (x t)) := by
    rcases hIneq with h1 | h2
    · obtain ⟨_, ε_r, hε_r, _, _, _, _, hm⟩ := thm_supermono hA hB hS heb hL hlip hDA hc hρ hθ
        hCJ hν h1; exact ⟨ε_r, hε_r, fun hs hst hr0 ↦ ⟨(hm hs hst hr0).1, (hm hs hst hr0).2.1⟩⟩
    · obtain ⟨_, ε_r, hε_r, _, _, hm⟩ := thm_supermono2 hA hB hS heb hL hlip hDA hc hρ hθ
        hCJ hν h2; exact ⟨ε_r, hε_r, fun hs hst hr0 ↦ ⟨(hm hs hst hr0).1, (hm hs hst hr0).2.1⟩⟩
  refine ⟨min ε_trap ε_rate, ⟨lt_min hε_trap.1 hε_rate.1, (min_le_left _ _).trans hε_trap.2⟩,
    fun {x _} hseq hstop hr0 ↦ ?_⟩
  obtain ⟨hr_le_rate, hr_contr⟩ := hrate hseq hstop (hr0.trans (min_le_right _ _))
  have hr_le_trap : ∀ t : ℕ, fbResNorm A B (x t) ≤ ε_trap := Nat.rec (hr0.trans (min_le_left _ _))
    fun t ih ↦ (hr_contr t).trans (by linarith [hε_trap.1])
  rw [isInexactFBSeq_def] at hseq; rcases hseq with ⟨_, _, _, _, _, hseq_t⟩
  let τ : ℝ := min q (min ((1 + p) * q - ρ) (min 1 (1 + ρ)))
  let η : ℝ := (99 / 100 : ℝ) ^ τ
  have hr_geom : ∀ t : ℕ, fbResNorm A B (x t) ≤ (99 / 100 : ℝ) ^ t * fbResNorm A B (x 0) :=
    Nat.rec (by simp) fun t ih ↦ ((hr_contr t).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))).trans_eq (by rw [pow_succ']; ring)
  have hstep_sum : ∀ t : ℕ, dist (x (t + 1)) (x t) ≤
      (C_step * fbResNorm A B (x 0) ^ τ) * η ^ t := fun t ↦ by
    rw [dist_eq_norm]
    have hpow_step : ‖x (t + 1) - x t‖ ≤ C_step * fbResNorm A B (x t) ^ τ := by
      rcases eq_or_lt_of_le (fbResNorm_nonneg A B (x t)) with h0 | hpos
      · rw [hstop t h0.symm, sub_self, norm_zero]
        exact mul_nonneg hC_step (Real.rpow_nonneg (fbResNorm_nonneg _ _ _) _)
      · obtain ⟨_, _, _, _, _, _, hbd⟩ :=
          htrap hpos (hr_le_trap t) (hseq_t t).1 (hseq_t t).2.1 (hseq_t t).2.2
        exact hbd
    have hpow_geom : fbResNorm A B (x t) ^ τ ≤ fbResNorm A B (x 0) ^ τ * η ^ t :=
      (Real.rpow_le_rpow (fbResNorm_nonneg _ _ _) (hr_geom t) hτ_pos.le).trans_eq (by
        dsimp [η]; rw [Real.mul_rpow (pow_nonneg (by norm_num) _) (fbResNorm_nonneg _ _ _),
          ← Real.rpow_natCast (99 / 100 : ℝ), ← Real.rpow_natCast ((99 / 100 : ℝ) ^ τ),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (t : ℝ) τ]; ring)
    exact (hpow_step.trans (mul_le_mul_of_nonneg_left hpow_geom hC_step)).trans_eq (by ring)
  have hdist_summ : Summable (fun t : ℕ ↦ dist (x t) (x (t + 1))) := by
    simpa only [dist_comm] using Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) hstep_sum
      ((summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_lt_one (by norm_num) (by norm_num) hτ_pos)).mul_left _)
  obtain ⟨xStar, hxStar_lim⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist_summ)
  exact ⟨xStar, mem_solSet_iff.mpr (fbResNorm_eq_zero_iff.mp (tendsto_nhds_unique
    (((continuous_fbResNorm hA hB).continuousAt (x := xStar)).tendsto.comp hxStar_lim)
    (tendsto_fbResNorm_and_infDist_zero heb hε_rate.2 hr_le_rate hr_contr).1)), hxStar_lim⟩

end MainTheorems

section ConvergenceRegimes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Convergence regime Item 1 (`ex:ratesmono`): for `p = 1`, `q = ρ = 1` gives `s = 1`
(quadratic), and `1 ≤ ρ ≤ q` gives `1 ≤ s`. -/
theorem ex_ratesmono_item1 {p q ρ : ℝ} (hp : p = 1) :
    (ρ = 1 ∧ q = 1 →
      ((1 + ρ) * q > 1 ∧ (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1) ∧
      min ((1 + ρ) * q) (min ((1 + p) * q) ((q + p * q - ρ) * (1 + p))) - 1 = 1) ∧
    (1 ≤ ρ ∧ ρ ≤ q →
      ((1 + ρ) * q > 1 ∧ (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1) ∧
      1 ≤ min ((1 + ρ) * q) (min ((1 + p) * q) ((q + p * q - ρ) * (1 + p))) - 1) := by
  subst hp; refine ⟨fun ⟨hρ, hq⟩ ↦ by subst hρ hq; norm_num, fun ⟨hρ1, hρq⟩ ↦ ⟨⟨by nlinarith,
    by linarith, by linarith⟩, by simp only [le_sub_iff_add_le, le_min_iff]; norm_num; exact
    ⟨by nlinarith, by linarith, by linarith⟩⟩⟩

/-- Quadratic convergence realization (`ex:ratesmono` Item 1, `p = q = ρ = 1`). -/
theorem ex_ratesmono_item1_quadratic {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B) (hS : (solSet A B).Nonempty)
    {κ ε L ζ : ℝ} (heb : HasHolderErrorBound A B κ ε 1) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ {z : H | fbResNorm A B z ≤ ε},
      ∀ y ∈ {z : H | fbResNorm A B z ≤ ε}, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hDA : HasHolderDerivOn 1 ζ A DA {z : H | fbResNorm A B z ≤ ε})
    {c θ C_J ν : ℝ} (hc : 0 < c) (hθ : 1 ≤ θ) (hCJ : 0 ≤ C_J) (hν : 0 ≤ ν) :
    ∃ ε₁ ∈ Set.Ioc 0 ε, ∃ C_r ≥ 0, ∃ C_d ≥ 0,
      ∀ {x : ℕ → H} {J : ℕ → H →L[ℝ] H},
        IsInexactFBSeq A DA B c 1 θ C_J ν x J →
        (∀ t : ℕ, fbResNorm A B (x t) = 0 → x (t + 1) = x t) →
        fbResNorm A B (x 0) ≤ ε₁ →
        (∀ t : ℕ, fbResNorm A B (x (t + 1)) ≤ C_r * fbResNorm A B (x t) ^ (2 : ℝ)) ∧
        (∀ t : ℕ, Metric.infDist (x (t + 1)) (solSet A B) ≤
          C_d * Metric.infDist (x t) (solSet A B) ^ (2 : ℝ)) := by
  have h1 := (ex_ratesmono_item1 (p := 1) (q := 1) (ρ := 1) rfl).1 ⟨rfl, rfl⟩
  obtain ⟨_, ε₁, hε₁, C_r, hC_r, C_d, hC_d, hmain⟩ :=
    thm_supermono hA hB hS heb hL hlip hDA hc zero_le_one hθ hCJ hν h1.1
  refine ⟨ε₁, hε₁, C_r, hC_r, C_d, hC_d, fun hseq hstop hr0 ↦ ?_⟩
  have hres := hmain hseq hstop hr0
  rw [show (1 : ℝ) + (min ((1 + 1) * 1) (min ((1 + 1) * 1) ((1 + 1 * 1 - 1) * (1 + 1))) - 1) =
    2 by norm_num] at hres
  exact ⟨hres.2.2.2.2.1, hres.2.2.2.2.2.1⟩

/-- Parameter equivalence in `ex:ratesmono` Item 2 (`L805–828`) for `p = 1` and `q ∈ (0, 1]`. -/
theorem ex_ratesmono_item2_equiv {q ρ : ℝ} (hq0 : 0 < q) :
    (2 * q > 1 ∧ (1 + ρ) * q > 1 ∧ 2 * (2 * q - ρ) > 1 ↔
      q > 1 / 2 ∧ ρ > (1 - q) / q ∧ 2 * q - 1 / 2 > ρ) ∧
    (q > 1 / 2 ∧ ρ > (1 - q) / q ∧ 2 * q - 1 / 2 > ρ ↔
      q > 1 / 2 ∧ q > (-1 + Real.sqrt 33) / 8 ∧ ρ ∈ Set.Ioo ((1 - q) / q) (2 * q - 1 / 2)) := by
  have h_eq1 : (1 + ρ) * q > 1 ↔ ρ > (1 - q) / q := by
    rw [gt_iff_lt, gt_iff_lt, div_lt_iff₀ hq0]; constructor <;> intro h <;> linarith
  refine ⟨by rw [h_eq1]; constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    exact ⟨by linarith, h2, by linarith⟩, ?_⟩
  let q₀ : ℝ := (-1 + Real.sqrt 33) / 8; let q₁ : ℝ := (-1 - Real.sqrt 33) / 8
  have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hsqp : 0 < Real.sqrt 33 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨fun ⟨hq_half, hρ_low, hρ_high⟩ ↦ ?_, fun ⟨hq_half, _, hρ_mem⟩ ↦
    ⟨hq_half, hρ_mem.1, hρ_mem.2⟩⟩
  have hmul := mul_lt_mul_of_pos_right (hρ_low.trans hρ_high) (by linarith : 0 < 2 * q)
  have hl : (1 - q) / q * (2 * q) = 2 - 2 * q := by field_simp [hq0.ne']
  have hquad : 0 < 4 * (q - q₀) * (q - q₁) := by
    dsimp [q₀, q₁]; linarith [show 4 * (q - (-1 + Real.sqrt 33) / 8) *
      (q - (-1 - Real.sqrt 33) / 8) = 4 * q ^ 2 + q - (Real.sqrt 33 ^ 2 - 1) / 16 by ring,
      show (2 * q - 1 / 2) * (2 * q) = 4 * q ^ 2 - q by ring]
  have hmul' : 0 < 4 * (q - q₀) := by nlinarith [show 0 < q - q₁ by dsimp [q₁]; linarith]
  dsimp [q₀] at hmul'; exact ⟨hq_half, by linarith [hmul'], ⟨hρ_low, hρ_high⟩⟩

/-- Optimal damping `ρ = (√33 - 3) / 4` (`ex:ratesmono` Item 2) satisfies `eq:ineqmono`. -/
theorem ex_ratesmono_item2_opt_rho {q : ℝ} (hq : q > (-1 + Real.sqrt 33) / 8) :
    let ρ : ℝ := (Real.sqrt 33 - 3) / 4
    0 < ρ ∧ (1 + ρ) * q > 1 ∧ (1 + 1) * q > 1 ∧ (q + 1 * q - ρ) * (1 + 1) > 1 := by
  intro ρ
  have h5 : (5 : ℝ) < Real.sqrt 33 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let q₀ : ℝ := (-1 + Real.sqrt 33) / 8
  have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hq₀_id : (1 + ρ) * q₀ = 1 := by
    dsimp [ρ, q₀]; linarith [show (1 + (Real.sqrt 33 - 3) / 4) *
      ((-1 + Real.sqrt 33) / 8) = (Real.sqrt 33 ^ 2 - 1) / 32 by ring]
  have hq_gt : q₀ < q := hq
  have h1ρ : 0 < 1 + ρ := by dsimp [ρ]; linarith
  exact ⟨by dsimp [ρ]; linarith, lt_of_eq_of_lt hq₀_id.symm (mul_lt_mul_of_pos_left hq_gt h1ρ),
    by linarith, by rw [show ρ = 2 * q₀ - 1 / 2 by dsimp [ρ, q₀]; ring]; linarith [hq_gt]⟩

/-- `R`-superlinear regime (`ex:ratesmono` Item 2, `L843–855`) for `p = 1`. -/
theorem ex_ratesmono_item2_rsuper {q ρ : ℝ} :
    (((1 + 1) * q > 1 ∧ (q + 1 * q - ρ) * (1 + 1) > 1 ∧ ρ + q > 1 ∧ ρ > 0) ↔
      (0 < ρ ∧ q > 1 / 2 ∧ ρ + q > 1 ∧ 4 * q - 2 * ρ > 1)) ∧
    (q > 1 / 2 → ρ = 1 / 2 →
      (1 + 1) * q > 1 ∧ (q + 1 * q - ρ) * (1 + 1) > 1 ∧ ρ + q > 1 ∧ ρ > 0) :=
  ⟨⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h4, by linarith, h3, by linarith⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, h3, h1⟩⟩,
    fun hq hρ ↦ by subst hρ; exact ⟨by linarith, by linarith, by linarith, by norm_num⟩⟩

/-- Superlinear regime (`ex:ratesmono` Item 3, `L857`): for `q = 1` and `p > 0`, any
`ρ ∈ (0, p)` satisfies both `eq:ineqmono` and `eq:ineqmono2`. -/
theorem ex_ratesmono_item3 {p ρ : ℝ} (hp : 0 < p) (hρ : ρ ∈ Set.Ioo 0 p) :
    ((1 + ρ) * 1 > 1 ∧ (1 + p) * 1 > 1 ∧ (1 + p * 1 - ρ) * (1 + p) > 1) ∧
    ((1 + p) * 1 > 1 ∧ (1 + p * 1 - ρ) * (1 + p) > 1 ∧ ρ + 1 > 1 ∧ ρ > 0) := by
  have h1 : 1 < (1 + p * 1 - ρ) * (1 + p) := by nlinarith [hρ.1, hρ.2]
  exact ⟨⟨by linarith [hρ.1], by linarith [hp], h1⟩,
    ⟨by linarith [hp], h1, by linarith [hρ.1], hρ.1⟩⟩

end ConvergenceRegimes

end Papers.arxiv_2602_10470
