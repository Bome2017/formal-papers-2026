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
public import PaperLib.Optimization.TrustRegion.ConvergenceRate

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Superlinear Convergence Under Uniformly Continuous Jacobians (`q = 1`)

Appendix A (`cor:cont`, `eq:damp`, `eq:omegas`) of `arXiv:2602.10470`: when the error bound
holds with `q = 1` and `DA` is merely uniformly continuous with modulus `ω₁` bounded by a
constant multiple of a subadditive vanishing modulus `ω₂` (`ω₁ s ≤ β₁ * ω₂ s`), the damped
inexact forward-backward Newton-like method with damping `c * ω₂(r_t)` and inexactness
`ν * ω₂(r_t) * r_t` attains `Q`-superlinear convergence of `{r_t}` and `{d_t}` and strong
convergence of `{x_t}` to a point in `solSet A B`.

## Main declarations

- `oneStep_unicont`: single-step ball-trapping, step-norm, and residual contraction estimates
  under uniformly continuous `DA`.
- `cor_cont`: full `Q`-superlinear residual/distance convergence and strong iterate convergence
  (`cor:cont`, `eq:damp`, `eq:omegas`).

## Source correspondence

- `degeneratePN_new.tex` (`arXiv:2602.10470`, `CC BY 4.0`):
  Appendix A (`L1645–1794`, `eq:modulus`, `eq:subadd`, `cor:cont`, `eq:damp`, `eq:omegas`,
  `eq:unicont`, `eq:xi_bound`, `eq:Hbound`, `eq:pd`).

## Formalization Notes

None in this module; exact metric projections `P_S(x_t)` are replaced by `2`-approximate
projections `exists_mem_solSet_norm_sub_le_two_mul` for general Hilbert spaces.
-/

public section

namespace Papers.arxiv_2602_10470

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal Asymptotics

section UniformContinuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_fderiv_le_of_ball_subset {A : H → H} {DA : H → H →L[ℝ] H}
    {V : Set H} {xBar xt : H} {R L : ℝ} (hL : 0 ≤ L) (hsub : Metric.ball xBar R ⊆ V)
    (hlip : ∀ x ∈ V, ∀ y ∈ V, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hDA : ∀ z ∈ V, HasFDerivAt A (DA z) z) (hxt : xt ∈ Metric.ball xBar R) :
    ‖DA xt‖ ≤ L :=
  norm_fderiv_le_of_lipschitz_nhds hL (hDA xt (hsub hxt))
    (Eventually.mono (Metric.isOpen_ball.mem_nhds hxt) fun y hy ↦
      hlip y (hsub hy) xt (hsub hxt))

private lemma modulus_pos_mul_le {ω : ℝ → ℝ}
    (hω_mono : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ω s ≤ ω t)
    (hω_sub : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ω (s + t) ≤ ω s + ω t)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    let N : ℕ := max 1 (Nat.ceil a)
    ω (a * r) ≤ (N : ℝ) * ω r := by
  intro N
  have hN1 : 1 ≤ N := le_max_left 1 (Nat.ceil a)
  have haN : a ≤ (N : ℝ) := (Nat.le_ceil a).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hmul : a * r ≤ (N : ℝ) * r := mul_le_mul_of_nonneg_right haN hr
  have hsucc : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by
    norm_cast; exact Nat.sub_add_cancel hN1
  refine (hω_mono (mul_nonneg ha hr) hmul).trans ?_
  rw [← hsucc]
  exact modulus_succ_mul_le hω_sub hr (N - 1)

private lemma exists_pos_le_mul_modulus_le {ω : ℝ → ℝ}
    (hω_zero : ω 0 = 0) (hω_mono : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ω s ≤ ω t)
    (hω_lim : Tendsto ω (𝓝[≥] 0) (𝓝 0)) {C ε₀ : ℝ} (hC : 0 ≤ C) (hε₀ : 0 < ε₀) :
    ∃ ε₁ ∈ Set.Ioc 0 ε₀, ∀ r : ℝ, 0 ≤ r → r ≤ ε₁ → C * ω r ≤ (1 / 2 : ℝ) := by
  have hB : 0 < 1 / (2 * (C + 1)) := by positivity
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hω_lim (1 / (2 * (C + 1))) hB
  refine ⟨min ε₀ (δ / 2), ⟨lt_min hε₀ (half_pos hδ_pos), min_le_left _ _⟩, fun r hr0 hr_le ↦ ?_⟩
  have hdist : dist r 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr0]
    exact lt_of_le_of_lt (hr_le.trans (min_le_right _ _)) (half_lt_self hδ_pos)
  have hω_lt := hδ_bd hr0 hdist
  have hω_nn : 0 ≤ ω r := hω_zero ▸ hω_mono le_rfl hr0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hω_nn] at hω_lt
  calc C * ω r ≤ (C + 1) * (1 / (2 * (C + 1))) :=
        mul_le_mul (by linarith) hω_lt.le hω_nn (by positivity)
    _ = 1 / 2 := by field_simp [show C + 1 ≠ 0 by linarith]

/-- Single-step ball-trapping, step-norm, and residual-contraction estimates (`eq:pd`,
`eq:unicont`, `cor:cont`) under a uniformly continuous Fréchet derivative `DA`. -/
theorem oneStep_unicont {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (hS : (solSet A B).Nonempty) {κ ε L β₁ c C_J ν : ℝ}
    (heb : HasHolderErrorBound A B κ ε 1) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ {z : H | fbResNorm A B z ≤ ε},
      ∀ y ∈ {z : H | fbResNorm A B z ≤ ε}, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hDA : ∀ z ∈ {z : H | fbResNorm A B z ≤ ε}, HasFDerivAt A (DA z) z)
    {ω₁ ω₂ : ℝ → ℝ}
    (hω₁_mono : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ω₁ s ≤ ω₁ t)
    (hDA_mod : ∀ x ∈ {z : H | fbResNorm A B z ≤ ε},
      ∀ y ∈ {z : H | fbResNorm A B z ≤ ε}, ‖DA x - DA y‖ ≤ ω₁ ‖x - y‖)
    (hω₂_mono : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ω₂ s ≤ ω₂ t)
    (hω₂_sub : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ω₂ (s + t) ≤ ω₂ s + ω₂ t)
    (hω₂_zero : ω₂ 0 = 0) (hω₂_pos : ∀ ⦃s : ℝ⦄, 0 < s → 0 < ω₂ s)
    (hω₂_lim : Tendsto ω₂ (𝓝[≥] 0) (𝓝 0))
    (hβ₁ : 0 < β₁) (hω_comp : ∀ ⦃s : ℝ⦄, 0 ≤ s → ω₁ s ≤ β₁ * ω₂ s)
    (hc : 0 < c) (hCJ : 0 ≤ C_J) (hν : 0 ≤ ν) :
    ∃ ε₁ ∈ Set.Ioc 0 ε, ∃ C_p ≥ 0, ∃ C_r ≥ 0,
      (∀ r : ℝ, 0 ≤ r → r ≤ ε₁ → C_r * ω₂ r ≤ (1 / 2 : ℝ)) ∧
      ∀ {xt xnext : H} {Jt : H →L[ℝ] H},
        0 < fbResNorm A B xt → fbResNorm A B xt ≤ ε₁ →
        (∀ v : H, 0 ≤ ⟪v, Jt v⟫_ℝ) →
        ‖Jt - DA xt‖ ≤ C_J * ω₂ (fbResNorm A B xt) →
        inexactResNorm B
          ((c * ω₂ (fbResNorm A B xt)) • ContinuousLinearMap.id ℝ H + Jt) A xt xnext ≤
          ν * ω₂ (fbResNorm A B xt) * fbResNorm A B xt →
        ‖xnext - xt‖ ≤ C_p * Metric.infDist xt (solSet A B) ∧
        ‖xnext - xt‖ ≤ (C_p * κ) * fbResNorm A B xt ∧
        fbResNorm A B xnext ≤
          ω₁ ‖xnext - xt‖ * ‖xnext - xt‖ +
            ((c + C_J) * (C_p * κ) + ν) * ω₂ (fbResNorm A B xt) * fbResNorm A B xt ∧
        fbResNorm A B xnext ≤ C_r * ω₂ (fbResNorm A B xt) * fbResNorm A B xt := by
  rw [hasHolderErrorBound_iff] at heb
  rcases heb with ⟨hκ, hε, -, heb_bd⟩
  let R : ℝ := ε / (L + 2)
  have hR_pos : 0 < R := div_pos hε (by linarith)
  have hω₂_eps_nn : 0 ≤ ω₂ ε := hω₂_zero ▸ hω₂_mono le_rfl hε.le
  let N₁ : ℕ := max 1 (Nat.ceil (2 * κ))
  let M_H : ℝ := (c + C_J) * ω₂ ε + L + 1
  let C_w : ℝ := 2 + (2 * C_J + 2 * β₁ * (N₁ : ℝ) + M_H * ν * (L + 2)) / c
  let C_p : ℝ := C_w + 2 + ν * ω₂ ε * (L + 2)
  have hC_w_nn : 0 ≤ C_w := by positivity
  have hC_p_nn : 0 ≤ C_p := by positivity
  let N₂ : ℕ := max 1 (Nat.ceil (C_p * κ))
  let C_r : ℝ := (β₁ * (N₂ : ℝ) + c + C_J) * (C_p * κ) + ν
  have hC_r_nn : 0 ≤ C_r := by positivity
  let ε_ball : ℝ := min ε (R / (2 * ((C_p + 2) * κ)))
  have hε_ball_pos : 0 < ε_ball := lt_min hε (div_pos hR_pos (by positivity))
  have hε_ball_le : ε_ball ≤ ε := min_le_left _ _
  obtain ⟨ε₁, ⟨hε₁_pos, hε₁_le⟩, hε₁_half⟩ :=
    exists_pos_le_mul_modulus_le hω₂_zero hω₂_mono hω₂_lim hC_r_nn hε_ball_pos
  refine ⟨ε₁, ⟨hε₁_pos, hε₁_le.trans hε_ball_le⟩, C_p, hC_p_nn, C_r, hC_r_nn, hε₁_half, ?_⟩
  intro xt xnext Jt hrt_pos hrt_le hJ_psd hJ_err hstop_step
  let rt : ℝ := fbResNorm A B xt
  let dt : ℝ := Metric.infDist xt (solSet A B)
  have hrt_eps : rt ≤ ε := hrt_le.trans (hε₁_le.trans hε_ball_le)
  have hω₂_rt_pos : 0 < ω₂ rt := hω₂_pos hrt_pos
  have hω₂_rt_le : ω₂ rt ≤ ω₂ ε := hω₂_mono hrt_pos.le hrt_eps
  have hdt_le : dt ≤ κ * rt := by simpa [dt, rt] using heb_bd xt hrt_eps
  obtain ⟨xBar, hxBar, happrox⟩ := exists_mem_solSet_norm_sub_le_two_mul hA hB hS xt
  have hball_bd : (C_p + 2) * κ * rt ≤ R / 2 := by
    have h1 : rt ≤ R / (2 * ((C_p + 2) * κ)) :=
      hrt_le.trans (hε₁_le.trans (min_le_right _ _))
    calc (C_p + 2) * κ * rt
        ≤ (C_p + 2) * κ * (R / (2 * ((C_p + 2) * κ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = R / 2 := by field_simp [hκ.ne', show C_p + 2 ≠ 0 by linarith]
  have hxt_norm : ‖xt - xBar‖ < R := by
    have h2 : 2 * (κ * rt) ≤ (C_p + 2) * κ * rt := by
      have hk : 0 ≤ κ * rt := mul_nonneg hκ.le hrt_pos.le
      nlinarith only [hC_p_nn, hk]
    have h3 : ‖xt - xBar‖ ≤ R / 2 :=
      happrox.trans ((mul_le_mul_of_nonneg_left hdt_le zero_le_two).trans (h2.trans hball_bd))
    exact lt_of_le_of_lt h3 (half_lt_self hR_pos)
  have hxt_ball : xt ∈ Metric.ball xBar R := by rwa [Metric.mem_ball, dist_eq_norm]
  let V : Set H := {z : H | fbResNorm A B z ≤ ε}
  have hsub : Metric.ball xBar R ⊆ V := ball_subset_resLevel_of_lipschitzOn hA hB hε hL hlip hxBar
  have hDA_xt : ‖DA xt‖ ≤ L := norm_fderiv_le_of_ball_subset hL hsub hlip hDA hxt_ball
  have hLip : rt ≤ (L + 2) * dt := fbResNorm_le_mul_infDist hB hS hL fun z hz ↦
    hlip xt (hsub hxt_ball) z
      (by simpa [V, fbResNorm_eq_zero_iff.mpr (mem_solSet_iff.mp hz)] using hε.le)
  let μt : ℝ := c * ω₂ rt
  let Ht : H →L[ℝ] H := μt • ContinuousLinearMap.id ℝ H + Jt
  let ξt : H := inexactStep B Ht A xt xnext
  let w : H := xBar - xnext + ξt
  have hμt_pos : 0 < μt := mul_pos hc hω₂_rt_pos
  have hξ_norm : ‖ξt‖ ≤ ν * ω₂ rt * rt := by
    simpa [ξt, inexactResNorm_def, Ht, μt, rt] using hstop_step
  have hu1_mem : (xnext - Ht xnext + (Ht xt - A xt)) - (xnext - ξt) ∈ B (xnext - ξt) := by
    have hres :
        MonotoneOperator.resolvent B 1 (xnext - Ht xnext + (Ht xt - A xt)) = xnext - ξt := by
      dsimp [ξt]; rw [inexactStep_def]; abel
    simpa only [inv_one, one_smul] using (hB.eq_resolvent_iff_mem zero_lt_one).mp hres.symm
  have hmono : 0 ≤ ⟪w, -A xBar - ((xnext - Ht xnext + (Ht xt - A xt)) - (xnext - ξt))⟫_ℝ := by
    simpa only [show xBar - (xnext - ξt) = w by dsimp [w]; abel] using
      hB.isSetMonotone ((mem_solSet_iff_neg_mem hB).mp hxBar) hu1_mem
  have hHw : μt * ‖w‖ ^ 2 ≤ ⟪w, Ht w⟫_ℝ := by
    have hHw_eq : ⟪w, Ht w⟫_ℝ = μt * ‖w‖ ^ 2 + ⟪w, Jt w⟫_ℝ := by
      simp only [Ht, FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_id',
        Pi.add_apply, Pi.smul_apply, id_eq, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    linarith only [hHw_eq, hJ_psd w]
  have hdiff_id : -A xBar - ((xnext - Ht xnext + (Ht xt - A xt)) - (xnext - ξt)) =
      (Ht (xBar - xt) + A xt - A xBar - ξt + Ht ξt) - Ht w := by
    dsimp [w]; simp only [map_sub, map_add]; abel
  have hlower : μt * ‖w‖ ^ 2 ≤ ‖Ht (xBar - xt) + A xt - A xBar - ξt + Ht ξt‖ * ‖w‖ := by
    rw [hdiff_id, inner_sub_right] at hmono
    linarith only [hmono, hHw, real_inner_le_norm w (Ht (xBar - xt) + A xt - A xBar - ξt + Ht ξt)]
  have hHt_norm : ‖Ht‖ + 1 ≤ M_H := by
    have hid : ‖ContinuousLinearMap.id ℝ H‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hHt_eq : Ht = μt • ContinuousLinearMap.id ℝ H + ((Jt - DA xt) + DA xt) := by
      dsimp [Ht]; abel
    have hμ_id : ‖μt • ContinuousLinearMap.id ℝ H‖ ≤ μt * 1 := by
      rw [norm_smul, Real.norm_of_nonneg hμt_pos.le]
      exact mul_le_mul_of_nonneg_left hid hμt_pos.le
    calc ‖Ht‖ + 1
        = ‖μt • ContinuousLinearMap.id ℝ H + ((Jt - DA xt) + DA xt)‖ + 1 := by rw [hHt_eq]
      _ ≤ μt * 1 + (C_J * ω₂ rt + L) + 1 := add_le_add
          ((norm_add_le _ _).trans (add_le_add hμ_id
            ((norm_add_le _ _).trans (add_le_add hJ_err hDA_xt)))) le_rfl
      _ = (c + C_J) * ω₂ rt + L + 1 := by dsimp [μt]; ring
      _ ≤ M_H := by dsimp [M_H]; gcongr
  have h_err_split : Ht (xBar - xt) + A xt - A xBar - ξt + Ht ξt =
      μt • (xBar - xt) + (Jt - DA xt) (xBar - xt) -
        (A xBar - A xt - DA xt (xBar - xt)) + (Ht ξt - ξt) := by
    dsimp [Ht]; simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub,
      ContinuousLinearMap.coe_id', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, id_eq]; abel
  have hω₁_zero_nn : (0 : ℝ) ≤ ω₁ 0 := by
    simpa using hDA_mod xt (hsub hxt_ball) xt (hsub hxt_ball)
  have hrem_bar : ‖A xBar - A xt - DA xt (xBar - xt)‖ ≤
      (2 * β₁ * (N₁ : ℝ)) * ω₂ rt * dt := by
    have hrem := norm_sub_fderiv_apply_le_of_modulus (convex_ball xBar R) hω₁_mono
      (fun z hz ↦ hDA z (hsub hz)) (fun z₁ hz₁ z₂ hz₂ ↦ hDA_mod z₁ (hsub hz₁) z₂ (hsub hz₂))
      (Metric.mem_ball_self hR_pos) hxt_ball
    have hnorm_rev : ‖xBar - xt‖ = ‖xt - xBar‖ := norm_sub_rev xBar xt
    have hω₁_le : ω₁ ‖xBar - xt‖ ≤ β₁ * (N₁ : ℝ) * ω₂ rt := by
      have h1 : ω₁ ‖xBar - xt‖ ≤ ω₁ (2 * dt) :=
        hω₁_mono (norm_nonneg _) (hnorm_rev ▸ happrox)
      have h2 : ω₁ (2 * dt) ≤ β₁ * ω₂ (2 * dt) :=
        hω_comp (mul_nonneg zero_le_two Metric.infDist_nonneg)
      have h3 : ω₂ (2 * dt) ≤ ω₂ (2 * κ * rt) :=
        hω₂_mono (mul_nonneg zero_le_two Metric.infDist_nonneg) (by nlinarith only [hdt_le])
      have h4 : ω₂ (2 * κ * rt) ≤ (N₁ : ℝ) * ω₂ rt :=
        modulus_pos_mul_le hω₂_mono hω₂_sub (by positivity) hrt_pos.le
      calc ω₁ ‖xBar - xt‖ ≤ β₁ * ω₂ (2 * κ * rt) := h1.trans (h2.trans (by gcongr))
        _ ≤ β₁ * ((N₁ : ℝ) * ω₂ rt) := by gcongr
        _ = β₁ * (N₁ : ℝ) * ω₂ rt := by ring
    calc ‖A xBar - A xt - DA xt (xBar - xt)‖
        ≤ ω₁ ‖xBar - xt‖ * ‖xBar - xt‖ := hrem
      _ ≤ (β₁ * (N₁ : ℝ) * ω₂ rt) * (2 * dt) :=
          mul_le_mul hω₁_le (hnorm_rev ▸ happrox) (norm_nonneg _) (by positivity)
      _ = (2 * β₁ * (N₁ : ℝ)) * ω₂ rt * dt := by ring
  have h_rhs_bd : ‖Ht (xBar - xt) + A xt - A xBar - ξt + Ht ξt‖ ≤ c * C_w * ω₂ rt * dt := by
    rw [h_err_split]
    have h1 : ‖μt • (xBar - xt)‖ ≤ 2 * μt * dt := by
      rw [norm_smul, Real.norm_of_nonneg hμt_pos.le, norm_sub_rev]
      nlinarith only [happrox, hμt_pos]
    have h2 : ‖(Jt - DA xt) (xBar - xt)‖ ≤ (2 * C_J) * ω₂ rt * dt := by
      calc ‖(Jt - DA xt) (xBar - xt)‖
          ≤ ‖Jt - DA xt‖ * ‖xBar - xt‖ := (Jt - DA xt).le_opNorm _
        _ ≤ (C_J * ω₂ rt) * (2 * dt) :=
            mul_le_mul hJ_err (by rw [norm_sub_rev]; exact happrox) (norm_nonneg _) (by positivity)
        _ = (2 * C_J) * ω₂ rt * dt := by ring
    have h4 : ‖Ht ξt - ξt‖ ≤ M_H * ν * (L + 2) * ω₂ rt * dt := by
      calc ‖Ht ξt - ξt‖ ≤ ‖Ht‖ * ‖ξt‖ + ‖ξt‖ :=
            (norm_sub_le _ _).trans (by linarith only [Ht.le_opNorm ξt])
        _ = (‖Ht‖ + 1) * ‖ξt‖ := by ring
        _ ≤ M_H * (ν * ω₂ rt * rt) :=
            mul_le_mul hHt_norm hξ_norm (norm_nonneg _) (by positivity)
        _ ≤ M_H * (ν * ω₂ rt * ((L + 2) * dt)) := by gcongr
        _ = M_H * ν * (L + 2) * ω₂ rt * dt := by ring
    have htri := (norm_add_le (μt • (xBar - xt) + (Jt - DA xt) (xBar - xt) -
        (A xBar - A xt - DA xt (xBar - xt))) (Ht ξt - ξt)).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) hrem_bar)) h4)
    have h_eq : c * C_w * ω₂ rt * dt =
        2 * μt * dt + 2 * C_J * ω₂ rt * dt + 2 * β₁ * (N₁ : ℝ) * ω₂ rt * dt +
          M_H * ν * (L + 2) * ω₂ rt * dt := by
      dsimp [C_w, μt]; field_simp [hc.ne']; ring
    linarith only [htri, h1, h2, hrem_bar, h4, h_eq]
  have hw_le : ‖w‖ ≤ C_w * dt := by
    rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
    · rw [← hw0]; exact mul_nonneg hC_w_nn Metric.infDist_nonneg
    · have hmul : μt * ‖w‖ ≤ c * C_w * ω₂ rt * dt := by
        have hsq : μt * ‖w‖ ^ 2 ≤ (c * C_w * ω₂ rt * dt) * ‖w‖ :=
          hlower.trans (mul_le_mul_of_nonneg_right h_rhs_bd (norm_nonneg _))
        nlinarith only [hsq, hw_pos]
      have hdiv : ‖w‖ ≤ (c * C_w * ω₂ rt * dt) / μt :=
        (le_div_iff₀ hμt_pos).mpr (by linarith only [hmul])
      refine hdiv.trans_eq ?_
      dsimp [μt]; field_simp [hc.ne', hω₂_rt_pos.ne']
  have hx_tri : ‖xnext - xt‖ ≤ ‖w‖ + ‖xt - xBar‖ + ‖ξt‖ := by
    rw [show xnext - xt = -w + (xBar - xt) + ξt by dsimp [w]; abel]
    have h2 := norm_add_le (-w) (xBar - xt); rw [norm_neg, norm_sub_rev] at h2
    linarith only [h2, norm_add_le (-w + (xBar - xt)) ξt]
  have hξ_dt : ‖ξt‖ ≤ ν * ω₂ ε * (L + 2) * dt := by
    calc ‖ξt‖ ≤ ν * ω₂ rt * rt := hξ_norm
      _ ≤ ν * ω₂ ε * ((L + 2) * dt) := by gcongr
      _ = ν * ω₂ ε * (L + 2) * dt := by ring
  have hp_dt : ‖xnext - xt‖ ≤ C_p * dt := by
    have hCp_eq : C_p * dt = C_w * dt + 2 * dt + ν * ω₂ ε * (L + 2) * dt := by
      dsimp [C_p]; ring
    linarith only [hx_tri, hw_le, happrox, hξ_dt, hCp_eq]
  have hp_rt : ‖xnext - xt‖ ≤ (C_p * κ) * rt :=
    hp_dt.trans ((mul_le_mul_of_nonneg_left hdt_le hC_p_nn).trans_eq (by ring))
  have hxnext_ball : xnext ∈ Metric.ball xBar R := by
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖xnext - xBar‖ ≤ ‖xnext - xt‖ + ‖xt - xBar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (xnext - xt) (xt - xBar)
    have hxt_2 : ‖xt - xBar‖ ≤ 2 * κ * rt :=
      happrox.trans ((mul_le_mul_of_nonneg_left hdt_le zero_le_two).trans_eq (by ring))
    have hlt_R : R / 2 < R := half_lt_self hR_pos
    linarith only [htri, hp_rt, hxt_2, hball_bd, hlt_R]
  have hr_mod : fbResNorm A B xnext ≤
      ω₁ ‖xnext - xt‖ * ‖xnext - xt‖ + ((c + C_J) * (C_p * κ) + ν) * ω₂ rt * rt := by
    have h1 := fbResNorm_le_norm_sub_add_inexactResNorm hB Ht A xt xnext
    have hsplit : A xt - A xnext - Ht (xt - xnext) =
        -(A xnext - A xt - DA xt (xnext - xt)) +
          (μt • (xnext - xt) + (Jt - DA xt) (xnext - xt)) := by
      rw [← neg_sub xnext xt, map_neg]
      dsimp [Ht]; simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub,
        ContinuousLinearMap.coe_id', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, id_eq]; abel
    have hrem := norm_sub_fderiv_apply_le_of_modulus (convex_ball xBar R) hω₁_mono
      (fun z hz ↦ hDA z (hsub hz)) (fun z₁ hz₁ z₂ hz₂ ↦ hDA_mod z₁ (hsub hz₁) z₂ (hsub hz₂))
      hxnext_ball hxt_ball
    have h_lin : ‖μt • (xnext - xt) + (Jt - DA xt) (xnext - xt)‖ ≤
        (c + C_J) * (C_p * κ) * ω₂ rt * rt := by
      refine (norm_add_le _ _).trans ?_
      have hμ_step : ‖μt • (xnext - xt)‖ ≤ c * (C_p * κ) * ω₂ rt * rt := by
        rw [norm_smul, Real.norm_of_nonneg hμt_pos.le]
        exact (mul_le_mul_of_nonneg_left hp_rt hμt_pos.le).trans_eq (by dsimp [μt]; ring)
      have hJ_step : ‖(Jt - DA xt) (xnext - xt)‖ ≤ C_J * (C_p * κ) * ω₂ rt * rt :=
        calc ‖(Jt - DA xt) (xnext - xt)‖
            ≤ ‖Jt - DA xt‖ * ‖xnext - xt‖ := (Jt - DA xt).le_opNorm _
          _ ≤ (C_J * ω₂ rt) * ((C_p * κ) * rt) :=
              mul_le_mul hJ_err hp_rt (norm_nonneg _) (by positivity)
          _ = C_J * (C_p * κ) * ω₂ rt * rt := by ring
      linarith only [hμ_step, hJ_step]
    have h_norm : ‖A xt - A xnext - Ht (xt - xnext)‖ ≤
        ω₁ ‖xnext - xt‖ * ‖xnext - xt‖ + (c + C_J) * (C_p * κ) * ω₂ rt * rt := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add hrem h_lin)
    have hstop' : inexactResNorm B Ht A xt xnext ≤ ν * ω₂ rt * rt := by
      simpa [Ht, μt, rt] using hstop_step
    have h_rhs_eq : ω₁ ‖xnext - xt‖ * ‖xnext - xt‖ + (c + C_J) * (C_p * κ) * ω₂ rt * rt +
        ν * ω₂ rt * rt = ω₁ ‖xnext - xt‖ * ‖xnext - xt‖ +
        ((c + C_J) * (C_p * κ) + ν) * ω₂ rt * rt := by ring
    linarith only [h1, h_norm, hstop', h_rhs_eq]
  have hr_bd : fbResNorm A B xnext ≤ C_r * ω₂ rt * rt := by
    have hω₁_step : ω₁ ‖xnext - xt‖ ≤ β₁ * (N₂ : ℝ) * ω₂ rt := by
      have h1 : ω₁ ‖xnext - xt‖ ≤ ω₁ (C_p * κ * rt) :=
        hω₁_mono (norm_nonneg _) hp_rt
      have h2 : ω₁ (C_p * κ * rt) ≤ β₁ * ω₂ (C_p * κ * rt) :=
        hω_comp (by positivity)
      have h3 : ω₂ (C_p * κ * rt) ≤ (N₂ : ℝ) * ω₂ rt :=
        modulus_pos_mul_le hω₂_mono hω₂_sub (by positivity) hrt_pos.le
      calc ω₁ ‖xnext - xt‖ ≤ β₁ * ω₂ (C_p * κ * rt) := h1.trans h2
        _ ≤ β₁ * ((N₂ : ℝ) * ω₂ rt) := by gcongr
        _ = β₁ * (N₂ : ℝ) * ω₂ rt := by ring
    have hterm1 : ω₁ ‖xnext - xt‖ * ‖xnext - xt‖ ≤
        β₁ * (N₂ : ℝ) * (C_p * κ) * ω₂ rt * rt := by
      calc ω₁ ‖xnext - xt‖ * ‖xnext - xt‖
          ≤ (β₁ * (N₂ : ℝ) * ω₂ rt) * ((C_p * κ) * rt) :=
            mul_le_mul hω₁_step hp_rt (norm_nonneg _) (by positivity)
        _ = β₁ * (N₂ : ℝ) * (C_p * κ) * ω₂ rt * rt := by ring
    calc fbResNorm A B xnext
        ≤ ω₁ ‖xnext - xt‖ * ‖xnext - xt‖ +
            ((c + C_J) * (C_p * κ) + ν) * ω₂ rt * rt := hr_mod
      _ ≤ β₁ * (N₂ : ℝ) * (C_p * κ) * ω₂ rt * rt +
            ((c + C_J) * (C_p * κ) + ν) * ω₂ rt * rt := by linarith only [hterm1]
      _ = C_r * ω₂ rt * rt := by dsimp [C_r]; ring
  exact ⟨hp_dt, hp_rt, hr_mod, hr_bd⟩

/-- Local `Q`-superlinear convergence of `{r_t}` and `{d_t}` and strong iterate convergence
to a solution in `solSet A B` when `q = 1` and `DA` is uniformly continuous with modulus `ω₁`
dominated by `β₁ * ω₂` (`cor:cont`, `eq:damp`, `eq:omegas`). -/
theorem cor_cont {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (hS : (solSet A B).Nonempty) {κ ε L β₁ c C_J ν : ℝ}
    (heb : HasHolderErrorBound A B κ ε 1) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ {z : H | fbResNorm A B z ≤ ε},
      ∀ y ∈ {z : H | fbResNorm A B z ≤ ε}, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hDA : ∀ z ∈ {z : H | fbResNorm A B z ≤ ε}, HasFDerivAt A (DA z) z)
    {ω₁ ω₂ : ℝ → ℝ}
    (hω₁_mono : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ω₁ s ≤ ω₁ t)
    (hω₁_sub : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ω₁ (s + t) ≤ ω₁ s + ω₁ t)
    (hω₁_nn : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 ≤ ω₁ s)
    (hDA_mod : ∀ x ∈ {z : H | fbResNorm A B z ≤ ε},
      ∀ y ∈ {z : H | fbResNorm A B z ≤ ε}, ‖DA x - DA y‖ ≤ ω₁ ‖x - y‖)
    (hω₂_mono : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ω₂ s ≤ ω₂ t)
    (hω₂_sub : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ω₂ (s + t) ≤ ω₂ s + ω₂ t)
    (hω₂_zero : ω₂ 0 = 0) (hω₂_pos : ∀ ⦃s : ℝ⦄, 0 < s → 0 < ω₂ s)
    (hω₂_lim : Tendsto ω₂ (𝓝[≥] 0) (𝓝 0))
    (hβ₁ : 0 < β₁) (hω_comp : ∀ ⦃s : ℝ⦄, 0 ≤ s → ω₁ s ≤ β₁ * ω₂ s)
    (hc : 0 < c) (hCJ : 0 ≤ C_J) (hν : 0 ≤ ν) :
    ∃ ε₁ ∈ Set.Ioc 0 ε, ∀ {x : ℕ → H} {J : ℕ → H →L[ℝ] H},
      (∀ t : ℕ, (∀ v : H, 0 ≤ ⟪v, J t v⟫_ℝ) ∧
        ‖J t - DA (x t)‖ ≤ C_J * ω₂ (fbResNorm A B (x t)) ∧
        inexactResNorm B ((c * ω₂ (fbResNorm A B (x t))) • ContinuousLinearMap.id ℝ H + J t) A
          (x t) (x (t + 1)) ≤ ν * ω₂ (fbResNorm A B (x t)) * fbResNorm A B (x t)) →
      (∀ t : ℕ, fbResNorm A B (x t) = 0 → x (t + 1) = x t) →
      fbResNorm A B (x 0) ≤ ε₁ →
      (fun t ↦ fbResNorm A B (x (t + 1))) =o[atTop] (fun t ↦ fbResNorm A B (x t)) ∧
      Optimization.ConvergesQSuperlinearlyTo (fun t ↦ fbResNorm A B (x t)) 0 ∧
      (fun t ↦ Metric.infDist (x (t + 1)) (solSet A B)) =o[atTop]
        (fun t ↦ Metric.infDist (x t) (solSet A B)) ∧
      Optimization.ConvergesQSuperlinearlyTo (fun t ↦ Metric.infDist (x t) (solSet A B)) 0 ∧
      ∃ xStar ∈ solSet A B, Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨ε₁, hε₁, C_p, hC_p, C_r, hC_r, hhalf, hstep⟩ :=
    oneStep_unicont hA hB hS heb hL hlip hDA hω₁_mono hDA_mod hω₂_mono hω₂_sub hω₂_zero
      hω₂_pos hω₂_lim hβ₁ hω_comp hc hCJ hν
  rw [hasHolderErrorBound_iff] at heb
  rcases heb with ⟨hκ, hε, -, heb_bd⟩
  refine ⟨ε₁, hε₁, fun {x J} hseq hstop hr0 ↦ ?_⟩
  let r : ℕ → ℝ := fun t ↦ fbResNorm A B (x t)
  let d : ℕ → ℝ := fun t ↦ Metric.infDist (x t) (solSet A B)
  have hstep_full : ∀ t : ℕ, r t ≤ ε₁ →
      r (t + 1) ≤ (1 / 2 : ℝ) * r t ∧
      ‖x (t + 1) - x t‖ ≤ (C_p * κ) * r t ∧
      r (t + 1) ≤ ω₁ ‖x (t + 1) - x t‖ * ‖x (t + 1) - x t‖ +
        ((c + C_J) * (C_p * κ) + ν) * ω₂ (r t) * r t := by
    intro t hrt
    rcases eq_or_lt_of_le (fbResNorm_nonneg A B (x t)) with h0 | hpos
    · have heq := hstop t h0.symm
      refine ⟨?_, ?_, ?_⟩
      · simp only [r, heq, ← h0]; linarith
      · simp only [heq, sub_self, norm_zero, ← h0, r]; positivity
      · simp only [r, heq, sub_self, norm_zero, ← h0, mul_zero, add_zero, le_rfl]
    · obtain ⟨-, hp_rt, hr_mod, hr_bd⟩ :=
        hstep hpos hrt (hseq t).1 (hseq t).2.1 (hseq t).2.2
      have hcontr : r (t + 1) ≤ (1 / 2 : ℝ) * r t := by
        have hc_half := hhalf (r t) hpos.le hrt
        exact hr_bd.trans (mul_le_mul_of_nonneg_right hc_half hpos.le)
      exact ⟨hcontr, hp_rt, hr_mod⟩
  have hr_le : ∀ t : ℕ, r t ≤ ε₁ := Nat.rec hr0 fun t ih ↦
    (hstep_full t ih).1.trans (by linarith [hε₁.1])
  have hr_contr : ∀ t : ℕ, r (t + 1) ≤ (1 / 2 : ℝ) * r t := fun t ↦ (hstep_full t (hr_le t)).1
  have hp_rt : ∀ t : ℕ, ‖x (t + 1) - x t‖ ≤ (C_p * κ) * r t :=
    fun t ↦ (hstep_full t (hr_le t)).2.1
  have hr_mod : ∀ t : ℕ, r (t + 1) ≤ ω₁ ‖x (t + 1) - x t‖ * ‖x (t + 1) - x t‖ +
      ((c + C_J) * (C_p * κ) + ν) * ω₂ (r t) * r t :=
    fun t ↦ (hstep_full t (hr_le t)).2.2
  have hr_geom : ∀ t : ℕ, r t ≤ (1 / 2 : ℝ) ^ t * r 0 :=
    Nat.rec (by simp) fun t ih ↦ ((hr_contr t).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))).trans_eq (by rw [pow_succ']; ring)
  have hr_lim : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ fbResNorm_nonneg _ _ _) hr_geom <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (r 0)
  have hω₂_lim_seq : Tendsto (fun t ↦ ω₂ (r t)) atTop (𝓝 0) :=
    hω₂_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim
      (Eventually.of_forall fun _ ↦ fbResNorm_nonneg _ _ _))
  have hp_bigO : (fun t ↦ ‖x (t + 1) - x t‖) =O[atTop] r := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C_p * κ, Eventually.of_forall fun t ↦ ?_⟩
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (fbResNorm_nonneg _ _ _)]
    exact hp_rt t
  have hω₁_bigO : (fun t ↦ ω₁ ‖x (t + 1) - x t‖) =O[atTop] (fun t ↦ ω₁ (r t)) :=
    isBigO_comp_of_monotone_subadditive hω₁_mono hω₁_sub hω₁_nn
      (fun _ ↦ norm_nonneg _) (fun _ ↦ fbResNorm_nonneg _ _ _) hp_bigO
  obtain ⟨M₁, hM₁⟩ := Asymptotics.isBigO_iff.mp hω₁_bigO
  let C' : ℝ := |M₁| * β₁ * (C_p * κ) + (c + C_J) * (C_p * κ) + ν
  have hC'_nn : 0 ≤ C' := by positivity
  have hr_ev : ∀ᶠ t in atTop, r (t + 1) ≤ (C' * ω₂ (r t)) * r t := by
    refine hM₁.mono fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (hω₁_nn (norm_nonneg _)),
      Real.norm_of_nonneg (hω₁_nn (fbResNorm_nonneg _ _ _))] at ht
    have hω₂_nn : 0 ≤ ω₂ (r t) := hω₂_zero ▸ hω₂_mono le_rfl (fbResNorm_nonneg _ _ _)
    have h1 : ω₁ ‖x (t + 1) - x t‖ ≤ |M₁| * β₁ * ω₂ (r t) := by
      calc ω₁ ‖x (t + 1) - x t‖ ≤ M₁ * ω₁ (r t) := ht
        _ ≤ |M₁| * ω₁ (r t) := mul_le_mul_of_nonneg_right (le_abs_self M₁)
            (hω₁_nn (fbResNorm_nonneg _ _ _))
        _ ≤ |M₁| * (β₁ * ω₂ (r t)) := mul_le_mul_of_nonneg_left
            (hω_comp (fbResNorm_nonneg _ _ _)) (abs_nonneg M₁)
        _ = |M₁| * β₁ * ω₂ (r t) := by ring
    have h2 : ω₁ ‖x (t + 1) - x t‖ * ‖x (t + 1) - x t‖ ≤
        (|M₁| * β₁ * (C_p * κ)) * ω₂ (r t) * r t := by
      calc ω₁ ‖x (t + 1) - x t‖ * ‖x (t + 1) - x t‖
          ≤ (|M₁| * β₁ * ω₂ (r t)) * ((C_p * κ) * r t) :=
            mul_le_mul h1 (hp_rt t) (norm_nonneg _) (by positivity)
        _ = (|M₁| * β₁ * (C_p * κ)) * ω₂ (r t) * r t := by ring
    have hC'_eq : (C' * ω₂ (r t)) * r t =
        (|M₁| * β₁ * (C_p * κ)) * ω₂ (r t) * r t +
          ((c + C_J) * (C_p * κ) + ν) * ω₂ (r t) * r t := by
      dsimp [C']; ring
    linarith only [hr_mod t, h2, hC'_eq]
  have hε_r_lim : Tendsto (fun t ↦ C' * ω₂ (r t)) atTop (𝓝 0) := by
    simpa using hω₂_lim_seq.const_mul C'
  have hr_littleO : (fun t ↦ r (t + 1)) =o[atTop] r := by
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    filter_upwards [hr_ev, hε_r_lim (Iio_mem_nhds hδ)] with t ht_bd ht_lt
    dsimp only [r] at ht_bd ⊢
    rw [Real.norm_of_nonneg (fbResNorm_nonneg _ _ _), Real.norm_of_nonneg (fbResNorm_nonneg _ _ _)]
    exact ht_bd.trans (mul_le_mul_of_nonneg_right ht_lt.le (fbResNorm_nonneg _ _ _))
  have hr_qsup : Optimization.ConvergesQSuperlinearlyTo r 0 :=
    Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul hε_r_lim <| hr_ev.mono fun t ht ↦ by
      dsimp only [r] at ht ⊢
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (fbResNorm_nonneg _ _ _)] using ht
  have hd_ev : ∀ᶠ t in atTop, d (t + 1) ≤ (κ * (L + 2) * C' * ω₂ (r t)) * d t := by
    refine hr_ev.mono fun t ht ↦ ?_
    have hdt1 : d (t + 1) ≤ κ * r (t + 1) := by
      simpa [d, r] using heb_bd (x (t + 1)) ((hr_le (t + 1)).trans hε₁.2)
    have hrt_dt : r t ≤ (L + 2) * d t :=
      fbResNorm_le_mul_infDist hB hS hL fun z hz ↦
        hlip (x t) ((hr_le t).trans hε₁.2) z
          (by simpa [fbResNorm_eq_zero_iff.mpr (mem_solSet_iff.mp hz)] using hε.le)
    have hω₂_nn : 0 ≤ ω₂ (r t) := hω₂_zero ▸ hω₂_mono le_rfl (fbResNorm_nonneg _ _ _)
    calc d (t + 1) ≤ κ * r (t + 1) := hdt1
      _ ≤ κ * ((C' * ω₂ (r t)) * r t) := mul_le_mul_of_nonneg_left ht hκ.le
      _ ≤ κ * ((C' * ω₂ (r t)) * ((L + 2) * d t)) := by gcongr
      _ = (κ * (L + 2) * C' * ω₂ (r t)) * d t := by ring
  have hε_d_lim : Tendsto (fun t ↦ κ * (L + 2) * C' * ω₂ (r t)) atTop (𝓝 0) := by
    simpa using hω₂_lim_seq.const_mul (κ * (L + 2) * C')
  have hd_littleO : (fun t ↦ d (t + 1)) =o[atTop] d := by
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    filter_upwards [hd_ev, hε_d_lim (Iio_mem_nhds hδ)] with t ht_bd ht_lt
    dsimp only [d] at ht_bd ⊢
    rw [Real.norm_of_nonneg Metric.infDist_nonneg, Real.norm_of_nonneg Metric.infDist_nonneg]
    exact ht_bd.trans (mul_le_mul_of_nonneg_right ht_lt.le Metric.infDist_nonneg)
  have hd_qsup : Optimization.ConvergesQSuperlinearlyTo d 0 :=
    Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul hε_d_lim <| hd_ev.mono fun t ht ↦ by
      dsimp only [d] at ht ⊢
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] using ht
  have hdist_summ : Summable (fun t : ℕ ↦ dist (x t) (x (t + 1))) := by
    have hbd : ∀ t : ℕ, dist (x t) (x (t + 1)) ≤ (C_p * κ * r 0) * (1 / 2 : ℝ) ^ t := fun t ↦ by
      rw [dist_comm, dist_eq_norm]
      calc ‖x (t + 1) - x t‖ ≤ (C_p * κ) * r t := hp_rt t
        _ ≤ (C_p * κ) * ((1 / 2 : ℝ) ^ t * r 0) :=
            mul_le_mul_of_nonneg_left (hr_geom t) (by positivity)
        _ = (C_p * κ * r 0) * (1 / 2 : ℝ) ^ t := by ring
    exact Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) hbd
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  obtain ⟨xStar, hxStar_lim⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist_summ)
  have hxStar_mem : xStar ∈ solSet A B := mem_solSet_iff.mpr <| fbResNorm_eq_zero_iff.mp <|
    tendsto_nhds_unique (((continuous_fbResNorm hA hB).continuousAt (x := xStar)).tendsto.comp
      hxStar_lim) hr_lim
  exact ⟨hr_littleO, hr_qsup, hd_littleO, hd_qsup, xStar, hxStar_mem, hxStar_lim⟩

end UniformContinuity

end Papers.arxiv_2602_10470
