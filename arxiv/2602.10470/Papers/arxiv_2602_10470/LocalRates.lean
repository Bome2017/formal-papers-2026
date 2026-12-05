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

public import Papers.arxiv_2602_10470.Defs

/-!
# Single-Step Estimates and Residual-Level Ball Trapping

Single-step and sequence-level bounds for the damped inexact forward-backward Newton-like method
(`eq:local`, `eq:Bmono`, `eq:stopmono`) on `0 ∈ (A + B)(x)` under an order-`q` Hölderian error
bound (`eq:qmetricmono`) and `p`-Hölder `DA` (`eq:DAholder`).

## Main declarations

- `oneStep_ptmono`, `oneStep_rsuper`, `oneStep_ytmono`: single-step bounds (`eq:qmono`,
  `eq:rsuper`, `eq:gtmono`) on convex domains.
- `lemma_ptmono`, `lemma_ytmono`: `IsBigO` step and residual bounds (`lemma:ptmono`,
  `lemma:ytmono`) on a convex open neighborhood of `solSet A B`.
- `ball_trap_holder_pos`, `oneStep_pbmono`: ball-trapping and `eq:pbmono` step bound on
  residual sublevel sets `V = {z | r(z) ≤ ε}`.

## Source correspondence

- `degeneratePN_new.tex` (`arXiv:2602.10470`, `CC BY 4.0`):
  Section 2 (`lemma:ptmono`, `lemma:ytmono`, `eq:rsuper`, `eq:pbmono`).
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

private lemma add_rpow_le {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α) :
    (a + b) ^ α ≤ 2 ^ α * (a ^ α + b ^ α) := by
  have h1 : (a + b) ^ α ≤ (2 * max a b) ^ α :=
    Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hα
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left ha)] at h1
  have hmax : (max a b) ^ α ≤ a ^ α + b ^ α := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  exact h1.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) α))

private lemma add4_rpow_le {a b c d α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hα : 0 ≤ α) : (a + b + c + d) ^ α ≤ 4 ^ α * (a ^ α + b ^ α + c ^ α + d ^ α) := by
  have h4eq : (4 : ℝ) ^ α = 2 ^ α * 2 ^ α := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h1 := add_rpow_le (add_nonneg ha hb) (add_nonneg hc hd) hα
  have h2 := add_rpow_le ha hb hα; have h3 := add_rpow_le hc hd hα
  calc (a + b + c + d) ^ α = ((a + b) + (c + d)) ^ α := by ring_nf
    _ ≤ 2 ^ α * (2 ^ α * (a ^ α + b ^ α) + 2 ^ α * (c ^ α + d ^ α)) :=
        h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity))
    _ = 4 ^ α * (a ^ α + b ^ α + c ^ α + d ^ α) := by rw [h4eq]; ring

private lemma exists_pos_le_mul_rpow_lt {B C α ε : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (hα : 0 < α)
    (hε : 0 < ε) : ∃ δ ∈ Set.Ioc 0 ε, ∀ r : ℝ, 0 ≤ r → r ≤ δ → C * r ^ α < B := by
  have hden : 0 < 2 * (C + 1) := by linarith
  let δ₀ : ℝ := (B / (2 * (C + 1))) ^ (1 / α)
  refine ⟨min ε δ₀, ⟨lt_min hε (Real.rpow_pos_of_pos (div_pos hB hden) _), min_le_left _ _⟩,
    fun r hr0 hrδ ↦ ?_⟩
  have hpow : r ^ α ≤ δ₀ ^ α := Real.rpow_le_rpow hr0 (hrδ.trans (min_le_right _ _)) hα.le
  have hδ₀_pow : δ₀ ^ α = B / (2 * (C + 1)) := by
    dsimp [δ₀]; rw [← Real.rpow_mul (div_pos hB hden).le, one_div_mul_cancel hα.ne', Real.rpow_one]
  calc C * r ^ α ≤ C * (B / (2 * (C + 1))) := mul_le_mul_of_nonneg_left (hpow.trans_eq hδ₀_pow) hC
    _ ≤ (C + 1) * (B / (2 * (C + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_pos hB hden).le
    _ = B / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
    _ < B := half_lt_self hB

private lemma inv_damping_mul_rpow {c r ρ : ℝ} (hc : 0 < c) (hr : 0 < r) :
    (c * r ^ ρ)⁻¹ * r ^ (1 + ρ) = c⁻¹ * r := by
  rw [Real.rpow_add hr, Real.rpow_one]; field_simp [hc.ne', (Real.rpow_pos_of_pos hr ρ).ne']

private lemma rpow_neg_le_of_le_mul_rpow {d r κ q ρ : ℝ} (hd : 0 < d) (hr : 0 < r) (hκ : 0 < κ)
    (hq : 0 < q) (hρ : 0 ≤ ρ) (hle : d ≤ κ * r ^ q) :
    r ^ (-ρ) ≤ κ ^ (ρ / q) * d ^ (-ρ / q) := by
  have h1 : d ^ (ρ / q) ≤ κ ^ (ρ / q) * r ^ ρ :=
    (Real.rpow_le_rpow hd.le hle (div_nonneg hρ hq.le)).trans_eq (by
      rw [Real.mul_rpow hκ.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
        mul_div_cancel₀ _ hq.ne'])
  rw [Real.rpow_neg hr.le, show -ρ / q = -(ρ / q) by ring, Real.rpow_neg hd.le]
  have h2 := inv_anti₀ (Real.rpow_pos_of_pos hd (ρ / q)) h1
  calc (r ^ ρ)⁻¹ = κ ^ (ρ / q) * (κ ^ (ρ / q) * r ^ ρ)⁻¹ := by
        rw [mul_inv]; field_simp [(Real.rpow_pos_of_pos hκ (ρ / q)).ne']
    _ ≤ κ ^ (ρ / q) * (d ^ (ρ / q))⁻¹ := by gcongr

private lemma opNorm_sub_fderiv_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {DA : H → H →L[ℝ] H} {xt : H} {Jt : H →L[ℝ] H}
    {c ρ θ C_J M rt : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ) (hCJ : 0 ≤ C_J) (hM : 0 < M)
    (hrt0 : 0 ≤ rt) (hrt_le : rt ≤ M) (hJ_err : ‖Jt - DA xt‖ ≤ C_J * rt ^ θ) :
    ‖Jt - DA xt‖ ≤ (C_J * M ^ (θ - ρ) / c) * (c * rt ^ ρ) := by
  have hp := rpow_le_mul_rpow_of_le hrt0 hrt_le hM hρ hθ
  exact (hJ_err.trans (mul_le_mul_of_nonneg_left hp hCJ)).trans_eq (by field_simp [hc.ne'])

private lemma hasHolderDerivOn_mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p ζ : ℝ} {A : H → H} {DA : H → H →L[ℝ] H} {U₀ V : Set H}
    (hsub : U₀ ⊆ V) (hDA : HasHolderDerivOn p ζ A DA V) :
    HasHolderDerivOn p ζ A DA U₀ := by
  rw [hasHolderDerivOn_iff] at hDA ⊢
  exact ⟨hDA.1, hDA.2.1, hDA.2.2.1, fun z hz ↦ hDA.2.2.2.1 z (hsub hz),
    fun x hx y hy ↦ hDA.2.2.2.2 x (hsub hx) y (hsub hy)⟩

private lemma norm_fderiv_le_of_isOpen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H → H} {DA : H → H →L[ℝ] H} {U : Set H} (hU : IsOpen U) {p ζ L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ U, ∀ y ∈ U, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hDA : HasHolderDerivOn p ζ A DA U) {xt : H} (hxt : xt ∈ U) : ‖DA xt‖ ≤ L := by
  rw [hasHolderDerivOn_iff] at hDA
  exact norm_fderiv_le_of_lipschitz_nhds hL (hDA.2.2.2.1 xt hxt)
    (Eventually.mono (hU.mem_nhds hxt) fun y hy ↦ hlip y hy xt hxt)

private lemma isBigO_of_four_le {f g₁ g₂ g₃ g₄ : ℕ → ℝ} (C₁ C₂ C₃ C₄ : ℝ)
    (hf : ∀ t, 0 ≤ f t) (hg₁ : ∀ t, 0 ≤ g₁ t) (hg₂ : ∀ t, 0 ≤ g₂ t)
    (hg₃ : ∀ t, 0 ≤ g₃ t) (hg₄ : ∀ t, 0 ≤ g₄ t)
    (hbd : ∀ t, f t ≤ C₁ * g₁ t + C₂ * g₂ t + C₃ * g₃ t + C₄ * g₄ t) :
    f =O[atTop] (fun t ↦ g₁ t + g₂ t + g₃ t + g₄ t) := by
  let M : ℝ := max (max C₁ C₂) (max C₃ C₄)
  rw [Asymptotics.isBigO_iff]; refine ⟨M, Eventually.of_forall fun t ↦ ?_⟩
  rw [Real.norm_of_nonneg (hf t),
    Real.norm_of_nonneg (by positivity [hg₁ t, hg₂ t, hg₃ t, hg₄ t])]
  have h1 : C₁ * g₁ t ≤ M * g₁ t :=
    mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (hg₁ t)
  have h2 : C₂ * g₂ t ≤ M * g₂ t :=
    mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (hg₂ t)
  have h3 : C₃ * g₃ t ≤ M * g₃ t :=
    mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (hg₃ t)
  have h4 : C₄ * g₄ t ≤ M * g₄ t :=
    mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (hg₄ t)
  exact (hbd t).trans ((add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans_eq (by ring))

private lemma isBigO_of_three_le {f g₁ g₂ g₃ : ℕ → ℝ} (C₁ C₂ C₃ : ℝ)
    (hf : ∀ t, 0 ≤ f t) (hg₁ : ∀ t, 0 ≤ g₁ t) (hg₂ : ∀ t, 0 ≤ g₂ t) (hg₃ : ∀ t, 0 ≤ g₃ t)
    (hbd : ∀ t, f t ≤ C₁ * g₁ t + C₂ * g₂ t + C₃ * g₃ t) :
    f =O[atTop] (fun t ↦ g₁ t + g₂ t + g₃ t) := by
  simpa using isBigO_of_four_le C₁ C₂ C₃ 0 hf hg₁ hg₂ hg₃ (fun _ ↦ le_rfl)
    (fun t ↦ by simpa using hbd t)

end PrivateHelpers

section SingleStepEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single-step estimate for the step norm `‖x_{t+1} - x_t‖` (`eq:qmono`) on any convex set `U₀`
containing both `x_t` and a `2`-approximate solution projection `xBar ∈ solSet A B`. -/
theorem oneStep_ptmono {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) {U₀ : Set H} (hU₀ : Convex ℝ U₀)
    {p ζ L : ℝ} (hL : 0 ≤ L) (hDA : HasHolderDerivOn p ζ A DA U₀)
    {c ρ θ C_J ν M : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ) (hCJ : 0 ≤ C_J) (hM : 0 < M)
    {xt xnext xBar : H} {Jt : H →L[ℝ] H}
    (hxBar : xBar ∈ solSet A B) (hxBar_mem : xBar ∈ U₀) (hxt_mem : xt ∈ U₀)
    (happrox : ‖xt - xBar‖ ≤ 2 * Metric.infDist xt (solSet A B))
    (hDA_xt : ‖DA xt‖ ≤ L)
    (hrt_pos : 0 < fbResNorm A B xt) (hrt_le : fbResNorm A B xt ≤ M)
    (hJ_psd : ∀ v : H, 0 ≤ ⟪v, Jt v⟫_ℝ)
    (hJ_err : ‖Jt - DA xt‖ ≤ C_J * fbResNorm A B xt ^ θ)
    (hstop_step : inexactResNorm B
      ((c * fbResNorm A B xt ^ ρ) • ContinuousLinearMap.id ℝ H + Jt) A xt xnext ≤
        ν * fbResNorm A B xt ^ (1 + ρ)) :
    let rt := fbResNorm A B xt
    let dt := Metric.infDist xt (solSet A B)
    let μt := c * rt ^ ρ
    let K := C_J * M ^ (θ - ρ) / c
    ‖xnext - xt‖ ≤
      (4 + 2 * K) * dt +
      (2 ^ (1 + p) * ζ / (1 + p)) * (μt⁻¹ * dt ^ (1 + p)) +
      ((1 + L) * ν) * (μt⁻¹ * rt ^ (1 + ρ)) +
      ((2 + K) * ν) * rt ^ (1 + ρ) := by
  intro rt dt μt K
  rw [hasHolderDerivOn_iff] at hDA
  let Ht : H →L[ℝ] H := μt • ContinuousLinearMap.id ℝ H + Jt
  let ξt : H := inexactStep B Ht A xt xnext
  let w : H := xBar - xnext + ξt
  have hμt_pos : 0 < μt := mul_pos hc (Real.rpow_pos_of_pos hrt_pos ρ)
  have hξ_norm : ‖ξt‖ ≤ ν * rt ^ (1 + ρ) := by
    simpa [ξt, inexactResNorm_def, Ht, μt, rt] using hstop_step
  have hu1_mem : (xnext - Ht xnext + (Ht xt - A xt)) - (xnext - ξt) ∈ B (xnext - ξt) := by
    have hres : MonotoneOperator.resolvent B 1 (xnext - Ht xnext + (Ht xt - A xt)) = xnext - ξt :=
      by dsimp [ξt]; rw [inexactStep_def]; abel
    simpa only [inv_one, one_smul] using (hB.eq_resolvent_iff_mem zero_lt_one).mp hres.symm
  have hmono : 0 ≤ ⟪w, -A xBar - ((xnext - Ht xnext + (Ht xt - A xt)) - (xnext - ξt))⟫_ℝ := by
    simpa only [show xBar - (xnext - ξt) = w by dsimp [w]; abel] using
      hB.isSetMonotone ((mem_solSet_iff_neg_mem hB).mp hxBar) hu1_mem
  have hHw : μt * ‖w‖ ^ 2 ≤ ⟪w, Ht w⟫_ℝ := by
    have hHw_eq : ⟪w, Ht w⟫_ℝ = μt * ‖w‖ ^ 2 + ⟪w, Jt w⟫_ℝ := by
      simp only [Ht, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith [hJ_psd w]
  have hdiff_id : -A xBar - ((xnext - Ht xnext + (Ht xt - A xt)) - (xnext - ξt)) =
      (Ht (xBar - xt) + A xt - A xBar - ξt + Ht ξt) - Ht w := by
    dsimp [w]; simp only [map_sub, map_add]; abel
  have hlower : μt * ‖w‖ ^ 2 ≤ ‖Ht (xBar - xt) + A xt - A xBar - ξt + Ht ξt‖ * ‖w‖ := by
    rw [hdiff_id, inner_sub_right] at hmono
    linarith [real_inner_le_norm w (Ht (xBar - xt) + A xt - A xBar - ξt + Ht ξt)]
  have hJ_le_K := opNorm_sub_fderiv_le hc hρ hθ hCJ hM (fbResNorm_nonneg A B xt) hrt_le hJ_err
  have hK_nn : 0 ≤ K := by positivity
  have hHt_norm : ‖Ht‖ ≤ (1 + K) * μt + L := by
    have hid : ‖ContinuousLinearMap.id ℝ H‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc ‖Ht‖ = ‖μt • ContinuousLinearMap.id ℝ H + ((Jt - DA xt) + DA xt)‖ := by
          dsimp [Ht]; congr 1; abel
      _ ≤ μt * 1 + (K * μt + L) := (norm_add_le _ _).trans (add_le_add
          (by rw [norm_smul, Real.norm_of_nonneg hμt_pos.le]; gcongr)
          ((norm_add_le _ _).trans (add_le_add hJ_le_K hDA_xt)))
      _ = (1 + K) * μt + L := by ring
  have h_err_split : Ht (xBar - xt) + A xt - A xBar - ξt + Ht ξt =
      μt • (xBar - xt) + (Jt - DA xt) (xBar - xt) -
        (A xBar - A xt - DA xt (xBar - xt)) + (Ht ξt - ξt) := by
    dsimp [Ht]; simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, sub_apply]; abel
  have h_rhs_bd : ‖Ht (xBar - xt) + A xt - A xBar - ξt + Ht ξt‖ ≤
      (1 + K) * μt * ‖xt - xBar‖ + (ζ / (1 + p)) * ‖xt - xBar‖ ^ (1 + p) +
        ((1 + K) * μt + (1 + L)) * (ν * rt ^ (1 + ρ)) := by
    rw [h_err_split]
    have h1 : ‖μt • (xBar - xt)‖ = μt * ‖xt - xBar‖ := by
      rw [norm_smul, Real.norm_of_nonneg hμt_pos.le, norm_sub_rev]
    have h2 : ‖(Jt - DA xt) (xBar - xt)‖ ≤ K * μt * ‖xt - xBar‖ := ((Jt - DA xt).le_opNorm _).trans
      (by rw [norm_sub_rev xBar xt]; exact mul_le_mul_of_nonneg_right hJ_le_K (norm_nonneg _))
    have h3 : ‖A xBar - A xt - DA xt (xBar - xt)‖ ≤ (ζ / (1 + p)) * ‖xt - xBar‖ ^ (1 + p) := by
      simpa [norm_sub_rev] using
        norm_sub_fderiv_apply_le_of_holder hU₀ hDA.1 hDA.2.2.2.1 hDA.2.2.2.2 hxBar_mem hxt_mem
    have h4 : ‖Ht ξt - ξt‖ ≤ ((1 + K) * μt + (1 + L)) * (ν * rt ^ (1 + ρ)) := by
      have hHt1 : ‖Ht‖ + 1 ≤ (1 + K) * μt + (1 + L) := by linarith [hHt_norm]
      calc ‖Ht ξt - ξt‖ ≤ ‖Ht‖ * ‖ξt‖ + ‖ξt‖ :=
            (norm_sub_le _ _).trans (by linarith [Ht.le_opNorm ξt])
        _ = (‖Ht‖ + 1) * ‖ξt‖ := by ring
        _ ≤ ((1 + K) * μt + (1 + L)) * (ν * rt ^ (1 + ρ)) := by gcongr
    have htri := (norm_add_le (μt • (xBar - xt) + (Jt - DA xt) (xBar - xt) -
        (A xBar - A xt - DA xt (xBar - xt))) (Ht ξt - ξt)).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) h3)) h4)
    linarith
  have hw_le : ‖w‖ ≤
      (1 + K) * ‖xt - xBar‖ + (ζ / (1 + p)) * (μt⁻¹ * ‖xt - xBar‖ ^ (1 + p)) +
        ((1 + L) * ν) * (μt⁻¹ * rt ^ (1 + ρ)) + ((1 + K) * ν) * rt ^ (1 + ρ) := by
    have hdiv : ‖w‖ ≤ μt⁻¹ * ‖Ht (xBar - xt) + A xt - A xBar - ξt + Ht ξt‖ := by
      rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
      · rw [← hw0]; exact mul_nonneg (inv_nonneg.mpr hμt_pos.le) (norm_nonneg _)
      · have hmul : μt * ‖w‖ ≤ ‖Ht (xBar - xt) + A xt - A xBar - ξt + Ht ξt‖ := by nlinarith
        rw [inv_mul_eq_div, le_div_iff₀ hμt_pos, mul_comm]; exact hmul
    refine (hdiv.trans (mul_le_mul_of_nonneg_left h_rhs_bd (inv_pos.mpr hμt_pos).le)).trans_eq ?_
    field_simp [hμt_pos.ne']; ring
  have hx_tri : ‖xnext - xt‖ ≤ ‖w‖ + ‖xt - xBar‖ + ‖ξt‖ := by
    rw [show xnext - xt = -w + (xBar - xt) + ξt by dsimp [w]; abel]
    have h2 := norm_add_le (-w) (xBar - xt); rw [norm_neg, norm_sub_rev] at h2
    linarith [norm_add_le (-w + (xBar - xt)) ξt]
  have hpow_dt : ‖xt - xBar‖ ^ (1 + p) ≤ 2 ^ (1 + p) * dt ^ (1 + p) :=
    (Real.rpow_le_rpow (norm_nonneg _) happrox (by linarith [hDA.1])).trans_eq
      (Real.mul_rpow (by norm_num) Metric.infDist_nonneg)
  have hterm1 : (2 + K) * ‖xt - xBar‖ ≤ (4 + 2 * K) * dt := by nlinarith
  have hterm2 : (ζ / (1 + p)) * (μt⁻¹ * ‖xt - xBar‖ ^ (1 + p)) ≤
      (2 ^ (1 + p) * ζ / (1 + p)) * (μt⁻¹ * dt ^ (1 + p)) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_dt (inv_pos.mpr hμt_pos).le)
      (div_nonneg hDA.2.2.1 (by linarith [hDA.1]))).trans_eq (by ring)
  linarith

/-- Single-step residual bound (`eq:rsuper`) in terms of `‖x_{t+1} - x_t‖` on any convex set `U₀`
containing both `x_t` and `x_{t+1}`. -/
theorem oneStep_rsuper {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) {U₀ : Set H} (hU₀ : Convex ℝ U₀)
    {p ζ : ℝ} (hDA : HasHolderDerivOn p ζ A DA U₀)
    {c ρ θ C_J ν M : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ) (hCJ : 0 ≤ C_J)
    (hM : 0 < M) {xt xnext : H} {Jt : H →L[ℝ] H}
    (hxt_mem : xt ∈ U₀) (hxnext_mem : xnext ∈ U₀)
    (hrt_le : fbResNorm A B xt ≤ M)
    (hJ_err : ‖Jt - DA xt‖ ≤ C_J * fbResNorm A B xt ^ θ)
    (hstop_step : inexactResNorm B
      ((c * fbResNorm A B xt ^ ρ) • ContinuousLinearMap.id ℝ H + Jt) A xt xnext ≤
        ν * fbResNorm A B xt ^ (1 + ρ)) :
    let rt := fbResNorm A B xt
    let μt := c * rt ^ ρ
    let K := C_J * M ^ (θ - ρ) / c
    fbResNorm A B xnext ≤
      (ζ / (1 + p)) * ‖xnext - xt‖ ^ (1 + p) + (1 + K) * μt * ‖xnext - xt‖ +
        ν * rt ^ (1 + ρ) := by
  intro rt μt K
  rw [hasHolderDerivOn_iff] at hDA
  let Ht : H →L[ℝ] H := μt • ContinuousLinearMap.id ℝ H + Jt
  have h1 := fbResNorm_le_norm_sub_add_inexactResNorm hB Ht A xt xnext
  have hsplit : A xt - A xnext - Ht (xt - xnext) =
      -(A xnext - A xt - DA xt (xnext - xt)) +
        (μt • (xnext - xt) + (Jt - DA xt) (xnext - xt)) := by
    rw [← neg_sub xnext xt, map_neg]
    dsimp [Ht]; simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, sub_apply]; abel
  have hrem :=
    norm_sub_fderiv_apply_le_of_holder hU₀ hDA.1 hDA.2.2.2.1 hDA.2.2.2.2 hxnext_mem hxt_mem
  have hμt_nn : 0 ≤ μt := mul_nonneg hc.le (Real.rpow_nonneg (fbResNorm_nonneg A B xt) ρ)
  have hJ_le_K := opNorm_sub_fderiv_le hc hρ hθ hCJ hM (fbResNorm_nonneg A B xt) hrt_le hJ_err
  have h_lin : ‖μt • (xnext - xt) + (Jt - DA xt) (xnext - xt)‖ ≤ (1 + K) * μt * ‖xnext - xt‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hμt_nn]
    have hmul : ‖(Jt - DA xt) (xnext - xt)‖ ≤ K * μt * ‖xnext - xt‖ :=
      ((Jt - DA xt).le_opNorm _).trans (mul_le_mul_of_nonneg_right hJ_le_K (norm_nonneg _))
    linarith
  have h_norm : ‖A xt - A xnext - Ht (xt - xnext)‖ ≤
      (ζ / (1 + p)) * ‖xnext - xt‖ ^ (1 + p) + (1 + K) * μt * ‖xnext - xt‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add hrem h_lin)
  linarith [hstop_step]

/-- Single-step residual estimate (`eq:gtmono`) with uniform constants depending only on the
problem parameters `(p, ζ, L, c, ρ, θ, C_J, ν, M)`, quantified universally over convex sets `U₀`
and steps `(x_t, x_{t+1}, xBar, J_t)`. -/
theorem oneStep_ytmono {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) (hS : (solSet A B).Nonempty)
    {p ζ L : ℝ} (hp : 0 < p) (hζ : 0 ≤ ζ) (hL : 0 ≤ L)
    {c ρ θ C_J ν M : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ) (hCJ : 0 ≤ C_J)
    (hν : 0 ≤ ν) (hM : 0 < M) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∃ C₃ ≥ 0, ∀ {U₀ : Set H} {xt xnext xBar : H} {Jt : H →L[ℝ] H},
      Convex ℝ U₀ → HasHolderDerivOn p ζ A DA U₀ →
      xBar ∈ solSet A B → xBar ∈ U₀ → xt ∈ U₀ → xnext ∈ U₀ →
      ‖xt - xBar‖ ≤ 2 * Metric.infDist xt (solSet A B) →
      ‖DA xt‖ ≤ L →
      (∀ z ∈ solSet A B, ‖A xt - A z‖ ≤ L * ‖xt - z‖) →
      0 < fbResNorm A B xt → fbResNorm A B xt ≤ M →
      (∀ v : H, 0 ≤ ⟪v, Jt v⟫_ℝ) →
      ‖Jt - DA xt‖ ≤ C_J * fbResNorm A B xt ^ θ →
      inexactResNorm B ((c * fbResNorm A B xt ^ ρ) • ContinuousLinearMap.id ℝ H + Jt) A xt xnext ≤
        ν * fbResNorm A B xt ^ (1 + ρ) →
      let rt := fbResNorm A B xt
      let dt := Metric.infDist xt (solSet A B)
      fbResNorm A B xnext ≤
        C₁ * dt ^ (1 + ρ) + C₂ * dt ^ (1 + p) + C₃ * (rt ^ (-ρ) * dt ^ (1 + p)) ^ (1 + p) := by
  let K : ℝ := C_J * M ^ (θ - ρ) / c
  let a₁ : ℝ := 4 + 2 * K; let a₂ : ℝ := 2 ^ (1 + p) * ζ / (1 + p)
  let a₃ : ℝ := (1 + L) * ν; let a₄ : ℝ := (2 + K) * ν
  have hK_nn : 0 ≤ K := by positivity
  have ha₁ : 0 ≤ a₁ := by positivity
  have ha₃ : 0 ≤ a₃ := by positivity
  have ha₄ : 0 ≤ a₄ := by positivity
  let C₁ : ℝ := (1 + K) * c * (L + 2) ^ ρ * a₁ + (1 + K) * a₃ * (L + 2) ^ (1 + ρ) +
    (1 + K) * c * a₄ * M ^ ρ * (L + 2) ^ (1 + ρ) + ν * (L + 2) ^ (1 + ρ)
  let C₂ : ℝ := (ζ / (1 + p)) * 4 ^ (1 + p) * (a₁ ^ (1 + p) + (a₃ * c⁻¹ * (L + 2)) ^ (1 + p) +
    (a₄ * M ^ ρ * (L + 2)) ^ (1 + p)) + (1 + K) * a₂
  let C₃ : ℝ := (ζ / (1 + p)) * 4 ^ (1 + p) * (a₂ * c⁻¹) ^ (1 + p)
  refine ⟨C₁, by positivity, C₂, by positivity, C₃, by positivity, ?_⟩
  intro U₀ xt xnext xBar Jt hU₀ hDA hxBar hxBar_mem hxt_mem hxnext_mem happrox hDA_xt hlip_sol
    hrt_pos hrt_le hJ_psd hJ_err hstop_step rt dt
  let μt : ℝ := c * rt ^ ρ
  have hμt_pos : 0 < μt := mul_pos hc (Real.rpow_pos_of_pos hrt_pos ρ)
  have hpt := oneStep_ptmono hB hU₀ hL hDA hc hρ hθ hCJ hM hxBar hxBar_mem hxt_mem happrox
    hDA_xt hrt_pos hrt_le hJ_psd hJ_err hstop_step
  have hrs := oneStep_rsuper hB hU₀ hDA hc hρ hθ hCJ hM hxt_mem hxnext_mem hrt_le hJ_err
    hstop_step
  have hLip : rt ≤ (L + 2) * dt := fbResNorm_le_mul_infDist hB hS hL hlip_sol
  have hdt_pos : 0 < dt := by nlinarith
  have h1p : 0 ≤ 1 + p := by linarith
  have h1ρ : 0 ≤ 1 + ρ := by linarith
  have hT4 : rt ^ (1 + ρ) ≤ M ^ ρ * rt := by
    simpa [Real.rpow_one, show 1 + ρ - 1 = ρ by ring] using
      rpow_le_mul_rpow_of_le (e₁ := 1 + ρ) (e₂ := 1) hrt_pos.le hrt_le hM zero_le_one (by linarith)
  have hpt_bd : ‖xnext - xt‖ ≤ a₁ * dt + a₂ * (μt⁻¹ * dt ^ (1 + p)) +
      (a₃ * c⁻¹ * (L + 2)) * dt + (a₄ * M ^ ρ * (L + 2)) * dt := by
    have h3 : a₃ * (μt⁻¹ * rt ^ (1 + ρ)) ≤ (a₃ * c⁻¹ * (L + 2)) * dt := by
      rw [inv_damping_mul_rpow hc hrt_pos]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLip (inv_nonneg.mpr hc.le))
        ha₃).trans_eq (by ring)
    have h4 : a₄ * rt ^ (1 + ρ) ≤ (a₄ * M ^ ρ * (L + 2)) * dt :=
      (mul_le_mul_of_nonneg_left (hT4.trans (mul_le_mul_of_nonneg_left hLip
        (Real.rpow_nonneg hM.le _))) ha₄).trans_eq (by ring)
    dsimp only [a₁, a₂, a₃, a₄] at *; linarith [hpt]
  have hnorm_p : ‖xnext - xt‖ ^ (1 + p) ≤ 4 ^ (1 + p) *
      ((a₁ ^ (1 + p) + (a₃ * c⁻¹ * (L + 2)) ^ (1 + p) + (a₄ * M ^ ρ * (L + 2)) ^ (1 + p)) *
        dt ^ (1 + p) + (a₂ * c⁻¹) ^ (1 + p) * (rt ^ (-ρ) * dt ^ (1 + p)) ^ (1 + p)) := by
    have hc3 : 0 ≤ a₃ * c⁻¹ * (L + 2) := by positivity
    have hc4 : 0 ≤ a₄ * M ^ ρ * (L + 2) := by positivity
    have h_eq : a₂ * (μt⁻¹ * dt ^ (1 + p)) = (a₂ * c⁻¹) * (rt ^ (-ρ) * dt ^ (1 + p)) := by
      dsimp [μt]; rw [Real.rpow_neg hrt_pos.le, mul_inv]; ring
    have hp2 := add4_rpow_le (mul_nonneg ha₁ hdt_pos.le)
      (by positivity : 0 ≤ a₂ * (μt⁻¹ * dt ^ (1 + p)))
      (mul_nonneg hc3 hdt_pos.le) (mul_nonneg hc4 hdt_pos.le) h1p
    rw [h_eq, Real.mul_rpow ha₁ hdt_pos.le, Real.mul_rpow hc3 hdt_pos.le,
      Real.mul_rpow hc4 hdt_pos.le,
      Real.mul_rpow (by positivity : 0 ≤ a₂ * c⁻¹)
        (by positivity : 0 ≤ rt ^ (-ρ) * dt ^ (1 + p))] at hp2
    rw [h_eq] at hpt_bd
    refine (Real.rpow_le_rpow (norm_nonneg _) hpt_bd h1p).trans (hp2.trans_eq ?_)
    dsimp only [rt]; ring
  have hμt_dt : μt * dt ≤ c * (L + 2) ^ ρ * dt ^ (1 + ρ) := by
    have h1 : rt ^ ρ ≤ (L + 2) ^ ρ * dt ^ ρ :=
      (Real.rpow_le_rpow hrt_pos.le hLip hρ).trans_eq (Real.mul_rpow (by linarith) hdt_pos.le)
    calc μt * dt = c * (rt ^ ρ * dt) := by dsimp [μt]; ring
      _ ≤ c * (((L + 2) ^ ρ * dt ^ ρ) * dt) := by gcongr
      _ = c * (L + 2) ^ ρ * dt ^ (1 + ρ) := by
          rw [mul_assoc _ _ dt, add_comm 1 ρ, Real.rpow_add hdt_pos, Real.rpow_one]; ring
  have hrt_1ρ : rt ^ (1 + ρ) ≤ (L + 2) ^ (1 + ρ) * dt ^ (1 + ρ) :=
    (Real.rpow_le_rpow hrt_pos.le hLip h1ρ).trans_eq (Real.mul_rpow (by linarith) hdt_pos.le)
  have hrt_2ρ : rt ^ (1 + 2 * ρ) ≤ M ^ ρ * (L + 2) ^ (1 + ρ) * dt ^ (1 + ρ) := by
    have h1 := rpow_le_mul_rpow_of_le (e₁ := 1 + 2 * ρ) (e₂ := 1 + ρ) hrt_pos.le hrt_le hM h1ρ
      (by linarith)
    rw [show 1 + 2 * ρ - (1 + ρ) = ρ by ring] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_left hrt_1ρ (Real.rpow_nonneg hM.le _))).trans_eq
      (by ring)
  have hμt_p : (1 + K) * μt * ‖xnext - xt‖ ≤
      ((1 + K) * c * (L + 2) ^ ρ * a₁ + (1 + K) * a₃ * (L + 2) ^ (1 + ρ) +
        (1 + K) * c * a₄ * M ^ ρ * (L + 2) ^ (1 + ρ)) * dt ^ (1 + ρ) +
      (1 + K) * a₂ * dt ^ (1 + p) := by
    have hmul : (1 + K) * μt * ‖xnext - xt‖ ≤ (1 + K) * μt * (a₁ * dt) +
        (1 + K) * μt * (a₂ * (μt⁻¹ * dt ^ (1 + p))) +
        (1 + K) * μt * (a₃ * (μt⁻¹ * rt ^ (1 + ρ))) + (1 + K) * μt * (a₄ * rt ^ (1 + ρ)) :=
      (mul_le_mul_of_nonneg_left hpt (mul_nonneg (by linarith) hμt_pos.le)).trans_eq (by ring)
    have hμ1 : (1 + K) * μt * (a₁ * dt) ≤ (1 + K) * c * (L + 2) ^ ρ * a₁ * dt ^ (1 + ρ) :=
      calc (1 + K) * μt * (a₁ * dt) = (1 + K) * a₁ * (μt * dt) := by ring
        _ ≤ (1 + K) * a₁ * (c * (L + 2) ^ ρ * dt ^ (1 + ρ)) :=
            mul_le_mul_of_nonneg_left hμt_dt (mul_nonneg (by linarith) ha₁)
        _ = (1 + K) * c * (L + 2) ^ ρ * a₁ * dt ^ (1 + ρ) := by ring
    have hμ2 : (1 + K) * μt * (a₂ * (μt⁻¹ * dt ^ (1 + p))) = (1 + K) * a₂ * dt ^ (1 + p) := by
      field_simp [hμt_pos.ne']
    have hμ3 : (1 + K) * μt * (a₃ * (μt⁻¹ * rt ^ (1 + ρ))) ≤
        (1 + K) * a₃ * (L + 2) ^ (1 + ρ) * dt ^ (1 + ρ) := by
      rw [show (1 + K) * μt * (a₃ * (μt⁻¹ * rt ^ (1 + ρ))) = (1 + K) * a₃ * rt ^ (1 + ρ) by
        field_simp [hμt_pos.ne']]
      exact (mul_le_mul_of_nonneg_left hrt_1ρ (mul_nonneg (by linarith) ha₃)).trans_eq (by ring)
    have hμ4 : (1 + K) * μt * (a₄ * rt ^ (1 + ρ)) ≤
        (1 + K) * c * a₄ * M ^ ρ * (L + 2) ^ (1 + ρ) * dt ^ (1 + ρ) :=
      calc (1 + K) * μt * (a₄ * rt ^ (1 + ρ))
          = (1 + K) * c * a₄ * (rt ^ ρ * rt ^ (1 + ρ)) := by dsimp [μt]; ring
        _ = (1 + K) * c * a₄ * rt ^ (1 + 2 * ρ) := by
            rw [← Real.rpow_add hrt_pos, show ρ + (1 + ρ) = 1 + 2 * ρ by ring]
        _ ≤ _ := (mul_le_mul_of_nonneg_left hrt_2ρ (by positivity)).trans_eq (by ring)
    linarith
  have h_final_r : (ζ / (1 + p)) * ‖xnext - xt‖ ^ (1 + p) ≤
      (C₂ - (1 + K) * a₂) * dt ^ (1 + p) + C₃ * (rt ^ (-ρ) * dt ^ (1 + p)) ^ (1 + p) :=
    (mul_le_mul_of_nonneg_left hnorm_p (div_nonneg hζ (by linarith))).trans_eq
      (by dsimp [C₂, C₃]; ring)
  have hν_bd : ν * rt ^ (1 + ρ) ≤ ν * (L + 2) ^ (1 + ρ) * dt ^ (1 + ρ) :=
    (mul_le_mul_of_nonneg_left hrt_1ρ hν).trans_eq (by ring)
  dsimp [C₁]; linarith [hrs, hμt_p, h_final_r, hν_bd]

end SingleStepEstimates

section SequenceEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Step-size estimate (`lemma:ptmono`, `eq:qmono`) along an inexact forward-backward sequence
staying inside a convex open neighborhood `U` of `solSet A B` with bounded residuals. -/
theorem lemma_ptmono {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (hS : (solSet A B).Nonempty) {U : Set H} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hSU : solSet A B ⊆ U) {p ζ L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ U, ∀ y ∈ U, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hDA : HasHolderDerivOn p ζ A DA U)
    {c ρ θ C_J ν M : ℝ} (hM : 0 < M)
    {x : ℕ → H} {J : ℕ → H →L[ℝ] H}
    (hseq : IsInexactFBSeq A DA B c ρ θ C_J ν x J)
    (hxU : ∀ t : ℕ, x t ∈ U)
    (hbd : ∀ t : ℕ, fbResNorm A B (x t) ≤ M)
    (hstop : ∀ t : ℕ, fbResNorm A B (x t) = 0 → x (t + 1) = x t) :
    let r := fun t ↦ fbResNorm A B (x t)
    let d := fun t ↦ Metric.infDist (x t) (solSet A B)
    let μ := fun t ↦ c * r t ^ ρ
    (∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∃ C₃ ≥ 0, ∃ C₄ ≥ 0, ∀ t : ℕ,
      ‖x (t + 1) - x t‖ ≤
        C₁ * d t + C₂ * ((μ t)⁻¹ * d t ^ (1 + p)) +
          C₃ * ((μ t)⁻¹ * r t ^ (1 + ρ)) + C₄ * r t ^ (1 + ρ)) ∧
    ((fun t ↦ ‖x (t + 1) - x t‖) =O[atTop]
      (fun t ↦ d t + (μ t)⁻¹ * d t ^ (1 + p) + (μ t)⁻¹ * r t ^ (1 + ρ) + r t ^ (1 + ρ))) := by
  intro r d μ
  rw [isInexactFBSeq_def] at hseq
  have hDA' := (hasHolderDerivOn_iff).mp hDA
  rcases hseq with ⟨hc, hρ, hθ, hCJ, hν, hstep⟩
  let K : ℝ := C_J * M ^ (θ - ρ) / c
  let C₁ : ℝ := 4 + 2 * K; let C₂ : ℝ := 2 ^ (1 + p) * ζ / (1 + p)
  let C₃ : ℝ := (1 + L) * ν; let C₄ : ℝ := (2 + K) * ν
  have hK : 0 ≤ K := by positivity
  have h1p : 0 < 1 + p := by linarith [hDA'.1]
  have hμ_nn : ∀ t, 0 ≤ (μ t)⁻¹ := fun t ↦
    inv_nonneg.mpr (mul_nonneg hc.le (Real.rpow_nonneg (fbResNorm_nonneg _ _ _) _))
  have hpt : ∀ t : ℕ, ‖x (t + 1) - x t‖ ≤
      C₁ * d t + C₂ * ((μ t)⁻¹ * d t ^ (1 + p)) +
        C₃ * ((μ t)⁻¹ * r t ^ (1 + ρ)) + C₄ * r t ^ (1 + ρ) := by
    intro t
    rcases eq_or_lt_of_le (fbResNorm_nonneg A B (x t)) with h0 | hpos
    · rw [hstop t h0.symm, sub_self, norm_zero]
      positivity [Metric.infDist_nonneg (x := x t) (s := solSet A B),
        fbResNorm_nonneg A B (x t), hμ_nn t, hDA'.2.2.1]
    · obtain ⟨xBar, hxBar, happrox⟩ := exists_mem_solSet_norm_sub_le_two_mul hA hB hS (x t)
      exact oneStep_ptmono hB hU_conv hL hDA hc hρ hθ hCJ hM hxBar (hSU hxBar) (hxU t)
        happrox (norm_fderiv_le_of_isOpen hU_open hL hlip hDA (hxU t))
        hpos (hbd t) (hstep t).1 (hstep t).2.1 (hstep t).2.2
  exact ⟨⟨C₁, by positivity, C₂, by positivity [hDA'.2.2.1], C₃, by positivity, C₄, by positivity,
      hpt⟩,
    isBigO_of_four_le C₁ C₂ C₃ C₄ (fun _ ↦ norm_nonneg _) (fun _ ↦ Metric.infDist_nonneg)
      (fun t ↦ mul_nonneg (hμ_nn t) (Real.rpow_nonneg Metric.infDist_nonneg _))
      (fun t ↦ mul_nonneg (hμ_nn t) (Real.rpow_nonneg (fbResNorm_nonneg _ _ _) _))
      (fun t ↦ Real.rpow_nonneg (fbResNorm_nonneg _ _ _) _) hpt⟩

/-- Residual estimate (`lemma:ytmono`, `eq:gtmono`) along an inexact forward-backward sequence
staying inside a convex open neighborhood `U` of `solSet A B` with bounded residuals. -/
theorem lemma_ytmono {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (hS : (solSet A B).Nonempty) {U : Set H} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hSU : solSet A B ⊆ U) {p ζ L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ U, ∀ y ∈ U, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hDA : HasHolderDerivOn p ζ A DA U)
    {c ρ θ C_J ν M : ℝ} (hM : 0 < M)
    {x : ℕ → H} {J : ℕ → H →L[ℝ] H}
    (hseq : IsInexactFBSeq A DA B c ρ θ C_J ν x J)
    (hxU : ∀ t : ℕ, x t ∈ U)
    (hbd : ∀ t : ℕ, fbResNorm A B (x t) ≤ M)
    (hstop : ∀ t : ℕ, fbResNorm A B (x t) = 0 → x (t + 1) = x t) :
    let r := fun t ↦ fbResNorm A B (x t)
    let d := fun t ↦ Metric.infDist (x t) (solSet A B)
    (∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∃ C₃ ≥ 0, ∀ t : ℕ,
      r (t + 1) ≤ C₁ * d t ^ (1 + ρ) + C₂ * d t ^ (1 + p) +
        C₃ * (r t ^ (-ρ) * d t ^ (1 + p)) ^ (1 + p)) ∧
    ((fun t ↦ r (t + 1)) =O[atTop]
      (fun t ↦ d t ^ (1 + ρ) + d t ^ (1 + p) + (r t ^ (-ρ) * d t ^ (1 + p)) ^ (1 + p))) := by
  intro r d
  rw [isInexactFBSeq_def] at hseq; have hDA' := (hasHolderDerivOn_iff).mp hDA
  rcases hseq with ⟨hc, hρ, hθ, hCJ, hν, hstep⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, hyt⟩ :=
    oneStep_ytmono hB hS hDA'.1 hDA'.2.2.1 hL hc hρ hθ hCJ hν hM
  have hbd_step : ∀ t : ℕ, r (t + 1) ≤
      C₁ * d t ^ (1 + ρ) + C₂ * d t ^ (1 + p) + C₃ * (r t ^ (-ρ) * d t ^ (1 + p)) ^ (1 + p) := by
    intro t
    rcases eq_or_lt_of_le (fbResNorm_nonneg A B (x t)) with h0 | hpos
    · have h0' : r (t + 1) = 0 := by dsimp [r]; rw [hstop t h0.symm, ← h0]
      rw [h0']; positivity [Metric.infDist_nonneg (x := x t) (s := solSet A B),
        fbResNorm_nonneg A B (x t)]
    · obtain ⟨xBar, hxBar, happrox⟩ := exists_mem_solSet_norm_sub_le_two_mul hA hB hS (x t)
      exact hyt hU_conv hDA hxBar (hSU hxBar) (hxU t) (hxU (t + 1)) happrox
        (norm_fderiv_le_of_isOpen hU_open hL hlip hDA (hxU t))
        (fun z hz ↦ hlip (x t) (hxU t) z (hSU hz)) hpos (hbd t)
        (hstep t).1 (hstep t).2.1 (hstep t).2.2
  refine ⟨⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, hbd_step⟩,
    isBigO_of_three_le C₁ C₂ C₃ (fun _ ↦ fbResNorm_nonneg _ _ _)
      (fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg _)
      (fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg _)
      (fun _ ↦ Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (fbResNorm_nonneg _ _ _) _)
        (Real.rpow_nonneg Metric.infDist_nonneg _)) _) hbd_step⟩

end SequenceEstimates

section BallTrappingAndStepBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Topological ball-trapping on `V := {z | fbResNorm A B z ≤ ε}`: shrinking `ε₁ ≤ ε` traps
`x_t, x_{t+1}` in `Metric.ball xBar (ε / (L + 2)) ⊆ V` and yields `‖x_{t+1} - x_t‖ ≤ C r_t^τ`. -/
theorem ball_trap_holder_pos {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B) (hS : (solSet A B).Nonempty)
    {κ ε q L p ζ : ℝ} (heb : HasHolderErrorBound A B κ ε q) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ {z : H | fbResNorm A B z ≤ ε},
      ∀ y ∈ {z : H | fbResNorm A B z ≤ ε}, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hDA : HasHolderDerivOn p ζ A DA {z : H | fbResNorm A B z ≤ ε})
    {c ρ θ C_J ν : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ) (hCJ : 0 ≤ C_J) (hν : 0 ≤ ν)
    (hq : (q + p * q - ρ) * (1 + p) > 1) :
    let τ : ℝ := min q (min ((1 + p) * q - ρ) (min 1 (1 + ρ)))
    0 < τ ∧ ∃ ε₁ ∈ Set.Ioc 0 ε, ∃ C_step ≥ 0, ∀ {xt xnext : H} {Jt : H →L[ℝ] H},
      0 < fbResNorm A B xt → fbResNorm A B xt ≤ ε₁ →
      (∀ v : H, 0 ≤ ⟪v, Jt v⟫_ℝ) → ‖Jt - DA xt‖ ≤ C_J * fbResNorm A B xt ^ θ →
      inexactResNorm B
        ((c * fbResNorm A B xt ^ ρ) • ContinuousLinearMap.id ℝ H + Jt) A xt xnext ≤
        ν * fbResNorm A B xt ^ (1 + ρ) →
      ∃ xBar ∈ solSet A B, ‖xt - xBar‖ ≤ 2 * Metric.infDist xt (solSet A B) ∧
        xt ∈ Metric.ball xBar (ε / (L + 2)) ∧ xnext ∈ Metric.ball xBar (ε / (L + 2)) ∧
        ‖DA xt‖ ≤ L ∧ ‖xnext - xt‖ ≤ C_step * fbResNorm A B xt ^ τ := by
  intro τ
  rw [hasHolderErrorBound_iff] at heb; have hDA' := (hasHolderDerivOn_iff).mp hDA
  rcases heb with ⟨hκ, hε, hq_pos, heb_bd⟩
  have h1p_pos : 0 < 1 + p := by linarith [hDA'.1]
  have hq_sub : 0 < (1 + p) * q - ρ :=
    by linarith [pos_of_mul_pos_left (by linarith : 0 < (q + p * q - ρ) * (1 + p)) h1p_pos.le]
  have hτ_pos : 0 < τ := lt_min hq_pos (lt_min hq_sub (lt_min zero_lt_one (by linarith)))
  let R : ℝ := ε / (L + 2); have hR_pos : 0 < R := div_pos hε (by linarith)
  let K : ℝ := C_J * ε ^ (θ - ρ) / c
  let a₁ : ℝ := 4 + 2 * K; let a₂ : ℝ := 2 ^ (1 + p) * ζ / (1 + p)
  let a₃ : ℝ := (1 + L) * ν; let a₄ : ℝ := (2 + K) * ν
  have ha₁ : 0 ≤ a₁ := by positivity
  have ha₂ : 0 ≤ a₂ := by positivity [hDA'.2.2.1]
  have ha₃ : 0 ≤ a₃ := by positivity
  have ha₄ : 0 ≤ a₄ := by positivity
  let C_step : ℝ := a₁ * κ * ε ^ (q - τ) + a₂ * c⁻¹ * κ ^ (1 + p) * ε ^ ((1 + p) * q - ρ - τ) +
    a₃ * c⁻¹ * ε ^ (1 - τ) + a₄ * ε ^ (1 + ρ - τ)
  have hC_step : 0 ≤ C_step := by positivity
  obtain ⟨δ₁, ⟨hδ₁_pos, hδ₁_le⟩, hδ₁_lt⟩ :=
    exists_pos_le_mul_rpow_lt (half_pos hR_pos) (by linarith : 0 ≤ 2 * κ) hq_pos hε
  obtain ⟨δ₂, ⟨hδ₂_pos, hδ₂_le⟩, hδ₂_lt⟩ :=
    exists_pos_le_mul_rpow_lt (half_pos hR_pos) hC_step hτ_pos hδ₁_pos
  refine ⟨hτ_pos, δ₂, ⟨hδ₂_pos, hδ₂_le.trans hδ₁_le⟩, C_step, hC_step, ?_⟩
  intro xt xnext Jt hrt_pos hrt_le hJ_psd hJ_err hstop_step
  have hrt_eps : fbResNorm A B xt ≤ ε := hrt_le.trans (hδ₂_le.trans hδ₁_le)
  have hdt_le := heb_bd xt hrt_eps
  obtain ⟨xBar, hxBar, happrox⟩ := exists_mem_solSet_norm_sub_le_two_mul hA hB hS xt
  have hxt_ball : ‖xt - xBar‖ < R / 2 :=
    happrox.trans_lt ((mul_le_mul_of_nonneg_left hdt_le zero_le_two).trans_lt
      (by simpa [mul_assoc] using hδ₁_lt (fbResNorm A B xt) hrt_pos.le (hrt_le.trans hδ₂_le)))
  have hxt_mem : xt ∈ Metric.ball xBar R := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hsub := ball_subset_resLevel_of_lipschitzOn hA hB hε hL hlip hxBar
  have hDA_ball := hasHolderDerivOn_mono hsub hDA
  have hDA_xt := norm_fderiv_le_of_isOpen Metric.isOpen_ball hL
    (fun x hx y hy ↦ hlip x (hsub hx) y (hsub hy)) hDA_ball hxt_mem
  have hpt := oneStep_ptmono hB (convex_ball xBar R) hL hDA_ball hc hρ hθ hCJ hε hxBar
    (Metric.mem_ball_self hR_pos) hxt_mem happrox hDA_xt hrt_pos hrt_eps hJ_psd hJ_err hstop_step
  let rt : ℝ := fbResNorm A B xt; let μt : ℝ := c * rt ^ ρ
  have hterm1 : a₁ * Metric.infDist xt (solSet A B) ≤ a₁ * κ * ε ^ (q - τ) * rt ^ τ :=
    (mul_le_mul_of_nonneg_left (hdt_le.trans (mul_le_mul_of_nonneg_left (rpow_le_mul_rpow_of_le
      (e₁ := q) (e₂ := τ) hrt_pos.le hrt_eps hε hτ_pos.le (min_le_left _ _)) hκ.le)) ha₁
      ).trans_eq (by ring)
  have hterm2 : a₂ * (μt⁻¹ * Metric.infDist xt (solSet A B) ^ (1 + p)) ≤
      a₂ * c⁻¹ * κ ^ (1 + p) * ε ^ ((1 + p) * q - ρ - τ) * rt ^ τ := by
    have hdt_pow : Metric.infDist xt (solSet A B) ^ (1 + p) ≤ κ ^ (1 + p) * rt ^ ((1 + p) * q) :=
      (Real.rpow_le_rpow Metric.infDist_nonneg hdt_le h1p_pos.le).trans_eq (by
        rw [Real.mul_rpow hκ.le (Real.rpow_nonneg hrt_pos.le _), ← Real.rpow_mul hrt_pos.le,
          mul_comm q (1 + p)])
    have hp := rpow_le_mul_rpow_of_le (e₁ := (1 + p) * q - ρ) (e₂ := τ) hrt_pos.le hrt_eps hε
      hτ_pos.le (le_trans (min_le_right _ _) (min_le_left _ _))
    rw [show μt⁻¹ = c⁻¹ * rt ^ (-ρ) by dsimp [μt]; rw [Real.rpow_neg hrt_pos.le, mul_inv]]
    calc a₂ * (c⁻¹ * rt ^ (-ρ) * Metric.infDist xt (solSet A B) ^ (1 + p))
        ≤ a₂ * (c⁻¹ * rt ^ (-ρ) * (κ ^ (1 + p) * rt ^ ((1 + p) * q))) := by gcongr
      _ = a₂ * c⁻¹ * κ ^ (1 + p) * (rt ^ (-ρ) * rt ^ ((1 + p) * q)) := by ring
      _ = a₂ * c⁻¹ * κ ^ (1 + p) * rt ^ ((1 + p) * q - ρ) := by
          rw [← Real.rpow_add hrt_pos, show -ρ + (1 + p) * q = (1 + p) * q - ρ by ring]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)
  have hterm3 : a₃ * (μt⁻¹ * rt ^ (1 + ρ)) ≤ a₃ * c⁻¹ * ε ^ (1 - τ) * rt ^ τ := by
    have hp := rpow_le_mul_rpow_of_le (e₁ := 1) (e₂ := τ) hrt_pos.le hrt_eps hε hτ_pos.le
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    rw [inv_damping_mul_rpow hc hrt_pos]; rw [Real.rpow_one] at hp
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hc.le)) ha₃
      ).trans_eq (by ring)
  have hterm4 : a₄ * rt ^ (1 + ρ) ≤ a₄ * ε ^ (1 + ρ - τ) * rt ^ τ :=
    (mul_le_mul_of_nonneg_left (rpow_le_mul_rpow_of_le (e₁ := 1 + ρ) (e₂ := τ) hrt_pos.le hrt_eps
      hε hτ_pos.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (min_le_right _ _)))) ha₄).trans_eq (by ring)
  have hstep_bd : ‖xnext - xt‖ ≤ C_step * rt ^ τ := by
    have hpt' : ‖xnext - xt‖ ≤ a₁ * Metric.infDist xt (solSet A B) + a₂ * (μt⁻¹ *
        Metric.infDist xt (solSet A B) ^ (1 + p)) + a₃ * (μt⁻¹ * rt ^ (1 + ρ)) +
        a₄ * rt ^ (1 + ρ) := hpt
    dsimp only [C_step]; linarith
  have hxnext_mem : xnext ∈ Metric.ball xBar R := by
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖xnext - xBar‖ ≤ ‖xnext - xt‖ + ‖xt - xBar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (xnext - xt) (xt - xBar)
    linarith [hδ₂_lt rt hrt_pos.le hrt_le]
  exact ⟨xBar, hxBar, happrox, hxt_mem, hxnext_mem, hDA_xt, hstep_bd⟩

/-- Single-step `eq:pbmono` step bound on `V = {z | fbResNorm A B z ≤ ε}` when `0 < r(x_t) ≤ ε₁`. -/
theorem oneStep_pbmono {A : H → H} {DA : H → H →L[ℝ] H} {B : H → Set H}
    (hA : Continuous A) (hB : MonotoneOperator.IsMaximalMonotone B) (hS : (solSet A B).Nonempty)
    {κ ε q L p ζ : ℝ} (heb : HasHolderErrorBound A B κ ε q) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ {z : H | fbResNorm A B z ≤ ε},
      ∀ y ∈ {z : H | fbResNorm A B z ≤ ε}, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hDA : HasHolderDerivOn p ζ A DA {z : H | fbResNorm A B z ≤ ε})
    {c ρ θ C_J ν : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ) (hCJ : 0 ≤ C_J) (hν : 0 ≤ ν)
    (hq : (q + p * q - ρ) * (1 + p) > 1) :
    ∃ ε₁ ∈ Set.Ioc 0 ε, ∃ C_p ≥ 0, ∀ {xt xnext : H} {Jt : H →L[ℝ] H},
      0 < fbResNorm A B xt → fbResNorm A B xt ≤ ε₁ →
      (∀ v : H, 0 ≤ ⟪v, Jt v⟫_ℝ) → ‖Jt - DA xt‖ ≤ C_J * fbResNorm A B xt ^ θ →
      inexactResNorm B
        ((c * fbResNorm A B xt ^ ρ) • ContinuousLinearMap.id ℝ H + Jt) A xt xnext ≤
        ν * fbResNorm A B xt ^ (1 + ρ) →
      ‖xnext - xt‖ ≤ C_p * Metric.infDist xt (solSet A B) ^ min 1 (1 + p - ρ / q) := by
  obtain ⟨_, ε₁, hε₁, _, _, htrap⟩ :=
    ball_trap_holder_pos hA hB hS heb hL hlip hDA hc hρ hθ hCJ hν hq
  rw [hasHolderErrorBound_iff] at heb; have hDA' := (hasHolderDerivOn_iff).mp hDA
  rcases heb with ⟨hκ, hε, hq_pos, heb_bd⟩
  have h1p_pos : 0 < 1 + p := by linarith [hDA'.1]
  have hq_sub : 0 < (1 + p) * q - ρ :=
    by linarith [pos_of_mul_pos_left (by linarith : 0 < (q + p * q - ρ) * (1 + p)) h1p_pos.le]
  let m : ℝ := min 1 (1 + p - ρ / q)
  have hm_pos : 0 < m := lt_min zero_lt_one (by
    rw [show 1 + p - ρ / q = ((1 + p) * q - ρ) / q by field_simp [hq_pos.ne']]
    exact div_pos hq_sub hq_pos)
  let D : ℝ := max 1 (κ * ε ^ q)
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K : ℝ := C_J * ε ^ (θ - ρ) / c
  let a₁ : ℝ := 4 + 2 * K; let a₂ : ℝ := 2 ^ (1 + p) * ζ / (1 + p)
  let a₃ : ℝ := (1 + L) * ν; let a₄ : ℝ := (2 + K) * ν
  have ha₁ : 0 ≤ a₁ := by positivity
  have ha₂ : 0 ≤ a₂ := by positivity [hDA'.2.2.1]
  have ha₃ : 0 ≤ a₃ := by positivity
  have ha₄ : 0 ≤ a₄ := by positivity
  let A_lin : ℝ := a₁ + a₃ * c⁻¹ * (L + 2) + a₄ * ε ^ ρ * (L + 2)
  let B_pow : ℝ := a₂ * c⁻¹ * κ ^ (ρ / q)
  let C_p : ℝ := A_lin * D ^ (1 - m) + B_pow * D ^ (1 + p - ρ / q - m)
  refine ⟨ε₁, hε₁, C_p, by positivity, ?_⟩
  intro xt xnext Jt hrt_pos hrt_le hJ_psd hJ_err hstop_step
  obtain ⟨xBar, hxBar, happrox, hxt_mem, _, hDA_xt, _⟩ :=
    htrap hrt_pos hrt_le hJ_psd hJ_err hstop_step
  have hrt_eps : fbResNorm A B xt ≤ ε := hrt_le.trans hε₁.2
  have hsub := ball_subset_resLevel_of_lipschitzOn hA hB hε hL hlip hxBar
  have hpt := oneStep_ptmono hB (convex_ball xBar (ε / (L + 2))) hL (hasHolderDerivOn_mono hsub hDA)
    hc hρ hθ hCJ hε hxBar (Metric.mem_ball_self (div_pos hε (by linarith))) hxt_mem happrox
    hDA_xt hrt_pos hrt_eps hJ_psd hJ_err hstop_step
  let rt : ℝ := fbResNorm A B xt; let dt : ℝ := Metric.infDist xt (solSet A B)
  let μt : ℝ := c * rt ^ ρ
  have hLip : rt ≤ (L + 2) * dt := fbResNorm_le_mul_infDist hB hS hL fun z hz ↦
    hlip xt (hsub hxt_mem) z
      (by simpa [fbResNorm_eq_zero_iff.mpr (mem_solSet_iff.mp hz)] using hε.le)
  have hdt_pos : 0 < dt := by nlinarith
  have hdt_le := heb_bd xt hrt_eps
  have hdt_D : dt ≤ D := hdt_le.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hrt_pos.le hrt_eps hq_pos.le) hκ.le).trans (le_max_right _ _))
  have hrt_neg := rpow_neg_le_of_le_mul_rpow hdt_pos hrt_pos hκ hq_pos hρ hdt_le
  have hT2 : a₂ * (μt⁻¹ * dt ^ (1 + p)) ≤ B_pow * dt ^ (1 + p - ρ / q) := by
    rw [show μt⁻¹ = c⁻¹ * rt ^ (-ρ) by dsimp [μt]; rw [Real.rpow_neg hrt_pos.le, mul_inv]]
    calc a₂ * (c⁻¹ * rt ^ (-ρ) * dt ^ (1 + p))
        = a₂ * c⁻¹ * (rt ^ (-ρ) * dt ^ (1 + p)) := by ring
      _ ≤ a₂ * c⁻¹ * ((κ ^ (ρ / q) * dt ^ (-ρ / q)) * dt ^ (1 + p)) := by gcongr
      _ = B_pow * dt ^ (1 + p - ρ / q) := by
          dsimp [B_pow]; rw [mul_assoc _ _ (dt ^ (1 + p)), ← Real.rpow_add hdt_pos,
            show -ρ / q + (1 + p) = 1 + p - ρ / q by ring]; ring
  have hT3 : a₃ * (μt⁻¹ * rt ^ (1 + ρ)) ≤ (a₃ * c⁻¹ * (L + 2)) * dt := by
    rw [inv_damping_mul_rpow hc hrt_pos]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLip (inv_nonneg.mpr hc.le)) ha₃
      ).trans_eq (by ring)
  have hT4 : a₄ * rt ^ (1 + ρ) ≤ (a₄ * ε ^ ρ * (L + 2)) * dt := by
    have hp := rpow_le_mul_rpow_of_le (e₁ := 1 + ρ) (e₂ := 1) hrt_pos.le hrt_eps hε zero_le_one
      (by linarith)
    simp only [Real.rpow_one, show 1 + ρ - 1 = ρ by ring] at hp
    exact (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hLip
      (Real.rpow_nonneg hε.le _))) ha₄).trans_eq (by ring)
  have hdt1 : dt ≤ D ^ (1 - m) * dt ^ m := by
    simpa [Real.rpow_one] using
      rpow_le_mul_rpow_of_le (e₁ := 1) (e₂ := m) hdt_pos.le hdt_D hD_pos hm_pos.le (min_le_left _ _)
  have hdt2 : dt ^ (1 + p - ρ / q) ≤ D ^ (1 + p - ρ / q - m) * dt ^ m := rpow_le_mul_rpow_of_le
    (e₁ := 1 + p - ρ / q) (e₂ := m) hdt_pos.le hdt_D hD_pos hm_pos.le (min_le_right _ _)
  calc ‖xnext - xt‖ ≤ A_lin * dt + B_pow * dt ^ (1 + p - ρ / q) := by
        dsimp [A_lin]; linarith [hpt, hT2, hT3, hT4]
    _ ≤ A_lin * (D ^ (1 - m) * dt ^ m) + B_pow * (D ^ (1 + p - ρ / q - m) * dt ^ m) := by gcongr
    _ = C_p * dt ^ m := by dsimp [C_p]; ring

end BallTrappingAndStepBound

end Papers.arxiv_2602_10470
