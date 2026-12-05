module

public import Papers.arxiv_2607_05922.Differentiability

import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Pointwise Gradient Bounds for Auxiliary Potentials

Quantitative pointwise upper bounds for $\|\nabla t(x)\|$ and $\|\nabla s(x)\|$ near the origin
$B_{h_0}(0) \setminus \{0\}$, on intermediate annuli $B_{R_0}(0) \setminus B_{h_0}(0)$, and in the
exterior region $\mathbb{R}^n \setminus B_{R_0}(0)$ (`\label{le4}`, `\eqref{s}`).

## Main declarations

* `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution.norm_gradient_steinWeissAuxS_le_near`,
  `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution.norm_gradient_steinWeissAuxS_le_mid`,
  `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution.norm_gradient_steinWeissAuxS_le_far`:
  piecewise gradient bounds for $s(x)$ in the three spatial regimes.
* `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution.norm_gradient_steinWeissAuxT_le_near`,
  `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution.norm_gradient_steinWeissAuxT_le_mid`,
  `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution.norm_gradient_steinWeissAuxT_le_far`:
  symmetric piecewise gradient bounds for $t(x)$.
* `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution.exists_gradient_bounds` and
  `Papers.arxiv_2607_05922.IsAEPositiveSteinWeissSolution.exists_gradient_bounds`:
  bundled Lemma 2.3 (`\label{le4}`, `\eqref{s}`) gradient estimates for pointwise and
  almost-everywhere positive solutions.

## Source correspondence

* `arXiv:2607.05922v1`, Section 2 (Lemma 2.3, `\label{le4}`, `\eqref{s}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2607_05922

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Helper estimates for differentiated kernels and radial powers -/

section GradientBoundHelpers

private lemma integrable_norm_gradient_kernel_left {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Integrable (fun y ↦ Λ * ‖x - y‖ ^ (Λ - 1) * ((u y) ^ (-p₁) * ‖y‖ ^ α)) volume := by
  have hg := h.integrable_gradient_kernel_left hn hp₁ hp₂ hΛ hx
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨x, 0, hx⟩⟩
  refine hg.norm.congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
  have hxy : x ≠ y := Ne.symm hy
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hnn : 0 ≤ Λ * ‖x - y‖ ^ (Λ - 2) * (u y) ^ (-p₁) * ‖y‖ ^ α :=
    mul_nonneg (mul_nonneg (mul_nonneg hΛ.le (Real.rpow_nonneg hpos.le _))
      (Real.rpow_nonneg (h.nonneg_left y) _)) (Real.rpow_nonneg (norm_nonneg y) _)
  rw [norm_smul, Real.norm_of_nonneg hnn]
  calc
    Λ * ‖x - y‖ ^ (Λ - 2) * (u y) ^ (-p₁) * ‖y‖ ^ α * ‖x - y‖
        = Λ * (‖x - y‖ ^ (Λ - 2) * ‖x - y‖ ^ (1 : ℝ)) * ((u y) ^ (-p₁) * ‖y‖ ^ α) := by
      rw [Real.rpow_one]; ring
    _ = Λ * ‖x - y‖ ^ (Λ - 1) * ((u y) ^ (-p₁) * ‖y‖ ^ α) := by
      rw [← Real.rpow_add hpos, show (Λ - 2) + 1 = Λ - 1 by ring]

private lemma norm_gradient_steinWeissAuxS_le_integral {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖gradient (steinWeissAuxS α β p₁ Λ u v) x‖ ≤
      ∫ y, Λ * ‖x - y‖ ^ (Λ - 1) * ((u y) ^ (-p₁) * ‖y‖ ^ α) := by
  rw [h.gradient_steinWeissAuxS_eq hn hp₁ hp₂ hΛ hx]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (h.integrable_gradient_kernel_left hn hp₁ hp₂ hΛ hx).norm
      (integrable_norm_gradient_kernel_left h hn hp₁ hp₂ hΛ hx)
      (Eventually.of_forall fun y ↦ ?_))
  rcases eq_or_ne x y with rfl | hne
  · simp only [sub_self, smul_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hΛ.le (Real.rpow_nonneg le_rfl _))
      (mul_nonneg (Real.rpow_nonneg (h.nonneg_left x) _) (Real.rpow_nonneg (norm_nonneg x) _))
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hnn : 0 ≤ Λ * ‖x - y‖ ^ (Λ - 2) * (u y) ^ (-p₁) * ‖y‖ ^ α :=
      mul_nonneg (mul_nonneg (mul_nonneg hΛ.le (Real.rpow_nonneg hpos.le _))
        (Real.rpow_nonneg (h.nonneg_left y) _)) (Real.rpow_nonneg (norm_nonneg y) _)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg hnn]
    exact (calc
      Λ * ‖x - y‖ ^ (Λ - 2) * (u y) ^ (-p₁) * ‖y‖ ^ α * ‖x - y‖
          = Λ * (‖x - y‖ ^ (Λ - 2) * ‖x - y‖ ^ (1 : ℝ)) * ((u y) ^ (-p₁) * ‖y‖ ^ α) := by
        rw [Real.rpow_one]; ring
      _ = Λ * ‖x - y‖ ^ (Λ - 1) * ((u y) ^ (-p₁) * ‖y‖ ^ α) := by
        rw [← Real.rpow_add hpos, show (Λ - 2) + 1 = Λ - 1 by ring]).le

private lemma rpow_mul_norm_rpow_le_of_ne_zero {n : ℕ} {α p₁ Λ C₁ : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hC₁ : 0 < C₁) (hp₁ : 0 < p₁)
    (hbd : ∀ y, y ≠ 0 → C₁⁻¹ * (1 + ‖y‖ ^ Λ) ≤ u y / ‖y‖ ^ α)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    (u y) ^ (-p₁) * ‖y‖ ^ α ≤ C₁ ^ p₁ * ‖y‖ ^ ((1 - p₁) * α) := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hyα_pos : 0 < ‖y‖ ^ α := Real.rpow_pos_of_pos hy_pos α
  have hu_lo : C₁⁻¹ * ‖y‖ ^ α ≤ u y := by
    have h1 : C₁⁻¹ ≤ u y / ‖y‖ ^ α := by
      have h1Λ : (1 : ℝ) ≤ 1 + ‖y‖ ^ Λ := le_add_of_nonneg_right (Real.rpow_nonneg hy_pos.le Λ)
      calc
        C₁⁻¹ = C₁⁻¹ * 1 := (mul_one _).symm
        _ ≤ C₁⁻¹ * (1 + ‖y‖ ^ Λ) := mul_le_mul_of_nonneg_left h1Λ (inv_nonneg.mpr hC₁.le)
        _ ≤ u y / ‖y‖ ^ α := hbd y hy
    exact (le_div_iff₀ hyα_pos).mp h1
  have hup_le : (u y) ^ (-p₁) ≤ C₁ ^ p₁ * ‖y‖ ^ (-p₁ * α) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hC₁) hyα_pos) hu_lo
      (neg_nonpos.mpr hp₁.le)
    rw [Real.mul_rpow (inv_nonneg.mpr hC₁.le) hyα_pos.le, Real.inv_rpow hC₁.le,
      ← Real.rpow_neg hC₁.le, neg_neg, ← Real.rpow_mul hy_pos.le, mul_comm α (-p₁)] at h1
    exact h1
  calc
    (u y) ^ (-p₁) * ‖y‖ ^ α
        ≤ (C₁ ^ p₁ * ‖y‖ ^ (-p₁ * α)) * ‖y‖ ^ α := mul_le_mul_of_nonneg_right hup_le hyα_pos.le
    _ = C₁ ^ p₁ * (‖y‖ ^ (-p₁ * α) * ‖y‖ ^ α) := by ring
    _ = C₁ ^ p₁ * ‖y‖ ^ ((1 - p₁) * α) := by
      rw [← Real.rpow_add hy_pos, show -p₁ * α + α = (1 - p₁) * α by ring]

private lemma rpow_mul_norm_rpow_le_far_of_ne_zero {n : ℕ} {α p₁ Λ C₁ : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hC₁ : 0 < C₁) (hp₁ : 0 < p₁)
    (hbd : ∀ y, y ≠ 0 → C₁⁻¹ * (1 + ‖y‖ ^ Λ) ≤ u y / ‖y‖ ^ α)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    (u y) ^ (-p₁) * ‖y‖ ^ α ≤ C₁ ^ p₁ * ‖y‖ ^ (-p₁ * (Λ + α) + α) := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hyα_pos : 0 < ‖y‖ ^ α := Real.rpow_pos_of_pos hy_pos α
  have hu_lo : C₁⁻¹ * ‖y‖ ^ (Λ + α) ≤ u y := by
    have h1 : C₁⁻¹ * ‖y‖ ^ Λ ≤ u y / ‖y‖ ^ α := by
      have h1Λ : ‖y‖ ^ Λ ≤ 1 + ‖y‖ ^ Λ := le_add_of_nonneg_left zero_le_one
      exact (mul_le_mul_of_nonneg_left h1Λ (inv_nonneg.mpr hC₁.le)).trans (hbd y hy)
    calc
      C₁⁻¹ * ‖y‖ ^ (Λ + α) = (C₁⁻¹ * ‖y‖ ^ Λ) * ‖y‖ ^ α := by
        rw [Real.rpow_add hy_pos]; ring
      _ ≤ u y := (le_div_iff₀ hyα_pos).mp h1
  have hup_le : (u y) ^ (-p₁) ≤ C₁ ^ p₁ * ‖y‖ ^ (-p₁ * (Λ + α)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos
      (mul_pos (inv_pos.mpr hC₁) (Real.rpow_pos_of_pos hy_pos (Λ + α))) hu_lo
      (neg_nonpos.mpr hp₁.le)
    rw [Real.mul_rpow (inv_nonneg.mpr hC₁.le) (Real.rpow_nonneg hy_pos.le _),
      Real.inv_rpow hC₁.le, ← Real.rpow_neg hC₁.le, neg_neg,
      ← Real.rpow_mul hy_pos.le, mul_comm (Λ + α) (-p₁)] at h1
    exact h1
  calc
    (u y) ^ (-p₁) * ‖y‖ ^ α
        ≤ (C₁ ^ p₁ * ‖y‖ ^ (-p₁ * (Λ + α))) * ‖y‖ ^ α :=
      mul_le_mul_of_nonneg_right hup_le hyα_pos.le
    _ = C₁ ^ p₁ * (‖y‖ ^ (-p₁ * (Λ + α)) * ‖y‖ ^ α) := by ring
    _ = C₁ ^ p₁ * ‖y‖ ^ (-p₁ * (Λ + α) + α) := by
      rw [← Real.rpow_add hy_pos]

private lemma rpow_mul_norm_rpow_bound_on_annulus_left {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    ∃ M > 0, ∀ y : EuclideanSpace ℝ (Fin n),
      r₁ ≤ ‖y‖ → ‖y‖ ≤ r₂ → (u y) ^ (-p₁) * ‖y‖ ^ α ≤ M := by
  obtain ⟨C₁, hC₁, _, hbd_ne⟩ := h.exists_growth_bounds hn hp₁ hp₂ hΛ
  let M : ℝ := C₁ ^ p₁ * max (r₁ ^ ((1 - p₁) * α)) (r₂ ^ ((1 - p₁) * α))
  have hr₁_pow : 0 < r₁ ^ ((1 - p₁) * α) := Real.rpow_pos_of_pos hr₁ _
  have hM : 0 < M :=
    mul_pos (Real.rpow_pos_of_pos hC₁ p₁) (lt_of_lt_of_le hr₁_pow (le_max_left _ _))
  refine ⟨M, hM, fun y hy₁ hy₂ ↦ ?_⟩
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hr₁ hy₁
  have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hnorm_le : ‖y‖ ^ ((1 - p₁) * α) ≤ max (r₁ ^ ((1 - p₁) * α)) (r₂ ^ ((1 - p₁) * α)) := by
    rcases le_total 0 ((1 - p₁) * α) with hexp | hexp
    · exact (Real.rpow_le_rpow hy_pos.le hy₂ hexp).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hr₁ hy₁ hexp).trans (le_max_left _ _)
  exact (rpow_mul_norm_rpow_le_of_ne_zero hC₁ hp₁ (fun z hz ↦ (hbd_ne z hz).1) hy_ne).trans
    (mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_nonneg hC₁.le p₁))

private lemma setIntegral_ball_norm_sub_rpow_mul_le {n : ℕ} {α p₁ Λ M r : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hn : 1 ≤ n) (hΛ : 0 < Λ) (hr : 0 ≤ r)
    {x : EuclideanSpace ℝ (Fin n)}
    (hint : IntegrableOn (fun y ↦ Λ * ‖x - y‖ ^ (Λ - 1) * ((u y) ^ (-p₁) * ‖y‖ ^ α))
      (Metric.ball x r) volume)
    (hle : ∀ y ∈ Metric.ball x r, (u y) ^ (-p₁) * ‖y‖ ^ α ≤ M) :
    ∫ y in Metric.ball x r, Λ * ‖x - y‖ ^ (Λ - 1) * ((u y) ^ (-p₁) * ‖y‖ ^ α) ≤
      Λ * M * ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        (r ^ ((n : ℝ) + Λ - 1) / ((n : ℝ) + Λ - 1))) := by
  have hfin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < Λ - 1 := by
    rw [finrank_euclideanSpace_fin]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hdom_int : IntegrableOn (fun y ↦ Λ * M * ‖x - y‖ ^ (Λ - 1)) (Metric.ball x r) volume :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hfin x (R := r)).const_mul (Λ * M)
  have hmono := setIntegral_mono_on hint hdom_int measurableSet_ball fun y hy ↦ by
    calc
      Λ * ‖x - y‖ ^ (Λ - 1) * ((u y) ^ (-p₁) * ‖y‖ ^ α)
          ≤ Λ * ‖x - y‖ ^ (Λ - 1) * M :=
        mul_le_mul_of_nonneg_left (hle y hy)
          (mul_nonneg hΛ.le (Real.rpow_nonneg (norm_nonneg _) _))
      _ = Λ * M * ‖x - y‖ ^ (Λ - 1) := by ring
  rw [integral_const_mul, TauCeti.integral_norm_sub_rpow_ball (mu := volume) hfin hr x,
    finrank_euclideanSpace_fin, show (n : ℝ) + (Λ - 1) = (n : ℝ) + Λ - 1 by ring] at hmono
  exact hmono

private lemma rpow_sub_one_le_one_add_rpow {t Λ : ℝ} (ht : 0 ≤ t) (hΛ : 1 ≤ Λ) :
    t ^ (Λ - 1) ≤ 1 + t ^ Λ := by
  rcases le_or_gt t 1 with ht1 | ht1
  · have h1 : t ^ (Λ - 1) ≤ 1 := Real.rpow_le_one ht ht1 (sub_nonneg.mpr hΛ)
    linarith [Real.rpow_nonneg ht Λ]
  · have h1 : t ^ (Λ - 1) ≤ t ^ Λ := Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    linarith

private lemma setIntegral_compl_ball_le_of_le {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hle : ∀ y ∈ Bᶜ, f y ≤ g y) :
    ∫ y in Bᶜ, f y ≤ ∫ y, g y :=
  (setIntegral_mono_on hf.integrableOn hg.integrableOn hB.compl hle).trans
    (setIntegral_le_integral hg (Eventually.of_forall hg_nonneg))

end GradientBoundHelpers

/-! ### Piecewise gradient bounds for `s` and `t` (`\label{le4}`, `\eqref{s}`) -/

section GradientBounds

/-- Gradient bound for $s(x)$ near the origin: on $B_{h_0}(0) \setminus \{0\}$ with
$0 < h_0 < 1/3$, $\|\nabla s(x)\| \le C (1 + \|x\|^{\Lambda - 1})$. -/
theorem IsPositiveSteinWeissSolution.norm_gradient_steinWeissAuxS_le_near {n : ℕ}
    {α β p₁ p₂ Λ h₀ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hαn : α < (n : ℝ) / (p₁ - 1)) (hh₀_pos : 0 < h₀) (hh₀_lt : h₀ < 1 / 3) :
    ∃ C > 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) h₀ \ {0},
      ‖gradient (steinWeissAuxS α β p₁ Λ u v) x‖ ≤ C * (1 + ‖x‖ ^ (Λ - 1)) := by
  have hp₁₀ : 0 < p₁ := zero_lt_one.trans hp₁
  have hp₂₀ : 0 < p₂ := zero_lt_one.trans hp₂
  have hp₁_sub : 0 < p₁ - 1 := sub_pos.mpr hp₁
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hα_mul : α * (p₁ - 1) < n := (lt_div_iff₀ hp₁_sub).mp hαn
  obtain ⟨C₁, hC₁, _, hbd_ne⟩ := h.exists_growth_bounds hn hp₁₀ hp₂₀ hΛ
  let I_u : ℝ := ∫ y, (u y) ^ (-p₁) * ‖y‖ ^ α
  let I_uΛ : ℝ := ∫ y, (1 + ‖y‖ ^ Λ) * (u y) ^ (-p₁) * ‖y‖ ^ α
  have hI_u_nn : 0 ≤ I_u := integral_nonneg fun y ↦
    mul_nonneg (Real.rpow_nonneg (h.nonneg_left y) _) (Real.rpow_nonneg (norm_nonneg y) _)
  have hI_uΛ_nn : 0 ≤ I_uΛ := integral_nonneg fun y ↦
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (h.nonneg_left y) _))
      (Real.rpow_nonneg (norm_nonneg y) _)
  let s_ge : ℝ := Λ - 1 + (1 - p₁) * α
  let I_ball : ℝ := ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖y‖ ^ s_ge
  have hI_ball_nn : 0 ≤ I_ball :=
    setIntegral_nonneg measurableSet_ball fun y _ ↦ Real.rpow_nonneg (norm_nonneg y) _
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  let M_coef : ℝ := C₁ ^ p₁ * max ((1 / 2 : ℝ) ^ ((1 - p₁) * α)) ((3 / 2 : ℝ) ^ ((1 - p₁) * α))
  let C₄ : ℝ := Λ * M_coef * ((n : ℝ) * V₁ *
    ((1 / 2 : ℝ) ^ ((n : ℝ) + Λ - 1) / ((n : ℝ) + Λ - 1)))
  let C_ge : ℝ := max (Λ * 2 ^ (Λ - 1) * I_u)
    (Λ * 2 ^ (Λ - 1) * C₁ ^ p₁ * I_ball + Λ * 2 ^ (Λ - 1) * I_uΛ + h₀)
  let C_lt : ℝ := max (C₄ + Λ * (1 / 2 : ℝ) ^ (Λ - 1) * I_u)
    (Λ * (2 / 3 : ℝ) ^ (Λ - 1) * I_u + 1)
  let C : ℝ := max C_ge C_lt
  have hC_ge : 0 < C_ge := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hC : 0 < C := lt_of_lt_of_le hC_ge (le_max_left _ _)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hx₀ : x ≠ 0 := hx.2
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx₀
  have hx_h₀ : ‖x‖ < h₀ := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
  have hx_third : ‖x‖ < 1 / 3 := hx_h₀.trans hh₀_lt
  have hx_one : ‖x‖ < 1 := hx_third.trans (by norm_num)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨x, 0, hx₀⟩⟩
  let f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ Λ * ‖x - y‖ ^ (Λ - 1) * ((u y) ^ (-p₁) * ‖y‖ ^ α)
  have hf_int : Integrable f volume := integrable_norm_gradient_kernel_left h hn hp₁₀ hp₂₀ hΛ hx₀
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦
    mul_nonneg (mul_nonneg hΛ.le (Real.rpow_nonneg (norm_nonneg _) _))
      (mul_nonneg (Real.rpow_nonneg (h.nonneg_left y) _) (Real.rpow_nonneg (norm_nonneg y) _))
  have hgrad_le : ‖gradient (steinWeissAuxS α β p₁ Λ u v) x‖ ≤ ∫ y, f y :=
    norm_gradient_steinWeissAuxS_le_integral h hn hp₁₀ hp₂₀ hΛ hx₀
  rcases le_or_gt 1 Λ with hΛ₁ | hΛ₁
  · let B₁ := Metric.ball x (2 * ‖x‖)
    let B₀ := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    have hS₁ : ∫ y in B₁, f y ≤ Λ * 2 ^ (Λ - 1) * I_u * ‖x‖ ^ (Λ - 1) := by
      let g₁ : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun y ↦ (Λ * 2 ^ (Λ - 1) * ‖x‖ ^ (Λ - 1)) * ((u y) ^ (-p₁) * ‖y‖ ^ α)
      have hg₁_int : Integrable g₁ volume :=
        (h.integrable_rpow_mul_norm_rpow_left hn hΛ).const_mul _
      have hg₁_nn : ∀ y, 0 ≤ g₁ y := fun y ↦
        mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg (h.nonneg_left y) _) (Real.rpow_nonneg (norm_nonneg y) _))
      have hle₁ : ∀ y ∈ B₁, f y ≤ g₁ y := by
        intro y hy
        have hdy : ‖x - y‖ ≤ 2 * ‖x‖ := by
          simpa [B₁, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using (Metric.mem_ball.mp hy).le
        have hpow : ‖x - y‖ ^ (Λ - 1) ≤ 2 ^ (Λ - 1) * ‖x‖ ^ (Λ - 1) := by
          rw [← Real.mul_rpow zero_le_two hx_pos.le]
          exact Real.rpow_le_rpow (norm_nonneg _) hdy (sub_nonneg.mpr hΛ₁)
        have huy : 0 ≤ (u y) ^ (-p₁) * ‖y‖ ^ α :=
          mul_nonneg (Real.rpow_nonneg (h.nonneg_left y) _) (Real.rpow_nonneg (norm_nonneg y) _)
        calc
          f y ≤ Λ * (2 ^ (Λ - 1) * ‖x‖ ^ (Λ - 1)) * ((u y) ^ (-p₁) * ‖y‖ ^ α) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hΛ.le) huy
          _ = g₁ y := by dsimp only [g₁]; ring
      have hmono := (setIntegral_mono_on hf_int.integrableOn hg₁_int.integrableOn
        measurableSet_ball hle₁).trans
        (setIntegral_le_integral hg₁_int (Eventually.of_forall hg₁_nn))
      rw [integral_const_mul] at hmono
      exact hmono.trans_eq (by dsimp only [I_u]; ring)
    have hS₂ : ∫ y in B₀ \ B₁, f y ≤ Λ * 2 ^ (Λ - 1) * C₁ ^ p₁ * I_ball := by
      have hs_fin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < s_ge := by
        rw [finrank_euclideanSpace_fin]
        dsimp only [s_ge]
        linarith
      have hball_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s_ge) B₀ volume :=
        TauCeti.integrableOn_norm_rpow_ball (mu := volume) hs_fin (R := 1)
      let g₂ : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun y ↦ (Λ * 2 ^ (Λ - 1) * C₁ ^ p₁) * ‖y‖ ^ s_ge
      have hmono : ∫ y in B₀ \ B₁, f y ≤ ∫ y in B₀ \ B₁, g₂ y := by
        refine setIntegral_mono_ae_restrict hf_int.integrableOn
          ((hball_int.mono_set sdiff_subset).const_mul _) ?_
        filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball),
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 0))] with y hy hy₀
        have hy_far : 2 * ‖x‖ ≤ ‖x - y‖ := by
          simpa [B₁, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy.2
        have hx_le_y : ‖x‖ ≤ ‖y‖ := by linarith [norm_sub_le x y]
        have hxy_le : ‖x - y‖ ≤ 2 * ‖y‖ := by linarith [norm_sub_le x y]
        have hpow : ‖x - y‖ ^ (Λ - 1) ≤ 2 ^ (Λ - 1) * ‖y‖ ^ (Λ - 1) := by
          rw [← Real.mul_rpow zero_le_two (norm_nonneg y)]
          exact Real.rpow_le_rpow (norm_nonneg _) hxy_le (sub_nonneg.mpr hΛ₁)
        have hup := rpow_mul_norm_rpow_le_of_ne_zero hC₁ hp₁₀
          (fun z hz ↦ (hbd_ne z hz).1) hy₀
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy₀
        calc
          f y ≤ (Λ * (2 ^ (Λ - 1) * ‖y‖ ^ (Λ - 1))) * (C₁ ^ p₁ * ‖y‖ ^ ((1 - p₁) * α)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow hΛ.le) hup
              (mul_nonneg (Real.rpow_nonneg (h.nonneg_left y) _)
                (Real.rpow_nonneg (norm_nonneg y) _))
              (by positivity)
          _ = (Λ * 2 ^ (Λ - 1) * C₁ ^ p₁) * (‖y‖ ^ (Λ - 1) * ‖y‖ ^ ((1 - p₁) * α)) := by ring
          _ = g₂ y := by
            dsimp only [g₂, s_ge]
            rw [← Real.rpow_add hy_pos]
      have hset : ∫ y in B₀ \ B₁, g₂ y ≤ ∫ y in B₀, g₂ y :=
        setIntegral_mono_set (hball_int.const_mul _)
          (Eventually.of_forall fun y ↦
            mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg y) _))
          sdiff_subset.eventuallySubset
      have hset_rhs : ∫ y in B₀, g₂ y = Λ * 2 ^ (Λ - 1) * C₁ ^ p₁ * I_ball :=
        integral_const_mul _ _
      exact hmono.trans (hset.trans_eq hset_rhs)
    have hS₃ : ∫ y in B₀ᶜ, f y ≤ Λ * 2 ^ (Λ - 1) * I_uΛ := by
      let g₃ : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun y ↦ (Λ * 2 ^ (Λ - 1)) * ((1 + ‖y‖ ^ Λ) * (u y) ^ (-p₁) * ‖y‖ ^ α)
      have hg₃_int : Integrable g₃ volume :=
        (h.integrable_one_add_norm_rpow_left hn hΛ).const_mul _
      have hg₃_nn : ∀ y, 0 ≤ g₃ y := fun y ↦
        mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (h.nonneg_left y) _))
            (Real.rpow_nonneg (norm_nonneg y) _))
      have hle₃ : ∀ y ∈ B₀ᶜ, f y ≤ g₃ y := by
        intro y hy
        have hy1 : 1 ≤ ‖y‖ := by
          simpa [B₀, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy
        have hxy_le : ‖x - y‖ ≤ 2 * ‖y‖ := by linarith [norm_sub_le x y, hx_one]
        have hpow : ‖x - y‖ ^ (Λ - 1) ≤ 2 ^ (Λ - 1) * (1 + ‖y‖ ^ Λ) := by
          have h1 : ‖x - y‖ ^ (Λ - 1) ≤ 2 ^ (Λ - 1) * ‖y‖ ^ (Λ - 1) := by
            rw [← Real.mul_rpow zero_le_two (norm_nonneg y)]
            exact Real.rpow_le_rpow (norm_nonneg _) hxy_le (sub_nonneg.mpr hΛ₁)
          exact h1.trans (mul_le_mul_of_nonneg_left
            (rpow_sub_one_le_one_add_rpow (norm_nonneg y) hΛ₁) (by positivity))
        have huy : 0 ≤ (u y) ^ (-p₁) * ‖y‖ ^ α :=
          mul_nonneg (Real.rpow_nonneg (h.nonneg_left y) _) (Real.rpow_nonneg (norm_nonneg y) _)
        calc
          f y ≤ Λ * (2 ^ (Λ - 1) * (1 + ‖y‖ ^ Λ)) * ((u y) ^ (-p₁) * ‖y‖ ^ α) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hΛ.le) huy
          _ = g₃ y := by dsimp only [g₃]; ring
      have hmono := setIntegral_compl_ball_le_of_le measurableSet_ball hf_int hg₃_int hg₃_nn hle₃
      rw [integral_const_mul] at hmono
      exact hmono
    have hsplit : ∫ y, f y = (∫ y in B₁, f y) + ((∫ y in B₀ \ B₁, f y) + (∫ y in B₀ᶜ, f y)) := by
      have hunion : (B₀ ∩ B₁) ∪ (B₀ \ B₁) = B₀ := inter_union_sdiff B₀ B₁
      have hdisj : Disjoint (B₀ ∩ B₁) (B₀ \ B₁) :=
        disjoint_sdiff_self_right.mono_left inter_subset_right
      have hB₁_sub : B₁ ⊆ B₀ := by
        intro y hy
        rw [Metric.mem_ball, dist_zero_right]
        have hdy : ‖y - x‖ < 2 * ‖x‖ := by simpa [B₁, Metric.mem_ball, dist_eq_norm] using hy
        linarith [norm_sub_norm_le y x, hx_third]
      rw [inter_eq_right.mpr hB₁_sub] at hunion hdisj
      have hB₀ : ∫ y in B₀, f y = (∫ y in B₁, f y) + ∫ y in B₀ \ B₁, f y := by
        rw [← setIntegral_union hdisj (measurableSet_ball.diff measurableSet_ball)
          hf_int.integrableOn hf_int.integrableOn, hunion]
      rw [← integral_add_compl (measurableSet_ball : MeasurableSet B₀) hf_int, hB₀, add_assoc]
    have htot : ∫ y, f y ≤ C_ge * (1 + ‖x‖ ^ (Λ - 1)) := by
      rw [hsplit]
      have h1 : Λ * 2 ^ (Λ - 1) * I_u ≤ C_ge := le_max_left _ _
      have h2 : Λ * 2 ^ (Λ - 1) * C₁ ^ p₁ * I_ball + Λ * 2 ^ (Λ - 1) * I_uΛ ≤ C_ge :=
        (by linarith [hh₀_pos.le] :
          Λ * 2 ^ (Λ - 1) * C₁ ^ p₁ * I_ball + Λ * 2 ^ (Λ - 1) * I_uΛ ≤
            Λ * 2 ^ (Λ - 1) * C₁ ^ p₁ * I_ball + Λ * 2 ^ (Λ - 1) * I_uΛ + h₀).trans
          (le_max_right _ _)
      have hpow_nn : 0 ≤ ‖x‖ ^ (Λ - 1) := Real.rpow_nonneg hx_pos.le _
      calc
        (∫ y in B₁, f y) + ((∫ y in B₀ \ B₁, f y) + (∫ y in B₀ᶜ, f y))
            ≤ Λ * 2 ^ (Λ - 1) * I_u * ‖x‖ ^ (Λ - 1) +
                (Λ * 2 ^ (Λ - 1) * C₁ ^ p₁ * I_ball + Λ * 2 ^ (Λ - 1) * I_uΛ) := by linarith
        _ ≤ C_ge * ‖x‖ ^ (Λ - 1) + C_ge :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hpow_nn) h2
        _ = C_ge * (1 + ‖x‖ ^ (Λ - 1)) := by ring
    exact hgrad_le.trans (htot.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · let B₁ := Metric.ball x (‖x‖ / 2)
    let B₀ := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    have hS₄ : ∫ y in B₁, f y ≤ C₄ * ‖x‖ ^ (Λ - 1) := by
      have hball_bd := setIntegral_ball_norm_sub_rpow_mul_le (u := u) (α := α) (p₁ := p₁)
        (M := M_coef * ‖x‖ ^ ((1 - p₁) * α)) hn hΛ (half_pos hx_pos).le hf_int.integrableOn
        (fun y hy ↦ ?_)
      · have hpow_le : ‖x‖ ^ ((1 - p₁) * α + (n : ℝ) + Λ - 1) ≤ ‖x‖ ^ (Λ - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hx_pos hx_one.le (by linarith)
        have hC₄_nn : 0 ≤ C₄ := by
          have hnΛ : 0 < (n : ℝ) + Λ - 1 := by linarith
          dsimp only [C₄, M_coef]
          positivity
        calc
          ∫ y in B₁, f y
              ≤ Λ * (M_coef * ‖x‖ ^ ((1 - p₁) * α)) *
                  ((n : ℝ) * V₁ * ((‖x‖ / 2) ^ ((n : ℝ) + Λ - 1) / ((n : ℝ) + Λ - 1))) := hball_bd
          _ = C₄ * (‖x‖ ^ ((1 - p₁) * α) * ‖x‖ ^ ((n : ℝ) + Λ - 1)) := by
            have hhalf : (‖x‖ / 2) ^ ((n : ℝ) + Λ - 1) =
                (1 / 2 : ℝ) ^ ((n : ℝ) + Λ - 1) * ‖x‖ ^ ((n : ℝ) + Λ - 1) := by
              rw [div_eq_mul_inv, mul_comm ‖x‖, ← one_div, Real.mul_rpow (by norm_num) hx_pos.le]
            dsimp only [C₄]
            rw [hhalf]; ring
          _ = C₄ * ‖x‖ ^ ((1 - p₁) * α + (n : ℝ) + Λ - 1) := by
            rw [← Real.rpow_add hx_pos]; congr 1; ring
          _ ≤ C₄ * ‖x‖ ^ (Λ - 1) := mul_le_mul_of_nonneg_left hpow_le hC₄_nn
      · have hdy : ‖y - x‖ < ‖x‖ / 2 := by simpa [B₁, Metric.mem_ball, dist_eq_norm] using hy
        have hy_lo : ‖x‖ / 2 ≤ ‖y‖ := by linarith [norm_sub_norm_le x y, norm_sub_rev x y]
        have hy_hi : ‖y‖ ≤ 3 / 2 * ‖x‖ := by linarith [norm_sub_norm_le y x]
        have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (half_pos hx_pos) hy_lo
        have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
        have hnorm_le :
            ‖y‖ ^ ((1 - p₁) * α) ≤
              max ((1 / 2 : ℝ) ^ ((1 - p₁) * α)) ((3 / 2 : ℝ) ^ ((1 - p₁) * α)) *
                ‖x‖ ^ ((1 - p₁) * α) := by
          rcases le_total 0 ((1 - p₁) * α) with hexp | hexp
          · have h1 := Real.rpow_le_rpow hy_pos.le hy_hi hexp
            rw [Real.mul_rpow (by norm_num) hx_pos.le] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_nonneg hx_pos.le _))
          · have h1 := Real.rpow_le_rpow_of_nonpos (half_pos hx_pos) hy_lo hexp
            rw [div_eq_mul_inv, mul_comm ‖x‖, ← one_div,
              Real.mul_rpow (by norm_num) hx_pos.le] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Real.rpow_nonneg hx_pos.le _))
        calc
          (u y) ^ (-p₁) * ‖y‖ ^ α ≤ C₁ ^ p₁ * ‖y‖ ^ ((1 - p₁) * α) :=
            rpow_mul_norm_rpow_le_of_ne_zero hC₁ hp₁₀ (fun z hz ↦ (hbd_ne z hz).1) hy_ne
          _ ≤ M_coef * ‖x‖ ^ ((1 - p₁) * α) := by
            dsimp only [M_coef]
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_nonneg hC₁.le p₁)
    have hS₅ : ∫ y in B₀ \ B₁, f y ≤ Λ * (1 / 2 : ℝ) ^ (Λ - 1) * I_u * ‖x‖ ^ (Λ - 1) := by
      let g₅ : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun y ↦ (Λ * (1 / 2 : ℝ) ^ (Λ - 1) * ‖x‖ ^ (Λ - 1)) * ((u y) ^ (-p₁) * ‖y‖ ^ α)
      have hg₅_int : Integrable g₅ volume :=
        (h.integrable_rpow_mul_norm_rpow_left hn hΛ).const_mul _
      have hg₅_nn : ∀ y, 0 ≤ g₅ y := fun y ↦
        mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg (h.nonneg_left y) _) (Real.rpow_nonneg (norm_nonneg y) _))
      have hle₅ : ∀ y ∈ B₀ \ B₁, f y ≤ g₅ y := by
        intro y hy
        have hdy : ‖x‖ / 2 ≤ ‖x - y‖ := by
          simpa [B₁, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy.2
        have hpow : ‖x - y‖ ^ (Λ - 1) ≤ (1 / 2 : ℝ) ^ (Λ - 1) * ‖x‖ ^ (Λ - 1) := by
          have h1 := Real.rpow_le_rpow_of_nonpos (half_pos hx_pos) hdy (sub_nonpos.mpr hΛ₁.le)
          rw [div_eq_mul_inv, mul_comm ‖x‖, ← one_div, Real.mul_rpow (by norm_num) hx_pos.le] at h1
          exact h1
        have huy : 0 ≤ (u y) ^ (-p₁) * ‖y‖ ^ α :=
          mul_nonneg (Real.rpow_nonneg (h.nonneg_left y) _) (Real.rpow_nonneg (norm_nonneg y) _)
        calc
          f y ≤ Λ * ((1 / 2 : ℝ) ^ (Λ - 1) * ‖x‖ ^ (Λ - 1)) * ((u y) ^ (-p₁) * ‖y‖ ^ α) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hΛ.le) huy
          _ = g₅ y := by dsimp only [g₅]; ring
      have hmono := (setIntegral_mono_on hf_int.integrableOn hg₅_int.integrableOn
        (measurableSet_ball.diff measurableSet_ball) hle₅).trans
        (setIntegral_le_integral hg₅_int (Eventually.of_forall hg₅_nn))
      rw [integral_const_mul] at hmono
      exact hmono.trans_eq (by dsimp only [I_u]; ring)
    have hS₆ : ∫ y in B₀ᶜ, f y ≤ Λ * (2 / 3 : ℝ) ^ (Λ - 1) * I_u := by
      let g₆ : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun y ↦ (Λ * (2 / 3 : ℝ) ^ (Λ - 1)) * ((u y) ^ (-p₁) * ‖y‖ ^ α)
      have hg₆_int : Integrable g₆ volume :=
        (h.integrable_rpow_mul_norm_rpow_left hn hΛ).const_mul _
      have hg₆_nn : ∀ y, 0 ≤ g₆ y := fun y ↦
        mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg (h.nonneg_left y) _) (Real.rpow_nonneg (norm_nonneg y) _))
      have hle₆ : ∀ y ∈ B₀ᶜ, f y ≤ g₆ y := by
        intro y hy
        have hy1 : 1 ≤ ‖y‖ := by
          simpa [B₀, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy
        have hdy : 2 / 3 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le y x, norm_sub_rev x y, hx_third]
        have hpow : ‖x - y‖ ^ (Λ - 1) ≤ (2 / 3 : ℝ) ^ (Λ - 1) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hdy (sub_nonpos.mpr hΛ₁.le)
        have huy : 0 ≤ (u y) ^ (-p₁) * ‖y‖ ^ α :=
          mul_nonneg (Real.rpow_nonneg (h.nonneg_left y) _) (Real.rpow_nonneg (norm_nonneg y) _)
        calc
          f y ≤ Λ * (2 / 3 : ℝ) ^ (Λ - 1) * ((u y) ^ (-p₁) * ‖y‖ ^ α) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hΛ.le) huy
          _ = g₆ y := rfl
      have hmono := setIntegral_compl_ball_le_of_le measurableSet_ball hf_int hg₆_int hg₆_nn hle₆
      rw [integral_const_mul] at hmono
      exact hmono
    have hsplit : ∫ y, f y = (∫ y in B₁, f y) + ((∫ y in B₀ \ B₁, f y) + (∫ y in B₀ᶜ, f y)) := by
      have hunion : (B₀ ∩ B₁) ∪ (B₀ \ B₁) = B₀ := inter_union_sdiff B₀ B₁
      have hdisj : Disjoint (B₀ ∩ B₁) (B₀ \ B₁) :=
        disjoint_sdiff_self_right.mono_left inter_subset_right
      have hB₁_sub : B₁ ⊆ B₀ := by
        intro y hy
        rw [Metric.mem_ball, dist_zero_right]
        have hdy : ‖y - x‖ < ‖x‖ / 2 := by simpa [B₁, Metric.mem_ball, dist_eq_norm] using hy
        linarith [norm_sub_norm_le y x, hx_third]
      rw [inter_eq_right.mpr hB₁_sub] at hunion hdisj
      have hB₀ : ∫ y in B₀, f y = (∫ y in B₁, f y) + ∫ y in B₀ \ B₁, f y := by
        rw [← setIntegral_union hdisj (measurableSet_ball.diff measurableSet_ball)
          hf_int.integrableOn hf_int.integrableOn, hunion]
      rw [← integral_add_compl (measurableSet_ball : MeasurableSet B₀) hf_int, hB₀, add_assoc]
    have htot : ∫ y, f y ≤ C_lt * (1 + ‖x‖ ^ (Λ - 1)) := by
      rw [hsplit]
      have h1 : C₄ + Λ * (1 / 2 : ℝ) ^ (Λ - 1) * I_u ≤ C_lt := le_max_left _ _
      have h2 : Λ * (2 / 3 : ℝ) ^ (Λ - 1) * I_u ≤ C_lt :=
        (by linarith : Λ * (2 / 3 : ℝ) ^ (Λ - 1) * I_u ≤
          Λ * (2 / 3 : ℝ) ^ (Λ - 1) * I_u + 1).trans (le_max_right _ _)
      have hpow_nn : 0 ≤ ‖x‖ ^ (Λ - 1) := Real.rpow_nonneg hx_pos.le _
      calc
        (∫ y in B₁, f y) + ((∫ y in B₀ \ B₁, f y) + (∫ y in B₀ᶜ, f y))
            ≤ (C₄ + Λ * (1 / 2 : ℝ) ^ (Λ - 1) * I_u) * ‖x‖ ^ (Λ - 1) +
                Λ * (2 / 3 : ℝ) ^ (Λ - 1) * I_u := by linarith
        _ ≤ C_lt * ‖x‖ ^ (Λ - 1) + C_lt :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hpow_nn) h2
        _ = C_lt * (1 + ‖x‖ ^ (Λ - 1)) := by ring
    exact hgrad_le.trans
      (htot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- Gradient bound for $s(x)$ on an intermediate annulus: for $0 < h_0 < R_0$,
$\|\nabla s(x)\| \le C$ on $B_{R_0}(0) \setminus B_{h_0}(0)$. -/
theorem IsPositiveSteinWeissSolution.norm_gradient_steinWeissAuxS_le_mid {n : ℕ}
    {α β p₁ p₂ Λ h₀ R₀ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hh₀_pos : 0 < h₀) (hh₀_R₀ : h₀ < R₀) :
    ∃ C > 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀ \
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) h₀,
      ‖gradient (steinWeissAuxS α β p₁ Λ u v) x‖ ≤ C := by
  have hp₁₀ : 0 < p₁ := zero_lt_one.trans hp₁
  have hp₂₀ : 0 < p₂ := zero_lt_one.trans hp₂
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR₀_pos : 0 < R₀ := hh₀_pos.trans hh₀_R₀
  obtain ⟨M, hM, hM_ann⟩ :=
    rpow_mul_norm_rpow_bound_on_annulus_left h hn hp₁₀ hp₂₀ hΛ (half_pos hh₀_pos)
      (r₂ := R₀ + h₀ / 2)
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  let I_uΛ : ℝ := ∫ y, (1 + ‖y‖ ^ Λ) * (u y) ^ (-p₁) * ‖y‖ ^ α
  have hI_uΛ_nn : 0 ≤ I_uΛ := integral_nonneg fun y ↦
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (h.nonneg_left y) _))
      (Real.rpow_nonneg (norm_nonneg y) _)
  let C_in : ℝ := Λ * M * ((n : ℝ) * V₁ *
    ((h₀ / 2) ^ ((n : ℝ) + Λ - 1) / ((n : ℝ) + Λ - 1)))
  let C_out : ℝ := Λ * max ((h₀ / 2) ^ (Λ - 1)) ((max R₀ 1) ^ (Λ - 1) * 2 ^ Λ)
  let C : ℝ := C_in + C_out * I_uΛ + 1
  have hC_in_nn : 0 ≤ C_in := by
    have hnΛ : 0 < (n : ℝ) + Λ - 1 := by linarith
    dsimp only [C_in]
    positivity
  have hC_out_nn : 0 ≤ C_out := mul_nonneg hΛ.le (le_trans (by positivity) (le_max_left _ _))
  have hC : 0 < C := by dsimp only [C]; linarith [mul_nonneg hC_out_nn hI_uΛ_nn]
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hx_h₀ : h₀ ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx.2
  have hx_R₀ : ‖x‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
  have hx₀ : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hh₀_pos hx_h₀)
  let f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ Λ * ‖x - y‖ ^ (Λ - 1) * ((u y) ^ (-p₁) * ‖y‖ ^ α)
  have hf_int : Integrable f volume := integrable_norm_gradient_kernel_left h hn hp₁₀ hp₂₀ hΛ hx₀
  have hgrad_le : ‖gradient (steinWeissAuxS α β p₁ Λ u v) x‖ ≤ ∫ y, f y :=
    norm_gradient_steinWeissAuxS_le_integral h hn hp₁₀ hp₂₀ hΛ hx₀
  let B := Metric.ball x (h₀ / 2)
  have h_in : ∫ y in B, f y ≤ C_in :=
    setIntegral_ball_norm_sub_rpow_mul_le hn hΛ (half_pos hh₀_pos).le hf_int.integrableOn
      fun y hy ↦ by
        have hdy : ‖y - x‖ < h₀ / 2 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hy
        exact hM_ann y (by linarith [norm_sub_norm_le x y, norm_sub_rev x y])
          (by linarith [norm_sub_norm_le y x])
  have h_out : ∫ y in Bᶜ, f y ≤ C_out * I_uΛ := by
    let g : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ C_out * ((1 + ‖y‖ ^ Λ) * (u y) ^ (-p₁) * ‖y‖ ^ α)
    have hg_int : Integrable g volume := (h.integrable_one_add_norm_rpow_left hn hΛ).const_mul _
    have hg_nn : ∀ y, 0 ≤ g y := fun y ↦
      mul_nonneg hC_out_nn
        (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (h.nonneg_left y) _))
          (Real.rpow_nonneg (norm_nonneg y) _))
    have hle : ∀ y ∈ Bᶜ, f y ≤ g y := by
      intro y hy
      have hdy : h₀ / 2 ≤ ‖x - y‖ := by
        simpa [B, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
      have huy : 0 ≤ (u y) ^ (-p₁) * ‖y‖ ^ α :=
        mul_nonneg (Real.rpow_nonneg (h.nonneg_left y) _) (Real.rpow_nonneg (norm_nonneg y) _)
      have hpow : Λ * ‖x - y‖ ^ (Λ - 1) ≤ C_out * (1 + ‖y‖ ^ Λ) := by
        rcases le_or_gt Λ 1 with hΛ₁ | hΛ₁
        · have h1 : ‖x - y‖ ^ (Λ - 1) ≤ (h₀ / 2) ^ (Λ - 1) :=
            Real.rpow_le_rpow_of_nonpos (half_pos hh₀_pos) hdy (sub_nonpos.mpr hΛ₁)
          have h1y : 1 ≤ 1 + ‖y‖ ^ Λ := le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg y) Λ)
          calc
            Λ * ‖x - y‖ ^ (Λ - 1) ≤ Λ * (h₀ / 2) ^ (Λ - 1) :=
              mul_le_mul_of_nonneg_left h1 hΛ.le
            _ ≤ C_out * 1 := by
              dsimp only [C_out]
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) hΛ.le
            _ ≤ C_out * (1 + ‖y‖ ^ Λ) := mul_le_mul_of_nonneg_left h1y hC_out_nn
        · have hsub : 0 < Λ - 1 := sub_pos.mpr hΛ₁
          have hxy_le : ‖x - y‖ ≤ max R₀ 1 * (1 + ‖y‖) := by
            have hR1 : 1 ≤ max R₀ 1 := le_max_right _ _
            have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
            nlinarith [norm_nonneg y, le_max_left R₀ 1, hR₀_pos]
          have h1 : ‖x - y‖ ^ (Λ - 1) ≤ (max R₀ 1) ^ (Λ - 1) * (1 + ‖y‖) ^ (Λ - 1) := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            exact Real.rpow_le_rpow (norm_nonneg _) hxy_le hsub.le
          have h2 : (1 + ‖y‖) ^ (Λ - 1) ≤ 2 ^ Λ * (1 + ‖y‖ ^ Λ) := by
            have hadd := add_rpow_le zero_le_one (norm_nonneg y) hsub
            rw [Real.one_rpow] at hadd
            have hy_le : 1 + ‖y‖ ^ (Λ - 1) ≤ 2 * (1 + ‖y‖ ^ Λ) := by
              linarith [rpow_sub_one_le_one_add_rpow (norm_nonneg y) hΛ₁.le,
                Real.rpow_nonneg (norm_nonneg y) Λ]
            have h2pow : (2 : ℝ) ^ (Λ - 1) * 2 = 2 ^ Λ := by
              calc
                (2 : ℝ) ^ (Λ - 1) * 2 = (2 : ℝ) ^ (Λ - 1) * (2 : ℝ) ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
                _ = (2 : ℝ) ^ ((Λ - 1) + 1) := (Real.rpow_add two_pos _ _).symm
                _ = 2 ^ Λ := by ring
            calc
              (1 + ‖y‖) ^ (Λ - 1) ≤ 2 ^ (Λ - 1) * (1 + ‖y‖ ^ (Λ - 1)) := hadd
              _ ≤ 2 ^ (Λ - 1) * (2 * (1 + ‖y‖ ^ Λ)) :=
                mul_le_mul_of_nonneg_left hy_le (by positivity)
              _ = 2 ^ Λ * (1 + ‖y‖ ^ Λ) := by rw [← mul_assoc, h2pow]
          calc
            Λ * ‖x - y‖ ^ (Λ - 1)
                ≤ Λ * ((max R₀ 1) ^ (Λ - 1) * (2 ^ Λ * (1 + ‖y‖ ^ Λ))) :=
              mul_le_mul_of_nonneg_left
                (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hΛ.le
            _ = (Λ * ((max R₀ 1) ^ (Λ - 1) * 2 ^ Λ)) * (1 + ‖y‖ ^ Λ) := by ring
            _ ≤ C_out * (1 + ‖y‖ ^ Λ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hΛ.le) (by positivity)
      calc
        f y ≤ (C_out * (1 + ‖y‖ ^ Λ)) * ((u y) ^ (-p₁) * ‖y‖ ^ α) :=
          mul_le_mul_of_nonneg_right hpow huy
        _ = g y := by dsimp only [g]; ring
    have hmono := setIntegral_compl_ball_le_of_le measurableSet_ball hf_int hg_int hg_nn hle
    rw [integral_const_mul] at hmono
    exact hmono
  have hsplit : ∫ y, f y = (∫ y in B, f y) + ∫ y in Bᶜ, f y :=
    (integral_add_compl measurableSet_ball hf_int).symm
  rw [hsplit] at hgrad_le
  dsimp only [C]
  linarith

/-- Gradient bound for $s(x)$ at infinity: for $R_0 > 2$,
$\|\nabla s(x)\| \le C \|x\|^{\Lambda - 1}$ on $\mathbb{R}^n \setminus B_{R_0}(0)$. -/
theorem IsPositiveSteinWeissSolution.norm_gradient_steinWeissAuxS_le_far {n : ℕ}
    {α β p₁ p₂ Λ R₀ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hβn : β < (n : ℝ) / (p₂ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n)
    (hR₀ : 2 < R₀) :
    ∃ C > 0, ∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ,
      ‖gradient (steinWeissAuxS α β p₁ Λ u v) x‖ ≤ C * ‖x‖ ^ (Λ - 1) := by
  have hp₁₀ : 0 < p₁ := zero_lt_one.trans hp₁
  have hp₂₀ : 0 < p₂ := zero_lt_one.trans hp₂
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdim : (n : ℝ) < (p₁ - 1) * (Λ + α) :=
    steinWeiss_exponent_lt_left hn (lt_min hp₁ hp₂) hβn hcrit
  obtain ⟨C₁, hC₁, _, hbd_ne⟩ := h.exists_growth_bounds hn hp₁₀ hp₂₀ hΛ
  let I_u : ℝ := ∫ y, (u y) ^ (-p₁) * ‖y‖ ^ α
  let I_uΛ : ℝ := ∫ y, (1 + ‖y‖ ^ Λ) * (u y) ^ (-p₁) * ‖y‖ ^ α
  have hI_u_nn : 0 ≤ I_u := integral_nonneg fun y ↦
    mul_nonneg (Real.rpow_nonneg (h.nonneg_left y) _) (Real.rpow_nonneg (norm_nonneg y) _)
  have hI_uΛ_nn : 0 ≤ I_uΛ := integral_nonneg fun y ↦
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (h.nonneg_left y) _))
      (Real.rpow_nonneg (norm_nonneg y) _)
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  let q_exp : ℝ := -p₁ * (Λ + α) + α
  let C_ball : ℝ := Λ * (C₁ ^ p₁ * (1 / 2 : ℝ) ^ q_exp) *
    ((n : ℝ) * V₁ * ((1 / 2 : ℝ) ^ ((n : ℝ) + Λ - 1) / ((n : ℝ) + Λ - 1)))
  let C_ge : ℝ := Λ * 2 ^ Λ * I_uΛ + 1
  let C_lt : ℝ := C_ball + Λ * (1 / 2 : ℝ) ^ (Λ - 1) * I_u + 1
  let C : ℝ := max C_ge C_lt
  have hC_ge : 0 < C_ge := by dsimp only [C_ge]; positivity
  have hC : 0 < C := lt_of_lt_of_le hC_ge (le_max_left _ _)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hxR₀ : R₀ ≤ ‖x‖ := by
    simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hx
  have hx_two : 2 < ‖x‖ := lt_of_lt_of_le hR₀ hxR₀
  have hx_one : 1 ≤ ‖x‖ := by linarith
  have hx_pos : 0 < ‖x‖ := by linarith
  have hx₀ : x ≠ 0 := norm_pos_iff.mp hx_pos
  let f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ Λ * ‖x - y‖ ^ (Λ - 1) * ((u y) ^ (-p₁) * ‖y‖ ^ α)
  have hf_int : Integrable f volume := integrable_norm_gradient_kernel_left h hn hp₁₀ hp₂₀ hΛ hx₀
  have hgrad_le : ‖gradient (steinWeissAuxS α β p₁ Λ u v) x‖ ≤ ∫ y, f y :=
    norm_gradient_steinWeissAuxS_le_integral h hn hp₁₀ hp₂₀ hΛ hx₀
  rcases le_or_gt 1 Λ with hΛ₁ | hΛ₁
  · let g : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ (Λ * 2 ^ Λ * ‖x‖ ^ (Λ - 1)) * ((1 + ‖y‖ ^ Λ) * (u y) ^ (-p₁) * ‖y‖ ^ α)
    have hg_int : Integrable g volume := (h.integrable_one_add_norm_rpow_left hn hΛ).const_mul _
    have hmono : ∫ y, f y ≤ ∫ y, g y := by
      refine integral_mono hf_int hg_int fun y ↦ ?_
      have huy : 0 ≤ (u y) ^ (-p₁) * ‖y‖ ^ α :=
        mul_nonneg (Real.rpow_nonneg (h.nonneg_left y) _) (Real.rpow_nonneg (norm_nonneg y) _)
      have hxy_le : ‖x - y‖ ≤ ‖x‖ * (1 + ‖y‖) := by
        have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        nlinarith [norm_nonneg y]
      have hpow1 : ‖x - y‖ ^ (Λ - 1) ≤ ‖x‖ ^ (Λ - 1) * (1 + ‖y‖) ^ (Λ - 1) := by
        rw [← Real.mul_rpow hx_pos.le (by positivity)]
        exact Real.rpow_le_rpow (norm_nonneg _) hxy_le (sub_nonneg.mpr hΛ₁)
      have hpow2 : (1 + ‖y‖) ^ (Λ - 1) ≤ 2 ^ Λ * (1 + ‖y‖ ^ Λ) := by
        rcases hΛ₁.eq_or_lt with rfl | hΛ_gt
        · rw [sub_self, Real.rpow_zero, Real.rpow_one]
          have h2 : (1 : ℝ) ≤ 2 := by norm_num
          linarith [Real.rpow_nonneg (norm_nonneg y) 1]
        · have hsub : 0 < Λ - 1 := sub_pos.mpr hΛ_gt
          have hadd := add_rpow_le zero_le_one (norm_nonneg y) hsub
          rw [Real.one_rpow] at hadd
          have hy_le : 1 + ‖y‖ ^ (Λ - 1) ≤ 2 * (1 + ‖y‖ ^ Λ) := by
            linarith [rpow_sub_one_le_one_add_rpow (norm_nonneg y) hΛ₁,
              Real.rpow_nonneg (norm_nonneg y) Λ]
          have h2pow : (2 : ℝ) ^ (Λ - 1) * 2 = 2 ^ Λ := by
            calc
              (2 : ℝ) ^ (Λ - 1) * 2 = (2 : ℝ) ^ (Λ - 1) * (2 : ℝ) ^ (1 : ℝ) := by
                rw [Real.rpow_one]
              _ = (2 : ℝ) ^ ((Λ - 1) + 1) := (Real.rpow_add two_pos _ _).symm
              _ = 2 ^ Λ := by ring
          calc
            (1 + ‖y‖) ^ (Λ - 1) ≤ 2 ^ (Λ - 1) * (1 + ‖y‖ ^ (Λ - 1)) := hadd
            _ ≤ 2 ^ (Λ - 1) * (2 * (1 + ‖y‖ ^ Λ)) :=
              mul_le_mul_of_nonneg_left hy_le (by positivity)
            _ = 2 ^ Λ * (1 + ‖y‖ ^ Λ) := by rw [← mul_assoc, h2pow]
      calc
        f y ≤ Λ * (‖x‖ ^ (Λ - 1) * (2 ^ Λ * (1 + ‖y‖ ^ Λ))) * ((u y) ^ (-p₁) * ‖y‖ ^ α) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (hpow1.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity))) hΛ.le) huy
        _ = g y := by dsimp only [g]; ring
    rw [integral_const_mul] at hmono
    have hge_le : Λ * 2 ^ Λ * I_uΛ ≤ C_ge := by dsimp only [C_ge]; linarith
    have hpow_nn : 0 ≤ ‖x‖ ^ (Λ - 1) := Real.rpow_nonneg hx_pos.le _
    calc
      ‖gradient (steinWeissAuxS α β p₁ Λ u v) x‖
          ≤ Λ * 2 ^ Λ * ‖x‖ ^ (Λ - 1) * I_uΛ := hgrad_le.trans hmono
      _ = (Λ * 2 ^ Λ * I_uΛ) * ‖x‖ ^ (Λ - 1) := by ring
      _ ≤ C_ge * ‖x‖ ^ (Λ - 1) := mul_le_mul_of_nonneg_right hge_le hpow_nn
      _ ≤ C * ‖x‖ ^ (Λ - 1) := mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nn
  · let B := Metric.ball x (‖x‖ / 2)
    have hq_neg : q_exp < 0 := by
      dsimp only [q_exp]
      have heq : -p₁ * (Λ + α) + α = -((p₁ - 1) * (Λ + α) + Λ) := by ring
      rw [heq]
      linarith
    have h_in : ∫ y in B, f y ≤ C_ball * ‖x‖ ^ (Λ - 1) := by
      have hball_bd := setIntegral_ball_norm_sub_rpow_mul_le (u := u) (α := α) (p₁ := p₁)
        (M := C₁ ^ p₁ * (1 / 2 : ℝ) ^ q_exp * ‖x‖ ^ q_exp) hn hΛ (half_pos hx_pos).le
        hf_int.integrableOn (fun y hy ↦ ?_)
      · have hexp_le : q_exp + (n : ℝ) + Λ - 1 ≤ Λ - 1 := by
          dsimp only [q_exp]
          linarith [show -p₁ * (Λ + α) + α + (n : ℝ) = (n : ℝ) - (p₁ - 1) * (Λ + α) - Λ by ring]
        have hpow_le : ‖x‖ ^ (q_exp + (n : ℝ) + Λ - 1) ≤ ‖x‖ ^ (Λ - 1) :=
          Real.rpow_le_rpow_of_exponent_le hx_one hexp_le
        have hC_ball_nn : 0 ≤ C_ball := by
          have hnΛ : 0 < (n : ℝ) + Λ - 1 := by linarith
          dsimp only [C_ball]
          positivity
        calc
          ∫ y in B, f y
              ≤ Λ * (C₁ ^ p₁ * (1 / 2 : ℝ) ^ q_exp * ‖x‖ ^ q_exp) *
                  ((n : ℝ) * V₁ * ((‖x‖ / 2) ^ ((n : ℝ) + Λ - 1) / ((n : ℝ) + Λ - 1))) := hball_bd
          _ = C_ball * (‖x‖ ^ q_exp * ‖x‖ ^ ((n : ℝ) + Λ - 1)) := by
            have hhalf : (‖x‖ / 2) ^ ((n : ℝ) + Λ - 1) =
                (1 / 2 : ℝ) ^ ((n : ℝ) + Λ - 1) * ‖x‖ ^ ((n : ℝ) + Λ - 1) := by
              rw [div_eq_mul_inv, mul_comm ‖x‖, ← one_div, Real.mul_rpow (by norm_num) hx_pos.le]
            dsimp only [C_ball]
            rw [hhalf]; ring
          _ = C_ball * ‖x‖ ^ (q_exp + (n : ℝ) + Λ - 1) := by
            rw [← Real.rpow_add hx_pos]; congr 1; ring
          _ ≤ C_ball * ‖x‖ ^ (Λ - 1) := mul_le_mul_of_nonneg_left hpow_le hC_ball_nn
      · have hdy : ‖y - x‖ < ‖x‖ / 2 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hy
        have hy_lo : ‖x‖ / 2 ≤ ‖y‖ := by linarith [norm_sub_norm_le x y, norm_sub_rev x y]
        have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (half_pos hx_pos) hy_lo
        have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
        have hnorm_le : ‖y‖ ^ q_exp ≤ (1 / 2 : ℝ) ^ q_exp * ‖x‖ ^ q_exp := by
          have h1 := Real.rpow_le_rpow_of_nonpos (half_pos hx_pos) hy_lo hq_neg.le
          rw [div_eq_mul_inv, mul_comm ‖x‖, ← one_div, Real.mul_rpow (by norm_num) hx_pos.le] at h1
          exact h1
        calc
          (u y) ^ (-p₁) * ‖y‖ ^ α ≤ C₁ ^ p₁ * ‖y‖ ^ q_exp :=
            rpow_mul_norm_rpow_le_far_of_ne_zero hC₁ hp₁₀ (fun z hz ↦ (hbd_ne z hz).1) hy_ne
          _ ≤ C₁ ^ p₁ * (1 / 2 : ℝ) ^ q_exp * ‖x‖ ^ q_exp := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_nonneg hC₁.le p₁)
    have h_out : ∫ y in Bᶜ, f y ≤ Λ * (1 / 2 : ℝ) ^ (Λ - 1) * I_u * ‖x‖ ^ (Λ - 1) := by
      let g : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun y ↦ (Λ * (1 / 2 : ℝ) ^ (Λ - 1) * ‖x‖ ^ (Λ - 1)) * ((u y) ^ (-p₁) * ‖y‖ ^ α)
      have hg_int : Integrable g volume := (h.integrable_rpow_mul_norm_rpow_left hn hΛ).const_mul _
      have hg_nn : ∀ y, 0 ≤ g y := fun y ↦
        mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg (h.nonneg_left y) _) (Real.rpow_nonneg (norm_nonneg y) _))
      have hle : ∀ y ∈ Bᶜ, f y ≤ g y := by
        intro y hy
        have hdy : ‖x‖ / 2 ≤ ‖x - y‖ := by
          simpa [B, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
        have hpow : ‖x - y‖ ^ (Λ - 1) ≤ (1 / 2 : ℝ) ^ (Λ - 1) * ‖x‖ ^ (Λ - 1) := by
          have h1 := Real.rpow_le_rpow_of_nonpos (half_pos hx_pos) hdy (sub_nonpos.mpr hΛ₁.le)
          rw [div_eq_mul_inv, mul_comm ‖x‖, ← one_div, Real.mul_rpow (by norm_num) hx_pos.le] at h1
          exact h1
        have huy : 0 ≤ (u y) ^ (-p₁) * ‖y‖ ^ α :=
          mul_nonneg (Real.rpow_nonneg (h.nonneg_left y) _) (Real.rpow_nonneg (norm_nonneg y) _)
        calc
          f y ≤ Λ * ((1 / 2 : ℝ) ^ (Λ - 1) * ‖x‖ ^ (Λ - 1)) * ((u y) ^ (-p₁) * ‖y‖ ^ α) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hΛ.le) huy
          _ = g y := by dsimp only [g]; ring
      have hmono := setIntegral_compl_ball_le_of_le measurableSet_ball hf_int hg_int hg_nn hle
      rw [integral_const_mul] at hmono
      exact hmono.trans_eq (by dsimp only [I_u]; ring)
    rw [← integral_add_compl measurableSet_ball hf_int] at hgrad_le
    have hlt_le : C_ball + Λ * (1 / 2 : ℝ) ^ (Λ - 1) * I_u ≤ C_lt := by
      dsimp only [C_lt]; linarith
    have hpow_nn : 0 ≤ ‖x‖ ^ (Λ - 1) := Real.rpow_nonneg hx_pos.le _
    calc
      ‖gradient (steinWeissAuxS α β p₁ Λ u v) x‖
          ≤ C_ball * ‖x‖ ^ (Λ - 1) + Λ * (1 / 2 : ℝ) ^ (Λ - 1) * I_u * ‖x‖ ^ (Λ - 1) := by
        linarith
      _ = (C_ball + Λ * (1 / 2 : ℝ) ^ (Λ - 1) * I_u) * ‖x‖ ^ (Λ - 1) := by ring
      _ ≤ C_lt * ‖x‖ ^ (Λ - 1) := mul_le_mul_of_nonneg_right hlt_le hpow_nn
      _ ≤ C * ‖x‖ ^ (Λ - 1) := mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nn

/-- Symmetric gradient bound for $t(x)$ near the origin: on $B_{h_0}(0) \setminus \{0\}$ with
$0 < h_0 < 1/3$, $\|\nabla t(x)\| \le C (1 + \|x\|^{\Lambda - 1})$. -/
theorem IsPositiveSteinWeissSolution.norm_gradient_steinWeissAuxT_le_near {n : ℕ}
    {α β p₁ p₂ Λ h₀ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hβn : β < (n : ℝ) / (p₂ - 1)) (hh₀_pos : 0 < h₀) (hh₀_lt : h₀ < 1 / 3) :
    ∃ C > 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) h₀ \ {0},
      ‖gradient (steinWeissAuxT α β p₂ Λ u v) x‖ ≤ C * (1 + ‖x‖ ^ (Λ - 1)) := by
  simpa only [steinWeissAuxS_eq_steinWeissAuxT] using
    h.symm.norm_gradient_steinWeissAuxS_le_near hn hΛ hp₂ hp₁ hβn hh₀_pos hh₀_lt

/-- Symmetric gradient bound for $t(x)$ on an intermediate annulus: for $0 < h_0 < R_0$,
$\|\nabla t(x)\| \le C$ on $B_{R_0}(0) \setminus B_{h_0}(0)$. -/
theorem IsPositiveSteinWeissSolution.norm_gradient_steinWeissAuxT_le_mid {n : ℕ}
    {α β p₁ p₂ Λ h₀ R₀ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hh₀_pos : 0 < h₀) (hh₀_R₀ : h₀ < R₀) :
    ∃ C > 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀ \
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) h₀,
      ‖gradient (steinWeissAuxT α β p₂ Λ u v) x‖ ≤ C := by
  simpa only [steinWeissAuxS_eq_steinWeissAuxT] using
    h.symm.norm_gradient_steinWeissAuxS_le_mid hn hΛ hp₂ hp₁ hh₀_pos hh₀_R₀

/-- Symmetric gradient bound for $t(x)$ at infinity: for $R_0 > 2$,
$\|\nabla t(x)\| \le C \|x\|^{\Lambda - 1}$ on $\mathbb{R}^n \setminus B_{R_0}(0)$. -/
theorem IsPositiveSteinWeissSolution.norm_gradient_steinWeissAuxT_le_far {n : ℕ}
    {α β p₁ p₂ Λ R₀ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hαn : α < (n : ℝ) / (p₁ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n)
    (hR₀ : 2 < R₀) :
    ∃ C > 0, ∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ,
      ‖gradient (steinWeissAuxT α β p₂ Λ u v) x‖ ≤ C * ‖x‖ ^ (Λ - 1) := by
  have hcrit' : 1 / (p₂ - 1) + 1 / (p₁ - 1) ≤ (β + α + Λ) / n := by
    linarith [show (β + α + Λ) / n = (α + β + Λ) / n by ring]
  simpa only [steinWeissAuxS_eq_steinWeissAuxT] using
    h.symm.norm_gradient_steinWeissAuxS_le_far hn hΛ hp₂ hp₁ hαn hcrit' hR₀

/-- Bundled Lemma 2.3 (`\label{le4}`, `\eqref{s}`): for $0 < h_0 < 1/3$ and $R_0 > 2$, there exists
$C > 0$ controlling both $\|\nabla t(x)\|$ and $\|\nabla s(x)\|$ near the origin, on the
intermediate annulus, and at infinity. -/
theorem IsPositiveSteinWeissSolution.exists_gradient_bounds {n : ℕ}
    {α β p₁ p₂ Λ h₀ R₀ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hαn : α < (n : ℝ) / (p₁ - 1)) (hβn : β < (n : ℝ) / (p₂ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n)
    (hh₀_pos : 0 < h₀) (hh₀_lt : h₀ < 1 / 3) (hR₀ : 2 < R₀) :
    ∃ C > 0,
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) h₀ \ {0},
        ‖gradient (steinWeissAuxT α β p₂ Λ u v) x‖ ≤ C * (1 + ‖x‖ ^ (Λ - 1)) ∧
          ‖gradient (steinWeissAuxS α β p₁ Λ u v) x‖ ≤ C * (1 + ‖x‖ ^ (Λ - 1))) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀ \
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) h₀,
        ‖gradient (steinWeissAuxT α β p₂ Λ u v) x‖ ≤ C ∧
          ‖gradient (steinWeissAuxS α β p₁ Λ u v) x‖ ≤ C) ∧
      (∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ,
        ‖gradient (steinWeissAuxT α β p₂ Λ u v) x‖ ≤ C * ‖x‖ ^ (Λ - 1) ∧
          ‖gradient (steinWeissAuxS α β p₁ Λ u v) x‖ ≤ C * ‖x‖ ^ (Λ - 1)) := by
  have hh₀_R₀ : h₀ < R₀ := by linarith
  obtain ⟨C₁, hC₁, hT_near⟩ :=
    h.norm_gradient_steinWeissAuxT_le_near hn hΛ hp₁ hp₂ hβn hh₀_pos hh₀_lt
  obtain ⟨C₂, hC₂, hS_near⟩ :=
    h.norm_gradient_steinWeissAuxS_le_near hn hΛ hp₁ hp₂ hαn hh₀_pos hh₀_lt
  obtain ⟨C₃, hC₃, hT_mid⟩ :=
    h.norm_gradient_steinWeissAuxT_le_mid hn hΛ hp₁ hp₂ hh₀_pos hh₀_R₀
  obtain ⟨C₄, hC₄, hS_mid⟩ :=
    h.norm_gradient_steinWeissAuxS_le_mid hn hΛ hp₁ hp₂ hh₀_pos hh₀_R₀
  obtain ⟨C₅, hC₅, hT_far⟩ :=
    h.norm_gradient_steinWeissAuxT_le_far hn hΛ hp₁ hp₂ hαn hcrit hR₀
  obtain ⟨C₆, hC₆, hS_far⟩ :=
    h.norm_gradient_steinWeissAuxS_le_far hn hΛ hp₁ hp₂ hβn hcrit hR₀
  let C : ℝ := max (max C₁ C₂) (max (max C₃ C₄) (max C₅ C₆))
  have hC : 0 < C := lt_of_lt_of_le (lt_of_lt_of_le hC₁ (le_max_left _ _)) (le_max_left _ _)
  have hC₁_le : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂_le : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC₃_le : C₃ ≤ C := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hC₄_le : C₄ ≤ C := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hC₅_le : C₅ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC₆_le : C₆ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C, hC, fun x hx ↦ ⟨?_, ?_⟩, fun x hx ↦ ⟨?_, ?_⟩, fun x hx ↦ ⟨?_, ?_⟩⟩
  · exact (hT_near x hx).trans (mul_le_mul_of_nonneg_right hC₁_le (by positivity))
  · exact (hS_near x hx).trans (mul_le_mul_of_nonneg_right hC₂_le (by positivity))
  · exact (hT_mid x hx).trans hC₃_le
  · exact (hS_mid x hx).trans hC₄_le
  · exact (hT_far x hx).trans (mul_le_mul_of_nonneg_right hC₅_le (by positivity))
  · exact (hS_far x hx).trans (mul_le_mul_of_nonneg_right hC₆_le (by positivity))

/-- Regularized Lemma 2.3 (`\label{le4}`, `\eqref{s}`) for an almost-everywhere positive
Stein–Weiss solution pair: produces an a.e.-equal pointwise positive solution pair $(u', v')$
whose deweighted auxiliary potentials satisfy the piecewise gradient bounds near the origin, on
intermediate annuli, and at infinity. -/
theorem IsAEPositiveSteinWeissSolution.exists_gradient_bounds {n : ℕ}
    {α β p₁ p₂ Λ h₀ R₀ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hα₀ : 0 ≤ α) (hαn : α < (n : ℝ) / (p₁ - 1))
    (hβ₀ : 0 ≤ β) (hβn : β < (n : ℝ) / (p₂ - 1))
    (hcrit : 1 / (p₁ - 1) + 1 / (p₂ - 1) ≤ (α + β + Λ) / n)
    (hh₀_pos : 0 < h₀) (hh₀_lt : h₀ < 1 / 3) (hR₀ : 2 < R₀) :
    ∃ u' v', u' =ᵐ[volume] u ∧ v' =ᵐ[volume] v ∧
      IsPositiveSteinWeissSolution α β p₁ p₂ Λ u' v' ∧
      ∃ C > 0,
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) h₀ \ {0},
          ‖gradient (steinWeissAuxT α β p₂ Λ u' v') x‖ ≤ C * (1 + ‖x‖ ^ (Λ - 1)) ∧
            ‖gradient (steinWeissAuxS α β p₁ Λ u' v') x‖ ≤ C * (1 + ‖x‖ ^ (Λ - 1))) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀ \
            Metric.ball (0 : EuclideanSpace ℝ (Fin n)) h₀,
          ‖gradient (steinWeissAuxT α β p₂ Λ u' v') x‖ ≤ C ∧
            ‖gradient (steinWeissAuxS α β p₁ Λ u' v') x‖ ≤ C) ∧
        (∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ,
          ‖gradient (steinWeissAuxT α β p₂ Λ u' v') x‖ ≤ C * ‖x‖ ^ (Λ - 1) ∧
            ‖gradient (steinWeissAuxS α β p₁ Λ u' v') x‖ ≤ C * ‖x‖ ^ (Λ - 1)) := by
  obtain ⟨u', v', hu', hv', h'⟩ := h.exists_isPositiveSteinWeissSolution
    hn hα₀ hβ₀ (zero_lt_one.trans hp₁) (zero_lt_one.trans hp₂) hΛ
  exact ⟨u', v', hu', hv', h',
    h'.exists_gradient_bounds hn hΛ hp₁ hp₂ hαn hβn hcrit hh₀_pos hh₀_lt hR₀⟩

end GradientBounds

end Papers.arxiv_2607_05922
