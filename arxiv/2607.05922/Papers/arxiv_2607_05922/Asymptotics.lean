module

public import Papers.arxiv_2607_05922.Integrability

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Asymptotics, Continuity, Regularization, and Reflected Differences

Regularization of almost-everywhere solutions to continuous pointwise positive solutions,
positivity and two-sided growth bounds, exact asymptotics at infinity, continuity on
$\mathbb{R}^n$, and moving-plane reflected kernel-difference identities for positive solutions of
the reversed Stein–Weiss Euler–Lagrange integral system (`arXiv:2607.05922v1`).

## Main declarations

* `Papers.arxiv_2607_05922.IsAEPositiveSteinWeissSolution.exists_isPositiveSteinWeissSolution`,
  `continuous_reversedSteinWeissPot_right`, `continuous_reversedSteinWeissPot_left`:
  continuity of potentials and a.e.-to-everywhere regularization.
* `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution.steinWeissAuxT_pos`,
  `steinWeissAuxS_pos`, `exists_steinWeissAuxT_bounds`, `exists_steinWeissAuxS_bounds`,
  `exists_growth_bounds`: strict positivity and two-sided polynomial growth bounds.
* `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution.tendsto_steinWeissAuxT_div_norm_rpow`,
  `tendsto_steinWeissAuxS_div_norm_rpow`, `tendsto_div_norm_rpow_left`,
  `tendsto_div_norm_rpow_right`, `IsPositiveSteinWeissSolution.asymptotics`,
  `IsAEPositiveSteinWeissSolution.exists_asymptotics`,
  `IsAEPositiveSteinWeissSolution.asymptotics`: exact limits at infinity and Lemma 2.1 bundles.
* `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution.continuous_steinWeissAuxT`,
  `continuous_steinWeissAuxS`, `continuous_left`, `continuous_right`,
  `continuous_steinWeissAuxW`: continuity of $t, s, u, v, w$ on $\mathbb{R}^n$.
* `Papers.arxiv_2607_05922.IsPositiveSteinWeissSolution.steinWeissAuxT_sub_reflect_raw`,
  `steinWeissAuxT_sub_reflect`, `steinWeissAuxS_sub_reflect`, `*_stdUnitVec`, and
  `integrableOn_movingGreenDiff_mul_*`: moving-plane kernel-difference identities.

## Source correspondence

* Section 2 (Lemma 2.1, `\label{le1}`, `\label{601}`, `\label{602}`): `exists_growth_bounds`,
  `tendsto_div_norm_rpow_left`, `tendsto_div_norm_rpow_right`,
  `IsPositiveSteinWeissSolution.asymptotics`, `IsAEPositiveSteinWeissSolution.exists_asymptotics`,
  and `IsAEPositiveSteinWeissSolution.asymptotics`.
* Section 2 (Lemma 2.2, `\label{lem3}`, continuity): `continuous_steinWeissAuxT`,
  `continuous_steinWeissAuxS`, `continuous_left`, `continuous_right`, `continuous_steinWeissAuxW`.
* Section 2 (Lemma 2.4, `\label{le2}`, `\label{603}`, `\label{604}`):
  `steinWeissAuxT_sub_reflect`, `steinWeissAuxS_sub_reflect`, and `*_stdUnitVec`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_05922

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Continuity of potentials and a.e.-to-everywhere regularization -/

section Regularization

/-- Continuity on $\mathbb{R}^n$ of the reversed Stein–Weiss potential of $v$ for an
almost-everywhere positive solution pair with $n \ge 1$ and $\Lambda > 0$. -/
theorem IsAEPositiveSteinWeissSolution.continuous_reversedSteinWeissPot_right {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Continuous (reversedSteinWeissPot Λ β p₂ v) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  simp_rw [funext (reversedSteinWeissPot_def Λ β p₂ v)]
  let R : ℝ := ‖x₀‖ + 1
  let bound : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ 2 ^ Λ * (1 + R ^ Λ) * ((1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β)
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x ↦ (h.integrable_left hn hΛ x).aestronglyMeasurable
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx ↦ ?_
    refine Eventually.of_forall fun y ↦ ?_
    have hvy : 0 ≤ (v y) ^ (-p₂) * ‖y‖ ^ β :=
      mul_nonneg (Real.rpow_nonneg (h.nonneg_right y) _) (Real.rpow_nonneg (norm_nonneg y) _)
    have hnonneg : 0 ≤ ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β := by
      rw [mul_assoc]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) Λ) hvy
    rw [Real.norm_of_nonneg hnonneg]
    have hx_le : ‖x‖ ≤ R := by
      have hd : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      calc
        ‖x‖ = ‖x₀ + (x - x₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
        _ ≤ R := by linarith
    have hx_pow : 1 + ‖x‖ ^ Λ ≤ 1 + R ^ Λ := by gcongr
    calc
      ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β
          = ‖x - y‖ ^ Λ * ((v y) ^ (-p₂) * ‖y‖ ^ β) := by ring
      _ ≤ (2 ^ Λ * (1 + ‖x‖ ^ Λ) * (1 + ‖y‖ ^ Λ)) * ((v y) ^ (-p₂) * ‖y‖ ^ β) :=
        mul_le_mul_of_nonneg_right (norm_sub_rpow_le hΛ x y) hvy
      _ ≤ (2 ^ Λ * (1 + R ^ Λ) * (1 + ‖y‖ ^ Λ)) * ((v y) ^ (-p₂) * ‖y‖ ^ β) := by gcongr
      _ = bound y := by dsimp only [bound]; ring
  · exact (h.integrable_one_add_norm_rpow_right hn hΛ).const_mul _
  · refine Eventually.of_forall fun y ↦ Continuous.continuousAt ?_
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ Λ) :=
      (continuous_id.sub continuous_const).norm.rpow_const fun _ ↦ Or.inr hΛ.le
    exact (hcont.mul continuous_const).mul continuous_const

/-- Continuity on $\mathbb{R}^n$ of the reversed Stein–Weiss potential of $u$ for an
almost-everywhere positive solution pair with $n \ge 1$ and $\Lambda > 0$. -/
theorem IsAEPositiveSteinWeissSolution.continuous_reversedSteinWeissPot_left {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Continuous (reversedSteinWeissPot Λ α p₁ u) :=
  h.symm.continuous_reversedSteinWeissPot_right hn hΛ

/-- Regularization bridge: every almost-everywhere positive Stein–Weiss solution pair with
$n \ge 1$, $\alpha \ge 0$, $\beta \ge 0$, $p_1 > 0$, $p_2 > 0$, and $\Lambda > 0$ agrees almost
everywhere with a pointwise positive continuous solution pair $(u', v')$. -/
theorem IsAEPositiveSteinWeissSolution.exists_isPositiveSteinWeissSolution {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ) :
    ∃ u' v', u' =ᵐ[volume] u ∧ v' =ᵐ[volume] v ∧
      IsPositiveSteinWeissSolution α β p₁ p₂ Λ u' v' := by
  let u' : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ α * reversedSteinWeissPot Λ β p₂ v x
  let v' : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ β * reversedSteinWeissPot Λ α p₁ u x
  have hu_ae : u' =ᵐ[volume] u := by
    filter_upwards [h.ae_eq_left] with x ⟨_, hx⟩
    dsimp only [u']
    rw [hx, reversedSteinWeissPot_def, ← integral_const_mul]
    congr 1 with y; ring
  have hv_ae : v' =ᵐ[volume] v := by
    filter_upwards [h.ae_eq_right] with x ⟨_, hx⟩
    dsimp only [v']
    rw [hx, reversedSteinWeissPot_def, ← integral_const_mul]
    congr 1 with y; ring
  have hu_cont : Continuous u' :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr hα).mul
      (h.continuous_reversedSteinWeissPot_right hn hΛ)
  have hv_cont : Continuous v' :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr hβ).mul
      (h.continuous_reversedSteinWeissPot_left hn hΛ)
  have hpot_v_pos : ∀ x, 0 < reversedSteinWeissPot Λ β p₂ v x :=
    h.reversedSteinWeissPot_pos_right hn hp₂ hΛ
  have hpot_u_pos : ∀ x, 0 < reversedSteinWeissPot Λ α p₁ u x :=
    h.reversedSteinWeissPot_pos_left hn hp₁ hΛ
  refine ⟨u', v', hu_ae, hv_ae, isPositiveSteinWeissSolution_iff.mpr
    ⟨⟨MemLocLinfty.of_continuous hu_cont, MemLocLinfty.of_continuous hv_cont⟩,
      ⟨fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg x) α) (hpot_v_pos x).le,
       fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg x) β) (hpot_u_pos x).le⟩,
      ?_, ?_, ?_⟩⟩
  · intro x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    exact ⟨mul_pos (Real.rpow_pos_of_pos hxpos α) (hpot_v_pos x),
      mul_pos (Real.rpow_pos_of_pos hxpos β) (hpot_u_pos x)⟩
  · intro x
    have hae : (fun y ↦ ‖x - y‖ ^ Λ * (v' y) ^ (-p₂) * ‖y‖ ^ β) =ᵐ[volume]
        fun y ↦ ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β :=
      hv_ae.mono fun y hy ↦ by dsimp only; rw [hy]
    exact ⟨(h.integrable_left hn hΛ x).congr hae.symm, by
      dsimp only [u']
      rw [reversedSteinWeissPot_def, reversedSteinWeissPot_def, integral_congr_ae hae]⟩
  · intro x
    have hae : (fun y ↦ ‖x - y‖ ^ Λ * (u' y) ^ (-p₁) * ‖y‖ ^ α) =ᵐ[volume]
        fun y ↦ ‖x - y‖ ^ Λ * (u y) ^ (-p₁) * ‖y‖ ^ α :=
      hu_ae.mono fun y hy ↦ by dsimp only; rw [hy]
    exact ⟨(h.integrable_right hn hΛ x).congr hae.symm, by
      dsimp only [v']
      rw [reversedSteinWeissPot_def, reversedSteinWeissPot_def, integral_congr_ae hae]⟩

end Regularization

/-! ### Positivity and growth bounds for auxiliary functions -/

section AuxPositivityAndBounds

/-- Strict positivity everywhere of $t(x)$ for a pointwise positive Stein–Weiss solution pair with
$n \ge 1$, $p_2 > 0$, and $\Lambda > 0$. -/
theorem IsPositiveSteinWeissSolution.steinWeissAuxT_pos {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₂ : 0 < p₂) (hΛ : 0 < Λ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < steinWeissAuxT α β p₂ Λ u v x := by
  rw [h.steinWeissAuxT_eq x]
  exact h.isAEPositiveSteinWeissSolution.reversedSteinWeissPot_pos_right hn hp₂ hΛ x

/-- Strict positivity everywhere of $s(x)$ for a pointwise positive Stein–Weiss solution pair with
$n \ge 1$, $p_1 > 0$, and $\Lambda > 0$. -/
theorem IsPositiveSteinWeissSolution.steinWeissAuxS_pos {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hΛ : 0 < Λ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < steinWeissAuxS α β p₁ Λ u v x := by
  rw [steinWeissAuxS_eq_steinWeissAuxT]
  exact h.symm.steinWeissAuxT_pos hn hp₁ hΛ x

/-- Uniform two-sided polynomial growth bounds for $t(x)$ on $\mathbb{R}^n$. -/
theorem IsPositiveSteinWeissSolution.exists_steinWeissAuxT_bounds {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₂ : 0 < p₂) (hΛ : 0 < Λ) :
    ∃ C₁ > 0, ∀ x,
      C₁⁻¹ * (1 + ‖x‖ ^ Λ) ≤ steinWeissAuxT α β p₂ Λ u v x ∧
        steinWeissAuxT α β p₂ Λ u v x ≤ C₁ * (1 + ‖x‖ ^ Λ) := by
  obtain ⟨C₁, hC₁, hbd⟩ :=
    h.isAEPositiveSteinWeissSolution.exists_reversedSteinWeissPot_bounds_right hn hp₂ hΛ
  refine ⟨C₁, hC₁, fun x ↦ ?_⟩
  rw [h.steinWeissAuxT_eq x]
  exact hbd x

/-- Uniform two-sided polynomial growth bounds for $s(x)$ on $\mathbb{R}^n$. -/
theorem IsPositiveSteinWeissSolution.exists_steinWeissAuxS_bounds {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hΛ : 0 < Λ) :
    ∃ C₁ > 0, ∀ x,
      C₁⁻¹ * (1 + ‖x‖ ^ Λ) ≤ steinWeissAuxS α β p₁ Λ u v x ∧
        steinWeissAuxS α β p₁ Λ u v x ≤ C₁ * (1 + ‖x‖ ^ Λ) := by
  rw [steinWeissAuxS_eq_steinWeissAuxT]
  exact h.symm.exists_steinWeissAuxT_bounds hn hp₁ hΛ

/-- Uniform two-sided polynomial growth bounds for $u$ and $v$ everywhere on $\mathbb{R}^n$ (in
multiplication-cleared form) and for $u(x) / \|x\|^\alpha$, $v(x) / \|x\|^\beta$ away from the
origin. -/
theorem IsPositiveSteinWeissSolution.exists_growth_bounds {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ) :
    ∃ C₁ > 0,
      (∀ x,
        C₁⁻¹ * (1 + ‖x‖ ^ Λ) * ‖x‖ ^ α ≤ u x ∧
          u x ≤ C₁ * (1 + ‖x‖ ^ Λ) * ‖x‖ ^ α ∧
        C₁⁻¹ * (1 + ‖x‖ ^ Λ) * ‖x‖ ^ β ≤ v x ∧
          v x ≤ C₁ * (1 + ‖x‖ ^ Λ) * ‖x‖ ^ β) ∧
      (∀ x, x ≠ 0 →
        C₁⁻¹ * (1 + ‖x‖ ^ Λ) ≤ u x / ‖x‖ ^ α ∧
          u x / ‖x‖ ^ α ≤ C₁ * (1 + ‖x‖ ^ Λ) ∧
        C₁⁻¹ * (1 + ‖x‖ ^ Λ) ≤ v x / ‖x‖ ^ β ∧
          v x / ‖x‖ ^ β ≤ C₁ * (1 + ‖x‖ ^ Λ)) := by
  obtain ⟨C₁, hC₁, ht⟩ := h.exists_steinWeissAuxT_bounds hn hp₂ hΛ
  obtain ⟨C₂, hC₂, hs⟩ := h.exists_steinWeissAuxS_bounds hn hp₁ hΛ
  let C : ℝ := max C₁ C₂
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have htC : ∀ x,
      C⁻¹ * (1 + ‖x‖ ^ Λ) ≤ steinWeissAuxT α β p₂ Λ u v x ∧
        steinWeissAuxT α β p₂ Λ u v x ≤ C * (1 + ‖x‖ ^ Λ) := by
    intro x
    obtain ⟨hlo, hhi⟩ := ht x
    have hinv : C⁻¹ ≤ C₁⁻¹ := inv_anti₀ hC₁ (le_max_left C₁ C₂)
    exact ⟨(mul_le_mul_of_nonneg_right hinv (by positivity)).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity))⟩
  have hsC : ∀ x,
      C⁻¹ * (1 + ‖x‖ ^ Λ) ≤ steinWeissAuxS α β p₁ Λ u v x ∧
        steinWeissAuxS α β p₁ Λ u v x ≤ C * (1 + ‖x‖ ^ Λ) := by
    intro x
    obtain ⟨hlo, hhi⟩ := hs x
    have hinv : C⁻¹ ≤ C₂⁻¹ := inv_anti₀ hC₂ (le_max_right C₁ C₂)
    exact ⟨(mul_le_mul_of_nonneg_right hinv (by positivity)).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity))⟩
  refine ⟨C, hC, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨ht_lo, ht_hi⟩ := htC x
    obtain ⟨hs_lo, hs_hi⟩ := hsC x
    have hu_eq : u x = ‖x‖ ^ α * steinWeissAuxT α β p₂ Λ u v x := by
      rw [h.eq_left x, h.steinWeissAuxT_eq x]
    have hv_eq : v x = ‖x‖ ^ β * steinWeissAuxS α β p₁ Λ u v x := by
      rw [h.eq_right x, h.steinWeissAuxS_eq x]
    have hxα : 0 ≤ ‖x‖ ^ α := Real.rpow_nonneg (norm_nonneg x) α
    have hxβ : 0 ≤ ‖x‖ ^ β := Real.rpow_nonneg (norm_nonneg x) β
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hu_eq, mul_comm (‖x‖ ^ α)]; exact mul_le_mul_of_nonneg_right ht_lo hxα
    · rw [hu_eq, mul_comm (‖x‖ ^ α)]; exact mul_le_mul_of_nonneg_right ht_hi hxα
    · rw [hv_eq, mul_comm (‖x‖ ^ β)]; exact mul_le_mul_of_nonneg_right hs_lo hxβ
    · rw [hv_eq, mul_comm (‖x‖ ^ β)]; exact mul_le_mul_of_nonneg_right hs_hi hxβ
  · obtain ⟨ht_lo, ht_hi⟩ := htC x
    obtain ⟨hs_lo, hs_hi⟩ := hsC x
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu_div : u x / ‖x‖ ^ α = steinWeissAuxT α β p₂ Λ u v x := by
      rw [h.eq_left x, h.steinWeissAuxT_eq x,
        mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hxpos α).ne']
    have hv_div : v x / ‖x‖ ^ β = steinWeissAuxS α β p₁ Λ u v x := by
      rw [h.eq_right x, h.steinWeissAuxS_eq x,
        mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hxpos β).ne']
    rw [hu_div, hv_div]
    exact ⟨ht_lo, ht_hi, hs_lo, hs_hi⟩

end AuxPositivityAndBounds

/-! ### Exact asymptotics at infinity (`\label{602}`) -/

section AsymptoticsAtInfinity

/-- Exact asymptotic limit $\lim_{\|x\| \to \infty} t(x) / \|x\|^\Lambda =
\int_{\mathbb{R}^n} v(y)^{-p_2} \|y\|^\beta \, dy$. -/
theorem IsPositiveSteinWeissSolution.tendsto_steinWeissAuxT_div_norm_rpow {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Tendsto (fun x ↦ steinWeissAuxT α β p₂ Λ u v x / ‖x‖ ^ Λ)
      (cobounded (EuclideanSpace ℝ (Fin n))) (𝓝 (∫ y, (v y) ^ (-p₂) * ‖y‖ ^ β)) := by
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ (‖x - y‖ / ‖x‖) ^ Λ * ((v y) ^ (-p₂) * ‖y‖ ^ β)
  let bound : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ 2 ^ Λ * ((1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β)
  have hF_tendsto :
      Tendsto (fun x ↦ ∫ y, F x y) (cobounded (EuclideanSpace ℝ (Fin n)))
        (𝓝 (∫ y, (v y) ^ (-p₂) * ‖y‖ ^ β)) := by
    rw [← comap_norm_atTop]
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun x ↦ ?_
      have h1 :
          AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖x - y‖ / ‖x‖) ^ Λ) volume :=
        (((continuous_const.sub continuous_id).norm.div_const ‖x‖).measurable.pow_const
          Λ).aemeasurable.aestronglyMeasurable
      exact h1.mul (h.integrable_rpow_mul_norm_rpow_right hn hΛ).aestronglyMeasurable
    · rw [comap_norm_atTop]
      filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with x hx
      refine Eventually.of_forall fun y ↦ ?_
      have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
      have hvy : 0 ≤ (v y) ^ (-p₂) * ‖y‖ ^ β :=
        mul_nonneg (Real.rpow_nonneg (h.nonneg_right y) _) (Real.rpow_nonneg (norm_nonneg y) _)
      have hF0 : 0 ≤ F x y :=
        mul_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) Λ) hvy
      rw [Real.norm_of_nonneg hF0]
      have hratio : ‖x - y‖ / ‖x‖ ≤ 1 + ‖y‖ := by
        have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        calc
          ‖x - y‖ / ‖x‖ ≤ (‖x‖ + ‖y‖) / ‖x‖ := div_le_div_of_nonneg_right htri hxpos.le
          _ = 1 + ‖y‖ / ‖x‖ := by rw [add_div, div_self hxpos.ne']
          _ ≤ 1 + ‖y‖ := by linarith [div_le_self (norm_nonneg y) hx]
      have hpow : (‖x - y‖ / ‖x‖) ^ Λ ≤ 2 ^ Λ * (1 + ‖y‖ ^ Λ) := by
        have h1 : (‖x - y‖ / ‖x‖) ^ Λ ≤ (1 + ‖y‖) ^ Λ :=
          Real.rpow_le_rpow (div_nonneg (norm_nonneg _) (norm_nonneg _)) hratio hΛ.le
        have h2 := add_rpow_le zero_le_one (norm_nonneg y) hΛ
        rw [Real.one_rpow] at h2
        exact h1.trans h2
      calc
        F x y ≤ (2 ^ Λ * (1 + ‖y‖ ^ Λ)) * ((v y) ^ (-p₂) * ‖y‖ ^ β) :=
          mul_le_mul_of_nonneg_right hpow hvy
        _ = bound y := by dsimp only [bound]; ring
    · exact (h.integrable_one_add_norm_rpow_right hn hΛ).const_mul (2 ^ Λ)
    · rw [comap_norm_atTop]
      refine Eventually.of_forall fun y ↦ ?_
      have hratio_lim :
          Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ / ‖x‖)
            (cobounded (EuclideanSpace ℝ (Fin n))) (𝓝 1) := by
        have hnorm_lim :
            Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ / ‖x‖ - 1)
              (cobounded (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
          have h0 :
              Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ / ‖x‖)
                (cobounded (EuclideanSpace ℝ (Fin n))) (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_norm_cobounded_atTop
          refine squeeze_zero_norm' ?_ h0
          filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with x hx
          have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
          have hdiff : ‖x - y‖ / ‖x‖ - 1 = (‖x - y‖ - ‖x‖) / ‖x‖ := by
            field_simp [hxpos.ne']
          rw [Real.norm_eq_abs, hdiff, abs_div, abs_of_pos hxpos]
          have htri : |‖x - y‖ - ‖x‖| ≤ ‖y‖ := by
            simpa [sub_sub_cancel_left, norm_neg] using abs_norm_sub_norm_le (x - y) x
          exact div_le_div_of_nonneg_right htri hxpos.le
        simpa using hnorm_lim.add_const (1 : ℝ)
      have hpow_lim :
          Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x - y‖ / ‖x‖) ^ Λ)
            (cobounded (EuclideanSpace ℝ (Fin n))) (𝓝 1) := by
        have hcont : ContinuousAt (fun r : ℝ ↦ r ^ Λ) 1 :=
          Real.continuousAt_rpow_const 1 Λ (Or.inl one_ne_zero)
        simpa [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hratio_lim
      simpa [F] using hpow_lim.mul_const ((v y) ^ (-p₂) * ‖y‖ ^ β)
  refine hF_tendsto.congr' ?_
  filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with x hx
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  rw [h.steinWeissAuxT_eq x, reversedSteinWeissPot_def, ← integral_div]
  congr 1 with y
  dsimp only [F]
  rw [Real.div_rpow (norm_nonneg _) (norm_nonneg _)]; ring

/-- Exact asymptotic limit $\lim_{\|x\| \to \infty} s(x) / \|x\|^\Lambda =
\int_{\mathbb{R}^n} u(y)^{-p_1} \|y\|^\alpha \, dy$. -/
theorem IsPositiveSteinWeissSolution.tendsto_steinWeissAuxS_div_norm_rpow {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Tendsto (fun x ↦ steinWeissAuxS α β p₁ Λ u v x / ‖x‖ ^ Λ)
      (cobounded (EuclideanSpace ℝ (Fin n))) (𝓝 (∫ y, (u y) ^ (-p₁) * ‖y‖ ^ α)) := by
  rw [steinWeissAuxS_eq_steinWeissAuxT]
  exact h.symm.tendsto_steinWeissAuxT_div_norm_rpow hn hΛ

/-- Exact asymptotic limit $\lim_{\|x\| \to \infty} u(x) / \|x\|^{\Lambda + \alpha} =
\int_{\mathbb{R}^n} v(y)^{-p_2} \|y\|^\beta \, dy$. -/
theorem IsPositiveSteinWeissSolution.tendsto_div_norm_rpow_left {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Tendsto (fun x ↦ u x / ‖x‖ ^ (Λ + α)) (cobounded (EuclideanSpace ℝ (Fin n)))
      (𝓝 (∫ y, (v y) ^ (-p₂) * ‖y‖ ^ β)) := by
  refine (h.tendsto_steinWeissAuxT_div_norm_rpow hn hΛ).congr' ?_
  filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with x hx
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
  rw [steinWeissAuxT_of_ne_zero α β p₂ Λ u v hx0, Real.rpow_add hxpos, Real.rpow_neg hxpos.le]
  field_simp [(Real.rpow_pos_of_pos hxpos α).ne']

/-- Exact asymptotic limit $\lim_{\|x\| \to \infty} v(x) / \|x\|^{\Lambda + \beta} =
\int_{\mathbb{R}^n} u(y)^{-p_1} \|y\|^\alpha \, dy$. -/
theorem IsPositiveSteinWeissSolution.tendsto_div_norm_rpow_right {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Tendsto (fun x ↦ v x / ‖x‖ ^ (Λ + β)) (cobounded (EuclideanSpace ℝ (Fin n)))
      (𝓝 (∫ y, (u y) ^ (-p₁) * ‖y‖ ^ α)) :=
  h.symm.tendsto_div_norm_rpow_left hn hΛ

/-- Bundled global integrability, two-sided growth estimates, integral positivity, and exact
asymptotics at infinity for a pointwise positive Stein–Weiss solution pair with $n \ge 1$,
$p_1 > 0$, $p_2 > 0$, and $\Lambda > 0$. -/
theorem IsPositiveSteinWeissSolution.asymptotics {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ) :
    Integrable (fun y ↦ (1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β) volume ∧
      Integrable (fun y ↦ (1 + ‖y‖ ^ Λ) * (u y) ^ (-p₁) * ‖y‖ ^ α) volume ∧
      (∃ C₁ > 0,
        (∀ x,
          C₁⁻¹ * (1 + ‖x‖ ^ Λ) * ‖x‖ ^ α ≤ u x ∧ u x ≤ C₁ * (1 + ‖x‖ ^ Λ) * ‖x‖ ^ α ∧
          C₁⁻¹ * (1 + ‖x‖ ^ Λ) * ‖x‖ ^ β ≤ v x ∧ v x ≤ C₁ * (1 + ‖x‖ ^ Λ) * ‖x‖ ^ β) ∧
        (∀ x, x ≠ 0 →
          C₁⁻¹ * (1 + ‖x‖ ^ Λ) ≤ u x / ‖x‖ ^ α ∧ u x / ‖x‖ ^ α ≤ C₁ * (1 + ‖x‖ ^ Λ) ∧
          C₁⁻¹ * (1 + ‖x‖ ^ Λ) ≤ v x / ‖x‖ ^ β ∧ v x / ‖x‖ ^ β ≤ C₁ * (1 + ‖x‖ ^ Λ))) ∧
      0 < ∫ y, (v y) ^ (-p₂) * ‖y‖ ^ β ∧
      0 < ∫ y, (u y) ^ (-p₁) * ‖y‖ ^ α ∧
      Tendsto (fun x ↦ u x / ‖x‖ ^ (Λ + α)) (cobounded (EuclideanSpace ℝ (Fin n)))
        (𝓝 (∫ y, (v y) ^ (-p₂) * ‖y‖ ^ β)) ∧
      Tendsto (fun x ↦ v x / ‖x‖ ^ (Λ + β)) (cobounded (EuclideanSpace ℝ (Fin n)))
        (𝓝 (∫ y, (u y) ^ (-p₁) * ‖y‖ ^ α)) :=
  ⟨h.integrable_one_add_norm_rpow_right hn hΛ,
    h.integrable_one_add_norm_rpow_left hn hΛ,
    h.exists_growth_bounds hn hp₁ hp₂ hΛ,
    h.integral_rpow_mul_norm_rpow_pos_right hn hp₂ hΛ,
    h.integral_rpow_mul_norm_rpow_pos_left hn hp₁ hΛ,
    h.tendsto_div_norm_rpow_left hn hΛ,
    h.tendsto_div_norm_rpow_right hn hΛ⟩

/-- Regularized Lemma 2.1 (`\label{le1}`) corollary for an almost-everywhere positive Stein–Weiss
solution pair: produces an a.e.-equal pointwise positive solution pair $(u', v')$ together with
global weighted integrability, uniform growth bounds, integral positivity, and asymptotics. -/
theorem IsAEPositiveSteinWeissSolution.exists_asymptotics {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ) :
    ∃ u' v', u' =ᵐ[volume] u ∧ v' =ᵐ[volume] v ∧
      IsPositiveSteinWeissSolution α β p₁ p₂ Λ u' v' ∧
      Integrable (fun y ↦ (1 + ‖y‖ ^ Λ) * (v' y) ^ (-p₂) * ‖y‖ ^ β) volume ∧
      Integrable (fun y ↦ (1 + ‖y‖ ^ Λ) * (u' y) ^ (-p₁) * ‖y‖ ^ α) volume ∧
      (∃ C₁ > 0,
        (∀ x,
          C₁⁻¹ * (1 + ‖x‖ ^ Λ) * ‖x‖ ^ α ≤ u' x ∧ u' x ≤ C₁ * (1 + ‖x‖ ^ Λ) * ‖x‖ ^ α ∧
          C₁⁻¹ * (1 + ‖x‖ ^ Λ) * ‖x‖ ^ β ≤ v' x ∧ v' x ≤ C₁ * (1 + ‖x‖ ^ Λ) * ‖x‖ ^ β) ∧
        (∀ x, x ≠ 0 →
          C₁⁻¹ * (1 + ‖x‖ ^ Λ) ≤ u' x / ‖x‖ ^ α ∧ u' x / ‖x‖ ^ α ≤ C₁ * (1 + ‖x‖ ^ Λ) ∧
          C₁⁻¹ * (1 + ‖x‖ ^ Λ) ≤ v' x / ‖x‖ ^ β ∧ v' x / ‖x‖ ^ β ≤ C₁ * (1 + ‖x‖ ^ Λ))) ∧
      0 < ∫ y, (v' y) ^ (-p₂) * ‖y‖ ^ β ∧
      0 < ∫ y, (u' y) ^ (-p₁) * ‖y‖ ^ α ∧
      Tendsto (fun x ↦ u' x / ‖x‖ ^ (Λ + α)) (cobounded (EuclideanSpace ℝ (Fin n)))
        (𝓝 (∫ y, (v' y) ^ (-p₂) * ‖y‖ ^ β)) ∧
      Tendsto (fun x ↦ v' x / ‖x‖ ^ (Λ + β)) (cobounded (EuclideanSpace ℝ (Fin n)))
        (𝓝 (∫ y, (u' y) ^ (-p₁) * ‖y‖ ^ α)) := by
  obtain ⟨u', v', hu, hv, h'⟩ := h.exists_isPositiveSteinWeissSolution hn hα hβ hp₁ hp₂ hΛ
  exact ⟨u', v', hu, hv, h', h'.asymptotics hn hp₁ hp₂ hΛ⟩

/-- Bundled Lemma 2.1 (`\label{le1}`) estimates directly on an almost-everywhere positive
Stein–Weiss solution pair $(u, v)$ via regularization: global integrability, a.e. growth bounds,
integral positivity, and asymptotics along `cobounded ⊓ ae volume`. -/
theorem IsAEPositiveSteinWeissSolution.asymptotics {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsAEPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hΛ : 0 < Λ) :
    Integrable (fun y ↦ (1 + ‖y‖ ^ Λ) * (v y) ^ (-p₂) * ‖y‖ ^ β) volume ∧
      Integrable (fun y ↦ (1 + ‖y‖ ^ Λ) * (u y) ^ (-p₁) * ‖y‖ ^ α) volume ∧
      (∃ C₁ > 0, ∀ᵐ x ∂volume,
        C₁⁻¹ * (1 + ‖x‖ ^ Λ) * ‖x‖ ^ α ≤ u x ∧ u x ≤ C₁ * (1 + ‖x‖ ^ Λ) * ‖x‖ ^ α ∧
        C₁⁻¹ * (1 + ‖x‖ ^ Λ) * ‖x‖ ^ β ≤ v x ∧ v x ≤ C₁ * (1 + ‖x‖ ^ Λ) * ‖x‖ ^ β ∧
        (x ≠ 0 →
          C₁⁻¹ * (1 + ‖x‖ ^ Λ) ≤ u x / ‖x‖ ^ α ∧ u x / ‖x‖ ^ α ≤ C₁ * (1 + ‖x‖ ^ Λ) ∧
          C₁⁻¹ * (1 + ‖x‖ ^ Λ) ≤ v x / ‖x‖ ^ β ∧ v x / ‖x‖ ^ β ≤ C₁ * (1 + ‖x‖ ^ Λ))) ∧
      0 < ∫ y, (v y) ^ (-p₂) * ‖y‖ ^ β ∧
      0 < ∫ y, (u y) ^ (-p₁) * ‖y‖ ^ α ∧
      Tendsto (fun x ↦ u x / ‖x‖ ^ (Λ + α)) (cobounded (EuclideanSpace ℝ (Fin n)) ⊓ ae volume)
        (𝓝 (∫ y, (v y) ^ (-p₂) * ‖y‖ ^ β)) ∧
      Tendsto (fun x ↦ v x / ‖x‖ ^ (Λ + β)) (cobounded (EuclideanSpace ℝ (Fin n)) ⊓ ae volume)
        (𝓝 (∫ y, (u y) ^ (-p₁) * ‖y‖ ^ α)) := by
  obtain ⟨u', v', hu, hv, _, _, _, ⟨C₁, hC₁, hbd_all, hbd_ne⟩, _, _, hlim_u', hlim_v'⟩ :=
    h.exists_asymptotics hn hα hβ hp₁ hp₂ hΛ
  have hint_v : ∫ y, (v' y) ^ (-p₂) * ‖y‖ ^ β = ∫ y, (v y) ^ (-p₂) * ‖y‖ ^ β :=
    integral_congr_ae (hv.mono fun y hy ↦ by dsimp only; rw [hy])
  have hint_u : ∫ y, (u' y) ^ (-p₁) * ‖y‖ ^ α = ∫ y, (u y) ^ (-p₁) * ‖y‖ ^ α :=
    integral_congr_ae (hu.mono fun y hy ↦ by dsimp only; rw [hy])
  refine ⟨h.integrable_one_add_norm_rpow_right hn hΛ,
    h.integrable_one_add_norm_rpow_left hn hΛ, ⟨C₁, hC₁, ?_⟩,
    h.integral_rpow_mul_norm_rpow_pos_right hn hp₂ hΛ,
    h.integral_rpow_mul_norm_rpow_pos_left hn hp₁ hΛ, ?_, ?_⟩
  · filter_upwards [hu, hv] with x hxu hxv
    rw [← hxu, ← hxv]
    exact ⟨(hbd_all x).1, (hbd_all x).2.1, (hbd_all x).2.2.1, (hbd_all x).2.2.2, hbd_ne x⟩
  · rw [← hint_v]
    exact (hlim_u'.mono_left inf_le_left).congr'
      ((hu.filter_mono inf_le_right).mono fun x hx ↦ by dsimp only; rw [hx])
  · rw [← hint_u]
    exact (hlim_v'.mono_left inf_le_left).congr'
      ((hv.filter_mono inf_le_right).mono fun x hx ↦ by dsimp only; rw [hx])

end AsymptoticsAtInfinity

/-! ### Continuity on $\mathbb{R}^n$ (`\label{lem3}`) -/

section Continuity

/-- Continuity of $t(x)$ on $\mathbb{R}^n$ for a pointwise positive Stein–Weiss solution pair
with $n \ge 1$ and $\Lambda > 0$. -/
theorem IsPositiveSteinWeissSolution.continuous_steinWeissAuxT {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Continuous (steinWeissAuxT α β p₂ Λ u v) := by
  have heq : steinWeissAuxT α β p₂ Λ u v = reversedSteinWeissPot Λ β p₂ v :=
    funext h.steinWeissAuxT_eq
  rw [heq]
  exact h.isAEPositiveSteinWeissSolution.continuous_reversedSteinWeissPot_right hn hΛ

/-- Continuity of $s(x)$ on $\mathbb{R}^n$ for a pointwise positive Stein–Weiss solution pair
with $n \ge 1$ and $\Lambda > 0$. -/
theorem IsPositiveSteinWeissSolution.continuous_steinWeissAuxS {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hΛ : 0 < Λ) :
    Continuous (steinWeissAuxS α β p₁ Λ u v) := by
  rw [steinWeissAuxS_eq_steinWeissAuxT]
  exact h.symm.continuous_steinWeissAuxT hn hΛ

/-- Continuity of $u(x)$ on $\mathbb{R}^n$ for a pointwise positive Stein–Weiss solution pair
with $n \ge 1$, $\alpha \ge 0$, and $\Lambda > 0$. -/
theorem IsPositiveSteinWeissSolution.continuous_left {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hα : 0 ≤ α) (hΛ : 0 < Λ) :
    Continuous u := by
  have heq : u = fun x ↦ ‖x‖ ^ α * steinWeissAuxT α β p₂ Λ u v x :=
    funext fun x ↦ by rw [h.eq_left x, h.steinWeissAuxT_eq x]
  rw [heq]
  exact (continuous_norm.rpow_const fun _ ↦ Or.inr hα).mul (h.continuous_steinWeissAuxT hn hΛ)

/-- Continuity of $v(x)$ on $\mathbb{R}^n$ for a pointwise positive Stein–Weiss solution pair
with $n \ge 1$, $\beta \ge 0$, and $\Lambda > 0$. -/
theorem IsPositiveSteinWeissSolution.continuous_right {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hβ : 0 ≤ β) (hΛ : 0 < Λ) :
    Continuous v :=
  h.symm.continuous_left hn hβ hΛ

/-- Continuity of $w(x) = \|x\|^{-\alpha / p_1} u(x)$ on $\mathbb{R}^n$ for a pointwise
positive Stein–Weiss solution pair ($n \ge 1$, $\alpha \ge 0$, $p_1 > 1$, $\Lambda > 0$). -/
theorem IsPositiveSteinWeissSolution.continuous_steinWeissAuxW {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    (hn : 1 ≤ n) (hα : 0 ≤ α) (hp₁ : 1 < p₁) (hΛ : 0 < Λ) :
    Continuous (steinWeissAuxW α p₁ u) := by
  rcases hα.eq_or_lt with rfl | hαpos
  · rw [show steinWeissAuxW 0 p₁ u = u from funext (steinWeissAuxW_zero_left p₁ u)]
    exact h.continuous_left hn le_rfl hΛ
  · have hp₁_pos : 0 < p₁ := zero_lt_one.trans hp₁
    have hexp_pos : 0 < α - α / p₁ := by
      have hdiv : α / p₁ < α := (div_lt_iff₀ hp₁_pos).mpr (lt_mul_of_one_lt_right hαpos hp₁)
      linarith
    have heq :
        steinWeissAuxW α p₁ u =
          fun x ↦ ‖x‖ ^ (α - α / p₁) * steinWeissAuxT α β p₂ Λ u v x := by
      ext x
      by_cases hx : x = 0
      · subst hx
        rw [h.steinWeissAuxW_zero hαpos, norm_zero, Real.zero_rpow hexp_pos.ne', zero_mul]
      · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        rw [steinWeissAuxT_of_ne_zero α β p₂ Λ u v hx, steinWeissAuxW_def, ← mul_assoc,
          ← Real.rpow_add hxpos]
        congr 2; ring
    rw [heq]
    exact (continuous_norm.rpow_const fun _ ↦ Or.inr hexp_pos.le).mul
      (h.continuous_steinWeissAuxT hn hΛ)

end Continuity

/-! ### Moving-plane reflected kernel-difference identities (`\label{le2}`) -/

section ReflectedDifferences

/-- Integrability on the moving half-space $\Sigma_\mu$ of the raw reflected kernel-difference
integrand for $t(x) - t_\mu(x)$. -/
theorem IsPositiveSteinWeissSolution.integrableOn_movingGreenDiff_mul_raw {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn
      (fun y ↦
        movingGreenDiff Λ e μ x y *
          ((v (reflectMovingPlane e μ y)) ^ (-p₂) * ‖reflectMovingPlane e μ y‖ ^ β -
            (v y) ^ (-p₂) * ‖y‖ ^ β))
      (movingHalfSpace e μ) volume := by
  let F₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β
  let F₂ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ ‖reflectMovingPlane e μ x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β
  have hF₁ : Integrable F₁ volume := h.integrable_left x
  have hF₂ : Integrable F₂ volume := h.integrable_left (reflectMovingPlane e μ x)
  have hF₁_refl : Integrable (fun y ↦ F₁ (reflectMovingPlane e μ y)) volume :=
    (integrable_comp_reflectMovingPlane he μ).mpr hF₁
  have hF₂_refl : Integrable (fun y ↦ F₂ (reflectMovingPlane e μ y)) volume :=
    (integrable_comp_reflectMovingPlane he μ).mpr hF₂
  have hcomb :
      IntegrableOn
        (fun y ↦ (F₁ y + F₁ (reflectMovingPlane e μ y)) -
          (F₂ y + F₂ (reflectMovingPlane e μ y)))
        (movingHalfSpace e μ) volume :=
    (hF₁.integrableOn.add hF₁_refl.integrableOn).sub
      (hF₂.integrableOn.add hF₂_refl.integrableOn)
  refine hcomb.congr_fun (fun y _ ↦ ?_) (measurableSet_movingHalfSpace e μ)
  dsimp only [F₁, F₂]
  rw [movingGreenDiff_def, norm_reflectMovingPlane_sub he μ x y,
    norm_reflectMovingPlane_sub_reflectMovingPlane he μ x y]
  ring

/-- Raw moving-plane reflection difference identity for $t(x) - t_\mu(x)$ along any unit
direction $e$. -/
theorem IsPositiveSteinWeissSolution.steinWeissAuxT_sub_reflect_raw {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    steinWeissAuxT α β p₂ Λ u v x - steinWeissAuxT α β p₂ Λ u v (reflectMovingPlane e μ x) =
      ∫ y in movingHalfSpace e μ,
        movingGreenDiff Λ e μ x y *
          ((v (reflectMovingPlane e μ y)) ^ (-p₂) * ‖reflectMovingPlane e μ y‖ ^ β -
            (v y) ^ (-p₂) * ‖y‖ ^ β) := by
  let F₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β
  let F₂ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ ‖reflectMovingPlane e μ x - y‖ ^ Λ * (v y) ^ (-p₂) * ‖y‖ ^ β
  have hF₁ : Integrable F₁ volume := h.integrable_left x
  have hF₂ : Integrable F₂ volume := h.integrable_left (reflectMovingPlane e μ x)
  have hF₁_refl : Integrable (fun y ↦ F₁ (reflectMovingPlane e μ y)) volume :=
    (integrable_comp_reflectMovingPlane he μ).mpr hF₁
  have hF₂_refl : Integrable (fun y ↦ F₂ (reflectMovingPlane e μ y)) volume :=
    (integrable_comp_reflectMovingPlane he μ).mpr hF₂
  rw [h.steinWeissAuxT_eq x, h.steinWeissAuxT_eq (reflectMovingPlane e μ x),
    reversedSteinWeissPot_def, reversedSteinWeissPot_def]
  change (∫ y, F₁ y) - (∫ y, F₂ y) = _
  have hsub :
      (∫ y in movingHalfSpace e μ, F₁ y + F₁ (reflectMovingPlane e μ y)) -
          ∫ y in movingHalfSpace e μ, F₂ y + F₂ (reflectMovingPlane e μ y) =
        ∫ y in movingHalfSpace e μ,
          (F₁ y + F₁ (reflectMovingPlane e μ y)) -
            (F₂ y + F₂ (reflectMovingPlane e μ y)) :=
    (integral_sub (hF₁.integrableOn.add hF₁_refl.integrableOn)
      (hF₂.integrableOn.add hF₂_refl.integrableOn)).symm
  rw [integral_eq_add_setIntegral_movingHalfSpace he μ hF₁,
    integral_eq_add_setIntegral_movingHalfSpace he μ hF₂,
    ← integral_add hF₁.integrableOn hF₁_refl.integrableOn,
    ← integral_add hF₂.integrableOn hF₂_refl.integrableOn, hsub]
  refine setIntegral_congr_fun (measurableSet_movingHalfSpace e μ) fun y _ ↦ ?_
  dsimp only [F₁, F₂]
  rw [movingGreenDiff_def, norm_reflectMovingPlane_sub he μ x y,
    norm_reflectMovingPlane_sub_reflectMovingPlane he μ x y]
  ring

/-- Integrability on the moving half-space $\Sigma_\mu$ of the reflected kernel-difference
integrand in the $t$-equation. -/
theorem IsPositiveSteinWeissSolution.integrableOn_movingGreenDiff_mul_steinWeissAuxS {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (hβ : 0 ≤ β) (hp₂ : 1 < p₂) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn
      (fun y ↦
        movingGreenDiff Λ e μ x y *
          ((steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ y)) ^ (-p₂) *
              ‖reflectMovingPlane e μ y‖ ^ ((1 - p₂) * β) -
            (steinWeissAuxS α β p₁ Λ u v y) ^ (-p₂) * ‖y‖ ^ ((1 - p₂) * β)))
      (movingHalfSpace e μ) volume := by
  simpa only [h.rpow_steinWeissAuxS_mul hβ hp₂] using
    h.integrableOn_movingGreenDiff_mul_raw he μ x

/-- Moving-plane reflection difference identity for $t(x) - t_\mu(x)$ along any unit direction
$e$ when $\beta \ge 0$ and $p_2 > 1$. -/
theorem IsPositiveSteinWeissSolution.steinWeissAuxT_sub_reflect {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (hβ : 0 ≤ β) (hp₂ : 1 < p₂) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    steinWeissAuxT α β p₂ Λ u v x - steinWeissAuxT α β p₂ Λ u v (reflectMovingPlane e μ x) =
      ∫ y in movingHalfSpace e μ,
        movingGreenDiff Λ e μ x y *
          ((steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ y)) ^ (-p₂) *
              ‖reflectMovingPlane e μ y‖ ^ ((1 - p₂) * β) -
            (steinWeissAuxS α β p₁ Λ u v y) ^ (-p₂) * ‖y‖ ^ ((1 - p₂) * β)) := by
  simpa only [h.rpow_steinWeissAuxS_mul hβ hp₂] using
    h.steinWeissAuxT_sub_reflect_raw he μ x

/-- Integrability on the moving half-space $\Sigma_\mu$ of the reflected kernel-difference
integrand in the $s$-equation. -/
theorem IsPositiveSteinWeissSolution.integrableOn_movingGreenDiff_mul_steinWeissAuxW {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (hp₁ : 0 < p₁) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn
      (fun y ↦
        movingGreenDiff Λ e μ x y *
          ((steinWeissAuxW α p₁ u (reflectMovingPlane e μ y)) ^ (-p₁) -
            (steinWeissAuxW α p₁ u y) ^ (-p₁)))
      (movingHalfSpace e μ) volume := by
  simpa only [h.rpow_steinWeissAuxW hp₁] using
    h.symm.integrableOn_movingGreenDiff_mul_raw he μ x

/-- Moving-plane reflection difference identity for $s(x) - s_\mu(x)$ along any unit direction
$e$ when $p_1 > 0$. -/
theorem IsPositiveSteinWeissSolution.steinWeissAuxS_sub_reflect {n : ℕ} {α β p₁ p₂ Λ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (hp₁ : 0 < p₁) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    steinWeissAuxS α β p₁ Λ u v x - steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane e μ x) =
      ∫ y in movingHalfSpace e μ,
        movingGreenDiff Λ e μ x y *
          ((steinWeissAuxW α p₁ u (reflectMovingPlane e μ y)) ^ (-p₁) -
            (steinWeissAuxW α p₁ u y) ^ (-p₁)) := by
  simpa only [steinWeissAuxS_eq_steinWeissAuxT, h.rpow_steinWeissAuxW hp₁] using
    h.symm.steinWeissAuxT_sub_reflect_raw he μ x

/-- Specialization of `integrableOn_movingGreenDiff_mul_steinWeissAuxS` to the first standard
basis vector $e_1$. -/
theorem IsPositiveSteinWeissSolution.integrableOn_movingGreenDiff_mul_steinWeissAuxS_stdUnitVec
    {n : ℕ} {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hβ : 0 ≤ β) (hp₂ : 1 < p₂)
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn
      (fun y ↦
        movingGreenDiff Λ (stdUnitVec hn) μ x y *
          ((steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane (stdUnitVec hn) μ y)) ^ (-p₂) *
              ‖reflectMovingPlane (stdUnitVec hn) μ y‖ ^ ((1 - p₂) * β) -
            (steinWeissAuxS α β p₁ Λ u v y) ^ (-p₂) * ‖y‖ ^ ((1 - p₂) * β)))
      (movingHalfSpace (stdUnitVec hn) μ) volume :=
  h.integrableOn_movingGreenDiff_mul_steinWeissAuxS (norm_stdUnitVec hn) hβ hp₂ μ x

/-- Specialization of `steinWeissAuxT_sub_reflect` to the first standard basis vector $e_1$. -/
theorem IsPositiveSteinWeissSolution.steinWeissAuxT_sub_reflect_stdUnitVec {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hβ : 0 ≤ β) (hp₂ : 1 < p₂)
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    steinWeissAuxT α β p₂ Λ u v x -
        steinWeissAuxT α β p₂ Λ u v (reflectMovingPlane (stdUnitVec hn) μ x) =
      ∫ y in movingHalfSpace (stdUnitVec hn) μ,
        movingGreenDiff Λ (stdUnitVec hn) μ x y *
          ((steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane (stdUnitVec hn) μ y)) ^ (-p₂) *
              ‖reflectMovingPlane (stdUnitVec hn) μ y‖ ^ ((1 - p₂) * β) -
            (steinWeissAuxS α β p₁ Λ u v y) ^ (-p₂) * ‖y‖ ^ ((1 - p₂) * β)) :=
  h.steinWeissAuxT_sub_reflect (norm_stdUnitVec hn) hβ hp₂ μ x

/-- Specialization of `integrableOn_movingGreenDiff_mul_steinWeissAuxW` to the first standard
basis vector $e_1$. -/
theorem IsPositiveSteinWeissSolution.integrableOn_movingGreenDiff_mul_steinWeissAuxW_stdUnitVec
    {n : ℕ} {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hp₁ : 0 < p₁) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn
      (fun y ↦
        movingGreenDiff Λ (stdUnitVec hn) μ x y *
          ((steinWeissAuxW α p₁ u (reflectMovingPlane (stdUnitVec hn) μ y)) ^ (-p₁) -
            (steinWeissAuxW α p₁ u y) ^ (-p₁)))
      (movingHalfSpace (stdUnitVec hn) μ) volume :=
  h.integrableOn_movingGreenDiff_mul_steinWeissAuxW (norm_stdUnitVec hn) hp₁ μ x

/-- Specialization of `steinWeissAuxS_sub_reflect` to the first standard basis vector $e_1$. -/
theorem IsPositiveSteinWeissSolution.steinWeissAuxS_sub_reflect_stdUnitVec {n : ℕ}
    {α β p₁ p₂ Λ : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPositiveSteinWeissSolution α β p₁ p₂ Λ u v) (hn : 1 ≤ n) (hp₁ : 0 < p₁) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    steinWeissAuxS α β p₁ Λ u v x -
        steinWeissAuxS α β p₁ Λ u v (reflectMovingPlane (stdUnitVec hn) μ x) =
      ∫ y in movingHalfSpace (stdUnitVec hn) μ,
        movingGreenDiff Λ (stdUnitVec hn) μ x y *
          ((steinWeissAuxW α p₁ u (reflectMovingPlane (stdUnitVec hn) μ y)) ^ (-p₁) -
            (steinWeissAuxW α p₁ u y) ^ (-p₁)) :=
  h.steinWeissAuxS_sub_reflect (norm_stdUnitVec hn) hp₁ μ x

end ReflectedDifferences

end Papers.arxiv_2607_05922
