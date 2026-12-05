module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Hu, Chao Sun, Chen Bo, Jianzheng Wang,
   Zheming Wang, "Random Reshuffling-Based Distributed Nash Equilibrium Seeking",
   arXiv:2604.02858 (v2), https://arxiv.org/abs/2604.02858v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02858.PartialInfoEpochBound
public import Papers.arxiv_2604_02858.NetworkDisagreement
public import Papers.arxiv_2604_02858.NetworkMatrix
public import Papers.arxiv_2604_02858.ProbabilisticFiltration
public import Papers.arxiv_2604_02858.ProblemSetup

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Diminishing-Stepsize Convergence of Partial-Information Random Reshuffling

Formalizes Section 3.4 and Appendix D of `arXiv:2604.02858v2` (`autosam1.tex`) under standard
Lean axioms:

1. **Diminishing stepsize threshold (`alphaBarD`)**: defines
   $\bar{\alpha}_{\mathrm d} = \min\{\bar{\alpha}_Y, \mu / (m L^2), 1 / (2 m \mu)\}$ with
   positivity `alphaBarD_pos`.
2. **Geometric convolution sequence helpers (`tendsto_zero_geom_conv_of_tendsto_zero`,
   `summable_mul_geom_conv`)**: establishes vanishing and $\alpha_k$-weighted summability of the
   unrolled disagreement convolution bound
   $r_Y^k B_0 + D_Y \sum_{t=0}^{k-1} r_Y^{k-1-t} a_t$.
3. **Theorem 2 (`partialInfo_diminishing_convergence`)**:
   proves mean-square convergence $\mathbb{E}[\|\mathbf{x}_k - \mathbf{x}_\star\|^2] \to 0$ and
   mean-square consensus $\mathbb{E}[\|\bar{\mathbf{y}}_k\|^2] \to 0$ along Algorithm 1 iterates
   under $\sum \alpha_k = \infty$ and $\sum \alpha_k^2 < \infty$.
-/

public section

namespace Papers.arxiv_2604_02858

open Filter MeasureTheory Set Topology
open scoped Matrix

/-! ### Diminishing Stepsize Threshold -/

section StepsizeThreshold

/-- Diminishing stepsize threshold
$\bar{\alpha}_{\mathrm d} = \min\{\bar{\alpha}_Y, \mu / (m L^2), 1 / (2 m \mu)\}$. -/
noncomputable def alphaBarD (R Y : ℝ) (n m : ℕ) (q M_Y μ L : ℝ) : ℝ :=
  min (alphaBarY R Y n m q M_Y) (min (μ / ((m : ℝ) * L ^ 2)) (1 / (2 * (m : ℝ) * μ)))

/-- Definitional unfolding of `alphaBarD`. -/
theorem alphaBarD_def :
    alphaBarD = fun (R Y : ℝ) (n m : ℕ) (q M_Y μ L : ℝ) ↦
      min (alphaBarY R Y n m q M_Y) (min (μ / ((m : ℝ) * L ^ 2)) (1 / (2 * (m : ℝ) * μ))) := by
  rfl

/-- Evaluation formula for `alphaBarD`. -/
@[simp, grind =]
theorem alphaBarD_apply (R Y : ℝ) (n m : ℕ) (q M_Y μ L : ℝ) :
    alphaBarD R Y n m q M_Y μ L =
      min (alphaBarY R Y n m q M_Y) (min (μ / ((m : ℝ) * L ^ 2)) (1 / (2 * (m : ℝ) * μ))) := by
  rfl

/-- Positivity of `alphaBarD` under positive problem parameters and `0 ≤ q < 1`. -/
theorem alphaBarD_pos {R Y : ℝ} {n m : ℕ} {q M_Y μ L : ℝ} (hR : 0 < R) (hY : 0 < Y)
    (hn : 0 < n) (hm : 0 < m) (hq_nn : 0 ≤ q) (hq_lt : q < 1) (hMY : 0 < M_Y)
    (hμ : 0 < μ) (hL : 0 < L) :
    0 < alphaBarD R Y n m q M_Y μ L := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [alphaBarD_apply]
  exact lt_min (alphaBarY_pos hR hY hn hm hq_nn hq_lt hMY)
    (lt_min (by positivity) (by positivity))

end StepsizeThreshold

/-! ### Deterministic Geometric Convolution Sequence Helpers (Appendix D) -/

section SequenceHelpers

/-- If `0 ≤ r_Y < 1`, `0 ≤ B₀`, `0 ≤ D_Y`, and `0 ≤ a k → 0`, then the unrolled geometric
convolution `r_Y ^ k * B₀ + D_Y * ∑ t < k, r_Y ^ (k - 1 - t) * a t` tends to `0`. -/
theorem tendsto_zero_geom_conv_of_tendsto_zero {r_Y B₀ D_Y : ℝ} {a : ℕ → ℝ}
    (hr_nn : 0 ≤ r_Y) (hr_lt : r_Y < 1) (hB₀ : 0 ≤ B₀) (hDY : 0 ≤ D_Y)
    (ha_nn : ∀ k, 0 ≤ a k) (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun k ↦ r_Y ^ k * B₀ + D_Y * ∑ t ∈ Finset.range k, r_Y ^ (k - 1 - t) * a t)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1r : 0 < 1 - r_Y := sub_pos.mpr hr_lt
  have hB_lim : Filter.Tendsto (fun k ↦ r_Y ^ k * B₀) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const B₀
  obtain ⟨K_b, hK_b⟩ := Metric.tendsto_atTop.mp hB_lim (ε / 2) (by positivity)
  set δ : ℝ := (1 - r_Y) * ε / (4 * (D_Y + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp ha_lim δ hδ_pos
  set M : ℝ := ∑ t ∈ Finset.range K₀, a t
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun t _ ↦ ha_nn t
  have hM_lim : Filter.Tendsto (fun j ↦ D_Y * r_Y ^ j * M) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun j ↦ r_Y ^ j) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
    simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hpow).mul_const M
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hM_lim (ε / 4) (by positivity)
  refine ⟨max K_b (K₀ + K₁), fun k hk ↦ ?_⟩
  have hk_b : K_b ≤ k := (le_max_left _ _).trans hk
  have hk_01 : K₀ + K₁ ≤ k := (le_max_right _ _).trans hk
  have hk_0 : K₀ ≤ k := by omega
  have hk_1 : K₁ ≤ k - K₀ := by omega
  have h_sum_nn : 0 ≤ ∑ t ∈ Finset.range k, r_Y ^ (k - 1 - t) * a t :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hr_nn _) (ha_nn t)
  have h_nn : 0 ≤ r_Y ^ k * B₀ + D_Y * ∑ t ∈ Finset.range k, r_Y ^ (k - 1 - t) * a t :=
    add_nonneg (mul_nonneg (pow_nonneg hr_nn k) hB₀) (mul_nonneg hDY h_sum_nn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nn]
  have h_b : r_Y ^ k * B₀ < ε / 2 := by
    have hkb := hK_b k hk_b
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr_nn k) hB₀)] at hkb
    exact hkb
  have h_head : D_Y * ∑ t ∈ Finset.range K₀, r_Y ^ (k - 1 - t) * a t < ε / 4 := by
    have hpow_le : ∀ t ∈ Finset.range K₀, r_Y ^ (k - 1 - t) * a t ≤ r_Y ^ (k - K₀) * a t := by
      intro t ht
      have ht_lt : t < K₀ := Finset.mem_range.mp ht
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hr_nn hr_lt.le (by omega)) (ha_nn t)
    have hsum_le : ∑ t ∈ Finset.range K₀, r_Y ^ (k - 1 - t) * a t ≤ r_Y ^ (k - K₀) * M := by
      calc ∑ t ∈ Finset.range K₀, r_Y ^ (k - 1 - t) * a t
          ≤ ∑ t ∈ Finset.range K₀, r_Y ^ (k - K₀) * a t := Finset.sum_le_sum hpow_le
        _ = r_Y ^ (k - K₀) * M := (Finset.mul_sum _ _ _).symm
    have hM_lt := hK₁ (k - K₀) hk_1
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (mul_nonneg hDY (pow_nonneg hr_nn _)) hM_nn)] at hM_lt
    calc D_Y * ∑ t ∈ Finset.range K₀, r_Y ^ (k - 1 - t) * a t
        ≤ D_Y * (r_Y ^ (k - K₀) * M) := mul_le_mul_of_nonneg_left hsum_le hDY
      _ = D_Y * r_Y ^ (k - K₀) * M := by ring
      _ < ε / 4 := hM_lt
  have h_tail : D_Y * ∑ t ∈ Finset.Ico K₀ k, r_Y ^ (k - 1 - t) * a t ≤ ε / 4 := by
    have hterm_le : ∀ t ∈ Finset.Ico K₀ k, r_Y ^ (k - 1 - t) * a t ≤ r_Y ^ (k - 1 - t) * δ := by
      intro t ht
      have ha_t := hK₀ t (Finset.mem_Ico.mp ht).1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn t)] at ha_t
      exact mul_le_mul_of_nonneg_left ha_t.le (pow_nonneg hr_nn _)
    have hgeom : ∑ t ∈ Finset.Ico K₀ k, r_Y ^ (k - 1 - t) ≤ 1 / (1 - r_Y) := by
      have hsub : Finset.Ico K₀ k ⊆ Finset.range k := fun t ht ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
      calc ∑ t ∈ Finset.Ico K₀ k, r_Y ^ (k - 1 - t)
          ≤ ∑ t ∈ Finset.range k, r_Y ^ (k - 1 - t) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr_nn _
        _ = ∑ j ∈ Finset.range k, r_Y ^ j := Finset.sum_range_reflect (fun j ↦ r_Y ^ j) k
        _ = (1 - r_Y ^ k) / (1 - r_Y) := by
            rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq (1 - r_Y ^ k) (1 - r_Y)]; simp [neg_sub]
        _ ≤ 1 / (1 - r_Y) :=
            div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_nn k)) h1r.le
    have h1r_ne : 1 - r_Y ≠ 0 := h1r.ne'
    have hDY_div : D_Y / (D_Y + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc D_Y * ∑ t ∈ Finset.Ico K₀ k, r_Y ^ (k - 1 - t) * a t
        ≤ D_Y * ∑ t ∈ Finset.Ico K₀ k, r_Y ^ (k - 1 - t) * δ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) hDY
      _ = D_Y * ((∑ t ∈ Finset.Ico K₀ k, r_Y ^ (k - 1 - t)) * δ) := by
          rw [← Finset.sum_mul]
      _ ≤ D_Y * ((1 / (1 - r_Y)) * δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom hδ_pos.le) hDY
      _ = (D_Y / (D_Y + 1)) * (ε / 4) := by dsimp only [δ]; field_simp
      _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hDY_div (by positivity)
      _ = ε / 4 := one_mul _
  have hsplit : ∑ t ∈ Finset.range k, r_Y ^ (k - 1 - t) * a t =
      ∑ t ∈ Finset.range K₀, r_Y ^ (k - 1 - t) * a t +
        ∑ t ∈ Finset.Ico K₀ k, r_Y ^ (k - 1 - t) * a t :=
    (Finset.sum_range_add_sum_Ico _ hk_0).symm
  rw [hsplit, mul_add]
  linarith

/-- If `0 ≤ r_Y < 1`, `0 ≤ B₀`, `0 ≤ D_Y`, `0 ≤ α k ≤ α_bar`, and `∑ α k ^ 2 < ∞`, then
`α k * (r_Y ^ k * B₀ + D_Y * ∑ t < k, r_Y ^ (k - 1 - t) * α t ^ 2)` is summable. -/
theorem summable_mul_geom_conv {r_Y B₀ D_Y α_bar : ℝ} {α : ℕ → ℝ}
    (hr_nn : 0 ≤ r_Y) (hr_lt : r_Y < 1) (hB₀ : 0 ≤ B₀) (hDY : 0 ≤ D_Y)
    (hα_nn : ∀ k, 0 ≤ α k) (hα_le : ∀ k, α k ≤ α_bar) (hα_sq : Summable (fun k ↦ α k ^ 2)) :
    Summable (fun k ↦ α k *
      (r_Y ^ k * B₀ + D_Y * ∑ t ∈ Finset.range k, r_Y ^ (k - 1 - t) * α t ^ 2)) := by
  have hαbar_nn : 0 ≤ α_bar := (hα_nn 0).trans (hα_le 0)
  have h1r : 0 < 1 - r_Y := sub_pos.mpr hr_lt
  have hsum1 : Summable (fun k ↦ α k * (r_Y ^ k * B₀)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hα_nn k) (mul_nonneg (pow_nonneg hr_nn k) hB₀)) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left (α_bar * B₀))
    calc α k * (r_Y ^ k * B₀)
        ≤ α_bar * (r_Y ^ k * B₀) :=
          mul_le_mul_of_nonneg_right (hα_le k) (mul_nonneg (pow_nonneg hr_nn k) hB₀)
      _ = α_bar * B₀ * r_Y ^ k := by ring
  have hsum2 : Summable
      (fun k ↦ α k * (D_Y * ∑ t ∈ Finset.range k, r_Y ^ (k - 1 - t) * α t ^ 2)) := by
    refine summable_of_sum_range_le (c := (D_Y * α_bar / (1 - r_Y)) * ∑' t, α t ^ 2)
      (fun k ↦ mul_nonneg (hα_nn k) (mul_nonneg hDY
        (Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hr_nn _) (sq_nonneg _))))
      (fun N ↦ ?_)
    have h_step1 : ∑ k ∈ Finset.range N,
          α k * (D_Y * ∑ t ∈ Finset.range k, r_Y ^ (k - 1 - t) * α t ^ 2) ≤
        ∑ k ∈ Finset.range N,
          D_Y * α_bar * ∑ t ∈ Finset.range k, r_Y ^ (k - 1 - t) * α t ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hs_nn : 0 ≤ ∑ t ∈ Finset.range k, r_Y ^ (k - 1 - t) * α t ^ 2 :=
        Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hr_nn _) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right (hα_le k) (mul_nonneg hDY hs_nn)).trans_eq (by ring)
    have h_swap :
        ∑ k ∈ Finset.range N, D_Y * α_bar * ∑ t ∈ Finset.range k, r_Y ^ (k - 1 - t) * α t ^ 2 =
        ∑ t ∈ Finset.range N,
          D_Y * α_bar * (∑ k ∈ Finset.Ico (t + 1) N, r_Y ^ (k - 1 - t)) * α t ^ 2 := by
      have h_inner : ∀ k ∈ Finset.range N,
          D_Y * α_bar * ∑ t ∈ Finset.range k, r_Y ^ (k - 1 - t) * α t ^ 2 =
          ∑ t ∈ Finset.range N,
            if t < k then D_Y * α_bar * (r_Y ^ (k - 1 - t) * α t ^ 2) else 0 := by
        intro k hk
        have hkN : k < N := Finset.mem_range.mp hk
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext t; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl h_inner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_filter]
      have hflt : (Finset.range N).filter (t < ·) = Finset.Ico (t + 1) N := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hflt, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h_geom_le : ∀ t : ℕ, ∑ k ∈ Finset.Ico (t + 1) N, r_Y ^ (k - 1 - t) ≤ 1 / (1 - r_Y) := by
      intro t
      rw [Finset.sum_Ico_eq_sum_range]
      have hsub : ∀ j, r_Y ^ (t + 1 + j - 1 - t) = r_Y ^ j := fun j ↦ by
        rw [show t + 1 + j - 1 - t = j by omega]
      simp_rw [hsub]
      rw [← consensusSm_eq_sum_range _ hr_lt.ne, consensusSm_apply]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_nn _)) h1r.le
    calc ∑ k ∈ Finset.range N,
          α k * (D_Y * ∑ t ∈ Finset.range k, r_Y ^ (k - 1 - t) * α t ^ 2)
        ≤ ∑ t ∈ Finset.range N,
            D_Y * α_bar * (∑ k ∈ Finset.Ico (t + 1) N, r_Y ^ (k - 1 - t)) * α t ^ 2 :=
          h_step1.trans_eq h_swap
      _ ≤ ∑ t ∈ Finset.range N, D_Y * α_bar * (1 / (1 - r_Y)) * α t ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (h_geom_le t) (mul_nonneg hDY hαbar_nn)) (sq_nonneg _)
      _ = (D_Y * α_bar / (1 - r_Y)) * ∑ t ∈ Finset.range N, α t ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ ≤ (D_Y * α_bar / (1 - r_Y)) * ∑' t, α t ^ 2 :=
          mul_le_mul_of_nonneg_left
            (hα_sq.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _) (by positivity)
  simpa only [mul_add] using hsum1.add hsum2

end SequenceHelpers

/-! ### Theorem 2: Mean-Square Convergence with Diminishing Stepsizes -/

section Theorem2

/-- **Theorem 2 (`\label{thm:partial_diminishing}`, diminishing-stepsize mean-square convergence)**:
under compact convex action sets, differentiable/convex unilateral costs, $\mu$-strong
monotonicity of `pseudoGrad f`, local Lipschitzness and boundedness of component and estimate
pseudo-gradients, uniform $q$-contractive consensus stepsizes `w`, and diminishing stepsizes
`0 < α k ≤ alphaBarD R Y n m q (G_R + max L_x L_y * Y) μ (max L_x L_y)` satisfying
`¬ Summable α` and `Summable (fun k ↦ α k ^ 2)`, both the expected squared decision error
`𝔼[‖x_k - xStar‖ ^ 2]` and the expected squared disagreement error
`𝔼[‖disagreement y_k x_k‖ ^ 2]` converge to `0` as `k → ∞`. -/
theorem partialInfo_diminishing_convergence {n m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin n) (Fin n) ℝ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {f : Fin n → Fin m → (Fin n → ℝ) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ jointActionSet Ω)
    (hnash : GameTheory.IsNashEquilibriumOn Ω (fun i y ↦ -avgCost f i y) (WithLp.ofLp xStar))
    (hdiff : ∀ i ℓ, DifferentiableAt ℝ (unilateralCost f i ℓ (WithLp.ofLp xStar)) (xStar i))
    (hconv_cost : ∀ i ℓ, ConvexOn ℝ (Ω i) (unilateralCost f i ℓ (WithLp.ofLp xStar)))
    {R Y μ L_x L_y G_R : ℝ} (hR : 0 ≤ R) (hLx : 0 ≤ L_x) (hLy : 0 ≤ L_y)
    (hG_nn : 0 ≤ G_R) (hμ : 0 < μ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (jointActionSet Ω) μ (pseudoGrad f))
    (hlip_x : ∀ q : Fin n → Fin m, ∀ x ∈ localActionSet Ω R, ∀ z ∈ localActionSet Ω R,
      ‖compPseudoGrad f q x - compPseudoGrad f q z‖ ≤ L_x * ‖x - z‖)
    (hlip_y : ∀ q : Fin n → Fin m, ∀ y₁ ∈ localEstSet Ω R Y, ∀ y₂ ∈ localEstSet Ω R Y,
      ‖estPseudoGrad (partialGrad f) q y₁ - estPseudoGrad (partialGrad f) q y₂‖ ≤
        L_y * ‖y₁ - y₂‖)
    (hG : ∀ q : Fin n → Fin m, ∀ x ∈ localActionSet Ω R, ‖compPseudoGrad f q x‖ ≤ G_R)
    {q : ℝ} (hq_nn : 0 ≤ q) (hq_lt : q < 1) (α w : ℕ → ℝ)
    (hcontr : ∀ j, ∀ v : EuclideanSpace ℝ (Fin n × Fin n),
      ‖v - w j • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖)
    (hα_pos : ∀ k, 0 < α k)
    (hα_le : ∀ k, α k ≤ alphaBarD R Y n m q (G_R + max L_x L_y * Y) μ (max L_x L_y))
    (hα_ns : ¬ Summable α) (hα_sq : Summable (fun k ↦ α k ^ 2))
    {x₀ : EuclideanSpace ℝ (Fin n)} {y₀ : EuclideanSpace ℝ (Fin n × Fin n)}
    (hx₀ : x₀ ∈ jointActionSet Ω) (hy₀ : ‖disagreement y₀ x₀‖ ≤ Y) :
    let iter := fun j (ω : CanonProbSpace n m) ↦ partialInfoIterates A Ω hne hcomp hconv
      (partialGrad f) (fun i ↦ canonEpochPerm n m i ω) α w (x₀, y₀) j
    Filter.Tendsto (fun k ↦ ∫ ω, ‖(iter k ω).1 - xStar‖ ^ 2 ∂canonProbMeasure n m)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ ∫ ω, ‖disagreement (iter k ω).2 (iter k ω).1‖ ^ 2 ∂canonProbMeasure n m)
      Filter.atTop (nhds 0) := by
  intro iter
  let L := max L_x L_y
  let M_Y := G_R + L * Y
  let s := consensusS q
  let c_Y := consensusCY n q M_Y
  let S_m := consensusSm m s
  let T_m := consensusTm m s
  let r_Y := consensusRY m s
  let D_Y := consensusDY n m s c_Y M_Y
  let C_e := epochDecisionCE m L M_Y c_Y T_m
  let C_b := epochDecisionCB m L S_m
  let α_bar := alphaBarD R Y n m q M_Y μ L
  let A_seq : ℕ → ℝ := fun k ↦ ∫ ω, ‖(iter k ω).1 - xStar‖ ^ 2 ∂canonProbMeasure n m
  let B_seq : ℕ → ℝ := fun k ↦
    ∫ ω, ‖disagreement (iter k ω).2 (iter k ω).1‖ ^ 2 ∂canonProbMeasure n m
  have hY : 0 ≤ Y := (norm_nonneg (disagreement y₀ x₀)).trans hy₀
  have hL_nn : 0 ≤ L := le_trans hLx (le_max_left L_x L_y)
  have hs_ico := consensusS_mem_Ico hq_nn hq_lt
  have hs_nn : 0 ≤ s := by linarith [hs_ico.1]
  have hs_lt : s < 1 := hs_ico.2
  have hr_nn : 0 ≤ r_Y := (consensusRY_pos m hs_nn).le
  have hr_lt : r_Y < 1 := consensusRY_lt_one hm hs_nn hs_lt
  have hcY_nn : 0 ≤ c_Y := consensusCY_nonneg n hq_nn hq_lt M_Y
  have hDY_nn : 0 ≤ D_Y := consensusDY_nonneg n m hs_nn hs_lt hcY_nn M_Y
  have hSm_nn : 0 ≤ S_m := consensusSm_nonneg m hs_nn hs_lt
  have hTm_nn : 0 ≤ T_m := consensusTm_nonneg m hs_nn
  have hCe_nn : 0 ≤ C_e := epochDecisionCE_nonneg m L M_Y hcY_nn hTm_nn
  have hCb_nn : 0 ≤ C_b := epochDecisionCB_nonneg m L hSm_nn
  have hα_nn : ∀ k, 0 ≤ α k := fun k ↦ (hα_pos k).le
  have hα_barY : ∀ k, α k ≤ alphaBarY R Y n m q M_Y := fun k ↦
    (hα_le k).trans (by rw [alphaBarD_apply]; exact min_le_left _ _)
  have hα_contr_le : ∀ k, α k ≤ min (alphaBarY R Y n m q M_Y)
      (min (μ / ((m : ℝ) * L ^ 2)) (1 / (2 * (m : ℝ) * μ))) := fun k ↦ by
    simpa only [alphaBarD_apply] using hα_le k
  have hA_nn : ∀ k, 0 ≤ A_seq k := fun k ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : ∀ k, 0 ≤ B_seq k := fun k ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hB_rec : ∀ k, B_seq (k + 1) ≤ r_Y * B_seq k + D_Y * α k ^ 2 := fun k ↦
    partialInfo_canon_disagreement_recursion hm hne hcomp hconv hR hG_nn hLy hG hlip_y
      hq_nn hq_lt α w hα_nn hα_barY hcontr hx₀ hy₀ k
  have hB_unroll : ∀ k, B_seq k ≤
      r_Y ^ k * B_seq 0 + D_Y * ∑ t ∈ Finset.range k, r_Y ^ (k - 1 - t) * α t ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul := mul_le_mul_of_nonneg_left ih hr_nn
      have hsplit : ∑ t ∈ Finset.range (k + 1), r_Y ^ (k + 1 - 1 - t) * α t ^ 2 =
          r_Y * (∑ t ∈ Finset.range k, r_Y ^ (k - 1 - t) * α t ^ 2) + α k ^ 2 := by
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
          Finset.mul_sum]
        refine congrArg (· + α k ^ 2) (Finset.sum_congr rfl fun t ht ↦ ?_)
        have ht_lt : t < k := Finset.mem_range.mp ht
        rw [show k - t = (k - 1 - t) + 1 by omega, pow_succ', mul_assoc]
      calc B_seq (k + 1) ≤ r_Y * B_seq k + D_Y * α k ^ 2 := hB_rec k
        _ ≤ r_Y * (r_Y ^ k * B_seq 0 +
              D_Y * ∑ t ∈ Finset.range k, r_Y ^ (k - 1 - t) * α t ^ 2) + D_Y * α k ^ 2 :=
            add_le_add hmul le_rfl
        _ = r_Y ^ (k + 1) * B_seq 0 +
              D_Y * ∑ t ∈ Finset.range (k + 1), r_Y ^ (k + 1 - 1 - t) * α t ^ 2 := by
            rw [hsplit, pow_succ']; ring
  have hB_upper_lim := tendsto_zero_geom_conv_of_tendsto_zero hr_nn hr_lt (hB_nn 0) hDY_nn
    (fun k ↦ sq_nonneg (α k)) hα_sq.tendsto_atTop_zero
  have hB_lim : Filter.Tendsto B_seq Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_upper_lim hB_nn hB_unroll
  have hαB_sum : Summable (fun k ↦ α k * B_seq k) := by
    have hsum_ub := summable_mul_geom_conv hr_nn hr_lt (hB_nn 0) hDY_nn hα_nn hα_le hα_sq
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hα_nn k) (hB_nn k)) (fun k ↦ ?_) hsum_ub
    exact mul_le_mul_of_nonneg_left (hB_unroll k) (hα_nn k)
  have hα_cube_sum : Summable (fun k ↦ α k ^ 3) := by
    refine Summable.of_nonneg_of_le (fun k ↦ pow_nonneg (hα_nn k) 3) (fun k ↦ ?_)
      (hα_sq.mul_left α_bar)
    calc α k ^ 3 = α k * α k ^ 2 := by ring
      _ ≤ α_bar * α k ^ 2 := mul_le_mul_of_nonneg_right (hα_le k) (sq_nonneg _)
  let d_e : ℝ := 2 * C_e / ((m : ℝ) * μ)
  let d_b : ℝ := 2 * C_b / ((m : ℝ) * μ)
  let ε : ℕ → ℝ := fun k ↦ d_e * α k ^ 3 + d_b * α k * B_seq k
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hde_nn : 0 ≤ d_e := by dsimp only [d_e]; positivity
  have hdb_nn : 0 ≤ d_b := by dsimp only [d_b]; positivity
  have hε_nn : ∀ k, 0 ≤ ε k := fun k ↦
    add_nonneg (mul_nonneg hde_nn (pow_nonneg (hα_nn k) 3))
      (mul_nonneg (mul_nonneg hdb_nn (hα_nn k)) (hB_nn k))
  have hε_sum : Summable ε :=
    (hα_cube_sum.mul_left d_e).add
      ((hαB_sum.mul_left d_b).congr fun k ↦ (mul_assoc d_b (α k) (B_seq k)).symm)
  have hA_rec : ∀ k, A_seq (k + 1) ≤ A_seq k - ((m : ℝ) * μ / 2) * α k * A_seq k + ε k := by
    intro k
    have hact := partialInfo_oneEpoch_action_contraction hm hne hcomp hconv hxStar hnash hdiff
      hconv_cost hR hLx hLy hG_nn hstrong hlip_x hlip_y hG hμ hq_nn hq_lt α w hα_nn hα_barY
      hcontr hx₀ hy₀ k (hα_pos k) (hα_contr_le k)
    dsimp only at hact
    exact hact.trans_eq (by dsimp only [d_e, d_b, ε, C_e, C_b, S_m, T_m, c_Y, s, M_Y, L]; ring)
  have hcx_pos : 0 < (m : ℝ) * μ / 2 := by positivity
  have hA_lim : Filter.Tendsto A_seq Filter.atTop (nhds 0) :=
    tendsto_zero_of_det_rs_contraction hA_nn hcx_pos hα_nn hα_ns hε_nn hε_sum hA_rec
  exact ⟨hA_lim, hB_lim⟩

end Theorem2

end Papers.arxiv_2604_02858
