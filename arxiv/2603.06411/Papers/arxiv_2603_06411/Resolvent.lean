module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Hayat, Nathan Lichtlé, "Exponential
   stability of the linearized viscous Saint-Venant equations using a quadratic Lyapunov
   function", arXiv:2603.06411 (v1), https://arxiv.org/abs/2603.06411v1, DOI:
   https://doi.org/10.1109/TAC.2025.3644127. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06411.Operator

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resolvent Boundary Value Problem and Dense Range of `λ I - 𝒜`

This module formalizes Appendix D, property `(iii)` of
Hayat–Lichtlé (`arXiv:2603.06411v1`): for every `λ > 0`, the resolvent boundary-value problem
`(λ I - 𝒜)(h, v) = (f₁, f₂)` on `[0, L]` with linearized boundary conditions
`v(0) = -b₀ h(0)`, `v_x(0) = 0`, `v(L) = b₁ h(L) + μ c₁ v_x(L)` is rewritten as a `3 × 3`
first-order linear ODE system for `X(x) = (h(x), v_x(x), v(x))ᵀ`, solved globally on `[0, L]`
via Picard–Lindelöf iteration and 1D boundary shooting (using dissipativity of `𝒜` with respect
to `Q` to exclude nontrivial homogeneous solutions), and used to show that `Range(λ I - 𝒜)` is
dense in `L²((0, L); ℝ²)`.

## Main declarations

* `linResolventMatrix`, `linResolventForcing`: `3 × 3` first-order linear ODE coefficient matrix
  and forcing vector equivalent to `(λ I - 𝒜)(h, v) = (f₁, f₂)`.
* `exists_classical_resolvent_of_contDiff`: classical `C²` solvability of `(λ I - 𝒜) u = f` for
  smooth forcings `f = (f₁, f₂)`.
* `denseRange_subScalar_linSpatialOperator`: density of `Range(λ I - 𝒜)` in `L²((0, L); ℝ²)`
  for every `λ > 0` (Appendix D, `(iii)`).

## Source correspondence

* Appendix D, property `(iii)` and Equations (71)–(81).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix ENNReal NNReal Topology ContDiff Matrix.Norms.Elementwise

namespace Papers.arxiv_2603_06411

/-! ## `3 × 3` First-Order Linear Resolvent ODE System -/

/-- First-order `3 × 3` system matrix `ℳ(x)` for `X(x) = (h(x), v_x(x), v(x))ᵀ` representing the
homogeneous resolvent equation `(λ I - 𝒜)(h, v) = 0` when `V*(x) ≠ 0` and `μ ≠ 0`. -/
def linResolventMatrix (lam g κ μ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let m00 := -(deriv Vstar x + lam) / Vstar x
  let m01 := -Hstar x / Vstar x
  let m02 := -deriv Hstar x / Vstar x
  let b10 := (linMatrixB g μ Hstar Vstar x) 1 0
  let b11 := (linMatrixB g μ Hstar Vstar x) 1 1
  let c10 := (linMatrixC κ μ Hstar Vstar x) 1 0
  let c11 := (linMatrixC κ μ Hstar Vstar x) 1 1
  !![m00, m01, m02;
     (b10 * m00 + c10) / (4 * μ), (b10 * m01 + b11) / (4 * μ),
       (b10 * m02 + c11 + lam) / (4 * μ);
     0, 1, 0]

/-- Inhomogeneous forcing vector `ℱ(x)` for `X(x) = (h(x), v_x(x), v(x))ᵀ` corresponding to
`(λ I - 𝒜)(h, v) = (f₁, f₂)`. -/
def linResolventForcing (g μ : ℝ) (Hstar Vstar f₁ f₂ : ℝ → ℝ) (x : ℝ) : Fin 3 → ℝ :=
  let b10 := (linMatrixB g μ Hstar Vstar x) 1 0
  ![f₁ x / Vstar x, (b10 * (f₁ x / Vstar x) - f₂ x) / (4 * μ), 0]

private lemma resolvent_pointwise_of_ode {lam g κ μ : ℝ} {Hstar Vstar f₁ f₂ h v : ℝ → ℝ} {x : ℝ}
    (hμ : μ ≠ 0) (hVx : Vstar x ≠ 0) (hH : Hstar x ≠ 0)
    (hdh : deriv h x =
      ((linResolventMatrix lam g κ μ Hstar Vstar x).mulVec ![h x, deriv v x, v x] +
        linResolventForcing g μ Hstar Vstar f₁ f₂ x) 0)
    (hddv : deriv (deriv v) x =
      ((linResolventMatrix lam g κ μ Hstar Vstar x).mulVec ![h x, deriv v x, v x] +
        linResolventForcing g μ Hstar Vstar f₁ f₂ x) 1) :
    lam • ![h x, v x] - (linDifferentialExpr g κ μ Hstar Vstar h v x).ofLp = ![f₁ x, f₂ x] := by
  ext i
  match i with
  | 0 =>
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      linDifferentialExpr_def, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      linMatrixA_def, linMatrixB_def, linMatrixC_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at *
    simp only [linResolventMatrix, linResolventForcing, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hdh
    rw [hdh]
    field_simp [hVx]
    ring
  | 1 =>
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      linDifferentialExpr_def, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      linMatrixA_def, linMatrixB_def, linMatrixC_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at *
    simp only [linResolventMatrix, linResolventForcing, Fin.sum_univ_three, linMatrixB_def,
      linMatrixC_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one] at hdh hddv
    rw [hddv, hdh]
    repeat rw [frictionTerm_def]
    field_simp [hμ, hVx, hH]
    ring

/-! ## Global Existence and `C²` Regularity for `3 × 3` Linear ODEs on `[a, b]` -/

private lemma exists_linear_ode_step {ℳ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {ℱ : ℝ → (Fin 3 → ℝ)} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hℳ_cont : ContinuousOn ℳ (Icc t₀ t₁)) (hℱ_cont : ContinuousOn ℱ (Icc t₀ t₁))
    {M_op M_F : ℝ≥0}
    (hℳ_bd : ∀ t ∈ Icc t₀ t₁, ∀ X : Fin 3 → ℝ, ‖(ℳ t).mulVec X‖ ≤ M_op * ‖X‖)
    (hℱ_bd : ∀ t ∈ Icc t₀ t₁, ‖ℱ t‖ ≤ M_F)
    (hstep : (M_op : ℝ) * (t₁ - t₀) ≤ 1 / 2)
    (X₀ : Fin 3 → ℝ) :
    ∃ α : ℝ → (Fin 3 → ℝ), α t₀ = X₀ ∧
      ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt α ((ℳ t).mulVec (α t) + ℱ t) (Icc t₀ t₁) t := by
  let f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t X ↦ (ℳ t).mulVec X + ℱ t
  let a_real : ℝ := 2 * ((M_op : ℝ) * ‖X₀‖ + M_F) * (t₁ - t₀) + 1
  have ha_pos : 0 < a_real := by dsimp [a_real]; positivity
  let a : ℝ≥0 := ⟨a_real, ha_pos.le⟩
  let L_real : ℝ := (M_op : ℝ) * (‖X₀‖ + a_real) + M_F
  have hL_nn : 0 ≤ L_real := by dsimp [L_real]; positivity
  let L_bound : ℝ≥0 := ⟨L_real, hL_nn⟩
  have hPL : IsPicardLindelof f ⟨t₀, ⟨le_rfl, ht⟩⟩ X₀ a 0 L_bound M_op := by
    refine
      { lipschitzOnWith := fun t ht_mem ↦ ?_
        continuousOn := fun X _ ↦ ?_
        norm_le := fun t ht_mem X hX ↦ ?_
        mul_max_le := ?_ }
    · rw [lipschitzOnWith_iff_norm_sub_le]
      intro X _ Y _
      have hsub : f t X - f t Y = (ℳ t).mulVec (X - Y) := by
        dsimp [f]
        rw [Matrix.mulVec_sub]
        abel
      rw [hsub]
      exact hℳ_bd t ht_mem (X - Y)
    · have hmv : ContinuousOn (fun t ↦ (ℳ t).mulVec X) (Icc t₀ t₁) := by
        rw [continuousOn_pi]
        intro i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have hcomp : ∀ j : Fin 3, ContinuousOn (fun t ↦ ℳ t i j * X j) (Icc t₀ t₁) := fun j ↦
          ((continuous_apply j).comp_continuousOn
            ((continuous_apply i).comp_continuousOn hℳ_cont)).mul continuousOn_const
        exact ((hcomp 0).add (hcomp 1)).add (hcomp 2)
      exact hmv.add hℱ_cont
    · rw [Metric.mem_closedBall, dist_eq_norm] at hX
      change ‖X - X₀‖ ≤ a_real at hX
      have hX_norm : ‖X‖ ≤ ‖X₀‖ + a_real := by
        have := norm_sub_norm_le X X₀
        linarith
      calc ‖f t X‖ ≤ ‖(ℳ t).mulVec X‖ + ‖ℱ t‖ := norm_add_le _ _
        _ ≤ M_op * ‖X‖ + M_F := add_le_add (hℳ_bd t ht_mem X) (hℱ_bd t ht_mem)
        _ ≤ (M_op : ℝ) * (‖X₀‖ + a_real) + M_F := by gcongr
        _ = L_bound := rfl
    · have hmax : max (t₁ - t₀) (t₀ - t₀) = t₁ - t₀ := by
        rw [sub_self, max_eq_left (sub_nonneg.mpr ht)]
      rw [hmax, NNReal.coe_zero, sub_zero]
      change L_real * (t₁ - t₀) ≤ a_real
      have hmul : (M_op : ℝ) * a_real * (t₁ - t₀) ≤ (1 / 2) * a_real := by
        calc (M_op : ℝ) * a_real * (t₁ - t₀) = ((M_op : ℝ) * (t₁ - t₀)) * a_real := by ring
          _ ≤ (1 / 2) * a_real := mul_le_mul_of_nonneg_right hstep ha_pos.le
      dsimp [L_real, a_real] at hmul ⊢
      linarith
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private lemma exists_linear_ode_forward {ℳ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {ℱ : ℝ → (Fin 3 → ℝ)} {t₀ b : ℝ} (ht : t₀ ≤ b)
    (hℳ_cont : ContinuousOn ℳ (Icc t₀ b)) (hℱ_cont : ContinuousOn ℱ (Icc t₀ b))
    (X₀ : Fin 3 → ℝ) :
    ∃ α : ℝ → (Fin 3 → ℝ), α t₀ = X₀ ∧
      ∀ t ∈ Icc t₀ b, HasDerivWithinAt α ((ℳ t).mulVec (α t) + ℱ t) (Icc t₀ b) t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · refine ⟨fun _ ↦ X₀, rfl, fun t ht_mem ↦ ?_⟩
    have : t = t₀ := le_antisymm ht_mem.2 ht_mem.1
    rw [this, Icc_self, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton, tendsto_pure_left]
    simp only [sub_self, inv_zero, zero_smul, norm_zero, zero_mul]
    exact fun _ hs ↦ mem_of_mem_nhds hs
  · obtain ⟨B_m, hB_m⟩ := isCompact_Icc.exists_bound_of_continuousOn hℳ_cont
    obtain ⟨B_f, hB_f⟩ := isCompact_Icc.exists_bound_of_continuousOn hℱ_cont
    let M_op_r : ℝ := 3 * max B_m 1
    have hM_op_pos : 0 < M_op_r := by dsimp [M_op_r]; positivity
    let M_op : ℝ≥0 := ⟨M_op_r, hM_op_pos.le⟩
    let M_F_r : ℝ := max B_f 0
    let M_F : ℝ≥0 := ⟨M_F_r, le_max_right B_f 0⟩
    have hℳ_bd : ∀ t ∈ Icc t₀ b, ∀ X : Fin 3 → ℝ, ‖(ℳ t).mulVec X‖ ≤ M_op * ‖X‖ := by
      intro t ht_mem X
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      simp only [Matrix.mulVec, dotProduct]
      calc ‖∑ j : Fin 3, ℳ t i j * X j‖
          ≤ ∑ j : Fin 3, ‖ℳ t i j * X j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, (max B_m 1) * ‖X‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul]
            have hij : ‖ℳ t i j‖ ≤ max B_m 1 := by
              calc ‖ℳ t i j‖ ≤ ‖ℳ t i‖ := norm_le_pi_norm (ℳ t i) j
                _ ≤ ‖ℳ t‖ := norm_le_pi_norm (ℳ t) i
                _ ≤ B_m := hB_m t ht_mem
                _ ≤ max B_m 1 := le_max_left B_m 1
            have hXj : ‖X j‖ ≤ ‖X‖ := norm_le_pi_norm X j
            exact mul_le_mul hij hXj (norm_nonneg _) (by positivity)
        _ = (M_op : ℝ) * ‖X‖ := by
            change ∑ _j : Fin 3, (max B_m 1) * ‖X‖ = M_op_r * ‖X‖
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_ofNat, M_op_r]
            ring
    have hℱ_bd : ∀ t ∈ Icc t₀ b, ‖ℱ t‖ ≤ M_F := fun t ht_mem ↦
      (hB_f t ht_mem).trans (le_max_left B_f 0)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M_op_r * (b - t₀))
    have hN_pos : 0 < N := by
      by_contra h0
      push Not at h0
      have : N = 0 := Nat.eq_zero_of_le_zero h0
      subst this
      simp only [Nat.cast_zero] at hN
      linarith [show 0 < 2 * M_op_r * (b - t₀) by positivity]
    let δ : ℝ := (b - t₀) / (N : ℝ)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hN_pos)
    have hstep : (M_op : ℝ) * δ ≤ 1 / 2 := by
      change M_op_r * ((b - t₀) / (N : ℝ)) ≤ 1 / 2
      rw [mul_div_assoc', div_le_div_iff₀ (Nat.cast_pos.mpr hN_pos) (by norm_num : (0 : ℝ) < 2)]
      linarith
    let pt : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * δ
    have hpt0 : pt 0 = t₀ := by simp [pt]
    have hptN : pt N = b := by
      dsimp [pt, δ]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')]
      ring
    have hpt_ge : ∀ k : ℕ, t₀ ≤ pt k := fun k ↦ by
      dsimp [pt]
      linarith [show (0 : ℝ) ≤ (k : ℝ) * δ by positivity]
    have hpt_mono : ∀ k : ℕ, pt k ≤ pt (k + 1) := fun k ↦ by
      dsimp [pt]; push_cast; linarith
    have hpt_sub : ∀ k : ℕ, pt (k + 1) - pt k = δ := fun k ↦ by
      dsimp [pt]; push_cast; ring
    have hpt_in : ∀ k ≤ N, Icc t₀ (pt k) ⊆ Icc t₀ b := by
      intro k hk
      refine Icc_subset_Icc_right ?_
      rw [← hptN]
      dsimp [pt]
      gcongr
    have hind : ∀ k ≤ N, ∃ α : ℝ → (Fin 3 → ℝ), α t₀ = X₀ ∧
        ∀ t ∈ Icc t₀ (pt k), HasDerivWithinAt α ((ℳ t).mulVec (α t) + ℱ t) (Icc t₀ (pt k)) t := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [hpt0]
        refine ⟨fun _ ↦ X₀, rfl, fun t ht_mem ↦ ?_⟩
        have : t = t₀ := le_antisymm ht_mem.2 ht_mem.1
        rw [this, Icc_self, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton, tendsto_pure_left]
        simp only [sub_self, inv_zero, zero_smul, norm_zero, zero_mul]
        exact fun _ hs ↦ mem_of_mem_nhds hs
      | succ k ih =>
        intro hk
        obtain ⟨α₁, hα₁_0, hα₁_d⟩ := ih (Nat.le_of_succ_le hk)
        have hk_le_N : k ≤ N := Nat.le_of_succ_le hk
        have hsub1 : Icc t₀ (pt k) ⊆ Icc t₀ b := hpt_in k hk_le_N
        have hsub2 : Icc (pt k) (pt (k + 1)) ⊆ Icc t₀ b :=
          Icc_subset_Icc (hpt_ge k) (by rw [← hptN]; dsimp [pt]; gcongr)
        obtain ⟨α₂, hα₂_0, hα₂_d⟩ := exists_linear_ode_step (hpt_mono k)
          (hℳ_cont.mono hsub2) (hℱ_cont.mono hsub2)
          (fun t ht_mem ↦ hℳ_bd t (hsub2 ht_mem))
          (fun t ht_mem ↦ hℱ_bd t (hsub2 ht_mem))
          (by rw [hpt_sub k]; exact hstep) (α₁ (pt k))
        let α : ℝ → (Fin 3 → ℝ) := fun t ↦ if t ≤ pt k then α₁ t else α₂ t
        have hα_left : EqOn α α₁ (Icc t₀ (pt k)) := fun t ht_mem ↦ by
          dsimp [α]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ht_mem.2).elim
        have hα_right : EqOn α α₂ (Icc (pt k) (pt (k + 1))) := fun t ht_mem ↦ by
          dsimp [α]
          split_ifs with hle
          · have heq : t = pt k := le_antisymm hle ht_mem.1
            rw [heq, hα₂_0]
          · rfl
        have hunion : Icc t₀ (pt k) ∪ Icc (pt k) (pt (k + 1)) = Icc t₀ (pt (k + 1)) :=
          Icc_union_Icc_eq_Icc (hpt_ge k) (hpt_mono k)
        refine ⟨α, ?_, fun t ht_mem ↦ ?_⟩
        · rw [hα_left ⟨le_rfl, hpt_ge k⟩, hα₁_0]
        · rw [← hunion] at ht_mem ⊢
          rcases ht_mem with ht1 | ht2
          · have hd1 : HasDerivWithinAt α ((ℳ t).mulVec (α t) + ℱ t) (Icc t₀ (pt k)) t := by
              rw [hα_left ht1]
              exact (hα₁_d t ht1).congr hα_left (hα_left ht1)
            by_cases htk : t = pt k
            · rw [htk]
              have hd2 : HasDerivWithinAt α ((ℳ (pt k)).mulVec (α (pt k)) + ℱ (pt k))
                  (Icc (pt k) (pt (k + 1))) (pt k) := by
                rw [hα_right ⟨le_rfl, hpt_mono k⟩]
                exact (hα₂_d (pt k) ⟨le_rfl, hpt_mono k⟩).congr hα_right
                  (hα_right ⟨le_rfl, hpt_mono k⟩)
              rw [htk] at hd1
              exact hd1.union hd2
            · have hlt_k : t < pt k := lt_of_le_of_ne ht1.2 htk
              have hmem_nhds : Icc t₀ (pt k) ∈ 𝓝[Icc t₀ (pt k) ∪ Icc (pt k) (pt (k + 1))] t := by
                rw [hunion]
                refine mem_nhdsWithin.mpr ⟨Iio (pt k), isOpen_Iio, hlt_k, ?_⟩
                intro s ⟨hs_io, hs_icc⟩
                exact ⟨hs_icc.1, le_of_lt hs_io⟩
              exact hd1.mono_of_mem_nhdsWithin hmem_nhds
          · have hd2 : HasDerivWithinAt α ((ℳ t).mulVec (α t) + ℱ t)
                (Icc (pt k) (pt (k + 1))) t := by
              rw [hα_right ht2]
              exact (hα₂_d t ht2).congr hα_right (hα_right ht2)
            by_cases htk : t = pt k
            · rw [htk]
              have hd1 : HasDerivWithinAt α ((ℳ (pt k)).mulVec (α (pt k)) + ℱ (pt k))
                  (Icc t₀ (pt k)) (pt k) := by
                rw [hα_left ⟨hpt_ge k, le_rfl⟩]
                exact (hα₁_d (pt k) ⟨hpt_ge k, le_rfl⟩).congr hα_left
                  (hα_left ⟨hpt_ge k, le_rfl⟩)
              rw [htk] at hd2
              exact hd1.union hd2
            · have hgt_k : pt k < t := lt_of_le_of_ne ht2.1 (Ne.symm htk)
              have hmem_nhds : Icc (pt k) (pt (k + 1)) ∈
                  𝓝[Icc t₀ (pt k) ∪ Icc (pt k) (pt (k + 1))] t := by
                rw [hunion]
                refine mem_nhdsWithin.mpr ⟨Ioi (pt k), isOpen_Ioi, hgt_k, ?_⟩
                intro s ⟨hs_io, hs_icc⟩
                exact ⟨le_of_lt hs_io, hs_icc.2⟩
              exact hd2.mono_of_mem_nhdsWithin hmem_nhds
    obtain ⟨α, hα0, hαd⟩ := hind N le_rfl
    rw [hptN] at hαd
    exact ⟨α, hα0, hαd⟩

private lemma exists_linear_ode_Icc {ℳ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {ℱ : ℝ → (Fin 3 → ℝ)} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hℳ_cont : ContinuousOn ℳ (Icc a b)) (hℱ_cont : ContinuousOn ℱ (Icc a b))
    (X₀ : Fin 3 → ℝ) :
    ∃ α : ℝ → (Fin 3 → ℝ), α t₀ = X₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt α ((ℳ t).mulVec (α t) + ℱ t) (Icc a b) t := by
  obtain ⟨α_R, hαR_0, hαR_d⟩ := exists_linear_ode_forward ht₀.2
    (hℳ_cont.mono (Icc_subset_Icc_left ht₀.1)) (hℱ_cont.mono (Icc_subset_Icc_left ht₀.1)) X₀
  let ℳ_rev : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ -ℳ (t₀ - s)
  let ℱ_rev : ℝ → (Fin 3 → ℝ) := fun s ↦ -ℱ (t₀ - s)
  have hmaps_rev : MapsTo (fun s ↦ t₀ - s) (Icc 0 (t₀ - a)) (Icc a b) := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
  have hℳ_rev_cont : ContinuousOn ℳ_rev (Icc 0 (t₀ - a)) :=
    (hℳ_cont.comp (continuous_const.sub continuous_id).continuousOn hmaps_rev).neg
  have hℱ_rev_cont : ContinuousOn ℱ_rev (Icc 0 (t₀ - a)) :=
    (hℱ_cont.comp (continuous_const.sub continuous_id).continuousOn hmaps_rev).neg
  obtain ⟨β, hβ0, hβd⟩ := exists_linear_ode_forward (sub_nonneg.mpr ht₀.1)
    hℳ_rev_cont hℱ_rev_cont X₀
  let α_L : ℝ → (Fin 3 → ℝ) := fun t ↦ β (t₀ - t)
  have hαL_0 : α_L t₀ = X₀ := by simp [α_L, hβ0]
  have hαL_d : ∀ t ∈ Icc a t₀,
      HasDerivWithinAt α_L ((ℳ t).mulVec (α_L t) + ℱ t) (Icc a t₀) t := by
    intro t ht_mem
    have hs_mem : t₀ - t ∈ Icc 0 (t₀ - a) := ⟨sub_nonneg.mpr ht_mem.2, by linarith [ht_mem.1]⟩
    have hsub_map : MapsTo (fun u ↦ t₀ - u) (Icc a t₀) (Icc 0 (t₀ - a)) := fun u hu ↦
      ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩
    have hsub_d : HasDerivWithinAt (fun u ↦ t₀ - u) (0 - 1) (Icc a t₀) t :=
      (hasDerivWithinAt_const t (Icc a t₀) t₀).sub (hasDerivWithinAt_id t (Icc a t₀))
    have hcomp : HasDerivWithinAt (fun u ↦ β (t₀ - u))
        ((0 - 1 : ℝ) • (ℳ_rev (t₀ - t) *ᵥ β (t₀ - t) + ℱ_rev (t₀ - t))) (Icc a t₀) t :=
      (hβd (t₀ - t) hs_mem).scomp t hsub_d hsub_map
    convert hcomp using 1
    dsimp [α_L, ℳ_rev, ℱ_rev]
    rw [sub_sub_cancel, Matrix.neg_mulVec, zero_sub, neg_smul, one_smul]
    abel
  let α : ℝ → (Fin 3 → ℝ) := fun t ↦ if t ≤ t₀ then α_L t else α_R t
  have hα_left : EqOn α α_L (Icc a t₀) := fun t ht_mem ↦ by
    dsimp [α]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ht_mem.2).elim
  have hα_right : EqOn α α_R (Icc t₀ b) := fun t ht_mem ↦ by
    dsimp [α]
    split_ifs with hle
    · have : t = t₀ := le_antisymm hle ht_mem.1
      rw [this, hαL_0, hαR_0]
    · rfl
  have hunion : Icc a t₀ ∪ Icc t₀ b = Icc a b := Icc_union_Icc_eq_Icc ht₀.1 ht₀.2
  refine ⟨α, by rw [hα_left ⟨ht₀.1, le_rfl⟩, hαL_0], fun t ht_mem ↦ ?_⟩
  rw [← hunion] at ht_mem ⊢
  rcases ht_mem with ht1 | ht2
  · have hd1 : HasDerivWithinAt α ((ℳ t).mulVec (α t) + ℱ t) (Icc a t₀) t := by
      rw [hα_left ht1]
      exact (hαL_d t ht1).congr hα_left (hα_left ht1)
    by_cases htt₀ : t = t₀
    · rw [htt₀]
      have hd2 : HasDerivWithinAt α ((ℳ t₀).mulVec (α t₀) + ℱ t₀) (Icc t₀ b) t₀ := by
        rw [hα_right ⟨le_rfl, ht₀.2⟩]
        exact (hαR_d t₀ ⟨le_rfl, ht₀.2⟩).congr hα_right (hα_right ⟨le_rfl, ht₀.2⟩)
      rw [htt₀] at hd1
      exact hd1.union hd2
    · have hlt₀ : t < t₀ := lt_of_le_of_ne ht1.2 htt₀
      have hmem_nhds : Icc a t₀ ∈ 𝓝[Icc a t₀ ∪ Icc t₀ b] t := by
        rw [hunion]
        refine mem_nhdsWithin.mpr ⟨Iio t₀, isOpen_Iio, hlt₀, ?_⟩
        intro s ⟨hs_io, hs_icc⟩
        exact ⟨hs_icc.1, le_of_lt hs_io⟩
      exact hd1.mono_of_mem_nhdsWithin hmem_nhds
  · have hd2 : HasDerivWithinAt α ((ℳ t).mulVec (α t) + ℱ t) (Icc t₀ b) t := by
      rw [hα_right ht2]
      exact (hαR_d t ht2).congr hα_right (hα_right ht2)
    by_cases htt₀ : t = t₀
    · rw [htt₀]
      have hd1 : HasDerivWithinAt α ((ℳ t₀).mulVec (α t₀) + ℱ t₀) (Icc a t₀) t₀ := by
        rw [hα_left ⟨ht₀.1, le_rfl⟩]
        exact (hαL_d t₀ ⟨ht₀.1, le_rfl⟩).congr hα_left (hα_left ⟨ht₀.1, le_rfl⟩)
      rw [htt₀] at hd2
      exact hd1.union hd2
    · have hgt₀ : t₀ < t := lt_of_le_of_ne ht2.1 (Ne.symm htt₀)
      have hmem_nhds : Icc t₀ b ∈ 𝓝[Icc a t₀ ∪ Icc t₀ b] t := by
        rw [hunion]
        refine mem_nhdsWithin.mpr ⟨Ioi t₀, isOpen_Ioi, hgt₀, ?_⟩
        intro s ⟨hs_io, hs_icc⟩
        exact ⟨le_of_lt hs_io, hs_icc.2⟩
      exact hd2.mono_of_mem_nhdsWithin hmem_nhds

private lemma linear_ode_contDiffOn_two_Ioo {ℳ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {ℱ : ℝ → (Fin 3 → ℝ)} {a b : ℝ} (_hab : a < b)
    (hℳ_cd1 : ContDiffOn ℝ 1 ℳ (Ioo a b)) (hℱ_cd1 : ContDiffOn ℝ 1 ℱ (Ioo a b))
    {α : ℝ → (Fin 3 → ℝ)}
    (hα_d : ∀ t ∈ Icc a b, HasDerivWithinAt α ((ℳ t).mulVec (α t) + ℱ t) (Icc a b) t) :
    ContDiffOn ℝ 2 α (Ioo a b) ∧
      ∀ t ∈ Ioo a b, HasDerivAt α ((ℳ t).mulVec (α t) + ℱ t) t := by
  have hα_hat : ∀ t ∈ Ioo a b, HasDerivAt α ((ℳ t).mulVec (α t) + ℱ t) t := fun t ht ↦
    (hα_d t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hα_diff : DifferentiableOn ℝ α (Ioo a b) := fun t ht ↦
    (hα_hat t ht).differentiableAt.differentiableWithinAt
  have hderiv_eq : EqOn (deriv α) (fun t ↦ (ℳ t).mulVec (α t) + ℱ t) (Ioo a b) := fun t ht ↦
    (hα_hat t ht).deriv
  have hα_cd1 : ContDiffOn ℝ 1 α (Ioo a b) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨hα_diff, fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    refine ContinuousOn.congr ?_ hderiv_eq
    have hmv : ContinuousOn (fun t ↦ (ℳ t).mulVec (α t)) (Ioo a b) := by
      rw [continuousOn_pi]
      intro i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hcomp : ∀ j : Fin 3, ContinuousOn (fun t ↦ ℳ t i j * α t j) (Ioo a b) := fun j ↦
        ((continuous_apply j).comp_continuousOn
          ((continuous_apply i).comp_continuousOn hℳ_cd1.continuousOn)).mul
          ((continuous_apply j).comp_continuousOn hα_diff.continuousOn)
      exact ((hcomp 0).add (hcomp 1)).add (hcomp 2)
    exact hmv.add hℱ_cd1.continuousOn
  have hrhs_cd1 : ContDiffOn ℝ 1 (fun t ↦ (ℳ t).mulVec (α t) + ℱ t) (Ioo a b) := by
    have hmv : ContDiffOn ℝ 1 (fun t ↦ (ℳ t).mulVec (α t)) (Ioo a b) := by
      rw [contDiffOn_pi]
      intro i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hcomp : ∀ j : Fin 3, ContDiffOn ℝ 1 (fun t ↦ ℳ t i j * α t j) (Ioo a b) := fun j ↦ by
        have hmij : ContDiffOn ℝ 1 (fun t ↦ ℳ t i j) (Ioo a b) :=
          (contDiffOn_pi.mp (contDiffOn_pi.mp hℳ_cd1 i)) j
        have hαj : ContDiffOn ℝ 1 (fun t ↦ α t j) (Ioo a b) :=
          (contDiffOn_pi.mp hα_cd1) j
        exact hmij.mul hαj
      exact ((hcomp 0).add (hcomp 1)).add (hcomp 2)
    exact hmv.add hℱ_cd1
  have hα_cd2 : ContDiffOn ℝ 2 α (Ioo a b) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨hα_diff, fun h ↦ by simp at h, hrhs_cd1.congr hderiv_eq⟩
  exact ⟨hα_cd2, hα_hat⟩

private lemma extend_Ioo_to_contDiff_two {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    {φ : ℝ → ℝ} (hφ_cd2 : ContDiffOn ℝ 2 φ (Ioo (-r) (L + r))) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ ∧ ∀ᶠ x in 𝓝ˢ (Icc 0 L), ψ x = φ x := by
  let χ : ContDiffBump (L / 2) := ⟨L / 2 + r / 3, L / 2 + 2 * r / 3, by linarith, by linarith⟩
  let ψ : ℝ → ℝ := fun x ↦ χ x * φ x
  have hψ_cd2 : ContDiff ℝ 2 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases htU : t ∈ Ioo (-r) (L + r)
    · exact ((χ.contDiff (n := 2)).contDiffOn.mul hφ_cd2).contDiffAt (isOpen_Ioo.mem_nhds htU)
    · let V := (Metric.closedBall (L / 2) (L / 2 + 2 * r / 3))ᶜ
      have htV : t ∈ V := by
        intro hmem
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
        exact htU ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hV_eq : EqOn ψ (fun _ ↦ 0) V := fun s hs ↦ by
        have hnsupp : s ∉ Function.support χ := by
          rw [χ.support_eq]
          exact fun hb ↦ hs (Metric.ball_subset_closedBall hb)
        simp [ψ, Function.notMem_support.mp hnsupp]
      exact (contDiffOn_const.congr hV_eq).contDiffAt
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds htV)
  refine ⟨ψ, hψ_cd2, ?_⟩
  rw [eventually_nhdsSet_iff_forall]
  intro x hx
  have hx_ball : x ∈ Metric.ball (L / 2) χ.rIn := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [χ]
    constructor <;> linarith [hx.1, hx.2]
  filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with s hs
  have h1 : χ s = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)
  simp [ψ, h1]

private lemma eqOn_zero_of_integral_Ioc_eq_zero {L : ℝ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Icc 0 L)) (hnn : ∀ x ∈ Icc (0 : ℝ) L, 0 ≤ φ x)
    (hint : ∫ x in Ioc (0 : ℝ) L, φ x = 0) :
    EqOn φ 0 (Ioo 0 L) := by
  have hint_on : IntegrableOn φ (Ioc 0 L) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hae : φ =ᵐ[volume.restrict (Ioc 0 L)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hnn x (Ioc_subset_Icc_self hx))
      hint_on).mp hint
  have hae_ioo : φ =ᵐ[volume.restrict (Ioo 0 L)] 0 :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae
  exact Measure.eqOn_Ioo_of_ae_eq volume hae_ioo (hcont.mono Ioo_subset_Icc_self)
    continuousOn_const

/-! ## Classical Resolvent Solvability and Dense Range of `λ I - 𝒜` -/

private lemma resolvent_coeffs_contDiffOn {L lam g κ μ : ℝ} {Hstar Vstar f₁ f₂ : ℝ → ℝ}
    (hreg : HasRegularSteadyCoeffs L κ μ Hstar Vstar) (hμ : 0 < μ)
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) :
    ∃ r > 0,
      (∀ x ∈ Icc (-r) (L + r), 0 < |Vstar x| ∧ 0 < |Hstar x| ∧ 3 * μ + κ * Hstar x ≠ 0) ∧
      ContDiffOn ℝ 1 (linResolventMatrix lam g κ μ Hstar Vstar) (Icc (-r) (L + r)) ∧
      ContDiffOn ℝ 1 (linResolventForcing g μ Hstar Vstar f₁ f₂) (Icc (-r) (L + r)) := by
  obtain ⟨hL, hH, hV, hnondeg⟩ := hreg
  have hV_cont : Continuous Vstar := hV.continuous
  have hH_cont : Continuous Hstar := hH.continuous
  have hden_cont : Continuous (fun x ↦ 3 * μ + κ * Hstar x) :=
    continuous_const.add (continuous_const.mul hH_cont)
  have hopen_set : IsOpen {x : ℝ | Vstar x ≠ 0 ∧ Hstar x ≠ 0 ∧ 3 * μ + κ * Hstar x ≠ 0} :=
    (isOpen_ne.preimage hV_cont).inter
      ((isOpen_ne.preimage hH_cont).inter (isOpen_ne.preimage hden_cont))
  have hsub_open :
      Icc (0 : ℝ) L ⊆ {x : ℝ | Vstar x ≠ 0 ∧ Hstar x ≠ 0 ∧ 3 * μ + κ * Hstar x ≠ 0} := by
    intro x hx
    obtain ⟨hHx, hVx, hdx⟩ := hnondeg x hx
    refine ⟨hVx, hHx, ?_⟩
    intro h0
    apply hdx
    have : 1 + κ * Hstar x / (3 * μ) = (3 * μ + κ * Hstar x) / (3 * μ) := by
      field_simp [hμ.ne']
    rw [this, h0, zero_div]
  obtain ⟨r, hr, hball_sub⟩ := isCompact_Icc.exists_thickening_subset_open hopen_set hsub_open
  let r₀ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr
  have hr₀_lt : r₀ < r := half_lt_self hr
  have hIcc_sub : Icc (-r₀) (L + r₀) ⊆
      {x : ℝ | Vstar x ≠ 0 ∧ Hstar x ≠ 0 ∧ 3 * μ + κ * Hstar x ≠ 0} := by
    intro x hx
    apply hball_sub
    rw [Metric.mem_thickening_iff]
    have hx1 : -r₀ ≤ x := hx.1
    have hx2 : x ≤ L + r₀ := hx.2
    by_cases hx0 : x < 0
    · refine ⟨0, ⟨le_rfl, hL.le⟩, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_neg hx0]
      calc -x ≤ r₀ := by linarith only [hx1]
        _ < r := hr₀_lt
    · push Not at hx0
      by_cases hxL : L < x
      · refine ⟨L, ⟨hL.le, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxL)]
        calc x - L ≤ r₀ := by linarith only [hx2]
          _ < r := hr₀_lt
      · push Not at hxL
        refine ⟨x, ⟨hx0, hxL⟩, ?_⟩
        rw [dist_self]
        exact hr
  have hdV_cd1 : ContDiff ℝ 1 (deriv Vstar) := ((contDiff_succ_iff_deriv (n := 1)).mp hV).2.2
  have hdH_cd1 : ContDiff ℝ 1 (deriv Hstar) := ((contDiff_succ_iff_deriv (n := 1)).mp hH).2.2
  have hH_cd1 : ContDiff ℝ 1 Hstar := hH.of_le one_le_two
  have hV_cd1 : ContDiff ℝ 1 Vstar := hV.of_le one_le_two
  have hf_fric : ContDiffOn ℝ 1 (fun x ↦ frictionTerm κ μ (Hstar x) (Vstar x))
      (Icc (-r₀) (L + r₀)) := by
    have heq : EqOn (fun x ↦ frictionTerm κ μ (Hstar x) (Vstar x))
        (fun x ↦ 3 * μ * κ * Vstar x / (3 * μ + κ * Hstar x)) (Icc (-r₀) (L + r₀)) := fun x hx ↦
      frictionTerm_eq_mul_div hμ.ne' (hIcc_sub hx).2.2
    refine (ContDiffOn.div ((contDiff_const.mul hV_cd1).contDiffOn)
      ((contDiff_const.add (contDiff_const.mul hH_cd1)).contDiffOn)
      (fun x hx ↦ (hIcc_sub hx).2.2)).congr heq
  have hb10 : ContDiffOn ℝ 1 (fun x ↦ (linMatrixB g μ Hstar Vstar x) 1 0)
      (Icc (-r₀) (L + r₀)) := by
    have heq : (fun x ↦ (linMatrixB g μ Hstar Vstar x) 1 0) =
        fun x ↦ g - 4 * μ * deriv Vstar x / Hstar x := by
      ext x; simp [linMatrixB_def]
    rw [heq]
    exact contDiffOn_const.sub (((contDiff_const.mul hdV_cd1).contDiffOn).div hH_cd1.contDiffOn
      fun x hx ↦ (hIcc_sub hx).2.1)
  have hb11 : ContDiffOn ℝ 1 (fun x ↦ (linMatrixB g μ Hstar Vstar x) 1 1)
      (Icc (-r₀) (L + r₀)) := by
    have heq : (fun x ↦ (linMatrixB g μ Hstar Vstar x) 1 1) =
        fun x ↦ Vstar x - 4 * μ * deriv Hstar x / Hstar x := by
      ext x; simp [linMatrixB_def]
    rw [heq]
    exact hV_cd1.contDiffOn.sub (((contDiff_const.mul hdH_cd1).contDiffOn).div hH_cd1.contDiffOn
      fun x hx ↦ (hIcc_sub hx).2.1)
  have hc10 : ContDiffOn ℝ 1 (fun x ↦ (linMatrixC κ μ Hstar Vstar x) 1 0)
      (Icc (-r₀) (L + r₀)) := by
    have heq : (fun x ↦ (linMatrixC κ μ Hstar Vstar x) 1 0) =
        fun x ↦ (4 * μ * deriv Hstar x * deriv Vstar x - frictionTerm κ μ (Hstar x) (Vstar x)) /
          Hstar x ^ 2 -
          frictionTerm κ μ (Hstar x) (Vstar x) ^ 2 / (3 * μ * Hstar x * Vstar x) := by
      ext x; simp [linMatrixC_def]
    rw [heq]
    refine (((((contDiff_const.mul hdH_cd1).mul hdV_cd1).contDiffOn.sub hf_fric).div
      ((hH_cd1.pow 2).contDiffOn) (fun x hx ↦ pow_ne_zero 2 (hIcc_sub hx).2.1))).sub ?_
    refine (hf_fric.pow 2).div
      (((contDiff_const.mul hH_cd1).mul hV_cd1).contDiffOn) fun x hx ↦ ?_
    exact mul_ne_zero (mul_ne_zero (by positivity) (hIcc_sub hx).2.1) (hIcc_sub hx).1
  have hc11 : ContDiffOn ℝ 1 (fun x ↦ (linMatrixC κ μ Hstar Vstar x) 1 1)
      (Icc (-r₀) (L + r₀)) := by
    have heq : (fun x ↦ (linMatrixC κ μ Hstar Vstar x) 1 1) =
        fun x ↦ deriv Vstar x + frictionTerm κ μ (Hstar x) (Vstar x) / (Hstar x * Vstar x) := by
      ext x; simp [linMatrixC_def]
    rw [heq]
    exact hdV_cd1.contDiffOn.add (hf_fric.div ((hH_cd1.mul hV_cd1).contDiffOn)
      fun x hx ↦ mul_ne_zero (hIcc_sub hx).2.1 (hIcc_sub hx).1)
  have hm00 : ContDiffOn ℝ 1 (fun x ↦ -(deriv Vstar x + lam) / Vstar x)
      (Icc (-r₀) (L + r₀)) :=
    (((hdV_cd1.add contDiff_const).neg).contDiffOn).div hV_cd1.contDiffOn
      fun x hx ↦ (hIcc_sub hx).1
  have hm01 : ContDiffOn ℝ 1 (fun x ↦ -Hstar x / Vstar x) (Icc (-r₀) (L + r₀)) :=
    (hH_cd1.neg.contDiffOn).div hV_cd1.contDiffOn fun x hx ↦ (hIcc_sub hx).1
  have hm02 : ContDiffOn ℝ 1 (fun x ↦ -deriv Hstar x / Vstar x) (Icc (-r₀) (L + r₀)) :=
    (hdH_cd1.neg.contDiffOn).div hV_cd1.contDiffOn fun x hx ↦ (hIcc_sub hx).1
  have hℳ_cd1 : ContDiffOn ℝ 1 (fun x i j ↦ linResolventMatrix lam g κ μ Hstar Vstar x i j)
      (Icc (-r₀) (L + r₀)) := by
    rw [contDiffOn_pi]
    intro i
    rw [contDiffOn_pi]
    intro j
    fin_cases i <;> fin_cases j <;> dsimp [linResolventMatrix]
    · exact hm00
    · exact hm01
    · exact hm02
    · exact ((hb10.mul hm00).add hc10).div_const _
    · exact ((hb10.mul hm01).add hb11).div_const _
    · exact (((hb10.mul hm02).add hc11).add contDiffOn_const).div_const _
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
  have hf1_cd1 : ContDiff ℝ 1 f₁ := hf₁.of_le (by simp)
  have hf2_cd1 : ContDiff ℝ 1 f₂ := hf₂.of_le (by simp)
  have hℱ_cd1 : ContDiffOn ℝ 1 (linResolventForcing g μ Hstar Vstar f₁ f₂)
      (Icc (-r₀) (L + r₀)) := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i <;> dsimp [linResolventForcing]
    · exact hf1_cd1.contDiffOn.div hV_cd1.contDiffOn fun x hx ↦ (hIcc_sub hx).1
    · exact ((hb10.mul (hf1_cd1.contDiffOn.div hV_cd1.contDiffOn
        fun x hx ↦ (hIcc_sub hx).1)).sub hf2_cd1.contDiffOn).div_const _
    · exact contDiffOn_const
  refine ⟨r₀, hr₀, fun x hx ↦ ?_, hℳ_cd1, hℱ_cd1⟩
  obtain ⟨hVx, hHx, hdx⟩ := hIcc_sub hx
  exact ⟨abs_pos.mpr hVx, abs_pos.mpr hHx, hdx⟩

/-- Classical solvability of `(λ I - 𝒜)(h, v) = (f₁, f₂)` on `[0, L]` for smooth forcings
`(f₁, f₂)` whenever `λ > 0` and `𝒜` is dissipative with respect to a positive-definite diagonal
Lyapunov weight `Q(x)` (Appendix D, `(iii)`). -/
theorem exists_classical_resolvent_of_contDiff
    {L lam g κ μ b₀ b₁ c₁ : ℝ} {Hstar Vstar f₁ f₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hreg : HasRegularSteadyCoeffs L κ μ Hstar Vstar) (hμ : 0 < μ)
    (hQ_pos : ∀ x ∈ Icc (0 : ℝ) L,
      0 < lyapWeightQ g μ Hstar Vstar x 0 0 ∧ 0 < lyapWeightQ g μ Hstar Vstar x 1 1)
    (hdiss : ∀ h v : ℝ → ℝ, IsClassicalDomainState L b₀ b₁ c₁ μ h v →
      (∫ x in (0 : ℝ)..L,
        dotProduct ![h x, v x]
          ((lyapWeightQ g μ Hstar Vstar x).mulVec
            (linDifferentialExpr g κ μ Hstar Vstar h v x).ofLp)) ≤ 0)
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) :
    ∃ (h v : ℝ → ℝ) (hh : ContinuousOn h (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
      (hf₁c : ContinuousOn f₁ (Icc 0 L)) (hf₂c : ContinuousOn f₂ (Icc 0 L)),
      IsClassicalDomainState L b₀ b₁ c₁ μ h v ∧
      ∀ hdom : toL2State L hh hv ∈ (linSpatialOperator L g κ μ b₀ b₁ c₁ Hstar Vstar).domain,
        lam • toL2State L hh hv -
          linSpatialOperator L g κ μ b₀ b₁ c₁ Hstar Vstar ⟨toL2State L hh hv, hdom⟩ =
            toL2State L hf₁c hf₂c := by
  have hL : 0 < L := hreg.1
  obtain ⟨r, hr, hnondeg_r, hℳ_cd1, hℱ_cd1⟩ :=
    resolvent_coeffs_contDiffOn (lam := lam) (g := g) hreg hμ hf₁ hf₂
  let ℳ := linResolventMatrix lam g κ μ Hstar Vstar
  let ℱ := linResolventForcing g μ Hstar Vstar f₁ f₂
  have h0_mem : (0 : ℝ) ∈ Icc (-r) (L + r) := ⟨by linarith, by linarith⟩
  obtain ⟨X_inhom, hXinhom_0, hXinhom_d⟩ :=
    exists_linear_ode_Icc h0_mem hℳ_cd1.continuousOn hℱ_cd1.continuousOn 0
  obtain ⟨X_hom, hXhom_0, hXhom_d⟩ :=
    exists_linear_ode_Icc h0_mem hℳ_cd1.continuousOn continuousOn_const ![1, 0, -b₀]
  have hXinhom_sm := linear_ode_contDiffOn_two_Ioo (by linarith : -r < L + r)
    (hℳ_cd1.mono Ioo_subset_Icc_self) (hℱ_cd1.mono Ioo_subset_Icc_self) hXinhom_d
  have hXhom_sm := linear_ode_contDiffOn_two_Ioo (by linarith : -r < L + r)
    (hℳ_cd1.mono Ioo_subset_Icc_self) contDiffOn_const hXhom_d
  let BL : (Fin 3 → ℝ) → ℝ := fun w ↦ w 2 - b₁ * w 0 - μ * c₁ * w 1
  have h_ode_to_pde : ∀ (X : ℝ → (Fin 3 → ℝ)) (g₁ g₂ : ℝ → ℝ),
      ContDiffOn ℝ 2 X (Ioo (-r) (L + r)) →
      (∀ t ∈ Ioo (-r) (L + r),
        HasDerivAt X ((ℳ t).mulVec (X t) + linResolventForcing g μ Hstar Vstar g₁ g₂ t) t) →
      ∃ h v : ℝ → ℝ,
        ContDiff ℝ 2 h ∧ ContDiff ℝ 2 v ∧
        (∀ x ∈ Icc (0 : ℝ) L,
          h x = X x 0 ∧ deriv v x = X x 1 ∧ v x = X x 2 ∧
          lam • ![h x, v x] - (linDifferentialExpr g κ μ Hstar Vstar h v x).ofLp =
            ![g₁ x, g₂ x]) := by
    intro X g₁ g₂ hX_cd2 hX_hat
    have hX0_cd2 : ContDiffOn ℝ 2 (fun t ↦ X t 0) (Ioo (-r) (L + r)) :=
      contDiffOn_pi.mp hX_cd2 0
    have hX2_cd2 : ContDiffOn ℝ 2 (fun t ↦ X t 2) (Ioo (-r) (L + r)) :=
      contDiffOn_pi.mp hX_cd2 2
    obtain ⟨h, hh_cd2, hh_ev⟩ := extend_Ioo_to_contDiff_two hL hr hX0_cd2
    obtain ⟨v, hv_cd2, hv_ev⟩ := extend_Ioo_to_contDiff_two hL hr hX2_cd2
    have hh_ev_on : ∀ x ∈ Icc (0 : ℝ) L, h =ᶠ[𝓝 x] fun t ↦ X t 0 :=
      eventually_nhdsSet_iff_forall.mp hh_ev
    have hv_ev_on : ∀ x ∈ Icc (0 : ℝ) L, v =ᶠ[𝓝 x] fun t ↦ X t 2 :=
      eventually_nhdsSet_iff_forall.mp hv_ev
    refine ⟨h, v, hh_cd2, hv_cd2, fun x hx ↦ ?_⟩
    have hxU : x ∈ Ioo (-r) (L + r) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hhx : h x = X x 0 := (hh_ev_on x hx).self_of_nhds
    have hvx : v x = X x 2 := (hv_ev_on x hx).self_of_nhds
    let proj3 (i : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i
    have hdh_x : deriv h x =
        ((ℳ x).mulVec (X x) + linResolventForcing g μ Hstar Vstar g₁ g₂ x) 0 := by
      rw [(hh_ev_on x hx).deriv_eq]
      have hd0 : HasDerivAt (fun t ↦ X t 0)
          (((ℳ x).mulVec (X x) + linResolventForcing g μ Hstar Vstar g₁ g₂ x) 0) x :=
        (proj3 0).hasFDerivAt.comp_hasDerivAt x (hX_hat x hxU)
      exact hd0.deriv
    have hdv_x : deriv v x = X x 1 := by
      rw [(hv_ev_on x hx).deriv_eq]
      have hd2 : HasDerivAt (fun t ↦ X t 2)
          (((ℳ x).mulVec (X x) + linResolventForcing g μ Hstar Vstar g₁ g₂ x) 2) x :=
        (proj3 2).hasFDerivAt.comp_hasDerivAt x (hX_hat x hxU)
      rw [hd2.deriv]
      simp [ℳ, linResolventMatrix, linResolventForcing, dotProduct, Fin.sum_univ_three]
    have hdv_ev : deriv v =ᶠ[𝓝 x] fun t ↦ X t 1 := by
      filter_upwards [(hv_ev_on x hx).eventuallyEq_nhds, isOpen_Ioo.mem_nhds hxU] with t ht htU
      rw [ht.deriv_eq]
      have hd2 : HasDerivAt (fun s ↦ X s 2)
          (((ℳ t).mulVec (X t) + linResolventForcing g μ Hstar Vstar g₁ g₂ t) 2) t :=
        (proj3 2).hasFDerivAt.comp_hasDerivAt t (hX_hat t htU)
      rw [hd2.deriv]
      simp [ℳ, linResolventMatrix, linResolventForcing, dotProduct, Fin.sum_univ_three]
    have hddv_x : deriv (deriv v) x =
        ((ℳ x).mulVec (X x) + linResolventForcing g μ Hstar Vstar g₁ g₂ x) 1 := by
      rw [hdv_ev.deriv_eq]
      have hd1 : HasDerivAt (fun t ↦ X t 1)
          (((ℳ x).mulVec (X x) + linResolventForcing g μ Hstar Vstar g₁ g₂ x) 1) x :=
        (proj3 1).hasFDerivAt.comp_hasDerivAt x (hX_hat x hxU)
      exact hd1.deriv
    have hvec_eq : ![h x, deriv v x, v x] = X x := by
      ext i
      fin_cases i
      · exact hhx
      · exact hdv_x
      · exact hvx
    have hVx_ne : Vstar x ≠ 0 := abs_pos.mp (hnondeg_r x (Ioo_subset_Icc_self hxU)).1
    have hHx_ne : Hstar x ≠ 0 := abs_pos.mp (hnondeg_r x (Ioo_subset_Icc_self hxU)).2.1
    refine ⟨hhx, hdv_x, hvx, ?_⟩
    refine resolvent_pointwise_of_ode hμ.ne' hVx_ne hHx_ne ?_ ?_
    · rw [hvec_eq]; exact hdh_x
    · rw [hvec_eq]; exact hddv_x
  have hBL_hom_ne : BL (X_hom L) ≠ 0 := by
    intro hBL0
    obtain ⟨h_hom, v_hom, hh_cd2, hv_cd2, h_hom_prop⟩ :=
      h_ode_to_pde X_hom 0 0 hXhom_sm.1 fun t ht ↦ by
        have hf0 : linResolventForcing g μ Hstar Vstar 0 0 t = 0 := by
          ext i; fin_cases i <;> simp [linResolventForcing]
        rw [hf0]
        exact hXhom_sm.2 t ht
    have h0_icc : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
    have hL_icc : L ∈ Icc (0 : ℝ) L := ⟨hL.le, le_rfl⟩
    have hdom_hom : IsClassicalDomainState L b₀ b₁ c₁ μ h_hom v_hom := by
      obtain ⟨hh0, hdv0, hv0, _⟩ := h_hom_prop 0 h0_icc
      obtain ⟨hhL, hdvL, hvL, _⟩ := h_hom_prop L hL_icc
      rw [hXhom_0] at hh0 hdv0 hv0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hh0 hdv0 hv0
      refine ⟨hh_cd2, hv_cd2, ?_, hdv0, ?_⟩
      · rw [hv0, hh0]; ring
      · have hbl : v_hom L - b₁ * h_hom L - μ * c₁ * deriv v_hom L = 0 := by
          rw [hvL, hhL, hdvL]; exact hBL0
        linarith
    have hdiss_hom := hdiss h_hom v_hom hdom_hom
    have h_eig : ∀ x ∈ Icc (0 : ℝ) L,
        (linDifferentialExpr g κ μ Hstar Vstar h_hom v_hom x).ofLp = lam • ![h_hom x, v_hom x] := by
      intro x hx
      have hsub0 := (h_hom_prop x hx).2.2.2
      ext i
      fin_cases i
      · have h0 := congr_fun hsub0 0
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Pi.zero_apply] at h0
        change (linDifferentialExpr g κ μ Hstar Vstar h_hom v_hom x).ofLp 0 = lam * h_hom x
        linarith only [h0]
      · have h1 := congr_fun hsub0 1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.zero_apply] at h1
        change (linDifferentialExpr g κ μ Hstar Vstar h_hom v_hom x).ofLp 1 = lam * v_hom x
        linarith only [h1]
    have h_int_eq :
        (∫ x in (0 : ℝ)..L,
          dotProduct ![h_hom x, v_hom x]
            ((lyapWeightQ g μ Hstar Vstar x).mulVec
              (linDifferentialExpr g κ μ Hstar Vstar h_hom v_hom x).ofLp)) =
        ∫ x in (0 : ℝ)..L,
          lam * (lyapWeightQ g μ Hstar Vstar x 0 0 * h_hom x ^ 2 +
            lyapWeightQ g μ Hstar Vstar x 1 1 * v_hom x ^ 2) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hL.le] at hx
      rw [h_eig x hx]
      simp only [lyapWeightQ_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [h_int_eq, intervalIntegral.integral_of_le hL.le] at hdiss_hom
    have h_cont_int : ContinuousOn
        (fun x ↦ lam * (lyapWeightQ g μ Hstar Vstar x 0 0 * h_hom x ^ 2 +
          lyapWeightQ g μ Hstar Vstar x 1 1 * v_hom x ^ 2)) (Icc 0 L) := by
      have hq00 : ContinuousOn (fun x ↦ lyapWeightQ g μ Hstar Vstar x 0 0) (Icc 0 L) := by
        have heq : (fun x ↦ lyapWeightQ g μ Hstar Vstar x 0 0) =
            fun x ↦ g + μ * (g - 4 * (1 + μ) * deriv Vstar x / Hstar x) := by
          ext x; simp [lyapWeightQ_def, lyapTildeQ1_def]
        rw [heq]
        have hdV_c : ContinuousOn (deriv Vstar) (Icc 0 L) :=
          ((contDiff_succ_iff_deriv (n := 1)).mp hreg.2.2.1).2.2.continuous.continuousOn
        exact continuousOn_const.add (continuousOn_const.mul
          (continuousOn_const.sub ((continuousOn_const.mul hdV_c).div
            hreg.2.1.continuous.continuousOn fun x hx ↦ (hreg.2.2.2 x hx).1)))
      have hq11 : ContinuousOn (fun x ↦ lyapWeightQ g μ Hstar Vstar x 1 1) (Icc 0 L) := by
        have heq : (fun x ↦ lyapWeightQ g μ Hstar Vstar x 1 1) =
            fun x ↦ Hstar x + μ * Hstar x := by
          ext x; simp [lyapWeightQ_def, lyapTildeQ2_def]
        rw [heq]
        exact hreg.2.1.continuous.continuousOn.add
          (continuousOn_const.mul hreg.2.1.continuous.continuousOn)
      exact continuousOn_const.mul
        ((hq00.mul (hh_cd2.continuous.continuousOn.pow 2)).add
          (hq11.mul (hv_cd2.continuous.continuousOn.pow 2)))
    have h_nn_int : ∀ x ∈ Icc (0 : ℝ) L,
        0 ≤ lam * (lyapWeightQ g μ Hstar Vstar x 0 0 * h_hom x ^ 2 +
          lyapWeightQ g μ Hstar Vstar x 1 1 * v_hom x ^ 2) := fun x hx ↦ by
      have hq0 := (hQ_pos x hx).1
      have hq1 := (hQ_pos x hx).2
      positivity
    have h_int_nonneg : 0 ≤ ∫ x in Ioc (0 : ℝ) L,
        lam * (lyapWeightQ g μ Hstar Vstar x 0 0 * h_hom x ^ 2 +
          lyapWeightQ g μ Hstar Vstar x 1 1 * v_hom x ^ 2) :=
      setIntegral_nonneg measurableSet_Ioc fun x hx ↦ h_nn_int x (Ioc_subset_Icc_self hx)
    have h_int_zero : ∫ x in Ioc (0 : ℝ) L,
        lam * (lyapWeightQ g μ Hstar Vstar x 0 0 * h_hom x ^ 2 +
          lyapWeightQ g μ Hstar Vstar x 1 1 * v_hom x ^ 2) = 0 :=
      le_antisymm hdiss_hom h_int_nonneg
    have h_zero_ioo : EqOn
        (fun x ↦ lam * (lyapWeightQ g μ Hstar Vstar x 0 0 * h_hom x ^ 2 +
          lyapWeightQ g μ Hstar Vstar x 1 1 * v_hom x ^ 2)) 0 (Ioo 0 L) :=
      eqOn_zero_of_integral_Ioc_eq_zero h_cont_int h_nn_int h_int_zero
    have h_zero_icc : EqOn
        (fun x ↦ lam * (lyapWeightQ g μ Hstar Vstar x 0 0 * h_hom x ^ 2 +
          lyapWeightQ g μ Hstar Vstar x 1 1 * v_hom x ^ 2)) 0 (Icc 0 L) :=
      h_zero_ioo.of_subset_closure h_cont_int continuousOn_const Ioo_subset_Icc_self
        (closure_Ioo hL.ne).symm.subset
    have h_at0 := h_zero_icc h0_icc
    simp only [Pi.zero_apply] at h_at0
    have hh0_val : h_hom 0 = 1 := by
      have := (h_hom_prop 0 h0_icc).1
      rw [hXhom_0] at this
      simpa using this
    have hq00_0 : 0 < lyapWeightQ g μ Hstar Vstar 0 0 0 := (hQ_pos 0 h0_icc).1
    have hq11_0 : 0 < lyapWeightQ g μ Hstar Vstar 0 1 1 := (hQ_pos 0 h0_icc).2
    have h_strict : 0 < lam * (lyapWeightQ g μ Hstar Vstar 0 0 0 * h_hom 0 ^ 2 +
        lyapWeightQ g μ Hstar Vstar 0 1 1 * v_hom 0 ^ 2) := by
      rw [hh0_val]
      positivity
    linarith
  let α₀ : ℝ := -BL (X_inhom L) / BL (X_hom L)
  let X : ℝ → (Fin 3 → ℝ) := fun t ↦ X_inhom t + α₀ • X_hom t
  have hX_cd2 : ContDiffOn ℝ 2 X (Ioo (-r) (L + r)) := by
    rw [contDiffOn_pi]
    intro i
    exact (contDiffOn_pi.mp hXinhom_sm.1 i).add
      (contDiffOn_const.mul (contDiffOn_pi.mp hXhom_sm.1 i))
  have hX_hat : ∀ t ∈ Ioo (-r) (L + r),
      HasDerivAt X ((ℳ t).mulVec (X t) + ℱ t) t := by
    intro t ht
    convert (hXinhom_sm.2 t ht).add ((hXhom_sm.2 t ht).const_smul α₀) using 1
    dsimp only [X, ℳ, ℱ]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    abel_nf
  obtain ⟨h, v, hh_cd2, hv_cd2, h_prop⟩ := h_ode_to_pde X f₁ f₂ hX_cd2 hX_hat
  have h0_icc : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hL_icc : L ∈ Icc (0 : ℝ) L := ⟨hL.le, le_rfl⟩
  have hdom : IsClassicalDomainState L b₀ b₁ c₁ μ h v := by
    obtain ⟨hh0, hdv0, hv0, _⟩ := h_prop 0 h0_icc
    obtain ⟨hhL, hdvL, hvL, _⟩ := h_prop L hL_icc
    have hX0 : X 0 = ![α₀, 0, -b₀ * α₀] := by
      dsimp [X]
      rw [hXinhom_0, hXhom_0]
      ext i; fin_cases i <;> simp; ring
    rw [hX0] at hh0 hdv0 hv0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hh0 hdv0 hv0
    refine ⟨hh_cd2, hv_cd2, ?_, hdv0, ?_⟩
    · rw [hv0, hh0]
    · have hBL_X : BL (X L) = 0 := by
        have hlin : BL (X_inhom L + α₀ • X_hom L) = BL (X_inhom L) + α₀ * BL (X_hom L) := by
          simp only [BL, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        dsimp [X, α₀] at hlin ⊢
        rw [hlin]
        field_simp [hBL_hom_ne]
        ring
      have hbl : v L - b₁ * h L - μ * c₁ * deriv v L = 0 := by
        rw [hvL, hhL, hdvL]; exact hBL_X
      linarith
  let hh_cont : ContinuousOn h (Icc 0 L) := hh_cd2.continuous.continuousOn
  let hv_cont : ContinuousOn v (Icc 0 L) := hv_cd2.continuous.continuousOn
  let hf₁_cont : ContinuousOn f₁ (Icc 0 L) := hf₁.continuous.continuousOn
  let hf₂_cont : ContinuousOn f₂ (Icc 0 L) := hf₂.continuous.continuousOn
  have hL_cont0 :
      ContinuousOn (fun x ↦ linDifferentialExpr g κ μ Hstar Vstar h v x 0) (Icc 0 L) := by
    refine (ContinuousOn.sub
      (ContinuousOn.mul (continuousOn_const (c := lam)) hh_cont) hf₁_cont).congr fun x hx ↦ ?_
    have hpt := congr_fun (h_prop x hx).2.2.2 0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hpt
    change lam * h x - linDifferentialExpr g κ μ Hstar Vstar h v x 0 = f₁ x at hpt
    change linDifferentialExpr g κ μ Hstar Vstar h v x 0 = lam * h x - f₁ x
    linarith only [hpt]
  have hL_cont1 :
      ContinuousOn (fun x ↦ linDifferentialExpr g κ μ Hstar Vstar h v x 1) (Icc 0 L) := by
    refine (ContinuousOn.sub
      (ContinuousOn.mul (continuousOn_const (c := lam)) hv_cont) hf₂_cont).congr fun x hx ↦ ?_
    have hpt := congr_fun (h_prop x hx).2.2.2 1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hpt
    change lam * v x - linDifferentialExpr g κ μ Hstar Vstar h v x 1 = f₂ x at hpt
    change linDifferentialExpr g κ μ Hstar Vstar h v x 1 = lam * v x - f₂ x
    linarith only [hpt]
  refine ⟨h, v, hh_cont, hv_cont, hf₁_cont, hf₂_cont, hdom, fun hdom_op ↦ ?_⟩
  rw [linSpatialOperator_apply_toL2State (h𝒜h := hL_cont0) (h𝒜v := hL_cont1) hreg hdom hdom_op]
  rw [Lp.ext_iff]
  let u_sol := toL2State L hh_cont hv_cont
  let Lu_sol := toL2State L hL_cont0 hL_cont1
  let f_rhs := toL2State L hf₁_cont hf₂_cont
  have h1 := Lp.coeFn_sub (lam • u_sol) Lu_sol
  have h2 := Lp.coeFn_smul lam u_sol
  have h3 := (memLp_stateVec_of_continuousOn hh_cont hv_cont).coeFn_toLp
  have h4 := (memLp_stateVec_of_continuousOn hL_cont0 hL_cont1).coeFn_toLp
  have h5 := (memLp_stateVec_of_continuousOn hf₁_cont hf₂_cont).coeFn_toLp
  filter_upwards [ae_restrict_mem measurableSet_Ioo, h1, h2, h3, h4, h5] with
    x hxIoo hx1 hx2 hx3 hx4 hx5
  · have heq_goal : (lam • u_sol - Lu_sol : L2StateSpace L) x = (f_rhs : L2StateSpace L) x := by
      rw [hx1, Pi.sub_apply, hx2, Pi.smul_apply]
      dsimp only [u_sol, Lu_sol, f_rhs]
      rw [toL2State_def, toL2State_def, toL2State_def, hx3, hx4, hx5]
      have hpt := (h_prop x (Ioo_subset_Icc_self hxIoo)).2.2.2
      ext i
      match i with
      | 0 => simpa [stateVec_def, linDifferentialExpr_def] using congr_fun hpt 0
      | 1 => simpa [stateVec_def, linDifferentialExpr_def] using congr_fun hpt 1
    convert heq_goal

/-- Density of `Range(λ I - 𝒜)` in `L²((0, L); ℝ²)` for every `λ > 0` whenever `𝒜` is dissipative
with respect to a positive-definite diagonal Lyapunov weight `Q(x)` (Appendix D, `(iii)`). -/
theorem denseRange_subScalar_linSpatialOperator
    {L lam g κ μ b₀ b₁ c₁ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hlam : 0 < lam) (hreg : HasRegularSteadyCoeffs L κ μ Hstar Vstar) (hμ : 0 < μ)
    (hQ_pos : ∀ x ∈ Icc (0 : ℝ) L,
      0 < lyapWeightQ g μ Hstar Vstar x 0 0 ∧ 0 < lyapWeightQ g μ Hstar Vstar x 1 1)
    (hdiss : ∀ h v : ℝ → ℝ, IsClassicalDomainState L b₀ b₁ c₁ μ h v →
      (∫ x in (0 : ℝ)..L,
        dotProduct ![h x, v x]
          ((lyapWeightQ g μ Hstar Vstar x).mulVec
            (linDifferentialExpr g κ μ Hstar Vstar h v x).ofLp)) ≤ 0) :
    DenseRange (fun u : (linSpatialOperator L g κ μ b₀ b₁ c₁ Hstar Vstar).domain ↦
      lam • (u : L2StateSpace L) - linSpatialOperator L g κ μ b₀ b₁ c₁ Hstar Vstar u) := by
  have hdense : Dense
      {f : L2StateSpace L | ∃ (ψ : ℝ → EuclideanSpace ℝ (Fin 2)),
        f =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] ψ ∧ HasCompactSupport ψ ∧ ContDiff ℝ ∞ ψ} :=
    MeasureTheory.Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := EuclideanSpace ℝ (Fin 2))
      (μ := volume.restrict (Ioo (0 : ℝ) L)) (p := 2) (by norm_num)
  rw [DenseRange, dense_iff_closure_eq]
  rw [dense_iff_closure_eq] at hdense
  refine Set.univ_subset_iff.mp (hdense.symm.trans_subset (closure_minimal ?_ isClosed_closure))
  rintro f ⟨ψ, hfψ, hψ_supp, hψ_cd⟩
  let f₁ : ℝ → ℝ := fun x ↦ ψ x 0
  let f₂ : ℝ → ℝ := fun x ↦ ψ x 1
  have hf₁_cd : ContDiff ℝ ∞ f₁ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hψ_cd
  have hf₂_cd : ContDiff ℝ ∞ f₂ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hψ_cd
  obtain ⟨h, v, hh, hv, hf₁c, hf₂c, hdom, hsol⟩ :=
    exists_classical_resolvent_of_contDiff hlam hreg hμ hQ_pos hdiss hf₁_cd hf₂_cd
  have hdom_op := toL2State_mem_linSpatialOperator_domain (g := g) hreg hdom
  apply subset_closure
  refine ⟨⟨toL2State L hh hv, hdom_op⟩, ?_⟩
  dsimp only
  rw [hsol hdom_op, Lp.ext_iff]
  have h1 := (memLp_stateVec_of_continuousOn hf₁c hf₂c).coeFn_toLp
  filter_upwards [hfψ, h1] with x hx1 hx2
  rw [hx1, toL2State_def, hx2]
  ext i
  fin_cases i <;> rfl

end Papers.arxiv_2603_06411

end
