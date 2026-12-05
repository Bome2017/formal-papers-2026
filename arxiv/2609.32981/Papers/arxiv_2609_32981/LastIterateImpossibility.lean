module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonghong Yao, Lateef O. Jolaoso, Yekini
   Shehu, Jen-Chih Yao, "Primal Methods for Constrained Variational Inequalities: Optimal Rates,
   Feasibility Trade-offs, and Lower Bounds", arXiv:2609.32981,
   https://arxiv.org/abs/2609.32981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32981.Prelims
public import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Universal Last-Iterate Impossibility on Planar Rotation (`\label{thm:last_impossible}`)

This module formalizes Section 7 (`\label{ass:inactive}` and Theorem 7.4
`\label{thm:last_impossible}`) of *Primal Methods for Constrained Variational Inequalities: Optimal
Rates, Feasibility Trade-offs, and Lower Bounds* (`arXiv:2609.32981`, compiled source `main_5.tex`).

## Main declarations

* `IsRotUnprojRun`, `exists_isRotUnprojRun`, `IsRotUnprojRun.step_eq`:
  unprojected single-step exact-QP dynamics (`\alpha = 0`, Assumption 7.3 `\label{ass:inactive}`) on
  the canonical planar rotation `GameTheory.planarSkew` over `smoothedBallG (d := 2)`.
* `rotGap`, `rotGap_eq_norm`:
  weak variational inequality gap on the unit disk and proof that `rotGap z = ‖z‖`.
* `thm_last_impossible`:
  exhaustive trichotomy across all stepsizes `eta t ∈ [0, 1 / 2]` showing either divergence
  (`¬ Summable eta`) or convergence to a nonzero boundary limit (`Summable eta`), with uniform
  gap lower bound `‖x 0‖ ≤ rotGap (x t)` and `liminf rotGap (x t) ≥ ‖x 0‖ > 0`.

## Source correspondence

Anchored to `main_5.tex`, Section `\label{sec:last}`:
* `\label{ass:inactive}`: `IsRotUnprojRun`, `exists_isRotUnprojRun`.
* `\label{thm:last_impossible}`: `rotGap`, `rotGap_eq_norm`, `thm_last_impossible`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2609_32981

/-! ### Last-Iterate Impossibility on Planar Rotation (`\label{thm:last_impossible}`) -/

section LastIterateImpossibility

private lemma inner_planarSkew_self (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪GameTheory.planarSkew z, z⟫_ℝ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Fin.isValue, GameTheory.planarSkew_apply_zero, GameTheory.planarSkew_apply_one]; ring

private lemma inner_planarSkew_planarSkew (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪GameTheory.planarSkew x, GameTheory.planarSkew y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Fin.isValue, GameTheory.planarSkew_apply_zero, GameTheory.planarSkew_apply_one]; ring

/-- Unprojected single-step exact-QP primal trajectory ($\alpha = 0$) on the canonical unit-disk
rotation instance `GameTheory.planarSkew` over `smoothedBallG`. -/
def IsRotUnprojRun (eta : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ v : ℕ → EuclideanSpace ℝ (Fin 2), ∀ t : ℕ,
    v t ∈ velocityPolytope (smoothedBallG (d := 2)) smoothedBallGradG 0 (x t) ∧
    (∀ w ∈ velocityPolytope (smoothedBallG (d := 2)) smoothedBallGradG 0 (x t),
      ‖v t + GameTheory.planarSkew (x t)‖ ^ 2 ≤ ‖w + GameTheory.planarSkew (x t)‖ ^ 2) ∧
    x (t + 1) = x t + eta t • v t

/-- Definitional unfolding of `IsRotUnprojRun`. -/
theorem isRotUnprojRun_def (eta : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) :
    IsRotUnprojRun eta x = (∃ v : ℕ → EuclideanSpace ℝ (Fin 2), ∀ t : ℕ,
      v t ∈ velocityPolytope (smoothedBallG (d := 2)) smoothedBallGradG 0 (x t) ∧
      (∀ w ∈ velocityPolytope (smoothedBallG (d := 2)) smoothedBallGradG 0 (x t),
        ‖v t + GameTheory.planarSkew (x t)‖ ^ 2 ≤ ‖w + GameTheory.planarSkew (x t)‖ ^ 2) ∧
      x (t + 1) = x t + eta t • v t) := rfl

@[simp, grind =] theorem isRotUnprojRun_iff {eta : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin 2)} :
    IsRotUnprojRun eta x ↔ ∃ v : ℕ → EuclideanSpace ℝ (Fin 2), ∀ t : ℕ,
      v t ∈ velocityPolytope (smoothedBallG (d := 2)) smoothedBallGradG 0 (x t) ∧
      (∀ w ∈ velocityPolytope (smoothedBallG (d := 2)) smoothedBallGradG 0 (x t),
        ‖v t + GameTheory.planarSkew (x t)‖ ^ 2 ≤ ‖w + GameTheory.planarSkew (x t)‖ ^ 2) ∧
      x (t + 1) = x t + eta t • v t := Iff.rfl

private lemma neg_planarSkew_mem_vel0 (z : EuclideanSpace ℝ (Fin 2)) :
    -GameTheory.planarSkew z ∈
      velocityPolytope (smoothedBallG (d := 2)) smoothedBallGradG 0 z := fun i _ ↦ by
  rw [zero_mul, zero_add, smoothedBallGradG_apply, real_inner_smul_left, inner_neg_right,
    real_inner_comm, inner_planarSkew_self, neg_zero, mul_zero]

/-- Existence of an unprojected exact-QP rotation trajectory from any initial point `x0`. -/
theorem exists_isRotUnprojRun (x0 : EuclideanSpace ℝ (Fin 2)) (eta : ℕ → ℝ) :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 2), x 0 = x0 ∧ IsRotUnprojRun eta x := by
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec x0 fun t xt ↦ xt + eta t • (-GameTheory.planarSkew xt)
  refine ⟨x, rfl, ⟨fun t ↦ -GameTheory.planarSkew (x t), fun t ↦
    ⟨neg_planarSkew_mem_vel0 (x t), fun w _ ↦ by simp, rfl⟩⟩⟩

/-- Every exact-QP rotation step updates by `x (t + 1) = x t + eta t • (-planarSkew (x t))`. -/
theorem IsRotUnprojRun.step_eq {eta : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hrun : IsRotUnprojRun eta x) (t : ℕ) :
    x (t + 1) = x t + eta t • (-GameTheory.planarSkew (x t)) := by
  obtain ⟨v, hv⟩ := hrun
  have hmin := (hv t).2.1 (-GameTheory.planarSkew (x t)) (neg_planarSkew_mem_vel0 (x t))
  rw [neg_add_cancel, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hmin
  have hv_eq : v t = -GameTheory.planarSkew (x t) := eq_neg_of_add_eq_zero_left
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hmin (sq_nonneg _))))
  rw [(hv t).2.2, hv_eq]

/-- Weak variational inequality gap $\mathrm{Gap}(z) = \sup_{y \in \mathcal{C}}
\langle F(y), z - y \rangle$ on the unit-disk rotation instance. -/
def rotGap (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup {r : ℝ | ∃ y ∈ feasibleSet (smoothedBallG (d := 2)),
    r = ⟪GameTheory.planarSkew y, z - y⟫_ℝ}

/-- Definitional unfolding of `rotGap`. -/
theorem rotGap_def (z : EuclideanSpace ℝ (Fin 2)) :
    rotGap z = sSup {r : ℝ | ∃ y ∈ feasibleSet (smoothedBallG (d := 2)),
      r = ⟪GameTheory.planarSkew y, z - y⟫_ℝ} := rfl

/-- On the planar rotation instance over the unit disk, `rotGap z = ‖z‖`. -/
theorem rotGap_eq_norm (z : EuclideanSpace ℝ (Fin 2)) : rotGap z = ‖z‖ := by
  rw [rotGap_def]
  have hle : ∀ r ∈ {r : ℝ | ∃ y ∈ feasibleSet (smoothedBallG (d := 2)),
      r = ⟪GameTheory.planarSkew y, z - y⟫_ℝ}, r ≤ ‖z‖ := by
    rintro r ⟨y, hy, rfl⟩; rw [inner_sub_right, inner_planarSkew_self, sub_zero]
    have hy1 : ‖y‖ ≤ 1 := by simpa [feasibleSet_smoothedBallG, Metric.mem_closedBall] using hy
    calc ⟪GameTheory.planarSkew y, z⟫_ℝ ≤ ‖GameTheory.planarSkew y‖ * ‖z‖ :=
          real_inner_le_norm _ _
      _ = ‖y‖ * ‖z‖ := by rw [GameTheory.norm_planarSkew]
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hy1 (norm_nonneg _)
      _ = ‖z‖ := one_mul _
  have hmem : ‖z‖ ∈ {r : ℝ | ∃ y ∈ feasibleSet (smoothedBallG (d := 2)),
      r = ⟪GameTheory.planarSkew y, z - y⟫_ℝ} := by
    by_cases hz : z = 0
    · subst hz
      refine ⟨0, ?_, by simp⟩
      rw [feasibleSet_smoothedBallG]
      exact Metric.mem_closedBall_self zero_le_one
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let y : EuclideanSpace ℝ (Fin 2) := (1 / ‖z‖) • (-GameTheory.planarSkew z)
      refine ⟨y, ?_, ?_⟩
      · rw [feasibleSet_smoothedBallG, Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by positivity), norm_neg, GameTheory.norm_planarSkew,
          one_div_mul_cancel hz_pos.ne']
      · rw [inner_sub_right, inner_planarSkew_self, sub_zero]
        have hpy : GameTheory.planarSkew y = (1 / ‖z‖) • z := by
          ext i; fin_cases i
          · change (GameTheory.planarSkew y) 0 = ((1 / ‖z‖) • z) 0
            simp only [y, Fin.isValue, GameTheory.planarSkew_apply_zero, PiLp.smul_apply,
              PiLp.neg_apply, smul_eq_mul, GameTheory.planarSkew_apply_one]; ring
          · change (GameTheory.planarSkew y) 1 = ((1 / ‖z‖) • z) 1
            simp only [y, Fin.isValue, GameTheory.planarSkew_apply_one, PiLp.smul_apply,
              PiLp.neg_apply, smul_eq_mul, GameTheory.planarSkew_apply_zero]; ring
        rw [hpy, real_inner_smul_left, real_inner_self_eq_norm_sq, one_div_mul_eq_div, sq,
          mul_div_cancel_right₀ _ hz_pos.ne']
  exact le_antisymm (csSup_le ⟨‖z‖, hmem⟩ hle) (le_csSup ⟨‖z‖, hle⟩ hmem)

private lemma sum_Ico_sub_seq {α : Type*} [AddCommGroup α] (x : ℕ → α) {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (x (t + 1) - x t) = x b - x a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; abel

/-- Universal impossibility of last-iterate convergence for unprojected single-step primal QP
methods on the planar rotation instance: for any `x0 ≠ 0` and any stepsize sequence
`0 ≤ eta t ≤ 1 / 2`, either `{x t}` fails to converge (when `¬ Summable eta`) or converges to
some `xInf` with `‖xInf‖ ≥ ‖x 0‖ > 0` (when `Summable eta`); in all cases `‖x 0‖ ≤ rotGap (x t)`
for all `t` and `(‖x 0‖ : EReal) ≤ liminf (fun t ↦ (rotGap (x t) : EReal)) atTop`. -/
theorem thm_last_impossible {x0 : EuclideanSpace ℝ (Fin 2)} (hx0 : x0 ≠ 0)
    {eta : ℕ → ℝ} (heta : ∀ t, 0 ≤ eta t ∧ eta t ≤ 1 / 2)
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hx_init : x 0 = x0) (hrun : IsRotUnprojRun eta x) :
    ((¬ Summable eta ↔ ¬ ∃ xInf, Tendsto x atTop (𝓝 xInf)) ∧
      (Summable eta ↔ ∃ xInf, Tendsto x atTop (𝓝 xInf) ∧ ‖x 0‖ ≤ ‖xInf‖)) ∧
    Xor (¬ ∃ xInf, Tendsto x atTop (𝓝 xInf))
      (∃ xInf, Tendsto x atTop (𝓝 xInf) ∧ ‖x 0‖ ≤ ‖xInf‖ ∧ 0 < ‖x 0‖) ∧
    (0 < ‖x 0‖ ∧ (∀ t, ‖x 0‖ ≤ rotGap (x t)) ∧
      ((‖x 0‖ : ℝ) : EReal) ≤ Filter.liminf (fun t ↦ (rotGap (x t) : EReal)) atTop) := by
  have hx0_pos : 0 < ‖x 0‖ := norm_pos_iff.mpr (hx_init ▸ hx0)
  have hnorm_step : ∀ t, ‖x (t + 1)‖ ^ 2 = (1 + (eta t) ^ 2) * ‖x t‖ ^ 2 := fun t ↦ by
    rw [IsRotUnprojRun.step_eq hrun t, norm_add_sq_real, real_inner_smul_right, inner_neg_right,
      real_inner_comm, inner_planarSkew_self, neg_zero, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_of_nonneg (heta t).1, norm_neg, GameTheory.norm_planarSkew]; ring
  have hnorm_mono : ∀ t, ‖x t‖ ≤ ‖x (t + 1)‖ := fun t ↦ by
    have hsq : ‖x t‖ ^ 2 ≤ ‖x (t + 1)‖ ^ 2 := by
      rw [hnorm_step t]; nlinarith [sq_nonneg (eta t), sq_nonneg ‖x t‖]
    nlinarith [norm_nonneg (x t), norm_nonneg (x (t + 1))]
  have hnorm_ge0 : ∀ t, ‖x 0‖ ≤ ‖x t‖ := fun t ↦ by
    induction t with | zero => exact le_rfl | succ k ih => exact ih.trans (hnorm_mono k)
  have hdiff_norm : ∀ t, ‖x (t + 1) - x t‖ = eta t * ‖x t‖ := fun t ↦ by
    rw [IsRotUnprojRun.step_eq hrun t, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (heta t).1, norm_neg, GameTheory.norm_planarSkew]
  have hnot_conv_of_not_summable : ¬ Summable eta → ¬ ∃ xInf, Tendsto x atTop (𝓝 xInf) := by
    intro hns ⟨xInf, hx_lim⟩
    by_cases heta0 : Tendsto eta atTop (𝓝 0)
    · have hnorm_lim : Tendsto (fun t ↦ ⟪x t, xInf⟫_ℝ) atTop (𝓝 (‖xInf‖ ^ 2)) := by
        simpa only [real_inner_self_eq_norm_sq] using
          Filter.Tendsto.inner (𝕜 := ℝ) hx_lim (tendsto_const_nhds (x := xInf))
      have hxInf_pos : 0 < ‖xInf‖ := hx0_pos.trans_le
        (le_of_tendsto_of_tendsto' tendsto_const_nhds hx_lim.norm hnorm_ge0)
      obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hnorm_lim).1
        (‖xInf‖ ^ 2 / 2) (by linarith [sq_pos_of_pos hxInf_pos]))
      obtain ⟨B, hB⟩ := hx_lim.norm.bddAbove_range
      have hB_ge : ∀ t, ‖x t‖ ≤ B := fun t ↦ hB ⟨t, rfl⟩
      have hB_nn : 0 ≤ B := (norm_nonneg (x 0)).trans (hB_ge 0)
      have hsum_bdd : ∀ N, ∑ t ∈ Finset.range N, eta t ≤
          2 * ((2 * B) / ‖xInf‖) + ∑ t ∈ Finset.range T0, eta t := fun N ↦ by
        rcases le_or_gt N T0 with hNT | hTN
        · exact le_add_of_nonneg_of_le (by positivity)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNT) fun t _ _ ↦ (heta t).1)
        · have hsplit := (Finset.sum_range_add_sum_Ico eta hTN.le).symm
          have hIco : (‖xInf‖ ^ 2 / 2) * ∑ t ∈ Finset.Ico T0 N, eta t ≤ (2 * B) * ‖xInf‖ := by
            rw [Finset.mul_sum]
            calc ∑ t ∈ Finset.Ico T0 N, (‖xInf‖ ^ 2 / 2) * eta t
                ≤ ∑ t ∈ Finset.Ico T0 N, eta t * ⟪x t, xInf⟫_ℝ :=
                  Finset.sum_le_sum fun t ht ↦ by
                    rw [mul_comm]
                    exact mul_le_mul_of_nonneg_left (hT0 t (Finset.mem_Ico.mp ht).1).le (heta t).1
              _ = ∑ t ∈ Finset.Ico T0 N, ⟪x (t + 1) - x t, -GameTheory.planarSkew xInf⟫_ℝ :=
                  Finset.sum_congr rfl fun t _ ↦ by
                    rw [IsRotUnprojRun.step_eq hrun t, add_sub_cancel_left, real_inner_smul_left,
                      inner_neg_left, inner_neg_right, neg_neg, inner_planarSkew_planarSkew]
              _ = ⟪∑ t ∈ Finset.Ico T0 N, (x (t + 1) - x t), -GameTheory.planarSkew xInf⟫_ℝ :=
                  (sum_inner (Finset.Ico T0 N) (fun t ↦ x (t + 1) - x t)
                    (-GameTheory.planarSkew xInf)).symm
              _ = ⟪x N - x T0, -GameTheory.planarSkew xInf⟫_ℝ := by
                  rw [sum_Ico_sub_seq x hTN.le]
              _ ≤ ‖x N - x T0‖ * ‖-GameTheory.planarSkew xInf‖ := real_inner_le_norm _ _
              _ ≤ (B + B) * ‖xInf‖ := by
                  rw [norm_neg, GameTheory.norm_planarSkew]
                  exact mul_le_mul_of_nonneg_right
                    ((norm_sub_le (x N) (x T0)).trans (add_le_add (hB_ge N) (hB_ge T0)))
                    (norm_nonneg _)
              _ = (2 * B) * ‖xInf‖ := by ring
          have hIco_le : ∑ t ∈ Finset.Ico T0 N, eta t ≤ 2 * ((2 * B) / ‖xInf‖) := by
            apply le_of_mul_le_mul_left _ (by positivity : 0 < ‖xInf‖ ^ 2 / 2)
            calc (‖xInf‖ ^ 2 / 2) * ∑ t ∈ Finset.Ico T0 N, eta t ≤ (2 * B) * ‖xInf‖ := hIco
              _ = (‖xInf‖ ^ 2 / 2) * (2 * ((2 * B) / ‖xInf‖)) := by
                  field_simp [hxInf_pos.ne']
          linarith
      exact hns (summable_of_sum_range_le (fun t ↦ (heta t).1) hsum_bdd)
    · have hdiff_lim : Tendsto (fun t ↦ ‖x (t + 1) - x t‖) atTop (𝓝 0) := by
        simpa [sub_self, norm_zero] using ((hx_lim.comp (tendsto_add_atTop_nat 1)).sub hx_lim).norm
      exact heta0 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [mul_zero] using hdiff_lim.div_const ‖x 0‖) (fun t ↦ (heta t).1) fun t ↦ by
        rw [le_div_iff₀ hx0_pos, hdiff_norm t]
        exact mul_le_mul_of_nonneg_left (hnorm_ge0 t) (heta t).1)
  have hconv_of_summable : Summable eta →
      ∃ xInf, Tendsto x atTop (𝓝 xInf) ∧ ‖x 0‖ ≤ ‖xInf‖ := by
    intro hsum
    have hsum_sq : Summable (fun t ↦ (eta t) ^ 2) := Summable.of_nonneg_of_le
      (fun t ↦ sq_nonneg _) (fun t ↦ by nlinarith [(heta t).1, (heta t).2]) hsum
    let S : ℝ := ∑' s, (eta s) ^ 2
    have hnorm_sq_bd : ∀ t, ‖x t‖ ^ 2 ≤ ‖x 0‖ ^ 2 * Real.exp S := fun t ↦ by
      have hpart : ∀ k, ‖x k‖ ^ 2 ≤ ‖x 0‖ ^ 2 * Real.exp (∑ s ∈ Finset.range k, (eta s) ^ 2) := by
        intro k; induction k with
        | zero => simp
        | succ m ih =>
          rw [hnorm_step m, Finset.sum_range_succ, Real.exp_add]
          have hexp : 1 + (eta m) ^ 2 ≤ Real.exp ((eta m) ^ 2) := by
            linarith [Real.add_one_le_exp ((eta m) ^ 2)]
          calc (1 + (eta m) ^ 2) * ‖x m‖ ^ 2
              ≤ Real.exp ((eta m) ^ 2) * (‖x 0‖ ^ 2 *
                  Real.exp (∑ s ∈ Finset.range m, (eta s) ^ 2)) :=
                mul_le_mul hexp ih (sq_nonneg _) (Real.exp_pos _).le
            _ = _ := by ring
      exact (hpart t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (hsum_sq.sum_le_tsum (Finset.range t) fun _ _ ↦ sq_nonneg _)) (sq_nonneg _))
    let B : ℝ := ‖x 0‖ * Real.exp (S / 2)
    have hnorm_bd : ∀ t, ‖x t‖ ≤ B := fun t ↦ by
      have hsq : ‖x t‖ ^ 2 ≤ B ^ 2 := by
        rw [show B ^ 2 = ‖x 0‖ ^ 2 * Real.exp S by
          dsimp only [B]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring]
        exact hnorm_sq_bd t
      nlinarith [norm_nonneg (x t), (by positivity : 0 ≤ B)]
    have hsum_dist : Summable (fun t ↦ dist (x t) (x (t + 1))) :=
      Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun t ↦ by
        rw [dist_comm, dist_eq_norm, hdiff_norm t, mul_comm (eta t)]
        exact mul_le_mul_of_nonneg_right (hnorm_bd t) (heta t).1) (hsum.mul_left B)
    obtain ⟨xInf, hx_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_dist)
    exact ⟨xInf, hx_lim, le_of_tendsto_of_tendsto' tendsto_const_nhds hx_lim.norm hnorm_ge0⟩
  have hiff1 : ¬ Summable eta ↔ ¬ ∃ xInf, Tendsto x atTop (𝓝 xInf) := ⟨hnot_conv_of_not_summable,
    fun hnc hs ↦ hnc (let ⟨xInf, hl, _⟩ := hconv_of_summable hs; ⟨xInf, hl⟩)⟩
  have hiff2 : Summable eta ↔ ∃ xInf, Tendsto x atTop (𝓝 xInf) ∧ ‖x 0‖ ≤ ‖xInf‖ :=
    ⟨hconv_of_summable, fun ⟨xInf, hl, _⟩ ↦
      by_contra fun hns ↦ hnot_conv_of_not_summable hns ⟨xInf, hl⟩⟩
  have hxor : Xor (¬ ∃ xInf, Tendsto x atTop (𝓝 xInf))
      (∃ xInf, Tendsto x atTop (𝓝 xInf) ∧ ‖x 0‖ ≤ ‖xInf‖ ∧ 0 < ‖x 0‖) := by
    by_cases hs : Summable eta
    · obtain ⟨xInf, hl, hle⟩ := hconv_of_summable hs
      exact Or.inr ⟨⟨xInf, hl, hle, hx0_pos⟩, not_not.mpr ⟨xInf, hl⟩⟩
    · exact Or.inl ⟨hnot_conv_of_not_summable hs,
        fun ⟨xInf, hl, _⟩ ↦ hnot_conv_of_not_summable hs ⟨xInf, hl⟩⟩
  have hgap_all : ∀ t, ‖x 0‖ ≤ rotGap (x t) := fun t ↦ by rw [rotGap_eq_norm]; exact hnorm_ge0 t
  have hliminf : ((‖x 0‖ : ℝ) : EReal) ≤ Filter.liminf (fun t ↦ (rotGap (x t) : EReal)) atTop :=
    Filter.le_liminf_of_le (hf := by isBoundedDefault)
      (Eventually.of_forall fun t ↦ EReal.coe_le_coe_iff.mpr (hgap_all t))
  exact ⟨⟨hiff1, hiff2⟩, hxor, hx0_pos, hgap_all, hliminf⟩

end LastIterateImpossibility

end Papers.arxiv_2609_32981
end
