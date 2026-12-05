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

import PaperLib.Optimization.FirstOrder.AdaptiveStepsize

/-!
# Parameter-Free Single-Loop OPCGM (`\label{alg:free}`, `\label{thm:free}`)

This module formalizes Section 6 (`\label{sec:universal}`: Algorithm 3 `\label{alg:free}` and
Theorem 6.1 `\label{thm:free}`) of *Primal Methods for Constrained Variational Inequalities: Optimal
Rates, Feasibility Trade-offs, and Lower Bounds* (`arXiv:2609.32981`, compiled source
`main_5.tex`).

## Main declarations

* `algFreeAvg`, `IsAlgFreeRun`, `IsAlgFreeRun.x_mem_closedBall`, `IsAlgFreeRun.x_norm_le`,
  `exists_isAlgFreeRun`:
  uniformly averaged iterate, trajectory predicate, uniform safeguard-ball boundedness, and
  unconditional trajectory existence for Algorithm 3 (`\label{alg:free}`).
* `thm_free`, `thm_free_witness`:
  $\mathcal{O}(1/\sqrt{T})$ optimality gap and $\mathcal{O}(1)$ uniform feasibility violation
  bound with constants independent of $T$, plus a non-degenerate 2D benchmark witness on
  `unitDiskStrongWitness`.

## Source correspondence

Anchored to `main_5.tex`, Section `\label{sec:universal}`:
* `\label{alg:free}`: `algFreeAvg`, `IsAlgFreeRun`, `exists_isAlgFreeRun`.
* `\label{thm:free}`: `thm_free`, `thm_free_witness`.

## Proof notes

* In the feasibility proof of Theorem 6.1 (`\label{thm:free}`, `main_5.tex` lines 704–718),
  multiplying $h_{t+1} \le (1 - 1/(t+1)) h_t + C'/\sqrt{t+1}$ by $(t+1)$ yields an extra
  $C'\sqrt{t+1}$ term rather than $C'$, and $\frac{1}{T}\sum_{t=T_0+1}^{T-1} C' = \Theta(C')$.
  Since safeguard boundedness $\lVert x_t \rVert \le R$ already gives the uniform bound
  $g_i(x_t) \le 2 L_g R$ at every step, the compiled statement of Theorem 6.1
  ($\max_i g_i(\bar{x}_T) \le C_2 + C_3 / \sqrt{T}$) holds verbatim with $C_2 = 2 L_g R$ and
  $C_3 = 0$.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2609_32981

/-! ### Parameter-Free Single-Loop OPCGM (`\label{alg:free}`, `\label{thm:free}`) -/

section ParameterFree

variable {d m : ℕ}

/-- Uniformly averaged iterate $\bar{x}_T = \frac{1}{T} \sum_{t=0}^{T-1} x_t$ returned by the
parameter-free single-loop primal QP method. -/
def algFreeAvg (T : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t

/-- Definitional unfolding of `algFreeAvg`. -/
theorem algFreeAvg_def (T : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    algFreeAvg T x = (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t := rfl

/-- Trajectory predicate for the parameter-free single-loop primal QP method with radius bound `R`,
horizon `T`, stepsize $\eta_t = \alpha_t = 1/\sqrt{t+1}$, velocity safeguard
$V_t = 4\|F(x_t)\| + 2\alpha_t R + 1$, QP tolerance $\|F(x_t)\|^2 / (t + 1)$, and ball projection
`TauCeti.projClosedBall 0 R`. -/
def IsAlgFreeRun
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (R : ℝ) (T : ℕ) (x y v : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  x 0 ∈ feasibleSet g ∧
    ∀ t < T,
      let s := 1 / Real.sqrt ((t : ℝ) + 1)
      IsApproxQP F g gradG s (4 * ‖F (x t)‖ + 2 * s * R + 1)
        (‖F (x t)‖ ^ 2 / ((t : ℝ) + 1)) (x t) (v t) ∧
      y (t + 1) = x t + s • v t ∧
      x (t + 1) = TauCeti.projClosedBall 0 R (y (t + 1))

/-- Definitional unfolding of `IsAlgFreeRun`. -/
theorem isAlgFreeRun_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (R : ℝ) (T : ℕ) (x y v : ℕ → EuclideanSpace ℝ (Fin d)) : IsAlgFreeRun F g gradG R T x y v =
      (x 0 ∈ feasibleSet g ∧ ∀ t < T, let s := 1 / Real.sqrt ((t : ℝ) + 1)
        IsApproxQP F g gradG s (4 * ‖F (x t)‖ + 2 * s * R + 1) (‖F (x t)‖ ^ 2 / ((t : ℝ) + 1))
          (x t) (v t) ∧
        y (t + 1) = x t + s • v t ∧ x (t + 1) = TauCeti.projClosedBall 0 R (y (t + 1))) := rfl

@[simp, grind =] theorem isAlgFreeRun_iff
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R : ℝ} {T : ℕ} {x y v : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsAlgFreeRun F g gradG R T x y v ↔ x 0 ∈ feasibleSet g ∧ ∀ t < T,
      let s := 1 / Real.sqrt ((t : ℝ) + 1)
      IsApproxQP F g gradG s (4 * ‖F (x t)‖ + 2 * s * R + 1)
        (‖F (x t)‖ ^ 2 / ((t : ℝ) + 1)) (x t) (v t) ∧
      y (t + 1) = x t + s • v t ∧ x (t + 1) = TauCeti.projClosedBall 0 R (y (t + 1)) := Iff.rfl

/-- Every iterate `x t` (`t ≤ T`) of `IsAlgFreeRun` lies in `Metric.closedBall 0 R`. -/
theorem IsAlgFreeRun.x_mem_closedBall
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D Lg lg R : ℝ} {T : ℕ} {x y v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hg : AssumpG g gradG D Lg lg) (hDR : D ≤ R)
    (hrun : IsAlgFreeRun F g gradG R T x y v) {t : ℕ} (ht : t ≤ T) :
    x t ∈ Metric.closedBall 0 R := by
  cases t with
  | zero => exact Metric.closedBall_subset_closedBall hDR (hg.subset_closedBall hrun.1)
  | succ k =>
    rw [(hrun.2 k (Nat.lt_of_succ_le ht)).2.2]
    exact TauCeti.mem_closedBall_projClosedBall (hg.D_pos.le.trans hDR) _

/-- Every iterate `x t` (`t ≤ T`) of `IsAlgFreeRun` satisfies `‖x t‖ ≤ R`. -/
theorem IsAlgFreeRun.x_norm_le
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D Lg lg R : ℝ} {T : ℕ} {x y v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hg : AssumpG g gradG D Lg lg) (hDR : D ≤ R)
    (hrun : IsAlgFreeRun F g gradG R T x y v) {t : ℕ} (ht : t ≤ T) : ‖x t‖ ≤ R := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using hrun.x_mem_closedBall hg hDR ht

/-- Unconditional existence of an exact-QP trajectory satisfying `IsAlgFreeRun` from any
feasible initial point `x0 ∈ feasibleSet g`. -/
theorem exists_isAlgFreeRun
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R D Lg lg : ℝ} (hg : AssumpG g gradG D Lg lg) (hDR : D ≤ R)
    {x0 : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ feasibleSet g) (T : ℕ) :
    ∃ x y v : ℕ → EuclideanSpace ℝ (Fin d), x 0 = x0 ∧ IsAlgFreeRun F g gradG R T x y v := by
  have hex : ∀ (t : ℕ) (z : EuclideanSpace ℝ (Fin d)), z ∈ Metric.closedBall 0 R →
      ∃ w, IsExactQP F g gradG (1 / Real.sqrt ((t : ℝ) + 1))
        (4 * ‖F z‖ + 2 * (1 / Real.sqrt ((t : ℝ) + 1)) * R + 1) z w := fun t z hz ↦ by
    obtain ⟨zStar, hzStar⟩ := hg.nonempty
    have hzR : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    let s := 1 / Real.sqrt ((t : ℝ) + 1)
    have hVR : 2 * s * R ≤ 4 * ‖F z‖ + 2 * s * R + 1 := by linarith [norm_nonneg (F z)]
    have hz_diff : ‖zStar - z‖ ≤ 2 * R := by
      linarith [norm_sub_le zStar z, (hg.norm_le_D hzStar).trans hDR]
    exact exists_isExactQP_of_nonempty
      ⟨s • (zStar - z), smul_sub_mem_augVelocityPolytope hg.convex
        (fun i ↦ (hg.smooth i).hasFDerivAt z) (by positivity) hVR hzStar hz_diff⟩
  have hR_nn : 0 ≤ R := hg.D_pos.le.trans hDR
  let state : ℕ → {z : EuclideanSpace ℝ (Fin d) // z ∈ Metric.closedBall 0 R} :=
    Nat.rec ⟨x0, Metric.closedBall_subset_closedBall hDR (hg.subset_closedBall hx0)⟩
      fun t st ↦ ⟨TauCeti.projClosedBall 0 R (st.1 + (1 / Real.sqrt ((t : ℝ) + 1)) •
        Classical.choose (hex t st.1 st.2)), TauCeti.mem_closedBall_projClosedBall hR_nn _⟩
  let x : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ (state t).1
  let v : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ Classical.choose (hex t (state t).1 (state t).2)
  let y : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦
    if t = 0 then x0 else x (t - 1) + (1 / Real.sqrt (((t - 1 : ℕ) : ℝ) + 1)) • v (t - 1)
  refine ⟨x, y, v, rfl, hx0, fun t _ ↦ ?_⟩
  exact ⟨(Classical.choose_spec (hex t (state t).1 (state t).2)).isApproxQP.mono_eps
    (by positivity), by simp [y], rfl⟩

private lemma algFreeAvg_sub_eq {T : ℕ} (hT : 1 ≤ T) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    algFreeAvg T x - z = (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, (x t - z) := by
  have hT_pos : (0 : ℝ) < T := by positivity
  have hz : z = (1 / (T : ℝ)) • ∑ _t ∈ Finset.range T, z := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      one_div_mul_cancel hT_pos.ne', one_smul]
  rw [algFreeAvg_def]; conv_lhs => rhs; rw [hz]
  rw [← smul_sub, ← Finset.sum_sub_distrib]

private lemma sum_range_inv_sqrt_le (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 : ℝ) / Real.sqrt ((t : ℝ) + 1) ≤ 2 * Real.sqrt T := by
  have hstep : ∀ t : ℕ, (1 : ℝ) / Real.sqrt ((t : ℝ) + 1) ≤
      2 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt t) := fun t ↦ by
    have ht1 : 0 < Real.sqrt ((t + 1 : ℕ) : ℝ) := by positivity
    have hle : Real.sqrt t ≤ Real.sqrt ((t + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    rw [show ((t : ℝ) + 1) = ((t + 1 : ℕ) : ℝ) by push_cast; ring, div_le_iff₀ ht1]
    calc (1 : ℝ) = ((t + 1 : ℕ) : ℝ) - (t : ℝ) := by push_cast; ring
      _ = (Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt t) *
            (Real.sqrt ((t + 1 : ℕ) : ℝ) + Real.sqrt t) := by
          nlinarith [Real.sq_sqrt (Nat.cast_nonneg (t + 1)), Real.sq_sqrt (Nat.cast_nonneg t)]
      _ ≤ (Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt t) * (2 * Real.sqrt ((t + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hle)
      _ = 2 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt t) * Real.sqrt ((t + 1 : ℕ) : ℝ) := by ring
  calc ∑ t ∈ Finset.range T, (1 : ℝ) / Real.sqrt ((t : ℝ) + 1)
      ≤ ∑ t ∈ Finset.range T, 2 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt t) :=
        Finset.sum_le_sum fun t _ ↦ hstep t
    _ = 2 * (Real.sqrt T - Real.sqrt (0 : ℕ)) := by
        rw [← Finset.mul_sum]; congr 1; exact Finset.sum_range_sub (fun t : ℕ ↦ Real.sqrt t) T
    _ = 2 * Real.sqrt T := by simp

/-- Parameter-free optimality gap and uniform feasibility bound:
for any `F, g, gradG` satisfying `AssumpF` and `AssumpG` with `D ≤ R`, there exist constants
`C1, C2, C3 ≥ 0` independent of `T` such that every horizon `T ≥ 2` and every trajectory
`IsAlgFreeRun F g gradG R T x y v` achieves `⟪F z, algFreeAvg T x - z⟫_ℝ ≤ C1 / √T` and
`g i (algFreeAvg T x) ≤ C2 + C3 / √T`. -/
theorem thm_free
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF D Lg lg : ℝ} (hF : AssumpF F R LF) (hg : AssumpG g gradG D Lg lg) (hDR : D ≤ R) :
    ∃ C1 C2 C3 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ C3 ∧
      ∀ {T : ℕ}, 2 ≤ T → ∀ {x y v : ℕ → EuclideanSpace ℝ (Fin d)},
        IsAlgFreeRun F g gradG R T x y v →
        (∀ z ∈ feasibleSet g, ⟪F z, algFreeAvg T x - z⟫_ℝ ≤ C1 / Real.sqrt T) ∧
        (∀ i, g i (algFreeAvg T x) ≤ C2 + C3 / Real.sqrt T) := by
  let Vmax : ℝ := 4 * LF + 2 * R + 1
  let C1 : ℝ := 2 * R ^ 2 + Vmax ^ 2 + 4 * R * LF; let C2 : ℝ := 2 * Lg * R
  have hR_nn : 0 ≤ R := hg.D_pos.le.trans hDR; have hLF_nn : 0 ≤ LF := hF.nonneg
  have hVmax_nn : 0 ≤ Vmax := by positivity
  refine ⟨C1, C2, 0, by positivity, mul_nonneg (mul_nonneg zero_le_two hg.Lg_nonneg) hR_nn,
    le_rfl, fun {T} hT {x y v} hrun ↦ ⟨fun z hz ↦ ?_, fun i ↦ ?_⟩⟩
  · obtain ⟨zStar, hzStar⟩ := hg.nonempty
    have hzR : ‖z‖ ≤ R := (hg.norm_le_D hz).trans hDR
    have hz_ball : z ∈ Metric.closedBall 0 R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hzR
    have hstep : ∀ t < T, ⟪F z, x t - z⟫_ℝ ≤
        (Real.sqrt ((t : ℝ) + 1) / 2) * (‖z - x t‖ ^ 2 - ‖z - x (t + 1)‖ ^ 2) +
          (Vmax ^ 2 / 2 + 2 * R * LF) * (1 / Real.sqrt ((t : ℝ) + 1)) := by
      intro t ht; have hxt_ball := hrun.x_mem_closedBall hg hDR ht.le
      have hxtR : ‖x t‖ ≤ R := hrun.x_norm_le hg hDR ht.le
      have hFx_le : ‖F (x t)‖ ≤ LF := hF.norm_le hxt_ball
      let eta : ℝ := 1 / Real.sqrt ((t : ℝ) + 1); have heta_pos : 0 < eta := by positivity
      have ht1_le : (1 : ℝ) ≤ (t : ℝ) + 1 := by have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
      have heta_le1 : eta ≤ 1 := (div_le_one (by positivity)).mpr
        (Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt ht1_le))
      have hv_bd : ‖v t‖ ≤ Vmax := (hrun.2 t ht).1.2.1.2.trans (by
        have : 2 * eta * R ≤ 2 * R := by nlinarith
        dsimp only [Vmax]; linarith)
      have hvi := approxQP_vi_ineq hg.convex (fun i ↦ (hg.smooth i).hasFDerivAt (x t)) heta_pos.le
        le_rfl (by linarith [norm_nonneg (F (x t))]) hzStar ((hg.norm_le_D hzStar).trans hDR) hxtR
        (hrun.2 t ht).1 hz hzR
      have hsqrt_eps : Real.sqrt (‖F (x t)‖ ^ 2 / ((t : ℝ) + 1)) ≤ LF * eta := by
        rw [show ‖F (x t)‖ ^ 2 / ((t : ℝ) + 1) = (‖F (x t)‖ * eta) ^ 2 by
          dsimp only [eta]; rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity),
            mul_one_div], Real.sqrt_sq (mul_nonneg (norm_nonneg _) heta_pos.le)]
        exact mul_le_mul_of_nonneg_right hFx_le heta_pos.le
      have hmono : ⟪F z, x t - z⟫_ℝ ≤ ⟪F (x t), x t - z⟫_ℝ := by
        have hm := hF.monotone (x t) (mem_univ _) z (mem_univ _)
        rw [inner_sub_left] at hm; linarith
      have hpol : ⟪v t, z - x t⟫_ℝ =
          (1 / (2 * eta)) * (‖z - x t‖ ^ 2 - ‖z - y (t + 1)‖ ^ 2) + (eta / 2) * ‖v t‖ ^ 2 := by
        have hsq : ‖z - y (t + 1)‖ ^ 2 =
            ‖z - x t‖ ^ 2 - 2 * eta * ⟪v t, z - x t⟫_ℝ + eta ^ 2 * ‖v t‖ ^ 2 := by
          rw [show z - y (t + 1) = (z - x t) - eta • v t by rw [(hrun.2 t ht).2.1]; abel,
            norm_sub_sq_real, norm_smul, Real.norm_of_nonneg heta_pos.le, real_inner_smul_right,
            real_inner_comm (z - x t) (v t)]; ring
        field_simp [heta_pos.ne']; linarith
      have hnonexp : ‖z - x (t + 1)‖ ^ 2 ≤ ‖z - y (t + 1)‖ ^ 2 := by
        rw [norm_sub_rev z (x (t + 1)), norm_sub_rev z (y (t + 1)), (hrun.2 t ht).2.2]
        exact TauCeti.norm_projClosedBall_sub_sq_le 0 R (y (t + 1)) hz_ball
      have h1 := mul_le_mul_of_nonneg_left (show ‖z - x t‖ ^ 2 - ‖z - y (t + 1)‖ ^ 2 ≤
        ‖z - x t‖ ^ 2 - ‖z - x (t + 1)‖ ^ 2 by linarith) (by positivity : 0 ≤ 1 / (2 * eta))
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_bd 2)
        (by positivity : 0 ≤ eta / 2)
      have hc1 : 1 / (2 * eta) = Real.sqrt ((t : ℝ) + 1) / 2 := by
        have hsq_pos : 0 < Real.sqrt ((t : ℝ) + 1) := by positivity
        dsimp only [eta]; field_simp [hsq_pos.ne']
      have hcomb : ⟪F z, x t - z⟫_ℝ ≤ (1 / (2 * eta)) * (‖z - x t‖ ^ 2 - ‖z - x (t + 1)‖ ^ 2) +
          (Vmax ^ 2 / 2 + 2 * R * LF) * eta := by
        have h3 := mul_le_mul_of_nonneg_left hsqrt_eps (by linarith : 0 ≤ 2 * R); linarith
      rwa [hc1] at hcomb
    have hsum_le : ∑ t ∈ Finset.range T, ⟪F z, x t - z⟫_ℝ ≤ C1 * Real.sqrt T := by
      have h1 := Finset.sum_le_sum fun t (ht : t ∈ Finset.range T) ↦
        hstep t (Finset.mem_range.mp ht)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      have habel : ∑ t ∈ Finset.range T, (Real.sqrt ((t : ℝ) + 1) / 2) *
          (‖z - x t‖ ^ 2 - ‖z - x (t + 1)‖ ^ 2) ≤ (Real.sqrt T / 2) * (4 * R ^ 2) := by
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0); subst hn
        have hbd := Optimization.sum_mul_sub_le_mul_of_bdd
          (A := fun t ↦ Real.sqrt ((t : ℝ) + 1) / 2)
          (B := fun t ↦ ‖z - x t‖ ^ 2) (n := n) (M := 4 * R ^ 2) (by positivity)
          (fun k _ ↦ div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by push_cast; linarith))
            zero_le_two) (sq_nonneg _) fun t ht ↦ by
          have hsub : ‖z - x t‖ ≤ 2 * R := by
            linarith [norm_sub_le z (x t), hzR, hrun.x_norm_le hg hDR (by omega : t ≤ n + 1)]
          calc ‖z - x t‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsub 2
            _ = 4 * R ^ 2 := by ring
        simpa [Nat.cast_succ] using hbd
      have hsqrt_sum := mul_le_mul_of_nonneg_left (sum_range_inv_sqrt_le T)
        (by positivity : 0 ≤ Vmax ^ 2 / 2 + 2 * R * LF)
      have hC1_eq : (Real.sqrt T / 2) * (4 * R ^ 2) +
          (Vmax ^ 2 / 2 + 2 * R * LF) * (2 * Real.sqrt T) = C1 * Real.sqrt T := by
        dsimp only [C1]; ring
      linarith
    have hT_pos : (0 : ℝ) < T := by positivity
    rw [algFreeAvg_sub_eq (by omega : 1 ≤ T), real_inner_smul_right, inner_sum]
    calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ⟪F z, x t - z⟫_ℝ
        ≤ (1 / (T : ℝ)) * (C1 * Real.sqrt T) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = C1 / Real.sqrt T := by
          rw [one_div_mul_eq_div, div_eq_div_iff hT_pos.ne' (Real.sqrt_pos.mpr hT_pos).ne',
            mul_assoc, Real.mul_self_sqrt hT_pos.le]
  · obtain ⟨zStar, hzStar⟩ := hg.nonempty
    have hzStar_R : ‖zStar‖ ≤ R := (hg.norm_le_D hzStar).trans hDR
    have hT_pos : (0 : ℝ) < T := by positivity
    let w : ℕ → ℝ := fun _ ↦ 1 / (T : ℝ)
    have hw_sum : ∑ _t ∈ Finset.range T, w _t = 1 := by
      dsimp only [w]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one_div_cancel hT_pos.ne']
    have hjensen := (hg.convex i).map_sum_le (fun _ _ ↦ by positivity) hw_sum
      (fun _ _ ↦ mem_univ _) (p := x)
    simp only [smul_eq_mul] at hjensen
    have hpt : ∀ t ∈ Finset.range T, g i (x t) ≤ C2 := fun t ht ↦ by
      have hxtR := hrun.x_norm_le hg hDR (Finset.mem_range.mp ht).le
      have hlip := (abs_le.mp (hg.lipschitz i (x t) zStar)).2
      have hnorm : ‖x t - zStar‖ ≤ 2 * R := by linarith [norm_sub_le (x t) zStar]
      linarith [hzStar i, mul_le_mul_of_nonneg_left hnorm hg.Lg_nonneg]
    have hsum_le : ∑ t ∈ Finset.range T, w t * g i (x t) ≤ C2 :=
      (Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hpt t ht) (by positivity)).trans_eq
        (by rw [← Finset.sum_mul, hw_sum, one_mul])
    rw [show algFreeAvg T x = ∑ t ∈ Finset.range T, w t • x t by
      rw [algFreeAvg_def, Finset.smul_sum]]; linarith [zero_div (Real.sqrt T)]

/-- Non-degenerate 2D benchmark witness for `exists_isAlgFreeRun` and `thm_free` on
`unitDiskStrongWitness`. -/
theorem thm_free_witness (T : ℕ) (hT : 2 ≤ T) :
    ∃ C1 C2 C3 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ C3 ∧
      ∃ x y v : ℕ → EuclideanSpace ℝ (Fin 2),
        x 0 = 0 ∧ IsAlgFreeRun id (smoothedBallG (d := 2)) smoothedBallGradG 3 T x y v ∧
        (∀ z ∈ feasibleSet (smoothedBallG (d := 2)),
          ⟪id z, algFreeAvg T x - z⟫_ℝ ≤ C1 / Real.sqrt T) ∧
        (∀ i, smoothedBallG (d := 2) i (algFreeAvg T x) ≤ C2 + C3 / Real.sqrt T) := by
  obtain ⟨hF, hg, -, -, -, -⟩ := unitDiskStrongWitness
  obtain ⟨C1, C2, C3, hC1, hC2, hC3, hrate⟩ := thm_free hF hg (by norm_num : (1 : ℝ) ≤ 3)
  obtain ⟨x, y, v, hx0, hrun⟩ := exists_isAlgFreeRun hg (by norm_num : (1 : ℝ) ≤ 3)
    (by rw [feasibleSet_smoothedBallG]; exact Metric.mem_closedBall_self zero_le_one) T
  exact ⟨C1, C2, C3, hC1, hC2, hC3, x, y, v, hx0, hrun, hrate hT hrun⟩

end ParameterFree

end Papers.arxiv_2609_32981
end
