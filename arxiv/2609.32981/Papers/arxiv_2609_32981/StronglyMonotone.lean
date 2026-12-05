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

import PaperLib.Optimization.GameTheory.CoerciveInequality
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Strongly Monotone OPCGM, Last-Iterate Convergence, and Counterexamples

This module formalizes Section 3 (`\label{sec:strong}`: Algorithm 1 `\label{alg:strong}`, Theorem
`\label{thm:strong}`) and `\label{thm:last_strong}` of *Primal Methods for Constrained Variational
Inequalities: Optimal Rates, Feasibility Trade-offs, and Lower Bounds* (`arXiv:2609.32981`,
`main_5.tex`), plus counterexamples and repaired bounds.

## Main declarations

* `algStrongAvg`, `IsAlgStrongRun`, `exists_isAlgStrongRun`: averaged iterate $\bar{x}_T$,
  trajectory relation over the velocity polytope, and trajectory existence in Lean with standard
  axioms.
* `thm_strong_opt`: optimal $\mathcal{O}(1/T)$ variational inequality optimality gap bound.
* `thm_strong_feas_of_zero_mem`, `thm_last_strong_feas_of_zero_mem`: $\mathcal{O}(1/T)$
  feasibility rates for $\bar{x}_T$ and $x_T$ whenever $0 \in \mathcal{C}$.
* `thm_strong_feas_repaired`, `thm_last_strong_repaired`: repaired $\mathcal{O}(1/T)$ feasibility
  and last-iterate bounds under $0 \le \langle F(x^*), z - x^* \rangle$ on $\overline{B}(0, R)$.
* `ceF`, `ceG`, `ceGradG`, `erratum_lem_proj_inactive`, `erratum_thm_strong_feas`,
  `erratum_thm_last_strong`: concrete 2D $(7, 24)$ counterexample with all standing hypotheses.
* `unitDisk_strong_benchmark`: non-vacuity benchmark on `unitDiskStrongWitness`.

## Source correspondence

Anchored to `main_5.tex`:
* `\label{alg:strong}`: `algStrongAvg`, `IsAlgStrongRun`, `exists_isAlgStrongRun`.
* `\label{eq:strong_opt}`: `thm_strong_opt`.
* `\label{eq:strong_feas}`: `thm_strong_feas_of_zero_mem`, `thm_strong_feas_repaired`.
* `\label{thm:last_strong}`: `thm_last_strong_feas_of_zero_mem`, `thm_last_strong_repaired`.

## Formalization notes

* `\label{lem:proj_inactive}`, `\label{eq:strong_feas}`, and `\label{thm:last_strong}` in
  `arXiv:2609.32981` omit a condition forcing iterates into $\mathrm{int}(\overline{B}(0, R))$
  (e.g. $0 \le \langle F(x^*), z - x^* \rangle$ on $\overline{B}(0, R)$). On `(ceF, ceG)` all
  standing assumptions hold with $R > 2D$, yet iterates lock onto infeasible $(7, 24)$ ($t \ge 1$).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2609_32981

/-! ### Algorithm 1: Definition, Trajectory Existence, and Averaging Identities -/

section Algorithm1

variable {d m : ℕ}

/-- Linearly weighted averaged iterate $\bar{x}_T = \frac{2}{T(T-1)}\sum_{t=1}^{T-1} t\, x_t$
returned by the strongly monotone primal gradient algorithm. -/
def algStrongAvg (T : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (2 / ((T : ℝ) * ((T : ℝ) - 1))) • ∑ t ∈ Finset.Ico 1 T, (t : ℝ) • x t

/-- Definitional unfolding of `algStrongAvg`. -/
theorem algStrongAvg_def (T : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    algStrongAvg T x =
      (2 / ((T : ℝ) * ((T : ℝ) - 1))) • ∑ t ∈ Finset.Ico 1 T, (t : ℝ) • x t := rfl

/-- Trajectory relation for the strongly monotone primal gradient algorithm with horizon `T`,
strong monotonicity parameter `mu`, safeguard radius `R`, operator bound `LF`, boundary
aggressiveness `alpha = 2 * mu`, velocity bound `V = 4 * LF + 4 * mu * R`, stepsizes
`1 / (mu * (t + 1))`, and QP precision `LF ^ 2 / T ^ 2`. -/
def IsAlgStrongRun
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mu R LF : ℝ) (T : ℕ) (x y v : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  x 0 ∈ feasibleSet g ∧
    (∀ t < T, IsApproxQP F g gradG (2 * mu) (4 * LF + 4 * mu * R)
      (LF ^ 2 / (T : ℝ) ^ 2) (x t) (v t)) ∧
    (∀ t < T, y (t + 1) = x t + (1 / (mu * ((t : ℝ) + 1))) • v t) ∧
    (∀ t < T, x (t + 1) = TauCeti.projClosedBall 0 R (y (t + 1)))

/-- Definitional unfolding of `IsAlgStrongRun`. -/
theorem isAlgStrongRun_def
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mu R LF : ℝ) (T : ℕ) (x y v : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsAlgStrongRun F g gradG mu R LF T x y v =
      (x 0 ∈ feasibleSet g ∧
        (∀ t < T, IsApproxQP F g gradG (2 * mu) (4 * LF + 4 * mu * R)
          (LF ^ 2 / (T : ℝ) ^ 2) (x t) (v t)) ∧
        (∀ t < T, y (t + 1) = x t + (1 / (mu * ((t : ℝ) + 1))) • v t) ∧
        (∀ t < T, x (t + 1) = TauCeti.projClosedBall 0 R (y (t + 1)))) := rfl

/-- Characterization of `IsAlgStrongRun`. -/
@[simp, grind =]
theorem isAlgStrongRun_iff
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {mu R LF : ℝ} {T : ℕ} {x y v : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsAlgStrongRun F g gradG mu R LF T x y v ↔
      x 0 ∈ feasibleSet g ∧
        (∀ t < T, IsApproxQP F g gradG (2 * mu) (4 * LF + 4 * mu * R)
          (LF ^ 2 / (T : ℝ) ^ 2) (x t) (v t)) ∧
        (∀ t < T, y (t + 1) = x t + (1 / (mu * ((t : ℝ) + 1))) • v t) ∧
        (∀ t < T, x (t + 1) = TauCeti.projClosedBall 0 R (y (t + 1))) := Iff.rfl

/-- Every iterate `x t` (`t ≤ T`) of `IsAlgStrongRun` lies in `Metric.closedBall 0 R`. -/
theorem IsAlgStrongRun.x_mem_closedBall
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D Lg lg mu R LF : ℝ} {T : ℕ} {x y v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hg : AssumpG g gradG D Lg lg) (hDR : D ≤ R)
    (hrun : IsAlgStrongRun F g gradG mu R LF T x y v) {t : ℕ} (ht : t ≤ T) :
    x t ∈ Metric.closedBall 0 R := by
  cases t with
  | zero => exact Metric.closedBall_subset_closedBall hDR (hg.subset_closedBall hrun.1)
  | succ k =>
      rw [hrun.2.2.2 k ht]; exact TauCeti.mem_closedBall_projClosedBall (hg.D_pos.le.trans hDR) _

/-- Every iterate `x t` (`t ≤ T`) of `IsAlgStrongRun` satisfies `‖x t‖ ≤ R`. -/
theorem IsAlgStrongRun.x_norm_le
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D Lg lg mu R LF : ℝ} {T : ℕ} {x y v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hg : AssumpG g gradG D Lg lg) (hDR : D ≤ R)
    (hrun : IsAlgStrongRun F g gradG mu R LF T x y v) {t : ℕ} (ht : t ≤ T) : ‖x t‖ ≤ R := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using hrun.x_mem_closedBall hg hDR ht

/-- Unconditional existence of an exact-QP trajectory `(x, y, v)` satisfying `IsAlgStrongRun` from
any feasible initial point `x0 ∈ feasibleSet g`. -/
theorem exists_isAlgStrongRun
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF D Lg lg mu : ℝ}
    (hF : AssumpF F R LF) (hg : AssumpG g gradG D Lg lg)
    (hmu : 0 < mu) (hDR : D ≤ R)
    {x0 : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ feasibleSet g) (T : ℕ) :
    ∃ x y v : ℕ → EuclideanSpace ℝ (Fin d),
      x 0 = x0 ∧ IsAlgStrongRun F g gradG mu R LF T x y v := by
  have hex : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∃ w, IsExactQP F g gradG (2 * mu) (4 * LF + 4 * mu * R) z w := fun z hz ↦ by
    obtain ⟨zStar, hzStar⟩ := hg.nonempty
    have hz_R : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    exact exists_isExactQP_of_nonempty
      ⟨(2 * mu) • (zStar - z), smul_sub_mem_augVelocityPolytope hg.convex
        (fun i ↦ (hg.smooth i).hasFDerivAt z) (by linarith) (by linarith [hF.nonneg]) hzStar
        (by linarith [norm_sub_le zStar z, (hg.norm_le_D hzStar).trans hDR] : ‖zStar - z‖ ≤ 2 * R)⟩
  have hR_nn : 0 ≤ R := hg.D_pos.le.trans hDR
  let state : ℕ → {z : EuclideanSpace ℝ (Fin d) // z ∈ Metric.closedBall 0 R} :=
    Nat.rec ⟨x0, Metric.closedBall_subset_closedBall hDR (hg.subset_closedBall hx0)⟩
      fun t st ↦ ⟨TauCeti.projClosedBall 0 R (st.1 + (1 / (mu * ((t : ℝ) + 1))) •
        Classical.choose (hex st.1 st.2)), TauCeti.mem_closedBall_projClosedBall hR_nn _⟩
  let x : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ (state t).1
  let v : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ Classical.choose (hex (state t).1 (state t).2)
  let y : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦
    if t = 0 then x0 else x (t - 1) + (1 / (mu * (((t - 1 : ℕ) : ℝ) + 1))) • v (t - 1)
  refine ⟨x, y, v, rfl, hx0, fun t _ ↦ ?_, fun t _ ↦ by simp [y], fun _ _ ↦ rfl⟩
  exact (Classical.choose_spec (hex (state t).1 (state t).2)).isApproxQP.mono_eps (by positivity)

private lemma sum_Ico_one_natCast (T : ℕ) (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Ico 1 T, (t : ℝ) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
  have h0 : ∑ t ∈ Finset.Ico 1 T, (t : ℝ) = ∑ t ∈ Finset.range T, (t : ℝ) := by
    rw [show Finset.range T = insert 0 (Finset.Ico 1 T) by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), Nat.cast_zero, zero_add]
  have hnat : 2 * ∑ t ∈ Finset.range T, t = T * (T - 1) := by
    rw [Finset.sum_range_id]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self T).two_dvd
  have heq : (2 : ℝ) * ∑ t ∈ Finset.range T, (t : ℝ) = (T : ℝ) * ((T : ℝ) - 1) := by
    have := congr_arg (Nat.cast (R := ℝ)) hnat; push_cast [hT] at this; exact this
  rw [h0]; linarith

private lemma algStrongAvg_sub_eq {d : ℕ} {T : ℕ} (hT : 2 ≤ T)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    algStrongAvg T x - z =
      (2 / ((T : ℝ) * ((T : ℝ) - 1))) • ∑ t ∈ Finset.range T, (t : ℝ) • (x t - z) := by
  have hT_pos : (0 : ℝ) < T := by positivity
  have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr hT; linarith
  have hw_sum : (2 / ((T : ℝ) * ((T : ℝ) - 1))) * ∑ t ∈ Finset.Ico 1 T, (t : ℝ) = 1 := by
    rw [sum_Ico_one_natCast T (by omega)]; field_simp [hT_pos.ne', hTm1_pos.ne']
  rw [algStrongAvg_def, show ∑ t ∈ Finset.range T, (t : ℝ) • (x t - z) =
      ∑ t ∈ Finset.Ico 1 T, (t : ℝ) • (x t - z) by
    rw [show Finset.range T = insert 0 (Finset.Ico 1 T) by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), Nat.cast_zero, zero_smul, zero_add]]
  have hz : z = (2 / ((T : ℝ) * ((T : ℝ) - 1))) • (∑ t ∈ Finset.Ico 1 T, (t : ℝ)) • z := by
    rw [smul_smul, hw_sum, one_smul]
  conv_lhs => rhs; rw [hz]
  rw [← smul_sub, Finset.sum_smul, ← Finset.sum_sub_distrib]
  exact congr_arg _ (Finset.sum_congr rfl fun t _ ↦ by rw [smul_sub])

private lemma convexOn_algStrongAvg_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {T : ℕ} (hT : 2 ≤ T) (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    f (algStrongAvg T x) ≤
      ∑ t ∈ Finset.Ico 1 T, (2 * (t : ℝ) / ((T : ℝ) * ((T : ℝ) - 1))) * f (x t) := by
  have hT_pos : (0 : ℝ) < T := by positivity
  have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr hT; linarith
  let w : ℕ → ℝ := fun t ↦ 2 * (t : ℝ) / ((T : ℝ) * ((T : ℝ) - 1))
  have hw_sum : ∑ t ∈ Finset.Ico 1 T, w t = 1 := by
    rw [show ∑ t ∈ Finset.Ico 1 T, w t =
        (2 / ((T : ℝ) * ((T : ℝ) - 1))) * ∑ t ∈ Finset.Ico 1 T, (t : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [w]; ring,
      sum_Ico_one_natCast T (by omega)]; field_simp [hT_pos.ne', hTm1_pos.ne']
  rw [show algStrongAvg T x = ∑ t ∈ Finset.Ico 1 T, w t • x t by
    rw [algStrongAvg_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul]; dsimp only [w]; ring_nf]
  simpa only [smul_eq_mul] using
    hf.map_sum_le (fun t _ ↦ by positivity) hw_sum (fun _ _ ↦ mem_univ _) (p := x)

end Algorithm1

/-! ### Optimality Gap Rate for Strongly Monotone OPCGM -/

section Optimality

variable {d m : ℕ}

/-- Optimal $\mathcal{O}(1/T)$ variational inequality optimality gap bound for the averaged iterate
`algStrongAvg T x` of the strongly monotone primal gradient algorithm. -/
theorem thm_strong_opt
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF D Lg lg mu : ℝ} {T : ℕ} {x y v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hF : AssumpF F R LF) (hg : AssumpG g gradG D Lg lg)
    (hstrongF : GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F)
    (hmu : 0 < mu) (hDR : D ≤ R) (hT : 2 ≤ T)
    (hrun : IsAlgStrongRun F g gradG mu R LF T x y v)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ feasibleSet g) :
    let V := 4 * LF + 4 * mu * R
    ⟪F z, algStrongAvg T x - z⟫_ℝ ≤ V ^ 2 / (mu * ((T : ℝ) - 1)) + 2 * R * LF / (T : ℝ) := by
  intro V
  obtain ⟨zStar, hzStar⟩ := hg.nonempty
  have hz_norm : ‖z‖ ≤ R := (hg.norm_le_D hz).trans hDR
  have hz_ball : z ∈ Metric.closedBall 0 R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz_norm
  have hT_pos : (0 : ℝ) < T := by positivity
  have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr hT; linarith
  have hsqrt : Real.sqrt (LF ^ 2 / (T : ℝ) ^ 2) = LF / (T : ℝ) := by
    rw [← div_pow, Real.sqrt_sq (div_nonneg hF.nonneg hT_pos.le)]
  have hstep : ∀ t < T, (t : ℝ) * ⟪F z, x t - z⟫_ℝ ≤
      (mu / 2) * ((t : ℝ) * ((t : ℝ) - 1) * ‖z - x t‖ ^ 2 -
          ((t : ℝ) + 1) * (t : ℝ) * ‖z - x (t + 1)‖ ^ 2) +
        (V ^ 2 / (2 * mu)) * ((t : ℝ) / ((t : ℝ) + 1)) + (t : ℝ) * (2 * R * LF / (T : ℝ)) := by
    intro t ht
    have hvi := approxQP_vi_ineq hg.convex (fun i ↦ (hg.smooth i).hasFDerivAt (x t))
      (by linarith) (hF.norm_le (hrun.x_mem_closedBall hg hDR ht.le)) (by linarith [hF.nonneg])
      hzStar ((hg.norm_le_D hzStar).trans hDR) (hrun.x_norm_le hg hDR ht.le)
      (hrun.2.1 t ht) hz hz_norm
    rw [hsqrt] at hvi
    have hstr := hstrongF (x t) (mem_univ _) z (mem_univ _)
    rw [inner_sub_left, norm_sub_rev (x t) z] at hstr
    let eta : ℝ := 1 / (mu * ((t : ℝ) + 1))
    have heta_pos : 0 < eta := by positivity
    have hpol : 2 * eta * ⟪v t, z - x t⟫_ℝ =
        ‖z - x t‖ ^ 2 - ‖z - y (t + 1)‖ ^ 2 + eta ^ 2 * ‖v t‖ ^ 2 := by
      rw [show z - y (t + 1) = (z - x t) - eta • v t by rw [hrun.2.2.1 t ht]; abel,
        norm_sub_sq_real (z - x t) (eta • v t), norm_smul, Real.norm_of_nonneg heta_pos.le,
        real_inner_smul_right, real_inner_comm (z - x t) (v t)]; ring
    have hv_inner : ⟪v t, z - x t⟫_ℝ =
        (1 / (2 * eta)) * (‖z - x t‖ ^ 2 - ‖z - y (t + 1)‖ ^ 2) + (eta / 2) * ‖v t‖ ^ 2 := by
      have heq := congr_arg (fun a : ℝ ↦ a / (2 * eta)) hpol
      field_simp [heta_pos.ne'] at heq ⊢; linarith
    have hnonexp : ‖z - x (t + 1)‖ ^ 2 ≤ ‖z - y (t + 1)‖ ^ 2 := by
      rw [norm_sub_rev z (x (t + 1)), norm_sub_rev z (y (t + 1)), hrun.2.2.2 t ht]
      exact TauCeti.norm_projClosedBall_sub_sq_le 0 R (y (t + 1)) hz_ball
    have ht1_ne : (t : ℝ) + 1 ≠ 0 := by positivity
    have hv_norm : ‖v t‖ ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hrun.2.1 t ht).2.1.2 2
    have h1 := mul_le_mul_of_nonneg_left (show ‖z - x t‖ ^ 2 - ‖z - y (t + 1)‖ ^ 2 ≤
      ‖z - x t‖ ^ 2 - ‖z - x (t + 1)‖ ^ 2 by linarith) (by positivity : 0 ≤ 1 / (2 * eta))
    have h2 := mul_le_mul_of_nonneg_left hv_norm (by positivity : 0 ≤ eta / 2)
    have hsingle : ⟪F z, x t - z⟫_ℝ ≤
        (mu * ((t : ℝ) - 1) / 2) * ‖z - x t‖ ^ 2 -
          (mu * ((t : ℝ) + 1) / 2) * ‖z - x (t + 1)‖ ^ 2 +
          (eta / 2) * V ^ 2 + 2 * R * LF / (T : ℝ) := by
      have hc1 : 1 / (2 * eta) - mu = mu * ((t : ℝ) - 1) / 2 := by
        dsimp only [eta]; field_simp [hmu.ne', ht1_ne]; ring
      have hc2 : 1 / (2 * eta) = mu * ((t : ℝ) + 1) / 2 := by
        dsimp only [eta]; field_simp [hmu.ne', ht1_ne]
      have h4 : (1 / (2 * eta) - mu) * ‖z - x t‖ ^ 2 - (1 / (2 * eta)) * ‖z - x (t + 1)‖ ^ 2 =
          (mu * ((t : ℝ) - 1) / 2) * ‖z - x t‖ ^ 2 -
            (mu * ((t : ℝ) + 1) / 2) * ‖z - x (t + 1)‖ ^ 2 := by rw [hc1, hc2]
      linarith [show 2 * R * (LF / (T : ℝ)) = 2 * R * LF / (T : ℝ) by ring]
    have hmul := mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg t)
    linarith [show (t : ℝ) * ((eta / 2) * V ^ 2) = (V ^ 2 / (2 * mu)) * ((t : ℝ) / ((t : ℝ) + 1))
        by dsimp only [eta]; field_simp [hmu.ne', ht1_ne],
      show (t : ℝ) * ((mu * ((t : ℝ) - 1) / 2) * ‖z - x t‖ ^ 2 -
        (mu * ((t : ℝ) + 1) / 2) * ‖z - x (t + 1)‖ ^ 2) = (mu / 2) * ((t : ℝ) * ((t : ℝ) - 1) *
        ‖z - x t‖ ^ 2 - ((t : ℝ) + 1) * (t : ℝ) * ‖z - x (t + 1)‖ ^ 2) by ring]
  have hsum : ∑ t ∈ Finset.range T, (t : ℝ) * ⟪F z, x t - z⟫_ℝ ≤
      (T : ℝ) * (V ^ 2 / (2 * mu)) + ((T : ℝ) * ((T : ℝ) - 1) / 2) * (2 * R * LF / (T : ℝ)) := by
    have hle := Finset.sum_le_sum fun t (ht : t ∈ Finset.range T) ↦
      hstep t (Finset.mem_range.mp ht)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hle
    let a : ℕ → ℝ := fun t ↦ (t : ℝ) * ((t : ℝ) - 1) * ‖z - x t‖ ^ 2
    have htel : ∑ t ∈ Finset.range T, ((t : ℝ) * ((t : ℝ) - 1) * ‖z - x t‖ ^ 2 -
        ((t : ℝ) + 1) * (t : ℝ) * ‖z - x (t + 1)‖ ^ 2) ≤ 0 := by
      have htel_eq : ∑ t ∈ Finset.range T, ((t : ℝ) * ((t : ℝ) - 1) * ‖z - x t‖ ^ 2 -
          ((t : ℝ) + 1) * (t : ℝ) * ‖z - x (t + 1)‖ ^ 2) =
          ∑ t ∈ Finset.range T, (a t - a (t + 1)) :=
        Finset.sum_congr rfl fun t _ ↦ by dsimp only [a]; push_cast; ring
      rw [htel_eq, Finset.sum_range_sub' a T]
      linarith [show a 0 = 0 by simp [a],
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg T) hTm1_pos.le) (sq_nonneg _) : 0 ≤ a T)]
    have hvel_sum : ∑ t ∈ Finset.range T, (t : ℝ) / ((t : ℝ) + 1) ≤ (T : ℝ) :=
      (Finset.sum_le_sum fun t _ ↦ (div_le_one (by positivity)).mpr (by linarith)).trans (by simp)
    rw [show ∑ t ∈ Finset.range T, (t : ℝ) = (T : ℝ) * ((T : ℝ) - 1) / 2 by
      rw [show Finset.range T = insert 0 (Finset.Ico 1 T) by
        ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp), Nat.cast_zero, zero_add, sum_Ico_one_natCast T (by omega)]]
      at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ mu / 2) htel,
      mul_le_mul_of_nonneg_left hvel_sum (by positivity : 0 ≤ V ^ 2 / (2 * mu))]
  rw [show ⟪F z, algStrongAvg T x - z⟫_ℝ =
      (2 / ((T : ℝ) * ((T : ℝ) - 1))) * ∑ t ∈ Finset.range T, (t : ℝ) * ⟪F z, x t - z⟫_ℝ by
    rw [algStrongAvg_sub_eq hT x z, real_inner_smul_right, inner_sum]
    exact congr_arg _ (Finset.sum_congr rfl fun t _ ↦ by rw [real_inner_smul_right])]
  have hfinal := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 / ((T : ℝ) * ((T : ℝ) - 1)))
  linarith [show (2 / ((T : ℝ) * ((T : ℝ) - 1))) *
      ((T : ℝ) * (V ^ 2 / (2 * mu)) + ((T : ℝ) * ((T : ℝ) - 1) / 2) * (2 * R * LF / (T : ℝ))) =
      V ^ 2 / (mu * ((T : ℝ) - 1)) + 2 * R * LF / (T : ℝ) by
    field_simp [hT_pos.ne', hTm1_pos.ne', hmu.ne']]

end Optimality

/-! ### Repaired Feasibility and Last-Iterate Convergence Theorems -/

section RepairedRates

variable {d m : ℕ}

private lemma step_constraint_descent_of_pos
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D Lg lg mu V C : ℝ} {k : ℕ} {xk yk1 vk : EuclideanSpace ℝ (Fin d)}
    (hg : AssumpG g gradG D Lg lg) (hmu : 0 < mu) (hk : 1 ≤ k)
    (hvel : vk ∈ velocityPolytope g gradG (2 * mu) xk) (hv_norm : ‖vk‖ ≤ V)
    (hy : yk1 = xk + (1 / (mu * ((k : ℝ) + 1))) • vk)
    (hC1 : 2 * Lg * V / mu ≤ C) (hC2 : lg * V ^ 2 / (2 * mu ^ 2) ≤ C)
    (i : Fin m) (hgx : g i xk ≤ C / (k : ℝ)) : g i yk1 ≤ C / ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hC_nn : 0 ≤ C := le_trans (by have := hg.lg_nonneg; positivity) hC2
  let eta : ℝ := 1 / (mu * ((k : ℝ) + 1))
  have heta_pos : 0 < eta := by positivity
  have hdesc := (hg.smooth i).apply_le_add_inner_add_div_norm_sq xk yk1
  rw [show yk1 - xk = eta • vk by rw [hy]; abel, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg heta_pos.le, mul_pow] at hdesc
  have hquad : lg / 2 * (eta ^ 2 * ‖vk‖ ^ 2) ≤ C / ((k : ℝ) + 1) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_norm 2) (sq_nonneg eta))
      (by linarith [hg.lg_nonneg] : 0 ≤ lg / 2)
    have h2 : lg / 2 * (eta ^ 2 * V ^ 2) = (lg * V ^ 2 / (2 * mu ^ 2)) / ((k : ℝ) + 1) ^ 2 := by
      dsimp only [eta]; field_simp [hmu.ne', hk1_pos.ne']
    exact h1.trans (h2.symm ▸ div_le_div_of_nonneg_right hC2 (by positivity))
  by_cases hact : 0 ≤ g i xk
  · have hlin : eta * ⟪gradG i xk, vk⟫_ℝ ≤ -(2 / ((k : ℝ) + 1)) * g i xk := by
      have h1 := mul_le_mul_of_nonneg_left
        (show ⟪gradG i xk, vk⟫_ℝ ≤ -(2 * mu) * g i xk by linarith [hvel i hact]) heta_pos.le
      linarith [show eta * (-(2 * mu) * g i xk) = -(2 / ((k : ℝ) + 1)) * g i xk by
        dsimp only [eta]; field_simp [hmu.ne', hk1_pos.ne']]
    have h1_nn : 0 ≤ 1 - 2 / ((k : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one hk1_pos]; exact_mod_cast Nat.succ_le_succ hk
    linarith [mul_le_mul_of_nonneg_left hgx h1_nn, show 0 ≤ C / ((k : ℝ) * ((k : ℝ) + 1) ^ 2) by
        positivity,
      show C / ((k : ℝ) + 1) - ((1 - 2 / ((k : ℝ) + 1)) * (C / (k : ℝ)) + C / ((k : ℝ) + 1) ^ 2) =
        C / ((k : ℝ) * ((k : ℝ) + 1) ^ 2) by field_simp [hk_pos.ne', hk1_pos.ne']; ring]
  · have hlin : eta * ⟪gradG i xk, vk⟫_ℝ ≤ C / (2 * ((k : ℝ) + 1)) := by
      have hcs := (real_inner_le_norm (gradG i xk) vk).trans
        (mul_le_mul (hg.grad_norm_le i xk) hv_norm (norm_nonneg _) hg.Lg_nonneg)
      have heq : eta * (Lg * V) = (2 * Lg * V / mu) / (2 * ((k : ℝ) + 1)) := by
        dsimp only [eta]; field_simp [hmu.ne', hk1_pos.ne']
      exact (mul_le_mul_of_nonneg_left hcs heta_pos.le).trans
        (heq.symm ▸ div_le_div_of_nonneg_right hC1 (by positivity))
    have hquad_half : C / ((k : ℝ) + 1) ^ 2 ≤ C / (2 * ((k : ℝ) + 1)) := div_le_div_of_nonneg_left
      hC_nn (by positivity) (by nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk])
    linarith [(not_le.mp hact).le, show C / (2 * ((k : ℝ) + 1)) + C / (2 * ((k : ℝ) + 1)) =
      C / ((k : ℝ) + 1) by field_simp [hk1_pos.ne']; ring]

private lemma g_le_Lg_add_of_norm_le
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D Lg lg R : ℝ} (hg : AssumpG g gradG D Lg lg)
    {x xStar : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) (hxStar : xStar ∈ feasibleSet g)
    (i : Fin m) : g i x ≤ Lg * (R + D) := by
  have h1 := (abs_le.mp (hg.lipschitz i x xStar)).2
  linarith [mul_le_mul_of_nonneg_left
    ((norm_sub_le x xStar).trans (add_le_add hx (hg.norm_le_D hxStar))) hg.Lg_nonneg, hxStar i]

private lemma algStrong_feas_induction_of_zero_mem
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF D Lg lg mu : ℝ} {T : ℕ} {x y v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hF : AssumpF F R LF) (hg : AssumpG g gradG D Lg lg)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ feasibleSet g) (hmu : 0 < mu) (hDR : D ≤ R)
    (hrun : IsAlgStrongRun F g gradG mu R LF T x y v) :
    let V := 4 * LF + 4 * mu * R
    let C := max (2 * Lg * V / mu) (lg * V ^ 2 / mu ^ 2)
    ∀ t ≤ T, ∀ i, max (g i (x t)) 0 ≤ C / max (t : ℝ) 1 := by
  intro V C t ht i
  have hR_pos : 0 < R := lt_of_lt_of_le hg.D_pos hDR
  have hV_nn : 0 ≤ V := by have := hF.nonneg; positivity
  have hC_nn : 0 ≤ C := le_trans (by have := hg.Lg_nonneg; positivity) (le_max_left _ _)
  have hC1 : 2 * Lg * V / mu ≤ C := le_max_left _ _
  have hC2_half : lg * V ^ 2 / (2 * mu ^ 2) ≤ C := (show lg * V ^ 2 / (2 * mu ^ 2) =
    (lg * V ^ 2 / mu ^ 2) / 2 by ring).symm ▸
      (half_le_self (by have := hg.lg_nonneg; positivity)).trans (le_max_right _ _)
  induction t with
  | zero =>
      simp only [Nat.cast_zero, zero_le_one, max_eq_right, div_one]
      exact max_le ((hrun.1 i).trans hC_nn) hC_nn
  | succ k ih =>
      have hkT : k < T := lt_of_lt_of_le (Nat.lt_succ_self k) ht
      have ihk := ih hkT.le
      rw [show max ((k + 1 : ℕ) : ℝ) 1 = (k : ℝ) + 1 by
        rw [Nat.cast_succ]; exact max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      have hy_le : g i (y (k + 1)) ≤ C / ((k : ℝ) + 1) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp only [Nat.cast_zero, zero_add, div_one]
          have hv0 := (hrun.2.1 0 hkT).2.1.2
          have hdesc := (hg.smooth i).apply_le_add_inner_add_div_norm_sq (x 0) (y 1)
          rw [show y 1 - x 0 = mu⁻¹ • v 0 by
              rw [hrun.2.2.1 0 hkT]; simp only [Nat.cast_zero, zero_add, mul_one, one_div]; abel,
            real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hdesc
          have hquad : lg / 2 * (mu⁻¹ ^ 2 * ‖v 0‖ ^ 2) ≤ C / 2 := by
            have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hv0 2) (sq_nonneg mu⁻¹))
              (by linarith [hg.lg_nonneg] : 0 ≤ lg / 2)
            linarith [show lg / 2 * (mu⁻¹ ^ 2 * V ^ 2) = (lg * V ^ 2 / mu ^ 2) / 2 by
              field_simp [hmu.ne'],
              (le_max_right (2 * Lg * V / mu) (lg * V ^ 2 / mu ^ 2) : lg * V ^ 2 / mu ^ 2 ≤ C)]
          have hcs : mu⁻¹ * ⟪gradG i (x 0), v 0⟫_ℝ ≤ C / 2 := by
            have h1 := (real_inner_le_norm (gradG i (x 0)) (v 0)).trans
              (mul_le_mul (hg.grad_norm_le i (x 0)) hv0 (norm_nonneg _) hg.Lg_nonneg)
            linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ mu⁻¹),
              show mu⁻¹ * (Lg * V) = (2 * Lg * V / mu) / 2 by field_simp [hmu.ne']]
          linarith [hrun.1 i]
        · have hgk : g i (x k) ≤ C / (k : ℝ) :=
            ((le_max_left (g i (x k)) 0).trans ihk).trans_eq
              (congr_arg _ (max_eq_left (by exact_mod_cast hk_pos : (1 : ℝ) ≤ k)))
          exact step_constraint_descent_of_pos hg hmu hk_pos (hrun.2.1 k hkT).2.1.1
            (hrun.2.1 k hkT).2.1.2 (hrun.2.2.1 k hkT) hC1 hC2_half i hgk
      rw [hrun.2.2.2 k hkT]
      exact max_le ((g_projClosedBall_le_max_zero (hg.convex i) (hzero i) hR_pos _).trans
        (max_le hy_le (by positivity))) (by positivity)

/-- Repaired $\mathcal{O}(1/T)$ feasibility rate for `algStrongAvg T x` whenever
$0 \in \mathcal{C}$, without requiring projection inactivity or the exterior VI condition. -/
theorem thm_strong_feas_of_zero_mem
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF D Lg lg mu : ℝ} {T : ℕ} {x y v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hF : AssumpF F R LF) (hg : AssumpG g gradG D Lg lg)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ feasibleSet g)
    (hmu : 0 < mu) (hDR : D ≤ R) (hT : 2 ≤ T)
    (hrun : IsAlgStrongRun F g gradG mu R LF T x y v) :
    let V := 4 * LF + 4 * mu * R
    let C := max (2 * Lg * V / mu) (lg * V ^ 2 / mu ^ 2)
    ∀ i, g i (algStrongAvg T x) ≤ 2 * C / (T : ℝ) := by
  intro V C i
  have hbound := algStrong_feas_induction_of_zero_mem hF hg hzero hmu hDR hrun
  have hT_pos : (0 : ℝ) < T := by positivity
  have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr hT; linarith
  have hjensen := convexOn_algStrongAvg_le (hg.convex i) hT x
  have hsum_le := Finset.sum_le_sum fun t (ht : t ∈ Finset.Ico 1 T) ↦ by
    rw [Finset.mem_Ico] at ht
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht.1
    have hgt : g i (x t) ≤ C / (t : ℝ) := ((le_max_left (g i (x t)) 0).trans
      (hbound t ht.2.le i)).trans_eq
      (congr_arg _ (max_eq_left (by exact_mod_cast ht.1 : (1 : ℝ) ≤ t)))
    have h1 := mul_le_mul_of_nonneg_left hgt
      (by positivity : 0 ≤ 2 * (t : ℝ) / ((T : ℝ) * ((T : ℝ) - 1)))
    exact show (2 * (t : ℝ) / ((T : ℝ) * ((T : ℝ) - 1))) * g i (x t) ≤
        2 * C / ((T : ℝ) * ((T : ℝ) - 1)) by
      linarith [show (2 * (t : ℝ) / ((T : ℝ) * ((T : ℝ) - 1))) * (C / (t : ℝ)) =
        2 * C / ((T : ℝ) * ((T : ℝ) - 1)) by field_simp [ht_pos.ne', hT_pos.ne', hTm1_pos.ne']]
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub (by omega),
    Nat.cast_one] at hsum_le
  linarith [show ((T : ℝ) - 1) * (2 * C / ((T : ℝ) * ((T : ℝ) - 1))) = 2 * C / (T : ℝ) by
    field_simp [hT_pos.ne', hTm1_pos.ne']]

/-- Optimal $\mathcal{O}(1/T)$ last-iterate feasibility rate whenever $0 \in \mathcal{C}$, without
requiring projection inactivity or the exterior VI condition. -/
theorem thm_last_strong_feas_of_zero_mem
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF D Lg lg mu : ℝ} {T : ℕ} {x y v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hF : AssumpF F R LF) (hg : AssumpG g gradG D Lg lg)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ feasibleSet g)
    (hmu : 0 < mu) (hDR : D ≤ R) (hT : 1 ≤ T)
    (hrun : IsAlgStrongRun F g gradG mu R LF T x y v) :
    let V := 4 * LF + 4 * mu * R
    let C := max (2 * Lg * V / mu) (lg * V ^ 2 / mu ^ 2)
    ∀ i, g i (x T) ≤ C / (T : ℝ) := by
  intro V C i
  have h1 := (le_max_left (g i (x T)) 0).trans
    (algStrong_feas_induction_of_zero_mem hF hg hzero hmu hDR hrun T le_rfl i)
  rwa [max_eq_left (by exact_mod_cast hT : (1 : ℝ) ≤ T)] at h1

private lemma algStrong_unproj_feas_induction
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF D Lg lg mu C : ℝ} {T t₀ : ℕ} {x y v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hg : AssumpG g gradG D Lg lg) (hmu : 0 < mu)
    (hrun : IsAlgStrongRun F g gradG mu R LF T x y v)
    (ht₀ : 1 ≤ t₀) (hinact : ∀ s, t₀ ≤ s → s < T → x (s + 1) = y (s + 1))
    (hC1 : 2 * Lg * (4 * LF + 4 * mu * R) / mu ≤ C)
    (hC2 : lg * (4 * LF + 4 * mu * R) ^ 2 / (2 * mu ^ 2) ≤ C)
    (hinit : ∀ i, g i (y (t₀ + 1)) ≤ C / ((t₀ : ℝ) + 1)) :
    ∀ t, t₀ ≤ t → t < T → ∀ i, g i (y (t + 1)) ≤ C / ((t : ℝ) + 1) := by
  intro t htt₀ htT
  induction t with
  | zero => omega
  | succ k ih =>
      rcases eq_or_lt_of_le htt₀ with rfl | hk_gt
      · exact hinit
      · intro i
        have hgk : g i (x (k + 1)) ≤ C / ((k + 1 : ℕ) : ℝ) := by
          rw [hinact k (by omega) (by omega), Nat.cast_succ]; exact ih (by omega) (by omega) i
        simpa only [Nat.cast_succ] using step_constraint_descent_of_pos hg hmu
          (by omega : 1 ≤ k + 1) (hrun.2.1 (k + 1) htT).2.1.1 (hrun.2.1 (k + 1) htT).2.1.2
          (hrun.2.2.1 (k + 1) htT) hC1 hC2 i hgk

/-- Repaired $\mathcal{O}(1/T)$ feasibility rate for `algStrongAvg T x` under the exterior
variational inequality condition $0 \le \langle F(x^*), z - x^* \rangle$ on
$\overline{B}(0, R)$, matching the explicit $C_{\mathrm{feas}}$ constant and $T \ge \max\{2, 2T_1\}$
threshold. -/
theorem thm_strong_feas_repaired
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF D Lg lg mu : ℝ} {T : ℕ} {x y v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hF : AssumpF F R LF) (hg : AssumpG g gradG D Lg lg)
    (hstrongF : GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F)
    (hmu : 0 < mu) (hR : 2 * D < R) (hrun : IsAlgStrongRun F g gradG mu R LF T x y v)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : GameTheory.IsVariationalInequalitySol (feasibleSet g) F xStar)
    (hxStar_ext : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      0 ≤ ⟪F xStar, z - xStar⟫_ℝ)
    (hT :
      let V := 4 * LF + 4 * mu * R
      let C' := 2 * ‖x 0 - xStar‖ ^ 2 + 3 * V ^ 2 / mu ^ 2 + 8 * R * LF / mu
      let T₁ := max (Nat.ceil (4 * C' / D ^ 2))
        (max (Nat.ceil (V / (mu * (R - 3 * D / 2)))) 1)
      max 2 (2 * T₁) ≤ T) :
    let V := 4 * LF + 4 * mu * R
    let C' := 2 * ‖x 0 - xStar‖ ^ 2 + 3 * V ^ 2 / mu ^ 2 + 8 * R * LF / mu
    let T₁ := max (Nat.ceil (4 * C' / D ^ 2))
      (max (Nat.ceil (V / (mu * (R - 3 * D / 2)))) 1)
    let C := max (2 * Lg * V / mu)
      (max (lg * V ^ 2 / (2 * mu ^ 2)) (((T₁ : ℝ) + 1) * ⨆ i, g i (y (T₁ + 1))))
    let C_feas := 2 * C + 2 * Lg * (R + D) * (T₁ : ℝ)
    ∀ i, g i (algStrongAvg T x) ≤ C_feas / (T : ℝ) := by
  intro V C' T₁ C C_feas i
  change max 2 (2 * T₁) ≤ T at hT
  have hDR : D ≤ R := by linarith [hg.D_pos]
  have hR_nn : 0 ≤ R := hg.D_pos.le.trans hDR
  have h2T : 2 ≤ T := le_trans (le_max_left _ _) hT
  have h2T1 : 2 * T₁ ≤ T := le_trans (le_max_right _ _) hT
  have hinact : ∀ s, T₁ ≤ s → s < T → x (s + 1) = y (s + 1) := fun s hsT1 hsT ↦ by
    rw [hrun.2.2.2 s hsT, (lem_proj_inactive_repaired hF hg hstrongF hmu hR (by omega) hrun.1
      hrun.2.2.1 hrun.2.2.2 hrun.2.1 hxStar hxStar_ext s hsT1 hsT).2]
  have hinit : ∀ j, g j (y (T₁ + 1)) ≤ C / ((T₁ : ℝ) + 1) := fun j ↦ by
    rw [le_div_iff₀ (by positivity)]
    have hsup := le_ciSup (Set.finite_range (fun k ↦ g k (y (T₁ + 1)))).bddAbove j
    nlinarith [show (0 : ℝ) < (T₁ : ℝ) + 1 by positivity,
      (le_trans (le_max_right _ _) (le_max_right _ _) :
        ((T₁ : ℝ) + 1) * ⨆ k, g k (y (T₁ + 1)) ≤ C)]
  have hy_bound := algStrong_unproj_feas_induction hg hmu hrun
    (le_trans (le_max_right _ _) (le_max_right _ _)) hinact (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _)) hinit
  have hx_late : ∀ t, T₁ + 1 ≤ t → t ≤ T → g i (x t) ≤ C / (t : ℝ) := fun t ht1 htT ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht1
    rw [show k + (T₁ + 1) = (k + T₁) + 1 by omega, hinact (k + T₁) (by omega) (by omega)]
    simpa only [show k + (T₁ + 1) = (k + T₁) + 1 by omega, Nat.cast_add, Nat.cast_one] using
      hy_bound (k + T₁) (by omega) (by omega) i
  have hT_pos : (0 : ℝ) < T := by positivity
  have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr h2T; linarith
  have hjensen := convexOn_algStrongAvg_le (hg.convex i) h2T x
  let w : ℕ → ℝ := fun t ↦ 2 * (t : ℝ) / ((T : ℝ) * ((T : ℝ) - 1))
  have hw_nn : ∀ t, 0 ≤ w t := fun t ↦ by dsimp only [w]; positivity
  have hsum_early : ∑ t ∈ Finset.Ico 1 (T₁ + 1), w t * g i (x t) ≤
      2 * Lg * (R + D) * (T₁ : ℝ) / (T : ℝ) := by
    have hle := Finset.sum_le_sum fun t (ht : t ∈ Finset.Ico 1 (T₁ + 1)) ↦ by
      rw [Finset.mem_Ico] at ht
      have h1 := mul_le_mul_of_nonneg_left
        (g_le_Lg_add_of_norm_le hg (hrun.x_norm_le hg hDR (by omega : t ≤ T)) hxStar.1 i) (hw_nn t)
      exact show w t * g i (x t) ≤ (2 * Lg * (R + D) / ((T : ℝ) * ((T : ℝ) - 1))) * (t : ℝ) by
        dsimp only [w]; linarith [show 2 * (t : ℝ) / ((T : ℝ) * ((T : ℝ) - 1)) * (Lg * (R + D)) =
          2 * Lg * (R + D) / ((T : ℝ) * ((T : ℝ) - 1)) * (t : ℝ) by ring]
    rw [← Finset.mul_sum, sum_Ico_one_natCast (T₁ + 1) (by omega), Nat.cast_succ,
      add_sub_cancel_right] at hle
    have hT_ge2T1 : (2 : ℝ) * (T₁ : ℝ) ≤ T := by exact_mod_cast h2T1
    have hT_ge2 : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr h2T
    have hmul := mul_le_mul_of_nonneg_left (show (T₁ : ℝ) + 1 ≤ 2 * ((T : ℝ) - 1) by linarith)
      (by have := hg.Lg_nonneg; have := hg.D_pos; positivity :
        0 ≤ Lg * (R + D) * (T₁ : ℝ) / ((T : ℝ) * ((T : ℝ) - 1)))
    linarith [show (2 * Lg * (R + D) / ((T : ℝ) * ((T : ℝ) - 1))) *
          (((T₁ : ℝ) + 1) * (T₁ : ℝ) / 2) =
        (Lg * (R + D) * (T₁ : ℝ) / ((T : ℝ) * ((T : ℝ) - 1))) * ((T₁ : ℝ) + 1) by ring,
      show (Lg * (R + D) * (T₁ : ℝ) / ((T : ℝ) * ((T : ℝ) - 1))) * (2 * ((T : ℝ) - 1)) =
        2 * Lg * (R + D) * (T₁ : ℝ) / (T : ℝ) by field_simp [hT_pos.ne', hTm1_pos.ne']]
  have hsum_late : ∑ t ∈ Finset.Ico (T₁ + 1) T, w t * g i (x t) ≤ 2 * C / (T : ℝ) := by
    have hle := Finset.sum_le_sum fun t (ht : t ∈ Finset.Ico (T₁ + 1) T) ↦ by
      rw [Finset.mem_Ico] at ht
      have ht_pos : (0 : ℝ) < t := by exact_mod_cast lt_of_lt_of_le (Nat.succ_pos T₁) ht.1
      have h1 := mul_le_mul_of_nonneg_left (hx_late t ht.1 ht.2.le) (hw_nn t)
      exact show w t * g i (x t) ≤ 2 * C / ((T : ℝ) * ((T : ℝ) - 1)) by
        linarith [show w t * (C / (t : ℝ)) = 2 * C / ((T : ℝ) * ((T : ℝ) - 1)) by
          dsimp only [w]; field_simp [ht_pos.ne', hT_pos.ne', hTm1_pos.ne']]
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at hle
    have hV_nn : 0 ≤ V := by have := hF.nonneg; positivity
    have hC_nn : 0 ≤ C := le_trans (by have := hg.Lg_nonneg; positivity) (le_max_left _ _)
    have hcard_le : ((T - (T₁ + 1) : ℕ) : ℝ) ≤ (T : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) T₁]
    have hmul := mul_le_mul_of_nonneg_right hcard_le
      (div_nonneg (mul_nonneg zero_le_two hC_nn) (mul_nonneg hT_pos.le hTm1_pos.le))
    linarith [show ((T : ℝ) - 1) * (2 * C / ((T : ℝ) * ((T : ℝ) - 1))) = 2 * C / (T : ℝ) by
      field_simp [hT_pos.ne', hTm1_pos.ne']]
  rw [← (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega) :
      Finset.Ico 1 (T₁ + 1) ∪ Finset.Ico (T₁ + 1) T = Finset.Ico 1 T),
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (T₁ + 1) T)] at hjensen
  change g i (algStrongAvg T x) ≤ C_feas / (T : ℝ)
  change _ ≤ _ + _ at hjensen
  linarith [show 2 * Lg * (R + D) * (T₁ : ℝ) / (T : ℝ) + 2 * C / (T : ℝ) = C_feas / (T : ℝ) by
    dsimp only [C_feas]; ring]

private lemma norm_add_sq_le_two_mul_sq_add_two_mul_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a b : H) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  linarith [norm_add_sq_real a b, norm_sub_sq_real a b, sq_nonneg ‖a - b‖]

private lemma algStrong_dist_sq_bound
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF D Lg lg mu : ℝ} {T : ℕ} {x y v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hF : AssumpF F R LF) (hg : AssumpG g gradG D Lg lg)
    (hstrongF : GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F)
    (hmu : 0 < mu) (hDR : D ≤ R) (hT : 1 ≤ T)
    (hrun : IsAlgStrongRun F g gradG mu R LF T x y v)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : GameTheory.IsVariationalInequalitySol (feasibleSet g) F xStar)
    (hxStar_ext : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      0 ≤ ⟪F xStar, z - xStar⟫_ℝ) :
    let V := 4 * LF + 4 * mu * R
    let C' := 2 * ‖x 0 - xStar‖ ^ 2 + 3 * V ^ 2 / mu ^ 2 + 8 * R * LF / mu
    ∀ s, 1 ≤ s → s ≤ T → (s : ℝ) ^ 2 * ‖x s - xStar‖ ^ 2 ≤ C' * (s : ℝ) := by
  intro V C' s hs1 hsT
  have hR_nn : 0 ≤ R := hg.D_pos.le.trans hDR
  have hxStar_ball : xStar ∈ Metric.closedBall 0 R :=
    Metric.closedBall_subset_closedBall hDR (hg.subset_closedBall hxStar.1)
  have hxStar_norm : ‖xStar‖ ≤ R := (hg.norm_le_D hxStar.1).trans hDR
  have hT_pos : (0 : ℝ) < T := by positivity
  have hsqrt_eps : Real.sqrt (LF ^ 2 / (T : ℝ) ^ 2) = LF / (T : ℝ) := by
    rw [← div_pow, Real.sqrt_sq (div_nonneg hF.nonneg hT_pos.le)]
  have hstep_sq : ∀ k, k < T → ‖y (k + 1) - xStar‖ ^ 2 ≤
      (1 - 2 / ((k : ℝ) + 1)) * ‖x k - xStar‖ ^ 2 + V ^ 2 / (mu ^ 2 * ((k : ℝ) + 1) ^ 2) +
        4 * R * LF / (mu * (T : ℝ) * ((k : ℝ) + 1)) := fun k hk ↦ by
    have hxk_ball := hrun.x_mem_closedBall hg hDR hk.le
    have hvi := approxQP_vi_ineq hg.convex (fun i ↦ (hg.smooth i).hasFDerivAt (x k))
      (by linarith) (hF.norm_le hxk_ball) (by linarith [hF.nonneg]) hxStar.1
      hxStar_norm (hrun.x_norm_le hg hDR hk.le) (hrun.2.1 k hk) hxStar.1 hxStar_norm
    rw [hsqrt_eps] at hvi
    have hstr := hstrongF (x k) (mem_univ _) xStar (mem_univ _)
    have hext := hxStar_ext (x k) hxk_ball; rw [inner_sub_left] at hstr
    have hv_inner : ⟪x k - xStar, v k⟫_ℝ ≤ -mu * ‖x k - xStar‖ ^ 2 + 2 * R * (LF / (T : ℝ)) := by
      rw [real_inner_comm, show ⟪v k, x k - xStar⟫_ℝ = -⟪v k, xStar - x k⟫_ℝ by
        rw [← neg_sub xStar (x k), inner_neg_right]]; linarith
    let eta := 1 / (mu * ((k : ℝ) + 1))
    have hyk : y (k + 1) - xStar = (x k - xStar) + eta • v k := by rw [hrun.2.2.1 k hk]; abel
    have h1 := mul_le_mul_of_nonneg_left hv_inner (by positivity : 0 ≤ 2 * eta)
    have h2 : (eta * ‖v k‖) ^ 2 ≤ eta ^ 2 * V ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (hrun.2.1 k hk).2.1.2 2) (sq_nonneg _)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    calc ‖y (k + 1) - xStar‖ ^ 2
        = ‖x k - xStar‖ ^ 2 + 2 * eta * ⟪x k - xStar, v k⟫_ℝ + (eta * ‖v k‖) ^ 2 := by
          rw [hyk, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ eta),
            real_inner_smul_right]; ring
      _ ≤ ‖x k - xStar‖ ^ 2 + 2 * eta * (-mu * ‖x k - xStar‖ ^ 2 + 2 * R * (LF / (T : ℝ))) +
            eta ^ 2 * V ^ 2 := by linarith
      _ = _ := by dsimp only [eta]; field_simp [hmu.ne', hk1, hT_pos.ne']; ring
  have he_bound : ∀ t, 1 ≤ t → t ≤ T → (t : ℝ) ^ 2 * ‖x t - xStar‖ ^ 2 ≤
      2 * ‖x 0 - xStar‖ ^ 2 + 2 * V ^ 2 / mu ^ 2 +
        ((t : ℝ) - 1) * (V ^ 2 / mu ^ 2 + 8 * R * LF / mu) := by
    intro t ht1 htT
    induction t with
    | zero => omega
    | succ k ih =>
        rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp ht1) with hk0 | hk1
        · subst hk0
          have hy1 : y 1 - xStar = (x 0 - xStar) + mu⁻¹ • v 0 := by
            rw [hrun.2.2.1 0 hT]; simp only [Nat.cast_zero, zero_add, mul_one, one_div]; abel
          have hnonexp : ‖x 1 - xStar‖ ^ 2 ≤ ‖y 1 - xStar‖ ^ 2 := by
            rw [hrun.2.2.2 0 hT]; exact TauCeti.norm_projClosedBall_sub_sq_le 0 R (y 1) hxStar_ball
          have hnorm_v0 : ‖mu⁻¹ • v 0‖ ^ 2 ≤ V ^ 2 / mu ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hrun.2.1 0 hT).2.1.2 2) (by positivity)
          have h2sq := norm_add_sq_le_two_mul_sq_add_two_mul_sq (x 0 - xStar) (mu⁻¹ • v 0)
          rw [← hy1] at h2sq
          simp only [Nat.zero_add, Nat.cast_one, one_pow, one_mul, sub_self, zero_mul, add_zero]
          linarith [mul_le_mul_of_nonneg_left hnorm_v0 zero_le_two,
            show 2 * (V ^ 2 / mu ^ 2) = 2 * V ^ 2 / mu ^ 2 by ring]
        · have hkT : k < T := by omega
          have ihk := ih hk1 hkT.le
          have hnonexp : ‖x (k + 1) - xStar‖ ^ 2 ≤ ‖y (k + 1) - xStar‖ ^ 2 := by
            rw [hrun.2.2.2 k hkT]; exact TauCeti.norm_projClosedBall_sub_sq_le 0 R _ hxStar_ball
          have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hmul := mul_le_mul_of_nonneg_left (hnonexp.trans (hstep_sq k hkT))
            (sq_nonneg ((k : ℝ) + 1))
          have hc1 : ((k : ℝ) + 1) ^ 2 * (1 - 2 / ((k : ℝ) + 1)) = (k : ℝ) ^ 2 - 1 := by
            field_simp [hk1_pos.ne']; ring
          have hc2 : ((k : ℝ) + 1) ^ 2 * (V ^ 2 / (mu ^ 2 * ((k : ℝ) + 1) ^ 2)) =
              V ^ 2 / mu ^ 2 := by field_simp [hk1_pos.ne']
          have hc3 : ((k : ℝ) + 1) ^ 2 * (4 * R * LF / (mu * (T : ℝ) * ((k : ℝ) + 1))) ≤
              8 * R * LF / mu := by
            have hnn : 0 ≤ 4 * R * LF / mu := by have := hF.nonneg; positivity
            have h1 := mul_le_of_le_one_right hnn
              ((div_le_one hT_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hkT : (k : ℝ) + 1 ≤ T))
            linarith [show ((k : ℝ) + 1) ^ 2 * (4 * R * LF / (mu * (T : ℝ) * ((k : ℝ) + 1))) =
                (4 * R * LF / mu) * (((k : ℝ) + 1) / (T : ℝ)) by
              field_simp [hk1_pos.ne', hT_pos.ne', hmu.ne'],
              show 8 * R * LF / mu = 2 * (4 * R * LF / mu) by ring]
          rw [show (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 by push_cast; ring]
          linarith [show ((k : ℝ) + 1) ^ 2 * ((1 - 2 / ((k : ℝ) + 1)) * ‖x k - xStar‖ ^ 2 +
              V ^ 2 / (mu ^ 2 * ((k : ℝ) + 1) ^ 2) +
              4 * R * LF / (mu * (T : ℝ) * ((k : ℝ) + 1))) = ((k : ℝ) ^ 2 - 1) * ‖x k - xStar‖ ^ 2 +
              ((k : ℝ) + 1) ^ 2 * (V ^ 2 / (mu ^ 2 * ((k : ℝ) + 1) ^ 2)) +
              ((k : ℝ) + 1) ^ 2 * (4 * R * LF / (mu * (T : ℝ) * ((k : ℝ) + 1))) by
            rw [← hc1]; ring, sq_nonneg ‖x k - xStar‖]
  have hes := he_bound s hs1 hsT
  linarith [le_mul_of_one_le_right (by have := hF.nonneg; positivity :
      0 ≤ 2 * ‖x 0 - xStar‖ ^ 2 + 2 * V ^ 2 / mu ^ 2) (by exact_mod_cast hs1 : (1 : ℝ) ≤ s),
    mul_le_mul_of_nonneg_right (by linarith : (s : ℝ) - 1 ≤ s)
      (by have := hF.nonneg; positivity : 0 ≤ V ^ 2 / mu ^ 2 + 8 * R * LF / mu),
    show (2 * ‖x 0 - xStar‖ ^ 2 + 2 * V ^ 2 / mu ^ 2) * (s : ℝ) +
      (s : ℝ) * (V ^ 2 / mu ^ 2 + 8 * R * LF / mu) = C' * (s : ℝ) by dsimp only [C']; ring]

/-- Repaired $\mathcal{O}(1/T)$ last-iterate squared-distance and feasibility rate under the
exterior variational inequality condition $0 \le \langle F(x^*), z - x^* \rangle$ on
$\overline{B}(0, R)$, with explicit constants $C_1, C_2$ independent of the horizon $T$. -/
theorem thm_last_strong_repaired
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R LF D Lg lg mu : ℝ} {T : ℕ} {x y v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hF : AssumpF F R LF) (hg : AssumpG g gradG D Lg lg)
    (hstrongF : GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F)
    (hmu : 0 < mu) (hR : 2 * D < R) (hT : 1 ≤ T)
    (hrun : IsAlgStrongRun F g gradG mu R LF T x y v)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : GameTheory.IsVariationalInequalitySol (feasibleSet g) F xStar)
    (hxStar_ext : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      0 ≤ ⟪F xStar, z - xStar⟫_ℝ) :
    let V := 4 * LF + 4 * mu * R
    let C₁ := 8 * D ^ 2 + 3 * V ^ 2 / mu ^ 2 + 8 * R * LF / mu
    let T₀ := max (Nat.ceil (4 * C₁ / D ^ 2))
      (max (Nat.ceil (V / (mu * (R - 3 * D / 2)))) 1)
    let C_unif := max (2 * Lg * V / mu)
      (max (lg * V ^ 2 / (2 * mu ^ 2)) (Lg * (((T₀ : ℝ) + 1) * (R + D) + V / mu)))
    let C₂ := max C_unif (Lg * (R + D) * (T₀ : ℝ))
    ‖x T - xStar‖ ^ 2 ≤ C₁ / (T : ℝ) ∧ ∀ i, g i (x T) ≤ C₂ / (T : ℝ) := by
  intro V C₁ T₀ C_unif C₂
  have hDR : D ≤ R := by linarith [hg.D_pos]
  have hR_nn : 0 ≤ R := hg.D_pos.le.trans hDR
  have hT_pos : (0 : ℝ) < T := by positivity
  have hx0_xStar : ‖x 0 - xStar‖ ≤ 2 * D := by
    linarith [norm_sub_le (x 0) xStar, hg.norm_le_D hrun.1, hg.norm_le_D hxStar.1]
  let C' := 2 * ‖x 0 - xStar‖ ^ 2 + 3 * V ^ 2 / mu ^ 2 + 8 * R * LF / mu
  have hC'_le : C' ≤ C₁ := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hx0_xStar 2; dsimp only [C', C₁]; linarith
  refine ⟨?_, fun i ↦ ?_⟩
  · have hbound := algStrong_dist_sq_bound hF hg hstrongF hmu hDR hT hrun hxStar hxStar_ext
      T hT le_rfl
    have h1 : ‖x T - xStar‖ ^ 2 ≤ C' / (T : ℝ) := by
      rw [le_div_iff₀ hT_pos]
      exact le_of_mul_le_mul_right (by linarith [show (T : ℝ) ^ 2 * ‖x T - xStar‖ ^ 2 =
        (‖x T - xStar‖ ^ 2 * (T : ℝ)) * (T : ℝ) by ring]) hT_pos
    exact h1.trans (div_le_div_of_nonneg_right hC'_le hT_pos.le)
  · by_cases hTT0 : T ≤ T₀
    · have hlip := g_le_Lg_add_of_norm_le hg (hrun.x_norm_le hg hDR le_rfl) hxStar.1 i
      have h1 := mul_le_mul_of_nonneg_left (by exact_mod_cast hTT0 : (T : ℝ) ≤ T₀)
        (by have := hg.Lg_nonneg; have := hg.D_pos; positivity : 0 ≤ Lg * (R + D))
      rw [le_div_iff₀ hT_pos]; linarith [mul_le_mul_of_nonneg_right hlip hT_pos.le,
        (le_max_right C_unif (Lg * (R + D) * (T₀ : ℝ)) : Lg * (R + D) * (T₀ : ℝ) ≤ C₂)]
    · have hT0_lt : T₀ < T := not_le.mp hTT0
      let T₁ := max (Nat.ceil (4 * C' / D ^ 2)) (max (Nat.ceil (V / (mu * (R - 3 * D / 2)))) 1)
      have hT1_le : T₁ ≤ T₀ := max_le (le_trans (Nat.ceil_mono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC'_le (by norm_num)) (sq_nonneg D))) (le_max_left _ _))
        (le_max_right _ _)
      have hinact : ∀ s, T₀ ≤ s → s < T → x (s + 1) = y (s + 1) := fun s hsT0 hsT ↦ by
        rw [hrun.2.2.2 s hsT, (lem_proj_inactive_repaired hF hg hstrongF hmu hR hT hrun.1
          hrun.2.2.1 hrun.2.2.2 hrun.2.1 hxStar hxStar_ext s (hT1_le.trans hsT0) hsT).2]
      have hinit : ∀ j, g j (y (T₀ + 1)) ≤ C_unif / ((T₀ : ℝ) + 1) := fun j ↦ by
        have h1 := (abs_le.mp (hg.lipschitz j (y (T₀ + 1)) xStar)).2
        have hdist : ‖y (T₀ + 1) - xStar‖ ≤ R + D + V / (mu * ((T₀ : ℝ) + 1)) := by
          rw [hrun.2.2.1 T₀ hT0_lt]
          have hsm : ‖(1 / (mu * ((T₀ : ℝ) + 1))) • v T₀‖ ≤ V / (mu * ((T₀ : ℝ) + 1)) := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
            exact div_le_div_of_nonneg_right (hrun.2.1 T₀ hT0_lt).2.1.2 (by positivity)
          linarith [norm_sub_le (x T₀ + (1 / (mu * ((T₀ : ℝ) + 1))) • v T₀) xStar,
            norm_add_le (x T₀) ((1 / (mu * ((T₀ : ℝ) + 1))) • v T₀),
            hrun.x_norm_le hg hDR hT0_lt.le, hg.norm_le_D hxStar.1]
        have hT01_pos : (0 : ℝ) < (T₀ : ℝ) + 1 := by positivity
        have h2 : g j (y (T₀ + 1)) ≤ Lg * (R + D + V / (mu * ((T₀ : ℝ) + 1))) := by
          linarith [mul_le_mul_of_nonneg_left hdist hg.Lg_nonneg, hxStar.1 j]
        rw [le_div_iff₀ hT01_pos]; linarith [mul_le_mul_of_nonneg_left h2 hT01_pos.le,
          show ((T₀ : ℝ) + 1) * (Lg * (R + D + V / (mu * ((T₀ : ℝ) + 1)))) =
            Lg * (((T₀ : ℝ) + 1) * (R + D) + V / mu) by field_simp [hmu.ne', hT01_pos.ne'],
          (le_trans (le_max_right _ _) (le_max_right _ _) :
            Lg * (((T₀ : ℝ) + 1) * (R + D) + V / mu) ≤ C_unif)]
      have hy_bound := algStrong_unproj_feas_induction hg hmu hrun
        (le_trans (le_max_right _ _) (le_max_right _ _)) hinact
        (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) hinit
      have hsucc : T - 1 + 1 = T := Nat.sub_add_cancel hT
      have hxT : x T = y T := by
        simpa only [hsucc] using
          (hinact (T - 1) (Nat.le_sub_one_of_lt hT0_lt) (Nat.sub_lt hT zero_lt_one))
      have hyT : g i (y T) ≤ C_unif / (T : ℝ) := by
        have hcast : ((T - 1 : ℕ) : ℝ) + 1 = (T : ℝ) := by rw [Nat.cast_sub hT, Nat.cast_one]; ring
        simpa only [hsucc, hcast] using
          (hy_bound (T - 1) (Nat.le_sub_one_of_lt hT0_lt) (Nat.sub_lt hT zero_lt_one) i)
      rw [hxT]; exact hyT.trans (div_le_div_of_nonneg_right (le_max_left _ _) hT_pos.le)

end RepairedRates

/-! ### Concrete (7, 24) Counterexample for Lemma 2.6, Theorem 3.1, and Theorem 7.1 -/

section Counterexample724

private lemma eucl2_norm_sq (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma eucl2_inner (p q : EuclideanSpace ℝ (Fin 2)) : ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]; ring

private lemma eucl2_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by ext i; fin_cases i <;> assumption

/-- Counterexample operator $F(p) = p - (14, 48)$ on $\mathbb{R}^2$. -/
def ceF (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := p - WithLp.toLp 2 ![14, 48]

/-- Definitional unfolding of `ceF`. -/
theorem ceF_def (p : EuclideanSpace ℝ (Fin 2)) : ceF p = p - WithLp.toLp 2 ![14, 48] := rfl

/-- Evaluation of `ceF`. -/
@[simp, grind =]
theorem ceF_apply (p : EuclideanSpace ℝ (Fin 2)) : ceF p = p - WithLp.toLp 2 ![14, 48] := rfl

/-- Center `(-100, 0)` of the smoothed disk constraint `ceG 1`. -/
def ceCenter : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-100, 0]

/-- Definitional unfolding of `ceCenter`. -/
theorem ceCenter_def : ceCenter = WithLp.toLp 2 ![-100, 0] := rfl

/-- Counterexample constraint family on $\mathbb{R}^2$: $g_0(p) = 10 - p_0$ and
$g_1(p) = \sqrt{1 + \lVert p - (-100, 0)\rVert^2} - \sqrt{1 + 110.1^2}$. -/
def ceG (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then 10 - p 0
  else Real.sqrt (1 + ‖p - ceCenter‖ ^ 2) - Real.sqrt (1 + (1101 / 10 : ℝ) ^ 2)

/-- Definitional unfolding of `ceG`. -/
theorem ceG_def (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) : ceG i p = if i = 0 then 10 - p 0
    else Real.sqrt (1 + ‖p - ceCenter‖ ^ 2) - Real.sqrt (1 + (1101 / 10 : ℝ) ^ 2) := rfl

/-- Evaluation of `ceG 0`. -/
@[simp, grind =] theorem ceG_zero (p : EuclideanSpace ℝ (Fin 2)) : ceG 0 p = 10 - p 0 := rfl

/-- Evaluation of `ceG 1`. -/
@[simp, grind =] theorem ceG_one (p : EuclideanSpace ℝ (Fin 2)) :
    ceG 1 p = Real.sqrt (1 + ‖p - ceCenter‖ ^ 2) - Real.sqrt (1 + (1101 / 10 : ℝ) ^ 2) := rfl

/-- Exact gradient family `ceGradG` of `ceG`. -/
def ceGradG (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then WithLp.toLp 2 ![-1, 0] else (Real.sqrt (1 + ‖p - ceCenter‖ ^ 2))⁻¹ • (p - ceCenter)

/-- Definitional unfolding of `ceGradG`. -/
theorem ceGradG_def (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) : ceGradG i p = if i = 0 then
    WithLp.toLp 2 ![-1, 0] else (Real.sqrt (1 + ‖p - ceCenter‖ ^ 2))⁻¹ • (p - ceCenter) := rfl

/-- Evaluation of `ceGradG 0`. -/
@[simp, grind =]
theorem ceGradG_zero (p : EuclideanSpace ℝ (Fin 2)) : ceGradG 0 p = WithLp.toLp 2 ![-1, 0] := rfl

/-- Evaluation of `ceGradG 1`. -/
@[simp, grind =] theorem ceGradG_one (p : EuclideanSpace ℝ (Fin 2)) :
    ceGradG 1 p = (Real.sqrt (1 + ‖p - ceCenter‖ ^ 2))⁻¹ • (p - ceCenter) := rfl

/-- Initial feasible point $(10.05, 0)$ for the $(7, 24)$ counterexample. -/
def ceX0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1005 / 100, 0]

/-- Definitional unfolding of `ceX0`. -/
theorem ceX0_def : ceX0 = WithLp.toLp 2 ![1005 / 100, 0] := rfl

/-- Fixed projected boundary point $(7, 24)$ of the counterexample trajectory. -/
def ceP724 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7, 24]

/-- Definitional unfolding of `ceP724`. -/
theorem ceP724_def : ceP724 = WithLp.toLp 2 ![7, 24] := rfl

/-- Projected iterate sequence of the $(7, 24)$ counterexample. -/
def ceX (t : ℕ) : EuclideanSpace ℝ (Fin 2) := if t = 0 then ceX0 else ceP724

/-- Definitional unfolding of `ceX`. -/
theorem ceX_def (t : ℕ) : ceX t = if t = 0 then ceX0 else ceP724 := rfl

/-- Initial value of `ceX`. -/
@[simp, grind =] theorem ceX_zero : ceX 0 = ceX0 := rfl

/-- Successor value of `ceX`. -/
@[simp, grind =] theorem ceX_succ (t : ℕ) : ceX (t + 1) = ceP724 := rfl

/-- Unprojected iterate sequence of the $(7, 24)$ counterexample. -/
def ceY (t : ℕ) : EuclideanSpace ℝ (Fin 2) := if t = 0 then ceX0 else (1 + 1 / (t : ℝ)) • ceP724

/-- Definitional unfolding of `ceY`. -/
theorem ceY_def (t : ℕ) : ceY t = if t = 0 then ceX0 else (1 + 1 / (t : ℝ)) • ceP724 := rfl

/-- Initial value of `ceY`. -/
@[simp, grind =] theorem ceY_zero : ceY 0 = ceX0 := rfl

/-- Successor value of `ceY`. -/
@[simp, grind =]
theorem ceY_succ (t : ℕ) : ceY (t + 1) = (1 + 1 / ((t : ℝ) + 1)) • ceP724 := by simp [ceY]

/-- Exact QP velocity sequence of the $(7, 24)$ counterexample. -/
def ceV (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if t = 0 then WithLp.toLp 2 ![395 / 100, 48] else ceP724

/-- Definitional unfolding of `ceV`. -/
theorem ceV_def (t : ℕ) : ceV t = if t = 0 then WithLp.toLp 2 ![395 / 100, 48] else ceP724 := rfl

/-- Initial value of `ceV`. -/
@[simp, grind =] theorem ceV_zero : ceV 0 = WithLp.toLp 2 ![395 / 100, 48] := rfl

/-- Successor value of `ceV`. -/
@[simp, grind =] theorem ceV_succ (t : ℕ) : ceV (t + 1) = ceP724 := rfl

private lemma ceCenter_norm : ‖ceCenter‖ = 100 := by
  nlinarith [norm_nonneg ceCenter,
    show ‖ceCenter‖ ^ 2 = 100 ^ 2 by rw [eucl2_norm_sq]; simp [ceCenter]]

private lemma ceP724_norm : ‖ceP724‖ = 25 := by
  nlinarith [norm_nonneg ceP724, show ‖ceP724‖ ^ 2 = 25 ^ 2 by rw [eucl2_norm_sq, ceP724]; norm_num]

private lemma combo_sub_ceCenter {a b : ℝ} (hab : a + b = 1) (x y : EuclideanSpace ℝ (Fin 2)) :
    (a • x + b • y) - ceCenter = a • (x - ceCenter) + b • (y - ceCenter) := by
  rw [show a • x + b • y - ceCenter = a • x + b • y - (a + b) • ceCenter by rw [hab, one_smul]]
  module

/-- `ceF` is $1$-strongly monotone on `Set.univ`. -/
theorem ceF_stronglyMonotone : GameTheory.IsStronglyMonotoneOperatorOn Set.univ 1 ceF := by
  intro x _ y _
  rw [show ceF x - ceF y = x - y by simp only [ceF_def]; abel, real_inner_self_eq_norm_sq, one_mul]

/-- `ceF` satisfies `AssumpF ceF 25 75`. -/
theorem ceF_assumpF : AssumpF ceF 25 75 := by
  refine ⟨by norm_num, ceF_stronglyMonotone.isMonotoneOperatorOn zero_le_one,
    continuous_id.sub continuous_const, fun p hp ↦ ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right] at hp
  exact (norm_sub_le _ _).trans (by
    nlinarith [norm_nonneg (WithLp.toLp 2 (![14, 48] : Fin 2 → ℝ)),
      show ‖WithLp.toLp 2 (![14, 48] : Fin 2 → ℝ)‖ ^ 2 = 50 ^ 2 by rw [eucl2_norm_sq]; norm_num])

private lemma ceX0_mem_feasibleSet : ceX0 ∈ feasibleSet ceG := fun i ↦ by
  fin_cases i
  · change ceG 0 ceX0 ≤ 0; simp only [ceG_zero, ceX0]; norm_num
  · change ceG 1 ceX0 ≤ 0; rw [ceG_one, sub_nonpos]; refine Real.sqrt_le_sqrt ?_
    rw [eucl2_norm_sq]; simp [PiLp.sub_apply, ceX0, ceCenter]; norm_num

/-- `ceG` with `ceGradG` satisfies `AssumpG ceG ceGradG 12 1 1`. -/
theorem ceG_assumpG : AssumpG ceG ceGradG 12 1 1 := by
  have hce1_eq : ceG 1 = fun p ↦ smoothedBallG (d := 2) 0 (p - ceCenter) +
      (Real.sqrt 2 - Real.sqrt (1 + (1101 / 10 : ℝ) ^ 2)) := by
    ext p; simp [ceG_one, smoothedBallG_apply]
  have hsub_ball : feasibleSet ceG ⊆ Metric.closedBall 0 12 := fun p hp ↦ by
    have hp0 : 10 ≤ p 0 := by have := hp 0; simp only [ceG_zero] at this; linarith
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by simpa [ceG_one, sub_nonpos] using hp 1) 2
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), eucl2_norm_sq] at h2
    simp only [PiLp.sub_apply, ceCenter, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    simp only [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg p, show ‖p‖ ^ 2 ≤ 12 ^ 2 by rw [eucl2_norm_sq]; nlinarith]
  have hconv : ∀ i, ConvexOn ℝ Set.univ (ceG i) := fun i ↦ by
    fin_cases i
    · refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
      change 10 - (a • x + b • y) 0 ≤ a * (10 - x 0) + b * (10 - y 0)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact le_of_eq (by linear_combination -10 * hab)
    · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hc := (smoothedBall_assumpG.convex 0).2 (mem_univ (x - ceCenter))
        (mem_univ (y - ceCenter)) ha hb hab
      change ceG 1 (a • x + b • y) ≤ a * ceG 1 x + b * ceG 1 y
      simp only [ceG_one] at hc ⊢; rw [combo_sub_ceCenter hab x y]
      simp only [smoothedBallG_apply, smul_eq_mul] at hc
      linarith [show a * Real.sqrt 2 + b * Real.sqrt 2 = Real.sqrt 2 by
          rw [← add_mul, hab, one_mul],
        show a * Real.sqrt (1 + (1101 / 10 : ℝ) ^ 2) +
          b * Real.sqrt (1 + (1101 / 10 : ℝ) ^ 2) = Real.sqrt (1 + (1101 / 10 : ℝ) ^ 2) by
          rw [← add_mul, hab, one_mul]]
  have hsmooth : ∀ i, TauCeti.HasLipschitzGrad 1 (ceG i) (ceGradG i) := fun i ↦ by
    fin_cases i
    · refine ⟨zero_le_one, fun p ↦ ?_, fun x y ↦ ?_⟩
      · let e0neg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
        change HasFDerivAt (ceG 0) (innerSL ℝ (ceGradG 0 p)) p
        rw [show ceG 0 = fun q ↦ 10 + innerSL ℝ e0neg q by
          ext q; simp only [ceG_zero, innerSL_apply_apply]; rw [eucl2_inner]; simp [e0neg]; ring]
        simpa [ceGradG_zero, e0neg] using (innerSL ℝ e0neg).hasFDerivAt.const_add 10
      · change ‖ceGradG 0 x - ceGradG 0 y‖ ≤ 1 * ‖x - y‖; simp [ceGradG_zero, norm_nonneg]
    · refine ⟨zero_le_one, fun p ↦ ?_, fun x y ↦ ?_⟩
      · change HasFDerivAt (ceG 1) (innerSL ℝ (ceGradG 1 p)) p; rw [hce1_eq]
        refine (((smoothedBall_assumpG.smooth 0).hasFDerivAt (p - ceCenter)).comp p
          ((hasFDerivAt_id p).sub_const ceCenter) |>.add_const _).congr_fderiv ?_
        ext w; simp [ceGradG_one, smoothedBallGradG_apply]
      · change ‖ceGradG 1 x - ceGradG 1 y‖ ≤ 1 * ‖x - y‖
        simpa [ceGradG_one, smoothedBallGradG_apply, sub_sub_sub_cancel_right] using
          (smoothedBall_assumpG.smooth 0).lipschitz (x - ceCenter) (y - ceCenter)
  have hlip : ∀ i x y, |ceG i x - ceG i y| ≤ 1 * ‖x - y‖ := fun i x y ↦ by
    fin_cases i
    · change |ceG 0 x - ceG 0 y| ≤ 1 * ‖x - y‖; rw [ceG_zero, ceG_zero, one_mul]
      rw [show (10 - x 0) - (10 - y 0) = y 0 - x 0 by ring,
        show |y 0 - x 0| = |(x - y) 0| by rw [PiLp.sub_apply, abs_sub_comm],
        ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (x - y))]
      exact Real.sqrt_le_sqrt (by rw [eucl2_norm_sq]; linarith [sq_nonneg ((x - y) 1)])
    · change |ceG 1 x - ceG 1 y| ≤ 1 * ‖x - y‖
      simpa [ceG_one, smoothedBallG_apply, sub_sub_sub_cancel_right] using
        smoothedBall_assumpG.lipschitz 0 (x - ceCenter) (y - ceCenter)
  have hU_sub : frontier (feasibleSet ceG) ⊆ Metric.ball 0 13 :=
    (isClosed_feasibleSet fun i ↦ (hsmooth i).continuous).frontier_subset.trans
      (hsub_ball.trans (Metric.closedBall_subset_ball (by norm_num)))
  have hsc : StrongConvexOn (Metric.ball 0 13)
      (((1 + (113 : ℝ) ^ 2) * Real.sqrt (1 + 113 ^ 2))⁻¹) (ceG 1) := by
    refine ⟨convex_ball 0 13, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx_b : x - ceCenter ∈ Metric.closedBall 0 113 := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      simp only [Metric.mem_ball, dist_zero_right] at hx
      linarith [norm_sub_le x ceCenter, ceCenter_norm]
    have hy_b : y - ceCenter ∈ Metric.closedBall 0 113 := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      simp only [Metric.mem_ball, dist_zero_right] at hy
      linarith [norm_sub_le y ceCenter, ceCenter_norm]
    have hsc_base := (strongConvexOn_sqrt_one_add_norm_sq (H := EuclideanSpace ℝ (Fin 2))
      (by norm_num : (0 : ℝ) ≤ 113)).2 hx_b hy_b ha hb hab
    simp only [smul_eq_mul, sub_sub_sub_cancel_right] at hsc_base
    simp only [ceG_one, smul_eq_mul]; rw [combo_sub_ceCenter hab x y]
    linarith [show a * Real.sqrt (1 + (1101 / 10 : ℝ) ^ 2) +
      b * Real.sqrt (1 + (1101 / 10 : ℝ) ^ 2) = Real.sqrt (1 + (1101 / 10 : ℝ) ^ 2) by
      rw [← add_mul, hab, one_mul]]
  exact ⟨by norm_num, zero_le_one, zero_le_one, hconv, hsmooth, hlip, ⟨ceX0, ceX0_mem_feasibleSet⟩,
    hsub_ball, 1, _, by positivity, Metric.ball 0 13, Metric.isOpen_ball, hU_sub, hsc⟩

/-- `ceG` with `ceGradG` satisfies `AssumpLICQ ceG ceGradG 25 (1 / 60)`. -/
theorem ceG_assumpLICQ : AssumpLICQ ceG ceGradG 25 (1 / 60) := by
  refine ⟨by norm_num, fun p hp I hI u ↦ ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right] at hp
  rw [show (1 / 60 : ℝ) ^ 2 = 1 / 3600 by norm_num]
  by_cases h0 : (0 : Fin 2) ∈ I
  · by_cases h1 : (1 : Fin 2) ∈ I
    · have hp0 : p 0 ≤ 10 := by have := hI 0 h0; simp only [ceG_zero] at this; linarith
      have hp_norm_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 625 := by
        rw [← eucl2_norm_sq]; nlinarith [norm_nonneg p]
      have hp0_lo : -25 ≤ p 0 := by nlinarith [sq_nonneg (p 1)]
      have hp_diff_sq : (p 0 + 100) ^ 2 + (p 1) ^ 2 ≥ (1101 / 10 : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (by simpa only [ceG_one, sub_nonneg] using hI 1 h1) 2
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), eucl2_norm_sq] at hsq
        simp only [PiLp.sub_apply, ceCenter, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
        nlinarith
      have hp1_sq_lb : (2201 / 100 : ℝ) ≤ (p 1) ^ 2 := by nlinarith
      have hp_diff_ub : ‖p - ceCenter‖ ^ 2 ≤ 125 ^ 2 := by
        nlinarith [norm_nonneg (p - ceCenter), norm_sub_le p ceCenter, ceCenter_norm]
      let s := Real.sqrt (1 + ‖p - ceCenter‖ ^ 2)
      have hs_sq : s ^ 2 = 1 + ‖p - ceCenter‖ ^ 2 := Real.sq_sqrt (by positivity)
      have hs_pos : 0 < s := by positivity
      have hs_ub : s ^ 2 ≤ 15626 := by linarith
      let u0 := u ⟨0, h0⟩; let u1 := u ⟨1, h1⟩
      have hI_eq : (Finset.univ : Finset {i // i ∈ I}) = {⟨0, h0⟩, ⟨1, h1⟩} := by
        ext ⟨i, hi⟩; fin_cases i <;> simp
      have hne : (⟨0, h0⟩ : {i // i ∈ I}) ≠ ⟨1, h1⟩ := by simp
      rw [show (∑ i : {i // i ∈ I}, u i ^ 2) = u0 ^ 2 + u1 ^ 2 by rw [hI_eq, Finset.sum_pair hne],
        show (∑ i : {i // i ∈ I}, u i • ceGradG i.1 p) = u0 • ceGradG 0 p + u1 • ceGradG 1 p by
          rw [hI_eq, Finset.sum_pair hne], eucl2_norm_sq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ceGradG_zero, ceGradG_one,
        PiLp.sub_apply, ceCenter, Matrix.cons_val_zero, Matrix.cons_val_one]
      let c0 : ℝ := (p 0 + 100) / s; let c1 : ℝ := p 1 / s
      have hc0_sq : c0 ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (sq_pos_of_pos hs_pos), hs_sq, eucl2_norm_sq]
        simp only [PiLp.sub_apply, ceCenter, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [sq_nonneg (p 1)]
      have hc1_sq : (2201 / 100 : ℝ) / 15626 ≤ c1 ^ 2 := by
        rw [div_pow, le_div_iff₀ (sq_pos_of_pos hs_pos)]
        nlinarith [show (2201 / 100 : ℝ) / 15626 * s ^ 2 ≤ (2201 / 100 : ℝ) by nlinarith]
      change (1 / 3600 : ℝ) * (u0 ^ 2 + u1 ^ 2) ≤ (u0 * (-1 : ℝ) +
          u1 * (s⁻¹ * (p 0 - (-100 : ℝ)))) ^ 2 + (u0 * (0 : ℝ) + u1 * (s⁻¹ * (p 1 - 0))) ^ 2
      rw [show u0 * (-1 : ℝ) + u1 * (s⁻¹ * (p 0 - (-100 : ℝ))) = -u0 + c0 * u1 by
          dsimp only [c0]; ring,
        show u0 * (0 : ℝ) + u1 * (s⁻¹ * (p 1 - 0)) = c1 * u1 by dsimp only [c1]; ring]
      nlinarith [show 0 ≤ (3599 / 3600 : ℝ) * (u0 - (3600 / 3599 : ℝ) * c0 * u1) ^ 2 by positivity,
        show (-u0 + c0 * u1) ^ 2 + (c1 * u1) ^ 2 - (1 / 3600 : ℝ) * (u0 ^ 2 + u1 ^ 2) =
          (3599 / 3600 : ℝ) * (u0 - (3600 / 3599 : ℝ) * c0 * u1) ^ 2 +
            (c1 ^ 2 - 1 / 3600 - (1 / 3599 : ℝ) * c0 ^ 2) * u1 ^ 2 by ring, sq_nonneg u1]
    · rw [show (Finset.univ : Finset {i // i ∈ I}) = {⟨0, h0⟩} by
          ext ⟨i, hi⟩; fin_cases i
          · simp
          · exact absurd (by simpa using hi : (1 : Fin 2) ∈ I) h1,
        Finset.sum_singleton, Finset.sum_singleton, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        ceGradG_zero, eucl2_norm_sq]; norm_num; nlinarith [sq_nonneg (u ⟨0, h0⟩)]
  · by_cases h1 : (1 : Fin 2) ∈ I
    · have hact1 := hI 1 h1; simp only [ceG_one, sub_nonneg] at hact1
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hact1 2
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
      have hgrad_sq : (1 / 2 : ℝ) ≤ ‖ceGradG 1 p‖ ^ 2 := by
        rw [ceGradG_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          mul_pow, inv_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div,
          le_div_iff₀ (by positivity)]
        linarith
      rw [show (Finset.univ : Finset {i // i ∈ I}) = {⟨1, h1⟩} by
          ext ⟨i, hi⟩; fin_cases i
          · exact absurd (by simpa using hi : (0 : Fin 2) ∈ I) h0
          · simp,
        Finset.sum_singleton, Finset.sum_singleton, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [sq_nonneg (u ⟨1, h1⟩)]
    · have hemp : IsEmpty {i // i ∈ I} := ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> contradiction⟩
      simp

/-- `(ceX, ceY, ceV)` satisfies `IsAlgStrongRun ceF ceG ceGradG 1 25 75 T ceX ceY ceV` for every
horizon `T : ℕ`. -/
theorem ce_isAlgStrongRun (T : ℕ) : IsAlgStrongRun ceF ceG ceGradG 1 25 75 T ceX ceY ceV := by
  have hqp : ∀ t < T, IsApproxQP ceF ceG ceGradG (2 * 1) (4 * 75 + 4 * 1 * 25)
      ((75 : ℝ) ^ 2 / (T : ℝ) ^ 2) (ceX t) (ceV t) := fun t _ ↦ by
    refine ⟨by positivity, ⟨fun i hi ↦ ?_, ?_⟩, fun w _ ↦ ?_⟩
    · cases t with
      | zero =>
          fin_cases i
          · change 0 ≤ ceG 0 (ceX 0) at hi; simp [ceX_zero, ceX0] at hi; norm_num at hi
          · have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
              (by simpa [ceX_zero, ceG_one, sub_nonneg] using hi : _ ≤ _) 2
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), eucl2_norm_sq] at hsq
            simp [PiLp.sub_apply, ceX0, ceCenter] at hsq; norm_num at hsq
      | succ k =>
          fin_cases i
          · change 2 * 1 * ceG 0 (ceX (k + 1)) + ⟪ceGradG 0 (ceX (k + 1)), ceV (k + 1)⟫_ℝ ≤ 0
            rw [ceX_succ, ceG_zero, ceGradG_zero, ceV_succ, eucl2_inner]; simp [ceP724]; norm_num
          · have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
              (by simpa [ceX_succ, ceG_one, sub_nonneg] using hi : _ ≤ _) 2
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), eucl2_norm_sq] at hsq
            simp [PiLp.sub_apply, ceP724, ceCenter] at hsq; norm_num at hsq
    · cases t with
      | zero => nlinarith [norm_nonneg (ceV 0),
          (by rw [ceV_zero, eucl2_norm_sq]; norm_num : ‖ceV 0‖ ^ 2 ≤ (4 * 75 + 4 * 1 * 25 : ℝ) ^ 2)]
      | succ k => nlinarith [norm_nonneg (ceV (k + 1)),
          (by rw [ceV_succ, ceP724_norm]; norm_num :
            ‖ceV (k + 1)‖ ^ 2 ≤ (4 * 75 + 4 * 1 * 25 : ℝ) ^ 2)]
    · have hzero : ceV t + ceF (ceX t) = 0 := by
        cases t with
        | zero => apply eucl2_ext <;> simp [ceV_zero, ceF_apply, ceX_zero, ceX0]; norm_num
        | succ k => apply eucl2_ext <;> simp [ceV_succ, ceF_apply, ceX_succ, ceP724] <;> norm_num
      rw [hzero, inner_zero_left]; positivity
  have hy_eq : ∀ t < T, ceY (t + 1) = ceX t + (1 / (1 * ((t : ℝ) + 1))) • ceV t := fun t _ ↦ by
    cases t with
    | zero =>
        apply eucl2_ext <;> (simp [ceY_succ, ceP724, ceX_zero, ceX0, ceV_zero]; norm_num)
    | succ k => rw [ceY_succ, ceX_succ, ceV_succ, one_mul, add_smul, one_smul]
  have hx_eq : ∀ t < T, ceX (t + 1) = TauCeti.projClosedBall 0 25 (ceY (t + 1)) := fun t _ ↦ by
    rw [ceX_succ]
    have hc_pos : (0 : ℝ) < 1 + 1 / ((t : ℝ) + 1) := by positivity
    have hy_norm : ‖ceY (t + 1)‖ = (1 + 1 / ((t : ℝ) + 1)) * 25 := by
      rw [ceY_succ, norm_smul, Real.norm_of_nonneg hc_pos.le, ceP724_norm]
    have hlt : (25 : ℝ) < ‖ceY (t + 1) - 0‖ := by
      rw [sub_zero, hy_norm]; nlinarith [show (0 : ℝ) < 1 / ((t : ℝ) + 1) by positivity]
    rw [TauCeti.projClosedBall_of_lt_norm_sub hlt, sub_zero, zero_add, hy_norm, ceY_succ, smul_smul,
      show 25 / ((1 + 1 / ((t : ℝ) + 1)) * 25) * (1 + 1 / ((t : ℝ) + 1)) = 1 by
        field_simp [hc_pos.ne'], one_smul]
  exact ⟨ceX0_mem_feasibleSet, hqp, hy_eq, hx_eq⟩

private lemma ce_existsUnique_viSol :
    ∃! xStar, GameTheory.IsVariationalInequalitySol (feasibleSet ceG) ceF xStar :=
  GameTheory.existsUnique_isVariationalInequalitySol_of_continuousOn_stronglyMonotone
    ceG_assumpG.nonempty ceG_assumpG.isClosed_feasibleSet ceG_assumpG.convex_feasibleSet
    one_pos ceF_assumpF.continuous.continuousOn
    (fun x _ y _ ↦ ceF_stronglyMonotone x (mem_univ _) y (mem_univ _))

private lemma ce_algStrongAvg_eq (T : ℕ) (hT : 2 ≤ T) : algStrongAvg T ceX = ceP724 := by
  have hT_pos : (0 : ℝ) < T := by positivity
  have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by linarith [(Nat.ofNat_le_cast.mpr hT : (2 : ℝ) ≤ T)]
  rw [algStrongAvg_def, show ∑ t ∈ Finset.Ico 1 T, (t : ℝ) • ceX t =
      (∑ t ∈ Finset.Ico 1 T, (t : ℝ)) • ceP724 by
    rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp ht).1; rw [ceX_succ],
    smul_smul, sum_Ico_one_natCast T (by omega),
    show 2 / ((T : ℝ) * ((T : ℝ) - 1)) * ((T : ℝ) * ((T : ℝ) - 1) / 2) = 1 by
      field_simp [hT_pos.ne', hTm1_pos.ne'], one_smul]

/-- Counterexample refuting unconditional eventual safeguard-projection inactivity: even under
`AssumpF`, `AssumpG`, `AssumpLICQ`, $1$-strong monotonicity, $R > 2D$, and $T \ge \max\{2, 2T_1\}$,
the safeguard ball projection can remain strictly active for all $T_1 \le t < T$. -/
theorem erratum_lem_proj_inactive :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradG : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (R LF D Lg lg sigma0 mu : ℝ) (xStar : EuclideanSpace ℝ (Fin 2))
      (x y v : ℕ → EuclideanSpace ℝ (Fin 2)),
      AssumpF F R LF ∧ AssumpG g gradG D Lg lg ∧ AssumpLICQ g gradG R sigma0 ∧
        GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F ∧ 0 < mu ∧ 2 * D < R ∧
        GameTheory.IsVariationalInequalitySol (feasibleSet g) F xStar ∧
        (∀ T : ℕ, IsAlgStrongRun F g gradG mu R LF T x y v) ∧
        (∀ T : ℕ,
          let V := 4 * LF + 4 * mu * R
          let C' := 2 * ‖x 0 - xStar‖ ^ 2 + 3 * V ^ 2 / mu ^ 2 + 8 * R * LF / mu
          let T₁ := max (Nat.ceil (4 * C' / D ^ 2))
            (max (Nat.ceil (V / (mu * (R - 3 * D / 2)))) 1)
          max 2 (2 * T₁) ≤ T → ∀ t, T₁ ≤ t → t < T →
            R < ‖y (t + 1)‖ ∧ TauCeti.projClosedBall 0 R (y (t + 1)) ≠ y (t + 1)) := by
  obtain ⟨xStar, hxStar, -⟩ := ce_existsUnique_viSol
  refine ⟨ceF, ceG, ceGradG, 25, 75, 12, 1, 1, 1 / 60, 1, xStar, ceX, ceY, ceV,
    ceF_assumpF, ceG_assumpG, ceG_assumpLICQ, ceF_stronglyMonotone, one_pos, by norm_num,
    hxStar, ce_isAlgStrongRun, ?_⟩
  intro T V C' T₁ _ t _ _
  have hc_pos : (0 : ℝ) < 1 + 1 / ((t : ℝ) + 1) := by positivity
  have hy_norm : ‖ceY (t + 1)‖ = (1 + 1 / ((t : ℝ) + 1)) * 25 := by
    rw [ceY_succ, norm_smul, Real.norm_of_nonneg hc_pos.le, ceP724_norm]
  have hgt : (25 : ℝ) < ‖ceY (t + 1)‖ := by
    rw [hy_norm]; nlinarith [show (0 : ℝ) < 1 / ((t : ℝ) + 1) by positivity]
  refine ⟨hgt, fun heq ↦ ?_⟩
  have hmem : TauCeti.projClosedBall (0 : EuclideanSpace ℝ (Fin 2)) 25 (ceY (t + 1)) ∈
      Metric.closedBall 0 25 := TauCeti.mem_closedBall_projClosedBall (by norm_num) _
  rw [heq, Metric.mem_closedBall, dist_zero_right] at hmem; linarith

/-- Counterexample refuting unconditional $\mathcal{O}(1/T)$ averaged-iterate feasibility when
neither $0 \in \mathcal{C}$ nor the exterior VI condition holds: for every constant `C_feas : ℝ`
independent of `T`, there exists `T ≥ max 2 (2 * T₁)` with `C_feas / T < g 0 (algStrongAvg T x)`. -/
theorem erratum_thm_strong_feas :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradG : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (R LF D Lg lg sigma0 mu : ℝ) (xStar : EuclideanSpace ℝ (Fin 2))
      (x y v : ℕ → EuclideanSpace ℝ (Fin 2)),
      AssumpF F R LF ∧ AssumpG g gradG D Lg lg ∧ AssumpLICQ g gradG R sigma0 ∧
        GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F ∧ 0 < mu ∧ 2 * D < R ∧
        GameTheory.IsVariationalInequalitySol (feasibleSet g) F xStar ∧
        (∀ T : ℕ, IsAlgStrongRun F g gradG mu R LF T x y v) ∧
        (∀ C_feas : ℝ,
          let V := 4 * LF + 4 * mu * R
          let C' := 2 * ‖x 0 - xStar‖ ^ 2 + 3 * V ^ 2 / mu ^ 2 + 8 * R * LF / mu
          let T₁ := max (Nat.ceil (4 * C' / D ^ 2))
            (max (Nat.ceil (V / (mu * (R - 3 * D / 2)))) 1)
          ∃ T : ℕ, max 2 (2 * T₁) ≤ T ∧ ∃ i, C_feas / (T : ℝ) < g i (algStrongAvg T x)) := by
  obtain ⟨xStar, hxStar, -⟩ := ce_existsUnique_viSol
  refine ⟨ceF, ceG, ceGradG, 25, 75, 12, 1, 1, 1 / 60, 1, xStar, ceX, ceY, ceV,
    ceF_assumpF, ceG_assumpG, ceG_assumpLICQ, ceF_stronglyMonotone, one_pos, by norm_num,
    hxStar, ce_isAlgStrongRun, ?_⟩
  intro C_feas V C' T₁
  let T : ℕ := max (max 2 (2 * T₁)) (Nat.ceil (C_feas / 3) + 1)
  have hT_ge : max 2 (2 * T₁) ≤ T := le_max_left _ _
  have hT_pos : (0 : ℝ) < T := by positivity
  have hT_gt : C_feas / 3 < (T : ℝ) := by
    have h1 : ((Nat.ceil (C_feas / 3) : ℝ) + 1) ≤ (T : ℝ) := by exact_mod_cast le_max_right _ _
    linarith [Nat.le_ceil (C_feas / 3)]
  refine ⟨T, hT_ge, 0, ?_⟩
  rw [ce_algStrongAvg_eq T (le_trans (le_max_left _ _) hT_ge), ceG_zero, ceP724]
  linarith [(div_lt_iff₀ hT_pos).mpr (by linarith : C_feas < 3 * (T : ℝ)),
    show (10 - (![7, 24] : Fin 2 → ℝ) 0 : ℝ) = 3 by norm_num]

/-- Counterexample refuting unconditional $\mathcal{O}(1/T)$ last-iterate convergence when the
exterior VI condition is omitted: both `‖x T - xStar‖ ^ 2` and `g 0 (x T)` stay bounded below by
positive constants (`169` and `3`, respectively) for every `T ≥ 1`. -/
theorem erratum_thm_last_strong :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradG : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (R LF D Lg lg sigma0 mu : ℝ) (x y v : ℕ → EuclideanSpace ℝ (Fin 2)),
      AssumpF F R LF ∧ AssumpG g gradG D Lg lg ∧ AssumpLICQ g gradG R sigma0 ∧
        GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F ∧ 0 < mu ∧ 2 * D < R ∧
        (∃! xStar, GameTheory.IsVariationalInequalitySol (feasibleSet g) F xStar) ∧
        (∀ T : ℕ, IsAlgStrongRun F g gradG mu R LF T x y v) ∧
        (∀ xStar, GameTheory.IsVariationalInequalitySol (feasibleSet g) F xStar →
          ∀ C₁ C₂ : ℝ, ∃ T : ℕ, 2 ≤ T ∧
            C₁ / (T : ℝ) < ‖x T - xStar‖ ^ 2 ∧ ∃ i, C₂ / (T : ℝ) < g i (x T)) := by
  refine ⟨ceF, ceG, ceGradG, 25, 75, 12, 1, 1, 1 / 60, 1, ceX, ceY, ceV,
    ceF_assumpF, ceG_assumpG, ceG_assumpLICQ, ceF_stronglyMonotone, one_pos, by norm_num,
    ce_existsUnique_viSol, ce_isAlgStrongRun, ?_⟩
  intro xStar hxStar C₁ C₂
  let T : ℕ := max 2 (max (Nat.ceil (C₁ / 169) + 1) (Nat.ceil (C₂ / 3) + 1))
  have hT2 : 2 ≤ T := le_max_left _ _; have hT_pos : (0 : ℝ) < T := by positivity
  have hT_C1 : C₁ / 169 < (T : ℝ) := by
    have h1 : ((Nat.ceil (C₁ / 169) : ℝ) + 1) ≤ (T : ℝ) :=
      by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
    linarith [Nat.le_ceil (C₁ / 169)]
  have hT_C2 : C₂ / 3 < (T : ℝ) := by
    have h2 : ((Nat.ceil (C₂ / 3) : ℝ) + 1) ≤ (T : ℝ) :=
      by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
    linarith [Nat.le_ceil (C₂ / 3)]
  have hxStar_norm : ‖xStar‖ ≤ 12 := ceG_assumpG.norm_le_D hxStar.1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hT2
  have htri := norm_sub_le (ceP724 - xStar) (-xStar)
  rw [show (ceP724 - xStar) - (-xStar) = ceP724 by abel, norm_neg, ceP724_norm] at htri
  refine ⟨T, hT2, lt_of_lt_of_le ((div_lt_iff₀ hT_pos).mpr (by linarith : C₁ < 169 * (T : ℝ)))
    (by rw [hk, ceX_succ]; nlinarith), 0, ?_⟩
  have hdiv : C₂ / (T : ℝ) < 3 := (div_lt_iff₀ hT_pos).mpr (by linarith)
  rw [hk] at hdiv; rw [hk, ceX_succ, ceG_zero, ceP724]
  linarith [show (10 - (![7, 24] : Fin 2 → ℝ) 0 : ℝ) = 3 by norm_num]

end Counterexample724

/-! ### Benchmark Witness on the Smoothed Euclidean Unit Disk -/

section Benchmark

/-- Non-vacuity benchmark on `unitDiskStrongWitness`: starting from the boundary point `(1, 0)` on
the smoothed unit disk, a strongly monotone OPCGM run exists for every horizon `T ≥ 2` and satisfies
both the optimal $\mathcal{O}(1/T)$ optimality gap bound and the repaired $\mathcal{O}(1/T)$
last-iterate squared-distance and feasibility bounds. -/
theorem unitDisk_strong_benchmark (T : ℕ) (hT : 2 ≤ T) :
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let R : ℝ := 3; let LF : ℝ := 3; let D : ℝ := 1
    let Lg : ℝ := 1; let lg : ℝ := 1; let mu : ℝ := 1
    let V : ℝ := 4 * LF + 4 * mu * R
    let C₁ := 8 * D ^ 2 + 3 * V ^ 2 / mu ^ 2 + 8 * R * LF / mu
    let T₀ := max (Nat.ceil (4 * C₁ / D ^ 2))
      (max (Nat.ceil (V / (mu * (R - 3 * D / 2)))) 1)
    let C_unif := max (2 * Lg * V / mu)
      (max (lg * V ^ 2 / (2 * mu ^ 2)) (Lg * (((T₀ : ℝ) + 1) * (R + D) + V / mu)))
    let C₂ := max C_unif (Lg * (R + D) * (T₀ : ℝ))
    let C_zero := max (2 * Lg * V / mu) (lg * V ^ 2 / mu ^ 2)
    ∃ x y v : ℕ → EuclideanSpace ℝ (Fin 2),
      x 0 = x0 ∧
      IsAlgStrongRun id (smoothedBallG (d := 2)) smoothedBallGradG mu R LF T x y v ∧
      (∀ z ∈ feasibleSet (smoothedBallG (d := 2)),
        ⟪id z, algStrongAvg T x - z⟫_ℝ ≤ V ^ 2 / (mu * ((T : ℝ) - 1)) + 2 * R * LF / (T : ℝ)) ∧
      (∀ i, smoothedBallG (d := 2) i (algStrongAvg T x) ≤ 2 * C_zero / (T : ℝ)) ∧
      (‖x T - 0‖ ^ 2 ≤ C₁ / (T : ℝ) ∧ ∀ i, smoothedBallG (d := 2) i (x T) ≤ C₂ / (T : ℝ)) := by
  intro x0 R LF D Lg lg mu V C₁ T₀ C_unif C₂ C_zero
  obtain ⟨hF, hg, _, hstrongF, hxStar, hxStar_ext⟩ := unitDiskStrongWitness
  obtain ⟨x, y, v, hx0_eq, hrun⟩ := exists_isAlgStrongRun hF hg one_pos (by norm_num) (by
    rw [feasibleSet_smoothedBallG, Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg x0, show ‖x0‖ ^ 2 = 1 ^ 2 by rw [eucl2_norm_sq]; simp [x0]]) T
  exact ⟨x, y, v, hx0_eq, hrun,
    fun z hz ↦ thm_strong_opt hF hg hstrongF one_pos (by norm_num) hT hrun hz,
    thm_strong_feas_of_zero_mem hF hg hxStar.1 one_pos (by norm_num) hT hrun,
    thm_last_strong_repaired hF hg hstrongF one_pos (by norm_num) (by omega) hrun hxStar hxStar_ext⟩

end Benchmark

end Papers.arxiv_2609_32981
end
