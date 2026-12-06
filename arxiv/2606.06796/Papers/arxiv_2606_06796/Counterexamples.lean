module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, Kyoichi Kakuno, Daisuke Yamane,
   "Dynamics and structure of pull-in and touchdown behavior in parallel-plate electrostatic
   MEMS actuators via geometric approaches", arXiv:2606.06796, https://arxiv.org/abs/2606.06796.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2606_06796.CenterManifoldNormalForm
public import Papers.arxiv_2606_06796.Equilibria
public import Papers.arxiv_2606_06796.InfinityCharts
public import Papers.arxiv_2606_06796.Model
public import Papers.arxiv_2606_06796.Touchdown

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered
import Papers.arxiv_2606_06796.GlobalConvergence
import Papers.arxiv_2606_06796.MainTheorems

/-!
# Counterexamples, Source Discrepancy Witnesses, and Joint Non-Vacuity

This module provides compiling Lean 4 counterexamples, compiled-source discrepancy witnesses, and
joint intended-domain non-vacuity witnesses for `arXiv:2606.06796` under standard Lean axioms.

## Main declarations

* `not_isGlobalMemsSolution_of_small_damping_barrier`: general two-stage potential-barrier argument
  showing finite-time touchdown and nonexistence of global solutions for sufficiently small positive
  damping `c > 0`.
* `theorem_2_1_ii_small_damping_counterexample`, `theorem_2_1_iii_small_damping_counterexample`,
  `theorem_2_2_ii_hard_small_damping_counterexample`,
  `theorem_2_2_iii_hard_small_damping_counterexample`,
  `theorem_2_2_ii_soft_small_damping_counterexample`,
  `theorem_2_2_iii_soft_small_damping_counterexample`: all six cases (`b = 0`, `b > 0`, `b < 0`,
  critical and sub-critical) refuting unconditioned global convergence at small `c > 0`.
* `theorem_2_2_iii_hard_upper_bound_counterexample`: positive-parameter witness refuting the
  `M < 10g/27` bound in Theorem 2.3(iii) for `b > 0`.
* Algebraic, root-uniqueness, chart, Jacobian, blow-up, and asymptotic discrepancy witnesses for
  compiled Section 2, Subsection 3.1 `(3.5)`, Subsection 3.3 `Prop. 3.3`/`3.4`, Subsection 3.4
  `(3.25)`–`(3.28)`, Subsection 4.2 `(4.1)`, Subsection 4.4.1 `(4.4)`, Subsection 5.1 `(5.1)`, and
  Subsection 6.2 of `arXiv:2606.06796`.
* Joint intended-domain non-vacuity witnesses instantiating all headline theorems across linear
  (`b = 0`), hard (`b > 0`), and soft (`b < 0`) springs, including
  `joint_nonvacuity_nonlinear_subdynamic_barrier`.

## Source correspondence

* Section 2 (Theorems 2.2(ii)–(iii) `thm:IKYsh-mr1`, 2.3(ii)–(iii) `thm:IKYsh-mr2`, line 373):
  `theorem_2_*_small_damping_counterexample`, `theorem_2_2_iii_hard_upper_bound_counterexample`,
  `section_2_pullback_two_thirds_mass_witness`, `joint_nonvacuity_*`.
* Subsection 3.1 (`(3.5)` `eq:IKYsh-b02`), Subsection 3.3 (`(2.3)`, `prop:IKYsh-bf1`,
  `prop:IKYsh-bf2`), Subsection 3.4 (`f_1`, `(3.25)`–`(3.28)` `eq:IKYsh-sp2`–`eq:IKYsh-sp5`),
  Subsection 4.2 (`(4.1)`), Subsection 4.4.1 (`sub:IKYsh-d4-1`), Subsection 5.1 (`(5.1)`),
  Subsection 6.2 (`sub:IKYsh-pro2`): `section_*_witness`,
  `section_6_2_spurious_factor_two_discrepancy`.
-/

namespace Papers.arxiv_2606_06796

public section

open Asymptotics Filter Set
open scoped Topology

/-! ### 1. General two-stage small-damping touchdown theorem -/

private theorem vel_strictMono_exp_mul_Icc {m c k b_stiff g ε₀ S V T a b : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b_stiff g ε₀ S V T x v) (hm : 0 < m)
    (ha : 0 ≤ a) (hb : b < T)
    (hpos : ∀ t ∈ Icc a b, 0 < m * memsAccel m c k b_stiff g ε₀ S V (x t) (v t) + c * v t) :
    StrictMonoOn (fun t ↦ Real.exp ((c / m) * t) * v t) (Icc a b) := by
  let y : ℝ → ℝ := fun t ↦ Real.exp ((c / m) * t) * v t
  let y' : ℝ → ℝ := fun t ↦
    Real.exp ((c / m) * t) / m *
      (m * memsAccel m c k b_stiff g ε₀ S V (x t) (v t) + c * v t)
  have hsub : Icc a b ⊆ Ici 0 := fun _ ht ↦ ha.trans ht.1
  have hy_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t := fun t ht ↦ by
    have ht0 : t ∈ Ico 0 T := ⟨ha.trans ht.1, ht.2.trans_lt hb⟩
    have hexp : HasDerivAt (fun s ↦ Real.exp ((c / m) * s))
        (Real.exp ((c / m) * t) * (c / m)) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (c / m)).exp
    have hv := (h.hasDerivWithinAt_vel ht0).mono hsub
    refine (hexp.hasDerivWithinAt.mul hv).congr_deriv ?_
    dsimp only [y']
    field_simp [hm.ne']
    ring
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
    (fun t ht ↦ (hy_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hy_deriv t (interior_subset ht)).mono interior_subset)
    fun t ht ↦ mul_pos (div_pos (Real.exp_pos _) hm) (hpos t (interior_subset ht))

private lemma globPhase {m c k b g ε₀ S V : ℝ} {x : ℝ → ℝ}
    (hglob : IsGlobalMemsSolution m c k b g ε₀ S V x) {T : ℝ} (hT : 0 < T) :
    IsMemsPhaseSolution m c k b g ε₀ S V T x (derivWithin x (Ici 0)) :=
  (isMemsSolution_def m c k b g ε₀ S V T x).mp
    ((isGlobalMemsSolution_def m c k b g ε₀ S V x).mp hglob T hT)

private theorem global_mems_exit_after_barrier {m c k b g ε₀ S V r m₂ : ℝ} {x : ℝ → ℝ}
    (hm : 0 < m) (hc : 0 < c) (hg : 0 < g)
    (hglob : IsGlobalMemsSolution m c k b g ε₀ S V x)
    (hm₂ : 0 < m₂) (hF₂ : ∀ y ∈ Ico r g, m₂ ≤ pullbackPolyF b k g ε₀ S V (g - y))
    {t_r : ℝ} (ht_r : 0 < t_r) (hxr : x t_r = r) (hr0 : 0 < r)
    (hvr : 0 < derivWithin x (Ici 0) t_r) : False := by
  let v : ℝ → ℝ := derivWithin x (Ici 0)
  have hv_pos_ge : ∀ T ≥ t_r, ∀ s ∈ Icc t_r T, r ≤ x s ∧ 0 < v s := by
    intro T hT
    have hv_all : ∀ s ∈ Icc t_r T, 0 < v s := by
      by_contra hnot
      push Not at hnot
      let Sbad : Set ℝ := Icc t_r T ∩ v ⁻¹' Iic 0
      obtain ⟨s₀, hs₀_mem, hs₀_le⟩ := hnot
      have hSbad_ne : Sbad.Nonempty := ⟨s₀, hs₀_mem, hs₀_le⟩
      have hSbad_bdd : BddBelow Sbad := ⟨t_r, fun _ hs ↦ hs.1.1⟩
      have hsol := globPhase hglob (by linarith : 0 < T + 1)
      have hsub : Icc t_r T ⊆ Ico 0 (T + 1) := fun u hu ↦ ⟨ht_r.le.trans hu.1, by linarith [hu.2]⟩
      have hv_cont : ContinuousOn v (Icc t_r T) := hsol.continuousOn_vel.mono hsub
      have hSbad_closed : IsClosed Sbad :=
        hv_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
      let t_e : ℝ := sInf Sbad
      have hte_mem : t_e ∈ Sbad := hSbad_closed.closure_eq ▸ csInf_mem_closure hSbad_ne hSbad_bdd
      have hte_gt : t_r < t_e := by
        rcases eq_or_lt_of_le hte_mem.1.1 with heq | hlt
        · have : v t_r ≤ 0 := heq ▸ hte_mem.2
          linarith [show v t_r = derivWithin x (Ici 0) t_r from rfl]
        · exact hlt
      have hv_pos_int : ∀ u ∈ Ico t_r t_e, 0 < v u := fun u hu ↦ by
        by_contra hle; push Not at hle
        linarith [hu.2, csInf_le hSbad_bdd (⟨⟨hu.1, hu.2.le.trans hte_mem.1.2⟩, hle⟩ : u ∈ Sbad)]
      have hx_strict : StrictMonoOn x (Icc t_r t_e) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc t_r t_e)
          (hsol.continuousOn_pos.mono (fun u hu ↦ ⟨ht_r.le.trans hu.1,
            (hu.2.trans hte_mem.1.2).trans_lt (lt_add_one T)⟩))
          (fun u hu ↦ (hsol.hasDerivWithinAt_pos ⟨ht_r.le.trans (interior_subset hu).1,
            ((interior_subset hu).2.trans hte_mem.1.2).trans_lt (lt_add_one T)⟩).mono
            fun w hw ↦ ht_r.le.trans (interior_subset hw).1)
          fun u hu ↦ by rw [interior_Icc] at hu; exact hv_pos_int u ⟨hu.1.le, hu.2⟩
      have hpos_acc : ∀ u ∈ Icc t_r t_e,
          0 < m * memsAccel m c k b g ε₀ S V (x u) (v u) + c * v u := fun u hu ↦ by
        have hu_Ico : u ∈ Ico 0 (T + 1) := ⟨ht_r.le.trans hu.1, (hu.2.trans hte_mem.1.2).trans_lt
          (lt_add_one T)⟩
        rw [hsol.mul_accel_add_damping_eq hm.ne' hu_Ico]
        have hxu_ge : r ≤ x u := hxr ▸ hx_strict.monotoneOn (left_mem_Icc.mpr hte_gt.le) hu hu.1
        have hxu_lt : x u < g := hsol.lt_gap hu_Ico
        exact div_pos (hm₂.trans_le (hF₂ (x u) ⟨hxu_ge, hxu_lt⟩))
          (sq_pos_of_pos (sub_pos.mpr hxu_lt))
      have hexp_mono := vel_strictMono_exp_mul_Icc hsol hm ht_r.le
        (hte_mem.1.2.trans_lt (lt_add_one T)) hpos_acc
      have hlt_exp := hexp_mono (left_mem_Icc.mpr hte_gt.le) (right_mem_Icc.mpr hte_gt.le) hte_gt
      have h0_exp : 0 < Real.exp ((c / m) * t_r) * v t_r := mul_pos (Real.exp_pos _) hvr
      have hte_pos : 0 < v t_e := pos_of_mul_pos_right (h0_exp.trans hlt_exp) (Real.exp_pos _).le
      linarith [mem_Iic.mp hte_mem.2]
    have hx_mono : StrictMonoOn x (Icc t_r T) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc t_r T)
        ((globPhase hglob (by linarith : 0 < T + 1)).continuousOn_pos.mono fun u hu ↦
          ⟨ht_r.le.trans hu.1, hu.2.trans_lt (lt_add_one T)⟩)
        (fun u hu ↦ ((globPhase hglob (by linarith : 0 < T + 1)).hasDerivWithinAt_pos
          ⟨ht_r.le.trans (interior_subset hu).1,
            (interior_subset hu).2.trans_lt (lt_add_one T)⟩).mono
          fun w hw ↦ ht_r.le.trans (interior_subset hw).1)
        fun u hu ↦ hv_all u (interior_subset hu)
    exact fun s hs ↦ ⟨hxr ▸ hx_mono.monotoneOn (left_mem_Icc.mpr hT) hs hs.1, hv_all s hs⟩
  let u₀ : ℝ := max 1 (2 * g ^ 2 * (c * g + m * g + 1) / m₂)
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let T : ℝ := t_r + u₀
  have hT_ge : t_r ≤ T := by dsimp only [T]; linarith
  have hsol := globPhase hglob (by linarith : 0 < T + 1)
  have hsub : Icc t_r T ⊆ Ico 0 (T + 1) := fun s hs ↦ ⟨ht_r.le.trans hs.1, by linarith [hs.2]⟩
  have hmom : ∀ s ∈ Icc t_r T, (m₂ / g ^ 2) * (s - t_r) ≤ m * v s + c * x s := fun s hs ↦ by
    let q : ℝ → ℝ := fun y ↦ m * v y + c * x y - (m₂ / g ^ 2) * (y - t_r)
    have hq_deriv : ∀ y ∈ Icc t_r T, HasDerivWithinAt q
        (m * memsAccel m c k b g ε₀ S V (x y) (v y) + c * v y - m₂ / g ^ 2) (Icc t_r T) y :=
      fun y hy ↦ by
        have hy_Ico := hsub hy
        have hx_d := (hsol.hasDerivWithinAt_pos hy_Ico).mono (fun _ hw ↦ (hsub hw).1)
        have hv_d := (hsol.hasDerivWithinAt_vel hy_Ico).mono (fun _ hw ↦ (hsub hw).1)
        have hl_d := (((hasDerivAt_id y).sub (hasDerivAt_const y t_r)).const_mul
          (m₂ / g ^ 2)).hasDerivWithinAt (s := Icc t_r T)
        exact (((hv_d.const_mul m).fun_add (hx_d.const_mul c)).fun_sub hl_d).congr_deriv
          (by simp [v])
    have hq_mono : MonotoneOn q (Icc t_r T) := monotoneOn_of_hasDerivWithinAt_nonneg
      (convex_Icc t_r T) (fun y hy ↦ (hq_deriv y hy).continuousWithinAt)
      (fun y hy ↦ (hq_deriv y (interior_subset hy)).mono interior_subset) fun y hy ↦ by
        have hy_mem := interior_subset hy
        have hy_Ico := hsub hy_mem
        rw [hsol.mul_accel_add_damping_eq hm.ne' hy_Ico]
        have hy_ge : r ≤ x y := (hv_pos_ge T hT_ge y hy_mem).1
        have hy_lt : x y < g := hsol.lt_gap hy_Ico
        have hgy_pos : 0 < (g - x y) ^ 2 := sq_pos_of_pos (sub_pos.mpr hy_lt)
        have hgy_le : (g - x y) ^ 2 ≤ g ^ 2 := by
          have hy0 : 0 ≤ x y := hr0.le.trans hy_ge
          nlinarith
        have h1 := div_le_div_of_nonneg_left hm₂.le hgy_pos hgy_le
        have h2 := div_le_div_of_nonneg_right (hF₂ (x y) ⟨hy_ge, hy_lt⟩) hgy_pos.le
        linarith
    have hq_tr : 0 ≤ q t_r := by dsimp only [q]; rw [sub_self, mul_zero, sub_zero, hxr]; positivity
    have hle := hq_mono (left_mem_Icc.mpr hT_ge) hs hs.1
    dsimp only [q] at hle; linarith
  let p : ℝ → ℝ := fun s ↦ m * x s + c * g * (s - t_r) - (m₂ / (2 * g ^ 2)) * (s - t_r) ^ 2
  have hp_deriv : ∀ s ∈ Icc t_r T, HasDerivWithinAt p
      (m * v s + c * g - (m₂ / g ^ 2) * (s - t_r)) (Icc t_r T) s := fun s hs ↦ by
    have hs_Ico := hsub hs
    have hx_d := ((hsol.hasDerivWithinAt_pos hs_Ico).mono (fun _ hw ↦ (hsub hw).1)).const_mul m
    have hlin : HasDerivAt (fun y ↦ y - t_r) 1 s := (hasDerivAt_id' s).sub_const t_r
    have hcg_d := (hlin.const_mul (c * g)).hasDerivWithinAt (s := Icc t_r T)
    have hsq_d := ((hlin.pow 2).const_mul (m₂ / (2 * g ^ 2))).hasDerivWithinAt (s := Icc t_r T)
    exact ((hx_d.fun_add hcg_d).fun_sub hsq_d).congr_deriv (by simp [v]; ring)
  have hp_mono : MonotoneOn p (Icc t_r T) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc t_r T) (fun s hs ↦ (hp_deriv s hs).continuousWithinAt)
    (fun s hs ↦ (hp_deriv s (interior_subset hs)).mono interior_subset) fun s hs ↦ by
      have hs_mem := interior_subset hs
      have hm1 := hmom s hs_mem
      have hxs : c * x s ≤ c * g := mul_le_mul_of_nonneg_left (hsol.lt_gap (hsub hs_mem)).le hc.le
      linarith
  have hle := hp_mono (left_mem_Icc.mpr hT_ge) (right_mem_Icc.mpr hT_ge) hT_ge
  dsimp only [p] at hle
  rw [sub_self, mul_zero, add_zero, show (0 : ℝ) ^ 2 = 0 by ring, mul_zero, sub_zero,
    show T - t_r = u₀ by dsimp [T]; ring] at hle
  have hxg_T : m * x T < m * g :=
    mul_lt_mul_of_pos_left (hsol.lt_gap ⟨by linarith, lt_add_one T⟩) hm
  have hmr_pos : 0 < m * x t_r := by rw [hxr]; positivity
  have hquad_le : (m₂ / (2 * g ^ 2)) * u₀ ^ 2 < m * g + c * g * u₀ := by linarith
  have hu1 : 1 ≤ u₀ := le_max_left _ _
  have hu2 : 2 * g ^ 2 * (c * g + m * g + 1) / m₂ ≤ u₀ := le_max_right _ _
  have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg
  have hlow1 : c * g + m * g + 1 ≤ (m₂ / (2 * g ^ 2)) * u₀ := by
    have := mul_le_mul_of_nonneg_left hu2 (by positivity : 0 ≤ m₂ / (2 * g ^ 2))
    refine le_trans (le_of_eq ?_) this
    field_simp [hg2.ne', hm₂.ne']
  have hlow2 : (c * g + m * g + 1) * u₀ ≤ (m₂ / (2 * g ^ 2)) * u₀ ^ 2 := by
    rw [show (m₂ / (2 * g ^ 2)) * u₀ ^ 2 = ((m₂ / (2 * g ^ 2)) * u₀) * u₀ by ring]
    exact mul_le_mul_of_nonneg_right hlow1 hu₀_pos.le
  have hmg : 0 < m * g := mul_pos hm hg
  nlinarith

/-- General small-damping finite-time touchdown theorem: if `F(g - x) ≥ m₁ > 0` on `[0, x₁]`,
potential drops by at least `δ` on `[x₁, r]`, `F(g - x) ≥ m₂ > 0` on `[r, g)`, and
`c * Mv * r < δ`, then no global solution exists and the MEMS IVP touches down in finite time. -/
theorem not_isGlobalMemsSolution_of_small_damping_barrier
    {m c k b g ε₀ S V x₁ r m₁ δ m₂ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hx₁ : 0 < x₁) (hx₁r : x₁ < r) (hrg : r < g)
    (hm₁ : 0 < m₁) (hF₁ : ∀ x ∈ Icc 0 x₁, m₁ ≤ pullbackPolyF b k g ε₀ S V (g - x))
    (hU : ∀ x ∈ Icc x₁ r, memsPotential k b g ε₀ S V x ≤ memsPotential k b g ε₀ S V 0 - δ)
    (hm₂ : 0 < m₂) (hF₂ : ∀ x ∈ Ico r g, m₂ ≤ pullbackPolyF b k g ε₀ S V (g - x))
    (hc_small : c * Real.sqrt (2 * (memsEnergy m k b g ε₀ S V 0 0 -
      (min 0 (1 / 2 * k) * r ^ 2 + min 0 (1 / 4 * b) * r ^ 4 -
        (1 / 2) * ε₀ * S * V ^ 2 / (g - r))) / m) * r < δ) :
    (∀ x : ℝ → ℝ, ¬ IsGlobalMemsSolution m c k b g ε₀ S V x) ∧
      ∃ x : ℝ → ℝ, IsTouchdownSolution m c k b g ε₀ S V x ∧
        ¬ IsGlobalMemsSolution m c k b g ε₀ S V x := by
  let Mv : ℝ := Real.sqrt (2 * (memsEnergy m k b g ε₀ S V 0 0 -
    (min 0 (1 / 2 * k) * r ^ 2 + min 0 (1 / 4 * b) * r ^ 4 -
      (1 / 2) * ε₀ * S * V ^ 2 / (g - r))) / m)
  have hMv_nn : 0 ≤ Mv := Real.sqrt_nonneg _
  have h_no_glob : ∀ x : ℝ → ℝ, ¬ IsGlobalMemsSolution m c k b g ε₀ S V x := by
    intro x hglob
    let v : ℝ → ℝ := derivWithin x (Ici 0)
    have hx_nonneg : ∀ t ≥ 0, 0 ≤ x t := fun t ht ↦ hglob.nonneg hm hc.le hg hε₀ hS hV ht
    have hv_bd_le_r : ∀ t ≥ 0, x t ≤ r → |v t| ≤ Mv := fun t ht hxr ↦
      (globPhase hglob (by linarith : 0 < t + 1)).norm_vel_le_of_le hm hc.le hg hε₀ hS hV
        ⟨ht, lt_add_one t⟩ hrg hxr
    have hW_mono : ∀ T > 0, (∀ s ∈ Icc 0 T, x s ≤ r) → (∀ s ∈ Ioo 0 T, 0 < v s) →
        memsPotential k b g ε₀ S V 0 ≤
          memsEnergy m k b g ε₀ S V (x T) (v T) + c * Mv * x T := by
      intro T hT hxr hv_pos
      let W : ℝ → ℝ := fun s ↦ memsEnergy m k b g ε₀ S V (x s) (v s) + c * Mv * x s
      have hsol := globPhase hglob (by linarith : 0 < T + 1)
      have hsub : Icc 0 T ⊆ Ico 0 (T + 1) := fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩
      have hW_cont : ContinuousOn W (Icc 0 T) := fun s hs ↦ by
        have hE_d := (hsol.hasDerivWithinAt_energy hm.ne' (hsub hs)).mono
          (hsub.trans Ico_subset_Ici_self)
        have hx_d := (hsol.hasDerivWithinAt_pos (hsub hs)).mono
          (hsub.trans Ico_subset_Ici_self)
        exact (hE_d.fun_add (hx_d.const_mul (c * Mv))).continuousWithinAt
      have hW_deriv : ∀ s ∈ Ioo 0 T,
          HasDerivAt W (c * v s * (Mv - v s)) s := fun s hs ↦ by
        have hs0 : s ∈ Ico 0 (T + 1) := ⟨hs.1.le, by linarith [hs.2]⟩
        have hE_d := (hsol.hasDerivWithinAt_energy hm.ne' hs0).hasDerivAt (Ici_mem_nhds hs.1)
        have hx_d := (hsol.hasDerivWithinAt_pos hs0).hasDerivAt (Ici_mem_nhds hs.1)
        exact ((hE_d.fun_add (hx_d.const_mul (c * Mv))).congr_deriv (by ring))
      have hW_mono_on : MonotoneOn W (Icc 0 T) := monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        hW_cont (fun s hs ↦ (hW_deriv s (by rwa [interior_Icc] at hs)).differentiableAt
          |>.differentiableWithinAt) fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hW_deriv s hs).deriv]
          have hv_le : v s ≤ Mv :=
            (le_abs_self (v s)).trans (hv_bd_le_r s hs.1.le (hxr s ⟨hs.1.le, hs.2.le⟩))
          exact mul_nonneg (mul_nonneg hc.le (hv_pos s hs).le) (sub_nonneg.mpr hv_le)
      have h0T := hW_mono_on (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT.le
      dsimp only [W, v] at h0T
      rw [hsol.zero_fst, hsol.zero_snd, memsEnergy_def] at h0T
      simpa only [one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add, add_zero] using h0T
    have hv_small : ∃ ε > 0, ε < 1 ∧ (∀ s ∈ Icc 0 ε, x s ≤ x₁) ∧
        (∀ s ∈ Ioc 0 ε, 0 < v s) := by
      have hsol1 := globPhase hglob zero_lt_one
      have hcont0 : ContinuousWithinAt x (Ici 0) 0 :=
        (hsol1.hasDerivWithinAt_pos ⟨le_rfl, zero_lt_one⟩).continuousWithinAt
      have hev := hcont0.eventually (Iio_mem_nhds (by rw [hsol1.zero_fst]; exact hx₁))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := hev
      let ε : ℝ := min (δ₀ / 2) (1 / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hδ₀) (by norm_num)
      have hε_lt : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have hx_le_x₁ : ∀ s ∈ Icc 0 ε, x s ≤ x₁ := fun s hs ↦ by
        have hdist : dist s 0 < δ₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
          exact hs.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
        exact (hδ₀_prop hdist (mem_Ici.mpr hs.1)).le
      have hpos_acc : ∀ s ∈ Icc 0 ε,
          0 < m * memsAccel m c k b g ε₀ S V (x s) (v s) + c * v s := fun s hs ↦ by
        have hs_Ico : s ∈ Ico 0 1 := ⟨hs.1, hs.2.trans_lt hε_lt⟩
        rw [hsol1.mul_accel_add_damping_eq hm.ne' hs_Ico]
        exact div_pos (hm₁.trans_le (hF₁ (x s) ⟨hx_nonneg s hs.1, hx_le_x₁ s hs⟩))
          (sq_pos_of_pos (sub_pos.mpr (hsol1.lt_gap hs_Ico)))
      have hexp := vel_strictMono_exp_mul_Icc hsol1 hm le_rfl hε_lt hpos_acc
      refine ⟨ε, hε_pos, hε_lt, hx_le_x₁, fun s hs ↦ ?_⟩
      have hlt := hexp (left_mem_Icc.mpr hε_pos.le) ⟨hs.1.le, hs.2⟩ hs.1
      dsimp only at hlt
      rw [hsol1.zero_snd, mul_zero] at hlt
      exact pos_of_mul_pos_right hlt (Real.exp_pos _).le
    obtain ⟨ε, hε_pos, _, hxε_x₁, hvε_pos⟩ := hv_small
    have hclaimA : ∀ T : ℝ, ε ≤ T → (∀ s ∈ Icc 0 T, x s ≤ r) →
        ∀ s ∈ Ioo 0 T, 0 < v s := by
      intro T hεT hx_le_r
      by_contra hnot
      push Not at hnot
      obtain ⟨s₀, hs₀_mem, hs₀_le⟩ := hnot
      have hs₀_ge : ε ≤ s₀ := by
        by_contra hlt; push Not at hlt
        linarith [hvε_pos s₀ ⟨hs₀_mem.1, hlt.le⟩]
      let Sneg : Set ℝ := Icc ε T ∩ v ⁻¹' Iic 0
      have hSneg_ne : Sneg.Nonempty := ⟨s₀, ⟨hs₀_ge, hs₀_mem.2.le⟩, hs₀_le⟩
      have hSneg_bdd : BddBelow Sneg := ⟨ε, fun _ hs ↦ hs.1.1⟩
      have hsolT := globPhase hglob (by linarith : 0 < T + 1)
      have hv_cont : ContinuousOn v (Icc ε T) :=
        hsolT.continuousOn_vel.mono fun u hu ↦ ⟨hε_pos.le.trans hu.1, hu.2.trans_lt (lt_add_one T)⟩
      have hSneg_closed : IsClosed Sneg :=
        hv_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
      let t₀ : ℝ := sInf Sneg
      have ht₀_mem : t₀ ∈ Sneg := hSneg_closed.closure_eq ▸ csInf_mem_closure hSneg_ne hSneg_bdd
      have ht₀_gt_ε : ε < t₀ := by
        rcases eq_or_lt_of_le ht₀_mem.1.1 with heq | hlt
        · have : v ε ≤ 0 := heq ▸ ht₀_mem.2
          linarith [hvε_pos ε ⟨hε_pos, le_rfl⟩]
        · exact hlt
      have ht₀_pos : 0 < t₀ := hε_pos.trans ht₀_gt_ε
      have hv_pos_t₀ : ∀ u ∈ Ioo 0 t₀, 0 < v u := fun u hu ↦ by
        rcases le_or_gt u ε with hu_le | hu_gt
        · exact hvε_pos u ⟨hu.1, hu_le⟩
        · by_contra hle; push Not at hle
          linarith [hu.2, csInf_le hSneg_bdd (⟨⟨hu_gt.le, hu.2.le.trans ht₀_mem.1.2⟩, hle⟩ :
            u ∈ Sneg)]
      have ht₀_ge0 : v t₀ ≥ 0 := by
        have hlim : ContinuousWithinAt v (Ioo 0 t₀) t₀ :=
          ContinuousWithinAt.mono
            (hsolT.continuousOn_vel t₀ ⟨ht₀_pos.le, ht₀_mem.1.2.trans_lt (lt_add_one T)⟩)
            fun u hu ↦ ⟨hu.1.le, (hu.2.le.trans ht₀_mem.1.2).trans_lt (lt_add_one T)⟩
        have : NeBot (𝓝[Ioo 0 t₀] t₀) := right_nhdsWithin_Ioo_neBot ht₀_pos
        exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu ↦ (hv_pos_t₀ u hu).le)
      have hvt₀_0 : v t₀ = 0 := le_antisymm ht₀_mem.2 ht₀_ge0
      have hx_strict_t₀ : StrictMonoOn x (Icc 0 t₀) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 t₀)
          (hsolT.continuousOn_pos.mono fun u hu ↦ ⟨hu.1, (hu.2.trans ht₀_mem.1.2).trans_lt
            (lt_add_one T)⟩)
          (fun u hu ↦ (hsolT.hasDerivWithinAt_pos ⟨(interior_subset hu).1,
            ((interior_subset hu).2.trans ht₀_mem.1.2).trans_lt (lt_add_one T)⟩).mono
            fun w hw ↦ (interior_subset hw).1)
          fun u hu ↦ by rw [interior_Icc] at hu; exact hv_pos_t₀ u hu
      by_cases hx_t₀_le : x t₀ ≤ x₁
      · have hpos_acc : ∀ u ∈ Icc 0 t₀,
            0 < m * memsAccel m c k b g ε₀ S V (x u) (v u) + c * v u := fun u hu ↦ by
          have hu_Ico : u ∈ Ico 0 (T + 1) := ⟨hu.1, (hu.2.trans ht₀_mem.1.2).trans_lt
            (lt_add_one T)⟩
          rw [hsolT.mul_accel_add_damping_eq hm.ne' hu_Ico]
          have hxu_le : x u ≤ x₁ :=
            (hx_strict_t₀.monotoneOn hu (right_mem_Icc.mpr ht₀_pos.le) hu.2).trans hx_t₀_le
          exact div_pos (hm₁.trans_le (hF₁ (x u) ⟨hx_nonneg u hu.1, hxu_le⟩))
            (sq_pos_of_pos (sub_pos.mpr (hsolT.lt_gap hu_Ico)))
        have hexp := vel_strictMono_exp_mul_Icc hsolT hm le_rfl
          (ht₀_mem.1.2.trans_lt (lt_add_one T)) hpos_acc
        have hlt := hexp (left_mem_Icc.mpr ht₀_pos.le) (right_mem_Icc.mpr ht₀_pos.le) ht₀_pos
        dsimp only at hlt
        rw [hsolT.zero_snd, mul_zero, show v t₀ = derivWithin x (Ici 0) t₀ from rfl] at *
        have hvt₀_0' : derivWithin x (Ici 0) t₀ = 0 := hvt₀_0
        rw [hvt₀_0', mul_zero] at hlt
        exact lt_irrefl 0 hlt
      · push Not at hx_t₀_le
        have hW := hW_mono t₀ ht₀_pos
          (fun u hu ↦ hx_le_r u ⟨hu.1, hu.2.trans ht₀_mem.1.2⟩) hv_pos_t₀
        have hxt₀_mem : x t₀ ∈ Icc x₁ r := ⟨hx_t₀_le.le, hx_le_r t₀ ⟨ht₀_pos.le, ht₀_mem.1.2⟩⟩
        have hU_t₀ := hU (x t₀) hxt₀_mem
        rw [memsEnergy_def, hvt₀_0, show (1 / 2 : ℝ) * m * 0 ^ 2 = 0 by ring, zero_add] at hW
        have hcmv : c * Mv * x t₀ ≤ c * Mv * r :=
          mul_le_mul_of_nonneg_left hxt₀_mem.2 (mul_nonneg hc.le hMv_nn)
        linarith
    by_cases hall_le : ∀ t ≥ 0, x t ≤ r
    · have hv_all_pos : ∀ t > 0, 0 < v t := fun t ht ↦
        hclaimA (max t ε + 1) (by linarith [le_max_right t ε])
          (fun s hs ↦ hall_le s hs.1) t ⟨ht, by linarith [le_max_left t ε]⟩
      by_cases hall_x₁ : ∀ t ≥ 0, x t ≤ x₁
      · let T : ℝ := (m * Mv + c * x₁ + 1) * g ^ 2 / m₁ + 1
        have hT_pos : 0 < T := by positivity
        have hsolT := globPhase hglob (by linarith : 0 < T + 1)
        have hsub : Icc 0 T ⊆ Ico 0 (T + 1) := fun u hu ↦ ⟨hu.1, by linarith [hu.2]⟩
        let q : ℝ → ℝ := fun s ↦ m * v s + c * x s - (m₁ / g ^ 2) * s
        have hq_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt q
            (m * memsAccel m c k b g ε₀ S V (x s) (v s) + c * v s - m₁ / g ^ 2) (Icc 0 T) s :=
          fun s hs ↦ by
            have hx_d := (hsolT.hasDerivWithinAt_pos (hsub hs)).mono (fun _ hw ↦ (hsub hw).1)
            have hv_d := (hsolT.hasDerivWithinAt_vel (hsub hs)).mono (fun _ hw ↦ (hsub hw).1)
            have ht_d := ((hasDerivAt_id' s).const_mul (m₁ / g ^ 2)).hasDerivWithinAt
              (s := Icc 0 T)
            exact (((hv_d.const_mul m).fun_add (hx_d.const_mul c)).fun_sub ht_d).congr_deriv
              (by simp [v])
        have hq_mono : MonotoneOn q (Icc 0 T) := monotoneOn_of_hasDerivWithinAt_nonneg
          (convex_Icc 0 T) (fun s hs ↦ (hq_deriv s hs).continuousWithinAt)
          (fun s hs ↦ (hq_deriv s (interior_subset hs)).mono interior_subset) fun s hs ↦ by
            have hs_mem := interior_subset hs
            have hs_Ico := hsub hs_mem
            rw [hsolT.mul_accel_add_damping_eq hm.ne' hs_Ico]
            have hgs_pos : 0 < (g - x s) ^ 2 := sq_pos_of_pos (sub_pos.mpr (hsolT.lt_gap hs_Ico))
            have hgs_le : (g - x s) ^ 2 ≤ g ^ 2 := by
              have := hx_nonneg s hs_mem.1; have := hsolT.lt_gap hs_Ico; nlinarith
            have h1 := div_le_div_of_nonneg_left hm₁.le hgs_pos hgs_le
            have h2 := div_le_div_of_nonneg_right
              (hF₁ (x s) ⟨hx_nonneg s hs_mem.1, hall_x₁ s hs_mem.1⟩) hgs_pos.le
            linarith
        have hq0 : q 0 = 0 := by simp [q, hsolT.zero_fst, v, hsolT.zero_snd]
        have hle := hq_mono (left_mem_Icc.mpr hT_pos.le) (right_mem_Icc.mpr hT_pos.le) hT_pos.le
        rw [hq0] at hle
        dsimp only [q] at hle
        have hvT : v T ≤ Mv := (le_abs_self _).trans (hv_bd_le_r T hT_pos.le (hall_le T hT_pos.le))
        have hxT : x T ≤ x₁ := hall_x₁ T hT_pos.le
        have hupper : m * v T + c * x T ≤ m * Mv + c * x₁ := by nlinarith
        have hlower : m * Mv + c * x₁ + m₁ / g ^ 2 ≤ (m₁ / g ^ 2) * T := by
          have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg
          have : (m₁ / g ^ 2) * T = m * Mv + c * x₁ + 1 + m₁ / g ^ 2 := by
            dsimp only [T]; field_simp [hg2.ne', hm₁.ne']
          linarith [div_pos hm₁ hg2]
        linarith [div_pos hm₁ (sq_pos_of_pos hg)]
      · push Not at hall_x₁
        obtain ⟨t₁, ht₁_nn, ht₁_gt⟩ := hall_x₁
        let η : ℝ := δ - c * Mv * r
        have hη_pos : 0 < η := sub_pos.mpr hc_small
        let v₀ : ℝ := Real.sqrt (η / m)
        have hv₀_pos : 0 < v₀ := Real.sqrt_pos.mpr (div_pos hη_pos hm)
        have hv₀_sq : (1 / 2 : ℝ) * m * v₀ ^ 2 = η / 2 := by
          dsimp only [v₀]; rw [Real.sq_sqrt (div_pos hη_pos hm).le]; field_simp [hm.ne']
        let T₁ : ℝ := max t₁ ε
        let T₂ : ℝ := T₁ + (r + 1) / v₀
        have hT₁_ge : ε ≤ T₁ := le_max_right _ _
        have hT₁_pos : 0 < T₁ := hε_pos.trans_le hT₁_ge
        have hT₁₂ : T₁ < T₂ := by
          dsimp only [T₂]; linarith [div_pos (by linarith : 0 < r + 1) hv₀_pos]
        have hx_mono : MonotoneOn x (Ici 0) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
            (fun u hu ↦
              ((globPhase hglob (by linarith [mem_Ici.mp hu] : 0 < u + 1)).hasDerivWithinAt_pos
                ⟨mem_Ici.mp hu, lt_add_one u⟩).continuousWithinAt)
            (fun u hu ↦
              ((globPhase hglob
                (by linarith [mem_Ici.mp (interior_subset hu)] : 0 < u + 1)).hasDerivWithinAt_pos
                ⟨mem_Ici.mp (interior_subset hu), lt_add_one u⟩).mono interior_subset)
            fun u hu ↦ by rw [interior_Ici] at hu; exact (hv_all_pos u hu).le
        have hnot_all_v₀ : ¬ ∀ s ∈ Icc T₁ T₂, v₀ ≤ v s := by
          intro hall_v₀
          have hsol2 := globPhase hglob (by linarith : 0 < T₂ + 1)
          have hsub : Icc T₁ T₂ ⊆ Ico 0 (T₂ + 1) :=
            fun u hu ↦ ⟨hT₁_pos.le.trans hu.1, by linarith [hu.2]⟩
          have hmv := Convex.mul_sub_le_image_sub_of_le_deriv (C := v₀) (convex_Icc T₁ T₂)
            (hsol2.continuousOn_pos.mono hsub)
            (fun u hu ↦
              (hsol2.hasDerivAt_pos ⟨hT₁_pos.trans_le (interior_subset hu).1,
                (interior_subset hu).2.trans_lt (lt_add_one T₂)⟩).differentiableAt
              |>.differentiableWithinAt)
            (fun u hu ↦ by
              have hu_mem := interior_subset hu
              rw [(hsol2.hasDerivAt_pos ⟨hT₁_pos.trans_le hu_mem.1,
                hu_mem.2.trans_lt (lt_add_one T₂)⟩).deriv]
              exact hall_v₀ u hu_mem)
            T₁ (left_mem_Icc.mpr hT₁₂.le) T₂ (right_mem_Icc.mpr hT₁₂.le) hT₁₂.le
          have hvT : v₀ * (T₂ - T₁) = r + 1 := by
            dsimp only [T₂]; field_simp [hv₀_pos.ne']; ring
          linarith [hx_nonneg T₁ hT₁_pos.le, hall_le T₂ (hT₁_pos.le.trans hT₁₂.le)]
        push Not at hnot_all_v₀
        obtain ⟨t_star, ht_star_mem, hvt_lt⟩ := hnot_all_v₀
        have ht_star_pos : 0 < t_star := hT₁_pos.trans_le ht_star_mem.1
        have hxt_star_gt : x₁ < x t_star :=
          ht₁_gt.trans_le (hx_mono ht₁_nn (hT₁_pos.le.trans ht_star_mem.1)
            ((le_max_left t₁ ε).trans ht_star_mem.1))
        have hxt_star_mem : x t_star ∈ Icc x₁ r := ⟨hxt_star_gt.le, hall_le t_star ht_star_pos.le⟩
        have hU_star := hU (x t_star) hxt_star_mem
        have hW := hW_mono t_star ht_star_pos (fun s hs ↦ hall_le s hs.1)
          (fun s hs ↦ hv_all_pos s hs.1)
        have hkin_lt : (1 / 2 : ℝ) * m * v t_star ^ 2 < η / 2 := by
          have hv_pos_s : 0 < v t_star := hv_all_pos t_star ht_star_pos
          have hsq : v t_star ^ 2 < v₀ ^ 2 := by nlinarith
          nlinarith
        have hcmv : c * Mv * x t_star ≤ c * Mv * r :=
          mul_le_mul_of_nonneg_left hxt_star_mem.2 (mul_nonneg hc.le hMv_nn)
        rw [memsEnergy_def] at hW
        linarith
    · push Not at hall_le
      obtain ⟨t_hit, ht_hit_nn, hxt_hit_gt⟩ := hall_le
      let Sr : Set ℝ := Icc 0 t_hit ∩ x ⁻¹' Ici r
      have hSr_ne : Sr.Nonempty := ⟨t_hit, ⟨ht_hit_nn, le_rfl⟩, hxt_hit_gt.le⟩
      have hSr_bdd : BddBelow Sr := ⟨0, fun _ hs ↦ hs.1.1⟩
      have hsol_hit := globPhase hglob (by linarith : 0 < t_hit + 1)
      have hx_cont : ContinuousOn x (Icc 0 t_hit) :=
        hsol_hit.continuousOn_pos.mono fun u hu ↦ ⟨hu.1, hu.2.trans_lt (lt_add_one t_hit)⟩
      have hSr_closed : IsClosed Sr :=
        hx_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := r))
      let t_r : ℝ := sInf Sr
      have htr_mem : t_r ∈ Sr := hSr_closed.closure_eq ▸ csInf_mem_closure hSr_ne hSr_bdd
      have htr_pos : 0 < t_r := by
        rcases eq_or_lt_of_le htr_mem.1.1 with heq | hlt
        · have : r ≤ x 0 := heq ▸ htr_mem.2
          rw [hsol_hit.zero_fst] at this; linarith
        · exact hlt
      have hx_lt_before : ∀ s ∈ Ico 0 t_r, x s < r := fun s hs ↦ by
        by_contra hge; push Not at hge
        linarith [hs.2, csInf_le hSr_bdd (⟨⟨hs.1, hs.2.le.trans htr_mem.1.2⟩, hge⟩ : s ∈ Sr)]
      have htr_le_r : x t_r ≤ r := by
        have hlim : ContinuousWithinAt x (Ioo 0 t_r) t_r :=
          ContinuousWithinAt.mono (hx_cont t_r htr_mem.1)
            fun u hu ↦ ⟨hu.1.le, hu.2.le.trans htr_mem.1.2⟩
        have : NeBot (𝓝[Ioo 0 t_r] t_r) := right_nhdsWithin_Ioo_neBot htr_pos
        exact le_of_tendsto hlim
          (eventually_nhdsWithin_of_forall fun u hu ↦ (hx_lt_before u ⟨hu.1.le, hu.2⟩).le)
      have hx_tr : x t_r = r := le_antisymm htr_le_r htr_mem.2
      have htr_gt_ε : ε < t_r := by
        by_contra hle; push Not at hle
        have : x t_r ≤ x₁ := hxε_x₁ t_r ⟨htr_pos.le, hle⟩
        linarith
      have hv_pos_tr : ∀ s ∈ Ioo 0 t_r, 0 < v s :=
        hclaimA t_r htr_gt_ε.le
          (fun s hs ↦ by
            rcases eq_or_lt_of_le hs.2 with rfl | hlt
            · exact htr_le_r
            · exact (hx_lt_before s ⟨hs.1, hlt⟩).le)
      have hv_tr_ge : 0 ≤ v t_r := by
        have hlim : ContinuousWithinAt v (Ioo 0 t_r) t_r :=
          ContinuousWithinAt.mono
            (hsol_hit.continuousOn_vel t_r ⟨htr_pos.le, htr_mem.1.2.trans_lt (lt_add_one t_hit)⟩)
            fun u hu ↦ ⟨hu.1.le, (hu.2.le.trans htr_mem.1.2).trans_lt (lt_add_one t_hit)⟩
        have : NeBot (𝓝[Ioo 0 t_r] t_r) := right_nhdsWithin_Ioo_neBot htr_pos
        exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu ↦ (hv_pos_tr u hu).le)
      have hv_tr_pos : 0 < v t_r := by
        rcases eq_or_lt_of_le hv_tr_ge with heq | hlt
        · have hW := hW_mono t_r htr_pos (fun s hs ↦ by
            rcases eq_or_lt_of_le hs.2 with rfl | hlt
            · exact htr_le_r
            · exact (hx_lt_before s ⟨hs.1, hlt⟩).le)
            hv_pos_tr
          have hUr := hU r ⟨hx₁r.le, le_rfl⟩
          rw [memsEnergy_def, hx_tr, ← heq, show (1 / 2 : ℝ) * m * 0 ^ 2 = 0 by ring,
            zero_add] at hW
          linarith
        · exact hlt
      exact global_mems_exit_after_barrier hm hc hg hglob hm₂ hF₂ htr_pos hx_tr
        (hx₁.trans hx₁r) hv_tr_pos
  obtain ⟨x, hx_glob | hx_td⟩ :=
    exists_global_or_isTouchdown (k := k) (b := b) hm hc.le hg hε₀ hS hV
  · exact absurd hx_glob (h_no_glob x)
  · exact ⟨h_no_glob, x, hx_td, h_no_glob x⟩

/-! ### 2. Small-damping and upper-bound counterexamples to Section 2 -/

/-- Exact identity for the potential drop `U(0) - U(x)` on `[0, g)`. -/
private lemma memsPotential_zero_sub_eq {k b g ε₀ S V x : ℝ} (hg : g ≠ 0) (hxg : x ≠ g) :
    memsPotential k b g ε₀ S V 0 - memsPotential k b g ε₀ S V x =
      x / (4 * (g - x) * g) *
        (2 * ε₀ * S * V ^ 2 - 2 * g * (g - x) * k * x - g * (g - x) * b * x ^ 3) := by
  have hgx : g - x ≠ 0 := sub_ne_zero.mpr hxg.symm
  rw [memsPotential_zero, memsPotential_def]
  field_simp [hg, hgx]
  ring

private lemma pullbackPolyF_linear_bound_small_x {x : ℝ} (hx : x ∈ Icc 0 (1 / 6 : ℝ)) :
    x * (1 - x) ^ 2 ≤ 25 / 216 := by
  have h1 : 0 ≤ 1 / 6 - x := sub_nonneg.mpr hx.2
  have h2 : 0 ≤ x ^ 2 - 11 / 6 * x + 25 / 36 := by
    nlinarith [sq_nonneg (x - 5 / 6), hx.1, hx.2]
  have hid : 25 / 216 - x * (1 - x) ^ 2 = (1 / 6 - x) * (x ^ 2 - 11 / 6 * x + 25 / 36) := by
    ring
  linarith [mul_nonneg h1 h2]

private lemma linear_small_damping_barrier {ε₀ : ℝ} (hε₀ : 7 / 25 ≤ ε₀) (hε₁ : ε₀ ≤ 8 / 27) :
    (∀ x : ℝ → ℝ, ¬ IsGlobalMemsSolution 1 (1 / 10000) 1 0 1 ε₀ 1 1 x) ∧
      ∃ x : ℝ → ℝ, IsTouchdownSolution 1 (1 / 10000) 1 0 1 ε₀ 1 1 x ∧
        ¬ IsGlobalMemsSolution 1 (1 / 10000) 1 0 1 ε₀ 1 1 x := by
  have hε_pos : 0 < ε₀ := by linarith
  have hF₁ : ∀ x ∈ Icc (0 : ℝ) (1 / 6),
      (131 / 5400 : ℝ) ≤ pullbackPolyF 0 1 1 ε₀ 1 1 (1 - x) := fun x hx ↦ by
    rw [pullbackPolyF_eq_factor]
    have hbd := pullbackPolyF_linear_bound_small_x hx
    simp only [mul_one, one_pow, zero_mul, add_zero, sub_sub_cancel_left]
    nlinarith
  have hU : ∀ x ∈ Icc (1 / 6 : ℝ) (2 / 3),
      memsPotential 1 0 1 ε₀ 1 1 x ≤ memsPotential 1 0 1 ε₀ 1 1 0 - 1 / 400 := fun x hx ↦ by
    have hxg : x ≠ 1 := by linarith [hx.2]
    have hdiff := memsPotential_zero_sub_eq (k := 1) (b := 0) (g := 1) (ε₀ := ε₀) (S := 1) (V := 1)
      one_ne_zero hxg
    have hgx_pos : 0 < 1 - x := by linarith [hx.2]
    have hfac1 : (1 / 20 : ℝ) ≤ x / (4 * (1 - x) * 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hx.1]
    have hfac2 : (3 / 50 : ℝ) ≤ 2 * ε₀ * 1 * 1 ^ 2 - 2 * 1 * (1 - x) * 1 * x -
        1 * (1 - x) * 0 * x ^ 3 := by
      have hsq : 2 * x * (1 - x) ≤ 1 / 2 := by nlinarith [sq_nonneg (2 * x - 1)]
      nlinarith
    have hprod : (1 / 20 : ℝ) * (3 / 50) ≤ x / (4 * (1 - x) * 1) *
        (2 * ε₀ * 1 * 1 ^ 2 - 2 * 1 * (1 - x) * 1 * x - 1 * (1 - x) * 0 * x ^ 3) := by
      nlinarith
    linarith
  have hF₂ : ∀ x ∈ Ico (2 / 3 : ℝ) 1,
      (13 / 450 : ℝ) ≤ pullbackPolyF 0 1 1 ε₀ 1 1 (1 - x) := fun x hx ↦ by
    rw [pullbackPolyF_eq_factor]
    have hφ0 : 0 < 1 - x := sub_pos.mpr hx.2
    have hφle : 1 - x ≤ 1 / 3 := by linarith [hx.1]
    have hx_le : x ≤ 1 := hx.2.le
    have hbd : (1 - x) ^ 2 * x ≤ 1 / 9 := by nlinarith [sq_nonneg (1 - x), hx.1]
    have halg : (1 - x) ^ 2 * (1 - x - 1) * (1 + 0 * (1 - x - 1) ^ 2) + 1 / 2 * ε₀ * 1 * 1 ^ 2 =
        ε₀ / 2 - (1 - x) ^ 2 * x := by ring
    rw [halg]
    linarith
  have hc_small : (1 / 10000 : ℝ) * Real.sqrt (2 * (memsEnergy 1 1 0 1 ε₀ 1 1 0 0 -
      (min 0 (1 / 2 * 1) * (2 / 3) ^ 2 + min 0 (1 / 4 * 0) * (2 / 3) ^ 4 -
        (1 / 2) * ε₀ * 1 * 1 ^ 2 / (1 - 2 / 3))) / 1) * (2 / 3) < 1 / 400 := by
    have hsqrt_le : Real.sqrt (2 * (memsEnergy 1 1 0 1 ε₀ 1 1 0 0 -
        (min 0 (1 / 2 * 1) * (2 / 3) ^ 2 + min 0 (1 / 4 * 0) * (2 / 3) ^ 4 -
          (1 / 2) * ε₀ * 1 * 1 ^ 2 / (1 - 2 / 3))) / 1) ≤ 1 := by
      rw [memsEnergy_zero_zero, min_eq_left (by norm_num), min_eq_left (by norm_num)]
      exact Real.sqrt_le_one.mpr (by norm_num; linarith)
    nlinarith
  exact not_isGlobalMemsSolution_of_small_damping_barrier (x₁ := 1 / 6) (r := 2 / 3)
    (m₁ := 131 / 5400) (δ := 1 / 400) (m₂ := 13 / 450)
    one_pos (by norm_num) one_pos hε_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hF₁ hU (by norm_num) hF₂ hc_small

/-- Small-damping finite-time touchdown counterexample for a linear spring (`b = 0`) at critical
pull-in (`K = 0`): at `m = 1, c = 1/10000, k = 1, g = 1, ε₀ = 8/27, S = 1, V = 1`, `K = 0` holds,
yet no global solution exists and the IVP solution touches down in finite time. -/
theorem theorem_2_1_ii_small_damping_counterexample :
    ∃ m c k g ε₀ S V : ℝ,
      0 < m ∧ 0 < c ∧ 0 < k ∧ 0 < g ∧ 0 < ε₀ ∧ 0 < S ∧ 0 < V ∧
      linearPullInConst m k g ε₀ S V = 0 ∧
      (∀ x : ℝ → ℝ, ¬ IsGlobalMemsSolution m c k 0 g ε₀ S V x) ∧
      ∃ x : ℝ → ℝ, IsTouchdownSolution m c k 0 g ε₀ S V x ∧
        ¬ IsGlobalMemsSolution m c k 0 g ε₀ S V x := by
  refine ⟨1, 1 / 10000, 1, 1, 8 / 27, 1, 1, one_pos, by norm_num, one_pos, one_pos,
    by norm_num, one_pos, one_pos, ?_, linear_small_damping_barrier (by norm_num) le_rfl⟩
  rw [linearPullInConst_def]; norm_num

/-- Small-damping finite-time touchdown counterexample for a linear spring (`b = 0`) in the
sub-critical regime (`K < 0`): at `m = 1, c = 1/10000, k = 1, g = 1, ε₀ = 7/25, S = 1, V = 1`,
`K < 0` holds, yet no global solution exists and the IVP solution touches down in finite time. -/
theorem theorem_2_1_iii_small_damping_counterexample :
    ∃ m c k g ε₀ S V : ℝ,
      0 < m ∧ 0 < c ∧ 0 < k ∧ 0 < g ∧ 0 < ε₀ ∧ 0 < S ∧ 0 < V ∧
      linearPullInConst m k g ε₀ S V < 0 ∧
      (∀ x : ℝ → ℝ, ¬ IsGlobalMemsSolution m c k 0 g ε₀ S V x) ∧
      ∃ x : ℝ → ℝ, IsTouchdownSolution m c k 0 g ε₀ S V x ∧
        ¬ IsGlobalMemsSolution m c k 0 g ε₀ S V x := by
  refine ⟨1, 1 / 10000, 1, 1, 7 / 25, 1, 1, one_pos, by norm_num, one_pos, one_pos,
    by norm_num, one_pos, one_pos, ?_, linear_small_damping_barrier le_rfl (by norm_num)⟩
  rw [linearPullInConst_def]; norm_num

private lemma hard_small_damping_barrier {ε₀ : ℝ} (hε₀ : 12 / 25 ≤ ε₀) (hε₁ : ε₀ ≤ 1 / 2) :
    (∀ x : ℝ → ℝ, ¬ IsGlobalMemsSolution 1 (1 / 10000) 1 4 1 ε₀ 1 1 x) ∧
      ∃ x : ℝ → ℝ, IsTouchdownSolution 1 (1 / 10000) 1 4 1 ε₀ 1 1 x ∧
        ¬ IsGlobalMemsSolution 1 (1 / 10000) 1 4 1 ε₀ 1 1 x := by
  have hε_pos : 0 < ε₀ := by linarith
  have hb : (0 : ℝ) < 4 := by norm_num
  have hcrit : hardCriticalPhi 4 1 1 = 1 / 2 := by
    refine (hardCriticalPhi_eq_of_mem_Ioo hb one_pos one_pos ⟨by norm_num, by norm_num⟩ ?_).symm
    rw [pullbackPolyG_def]; norm_num
  have hF₁ : ∀ x ∈ Icc (0 : ℝ) (1 / 6),
      (91 / 900 : ℝ) ≤ pullbackPolyF 4 1 1 ε₀ 1 1 (1 - x) := fun x hx ↦ by
    rw [pullbackPolyF_eq_factor]
    have hbd1 : x * (1 - x) ^ 2 ≤ 25 / 216 := pullbackPolyF_linear_bound_small_x hx
    have hbd2 : 1 + 4 * x ^ 2 ≤ 10 / 9 := by nlinarith [hx.1, hx.2]
    have hprod : x * (1 - x) ^ 2 * (1 + 4 * x ^ 2) ≤ (25 / 216) * (10 / 9) :=
      mul_le_mul hbd1 hbd2 (by positivity) (by positivity)
    have halg : (1 - x) ^ 2 * (1 - x - 1) * (1 + 4 * (1 - x - 1) ^ 2) +
        1 / 2 * ε₀ * 1 * 1 ^ 2 = ε₀ / 2 - x * (1 - x) ^ 2 * (1 + 4 * x ^ 2) := by ring
    rw [halg]
    linarith
  have hU : ∀ x ∈ Icc (1 / 6 : ℝ) (2 / 3),
      memsPotential 1 4 1 ε₀ 1 1 x ≤ memsPotential 1 4 1 ε₀ 1 1 0 - 1 / 2000 := fun x hx ↦ by
    have hxg : x ≠ 1 := by linarith [hx.2]
    have hdiff := memsPotential_zero_sub_eq (k := 1) (b := 4) (g := 1) (ε₀ := ε₀) (S := 1) (V := 1)
      one_ne_zero hxg
    have hgx_pos : 0 < 1 - x := by linarith [hx.2]
    have hfac1 : (1 / 20 : ℝ) ≤ x / (4 * (1 - x) * 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hx.1]
    have hfac2 : (7 / 450 : ℝ) ≤ 2 * ε₀ * 1 * 1 ^ 2 - 2 * 1 * (1 - x) * 1 * x -
        1 * (1 - x) * 4 * x ^ 3 := by
      have h1 : 2 * x * (1 - x) ≤ 1 / 2 := by nlinarith [sq_nonneg (2 * x - 1)]
      have h2 : x * (1 - x) ≤ 1 / 4 := by nlinarith
      have h3 : x ^ 2 ≤ 4 / 9 := by nlinarith [hx.1, hx.2]
      have h4 : 4 * x ^ 3 * (1 - x) ≤ 4 / 9 := by
        rw [show 4 * x ^ 3 * (1 - x) = 4 * x ^ 2 * (x * (1 - x)) by ring]
        nlinarith [sq_nonneg x]
      linarith
    have hprod : (1 / 20 : ℝ) * (7 / 450) ≤ x / (4 * (1 - x) * 1) *
        (2 * ε₀ * 1 * 1 ^ 2 - 2 * 1 * (1 - x) * 1 * x - 1 * (1 - x) * 4 * x ^ 3) := by
      nlinarith
    linarith
  have hF₂ : ∀ x ∈ Ico (2 / 3 : ℝ) 1,
      (208 / 6075 : ℝ) ≤ pullbackPolyF 4 1 1 ε₀ 1 1 (1 - x) := by
    have hanti : AntitoneOn (pullbackPolyF 4 1 1 ε₀ 1 1) (Icc 0 (1 / 3)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 3))
        (continuous_pullbackPolyF 4 1 1 ε₀ 1 1).continuousOn
        (fun u _ ↦ (hasDerivAt_pullbackPolyF 4 1 1 ε₀ 1 1 u).differentiableAt
          |>.differentiableWithinAt) fun u hu ↦ by
        rw [interior_Icc] at hu
        rw [(hasDerivAt_pullbackPolyF 4 1 1 ε₀ 1 1 u).deriv]
        have hGu := (pullbackPolyG_sign_around_hardCriticalPhi hb one_pos one_pos).1 u
          ⟨hu.1.le, by linarith [hu.2, hcrit]⟩
        exact mul_nonpos_of_nonneg_of_nonpos hu.1.le hGu.le
    intro x hx
    have hle : pullbackPolyF 4 1 1 ε₀ 1 1 (1 / 3) ≤
        pullbackPolyF 4 1 1 ε₀ 1 1 (1 - x) :=
      hanti ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by norm_num, le_rfl⟩
        (by linarith [hx.1])
    have h13 : (208 / 6075 : ℝ) ≤ pullbackPolyF 4 1 1 ε₀ 1 1 (1 / 3) := by
      rw [pullbackPolyF_def]; linarith
    exact h13.trans hle
  have hc_small : (1 / 10000 : ℝ) * Real.sqrt (2 * (memsEnergy 1 1 4 1 ε₀ 1 1 0 0 -
      (min 0 (1 / 2 * 1) * (2 / 3) ^ 2 + min 0 (1 / 4 * 4) * (2 / 3) ^ 4 -
        (1 / 2) * ε₀ * 1 * 1 ^ 2 / (1 - 2 / 3))) / 1) * (2 / 3) < 1 / 2000 := by
    have hsqrt_le : Real.sqrt (2 * (memsEnergy 1 1 4 1 ε₀ 1 1 0 0 -
        (min 0 (1 / 2 * 1) * (2 / 3) ^ 2 + min 0 (1 / 4 * 4) * (2 / 3) ^ 4 -
          (1 / 2) * ε₀ * 1 * 1 ^ 2 / (1 - 2 / 3))) / 1) ≤ 1 := by
      rw [memsEnergy_zero_zero, min_eq_left (by norm_num), min_eq_left (by norm_num)]
      exact Real.sqrt_le_one.mpr (by norm_num; linarith)
    nlinarith
  exact not_isGlobalMemsSolution_of_small_damping_barrier (x₁ := 1 / 6) (r := 2 / 3)
    (m₁ := 91 / 900) (δ := 1 / 2000) (m₂ := 208 / 6075)
    one_pos (by norm_num) one_pos hε_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hF₁ hU (by norm_num) hF₂ hc_small

/-- Small-damping finite-time touchdown counterexample for a hard spring (`b > 0`) at critical
pull-in (`F(φ*) = 0`): at `m = 1, c = 1/10000, k = 1, b = 4, g = 1, ε₀ = 1/2, S = 1, V = 1`,
`φ* = 1/2` and `F(φ*) = 0`, yet no global solution exists and finite-time touchdown occurs. -/
theorem theorem_2_2_ii_hard_small_damping_counterexample :
    ∃ m c k b g ε₀ S V : ℝ,
      0 < m ∧ 0 < c ∧ 0 < k ∧ 0 < b ∧ 0 < g ∧ 0 < ε₀ ∧ 0 < S ∧ 0 < V ∧
      pullbackPolyF b k g ε₀ S V (hardCriticalPhi b k g) = 0 ∧
      (∀ x : ℝ → ℝ, ¬ IsGlobalMemsSolution m c k b g ε₀ S V x) ∧
      ∃ x : ℝ → ℝ, IsTouchdownSolution m c k b g ε₀ S V x ∧
        ¬ IsGlobalMemsSolution m c k b g ε₀ S V x := by
  have hb : (0 : ℝ) < 4 := by norm_num
  have hcrit : hardCriticalPhi 4 1 1 = 1 / 2 := by
    refine (hardCriticalPhi_eq_of_mem_Ioo hb one_pos one_pos ⟨by norm_num, by norm_num⟩ ?_).symm
    rw [pullbackPolyG_def]; norm_num
  refine ⟨1, 1 / 10000, 1, 4, 1, 1 / 2, 1, 1, one_pos, by norm_num, one_pos, hb, one_pos,
    by norm_num, one_pos, one_pos, ?_, hard_small_damping_barrier (by norm_num) le_rfl⟩
  rw [hcrit, pullbackPolyF_def]; norm_num

/-- Small-damping finite-time touchdown counterexample for a hard spring (`b > 0`) in the
sub-critical regime (`F(φ*) < 0`): at `m = 1, c = 1/10000, k = 1, b = 4, g = 1, ε₀ = 12/25`,
`S = 1, V = 1`, `F(φ*) < 0` holds, yet no global solution exists and finite-time touchdown
occurs. -/
theorem theorem_2_2_iii_hard_small_damping_counterexample :
    ∃ m c k b g ε₀ S V : ℝ,
      0 < m ∧ 0 < c ∧ 0 < k ∧ 0 < b ∧ 0 < g ∧ 0 < ε₀ ∧ 0 < S ∧ 0 < V ∧
      pullbackPolyF b k g ε₀ S V (hardCriticalPhi b k g) < 0 ∧
      (∀ x : ℝ → ℝ, ¬ IsGlobalMemsSolution m c k b g ε₀ S V x) ∧
      ∃ x : ℝ → ℝ, IsTouchdownSolution m c k b g ε₀ S V x ∧
        ¬ IsGlobalMemsSolution m c k b g ε₀ S V x := by
  have hb : (0 : ℝ) < 4 := by norm_num
  have hcrit : hardCriticalPhi 4 1 1 = 1 / 2 := by
    refine (hardCriticalPhi_eq_of_mem_Ioo hb one_pos one_pos ⟨by norm_num, by norm_num⟩ ?_).symm
    rw [pullbackPolyG_def]; norm_num
  refine ⟨1, 1 / 10000, 1, 4, 1, 12 / 25, 1, 1, one_pos, by norm_num, one_pos, hb, one_pos,
    by norm_num, one_pos, one_pos, ?_, hard_small_damping_barrier le_rfl (by norm_num)⟩
  rw [hcrit, pullbackPolyF_def]; norm_num

private lemma sqrt_six_bounds : 12 / 5 < Real.sqrt 6 ∧ Real.sqrt 6 < 5 / 2 := by
  constructor
  · rw [show (12 / 5 : ℝ) = Real.sqrt (144 / 25) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12 / 5)]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (5 / 2 : ℝ) = Real.sqrt (25 / 4) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma soft_crit_eps_value :
    let φStar := softCriticalPhi 1 1 1
    let εcrit : ℝ := (-2808 + 1488 * Real.sqrt 6) / 3125
    6 / 25 < εcrit ∧ εcrit < 1 / 3 ∧
      pullbackPolyF (-1) 1 1 εcrit 1 1 φStar = 0 := by
  have hφ : softCriticalPhi 1 1 1 = (6 - Real.sqrt 6) / 5 := by
    simpa only [one_mul, one_pow, mul_one] using
      softCriticalPhi_eq_of_k_eq (β := 1) (k := 1) (g := 1) one_pos one_pos (by norm_num)
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_six_bounds
  have hs2 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 := by rw [pow_succ, hs2]
  have hs4 : Real.sqrt 6 ^ 4 = 36 := by
    rw [show Real.sqrt 6 ^ 4 = (Real.sqrt 6 ^ 2) ^ 2 by ring, hs2]; norm_num
  have hs5 : Real.sqrt 6 ^ 5 = 36 * Real.sqrt 6 := by rw [pow_succ, hs4]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hφ, pullbackPolyF_eq_factor]
  ring_nf
  rw [hs5, hs4, hs3, hs2]
  ring

private lemma soft_small_damping_barrier {ε₀ : ℝ} (hε₀ : 6 / 25 ≤ ε₀) (hε₁ : ε₀ ≤ 1 / 3) :
    (∀ x : ℝ → ℝ, ¬ IsGlobalMemsSolution 1 (1 / 10000) 1 (-1) 1 ε₀ 1 1 x) ∧
      ∃ x : ℝ → ℝ, IsTouchdownSolution 1 (1 / 10000) 1 (-1) 1 ε₀ 1 1 x ∧
        ¬ IsGlobalMemsSolution 1 (1 / 10000) 1 (-1) 1 ε₀ 1 1 x := by
  have hε_pos : 0 < ε₀ := by linarith
  have hF₁ : ∀ x ∈ Icc (0 : ℝ) (1 / 10),
      (1 / 50 : ℝ) ≤ pullbackPolyF (-1) 1 1 ε₀ 1 1 (1 - x) := fun x hx ↦ by
    rw [pullbackPolyF_eq_factor]
    have halg : (1 - x) ^ 2 * (1 - x - 1) * (1 + (-1) * (1 - x - 1) ^ 2) +
        1 / 2 * ε₀ * 1 * 1 ^ 2 = ε₀ / 2 - x * (1 - x) ^ 2 * (1 - x ^ 2) := by ring
    rw [halg]
    have h1 : 0 ≤ (1 - x) ^ 2 := sq_nonneg _
    have h2 : (1 - x) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have h3 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h4 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    have h5 : (1 - x) ^ 2 * (1 - x ^ 2) ≤ 1 := by
      have hmul := mul_le_mul h2 h4 h3 zero_le_one
      linarith
    have h6 : x * ((1 - x) ^ 2 * (1 - x ^ 2)) ≤ 1 / 10 := by nlinarith [hx.1, hx.2]
    linarith
  have hU : ∀ x ∈ Icc (1 / 10 : ℝ) (1 / 2),
      memsPotential 1 (-1) 1 ε₀ 1 1 x ≤ memsPotential 1 (-1) 1 ε₀ 1 1 0 - 1 / 10000 :=
    fun x hx ↦ by
      have hxg : x ≠ 1 := by linarith [hx.2]
      have hdiff := memsPotential_zero_sub_eq (k := 1) (b := -1) (g := 1) (ε₀ := ε₀)
        (S := 1) (V := 1) one_ne_zero hxg
      have hgx_pos : 0 < 1 - x := by linarith [hx.2]
      have hfac1 : (1 / 36 : ℝ) ≤ x / (4 * (1 - x) * 1) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [hx.1]
      have hfac2 : (163 / 25600 : ℝ) ≤ 2 * ε₀ * 1 * 1 ^ 2 - 2 * 1 * (1 - x) * 1 * x -
          1 * (1 - x) * (-1) * x ^ 3 := by
        have hid : 2 * ε₀ * 1 * 1 ^ 2 - 2 * 1 * (1 - x) * 1 * x - 1 * (1 - x) * (-1) * x ^ 3 =
            2 * (ε₀ - 6 / 25) + 2 * (x - 1 / 2) ^ 2 - 1 / 50 + x ^ 3 * (1 - x) := by ring
        rw [hid]
        by_cases hx38 : x ≤ 3 / 8
        · have hsq : 1 / 64 ≤ (x - 1 / 2) ^ 2 := by nlinarith
          have hcub : 0 ≤ x ^ 3 * (1 - x) := by positivity [hx.1, hgx_pos.le]
          linarith
        · push Not at hx38
          have hsq : 0 ≤ (x - 1 / 2) ^ 2 := sq_nonneg _
          have hx2 : (9 / 64 : ℝ) < x ^ 2 := by nlinarith
          have hx3 : (27 / 512 : ℝ) < x ^ 3 := by nlinarith
          have hx1 : (1 / 2 : ℝ) ≤ 1 - x := by linarith [hx.2]
          have hcub : 27 / 1024 ≤ x ^ 3 * (1 - x) := by nlinarith
          linarith
      have hprod : (1 / 36 : ℝ) * (163 / 25600) ≤ x / (4 * (1 - x) * 1) *
          (2 * ε₀ * 1 * 1 ^ 2 - 2 * 1 * (1 - x) * 1 * x - 1 * (1 - x) * (-1) * x ^ 3) := by
        nlinarith
      linarith
  have hF₂ : ∀ x ∈ Ico (1 / 2 : ℝ) 1,
      (21 / 800 : ℝ) ≤ pullbackPolyF (-1) 1 1 ε₀ 1 1 (1 - x) := fun x hx ↦ by
    rw [pullbackPolyF_eq_factor]
    have halg : (1 - x) ^ 2 * (1 - x - 1) * (1 + (-1) * (1 - x - 1) ^ 2) +
        1 / 2 * ε₀ * 1 * 1 ^ 2 = ε₀ / 2 - (x * (1 - x)) * (1 - x) * (1 - x ^ 2) := by ring
    rw [halg]
    have h1 : 0 ≤ x * (1 - x) := mul_nonneg (by linarith [hx.1]) (sub_nonneg.mpr hx.2.le)
    have h2 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have h3 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
    have h4 : 1 - x ≤ 1 / 2 := by linarith [hx.1]
    have h5 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h6 : 1 - x ^ 2 ≤ 3 / 4 := by nlinarith [hx.1]
    have h7 : x * (1 - x) * (1 - x) ≤ 1 / 8 := by nlinarith
    have h8 : x * (1 - x) * (1 - x) * (1 - x ^ 2) ≤ 3 / 32 := by
      nlinarith [mul_nonneg h1 h3]
    linarith
  have hc_small : (1 / 10000 : ℝ) * Real.sqrt (2 * (memsEnergy 1 1 (-1) 1 ε₀ 1 1 0 0 -
      (min 0 (1 / 2 * 1) * (1 / 2) ^ 2 + min 0 (1 / 4 * (-1)) * (1 / 2) ^ 4 -
        (1 / 2) * ε₀ * 1 * 1 ^ 2 / (1 - 1 / 2))) / 1) * (1 / 2) < 1 / 10000 := by
    have hsqrt_le : Real.sqrt (2 * (memsEnergy 1 1 (-1) 1 ε₀ 1 1 0 0 -
        (min 0 (1 / 2 * 1) * (1 / 2) ^ 2 + min 0 (1 / 4 * (-1)) * (1 / 2) ^ 4 -
          (1 / 2) * ε₀ * 1 * 1 ^ 2 / (1 - 1 / 2))) / 1) ≤ 1 := by
      rw [memsEnergy_zero_zero, min_eq_left (by norm_num), min_eq_right (by norm_num)]
      exact Real.sqrt_le_one.mpr (by norm_num; linarith)
    nlinarith
  exact not_isGlobalMemsSolution_of_small_damping_barrier (x₁ := 1 / 10) (r := 1 / 2)
    (m₁ := 1 / 50) (δ := 1 / 10000) (m₂ := 21 / 800)
    one_pos (by norm_num) one_pos hε_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hF₁ hU (by norm_num) hF₂ hc_small

/-- Small-damping finite-time touchdown counterexample for a soft spring (`b < 0`) at critical
pull-in (`F(φ_*) = 0`): at `m = 1, c = 1/10000, k = 1, b = -1, g = 1, S = 1, V = 1` with the unique
critical permittivity `ε₀ = (-2808 + 1488 √6)/3125`, `F(φ_*) = 0` holds, yet no global solution
exists and finite-time touchdown occurs. -/
theorem theorem_2_2_ii_soft_small_damping_counterexample :
    ∃ m c k β g ε₀ S V : ℝ,
      0 < m ∧ 0 < c ∧ 0 < k ∧ 0 < β ∧ 0 < g ∧ 0 < ε₀ ∧ 0 < S ∧ 0 < V ∧
      pullbackPolyF (-β) k g ε₀ S V (softCriticalPhi β k g) = 0 ∧
      (∀ x : ℝ → ℝ, ¬ IsGlobalMemsSolution m c k (-β) g ε₀ S V x) ∧
      ∃ x : ℝ → ℝ, IsTouchdownSolution m c k (-β) g ε₀ S V x ∧
        ¬ IsGlobalMemsSolution m c k (-β) g ε₀ S V x := by
  let εcrit : ℝ := (-2808 + 1488 * Real.sqrt 6) / 3125
  obtain ⟨hlo, hhi, hF0⟩ := soft_crit_eps_value
  refine ⟨1, 1 / 10000, 1, 1, 1, εcrit, 1, 1, one_pos, by norm_num, one_pos, one_pos, one_pos,
    by dsimp only [εcrit]; linarith, one_pos, one_pos, hF0,
    soft_small_damping_barrier (by dsimp only [εcrit]; linarith) hhi.le⟩

/-- Small-damping finite-time touchdown counterexample for a soft spring (`b < 0`) in the
sub-critical regime (`F(φ_*) < 0`): at `m = 1, c = 1/10000, k = 1, b = -1, g = 1, ε₀ = 6/25`,
`S = 1, V = 1`, `F(φ_*) < 0` holds, yet no global solution exists and finite-time touchdown
occurs. -/
theorem theorem_2_2_iii_soft_small_damping_counterexample :
    ∃ m c k β g ε₀ S V : ℝ,
      0 < m ∧ 0 < c ∧ 0 < k ∧ 0 < β ∧ 0 < g ∧ 0 < ε₀ ∧ 0 < S ∧ 0 < V ∧
      pullbackPolyF (-β) k g ε₀ S V (softCriticalPhi β k g) < 0 ∧
      (∀ x : ℝ → ℝ, ¬ IsGlobalMemsSolution m c k (-β) g ε₀ S V x) ∧
      ∃ x : ℝ → ℝ, IsTouchdownSolution m c k (-β) g ε₀ S V x ∧
        ¬ IsGlobalMemsSolution m c k (-β) g ε₀ S V x := by
  let εcrit : ℝ := (-2808 + 1488 * Real.sqrt 6) / 3125
  obtain ⟨hlo, _, hF0⟩ := soft_crit_eps_value
  have hF_neg : pullbackPolyF (-1) 1 1 (6 / 25) 1 1 (softCriticalPhi 1 1 1) < 0 := by
    have hdiff : pullbackPolyF (-1) 1 1 (6 / 25) 1 1 (softCriticalPhi 1 1 1) =
        pullbackPolyF (-1) 1 1 εcrit 1 1 (softCriticalPhi 1 1 1) - (εcrit - 6 / 25) / 2 := by
      rw [pullbackPolyF_def, pullbackPolyF_def]; ring
    dsimp only [εcrit] at hdiff; linarith
  exact ⟨1, 1 / 10000, 1, 1, 1, 6 / 25, 1, 1, one_pos, by norm_num, one_pos, one_pos, one_pos,
    by norm_num, one_pos, one_pos, hF_neg, soft_small_damping_barrier le_rfl (by norm_num)⟩

/-- Counterexample refuting the `M < 10g/27` limiting-displacement upper bound in the sub-critical
hard-spring (`b > 0`) regime: at `m = 1, c = 12, k = 1, b = 10, g = 1, ε₀ = 4/5, S = 1, V = 1`,
all standing and damping hypotheses hold, the global solution converges to `M = 1 - φ₂`, and
`10g/27 < M`. -/
theorem theorem_2_2_iii_hard_upper_bound_counterexample :
    ∃ m c k b g ε₀ S V φ₂ : ℝ,
      0 < m ∧ 0 < c ∧ 0 < k ∧ 0 < b ∧ 0 < g ∧ 0 < ε₀ ∧ 0 < S ∧ 0 < V ∧
      pullbackPolyF b k g ε₀ S V (hardCriticalPhi b k g) < 0 ∧
      φ₂ ∈ Ioo (hardCriticalPhi b k g) g ∧
      pullbackPolyF b k g ε₀ S V φ₂ = 0 ∧
      10 * g / 27 < g - φ₂ ∧
      ∃ x : ℝ → ℝ, IsGlobalMemsSolution m c k b g ε₀ S V x ∧ Tendsto x atTop (𝓝 (g - φ₂)) := by
  have hb : (0 : ℝ) < 10 := by norm_num
  have hG_half : 0 < pullbackPolyG 10 1 1 (1 / 2) := by rw [pullbackPolyG_def]; norm_num
  have hφ_lt : hardCriticalPhi 10 1 1 < 1 / 2 := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · have := pullbackPolyG_hardCriticalPhi hb one_pos one_pos; rw [← heq] at this; linarith
    · exact absurd hG_half (not_lt.mpr
        ((pullbackPolyG_sign_around_hardCriticalPhi hb one_pos one_pos).1
          (1 / 2) ⟨by norm_num, hlt⟩).le)
  have hF_half : pullbackPolyF 10 1 1 (4 / 5) 1 1 (1 / 2) < 0 := by rw [pullbackPolyF_def]; norm_num
  have hmono : MonotoneOn (pullbackPolyF 10 1 1 (4 / 5) 1 1)
      (Icc (hardCriticalPhi 10 1 1) (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuous_pullbackPolyF 10 1 1 (4 / 5) 1 1).continuousOn
      (fun u _ ↦ (hasDerivAt_pullbackPolyF 10 1 1 (4 / 5) 1 1 u).differentiableAt
        |>.differentiableWithinAt)
      fun u hu ↦ by
        rw [interior_Icc] at hu
        rw [(hasDerivAt_pullbackPolyF 10 1 1 (4 / 5) 1 1 u).deriv]
        have hu_pos : 0 < u := (hardCriticalPhi_mem_Ioo hb one_pos one_pos).1.trans hu.1
        have hGu := (pullbackPolyG_sign_around_hardCriticalPhi hb one_pos one_pos).2 u
          ⟨hu.1, hu.2.le.trans (by norm_num)⟩
        positivity
  have hF_crit : pullbackPolyF 10 1 1 (4 / 5) 1 1 (hardCriticalPhi 10 1 1) < 0 :=
    (hmono (left_mem_Icc.mpr hφ_lt.le) (right_mem_Icc.mpr hφ_lt.le) hφ_lt.le).trans_lt hF_half
  have hmem := hardCriticalPhi_mem_Ioo hb one_pos one_pos
  have hdamp : 4 * (1 : ℝ) * (1 + 3 * max 0 (10 : ℝ) * (1 - criticalPhi 10 1 1) ^ 2) ≤ 12 ^ 2 := by
    rw [criticalPhi_pos hb, max_eq_right hb.le]; nlinarith [hmem.1, hmem.2]
  obtain ⟨φ₁, φ₂, h1, h2, hF1, hF2, _, _, _, _, ⟨x, hx⟩, hall⟩ :=
    theorem_2_2_iii_repaired (m := 1) (c := 12) (k := 1) (b := 10) (g := 1) (ε₀ := 4 / 5)
      (S := 1) (V := 1) one_pos (by norm_num) hb.ne' one_pos one_pos (by norm_num) one_pos
      one_pos (by rwa [criticalPhi_pos hb]) hdamp
  rw [criticalPhi_pos hb] at h1 h2
  have hF_17 : 0 < pullbackPolyF 10 1 1 (4 / 5) 1 1 (17 / 27) := by rw [pullbackPolyF_def]; norm_num
  have hsign := hardEquil_sign_of_two_roots hb one_pos one_pos h1 h2 hF1 hF2
  have hφ₂_lt : φ₂ < 17 / 27 := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq, hF2] at hF_17; linarith
    · exact absurd hF_17 (not_lt.mpr (hsign.2.1 (17 / 27) ⟨by linarith [h1.2, hφ_lt], hlt⟩).le)
  exact ⟨1, 12, 1, 10, 1, 4 / 5, 1, 1, φ₂, one_pos, by norm_num, one_pos, hb, one_pos,
    by norm_num, one_pos, one_pos, hF_crit, h2, hF2, by linarith, x, hx, (hall x hx).2.2.2.1⟩

/-! ### 3. Compiled-TeX algebraic, chart, and asymptotic discrepancy witnesses -/

/-- Witness that `pullbackPolyF` at `φ = 2g/3` equals `m * linearPullInConst` rather than
`linearPullInConst` when `m = 2 ≠ 1`. -/
theorem section_2_pullback_two_thirds_mass_witness :
    pullbackPolyF 0 1 1 1 1 1 (2 / 3) = 2 * linearPullInConst 2 1 1 1 1 1 ∧
      pullbackPolyF 0 1 1 1 1 1 (2 / 3) ≠ linearPullInConst 2 1 1 1 1 1 := by
  rw [show (2 / 3 : ℝ) = 2 * 1 / 3 by norm_num]
  constructor
  · simpa only [one_mul] using
      pullbackPolyF_two_thirds_eq_mul_linearPullInConst (m := 2) two_ne_zero 1 1 1 1 1
  · rw [pullbackPolyF_two_thirds_linear, linearPullInConst_def]; norm_num

/-- Soft-spring critical-root non-uniqueness witness on `(0, g)`: for `b = -1, k = 1/2, g = 1`,
both `pullbackPolyG (-1) (1/2) 1` and `pullbackPolyGTilde 1 (1/2) 1` admit two distinct roots in
`(0, 1)`. -/
theorem section_3_soft_critical_root_nonuniqueness_witness :
    ∃ φ₁ φ₂ : ℝ, φ₁ ∈ Ioo 0 1 ∧ φ₂ ∈ Ioo 0 1 ∧ φ₁ ≠ φ₂ ∧
      pullbackPolyG (-1) (1 / 2) 1 φ₁ = 0 ∧ pullbackPolyG (-1) (1 / 2) 1 φ₂ = 0 ∧
      pullbackPolyGTilde 1 (1 / 2) 1 φ₁ = 0 ∧ pullbackPolyGTilde 1 (1 / 2) 1 φ₂ = 0 := by
  obtain ⟨φ₁, φ₂, h1, h2, hne, e1, e2⟩ := pullbackPolyGTilde_counterexample
  refine ⟨φ₁, φ₂, h1, h2, hne, ?_, ?_, e1, e2⟩
  · have h := e1; rw [pullbackPolyGTilde_eq_neg_pullbackPolyG] at h; linarith
  · have h := e2; rw [pullbackPolyGTilde_eq_neg_pullbackPolyG] at h; linarith

/-- Pointwise discrepancy witness at `(m, c, k, g, ε₀, S, V) = (1, 1, 2, 3, 16, 1, 1)` showing
that `linearDiagVecField` at `(1, 1)` differs from the unadjusted quadratic diagonalized
coefficients. -/
theorem section_3_1_diag_discrepancy_witness :
    pullbackPolyF 0 2 3 16 1 1 (2 * 3 / 3) = 0 ∧
      (linearDiagVecField 1 1 2 3 16 1 1 (1, 1)).1 ≠
        -(1 : ℝ)⁻¹ * 2 * 3 * 1 ^ 2 - (9 * 1)⁻¹ * 8 * 2 * 3 ^ 5 * 1 * 1 -
          (81 * 1)⁻¹ * 16 * 2 * 3 ^ 5 * 1 ^ 2 - 2 * (1 + 4 * 3 ^ 2 / 9 * 1) ^ 3 ∧
      (linearDiagVecField 1 1 2 3 16 1 1 (1, 1)).2 ≠
        -(9 * 1)⁻¹ * 4 * 1 * 3 ^ 2 * 1 + (4 * 1 * 3)⁻¹ * 9 * 2 * 1 ^ 2 +
          (3 * 1 * 1)⁻¹ * (6 * 2 * 1 * 3 ^ 3 - 4 * 1 ^ 2 * 3) * 1 * 1 +
          (27 * 1 * 1)⁻¹ * (12 * 3 ^ 3 - 16 * 1 ^ 2 * 3 ^ 3) * 1 ^ 2 -
          (1 + 4 * 3 ^ 2 / 9 * 1) ^ 2 * 1 +
          9 * 2 / (4 * 1 * 3 ^ 2) * (1 + 4 * 3 ^ 2 / 9 * 1) ^ 3 := by
  have hF : pullbackPolyF 0 2 3 16 1 1 (2 * 3 / 3) = 0 :=
    eq_IKYsh_b02_discrepancy_witness.1
  rw [linearDiagVecField_eq_b02_repaired one_ne_zero one_ne_zero (by norm_num) hF (1, 1)]
  refine ⟨hF, ?_, ?_⟩ <;> dsimp only <;> norm_num

/-- General asymptotic incompatibility lemma: an `s`-time orbit satisfying `f s ~ c / (H * s)`
as `s → +∞` with `c ≠ 0` and `H ≠ 0` cannot also satisfy `f s ~ 2 * c / (H * s)`. -/
theorem section_6_2_spurious_factor_two_discrepancy {f : ℝ → ℝ} {c H : ℝ}
    (hc : c ≠ 0) (hH : H ≠ 0)
    (hf : f ~[atTop] fun s ↦ c / (H * s)) :
    ¬ (f ~[atTop] fun s ↦ 2 * c / (H * s)) := by
  intro hf2
  have h12 : (fun s ↦ c / (H * s)) ~[atTop] fun s ↦ 2 * c / (H * s) := hf.symm.trans hf2
  have hnz : ∀ᶠ s : ℝ in atTop, 2 * c / (H * s) ≠ 0 :=
    (eventually_ne_atTop 0).mono fun s hs ↦
      div_ne_zero (mul_ne_zero two_ne_zero hc) (mul_ne_zero hH hs)
  have hlim : Tendsto (fun s : ℝ ↦ (c / (H * s)) / (2 * c / (H * s))) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hnz).mp h12
  have heq : (fun s : ℝ ↦ (c / (H * s)) / (2 * c / (H * s))) =ᶠ[atTop] fun _ ↦ (1 / 2 : ℝ) := by
    filter_upwards [eventually_ne_atTop 0] with s hs
    field_simp [hc, hH, hs]
  have hhalf : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr' heq.symm) hlim
  norm_num at hhalf

/-- End-to-end discrepancy witness at `m = 1, c = 6, k = 9/4, b = 1, g = 3, ε₀ = 243/8, S = 1`,
`V = 1` (`φ* = 3/2`, `H = 27/4`): `sourceCritF1 ≠ critF1`, the diagonalized Jacobian action at
`(0, 1)` disagrees with the unadjusted `2 c (φ*)^2 / m` formula (`0 ≠ 27/2`, `-27/2 ≠ -27`), the
unadjusted `1/2` quadratic approximation fails `O(u^3)` tangency while `critCMQuad` violates the
unadjusted `1/2` reduced ODE up to `O(u^3)`, and an actual global orbit satisfies
`φ(t(s)) - 3/2 ~ 8/(9s)` and not `~ 16/(9s)`. -/
theorem section_3_4_and_6_2_discrepancy_witness :
    let φStar : ℝ := 3 / 2
    let H := pullbackPolyH 1 (9 / 4) 3 φStar
    let hSrc := fun u : ℝ ↦ -(H / (2 * 6 * φStar ^ 2)) * u ^ 2
    let F := shiftedDesingVecField 1 6 (9 / 4) 1 3 (243 / 8) 1 1 φStar
    let q := critDiagCoordInv 1 6 (0, 1)
    let jv := Matrix.mulVec (desingJacobian 1 6 (9 / 4) 1 3 φStar) ![q.1, q.2]
    sourceCritF1 1 (9 / 4) 3 1 φStar ≠ critF1 1 (9 / 4) 3 1 φStar ∧
      pullbackPolyF 1 (9 / 4) 3 (243 / 8) 1 1 φStar = 0 ∧
      pullbackPolyG 1 (9 / 4) 3 φStar = 0 ∧
      0 < H ∧
      (critDiagCoord 1 6 (jv 0, jv 1)).1 ≠ 1⁻¹ * 6 * φStar ^ 2 * 1 ∧
      (critDiagCoord 1 6 (jv 0, jv 1)).2 ≠ -2 * 1⁻¹ * 6 * φStar ^ 2 * 1 ∧
      ¬ ((fun u ↦ (-(H / (6 * φStar ^ 2)) * u) * (F (u, hSrc u)).1 - (F (u, hSrc u)).2)
          =O[𝓝 0] (fun u ↦ u ^ 3)) ∧
      ¬ ((fun u ↦ (F (u, critCMQuad 6 1 (9 / 4) 3 φStar u)).1 + H / (2 * 6) * u ^ 2)
          =O[𝓝 0] (fun u ↦ u ^ 3)) ∧
      ∃ x t : ℝ → ℝ, IsGlobalMemsSolution 1 6 (9 / 4) 1 3 (243 / 8) 1 1 x ∧
        ((fun s ↦ 3 - x (t s) - φStar) ~[atTop]
          fun s ↦ 6 / (H * s)) ∧
        ¬ ((fun s ↦ 3 - x (t s) - φStar) ~[atTop]
          fun s ↦ 2 * 6 / (H * s)) := by
  have hW := sourceCritF1_ne_repaired_witness
  have hD := eq_IKYsh_sp4_sp5_discrepancy_witness
  have hjac := critDiagCoord_jacobian (m := 1) (c := 6) (k := 9 / 4) (b := 1) (g := 3)
    (φStar := 3 / 2) one_ne_zero (by norm_num) hW.2.1 (0, 1)
  dsimp only at hjac
  have hcrit : criticalPhi 1 (9 / 4) 3 = 3 / 2 := by
    rw [criticalPhi_pos one_pos]; exact hW.2.2.1
  have hdamp : 4 * (1 : ℝ) * (9 / 4 + 3 * max 0 (1 : ℝ) * (3 - criticalPhi 1 (9 / 4) 3) ^ 2) ≤
      6 ^ 2 := by
    rw [hcrit, max_eq_right zero_le_one]; norm_num
  obtain ⟨_, _, _, _, ⟨x, hx⟩, hall⟩ := theorem_2_2_ii_repaired (m := 1) (c := 6) (k := 9 / 4)
    (b := 1) (g := 3) (ε₀ := 243 / 8) (S := 1) (V := 1) one_pos (by norm_num) one_ne_zero
    (by norm_num) (by norm_num) (by norm_num) one_pos one_pos
    (by rw [hcrit]; exact hW.1) hdamp
  obtain ⟨_, _, _, _, _, _, _, _, _, t, _, _, _, _, _, heqv⟩ := hall x hx
  rw [hcrit] at heqv
  refine ⟨hW.2.2.2.2, hW.1, hW.2.1, hW.2.2.2.1, ?_, ?_, hD.2.2.1, hD.2.2.2.1,
    x, t, hx, heqv, section_6_2_spurious_factor_two_discrepancy (by norm_num) hW.2.2.2.1.ne' heqv⟩
  · rw [hjac]; norm_num
  · rw [hjac]; norm_num

private lemma chartU1JacLinear_one_one (m c k g x : ℝ) :
    chartU1JacLinear m c k g x 1 1 = -(c / m) - 2 * x := by
  have h1 := (hasFDerivAt_chartU1FieldLinear_zero m c k g 1 1 1 x).comp_hasDerivAt x
    ((hasDerivAt_const x (0 : ℝ)).prodMk (hasDerivAt_id' x))
  have h2 : HasDerivAt (fun t ↦ chartU1FieldLinear m c k g 1 1 1 (0, t))
      (0, -(c / m) - 2 * x) x := by
    have hfun : (fun t ↦ chartU1FieldLinear m c k g 1 1 1 (0, t)) =
        fun t ↦ (0, -(c / m) * t - k / m - t ^ 2) := by
      funext t; rw [chartU1FieldLinear_def]; ext <;> ring
    rw [hfun]
    refine (hasDerivAt_const x (0 : ℝ)).prodMk ?_
    refine ((((hasDerivAt_id' x).const_mul (-(c / m))).sub_const (k / m)).sub
      (hasDerivAt_pow 2 x)).congr_deriv ?_
    norm_num
  have h2nd := congrArg Prod.snd (h1.unique h2)
  simpa only [chartJacCLM_apply, mul_zero, zero_add, mul_one] using h2nd

private lemma chartU1JacNonlinear_one_zero (m c b g x : ℝ) :
    chartU1JacNonlinear m c b g x 1 0 = -(c / m) * x + 3 * g * b / m := by
  have h1 := (hasFDerivAt_chartU1FieldNonlinear_zero m c 1 b g 1 1 1 x).comp_hasDerivAt 0
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 x))
  have h2 : HasDerivAt (fun t ↦ chartU1FieldNonlinear m c 1 b g 1 1 1 (t, x))
      (-x, -(c / m) * x + 3 * g * b / m) 0 := by
    have hfun : (fun t ↦ chartU1FieldNonlinear m c 1 b g 1 1 1 (t, x)) = fun t ↦
        (-x * t, -(c / m) * x * t - b / m + (3 * g * b / m) * t -
          ((3 * g ^ 2 * b + 1) / m) * t ^ 2 + (g * (1 + b * g ^ 2) / m) * t ^ 3 -
          (1 / (2 * m)) * t ^ 5 - 2 * x ^ 2) := by
      funext t; rw [chartU1FieldNonlinear_def]; ext <;> ring
    rw [hfun]
    have hfst : HasDerivAt (fun t : ℝ ↦ -x * t) (-x) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul (-x)).congr_deriv (mul_one (-x))
    refine hfst.prodMk ?_
    have hlin := (((hasDerivAt_id' (0 : ℝ)).const_mul (-(c / m) * x)).sub_const (b / m)).add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (3 * g * b / m))
    have hq := (hlin.sub ((hasDerivAt_pow 2 (0 : ℝ)).const_mul ((3 * g ^ 2 * b + 1) / m))).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (g * (1 + b * g ^ 2) / m))
    have h5 := (hq.sub ((hasDerivAt_pow 5 (0 : ℝ)).const_mul (1 / (2 * m)))).sub_const (2 * x ^ 2)
    refine h5.congr_deriv ?_
    norm_num
  have h2nd := congrArg Prod.snd (h1.unique h2)
  simpa only [chartJacCLM_apply, mul_one, mul_zero, add_zero] using h2nd

private lemma chartU1JacNonlinear_one_one (m c b g x : ℝ) :
    chartU1JacNonlinear m c b g x 1 1 = -4 * x := by
  have h1 := (hasFDerivAt_chartU1FieldNonlinear_zero m c 1 b g 1 1 1 x).comp_hasDerivAt x
    ((hasDerivAt_const x (0 : ℝ)).prodMk (hasDerivAt_id' x))
  have h2 : HasDerivAt (fun t ↦ chartU1FieldNonlinear m c 1 b g 1 1 1 (0, t))
      (0, -4 * x) x := by
    have hfun : (fun t ↦ chartU1FieldNonlinear m c 1 b g 1 1 1 (0, t)) =
        fun t ↦ (0, -(b / m) - 2 * t ^ 2) := by
      funext t; rw [chartU1FieldNonlinear_def]; ext <;> ring
    rw [hfun]
    refine (hasDerivAt_const x (0 : ℝ)).prodMk ?_
    refine ((hasDerivAt_const x (-(b / m))).sub ((hasDerivAt_pow 2 x).const_mul 2)).congr_deriv ?_
    norm_num; ring
  have h2nd := congrArg Prod.snd (h1.unique h2)
  simpa only [chartJacCLM_apply, mul_zero, zero_add, mul_one] using h2nd

/-- Linear-spring `Ū₁` chart discrepancy witness at `m = 1, c = 3, k = 2, g = 1, ε₀ = 1, S = 1`,
`V = 1`: the `+c` roots `1, 2` are not equilibria of `chartU1FieldLinear`; the actual equilibria
are `(0, -2)` (unstable node with eigenvalues `2, 1 > 0`, not a saddle) and `(0, -1)` (saddle
with eigenvalues `1 > 0, -1 < 0`, not unstable), with opposite-sign `(2, 2)` Jacobian entries. -/
theorem section_4_2_chartU1_discrepancy_witness :
    chartU1FieldLinear 1 3 2 1 1 1 1 (0, 1) ≠ (0, 0) ∧
      chartU1FieldLinear 1 3 2 1 1 1 1 (0, 2) ≠ (0, 0) ∧
      chartU1EquilMinus 1 3 2 = -2 ∧
      chartU1EquilPlus 1 3 2 = -1 ∧
      chartU1FieldLinear 1 3 2 1 1 1 1 (0, -2) = (0, 0) ∧
      chartU1FieldLinear 1 3 2 1 1 1 1 (0, -1) = (0, 0) ∧
      Module.End.HasEigenvalue (chartU1JacLinear 1 3 2 1 (-2)).toLin' 2 ∧
      Module.End.HasEigenvalue (chartU1JacLinear 1 3 2 1 (-2)).toLin' 1 ∧
      Module.End.HasEigenvalue (chartU1JacLinear 1 3 2 1 (-1)).toLin' 1 ∧
      Module.End.HasEigenvalue (chartU1JacLinear 1 3 2 1 (-1)).toLin' (-1) ∧
      chartU1JacLinear 1 3 2 1 (-2) 1 1 ≠ -1 ∧
      chartU1JacLinear 1 3 2 1 (-1) 1 1 ≠ 1 := by
  have he_m := chartU1JacLinear_at_minus_eigs (m := 1) (c := 3) (k := 2) (g := 1)
    one_pos (by norm_num) (by norm_num) (by norm_num)
  have he_p := chartU1JacLinear_at_plus_eigs (m := 1) (c := 3) (k := 2) (g := 1)
    one_pos (by norm_num) (by norm_num) (by norm_num)
  have hsqrt1 : Real.sqrt ((3 : ℝ) ^ 2 - 4 * 2 * 1) = 1 := by
    rw [show (3 : ℝ) ^ 2 - 4 * 2 * 1 = 1 by norm_num, Real.sqrt_one]
  have he_m_eq := he_m.2.2.2.1
  have he_p_eq := he_p.2.2.2.1
  rw [hsqrt1] at he_m_eq he_p_eq
  have hm : chartU1EquilMinus 1 3 2 = -2 := by linarith
  have hp : chartU1EquilPlus 1 3 2 = -1 := by linarith
  have h1 : chartU1FieldLinear 1 3 2 1 1 1 1 (0, 1) ≠ (0, 0) := by
    intro h; rw [chartU1FieldLinear_def] at h; have := congrArg Prod.snd h; norm_num at this
  have h2 : chartU1FieldLinear 1 3 2 1 1 1 1 (0, 2) ≠ (0, 0) := by
    intro h; rw [chartU1FieldLinear_def] at h; have := congrArg Prod.snd h; norm_num at this
  have heqm : chartU1FieldLinear 1 3 2 1 1 1 1 (0, -2) = (0, 0) := by
    rw [chartU1FieldLinear_def]; ext <;> norm_num
  have heqp : chartU1FieldLinear 1 3 2 1 1 1 1 (0, -1) = (0, 0) := by
    rw [chartU1FieldLinear_def]; ext <;> norm_num
  refine ⟨h1, h2, hm, hp, heqm, heqp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [chartU1JacLinear_hasEigenvalue_iff]; left; norm_num
  · rw [chartU1JacLinear_hasEigenvalue_iff]; right; norm_num
  · rw [chartU1JacLinear_hasEigenvalue_iff]; left; norm_num
  · rw [chartU1JacLinear_hasEigenvalue_iff]; right; norm_num
  · rw [chartU1JacLinear_one_one]; norm_num
  · rw [chartU1JacLinear_one_one]; norm_num

/-- Witness at `m = 1, ε₀ = 1, S = 1, V = 1` that the eigenvalues of `blowupV2Lambda1JacLinear`
at `E* = (0, -1)` are distinct (`-1/2 ≠ -1`). -/
theorem section_4_4_1_Estar_distinct_eigs_witness :
    Module.End.HasEigenvalue (blowupV2Lambda1JacLinear 1 1 1 1 (-1)).toLin' (-1 / 2) ∧
      Module.End.HasEigenvalue (blowupV2Lambda1JacLinear 1 1 1 1 (-1)).toLin' (-1) ∧
      (-1 / 2 : ℝ) ≠ -1 := by
  have he := blowupV2Lambda1JacLinear_at_Estar_eigs (m := 1) (ε₀ := 1) (S := 1) (V := 1)
    one_pos one_pos one_pos one_ne_zero
  dsimp only at he
  have hxbar : (-(1 * 1 * 1 ^ 2 / 1) : ℝ) = -1 := by norm_num
  have heig1 : (-(1 * 1 * 1 ^ 2 / (2 * 1)) : ℝ) = -1 / 2 := by norm_num
  rw [hxbar, heig1] at he
  exact ⟨he.1, he.2.1, by norm_num⟩

/-- Nonlinear-spring `Ū₁` chart discrepancy witness at `(m, c, k, b, g, ε₀, S, V) =
(1, 1, 1, -2, 1, 1, 1, 1)`: time rescaling `dτ/ds = λ⁻²` fails to yield `chartU1FieldNonlinear`
(`-4 ≠ -8` at `(2, 4)`), `-(-b)/m - 2x^2` never vanishes on `{λ = 0}`, the 0-indexed `(1, 1)`
entry (`(2, 2)` matrix entry) at `(0, ±1)` is `∓4` (not `∓1`), and the 0-indexed `(1, 0)` entry
(`(2, 1)` matrix entry) at `(0, -1)` is `-5` (not `-7`). -/
theorem section_5_1_chartU1_nonlinear_discrepancy_witness :
    (∀ τ : ℝ → ℝ, τ 0 = 0 → HasDerivAt τ 4 0 →
      ¬ HasDerivAt (fun t ↦ (((fun s : ℝ ↦ 1 / 2 + s) (τ t))⁻¹,
          ((fun s : ℝ ↦ 1 - (1 / 4 : ℝ) * s) (τ t)) / ((fun s : ℝ ↦ 1 / 2 + s) (τ t)) ^ 2))
        (chartU1FieldNonlinear 1 1 1 (-2) 1 1 1 1 (2, 4)) 0) ∧
      (∀ x : ℝ, (-(1 : ℝ)⁻¹ * ((-(-2 : ℝ))) - 2 * x ^ 2) ≠ 0) ∧
      chartU1JacNonlinear 1 1 (-2) 1 (-1) 1 0 = -5 ∧
      chartU1JacNonlinear 1 1 (-2) 1 (-1) 1 0 ≠ -7 ∧
      chartU1JacNonlinear 1 1 (-2) 1 (-1) 1 1 = 4 ∧
      chartU1JacNonlinear 1 1 (-2) 1 (-1) 1 1 ≠ 1 ∧
      chartU1JacNonlinear 1 1 (-2) 1 1 1 1 = -4 ∧
      chartU1JacNonlinear 1 1 (-2) 1 1 1 1 ≠ -1 := by
  refine ⟨?_, fun x ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ0 hτd hcomp
    have hφ : HasDerivAt (fun s : ℝ ↦ 1 / 2 + s) 1 (τ 0) :=
      (hasDerivAt_id (τ 0)).const_add (1 / 2 : ℝ)
    have hinv : HasDerivAt (fun t ↦ ((fun s : ℝ ↦ 1 / 2 + s) (τ t))⁻¹)
        (-(1 * 4) / (1 / 2 : ℝ) ^ 2) 0 := by
      have hc := hφ.comp 0 hτd
      have hne : (1 / 2 : ℝ) + τ 0 ≠ 0 := by rw [hτ0]; norm_num
      refine (hc.inv hne).congr_deriv ?_
      dsimp only [Function.comp_def]
      rw [hτ0]; norm_num
    have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt 0 hcomp)
    have heq := hinv.unique h1
    rw [chartU1FieldNonlinear_def] at heq
    norm_num at heq
  · nlinarith [sq_nonneg x]
  · rw [chartU1JacNonlinear_one_zero]; norm_num
  · rw [chartU1JacNonlinear_one_zero]; norm_num
  · rw [chartU1JacNonlinear_one_one]; norm_num
  · rw [chartU1JacNonlinear_one_one]; norm_num
  · rw [chartU1JacNonlinear_one_one]; norm_num
  · rw [chartU1JacNonlinear_one_one]; norm_num

/-! ### 4. Joint intended-domain non-vacuity witnesses for all headline theorems -/

/-- Joint intended-domain non-vacuity for the linear-spring (`b = 0`) touchdown headline theorems
`theorem_2_1_i` and `theorem_2_1_i_of_pullInVoltage_lt` at `m = c = k = g = ε₀ = S = V = 1`. -/
theorem joint_nonvacuity_linear_touchdown :
    ∃ x₁ x₂ : ℝ → ℝ,
      IsTouchdownSolution 1 1 1 0 1 1 1 1 x₁ ∧
      IsTouchdownSolution 1 1 1 0 1 1 1 1 x₂ := by
  have hK : 0 < linearPullInConst 1 1 1 1 1 1 := by rw [linearPullInConst_def]; norm_num
  have hV : pullInVoltage 1 1 1 1 < 1 :=
    (linearPullInConst_pos_iff one_pos one_pos one_pos one_pos one_pos one_pos).mp hK
  obtain ⟨x₁, _, _, _, _, _, _, _, _, htd₁, _, _⟩ :=
    theorem_2_1_i one_pos one_pos one_pos one_pos one_pos one_pos one_pos hK
  obtain ⟨x₂, _, _, _, _, _, _, _, _, htd₂, _, _⟩ :=
    theorem_2_1_i_of_pullInVoltage_lt one_pos one_pos one_pos one_pos one_pos one_pos hV
  exact ⟨x₁, x₂, htd₁, htd₂⟩

/-- Joint intended-domain non-vacuity for the linear-spring (`b = 0`) global convergence theorems
`theorem_2_1_ii_repaired`, `theorem_2_1_iii_repaired`, and `theorem_2_1_iii_subdynamic`
(the latter at small damping `c = 1/10`). -/
theorem joint_nonvacuity_linear_global :
    (∃ x : ℝ → ℝ, IsGlobalMemsSolution 1 2 1 0 1 (8 / 27) 1 1 x) ∧
      (∃ x : ℝ → ℝ, IsGlobalMemsSolution 1 2 1 0 1 (7 / 25) 1 1 x) ∧
      (∃ x : ℝ → ℝ, IsGlobalMemsSolution 1 (1 / 10) 1 0 1 (1 / 8) 1 1 x) := by
  have hK0 : linearPullInConst 1 1 1 (8 / 27) 1 1 = 0 := by rw [linearPullInConst_def]; norm_num
  have hKneg : linearPullInConst 1 1 1 (7 / 25) 1 1 < 0 := by rw [linearPullInConst_def]; norm_num
  obtain ⟨⟨x₁, hx₁⟩, _⟩ := theorem_2_1_ii_repaired one_pos two_pos one_pos one_pos
    (by norm_num) one_pos one_pos hK0 (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, ⟨x₂, hx₂⟩, _⟩ := theorem_2_1_iii_repaired one_pos two_pos
    one_pos one_pos (by norm_num) one_pos one_pos hKneg (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨x₃, hx₃⟩, _⟩ :=
    theorem_2_1_iii_subdynamic (m := 1) (c := 1 / 10) (k := 1) (g := 1) (ε₀ := 1 / 8)
      (S := 1) (V := 1) one_pos (by norm_num) one_pos one_pos (by norm_num) one_pos one_pos
      (by norm_num)
  exact ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, ⟨x₃, hx₃⟩⟩

/-- Joint intended-domain non-vacuity for the nonlinear-spring (`b ≠ 0`) touchdown headline
theorems `theorem_2_2_i_hard`, `theorem_2_2_i_soft`, `theorem_2_2_i`, and
`theorem_touchdown_unified` at positive physical parameters (`b = 4`, `b = -1`, `b = 0`). -/
theorem joint_nonvacuity_nonlinear_touchdown :
    (∃ x : ℝ → ℝ, IsTouchdownSolution 1 1 1 4 1 1 1 1 x) ∧
      (∃ x : ℝ → ℝ, IsTouchdownSolution 1 1 1 (-1) 1 1 1 1 x) ∧
      (∃ x : ℝ → ℝ, IsTouchdownSolution 1 1 1 0 1 1 1 1 x) := by
  have hb4 : (0 : ℝ) < 4 := by norm_num
  have hcrit4 : hardCriticalPhi 4 1 1 = 1 / 2 := by
    refine (hardCriticalPhi_eq_of_mem_Ioo hb4 one_pos one_pos ⟨by norm_num, by norm_num⟩ ?_).symm
    rw [pullbackPolyG_def]; norm_num
  have hF4 : 0 < pullbackPolyF 4 1 1 1 1 1 (hardCriticalPhi 4 1 1) := by
    rw [hcrit4, pullbackPolyF_def]; norm_num
  have hF4_ite : 0 < if (0 : ℝ) < 4 then pullbackPolyF 4 1 1 1 1 1 (hardCriticalPhi 4 1 1)
      else pullbackPolyF 4 1 1 1 1 1 (softCriticalPhi (-4) 1 1) := by
    simpa only [hb4, ite_true] using hF4
  have hφ_soft : softCriticalPhi 1 1 1 = (6 - Real.sqrt 6) / 5 := by
    simpa only [one_mul, one_pow, mul_one] using
      softCriticalPhi_eq_of_k_eq (β := 1) (k := 1) (g := 1) one_pos one_pos (by norm_num)
  have hF_soft : 0 < pullbackPolyF (-1) 1 1 1 1 1 (softCriticalPhi 1 1 1) := by
    have hdiff : pullbackPolyF (-1) 1 1 1 1 1 (softCriticalPhi 1 1 1) =
        pullbackPolyF (-1) 1 1 ((-2808 + 1488 * Real.sqrt 6) / 3125) 1 1 (softCriticalPhi 1 1 1) +
          (1 - (-2808 + 1488 * Real.sqrt 6) / 3125) / 2 := by
      rw [pullbackPolyF_def, pullbackPolyF_def]; ring
    linarith [soft_crit_eps_value.2.1, soft_crit_eps_value.2.2]
  have hF_soft_ite : 0 < if (0 : ℝ) < -1 then
      pullbackPolyF (-1) 1 1 1 1 1 (hardCriticalPhi (-1) 1 1)
      else pullbackPolyF (-1) 1 1 1 1 1 (softCriticalPhi (-(-1)) 1 1) := by
    have hn : ¬ (0 : ℝ) < -1 := by norm_num
    simpa only [hn, ite_false, neg_neg] using hF_soft
  have hF0 : 0 < pullbackPolyF 0 1 1 1 1 1 (criticalPhi 0 1 1) := by
    rw [criticalPhi_zero, pullbackPolyF_def]; norm_num
  obtain ⟨xh, _, _, _, _, _, _, _, _, htdh, _, _⟩ :=
    theorem_2_2_i_hard one_pos one_pos hb4 one_pos one_pos one_pos one_pos one_pos hF4
  obtain ⟨xs, _, _, _, _, _, _, _, _, htds, _, _⟩ :=
    theorem_2_2_i_soft one_pos one_pos one_pos one_pos one_pos one_pos one_pos one_pos hF_soft
  obtain ⟨_, _, _, _, xh', _, _, _, _, _, _, _, _, _, _, _⟩ :=
    theorem_2_2_i one_pos one_pos hb4.ne' one_pos one_pos one_pos one_pos one_pos hF4_ite
  obtain ⟨_, _, _, _, xs', _, _, _, _, _, _, _, _, _, _, _⟩ :=
    theorem_2_2_i one_pos one_pos (by norm_num : (-1 : ℝ) ≠ 0) one_pos one_pos one_pos
      one_pos one_pos hF_soft_ite
  obtain ⟨xu, _, _, _, _, _, _, _, _, htdu, _, _⟩ :=
    theorem_touchdown_unified one_pos one_pos one_pos one_pos one_pos one_pos one_pos hF0
  exact ⟨⟨xh, htdh⟩, ⟨xs, htds⟩, ⟨xu, htdu⟩⟩

/-- Joint intended-domain non-vacuity for the nonlinear-spring (`b ≠ 0`) global convergence headline
theorems `theorem_2_2_ii_repaired`, `theorem_2_2_iii_repaired`, and `theorem_2_2_iii_subdynamic`
across both hard (`b = 4 > 0`) and soft (`b = -1 < 0`) springs. -/
theorem joint_nonvacuity_nonlinear_global :
    (∃ x : ℝ → ℝ, IsGlobalMemsSolution 1 4 1 4 1 (1 / 2) 1 1 x) ∧
      (∃ x : ℝ → ℝ, IsGlobalMemsSolution 1 2 1 (-1) 1
        ((-2808 + 1488 * Real.sqrt 6) / 3125) 1 1 x) ∧
      (∃ x : ℝ → ℝ, IsGlobalMemsSolution 1 4 1 4 1 (12 / 25) 1 1 x) ∧
      (∃ x : ℝ → ℝ, IsGlobalMemsSolution 1 2 1 (-1) 1 (6 / 25) 1 1 x) ∧
      (∃ x : ℝ → ℝ, IsGlobalMemsSolution 1 (1 / 10) 1 4 1 (1 / 4) 1 1 x) ∧
      (∃ x : ℝ → ℝ, IsGlobalMemsSolution 1 (1 / 10) 1 (-1) 1 (1 / 20) 1 1 x) := by
  have hb4 : (0 : ℝ) < 4 := by norm_num
  have hbn : (-1 : ℝ) < 0 := by norm_num
  have hcrit4 : criticalPhi 4 1 1 = 1 / 2 := by
    rw [criticalPhi_pos hb4]
    exact (hardCriticalPhi_eq_of_mem_Ioo hb4 one_pos one_pos ⟨by norm_num, by norm_num⟩
      (by rw [pullbackPolyG_def]; norm_num)).symm
  have hF4_0 : pullbackPolyF 4 1 1 (1 / 2) 1 1 (criticalPhi 4 1 1) = 0 := by
    rw [hcrit4, pullbackPolyF_def]; norm_num
  have hF4_neg : pullbackPolyF 4 1 1 (12 / 25) 1 1 (criticalPhi 4 1 1) < 0 := by
    rw [hcrit4, pullbackPolyF_def]; norm_num
  have hdamp4 : 4 * (1 : ℝ) * (1 + 3 * max 0 (4 : ℝ) * (1 - criticalPhi 4 1 1) ^ 2) ≤ 4 ^ 2 := by
    rw [hcrit4, max_eq_right hb4.le]; norm_num
  let εcrit : ℝ := (-2808 + 1488 * Real.sqrt 6) / 3125
  obtain ⟨hε_lo, hε_hi, hFsoft0⟩ := soft_crit_eps_value
  have hFsoft0' : pullbackPolyF (-1) 1 1 εcrit 1 1 (criticalPhi (-1) 1 1) = 0 := by
    simpa only [criticalPhi_neg hbn, neg_neg] using hFsoft0
  have hFsoft_neg : pullbackPolyF (-1) 1 1 (6 / 25) 1 1 (criticalPhi (-1) 1 1) < 0 := by
    rw [criticalPhi_neg hbn, neg_neg]
    have hdiff : pullbackPolyF (-1) 1 1 (6 / 25) 1 1 (softCriticalPhi 1 1 1) =
        pullbackPolyF (-1) 1 1 εcrit 1 1 (softCriticalPhi 1 1 1) - (εcrit - 6 / 25) / 2 := by
      rw [pullbackPolyF_def, pullbackPolyF_def]; ring
    dsimp only [εcrit] at hdiff; linarith
  have hdamp_soft :
      4 * (1 : ℝ) * (1 + 3 * max 0 (-1 : ℝ) * (1 - criticalPhi (-1) 1 1) ^ 2) ≤ 2 ^ 2 := by
    rw [max_eq_left hbn.le]; norm_num
  have hbar4 : memsEnergy 1 1 4 1 (1 / 4) 1 1 0 0 <
      memsPotential 1 4 1 (1 / 4) 1 1 (1 - criticalPhi 4 1 1) := by
    rw [hcrit4, memsEnergy_zero_zero, memsPotential_def]; norm_num
  have hφ_soft : softCriticalPhi 1 1 1 = (6 - Real.sqrt 6) / 5 := by
    simpa only [one_mul, one_pow, mul_one] using
      softCriticalPhi_eq_of_k_eq (β := 1) (k := 1) (g := 1) one_pos one_pos (by norm_num)
  have hbar_soft : memsEnergy 1 1 (-1) 1 (1 / 20) 1 1 0 0 <
      memsPotential 1 (-1) 1 (1 / 20) 1 1 (1 - criticalPhi (-1) 1 1) := by
    rw [criticalPhi_neg hbn, neg_neg, hφ_soft, memsEnergy_zero_zero, memsPotential_def]
    obtain ⟨hs_lo, hs_hi⟩ := sqrt_six_bounds
    set x : ℝ := 1 - (6 - Real.sqrt 6) / 5
    have hx_lo : 7 / 25 < x := by dsimp [x]; linarith
    have hx_hi : x < 1 / 3 := by dsimp [x]; linarith
    have hsq : (49 / 1250 : ℝ) < 1 / 2 * 1 * x ^ 2 := by nlinarith
    have hquar : (1 / 4 : ℝ) * (-1) * x ^ 4 > -(1 / 324) := by
      have hx2 : x ^ 2 < 1 / 9 := by nlinarith
      nlinarith [sq_nonneg x]
    have hele : 1 / 2 * (1 / 20 : ℝ) * 1 * 1 ^ 2 / (1 - x) < 3 / 80 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  obtain ⟨_, _, _, _, ⟨x₁, hx₁⟩, _⟩ := theorem_2_2_ii_repaired one_pos (by norm_num) hb4.ne' one_pos
    one_pos (by norm_num) one_pos one_pos hF4_0 hdamp4
  obtain ⟨_, _, _, _, ⟨x₂, hx₂⟩, _⟩ := theorem_2_2_ii_repaired one_pos two_pos hbn.ne one_pos
    one_pos (by dsimp only [εcrit]; linarith) one_pos one_pos hFsoft0' hdamp_soft
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨x₃, hx₃⟩, _⟩ := theorem_2_2_iii_repaired one_pos
    (by norm_num) hb4.ne' one_pos one_pos (by norm_num) one_pos one_pos hF4_neg hdamp4
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨x₄, hx₄⟩, _⟩ := theorem_2_2_iii_repaired one_pos
    two_pos hbn.ne one_pos one_pos (by norm_num) one_pos one_pos hFsoft_neg hdamp_soft
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨x₅, hx₅⟩, _⟩ :=
    theorem_2_2_iii_subdynamic (m := 1) (c := 1 / 10) (k := 1) (b := 4) (g := 1)
      (ε₀ := 1 / 4) (S := 1) (V := 1) one_pos (by norm_num) hb4.ne' one_pos one_pos
      (by norm_num) one_pos one_pos hbar4
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨x₆, hx₆⟩, _⟩ :=
    theorem_2_2_iii_subdynamic (m := 1) (c := 1 / 10) (k := 1) (b := -1) (g := 1)
      (ε₀ := 1 / 20) (S := 1) (V := 1) one_pos (by norm_num) hbn.ne one_pos one_pos
      (by norm_num) one_pos one_pos hbar_soft
  exact ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, ⟨x₃, hx₃⟩, ⟨x₄, hx₄⟩, ⟨x₅, hx₅⟩, ⟨x₆, hx₆⟩⟩

/-- Joint intended-domain non-vacuity for `theorem_2_2_iii_subdynamic_barrier` at positive
physical parameters `(m, c, k, b, g, ε₀, S, V) = (1, 1/10, 1, 4, 1, 100/243, 1, 1)` with
`φ₁ = 1/3`, where `memsPotential(x*) < memsEnergy(0, 0) < memsPotential(g - φ₁)`. -/
theorem joint_nonvacuity_nonlinear_subdynamic_barrier :
    memsPotential 1 4 1 (100 / 243) 1 1 (1 - criticalPhi 4 1 1) <
        memsEnergy 1 1 4 1 (100 / 243) 1 1 0 0 ∧
      memsEnergy 1 1 4 1 (100 / 243) 1 1 0 0 <
        memsPotential 1 4 1 (100 / 243) 1 1 (1 - 1 / 3) ∧
      ∃ x : ℝ → ℝ, IsGlobalMemsSolution 1 (1 / 10) 1 4 1 (100 / 243) 1 1 x := by
  have hb4 : (0 : ℝ) < 4 := by norm_num
  have hcrit4 : criticalPhi 4 1 1 = 1 / 2 := by
    rw [criticalPhi_pos hb4]
    exact (hardCriticalPhi_eq_of_mem_Ioo hb4 one_pos one_pos ⟨by norm_num, by norm_num⟩
      (by rw [pullbackPolyG_def]; norm_num)).symm
  have hF_crit : pullbackPolyF 4 1 1 (100 / 243) 1 1 (criticalPhi 4 1 1) < 0 := by
    rw [hcrit4, pullbackPolyF_def]; norm_num
  have hφ₁ : (1 / 3 : ℝ) ∈ Ioo 0 (criticalPhi 4 1 1) := by
    rw [hcrit4]; exact ⟨by norm_num, by norm_num⟩
  have hF₁ : pullbackPolyF 4 1 1 (100 / 243) 1 1 (1 / 3) = 0 := by
    rw [pullbackPolyF_def]; norm_num
  have hbelow : memsPotential 1 4 1 (100 / 243) 1 1 (1 - criticalPhi 4 1 1) <
      memsEnergy 1 1 4 1 (100 / 243) 1 1 0 0 := by
    rw [hcrit4, memsEnergy_zero_zero, memsPotential_def]; norm_num
  have hbar : memsEnergy 1 1 4 1 (100 / 243) 1 1 0 0 <
      memsPotential 1 4 1 (100 / 243) 1 1 (1 - 1 / 3) := by
    rw [memsEnergy_zero_zero, memsPotential_def]; norm_num
  obtain ⟨_, _, _, _, _, _, _, ⟨x, hx⟩, _⟩ :=
    theorem_2_2_iii_subdynamic_barrier (m := 1) (c := 1 / 10) (k := 1) (b := 4) (g := 1)
      (ε₀ := 100 / 243) (S := 1) (V := 1) (φ₁ := 1 / 3)
      one_pos (by norm_num) hb4.ne' one_pos one_pos (by norm_num) one_pos one_pos
      hF_crit hφ₁ hF₁ hbar
  exact ⟨hbelow, hbar, x, hx⟩

end

end Papers.arxiv_2606_06796
