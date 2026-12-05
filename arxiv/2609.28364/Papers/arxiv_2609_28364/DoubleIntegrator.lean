module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin So, Eric Yu, Chuchu Fan, "LEAP-CBF: A
   Safety Filter for Uncertain Systems with Least-Effort Adversarial Potentials",
   arXiv:2609.28364 (v1), https://arxiv.org/abs/2609.28364. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28364.DisturbedSafety

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 2D Double-Integrator Instantiation, Exact LEAP Value, and Switching Non-Invariance

Formalizes the 2D double-integrator analytical model from Section I (Figure 3, line 246) and
Section IV (Figures 4–5, lines 337–433) of *LEAP-CBF: A Safety Filter for Uncertain Systems with
Least-Effort Adversarial Potentials* (`arXiv:2609.28364v1`).
-/

public section

namespace Papers.arxiv_2609_28364

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ENNReal Matrix

/-! ## 1. 2D Double-Integrator System on `EuclideanSpace ℝ (Fin 2)` -/

/-- 2D double-integrator dynamics $\dot{p} = v$, $\dot{v} = u + d$ on
`EuclideanSpace ℝ (Fin 2)` (Section I Fig. 3, line 246). -/
def dbintDynamics (_x : EuclideanSpace ℝ (Fin 2)) (u d : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[_x 1, u + d]

theorem dbintDynamics_def (_x : EuclideanSpace ℝ (Fin 2)) (u d : ℝ) :
    dbintDynamics _x u d = !₂[_x 1, u + d] := by rfl

@[simp, grind =]
theorem dbintDynamics_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (u d : ℝ) :
    dbintDynamics x u d 0 = x 1 := by simp [dbintDynamics]

@[simp, grind =]
theorem dbintDynamics_apply_one (x : EuclideanSpace ℝ (Fin 2)) (u d : ℝ) :
    dbintDynamics x u d 1 = u + d := by simp [dbintDynamics]

/-- Constant stabilizing fallback policy $\pi_{\mathrm{fb}}(x) = 1$. -/
def dbintFallback (_x : EuclideanSpace ℝ (Fin 2)) : ℝ := 1

theorem dbintFallback_def (_x : EuclideanSpace ℝ (Fin 2)) : dbintFallback _x = 1 := by rfl

@[simp, grind =]
theorem dbintFallback_apply (x : EuclideanSpace ℝ (Fin 2)) : dbintFallback x = 1 := by
  simp [dbintFallback]

/-- Absolute disturbance effort rate $\ell(d) = |d|$ on $\mathcal{D} = \mathbb{R}$. -/
def dbintCost (d : ℝ) : ℝ := |d|

theorem dbintCost_def (d : ℝ) : dbintCost d = |d| := by rfl

@[simp, grind =]
theorem dbintCost_apply (d : ℝ) : dbintCost d = |d| := by simp [dbintCost]

/-- Failure set $\mathcal{F} = \{x \in \mathbb{R}^2 : x_0 \leq 0\}$ ($p \leq 0$, line 246). -/
def dbintFailureSet : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≤ 0}

theorem dbintFailureSet_def : dbintFailureSet = {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0} := by rfl

@[simp, grind =]
theorem mem_dbintFailureSet_iff {x : EuclideanSpace ℝ (Fin 2)} : x ∈ dbintFailureSet ↔ x 0 ≤ 0 :=
  Iff.rfl

/-! ## 2. Exact Closed-Form Continuous-Time LEAP Value (Eq. 5) -/

private theorem vec2_eq_smul_single (a b : ℝ) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) =
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private theorem hasDerivAt_vec2 {p v : ℝ → ℝ} {p' v' t : ℝ}
    (hp : HasDerivAt p p' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ (!₂[p s, v s] : EuclideanSpace ℝ (Fin 2))) (!₂[p', v']) t := by
  have hfun : (fun s ↦ (!₂[p s, v s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ p s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        v s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext fun s ↦ vec2_eq_smul_single (p s) (v s)
  rw [hfun, vec2_eq_smul_single]
  exact (hp.smul_const _).add (hv.smul_const _)

private theorem hasDerivWithinAt_coord {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v s t) (i : Fin 2) :
    HasDerivWithinAt (fun τ ↦ x τ i) (v i) s t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hx

private theorem continuousOn_coord {x : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hx : ContinuousOn x s) (i : Fin 2) : ContinuousOn (fun τ ↦ x τ i) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx

private theorem integral_linear_const (a c T : ℝ) :
    (∫ t in (0 : ℝ)..T, (a + t - c)) = a * T + T ^ 2 / 2 - c * T := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ a + t - c) volume 0 T :=
    ((continuous_const.add continuous_id).sub continuous_const).intervalIntegrable 0 T
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ a * s + s ^ 2 / 2 - c * s) (a + t - c) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a t := by simpa using (hasDerivAt_id' t).const_mul a
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id' t).const_mul c
    exact (h1.add h2).sub h3
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]; ring

/-- Along any feasible failure trajectory of `dbintDynamics` under `dbintFallback` from
$x_0$ with $x_{0,0} > 0$, the cumulative absolute disturbance effort is at least
$x_{0,1} + \sqrt{2 x_{0,0}}$. -/
theorem dbint_effort_ge_of_feasible
    {x₀ : EuclideanSpace ℝ (Fin 2)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {d : ℝ → ℝ}
    (hx₀_pos : 0 < x₀ 0)
    (hfeas : IsFeasibleFailureTrajectory dbintDynamics univ univ
      dbintFailureSet dbintFallback dbintCost x₀ T x d) :
    x₀ 1 + Real.sqrt (2 * x₀ 0) ≤ ∫ t in (0 : ℝ)..T, dbintCost (d t) := by
  rcases isFeasibleFailureTrajectory_iff.mp hfeas with ⟨hx₀, htraj, _, hd_int, hxT⟩
  have hT : 0 ≤ T := htraj.nonneg
  have hT_pos : 0 < T := lt_of_le_of_ne hT fun h0 ↦ by
    have hxT_le : x T 0 ≤ 0 := hxT; rw [← h0, hx₀] at hxT_le; linarith
  let vExt : ℝ → ℝ := fun t ↦ x (max 0 (min t T)) 1
  have hvExt_cont : Continuous vExt :=
    (continuousOn_coord htraj.continuousOn 1).comp_continuous
      (continuous_const.max (continuous_id.min continuous_const))
      fun t ↦ ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  let g : ℕ → ℝ → ℝ := fun n t ↦ ((n : ℝ) + 1) * (vExt (t + ((n : ℝ) + 1)⁻¹) - vExt t) - 1
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Ioc 0 T)) := fun n ↦
    ((continuous_const.mul ((hvExt_cont.comp (continuous_id.add continuous_const)).sub
      hvExt_cont)).sub continuous_const).aestronglyMeasurable
  have hg_lim : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), Tendsto (fun n ↦ g n t) atTop (𝓝 (d t)) := by
    have hne : ∀ᵐ t ∂volume, t ≠ T := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht hneT
    have ht_Ioo : t ∈ Ioo 0 T := ⟨ht.1, lt_of_le_of_ne ht.2 hneT⟩
    have hvExt_ev : vExt =ᶠ[𝓝 t] fun s ↦ x s 1 := by
      filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
      simp [vExt, min_eq_left hs.2.le, max_eq_right hs.1.le]
    have hvExt_t : vExt t = x t 1 := by
      simp [vExt, min_eq_left ht_Ioo.2.le, max_eq_right ht_Ioo.1.le]
    have hderiv_ext : HasDerivWithinAt vExt (1 + d t) (Ici t) t := by
      have h1 := hasDerivWithinAt_coord (htraj.hasDerivWithinAt_Ici ⟨ht_Ioo.1.le, ht_Ioo.2⟩) 1
      simpa [dbintDynamics, dbintFallback] using
        h1.congr_of_eventuallyEq (hvExt_ev.filter_mono nhdsWithin_le_nhds) hvExt_t
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv_ext).mono_left
      (nhdsWithin_mono t (fun s (hs : s ∈ Ioi t) ↦ ⟨hs.le, ne_of_gt hs⟩))
    have hseq_gt : Tendsto (fun n : ℕ ↦ t + ((n : ℝ) + 1)⁻¹) atTop (𝓝[Ioi t] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ lt_add_of_pos_right t (inv_pos.mpr (by positivity))⟩
      have hzero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using tendsto_const_nhds.add hzero
    have hq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (vExt (t + ((n : ℝ) + 1)⁻¹) - vExt t))
        atTop (𝓝 (1 + d t)) :=
      (hslope.comp hseq_gt).congr fun n ↦ by
        simp [slope_def_field, add_sub_cancel_left, div_inv_eq_mul, mul_comm]
    simpa [g] using hq.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hd_raw_int : IntervalIntegrable d volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hd_int).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop hg_meas hg_lim)
      (Eventually.of_forall fun t ↦ by simp [dbintCost])
  set A : ℝ := ∫ s in (0 : ℝ)..T, dbintCost (d s)
  have hv_ge : ∀ t ∈ Icc 0 T, x₀ 1 + t - A ≤ x t 1 := by
    intro t ht
    have hv_cont : ContinuousOn (fun s ↦ x s 1) (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      exact (continuousOn_coord htraj.continuousOn 1).mono (Icc_subset_Icc_right ht.2)
    have hv_deriv : ∀ s ∈ Ioo (min (0 : ℝ) t) (max (0 : ℝ) t),
        HasDerivWithinAt (fun τ ↦ x τ 1) (1 + d s) (Ioi s) s := by
      rw [min_eq_left ht.1, max_eq_right ht.1]; intro s hs
      have h1 := hasDerivWithinAt_coord
        (htraj.hasDerivWithinAt_Ici ⟨hs.1.le, hs.2.trans_le ht.2⟩) 1
      simpa [dbintDynamics, dbintFallback] using h1.mono Ioi_subset_Ici_self
    have hd_sub : IntervalIntegrable d volume 0 t := hd_raw_int.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
    have hftc := integral_eq_sub_of_hasDeriv_right hv_cont hv_deriv
      (intervalIntegrable_const.add hd_sub)
    rw [intervalIntegral.integral_add intervalIntegrable_const hd_sub,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, hx₀] at hftc
    have h1 := neg_le_abs (∫ s in (0 : ℝ)..t, d s)
    have h2 : |∫ s in (0 : ℝ)..t, d s| ≤ ∫ s in (0 : ℝ)..t, |d s| :=
      intervalIntegral.abs_integral_le_integral_abs ht.1
    have h3 : (∫ s in (0 : ℝ)..t, |d s|) ≤ A :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hd_int
    linarith
  have hp_cont : ContinuousOn (fun s ↦ x s 0) (uIcc 0 T) := by
    rw [uIcc_of_le hT]; exact continuousOn_coord htraj.continuousOn 0
  have hp_deriv : ∀ s ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T),
      HasDerivWithinAt (fun τ ↦ x τ 0) (x s 1) (Ioi s) s := by
    rw [min_eq_left hT, max_eq_right hT]; intro s hs
    have h1 := hasDerivWithinAt_coord (htraj.hasDerivWithinAt_Ici ⟨hs.1.le, hs.2⟩) 0
    simpa [dbintDynamics] using h1.mono Ioi_subset_Ici_self
  have hv_int : IntervalIntegrable (fun s ↦ x s 1) volume 0 T :=
    ((continuousOn_coord htraj.continuousOn 1).mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hp_ftc := integral_eq_sub_of_hasDeriv_right hp_cont hp_deriv hv_int
  rw [hx₀] at hp_ftc
  have hlin_int : IntervalIntegrable (fun s : ℝ ↦ x₀ 1 + s - A) volume 0 T :=
    ((continuous_const.add continuous_id).sub continuous_const).intervalIntegrable 0 T
  have hv_int_ge := intervalIntegral.integral_mono_on hT hlin_int hv_int hv_ge
  rw [integral_linear_const (x₀ 1) A T] at hv_int_ge
  have hxT_le : x T 0 ≤ 0 := hxT
  have hsq : 0 ≤ (T / Real.sqrt 2 - Real.sqrt (x₀ 0)) ^ 2 := sq_nonneg _
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_x₀_sq : Real.sqrt (x₀ 0) ^ 2 = x₀ 0 := Real.sq_sqrt hx₀_pos.le
  have hdiv_sq : (T / Real.sqrt 2) ^ 2 = T ^ 2 / 2 := by rw [div_pow, hsqrt2_sq]
  have hamgm : Real.sqrt (2 * x₀ 0) * T ≤ x₀ 0 + T ^ 2 / 2 := by
    have hexp : (T / Real.sqrt 2 - Real.sqrt (x₀ 0)) ^ 2 =
        (T / Real.sqrt 2) ^ 2 - 2 * (T / Real.sqrt 2) * Real.sqrt (x₀ 0) +
          Real.sqrt (x₀ 0) ^ 2 := by ring
    have hmul : 2 * (T / Real.sqrt 2) * Real.sqrt (x₀ 0) = Real.sqrt (2 * x₀ 0) * T := by
      calc 2 * (T / Real.sqrt 2) * Real.sqrt (x₀ 0)
          = (Real.sqrt 2 ^ 2 * (T / Real.sqrt 2)) * Real.sqrt (x₀ 0) := by rw [hsqrt2_sq]
        _ = (Real.sqrt 2 * Real.sqrt (x₀ 0)) * T := by field_simp [hsqrt2_ne]
        _ = Real.sqrt (2 * x₀ 0) * T := by rw [← Real.sqrt_mul (by norm_num) (x₀ 0)]
    linarith
  have hAT : (x₀ 1 + Real.sqrt (2 * x₀ 0)) * T ≤ A * T := by nlinarith
  exact le_of_mul_le_mul_right hAT hT_pos

/-- Nonnegative lower bound $\max(0, x_{0,1} + \sqrt{2 x_{0,0}}) \leq \int_0^T |d_t|\,dt$. -/
theorem dbint_effort_ge_max_of_feasible
    {x₀ : EuclideanSpace ℝ (Fin 2)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {d : ℝ → ℝ}
    (hx₀_pos : 0 < x₀ 0)
    (hfeas : IsFeasibleFailureTrajectory dbintDynamics univ univ
      dbintFailureSet dbintFallback dbintCost x₀ T x d) :
    max 0 (x₀ 1 + Real.sqrt (2 * x₀ 0)) ≤ ∫ t in (0 : ℝ)..T, dbintCost (d t) :=
  max_le (intervalIntegral.integral_nonneg (isFeasibleFailureTrajectory_iff.mp hfeas).2.1.nonneg
    fun t _ ↦ abs_nonneg (d t)) (dbint_effort_ge_of_feasible hx₀_pos hfeas)

private theorem dbint_const_disturbance_traj (z₀ : EuclideanSpace ℝ (Fin 2)) (c T : ℝ) (hT : 0 ≤
    T) :
    IsDisturbedTrajectoryOn dbintDynamics univ T
      (fun t ↦ (!₂[z₀ 0 + z₀ 1 * t + (1 + c) * t ^ 2 / 2, z₀ 1 + (1 + c) * t] :
        EuclideanSpace ℝ (Fin 2)))
      (fun t ↦ dbintFallback (!₂[z₀ 0 + z₀ 1 * t + (1 + c) * t ^ 2 / 2, z₀ 1 + (1 + c) * t]))
      (fun _ ↦ c) := by
  refine isDisturbedTrajectoryOn_iff.mpr ⟨hT, ?_, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
  · have h0 : Continuous (fun t : ℝ ↦ z₀ 0 + z₀ 1 * t + (1 + c) * t ^ 2 / 2) :=
      (continuous_const.add (continuous_const.mul continuous_id)).add
        ((continuous_const.mul (continuous_id.pow 2)).div_const 2)
    have h1 : Continuous (fun t : ℝ ↦ z₀ 1 + (1 + c) * t) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have hvec : (fun t : ℝ ↦ (!₂[z₀ 0 + z₀ 1 * t + (1 + c) * t ^ 2 / 2, z₀ 1 + (1 + c) * t] :
        EuclideanSpace ℝ (Fin 2))) =
        fun t ↦ (z₀ 0 + z₀ 1 * t + (1 + c) * t ^ 2 / 2) • EuclideanSpace.single (0 : Fin 2) 1 +
          (z₀ 1 + (1 + c) * t) • EuclideanSpace.single (1 : Fin 2) 1 :=
      funext fun t ↦ vec2_eq_smul_single _ _
    rw [hvec]; exact ((h0.smul continuous_const).add (h1.smul continuous_const)).continuousOn
  · have hp : HasDerivAt (fun s : ℝ ↦ z₀ 0 + z₀ 1 * s + (1 + c) * s ^ 2 / 2)
        (z₀ 1 + (1 + c) * t) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ z₀ 0 + z₀ 1 * s) (z₀ 1) t := by
        simpa using ((hasDerivAt_id' t).const_mul (z₀ 1)).const_add (z₀ 0)
      have hb : HasDerivAt (fun s : ℝ ↦ (1 + c) * s ^ 2 / 2) ((1 + c) * t) t := by
        convert (((hasDerivAt_id' t).pow 2).const_mul (1 + c)).div_const 2 using 1; ring
      exact ha.add hb
    have hv : HasDerivAt (fun s : ℝ ↦ z₀ 1 + (1 + c) * s) (1 + c) t := by
      simpa using ((hasDerivAt_id' t).const_mul (1 + c)).const_add (z₀ 1)
    have hd := hasDerivAt_vec2 hp hv
    have heq : (!₂[z₀ 1 + (1 + c) * t, 1 + c] : EuclideanSpace ℝ (Fin 2)) =
        dbintDynamics (!₂[z₀ 0 + z₀ 1 * t + (1 + c) * t ^ 2 / 2, z₀ 1 + (1 + c) * t])
          (dbintFallback (!₂[z₀ 0 + z₀ 1 * t + (1 + c) * t ^ 2 / 2, z₀ 1 + (1 + c) * t])) c := by
      ext i; fin_cases i <;> simp
    rw [heq] at hd; exact hd.hasDerivWithinAt

private theorem dbint_pulse_leapValue_le {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀_pos : 0 < x₀ 0)
    (hpos : 0 < x₀ 1 + Real.sqrt (2 * x₀ 0)) {ε : ℝ} (hε : 0 < ε) :
    leapValueENNReal dbintDynamics univ univ dbintFailureSet dbintFallback dbintCost x₀ ≤
      ENNReal.ofReal (x₀ 1 + ε + Real.sqrt (2 * (x₀ 0 + |x₀ 1| * ε + ε ^ 2 / 2))) := by
  set B : ℝ := x₀ 0 + |x₀ 1| * ε + ε ^ 2 / 2
  have hB_pos : 0 < B := by
    have h1 : 0 ≤ |x₀ 1| * ε := mul_nonneg (abs_nonneg _) hε.le
    have h2 : 0 < ε ^ 2 / 2 := by positivity
    dsimp [B]; linarith
  set M : ℝ := x₀ 1 + ε + Real.sqrt (2 * B)
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ |x₀ 1| * ε := mul_nonneg (abs_nonneg _) hε.le
    have h2 : 0 < ε ^ 2 / 2 := by positivity
    have hsqrt_le : Real.sqrt (2 * x₀ 0) ≤ Real.sqrt (2 * B) :=
      Real.sqrt_le_sqrt (by dsimp [B]; linarith)
    dsimp [M]; linarith
  set c₁ : ℝ := -(M / ε)
  let x₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    !₂[x₀ 0 + x₀ 1 * t + (1 + c₁) * t ^ 2 / 2, x₀ 1 + (1 + c₁) * t]
  have hx₁_zero : x₁ 0 = x₀ := by ext i; fin_cases i <;> simp [x₁]
  have hx₁_traj : IsDisturbedTrajectoryOn dbintDynamics univ ε x₁
      (fun t ↦ dbintFallback (x₁ t)) (fun _ ↦ c₁) :=
    dbint_const_disturbance_traj x₀ c₁ ε hε.le
  have hc₁_cost : (∫ t in (0 : ℝ)..ε, dbintCost c₁) = M := by
    have habs : dbintCost c₁ = M / ε := by
      dsimp [dbintCost, c₁]; rw [abs_neg, abs_of_pos (div_pos hM_pos hε)]
    rw [intervalIntegral.integral_const, habs, smul_eq_mul, sub_zero]
    field_simp [hε.ne']
  have hv₁_eq : x₁ ε 1 = -Real.sqrt (2 * B) := by
    have hmul : c₁ * ε = -M := by dsimp [c₁]; field_simp [hε.ne']
    change x₀ 1 + (1 + c₁) * ε = -Real.sqrt (2 * B); dsimp [M] at hmul; linarith
  have hp₁_le : x₁ ε 0 ≤ B := by
    have hmul : c₁ * ε ^ 2 / 2 = -(M * ε / 2) := by dsimp [c₁]; field_simp [hε.ne']
    have hx₁_le_abs : x₀ 1 ≤ |x₀ 1| := le_abs_self (x₀ 1)
    have hMε_pos : 0 < M * ε / 2 := by positivity
    change x₀ 0 + x₀ 1 * ε + (1 + c₁) * ε ^ 2 / 2 ≤ x₀ 0 + |x₀ 1| * ε + ε ^ 2 / 2; nlinarith
  by_cases hp₁_nonpos : x₁ ε 0 ≤ 0
  · have hfeas : IsFeasibleFailureTrajectory dbintDynamics univ univ
        dbintFailureSet dbintFallback dbintCost x₀ ε x₁ (fun _ ↦ c₁) :=
      isFeasibleFailureTrajectory_iff.mpr
        ⟨hx₁_zero, hx₁_traj, fun _ _ ↦ mem_univ _, intervalIntegrable_const, hp₁_nonpos⟩
    have hle := leapValueENNReal_le_of_feasible hfeas; rwa [hc₁_cost] at hle
  · set τ : ℝ := Real.sqrt (2 * B)
    have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
    let x₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
      !₂[x₁ ε 0 + x₁ ε 1 * s + (1 + 0) * s ^ 2 / 2, x₁ ε 1 + (1 + 0) * s]
    have hx₂_zero : x₂ 0 = x₁ ε := by ext i; fin_cases i <;> simp [x₂]
    have hx₂_traj : IsDisturbedTrajectoryOn dbintDynamics univ τ x₂
        (fun t ↦ dbintFallback (x₂ t)) (fun _ ↦ 0) :=
      dbint_const_disturbance_traj (x₁ ε) 0 τ hτ_pos.le
    have hx_glue := hx₁_traj.glue hx₂_traj hx₂_zero
    have hu_eq : glueRight ε (fun t ↦ dbintFallback (x₁ t)) (fun t ↦ dbintFallback (x₂ t)) =
        fun t ↦ dbintFallback (glueForward ε x₁ x₂ t) := by
      ext t; by_cases ht : t < ε
      · rw [glueRight_of_lt _ _ ht]; rfl
      · rw [glueRight_of_ge _ _ (not_lt.mp ht)]; rfl
    rw [hu_eq] at hx_glue
    have hx_end_mem : glueForward ε x₁ x₂ (ε + τ) ∈ dbintFailureSet := by
      rw [mem_dbintFailureSet_iff, glueForward_of_gt x₁ x₂ (lt_add_of_pos_right ε hτ_pos),
        add_sub_cancel_left]
      change x₁ ε 0 + x₁ ε 1 * τ + (1 + 0) * τ ^ 2 / 2 ≤ 0
      rw [hv₁_eq]; have hτ_sq : τ ^ 2 = 2 * B := Real.sq_sqrt (by positivity); nlinarith
    have hint_glue := intervalIntegral_glueRight hε.le hτ_pos.le
      (hg₁ := (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ dbintCost c₁) volume 0 ε))
      (hg₂ := (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ dbintCost 0) volume 0 τ))
    have hcost_comp : (fun t ↦ dbintCost (glueRight ε (fun _ ↦ c₁) (fun _ ↦ 0) t)) =
        glueRight ε (fun _ ↦ dbintCost c₁) (fun _ ↦ dbintCost 0) := by
      ext t; by_cases ht : t < ε
      · rw [glueRight_of_lt _ _ ht, glueRight_of_lt _ _ ht]
      · rw [glueRight_of_ge _ _ (not_lt.mp ht), glueRight_of_ge _ _ (not_lt.mp ht)]
    have hfeas : IsFeasibleFailureTrajectory dbintDynamics univ univ
        dbintFailureSet dbintFallback dbintCost x₀ (ε + τ)
        (glueForward ε x₁ x₂) (glueRight ε (fun _ ↦ c₁) (fun _ ↦ 0)) :=
      isFeasibleFailureTrajectory_iff.mpr
        ⟨by rw [glueForward_of_le x₁ x₂ hε.le, hx₁_zero], hx_glue, fun _ _ ↦ mem_univ _,
          by rw [hcost_comp]; exact hint_glue.1, hx_end_mem⟩
    have hle := leapValueENNReal_le_of_feasible hfeas
    rw [hcost_comp, hint_glue.2, hc₁_cost] at hle; simpa [dbintCost] using hle

/-- **Exact closed-form LEAP value in `ℝ≥0∞`** for the 2D double integrator from Eq. (5):
$J_{\mathrm{ENNReal}}^{\pi_{\mathrm{fb}}}(x_0) = 0$ if $x_{0,0} \leq 0$, and
$\mathrm{ENNReal.ofReal}(\max(0, x_{0,1} + \sqrt{2 x_{0,0}}))$ if $x_{0,0} > 0$. -/
theorem dbint_leapValueENNReal_eq (x₀ : EuclideanSpace ℝ (Fin 2)) :
    leapValueENNReal dbintDynamics univ univ dbintFailureSet dbintFallback dbintCost x₀ =
      ENNReal.ofReal (if x₀ 0 ≤ 0 then 0 else max 0 (x₀ 1 + Real.sqrt (2 * x₀ 0))) := by
  by_cases hx₀ : x₀ 0 ≤ 0
  · rw [ite_eq_left hx₀, ENNReal.ofReal_zero]
    exact leapValueENNReal_eq_zero_of_mem_failureSet (mem_univ (0 : ℝ)) (mem_univ x₀) hx₀
  · have hx₀_pos : 0 < x₀ 0 := not_le.mp hx₀
    rw [ite_eq_right hx₀]
    refine le_antisymm ?_ ?_
    · by_cases hval : x₀ 1 + Real.sqrt (2 * x₀ 0) ≤ 0
      · rw [max_eq_left hval, ENNReal.ofReal_zero]
        have hv_neg : x₀ 1 < 0 := by
          have : 0 < Real.sqrt (2 * x₀ 0) := Real.sqrt_pos.mpr (by positivity); linarith
        set T : ℝ := -x₀ 1
        have hT_pos : 0 < T := neg_pos.mpr hv_neg
        let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
          !₂[x₀ 0 + x₀ 1 * t + (1 + 0) * t ^ 2 / 2, x₀ 1 + (1 + 0) * t]
        have hx_zero : x 0 = x₀ := by ext i; fin_cases i <;> simp [x]
        have hx_traj : IsDisturbedTrajectoryOn dbintDynamics univ T x
            (fun t ↦ dbintFallback (x t)) (fun _ ↦ 0) :=
          dbint_const_disturbance_traj x₀ 0 T hT_pos.le
        have hxT : x T ∈ dbintFailureSet := by
          rw [mem_dbintFailureSet_iff]; change x₀ 0 + x₀ 1 * T + (1 + 0) * T ^ 2 / 2 ≤ 0
          have hsq : Real.sqrt (2 * x₀ 0) ^ 2 = 2 * x₀ 0 := Real.sq_sqrt (by positivity)
          have h1 : Real.sqrt (2 * x₀ 0) ≤ -x₀ 1 := by linarith
          have h2 : 2 * x₀ 0 ≤ x₀ 1 ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * x₀ 0)]
          dsimp [T]; nlinarith
        have hfeas : IsFeasibleFailureTrajectory dbintDynamics univ univ
            dbintFailureSet dbintFallback dbintCost x₀ T x (fun _ ↦ 0) :=
          isFeasibleFailureTrajectory_iff.mpr
            ⟨hx_zero, hx_traj, fun _ _ ↦ mem_univ _, intervalIntegrable_const, hxT⟩
        simpa [dbintCost] using leapValueENNReal_le_of_feasible hfeas
      · have hval_pos : 0 < x₀ 1 + Real.sqrt (2 * x₀ 0) := not_le.mp hval
        rw [max_eq_right hval_pos.le]
        let eps : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
        have heps_lim : Tendsto eps atTop (𝓝 (0 : ℝ)) := by
          simpa [eps, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        let f_eps : ℕ → ℝ := fun n ↦
          x₀ 1 + eps n + Real.sqrt (2 * (x₀ 0 + |x₀ 1| * eps n + eps n ^ 2 / 2))
        have hf_lim : Tendsto f_eps atTop (𝓝 (x₀ 1 + Real.sqrt (2 * x₀ 0))) := by
          have h1 : Tendsto (fun n ↦ x₀ 1 + eps n) atTop (𝓝 (x₀ 1)) := by
            simpa using (tendsto_const_nhds (x := x₀ 1)).add heps_lim
          have h2 : Tendsto (fun n ↦ 2 * (x₀ 0 + |x₀ 1| * eps n + eps n ^ 2 / 2))
              atTop (𝓝 (2 * x₀ 0)) := by
            have ha := (tendsto_const_nhds (x := x₀ 0)).add
              (((tendsto_const_nhds (x := |x₀ 1|)).mul heps_lim).add
                ((heps_lim.pow 2).div_const 2))
            convert ha.const_mul (2 : ℝ) using 2 <;> ring
          simpa [f_eps] using h1.add h2.sqrt
        refine ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hf_lim) fun n ↦ ?_
        exact dbint_pulse_leapValue_le hx₀_pos hval_pos (inv_pos.mpr (by positivity))
    · rw [leapValueENNReal_def]
      refine le_iInf fun T ↦ le_iInf fun x ↦ le_iInf fun d ↦ le_iInf fun hfeas ↦ ?_
      exact ENNReal.ofReal_le_ofReal (dbint_effort_ge_max_of_feasible hx₀_pos hfeas)

/-- **Exact closed-form real-valued LEAP value** for the 2D double integrator from Eq. (5):
$J^{\pi_{\mathrm{fb}}}(x_0) = 0$ if $x_{0,0} \leq 0$, and
$\max(0, x_{0,1} + \sqrt{2 x_{0,0}})$ if $x_{0,0} > 0$. -/
theorem dbint_leapValue_eq (x₀ : EuclideanSpace ℝ (Fin 2)) :
    leapValue dbintDynamics univ univ dbintFailureSet dbintFallback dbintCost x₀ =
      if x₀ 0 ≤ 0 then 0 else max 0 (x₀ 1 + Real.sqrt (2 * x₀ 0)) := by
  rw [leapValue_def, dbint_leapValueENNReal_eq, ENNReal.toReal_ofReal]
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

/-! ## 3. Non-Forward-Invariance of $\mathcal{S}_D$ under $\pi_{\mathrm{sw}}$ (Line 401,
  Figs. 3 & 5) -/

private theorem dbint_pulse_admissible :
    (fun t : ℝ ↦ if t < (1 / 3 : ℝ) then (-2 : ℝ) else 0) ∈
      admissibleDisturbances univ dbintCost 1 := by
  let d : ℝ → ℝ := fun t ↦ if t < (1 / 3 : ℝ) then (-2 : ℝ) else 0
  have hcost_glue : (fun s ↦ dbintCost (d s)) =
      glueRight (1 / 3) (fun _ ↦ (2 : ℝ)) (fun _ ↦ 0) := by
    ext s; dsimp [d, dbintCost]; by_cases hs : s < (1 / 3 : ℝ)
    · rw [ite_eq_left hs, glueRight_of_lt _ _ hs]; norm_num
    · rw [ite_eq_right hs, glueRight_of_ge _ _ (not_lt.mp hs)]; norm_num
  have hfull : ∀ {t : ℝ}, 1 / 3 ≤ t →
      IntervalIntegrable (fun s ↦ dbintCost (d s)) volume 0 t ∧
        (∫ s in (0 : ℝ)..t, dbintCost (d s)) = 2 / 3 := by
    intro t ht
    have hsplit := intervalIntegral_glueRight (by norm_num : (0 : ℝ) ≤ 1 / 3) (sub_nonneg.mpr ht)
      (hg₁ := (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ ↦ (2 : ℝ)) volume 0 (1 / 3)))
      (hg₂ := (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 (t - 1 / 3)))
    rw [add_sub_cancel (1 / 3 : ℝ) t, ← hcost_glue] at hsplit
    refine ⟨hsplit.1, ?_⟩
    rw [hsplit.2, intervalIntegral.integral_const, intervalIntegral.integral_zero,
      smul_eq_mul, sub_zero, add_zero]
    norm_num
  refine mem_admissibleDisturbances_iff.mpr ⟨fun _ _ ↦ mem_univ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · by_cases hle : t ≤ 1 / 3
    · exact (hfull le_rfl).1.mono_set (by
        rw [uIcc_of_le ht, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right hle)
    · exact (hfull (not_le.mp hle).le).1
  · by_cases hle : t ≤ 1 / 3
    · rw [disturbanceBudget_apply]
      have h1 : (∫ s in (0 : ℝ)..t, dbintCost (d s)) ≤ ∫ s in (0 : ℝ)..(1 / 3), dbintCost (d s) :=
        intervalIntegral.integral_mono_interval le_rfl ht hle
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (hfull le_rfl).1
      rw [(hfull le_rfl).2] at h1
      linarith
    · rw [disturbanceBudget_apply, (hfull (not_le.mp hle).le).2]
      norm_num

private theorem dbint_phase2_bounds {tStar s : ℝ}
    (htStar_quad : 6 * tStar ^ 2 + 4 * tStar - 1 = 0)
    (htStar_pos : 0 < tStar) (hs_nonneg : 0 ≤ s) (hs_lt : s < 1 / 3) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let x₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      !₂[x₀ 0 + x₀ 1 * t + (1 + (-3)) * t ^ 2 / 2, x₀ 1 + (1 + (-3)) * t]
    let x₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦
      !₂[x₁ tStar 0 + x₁ tStar 1 * τ + (1 + (-2)) * τ ^ 2 / 2, x₁ tStar 1 + (1 + (-2)) * τ]
    0 < x₂ s 0 ∧
      leapValue dbintDynamics univ univ dbintFailureSet dbintFallback dbintCost (x₂ s) ≤ 1 ∧
      (0 < s → leapValue dbintDynamics univ univ dbintFailureSet dbintFallback dbintCost (x₂ s) < 1)
        := by
  intro x₀ x₁ x₂
  have hx₀0 : x₀ 0 = 1 := by simp [x₀]
  have hx₀1 : x₀ 1 = 0 := by simp [x₀]
  have hpStar : 2 * x₁ tStar 0 = (1 - x₁ tStar 1) ^ 2 := by
    change 2 * (x₀ 0 + x₀ 1 * tStar + (1 + (-3)) * tStar ^ 2 / 2) =
      (1 - (x₀ 1 + (1 + (-3)) * tStar)) ^ 2
    rw [hx₀0, hx₀1]; nlinarith
  have hvStar_neg : x₁ tStar 1 < 0 := by
    change x₀ 1 + (1 + (-3)) * tStar < 0; rw [hx₀1]; linarith
  have hp₂_pos : 0 < x₂ s 0 := by
    change 0 < x₁ tStar 0 + x₁ tStar 1 * s + (1 + (-2)) * s ^ 2 / 2; nlinarith
  have hv₂_eq : x₂ s 1 = x₁ tStar 1 - s := by
    change x₁ tStar 1 + (1 + (-2)) * s = x₁ tStar 1 - s; ring
  have h1v_pos : 0 < 1 - x₂ s 1 := by rw [hv₂_eq]; linarith
  have hp₂_le_sq : 2 * x₂ s 0 ≤ (1 - x₂ s 1) ^ 2 := by
    rw [hv₂_eq]; change 2 * (x₁ tStar 0 + x₁ tStar 1 * s + (1 + (-2)) * s ^ 2 / 2) ≤
      (1 - (x₁ tStar 1 - s)) ^ 2; nlinarith
  refine ⟨hp₂_pos, ?_, fun hs_pos ↦ ?_⟩
  · rw [dbint_leapValue_eq, ite_eq_right (not_le.mpr hp₂_pos)]
    refine max_le (by norm_num) ?_
    have hsqrt_le : Real.sqrt (2 * x₂ s 0) ≤ 1 - x₂ s 1 := by
      rw [← Real.sqrt_sq h1v_pos.le]; exact Real.sqrt_le_sqrt hp₂_le_sq
    linarith
  · rw [dbint_leapValue_eq, ite_eq_right (not_le.mpr hp₂_pos)]
    refine max_lt (by norm_num) ?_
    have hp₂_lt_sq : 2 * x₂ s 0 < (1 - x₂ s 1) ^ 2 := by
      rw [hv₂_eq]; change 2 * (x₁ tStar 0 + x₁ tStar 1 * s + (1 + (-2)) * s ^ 2 / 2) <
        (1 - (x₁ tStar 1 - s)) ^ 2; nlinarith
    have hsqrt_lt : Real.sqrt (2 * x₂ s 0) < 1 - x₂ s 1 := by
      rw [← Real.sqrt_sq h1v_pos.le]; exact Real.sqrt_lt_sqrt (by positivity) hp₂_lt_sq
    linarith

/-- **Non-forward-invariance of $\mathcal{S}_D$ under the switching filter $\pi_{\mathrm{sw}}$**
(Section IV, line 401; Figs. 3 & 5): on the 2D double integrator with budget $D = 1$,
$x_0 = (1, 0)^\top \in \mathcal{S}_1$ ($J^{\pi_{\mathrm{fb}}}(x_0) = \sqrt{2} \geq 1$), yet an
admissible disturbance $d \in \mathcal{D}_{\mathrm{feas}}$ drives the $\pi_{\mathrm{sw}}$
trajectory out of $\mathcal{S}_1$ while staying strictly safe ($x_t \notin \mathcal{F}$). -/
theorem dbint_switchingFilter_not_forward_invariant :
    let J := leapValue dbintDynamics univ univ dbintFailureSet dbintFallback dbintCost
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let π_nom : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    x₀ ∈ leapSafeSet univ J 1 ∧
      ∃ d ∈ admissibleDisturbances univ dbintCost 1,
        ∃ T > 0, ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
          x 0 = x₀ ∧
          IsDisturbedTrajectoryOn dbintDynamics univ T x
            (fun t ↦ switchingFilter J 1 π_nom dbintFallback (x t)) d ∧
          (∀ t ∈ Icc 0 T, x t ∉ dbintFailureSet) ∧
          x T ∉ leapSafeSet univ J 1 := by
  intro J x₀ π_nom
  have hx₀0 : x₀ 0 = 1 := by simp [x₀]
  have hx₀1 : x₀ 1 = 0 := by simp [x₀]
  have hJ_x₀ : J x₀ = Real.sqrt 2 := by
    dsimp [J]; rw [dbint_leapValue_eq, ite_eq_right (by linarith)]
    simp [hx₀0, hx₀1]
  have hx₀_safe : x₀ ∈ leapSafeSet univ J 1 := by
    rw [mem_leapSafeSet_iff, hJ_x₀]
    exact ⟨mem_univ _, by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)⟩
  refine ⟨hx₀_safe, ?_⟩
  let d : ℝ → ℝ := fun t ↦ if t < (1 / 3 : ℝ) then (-2 : ℝ) else 0
  let tStar : ℝ := (-2 + Real.sqrt 10) / 6
  have hsqrt10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have htStar_quad : 6 * tStar ^ 2 + 4 * tStar - 1 = 0 := by dsimp [tStar]; nlinarith
  have htStar_pos : 0 < tStar := by
    have : (3 : ℝ) < Real.sqrt 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [tStar]; linarith
  have htStar_lt : tStar < 1 / 3 := by
    have : Real.sqrt 10 < 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [tStar]; linarith
  let x₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    !₂[x₀ 0 + x₀ 1 * t + (1 + (-3)) * t ^ 2 / 2, x₀ 1 + (1 + (-3)) * t]
  let x₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    !₂[x₁ tStar 0 + x₁ tStar 1 * s + (1 + (-2)) * s ^ 2 / 2, x₁ tStar 1 + (1 + (-2)) * s]
  have hx₁_zero : x₁ 0 = x₀ := by ext i; fin_cases i <;> simp [x₁]
  have hx₂_zero : x₂ 0 = x₁ tStar := by ext i; fin_cases i <;> simp [x₂]
  have hx₁_fb_traj : IsDisturbedTrajectoryOn dbintDynamics univ tStar x₁
      (fun t ↦ dbintFallback (x₁ t)) (fun _ ↦ (-3 : ℝ)) :=
    dbint_const_disturbance_traj x₀ (-3) tStar htStar_pos.le
  have hx₁_nom_traj : IsDisturbedTrajectoryOn dbintDynamics univ tStar x₁
      (fun t ↦ π_nom (x₁ t)) (fun _ ↦ (-2 : ℝ)) := by
    refine isDisturbedTrajectoryOn_iff.mpr
      ⟨hx₁_fb_traj.nonneg, hx₁_fb_traj.continuousOn, fun _ ht ↦ hx₁_fb_traj.mem_domain ht,
        fun t ht ↦ ?_⟩
    have h1 := hx₁_fb_traj.hasDerivWithinAt_Ici ht
    have hdyn : dbintDynamics (x₁ t) (dbintFallback (x₁ t)) (-3) =
        dbintDynamics (x₁ t) (π_nom (x₁ t)) (-2) := by
      ext i; fin_cases i <;> simp [π_nom]; norm_num
    rwa [hdyn] at h1
  have hx₂_traj : IsDisturbedTrajectoryOn dbintDynamics univ (1 / 3 - tStar) x₂
      (fun t ↦ dbintFallback (x₂ t)) (fun _ ↦ (-2 : ℝ)) :=
    dbint_const_disturbance_traj (x₁ tStar) (-2) (1 / 3 - tStar) (sub_nonneg.mpr htStar_lt.le)
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := glueForward tStar x₁ x₂
  have hx_glue : IsDisturbedTrajectoryOn dbintDynamics univ (1 / 3) x
      (glueRight tStar (fun t ↦ π_nom (x₁ t)) (fun t ↦ dbintFallback (x₂ t)))
      (glueRight tStar (fun _ ↦ (-2 : ℝ)) (fun _ ↦ (-2 : ℝ))) := by
    have hg := hx₁_nom_traj.glue hx₂_traj hx₂_zero
    rwa [add_sub_cancel tStar (1 / 3)] at hg
  have hu_match : EqOn (glueRight tStar (fun t ↦ π_nom (x₁ t)) (fun t ↦ dbintFallback (x₂ t)))
      (fun t ↦ switchingFilter J 1 π_nom dbintFallback (x t)) (Ico 0 (1 / 3)) := by
    intro t ht
    dsimp only
    by_cases hlt : t < tStar
    · rw [glueRight_of_lt _ _ hlt]
      have hx_eq : x t = x₁ t := glueForward_of_le x₁ x₂ hlt.le
      have hp_pos : 0 < x₁ t 0 := by
        change 0 < x₀ 0 + x₀ 1 * t + (1 + (-3)) * t ^ 2 / 2
        rw [hx₀0, hx₀1]; nlinarith [ht.1]
      have hJ_gt : 1 < J (x₁ t) := by
        dsimp [J]; rw [dbint_leapValue_eq, ite_eq_right (not_le.mpr hp_pos)]
        refine lt_max_of_lt_right ?_
        have hv_eq : x₁ t 1 = -2 * t := by
          change x₀ 1 + (1 + (-3)) * t = -2 * t; rw [hx₀1]; ring
        have hp_eq : 2 * x₁ t 0 = 2 - 2 * t ^ 2 := by
          change 2 * (x₀ 0 + x₀ 1 * t + (1 + (-3)) * t ^ 2 / 2) = 2 - 2 * t ^ 2
          rw [hx₀0, hx₀1]; ring
        rw [hv_eq, hp_eq]
        have hlt_sq : 1 + 2 * t < Real.sqrt (2 - 2 * t ^ 2) := by
          rw [← Real.sqrt_sq (by linarith [ht.1] : 0 ≤ 1 + 2 * t)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [ht.1])
        linarith
      rw [hx_eq, switchingFilter_of_pos π_nom dbintFallback (by simp [shiftedLEAP_apply, hJ_gt])]
    · have hge : tStar ≤ t := not_lt.mp hlt
      rw [glueRight_of_ge _ _ hge]
      have hx_eq : x t = x₂ (t - tStar) := glueForward_eq_right hx₂_zero hge
      have hJ_le : J (x₂ (t - tStar)) ≤ 1 :=
        (dbint_phase2_bounds htStar_quad htStar_pos (sub_nonneg.mpr hge) (by linarith [ht.2])).2.1
      rw [hx_eq, switchingFilter_of_nonpos π_nom dbintFallback (by simp [shiftedLEAP_apply, hJ_le])]
  have hd_match : EqOn (glueRight tStar (fun _ ↦ (-2 : ℝ)) (fun _ ↦ (-2 : ℝ))) d
      (Ico 0 (1 / 3)) := by
    intro t ht
    dsimp only [d]
    rw [ite_eq_left ht.2]
    by_cases hlt : t < tStar
    · rw [glueRight_of_lt _ _ hlt]
    · rw [glueRight_of_ge _ _ (not_lt.mp hlt)]
  refine ⟨d, dbint_pulse_admissible, 1 / 3, by norm_num, x,
    by dsimp [x]; rw [glueForward_of_le x₁ x₂ htStar_pos.le, hx₁_zero],
    hx_glue.congr_signals hu_match hd_match, ?_, ?_⟩
  · intro t ht
    rw [mem_dbintFailureSet_iff, not_le]
    by_cases hle : t ≤ tStar
    · dsimp [x]; rw [glueForward_of_le x₁ x₂ hle]
      change 0 < x₀ 0 + x₀ 1 * t + (1 + (-3)) * t ^ 2 / 2
      rw [hx₀0, hx₀1]; nlinarith [ht.1]
    · have hgt : tStar < t := not_le.mp hle
      dsimp [x]; rw [glueForward_of_gt x₁ x₂ hgt]
      exact (dbint_phase2_bounds htStar_quad htStar_pos (sub_nonneg.mpr hgt.le)
        (by linarith [ht.2])).1
  · rw [mem_leapSafeSet_iff, not_and_or]; right; rw [not_le]
    dsimp [x]; rw [glueForward_of_gt x₁ x₂ htStar_lt]
    exact (dbint_phase2_bounds htStar_quad htStar_pos (sub_nonneg.mpr htStar_lt.le)
      (by linarith)).2.2 (sub_pos.mpr htStar_lt)

end Papers.arxiv_2609_28364
