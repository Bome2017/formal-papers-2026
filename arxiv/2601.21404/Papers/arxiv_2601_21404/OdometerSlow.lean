module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Podvigin, V. V. Ryzhikov, "The full
   diapason of convergence rates of Birkhoff averages for ergodic flows", arXiv:2601.21404,
   https://arxiv.org/abs/2601.21404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21404.OdometerStep

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Slow Convergence of Birkhoff Averages for the Odometer Special Flow

This module formalizes Section 3 (**Theorem 3.1**, ) of Podvigin and Ryzhikov
(`arXiv:2601.21404`) under standard Lean axioms. Removing the summability condition (3) on the
fiber `L^1`-norms in Theorem 2.1 allows constructing zero-mean functions
`f(q) = ∑' n, f_n(x_{p_n}, y_{p_n})` whose Birkhoff averages along `odometerSpecialFlow` at times
`t_n = 2^{p_n - 2}` converge uniformly to `0` at an arbitrarily prescribed slow rate
`O(a_n d_n)`, while taking values of modulus `≥ 2 a_n d_n - ∑_{m > n} a_m` on sets of measure
`1 / 2 - d_n` so that the rate cannot be improved to `o(a_n d_n)`.
-/

public section

namespace Papers.arxiv_2601_21404

open MeasureTheory Set Filter Asymptotics
open scoped Interval Topology

/-! ### Vanishing of Lower Terms (`m < n`) and Tail Bound (`m > n`) -/

private lemma levelRectInv_mem_rectFullDomain {p : ℕ} {q : ℝ × ℝ}
    (hq : q ∈ odometerPhaseFullDomain) :
    levelRectInv p q ∈ odometerRectFullDomain p := by
  obtain ⟨z, hz, hzeq⟩ := (levelRectCoord_bijOn p).surjOn hq
  rwa [← hzeq, levelRectInv_levelRectCoord hz]

private lemma p_add_two_le_of_lt {p : ℕ → ℕ} (hp_step : ∀ n, p n + 2 ≤ p (n + 1))
    {m n : ℕ} (hmn : m < n) : p m + 2 ≤ p n := by
  induction n, hmn using Nat.le_induction with
  | base => exact hp_step m
  | succ k _ ih => exact le_trans ih (by have := hp_step k; omega)

private lemma integral_step_multiple_period {p : ℕ} (hp : 2 ≤ p)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) {a : ℝ} (ha : 0 ≤ a)
    {x_p y_p : ℝ} (hx : x_p ∈ odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))))
    (hy : y_p ∈ Set.Ico 0 ((2 : ℝ) ^ p)) (k : ℕ) :
    ∫ s in (0 : ℝ)..((k : ℝ) * (2 : ℝ) ^ p),
      odometerSlowStepFn p d a
        (levelRectInv p (odometerSpecialFlow s (levelRectCoord p (x_p, y_p)))) = 0 := by
  let L_p := (2 : ℝ) ^ p
  have hL : 0 < L_p := pow_pos (by norm_num) p
  let f_p := fun z ↦ odometerSlowStepFn p d a (levelRectInv p z)
  let hint_fn :=
    odometerSlowStep_orbit_intervalIntegrable p d ha (levelRectCoord p (x_p, y_p))
  induction k with
  | zero => simp
  | succ k ih =>
    let s_k := (k : ℝ) * L_p
    have hnext : (((k + 1 : ℕ) : ℝ) * L_p) = s_k + L_p := by dsimp [s_k]; push_cast; ring
    rw [hnext, ← intervalIntegral.integral_add_adjacent_intervals
      (hint_fn 0 s_k) (hint_fn s_k (s_k + L_p)), ih, zero_add]
    have hcomp : ∫ s in s_k..(s_k + L_p),
        f_p (odometerSpecialFlow s (levelRectCoord p (x_p, y_p))) =
        ∫ u in (0 : ℝ)..L_p,
          f_p (odometerSpecialFlow u (odometerSpecialFlow s_k (levelRectCoord p (x_p, y_p)))) := by
      have hshift := intervalIntegral.integral_comp_add_right
        (fun s ↦ f_p (odometerSpecialFlow s (levelRectCoord p (x_p, y_p)))) s_k (a := 0) (b := L_p)
      rw [zero_add, add_comm L_p s_k] at hshift
      rw [← hshift]
      refine integral_congr_Ioo hL.le fun u _ ↦ ?_
      rw [add_comm, odometerSpecialFlow_add]
    have hfl_k : ⌊(y_p + s_k) / L_p⌋₊ = k := by
      have hsk_nn : 0 ≤ s_k := mul_nonneg (Nat.cast_nonneg k) hL.le
      rw [Nat.floor_eq_iff (div_nonneg (by linarith [hy.1, hsk_nn]) hL.le)]
      have : (y_p + s_k) / L_p = (k : ℝ) + y_p / L_p := by dsimp [s_k]; field_simp; ring
      rw [this]
      exact ⟨by linarith [div_nonneg hy.1 hL.le], by linarith [(div_lt_one hL).mpr hy.2]⟩
    have hflow_sk := odometerSpecialFlow_levelRectCoord p (x_n := x_p) (y_n := y_p) (s := s_k)
    dsimp only at hflow_sk; rw [hfl_k] at hflow_sk
    have hrem_y : y_p + s_k - (k : ℝ) * L_p = y_p := by dsimp [s_k]; ring
    rw [hrem_y] at hflow_sk
    let x_k := ((dyadicOdometer^[2 ^ p])^[k]) x_p
    have hxk : x_k ∈ odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(p : ℤ))) :=
      ((dyadicOdometer_iterate_two_pow_dyadicInterval p).iterate k).mapsTo hx
    rw [hcomp, hflow_sk]
    let u₁ := L_p - y_p
    have hu₁_pos : 0 < u₁ := by dsimp [u₁]; linarith [hy.2]
    have hu₁_le : u₁ ≤ L_p := by dsimp [u₁]; linarith [hy.1]
    let hint_k :=
      odometerSlowStep_orbit_intervalIntegrable p d ha (levelRectCoord p (x_k, y_p))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_k 0 u₁) (hint_k u₁ L_p)]
    have ha1 : ∫ u in (0 : ℝ)..u₁,
        f_p (odometerSpecialFlow u (levelRectCoord p (x_k, y_p))) =
        ∫ w in y_p..L_p, odometerSlowStepFn p d a (x_k, w) := by
      have hcongr : ∫ u in (0 : ℝ)..u₁,
          f_p (odometerSpecialFlow u (levelRectCoord p (x_k, y_p))) =
          ∫ u in (0 : ℝ)..u₁, odometerSlowStepFn p d a (x_k, u + y_p) := by
        refine integral_congr_Ioo hu₁_pos.le fun u hu ↦ ?_
        dsimp [f_p]
        rw [orbit_step_formula_no_wrap hxk hy hu.1.le (by dsimp [u₁] at hu; linarith [hu.2]),
          add_comm]
      rw [hcongr, intervalIntegral.integral_comp_add_right
        (fun w ↦ odometerSlowStepFn p d a (x_k, w)) y_p]
      simp [u₁, add_comm]
    have ha2 : ∫ u in u₁..L_p,
        f_p (odometerSpecialFlow u (levelRectCoord p (x_k, y_p))) =
        ∫ w in (0 : ℝ)..y_p, odometerSlowStepFn p d a (x_k, w) := by
      have hcongr : ∫ u in u₁..L_p,
          f_p (odometerSpecialFlow u (levelRectCoord p (x_k, y_p))) =
          ∫ u in u₁..L_p, odometerSlowStepFn p d a (x_k, u + (y_p - L_p)) := by
        refine integral_congr_Ioo hu₁_le fun u hu ↦ ?_
        have hge : (2 : ℝ) ^ p ≤ y_p + u := by dsimp [u₁] at hu; linarith [hu.1]
        have hlt : y_p + u < 2 * (2 : ℝ) ^ p := by linarith [hy.2, hu.2]
        obtain ⟨horb, hxm⟩ := orbit_step_formula_one_wrap hxk hge hlt
        dsimp [f_p]; rw [horb]
        have hy_eq : y_p + u - (2 : ℝ) ^ p = u + (y_p - L_p) := by dsimp [L_p]; ring
        rw [hy_eq]
        simp only [odometerSlowStepFn_apply, hxm.2, hxk.2, ↓reduceIte]
      rw [hcongr, intervalIntegral.integral_comp_add_right
        (fun w ↦ odometerSlowStepFn p d a (x_k, w)) (y_p - L_p)]
      simp [u₁]
    rw [ha1, ha2, add_comm,
      intervalIntegral.integral_add_adjacent_intervals
        ((odometerSlowStepFn_intervalIntegrable p d ha x_k).mono_set
          (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hy.1, hy.2.le⟩))))
        ((odometerSlowStepFn_intervalIntegrable p d ha x_k).mono_set
          (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hy.1, hy.2.le⟩)) Set.right_mem_uIcc))]
    exact odometerSlowStepFn_integral_zero hp hd0 hd1 ha hxk.2

theorem odometerSlowStep_lower_birkhoffAverage_eq_zero {p : ℕ → ℕ}
    (hp0 : 2 ≤ p 0) (hp_step : ∀ n, p n + 2 ≤ p (n + 1))
    {d : ℕ → ℝ} (hd_pos : ∀ n, 0 < d n) (hd_lt : ∀ n, d n < 1 / 2)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    {m n : ℕ} (hmn : m < n) {q : ℝ × ℝ} (hq : q ∈ odometerPhaseFullDomain) :
    MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
      (fun z ↦ odometerSlowStepFn (p m) (d m) (a m) (levelRectInv (p m) z))
      ((2 : ℝ) ^ (p n - 2)) q = 0 := by
  have hpm_ge : p 0 ≤ p m := by
    clear hmn
    induction m with
    | zero => exact le_rfl
    | succ k ih => exact le_trans ih (by have := hp_step k; omega)
  have hpm : 2 ≤ p m := le_trans hp0 hpm_ge
  have hpm_le : p m + 2 ≤ p n := p_add_two_le_of_lt hp_step hmn
  let k := 2 ^ (p n - 2 - p m)
  have ht_eq : (2 : ℝ) ^ (p n - 2) = (k : ℝ) * (2 : ℝ) ^ (p m) := by
    dsimp [k]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    congr 1; omega
  obtain ⟨hx, hy⟩ := levelRectInv_mem_rectFullDomain (p := p m) hq
  have hq_eq : levelRectCoord (p m) (levelRectInv (p m) q) = q :=
    levelRectCoord_levelRectInv hq
  set x_m := (levelRectInv (p m) q).1
  set y_m := (levelRectInv (p m) q).2
  rw [MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def,
    smul_eq_mul, ht_eq]
  have hcongr : ∀ s : ℝ,
      odometerSlowStepFn (p m) (d m) (a m) (levelRectInv (p m) (odometerSpecialFlow s q)) =
      odometerSlowStepFn (p m) (d m) (a m)
        (levelRectInv (p m) (odometerSpecialFlow s (levelRectCoord (p m) (x_m, y_m)))) :=
    fun s ↦ by rw [hq_eq]
  have horb0 : ∫ s in (0 : ℝ)..((k : ℝ) * (2 : ℝ) ^ (p m)),
      odometerSlowStepFn (p m) (d m) (a m) (levelRectInv (p m) (odometerSpecialFlow s q)) = 0 := by
    simp_rw [hcongr]
    exact integral_step_multiple_period hpm (hd_pos m) (hd_lt m) (ha_pos m).le hx hy k
  rw [horb0, mul_zero]

theorem odometerSlowStep_upper_birkhoffAverage_le {p : ℕ → ℕ} {d a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (n m : ℕ) (q : ℝ × ℝ) :
    |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
      (fun z ↦ odometerSlowStepFn (p m) (d m) (a m) (levelRectInv (p m) z))
      ((2 : ℝ) ^ (p n - 2)) q| ≤ a m := by
  let t := (2 : ℝ) ^ (p n - 2)
  have ht : 0 < t := pow_pos (by norm_num) _
  let f_m := fun z ↦ odometerSlowStepFn (p m) (d m) (a m) (levelRectInv (p m) z)
  have hint := odometerSlowStep_orbit_intervalIntegrable (p m) (d m) (ha_pos m).le q 0 t
  rw [MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def,
    smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht, inv_mul_eq_div]
  calc |∫ s in (0 : ℝ)..t, f_m (odometerSpecialFlow s q)| / t
      ≤ (∫ s in (0 : ℝ)..t, |f_m (odometerSpecialFlow s q)|) / t :=
        div_le_div_of_nonneg_right (intervalIntegral.abs_integral_le_integral_abs ht.le) ht.le
    _ ≤ (∫ _ in (0 : ℝ)..t, a m) / t := by
        gcongr
        exact intervalIntegral.integral_mono_on ht.le hint.abs
          intervalIntegrable_const
          (fun s _ ↦ abs_odometerSlowStepFn_le (p m) (d m) (ha_pos m).le _)
    _ = a m := by simp; field_simp

/-! ### Theorem 3.1: Arbitrarily Slow Convergence and Lower-Bound Optimality -/

theorem abs_odometerSlowSeries_le (p : ℕ → ℕ) (d : ℕ → ℝ) {a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_sum : Summable a) (q : ℝ × ℝ) :
    |∑' n : ℕ, odometerSlowStepFn (p n) (d n) (a n) (levelRectInv (p n) q)| ≤
      ∑' n : ℕ, a n := by
  have hterm : ∀ n : ℕ,
      ‖odometerSlowStepFn (p n) (d n) (a n) (levelRectInv (p n) q)‖ ≤ a n := fun n ↦ by
    rw [Real.norm_eq_abs]; exact abs_odometerSlowStepFn_le (p n) (d n) (ha_pos n).le _
  have hsum_term : Summable (fun n : ℕ ↦
      odometerSlowStepFn (p n) (d n) (a n) (levelRectInv (p n) q)) :=
    Summable.of_norm_bounded ha_sum hterm
  simpa [Real.norm_eq_abs] using
    le_trans (norm_tsum_le_tsum_norm hsum_term.norm)
      (Summable.tsum_le_tsum hterm hsum_term.norm ha_sum)

theorem odometerSlowSeries_integrable (p : ℕ → ℕ) (d : ℕ → ℝ) {a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_sum : Summable a) :
    Integrable (fun q ↦ ∑' n : ℕ, odometerSlowStepFn (p n) (d n) (a n) (levelRectInv (p n) q))
      ((volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))) := by
  have hmeas : Measurable (fun q ↦
      ∑' n : ℕ, odometerSlowStepFn (p n) (d n) (a n) (levelRectInv (p n) q)) :=
    Measurable.tsum fun n ↦
      (odometerSlowStepFn_measurable (p n) (d n) (a n)).comp (levelRectInv_measurable (p n))
  exact Integrable.of_bound hmeas.aestronglyMeasurable (∑' n : ℕ, a n)
    (Filter.Eventually.of_forall fun q ↦ by
      rw [Real.norm_eq_abs]; exact abs_odometerSlowSeries_le p d ha_pos ha_sum q)

private lemma odometerSlowSeries_birkhoff_decomp {p : ℕ → ℕ}
    (hp0 : 2 ≤ p 0) (hp_step : ∀ n, p n + 2 ≤ p (n + 1))
    {d : ℕ → ℝ} (hd_pos : ∀ n, 0 < d n) (hd_lt : ∀ n, d n < 1 / 2)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_sum : Summable a)
    (n : ℕ) {q : ℝ × ℝ} (hq : q ∈ odometerPhaseFullDomain) :
    let f := fun z ↦ ∑' m : ℕ, odometerSlowStepFn (p m) (d m) (a m) (levelRectInv (p m) z)
    let f_m := fun m z ↦ odometerSlowStepFn (p m) (d m) (a m) (levelRectInv (p m) z)
    let t_n := (2 : ℝ) ^ (p n - 2)
    MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f t_n q =
      MeasureTheory.flowBirkhoffAverage odometerSpecialFlow (f_m n) t_n q +
      ∑' k : ℕ, MeasureTheory.flowBirkhoffAverage odometerSpecialFlow (f_m (n + 1 + k)) t_n q := by
  intro f f_m t_n
  have ht : 0 < t_n := pow_pos (by norm_num) _
  let u : ℕ → ℝ → ℝ := fun m s ↦ f_m m (odometerSpecialFlow s q)
  have hu_meas : ∀ m : ℕ, Measurable (u m) := fun m ↦
    (odometerSlowStepFn_measurable (p m) (d m) (a m)).comp
      ((levelRectInv_measurable (p m)).comp
        (odometerSpecialFlow_measurable.comp (measurable_id.prodMk measurable_const)))
  have hfin : ∑' m : ℕ, ∫⁻ s in Set.Ioc (0 : ℝ) t_n, ENorm.eNorm (u m s) ≠ (⊤ : ENNReal) := by
    have hle_m : ∀ m : ℕ, ∫⁻ s in Set.Ioc (0 : ℝ) t_n, ENorm.eNorm (u m s) ≤
        ENNReal.ofReal (t_n * a m) := by
      intro m
      calc ∫⁻ s in Set.Ioc (0 : ℝ) t_n, ENorm.eNorm (u m s)
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) t_n, ENNReal.ofReal (a m) := by
            refine setLIntegral_mono' measurableSet_Ioc fun s _ ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (abs_odometerSlowStepFn_le (p m) (d m) (ha_pos m).le _)
        _ = ENNReal.ofReal (t_n * a m) := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
              ← ENNReal.ofReal_mul (ha_pos m).le, mul_comm]
    have hsum_nn : Summable (fun m : ℕ ↦ t_n * a m) := ha_sum.mul_left t_n
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle_m)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg ht.le (ha_pos m).le) hsum_nn]
    exact ENNReal.ofReal_ne_top
  have havg_le : ∀ m : ℕ,
      |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow (f_m m) t_n q| ≤ a m :=
    fun m ↦ odometerSlowStep_upper_birkhoffAverage_le ha_pos n m q
  have havg_sum : Summable (fun m : ℕ ↦
      MeasureTheory.flowBirkhoffAverage odometerSpecialFlow (f_m m) t_n q) :=
    Summable.of_norm_bounded ha_sum fun m ↦ by rw [Real.norm_eq_abs]; exact havg_le m
  have htsum_eq : MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f t_n q =
      ∑' m : ℕ, MeasureTheory.flowBirkhoffAverage odometerSpecialFlow (f_m m) t_n q := by
    rw [MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def,
      smul_eq_mul]
    change t_n⁻¹ * ∫ s in (0 : ℝ)..t_n, ∑' m : ℕ, u m s = _
    rw [intervalIntegral.integral_of_le ht.le,
      MeasureTheory.integral_tsum (fun m ↦ (hu_meas m).aestronglyMeasurable) hfin,
      ← tsum_mul_left]
    congr 1; ext m
    rw [MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def,
      smul_eq_mul, intervalIntegral.integral_of_le ht.le]
  rw [htsum_eq, ← havg_sum.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ]
  have hlower : ∑ m ∈ Finset.range n,
      MeasureTheory.flowBirkhoffAverage odometerSpecialFlow (f_m m) t_n q = 0 :=
    Finset.sum_eq_zero fun m hm ↦
      odometerSlowStep_lower_birkhoffAverage_eq_zero hp0 hp_step hd_pos hd_lt ha_pos
        (Finset.mem_range.mp hm) hq
  rw [hlower, zero_add]
  congr 1; refine tsum_congr fun k ↦ ?_
  congr 1; ext z; congr 1; omega

private lemma odometerSlowStep_tail_birkhoffAverage_le (p : ℕ → ℕ) (d : ℕ → ℝ) {a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_sum : Summable a) (n : ℕ) (q : ℝ × ℝ) :
    |∑' k : ℕ, MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
      (fun z ↦ odometerSlowStepFn (p (n + 1 + k)) (d (n + 1 + k)) (a (n + 1 + k))
        (levelRectInv (p (n + 1 + k)) z)) ((2 : ℝ) ^ (p n - 2)) q| ≤
      ∑' k : ℕ, a (n + 1 + k) := by
  let t_n := (2 : ℝ) ^ (p n - 2)
  have hterm : ∀ k : ℕ,
      ‖MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
        (fun z ↦ odometerSlowStepFn (p (n + 1 + k)) (d (n + 1 + k)) (a (n + 1 + k))
          (levelRectInv (p (n + 1 + k)) z)) t_n q‖ ≤ a (n + 1 + k) := fun k ↦ by
    rw [Real.norm_eq_abs]; exact odometerSlowStep_upper_birkhoffAverage_le ha_pos n (n + 1 + k) q
  have htail_a : Summable (fun k : ℕ ↦ a (n + 1 + k)) :=
    ha_sum.comp_injective (fun _ _ h ↦ by omega)
  have htail_avg : Summable (fun k : ℕ ↦
      MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
        (fun z ↦ odometerSlowStepFn (p (n + 1 + k)) (d (n + 1 + k)) (a (n + 1 + k))
          (levelRectInv (p (n + 1 + k)) z)) t_n q) :=
    Summable.of_norm_bounded htail_a hterm
  simpa [Real.norm_eq_abs] using
    le_trans (norm_tsum_le_tsum_norm htail_avg.norm)
      (Summable.tsum_le_tsum hterm htail_avg.norm htail_a)

/-- **Theorem 3.1** of Podvigin and Ryzhikov (`arXiv:2601.21404`):
For `f(q) = ∑' n, f_n(x_{p_n}, y_{p_n})` constructed from the level-`p_n` step functions with
`p 0 ≥ 2`, `p_{n+1} ≥ p_n + 2`, `0 < d_n < 1 / 2`, `a_n > 0`, `∑ a_n < ∞`, and
`∑_{m > n} a_m = o(a_n d_n)` (generalizing the paper by omitting the redundant hypothesis
`2^{p_n - 2} < d_m 2^{p_m - 1}` for `m > n`):
1. `f` is integrable on `M = [0, 1) × [0, 1)` with spatial integral `0`,
2. Along `t_n = 2^{p_n - 2}`, `A(f, t_n, q) = O(a_n d_n)` uniformly on `odometerPhaseFullDomain`,
3. `A(f, t_n, q) → 0` uniformly on `odometerPhaseFullDomain`,
4. On a measurable set `E_n ⊆ odometerPhaseFullDomain` of measure `1 / 2 - d_n`,
   `|A(f, t_n, q)| ≥ 2 a_n d_n - ∑_{k = 0}^∞ a_{n + 1 + k}`, so the rate `O(a_n d_n)` cannot
   be improved to `o(a_n d_n)`. -/
theorem odometerFlow_slow_convergence {p : ℕ → ℕ}
    (hp0 : 2 ≤ p 0) (hp_step : ∀ n, p n + 2 ≤ p (n + 1))
    {d : ℕ → ℝ} (hd_pos : ∀ n, 0 < d n) (hd_lt : ∀ n, d n < 1 / 2)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_sum : Summable a)
    (htail : (fun n ↦ ∑' k : ℕ, a (n + 1 + k)) =o[Filter.atTop] (fun n ↦ a n * d n)) :
    let f := fun q ↦ ∑' n : ℕ, odometerSlowStepFn (p n) (d n) (a n) (levelRectInv (p n) q)
    let t := fun n : ℕ ↦ (2 : ℝ) ^ (p n - 2)
    let μ_M := (volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))
    Integrable f μ_M ∧
      (∫ q, f q ∂μ_M = 0) ∧
      (∃ C > 0, ∀ᶠ n in Filter.atTop, ∀ q ∈ odometerPhaseFullDomain,
        |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f (t n) q| ≤ C * (a n * d n)) ∧
      (∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ q ∈ odometerPhaseFullDomain,
        |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f (t n) q| < ε) ∧
      (∀ n : ℕ, ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧ E ⊆ odometerPhaseFullDomain ∧
        μ_M E = ENNReal.ofReal (1 / 2 - d n) ∧
        ∀ q ∈ E, 2 * a n * d n - ∑' k : ℕ, a (n + 1 + k) ≤
          |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f (t n) q|) := by
  intro f t μ_M
  have hp_ge2 : ∀ n : ℕ, 2 ≤ p n := fun n ↦ by
    induction n with
    | zero => exact hp0
    | succ k ih => exact le_trans ih (by have := hp_step k; omega)
  have hmean : ∫ q, f q ∂μ_M = 0 := by
    let fn : ℕ → ℝ × ℝ → ℝ := fun n q ↦
      odometerSlowStepFn (p n) (d n) (a n) (levelRectInv (p n) q)
    have hfn_meas : ∀ n : ℕ, Measurable (fn n) := fun n ↦
      (odometerSlowStepFn_measurable (p n) (d n) (a n)).comp (levelRectInv_measurable (p n))
    have hfn_int : ∀ n : ℕ, Integrable (fn n) μ_M := fun n ↦
      Integrable.of_bound (hfn_meas n).aestronglyMeasurable (a n)
        (Filter.Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs]; exact abs_odometerSlowStepFn_le (p n) (d n) (ha_pos n).le _)
    have hμ_univ : μ_M Set.univ = 1 := by
      dsimp [μ_M]
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
        Real.volume_Ico, sub_zero, ENNReal.ofReal_one, one_mul]
    have : IsFiniteMeasure μ_M := ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩
    have hnorm_sum : Summable (fun n : ℕ ↦ ∫ q, ‖fn n q‖ ∂μ_M) :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦
        (integral_mono (hfn_int n).norm (integrable_const (a n)) fun q ↦ by
          rw [Real.norm_eq_abs]; exact abs_odometerSlowStepFn_le (p n) (d n) (ha_pos n).le _
        ).trans_eq (by simp [Measure.real, hμ_univ])) ha_sum
    dsimp only [f]
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hfn_int hnorm_sum]
    exact (tsum_congr fun i ↦
      odometerSlowStep_integral_eq_zero (hp_ge2 i) (hd_pos i) (hd_lt i) (ha_pos i).le).trans
      tsum_zero
  have hO : ∀ᶠ n in Filter.atTop, ∀ q ∈ odometerPhaseFullDomain,
      |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f (t n) q| ≤ 3 * (a n * d n) := by
    filter_upwards [htail.bound zero_lt_one] with n hn q hq
    have hdecomp := odometerSlowSeries_birkhoff_decomp hp0 hp_step hd_pos hd_lt ha_pos ha_sum n hq
    have hmain := abs_odometerSlowStep_birkhoffAverage_le
      (hp_ge2 n) (hd_pos n) (hd_lt n) (ha_pos n) hq
    have hrem := odometerSlowStep_tail_birkhoffAverage_le p d ha_pos ha_sum n q
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (tsum_nonneg fun k ↦ (ha_pos _).le),
      abs_of_pos (mul_pos (ha_pos n) (hd_pos n)), one_mul] at hn
    calc |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f (t n) q|
        ≤ |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
            (fun z ↦ odometerSlowStepFn (p n) (d n) (a n) (levelRectInv (p n) z)) (t n) q| +
          |∑' k : ℕ, MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
            (fun z ↦ odometerSlowStepFn (p (n + 1 + k)) (d (n + 1 + k)) (a (n + 1 + k))
              (levelRectInv (p (n + 1 + k)) z)) (t n) q| := by
          rw [hdecomp]; exact abs_add_le _ _
      _ ≤ 2 * a n * d n + ∑' k : ℕ, a (n + 1 + k) := add_le_add hmain hrem
      _ ≤ 3 * (a n * d n) := by linarith
  refine ⟨odometerSlowSeries_integrable p d ha_pos ha_sum, hmean, ⟨3, by norm_num, hO⟩, ?_, ?_⟩
  · intro ε hε
    have ha_lt : ∀ᶠ n in Filter.atTop, a n < ε / 2 :=
      (tendsto_order.mp ha_sum.tendsto_atTop_zero).2 (ε / 2) (half_pos hε)
    filter_upwards [hO, ha_lt] with n hn hna q hq
    have h3 : 3 * (a n * d n) < ε := by nlinarith [hd_pos n, hd_lt n, ha_pos n]
    exact (hn q hq).trans_lt h3
  · intro n
    obtain ⟨ht, hL_pos, hL_lt, h1, h2, _, _⟩ :=
      step_param_bounds (hp_ge2 n) (hd_pos n) (hd_lt n)
    let B_pos := Set.Ico
      ((2 : ℝ) ^ p n - ((2 : ℝ) ^ (p n - 2) - d n * (2 : ℝ) ^ (p n - 1))) ((2 : ℝ) ^ p n)
    let B_neg := Set.Ico
      ((2 : ℝ) ^ (p n - 1) - ((2 : ℝ) ^ (p n - 2) - d n * (2 : ℝ) ^ (p n - 1)))
      ((2 : ℝ) ^ (p n - 1))
    let E_pos := levelRectCoord (p n) '' (odometerRectFullDomain (p n) ∩ (Set.univ ×ˢ B_pos))
    let E_neg := levelRectCoord (p n) '' (odometerRectFullDomain (p n) ∩ (Set.univ ×ˢ B_neg))
    have hB_pos_sub : B_pos ⊆ Set.Ico 0 ((2 : ℝ) ^ p n) := fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
    have hB_neg_sub : B_neg ⊆ Set.Ico 0 ((2 : ℝ) ^ p n) :=
      fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine ⟨E_pos ∪ E_neg, ?_, ?_, ?_, ?_⟩
    · exact (measure_levelRectCoord_image_strip (p n) measurableSet_Ico hB_pos_sub).1.union
        (measure_levelRectCoord_image_strip (p n) measurableSet_Ico hB_neg_sub).1
    · rintro q (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) <;> exact (levelRectCoord_bijOn (p n)).mapsTo hz.1
    · have hdisj_E : Disjoint E_pos E_neg := by
        rw [Set.disjoint_left]
        rintro q ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hzeq⟩
        have h12 : z₂ = z₁ := (levelRectCoord_bijOn (p n)).injOn hz₂.1 hz₁.1 hzeq
        subst h12; have hlo : (2 : ℝ) ^ (p n - 1) ≤ z₂.2 := by linarith [hz₁.2.2.1]
        linarith [hz₂.2.2.2]
      rw [measure_union hdisj_E
          (measure_levelRectCoord_image_strip (p n) measurableSet_Ico hB_neg_sub).1,
        odometerSlowStep_posMaxRegion_measure (hp_ge2 n) (hd_pos n) (hd_lt n),
        odometerSlowStep_negMinRegion_measure (hp_ge2 n) (hd_pos n) (hd_lt n),
        ← ENNReal.ofReal_add (by linarith [hd_lt n]) (by linarith [hd_lt n])]
      congr 1; ring
    · intro q hqE
      have hq : q ∈ odometerPhaseFullDomain := by
        rcases hqE with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;>
          exact (levelRectCoord_bijOn (p n)).mapsTo hz.1
      have hdecomp := odometerSlowSeries_birkhoff_decomp hp0 hp_step hd_pos hd_lt ha_pos ha_sum n hq
      have hrem := odometerSlowStep_tail_birkhoffAverage_le p d ha_pos ha_sum n q
      have h2ad_pos : 0 < 2 * a n * d n :=
        mul_pos (mul_pos (by norm_num) (ha_pos n)) (hd_pos n)
      have hmain_abs : |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
          (fun z ↦ odometerSlowStepFn (p n) (d n) (a n) (levelRectInv (p n) z)) (t n) q| =
          2 * a n * d n := by
        rcases hqE with hq_pos | hq_neg
        · rw [odometerSlowStep_birkhoffAverage_eq_pos_max (hp_ge2 n) (hd_pos n) (hd_lt n)
            (ha_pos n) hq_pos, abs_of_pos h2ad_pos]
        · rw [odometerSlowStep_birkhoffAverage_eq_neg_min (hp_ge2 n) (hd_pos n) (hd_lt n)
            (ha_pos n) hq_neg, abs_neg, abs_of_pos h2ad_pos]
      have htri : |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
          (fun z ↦ odometerSlowStepFn (p n) (d n) (a n) (levelRectInv (p n) z)) (t n) q| ≤
          |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f (t n) q| +
          |∑' k : ℕ, MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
            (fun z ↦ odometerSlowStepFn (p (n + 1 + k)) (d (n + 1 + k)) (a (n + 1 + k))
              (levelRectInv (p (n + 1 + k)) z)) (t n) q| := by
        have hsub : MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
            (fun z ↦ odometerSlowStepFn (p n) (d n) (a n) (levelRectInv (p n) z)) (t n) q =
            MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f (t n) q +
            -(∑' k : ℕ, MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
              (fun z ↦ odometerSlowStepFn (p (n + 1 + k)) (d (n + 1 + k)) (a (n + 1 + k))
                (levelRectInv (p (n + 1 + k)) z)) (t n) q) := by rw [hdecomp]; ring
        rw [hsub, ← abs_neg (∑' k : ℕ, _)]
        exact abs_add_le _ _
      linarith

/-- Complementary small-value region of Section 3 (`arXiv:2601.21404`): for each `n`, on a
measurable subset `Z_n ⊆ odometerPhaseFullDomain` of measure `1 / 2 - d_n`, the level-`n`
average `A(f_n, t_n, q)` vanishes identically, so `|A(f, t_n, q)| ≤ ∑_{k = 0}^∞ a_{n + 1 + k}`
(which is `o(a_n d_n)` under the tail hypothesis of Theorem 3.1). -/
theorem odometerFlow_slow_small_region {p : ℕ → ℕ}
    (hp0 : 2 ≤ p 0) (hp_step : ∀ n, p n + 2 ≤ p (n + 1))
    {d : ℕ → ℝ} (hd_pos : ∀ n, 0 < d n) (hd_lt : ∀ n, d n < 1 / 2)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_sum : Summable a) :
    let f := fun q ↦ ∑' n : ℕ, odometerSlowStepFn (p n) (d n) (a n) (levelRectInv (p n) q)
    let t := fun n : ℕ ↦ (2 : ℝ) ^ (p n - 2)
    let μ_M := (volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))
    ∀ n : ℕ, ∃ Z : Set (ℝ × ℝ), MeasurableSet Z ∧ Z ⊆ odometerPhaseFullDomain ∧
      μ_M Z = ENNReal.ofReal (1 / 2 - d n) ∧
      ∀ q ∈ Z, |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f (t n) q| ≤
        ∑' k : ℕ, a (n + 1 + k) := by
  intro f t μ_M n
  have hp_ge2 : ∀ m : ℕ, 2 ≤ p m := fun m ↦ by
    induction m with
    | zero => exact hp0
    | succ k ih => exact le_trans ih (by have := hp_step k; omega)
  obtain ⟨ht, hL_pos, hL_lt, h1, h2, _, _⟩ :=
    step_param_bounds (hp_ge2 n) (hd_pos n) (hd_lt n)
  let B := Set.Icc (d n * (2 : ℝ) ^ (p n - 1)) ((2 : ℝ) ^ (p n - 2)) ∪
    Set.Icc ((2 : ℝ) ^ (p n - 1) + d n * (2 : ℝ) ^ (p n - 1)) (3 * (2 : ℝ) ^ (p n - 2))
  let Z := levelRectCoord (p n) '' (odometerRectFullDomain (p n) ∩ (Set.univ ×ˢ B))
  have hB_sub : B ⊆ Set.Ico 0 ((2 : ℝ) ^ p n) := by
    rintro y (hy1 | hy2)
    · exact ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
    · exact ⟨by linarith [hy2.1], by linarith [hy2.2]⟩
  refine ⟨Z, (measure_levelRectCoord_image_strip (p n)
      (measurableSet_Icc.union measurableSet_Icc) hB_sub).1, ?_,
    odometerSlowStep_zeroRegion_measure (hp_ge2 n) (hd_pos n) (hd_lt n), ?_⟩
  · rintro q ⟨z, hz, rfl⟩; exact (levelRectCoord_bijOn (p n)).mapsTo hz.1
  · intro q hqZ
    have hq : q ∈ odometerPhaseFullDomain := by
      rcases hqZ with ⟨z, hz, rfl⟩; exact (levelRectCoord_bijOn (p n)).mapsTo hz.1
    have hdecomp := odometerSlowSeries_birkhoff_decomp hp0 hp_step hd_pos hd_lt ha_pos ha_sum n hq
    have hzero := odometerSlowStep_birkhoffAverage_eq_zero
      (hp_ge2 n) (hd_pos n) (hd_lt n) (a n) hqZ
    rw [hdecomp, hzero, zero_add]
    exact odometerSlowStep_tail_birkhoffAverage_le p d ha_pos ha_sum n q

/-! ### Concrete Witness Realizing Theorem 3.1 with Divergent Fiber Norms -/

/-- Explicit sequences `p_n = (n + 1)^2 + 2`, `d_n = 1 / 4`, and `a_n = 2^{-(n + 1)^2}`
satisfying all hypotheses of Theorem 3.1 while violating condition (3) of
Theorem 2.1 (`∑_n ‖f_n‖_{∞,1} = ∞`). -/
theorem exists_odometerFlow_slow_witness :
    ∃ (p : ℕ → ℕ) (d a : ℕ → ℝ),
      2 ≤ p 0 ∧
      (∀ n, p n + 2 ≤ p (n + 1)) ∧
      (∀ n, 0 < d n ∧ d n < 1 / 2) ∧
      (∀ n, 0 < a n) ∧
      (∀ n m, n < m → (2 : ℝ) ^ (p n - 2) < d m * (2 : ℝ) ^ (p m - 1)) ∧
      Summable a ∧
      ((fun n ↦ ∑' k : ℕ, a (n + 1 + k)) =o[Filter.atTop] (fun n ↦ a n * d n)) ∧
      ¬ Summable (fun n ↦ fiberL1SupNorm (p n) (odometerSlowStepFn (p n) (d n) (a n))) := by
  let p : ℕ → ℕ := fun n ↦ (n + 1) ^ 2 + 2
  let d : ℕ → ℝ := fun _ ↦ 1 / 4
  let a : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ) ^ 2))
  have ha_pos : ∀ n, 0 < a n := fun n ↦ zpow_pos (by norm_num) _
  have ha_le_geom : ∀ n, a n ≤ ((1 : ℝ) / 2) ^ (n + 1) := fun n ↦ by
    dsimp [a]; rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    have hsq : ((n + 1 : ℕ) : ℤ) ≤ ((n + 1 : ℕ) : ℤ) ^ 2 := by nlinarith
    push_cast at hsq ⊢; linarith
  have ha_sum : Summable a := Summable.of_nonneg_of_le (fun n ↦ (ha_pos n).le) ha_le_geom
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1))
  refine ⟨p, d, a, by dsimp [p]; omega, ?_,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, ha_pos, ?_, ha_sum, ?_, ?_⟩
  · intro n; dsimp [p]
    have hsq : (n + 1 + 1) ^ 2 = (n + 1) ^ 2 + 2 * n + 3 := by ring
    omega
  · intro n m hnm; dsimp [p, d]
    have h1_le : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
    have hpm_sub : (m + 1) ^ 2 + 1 = ((m + 1) ^ 2 - 1) + 2 := by omega
    rw [hpm_sub, pow_add, ← mul_assoc, mul_comm ((1 : ℝ) / 4), mul_assoc,
      show (1 : ℝ) / 4 * (2 : ℝ) ^ (2 : ℕ) = 1 by norm_num, mul_one]
    refine pow_lt_pow_right₀ (by norm_num) ?_
    have hle_sq : (n + 1 + 1) ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hsq : (n + 1 + 1) ^ 2 = (n + 1) ^ 2 + 2 * n + 3 := by ring
    omega
  · rw [Asymptotics.isLittleO_iff]; intro c hc
    have hpow0 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have ht_zero : Tendsto (fun n : ℕ ↦ (16 : ℝ) * ((1 : ℝ) / 2) ^ (2 * n + 3)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hpow0.comp
        ((tendsto_add_atTop_nat 3).comp (tendsto_id.nsmul_atTop (by omega : 0 < 2))))
    filter_upwards [(tendsto_order.mp ht_zero).2 c hc] with n hn
    have htail_a : Summable (fun k : ℕ ↦ a (n + 1 + k)) :=
      ha_sum.comp_injective (fun _ _ h ↦ by omega)
    let r : ℝ := ((1 : ℝ) / 2) ^ (2 * n + 3)
    have hr_nn : 0 ≤ r := pow_nonneg (by norm_num) _
    have hr_lt : r < 1 / 2 := (pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) (by omega : 1 < 2 * n + 3)).trans_eq (pow_one _)
    have hterm_le : ∀ k : ℕ, a (n + 1 + k) ≤ a n * r ^ (k + 1) := fun k ↦ by
      dsimp [a, r]
      rw [show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
        ← zpow_natCast ((2 : ℝ) ^ (-1 : ℤ)) (2 * n + 3), ← zpow_mul,
        ← zpow_natCast _ (k + 1), ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      refine zpow_le_zpow_right₀ (by norm_num) ?_
      have hdiff_z : (((2 * n + 3) * (k + 1) : ℕ) : ℤ) ≤
          (((2 * (n + 1) + (k + 1)) * (k + 1) : ℕ) : ℤ) := Nat.cast_le.mpr (by nlinarith)
      have hsq : ((n + 1 + k + 1 : ℕ) : ℤ) ^ 2 =
          ((n + 1 : ℕ) : ℤ) ^ 2 + (((2 * (n + 1) + (k + 1)) * (k + 1) : ℕ) : ℤ) := by
        push_cast; ring
      push_cast at hdiff_z hsq ⊢; linarith
    have hgeom_k : Summable (fun k : ℕ ↦ a n * r ^ (k + 1)) :=
      ((summable_geometric_of_lt_one hr_nn (by linarith)).comp_injective
        (add_left_injective 1)).mul_left (a n)
    have hsum_le : ∑' k : ℕ, a (n + 1 + k) ≤ a n * (2 * r) := by
      have h1 := Summable.tsum_le_tsum hterm_le htail_a hgeom_k
      rw [tsum_mul_left] at h1
      have h2 : ∑' k : ℕ, r ^ (k + 1) ≤ 2 * r := by
        rw [show (fun k : ℕ ↦ r ^ (k + 1)) = (fun k : ℕ ↦ r * r ^ k) by ext k; ring,
          tsum_mul_left, tsum_geometric_of_lt_one hr_nn (by linarith)]
        have : 1 / 2 ≤ 1 - r := by linarith
        calc r * (1 - r)⁻¹ ≤ r * (1 / 2)⁻¹ := by gcongr
          _ = 2 * r := by norm_num; ring
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (ha_pos n).le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun k ↦ (ha_pos _).le),
      abs_of_pos (mul_pos (ha_pos n) (by norm_num : (0 : ℝ) < d n))]
    dsimp [d, r] at hsum_le hn ⊢; nlinarith [ha_pos n]
  · have hconst : (fun n : ℕ ↦ fiberL1SupNorm (p n) (odometerSlowStepFn (p n) (d n) (a n))) =
        fun _ ↦ (1 : ℝ) := by
      ext n
      rw [odometerSlowStepFn_fiberL1SupNorm_eq (by dsimp [p]; omega) (by norm_num) (by norm_num)
        (ha_pos n).le]
      dsimp [p, d, a]
      rw [show (1 : ℝ) / 4 = (2 : ℝ) ^ (-2 : ℤ) by norm_num, ← zpow_natCast, mul_assoc,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      push_cast
      rw [show -((n : ℤ) + 1) ^ 2 + (-2 + (((n : ℤ) + 1) ^ 2 + 2)) = 0 by ring, zpow_zero]
    rw [hconst]; intro hsum
    exact absurd (tendsto_nhds_unique hsum.tendsto_atTop_zero tendsto_const_nhds) one_ne_zero.symm

/-- Direct instantiation of `odometerFlow_slow_convergence` on the explicit witness sequences
from `exists_odometerFlow_slow_witness` whose fiber `L^1`-sup norms diverge. -/
theorem odometerFlow_slow_witness_instantiated :
    ∃ (p : ℕ → ℕ) (d a : ℕ → ℝ),
      let f := fun q ↦ ∑' n : ℕ, odometerSlowStepFn (p n) (d n) (a n) (levelRectInv (p n) q)
      let t := fun n : ℕ ↦ (2 : ℝ) ^ (p n - 2)
      let μ_M := (volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))
      (¬ Summable (fun n ↦ fiberL1SupNorm (p n) (odometerSlowStepFn (p n) (d n) (a n)))) ∧
      Integrable f μ_M ∧
      (∫ q, f q ∂μ_M = 0) ∧
      (∃ C > 0, ∀ᶠ n in Filter.atTop, ∀ q ∈ odometerPhaseFullDomain,
        |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f (t n) q| ≤ C * (a n * d n)) ∧
      (∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ q ∈ odometerPhaseFullDomain,
        |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f (t n) q| < ε) ∧
      (∀ n : ℕ, ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧ E ⊆ odometerPhaseFullDomain ∧
        μ_M E = ENNReal.ofReal (1 / 2 - d n) ∧
        ∀ q ∈ E, 2 * a n * d n - ∑' k : ℕ, a (n + 1 + k) ≤
          |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f (t n) q|) := by
  obtain ⟨p, d, a, hp0, hp_step, hd, ha_pos, _, ha_sum, htail, hnot_sum⟩ :=
    exists_odometerFlow_slow_witness
  exact ⟨p, d, a, hnot_sum, odometerFlow_slow_convergence hp0 hp_step
    (fun n ↦ (hd n).1) (fun n ↦ (hd n).2) ha_pos ha_sum htail⟩

private lemma nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ']
    omega

private lemma exists_two_pow_growth_step (k₀ : ℕ) (B₁ B₂ c₂ B₃ c₃ : ℝ)
    (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    ∃ M : ℕ, k₀ ≤ M ∧
      B₁ ≤ (2 : ℝ) ^ (M - 2) ∧
      B₂ < c₂ * (2 : ℝ) ^ (M - 1) ∧
      B₃ ≤ c₃ * (2 : ℝ) ^ M := by
  let B : ℝ := max (max B₁ (B₂ / c₂ + 1)) (B₃ / c₃)
  let N : ℕ := ⌈max B 0⌉₊
  refine ⟨max k₀ N + 2, by omega, ?_, ?_, ?_⟩
  · have hN_le : N ≤ max k₀ N + 2 - 2 := by omega
    have hB_le_N : B ≤ (max k₀ N + 2 - 2 : ℕ) :=
      (le_max_left B 0).trans ((Nat.le_ceil (max B 0)).trans (Nat.cast_le.mpr hN_le))
    have hN_lt_pow : ((max k₀ N + 2 - 2 : ℕ) : ℝ) < (2 : ℝ) ^ (max k₀ N + 2 - 2) := by
      exact_mod_cast nat_lt_two_pow (max k₀ N + 2 - 2)
    exact (le_max_left _ _).trans ((le_max_left _ _).trans (hB_le_N.trans hN_lt_pow.le))
  · have hN_le : N ≤ max k₀ N + 2 - 2 := by omega
    have hB_le_N : B ≤ (max k₀ N + 2 - 2 : ℕ) :=
      (le_max_left B 0).trans ((Nat.le_ceil (max B 0)).trans (Nat.cast_le.mpr hN_le))
    have hN_lt_pow : ((max k₀ N + 2 - 2 : ℕ) : ℝ) < (2 : ℝ) ^ (max k₀ N + 2 - 2) := by
      exact_mod_cast nat_lt_two_pow (max k₀ N + 2 - 2)
    have hpow_le : (2 : ℝ) ^ (max k₀ N + 2 - 2) ≤ (2 : ℝ) ^ (max k₀ N + 2 - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : B₂ / c₂ < (2 : ℝ) ^ (max k₀ N + 2 - 1) := by
      have h1 : B₂ / c₂ + 1 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    rw [mul_comm]
    exact (div_lt_iff₀ hc₂).mp hdiv
  · have hN_le : N ≤ max k₀ N + 2 - 2 := by omega
    have hB_le_N : B ≤ (max k₀ N + 2 - 2 : ℕ) :=
      (le_max_left B 0).trans ((Nat.le_ceil (max B 0)).trans (Nat.cast_le.mpr hN_le))
    have hN_lt_pow : ((max k₀ N + 2 - 2 : ℕ) : ℝ) < (2 : ℝ) ^ (max k₀ N + 2 - 2) := by
      exact_mod_cast nat_lt_two_pow (max k₀ N + 2 - 2)
    have hpow_le : (2 : ℝ) ^ (max k₀ N + 2 - 2) ≤ (2 : ℝ) ^ (max k₀ N + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : B₃ / c₃ ≤ (2 : ℝ) ^ (max k₀ N + 2) :=
      (le_max_right _ _).trans (hB_le_N.trans (hN_lt_pow.le.trans hpow_le))
    rw [mul_comm]
    exact (div_le_iff₀ hc₃).mp hdiv

/-- For any prescribed parameter sequences `d_n ∈ (0, 1/2)` and `a_n > 0` with `∑ a_n < ∞` and
`∑_{m > n} a_m = o(a_n d_n)`, and any desired growth sequence `T_n`, there exists a sequence `p_n`
increasing rapidly enough that `p 0 ≥ 2`, `p_{n+1} ≥ p_n + 2`, `t_n = 2^{p_n - 2} ≥ T_n`,
`2^{p_n - 2} < d_m 2^{p_m - 1}` for all `m > n`, `∑_n ‖f_n‖_{∞,1} = ∞`, and the resulting
observable `f` satisfies all conclusions of `odometerFlow_slow_convergence` (integrability, zero
mean, uniform `O(a_n d_n)` bound, uniform convergence to `0`, and lower-bound sets `E` of measure
`1/2 - d_n`). -/
theorem exists_odometerFlow_slow_for_rates {d a : ℕ → ℝ}
    (hd_pos : ∀ n, 0 < d n) (hd_lt : ∀ n, d n < 1 / 2)
    (ha_pos : ∀ n, 0 < a n) (ha_sum : Summable a)
    (htail : (fun n ↦ ∑' k : ℕ, a (n + 1 + k)) =o[Filter.atTop] (fun n ↦ a n * d n))
    (T : ℕ → ℝ) :
    ∃ p : ℕ → ℕ,
      let f := fun q ↦ ∑' n : ℕ, odometerSlowStepFn (p n) (d n) (a n) (levelRectInv (p n) q)
      let t := fun n : ℕ ↦ (2 : ℝ) ^ (p n - 2)
      let μ_M := (volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))
      2 ≤ p 0 ∧
      (∀ n, p n + 2 ≤ p (n + 1)) ∧
      (∀ n, T n ≤ (2 : ℝ) ^ (p n - 2)) ∧
      (∀ n m, n < m → (2 : ℝ) ^ (p n - 2) < d m * (2 : ℝ) ^ (p m - 1)) ∧
      (¬ Summable (fun n ↦ fiberL1SupNorm (p n) (odometerSlowStepFn (p n) (d n) (a n)))) ∧
      Integrable f μ_M ∧ (∫ q, f q ∂μ_M = 0) ∧
      (∃ C > 0, ∀ᶠ n in atTop, ∀ q ∈ odometerPhaseFullDomain,
        |flowBirkhoffAverage odometerSpecialFlow f (t n) q| ≤ C * (a n * d n)) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ q ∈ odometerPhaseFullDomain,
        |flowBirkhoffAverage odometerSpecialFlow f (t n) q| < ε) ∧
      (∀ n : ℕ, ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧ E ⊆ odometerPhaseFullDomain ∧
        μ_M E = ENNReal.ofReal (1 / 2 - d n) ∧
        ∀ q ∈ E, 2 * a n * d n - ∑' k : ℕ, a (n + 1 + k) ≤
          |flowBirkhoffAverage odometerSpecialFlow f (t n) q|) := by
  have h0_ex := exists_two_pow_growth_step 2 (T 0) 0 (d 0) 1 (a 0 * d 0)
    (hd_pos 0) (mul_pos (ha_pos 0) (hd_pos 0))
  have hstep_ex : ∀ (n k : ℕ), ∃ M : ℕ, k + 2 ≤ M ∧
      T (n + 1) ≤ (2 : ℝ) ^ (M - 2) ∧
      (2 : ℝ) ^ (k - 2) < d (n + 1) * (2 : ℝ) ^ (M - 1) ∧
      1 ≤ a (n + 1) * d (n + 1) * (2 : ℝ) ^ M := fun n k ↦
    exists_two_pow_growth_step (k + 2) (T (n + 1)) ((2 : ℝ) ^ (k - 2)) (d (n + 1)) 1
      (a (n + 1) * d (n + 1)) (hd_pos (n + 1)) (mul_pos (ha_pos (n + 1)) (hd_pos (n + 1)))
  let p : ℕ → ℕ := Nat.rec (Classical.choose h0_ex) (fun n pn ↦ Classical.choose (hstep_ex n pn))
  have hp0 : 2 ≤ p 0 := (Classical.choose_spec h0_ex).1
  have hp_step : ∀ n, p n + 2 ≤ p (n + 1) := fun n ↦ (Classical.choose_spec (hstep_ex n (p n))).1
  have hp_ge2 : ∀ n, 2 ≤ p n := fun n ↦ by
    induction n with
    | zero => exact hp0
    | succ k ih => exact le_trans ih (by have := hp_step k; omega)
  have hp_T : ∀ n, T n ≤ (2 : ℝ) ^ (p n - 2) := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec h0_ex).2.1
    | succ k => exact (Classical.choose_spec (hstep_ex k (p k))).2.1
  have hp_one_step : ∀ n, (2 : ℝ) ^ (p n - 2) < d (n + 1) * (2 : ℝ) ^ (p (n + 1) - 1) :=
    fun n ↦ (Classical.choose_spec (hstep_ex n (p n))).2.2.1
  have hp_norm_ge : ∀ n, 1 ≤ a n * d n * (2 : ℝ) ^ (p n) := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec h0_ex).2.2.2
    | succ k => exact (Classical.choose_spec (hstep_ex k (p k))).2.2.2
  refine ⟨p, hp0, hp_step, hp_T, ?_, ?_,
    odometerFlow_slow_convergence hp0 hp_step hd_pos hd_lt ha_pos ha_sum htail⟩
  · intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have hle : (2 : ℝ) ^ (p n - 2) ≤ (2 : ℝ) ^ (p (n + k) - 2) := by
      refine pow_le_pow_right₀ (by norm_num) ?_
      have hmono : ∀ j : ℕ, p n ≤ p (n + j) := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [← Nat.add_assoc]
          exact le_trans ih (by have := hp_step (n + j); omega)
      have := hmono k
      omega
    exact lt_of_le_of_lt hle (hp_one_step (n + k))
  · intro hsum
    have htend := hsum.tendsto_atTop_zero
    have hlt1 : ∀ᶠ n in Filter.atTop,
        fiberL1SupNorm (p n) (odometerSlowStepFn (p n) (d n) (a n)) < 1 :=
      (tendsto_order.mp htend).2 1 zero_lt_one
    obtain ⟨n, hn⟩ := hlt1.exists
    rw [odometerSlowStepFn_fiberL1SupNorm_eq (hp_ge2 n) (hd_pos n) (hd_lt n) (ha_pos n).le] at hn
    linarith [hp_norm_ge n]

end Papers.arxiv_2601_21404
