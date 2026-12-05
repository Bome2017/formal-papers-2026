module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Valyou, Jeremy Brandman, Sanghyun
   Lee, "Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi
   approach", arXiv:2607.03407 (v1), https://arxiv.org/abs/2607.03407v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03407.TransportModel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear-in-Time Spatially Constant Current Analytical Solution

Formalization of the analytical reachability-time formula, Jensen-inequality upper bound, optimal
constant propulsion law, global time-optimality, uniqueness, and convergence-test current from
Section 4.1 (`\label{sec:num_conv}`, `\eqref{eq:analytic_sol}`) and Appendix A (`\label{sec:app}`,
Eqs. (24)–(35)) of Jonathan Valyou, Jeremy Brandman, and Sanghyun Lee,
*Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi approach*
(`arXiv:2607.03407v1`,
`SpringerJournal/revision_v1_nocolor_nocomments.tex`),
verified under standard Lean axioms.

## Main declarations

- **Current & formulas**: `linearInTimeCurrent` (`_def`, `_apply`, `_spatial_indep`,
  `continuous_linearInTimeCurrent`), `linearInTimeImplicitDenominator` (`_def`, `_apply`,
  `_pos_of_norm_lt`), `linearInTimeReachDist` (`_def`, `_apply`, `_eq_mul_denominator`),
  `linearInTime_sq_eq`, `linearInTime_radicand_eq`.
- **Concavity & Jensen bound**: `strictConcaveOn_sqrt_sq_sub_sq`, `concaveOn_sqrt_sq_sub_sq`,
  `linearInTime_abs_avg_second_le`, `linearInTime_travelTime_le`.
- **Optimal propulsion & optimality**: `linearInTimeOptPropulsion` (`_def`, `_apply`,
  `norm_linearInTimeOptPropulsion`), `linearInTimeOptTraj` (`_def`, `_apply`, `_zero`,
  `hasDerivAt_linearInTimeOptTraj`), `linearInTime_optimal_control_attains`,
  `linearInTime_optimal_time_le`, `linearInTime_implicitTime_unique`.
- **Example 1 & errata witnesses**: `example1VTilde` (`_def`, `_apply`), `example1LinearCurrent`
  (`_def`, `_apply`, `_eq_decimal`), `example1_implicitDenominator_eq`, `example1_reachDist_eq`,
  `example1_norm_lt_one`, `example1_witness`, `linearInTime_signErratum_witness`,
  `linearInTime_parenthesesErratum_witness`.

## Source correspondence

Anchored to `SpringerJournal/revision_v1_nocolor_nocomments.tex`
(`arXiv:2607.03407v1`):
- Section 4.1 (`\label{sec:num_conv}`, lines 988–1014, `\eqref{eq:analytic_sol}`):
  `example1VTilde`, `example1LinearCurrent`, `example1_norm_lt_one`, `example1_witness`.
- Appendix A (`\label{sec:app}`, lines 1727–1803, Eqs. (24)–(35)): `linearInTimeCurrent`,
  `linearInTimeImplicitDenominator`, `linearInTimeReachDist`, `linearInTime_abs_avg_second_le`,
  `linearInTime_travelTime_le`, `linearInTimeOptPropulsion`, `linearInTimeOptTraj`,
  `linearInTime_optimal_control_attains`, `linearInTime_optimal_time_le`,
  `linearInTime_implicitTime_unique`.

## Formalization Notes

- **Radical cross-term sign discrepancy** (Section 4.1 line 1010; Appendix A lines 1789, 1795,
  1801): expanding `s_{max}^2 - (-T^* \tilde{v}_c^{(2)} / 2 - \hat{v}_c^{(2)})^2` yields
  `- T^* \tilde{v}_c^{(2)} \hat{v}_c^{(2)}` rather than `+`; for Example 1 (`\hat{\bv}_c = 0`),
  the cross-term vanishes (`linearInTime_radicand_eq`, `linearInTime_signErratum_witness`).
- **Missing outer parentheses on `T^*`** (Appendix A line 1795): `T^*` multiplies the full sum
  `√(...) + T^* \tilde{v}_c^{(1)} / 2 + \hat{v}_c^{(1)}`, not only the radical
  (`linearInTime_parenthesesErratum_witness`).
- **Stray trailing equality** (Section 4.1 line 1010): appends `= t \tilde{\bv}_c + \hat{\bv}_c`
  at the end of the display equation.
-/

public section

namespace Papers.arxiv_2607_03407

open MeasureTheory Set

/-! ### 1. Linear-in-time current and analytical reachability formulas -/

section LinearInTimeDefs

/-- Linear-in-time spatially constant ocean current `vc(x, t) = t • vTilde + vHat`. -/
noncomputable def linearInTimeCurrent (vTilde vHat : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ t ↦ t • vTilde + vHat
/-- Definitional unfolding of `Papers.arxiv_2607_03407.linearInTimeCurrent`. -/
theorem linearInTimeCurrent_def (vTilde vHat x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    linearInTimeCurrent vTilde vHat x t = t • vTilde + vHat := by rfl
/-- Evaluation formula for `Papers.arxiv_2607_03407.linearInTimeCurrent`. -/
@[simp, grind =] lemma linearInTimeCurrent_apply (vTilde vHat x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : linearInTimeCurrent vTilde vHat x t = t • vTilde + vHat := by rfl

/-- Spatial independence of `Papers.arxiv_2607_03407.linearInTimeCurrent`. -/
theorem linearInTimeCurrent_spatial_indep (vTilde vHat x x' : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    linearInTimeCurrent vTilde vHat x t = linearInTimeCurrent vTilde vHat x' t := by rfl

/-- Continuity in time of `Papers.arxiv_2607_03407.linearInTimeCurrent`. -/
@[continuity, fun_prop]
theorem continuous_linearInTimeCurrent (vTilde vHat x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun t ↦ linearInTimeCurrent vTilde vHat x t) := by
  simp only [linearInTimeCurrent_apply]; fun_prop

/-- Denominator in the repaired implicit travel-time equation for a linear-in-time spatially
constant current: `√(sMax ^ 2 - (T * vTilde 1 / 2 + vHat 1) ^ 2) + T * vTilde 0 / 2 + vHat 0`. -/
noncomputable def linearInTimeImplicitDenominator
    (vTilde vHat : EuclideanSpace ℝ (Fin 2)) (sMax T : ℝ) : ℝ :=
  Real.sqrt (sMax ^ 2 - (T * vTilde 1 / 2 + vHat 1) ^ 2) + T * vTilde 0 / 2 + vHat 0
/-- Definitional unfolding of `Papers.arxiv_2607_03407.linearInTimeImplicitDenominator`. -/
theorem linearInTimeImplicitDenominator_def (vTilde vHat : EuclideanSpace ℝ (Fin 2)) (sMax T : ℝ) :
    linearInTimeImplicitDenominator vTilde vHat sMax T =
      Real.sqrt (sMax ^ 2 - (T * vTilde 1 / 2 + vHat 1) ^ 2) + T * vTilde 0 / 2 + vHat 0 := by rfl
/-- Evaluation formula for `Papers.arxiv_2607_03407.linearInTimeImplicitDenominator`. -/
@[simp, grind =] lemma linearInTimeImplicitDenominator_apply
    (vTilde vHat : EuclideanSpace ℝ (Fin 2)) (sMax T : ℝ) :
    linearInTimeImplicitDenominator vTilde vHat sMax T =
      Real.sqrt (sMax ^ 2 - (T * vTilde 1 / 2 + vHat 1) ^ 2) + T * vTilde 0 / 2 + vHat 0 := by rfl

/-- Maximum horizontal displacement along the first coordinate axis reachable in time `T` from
the origin under propulsion speed bound `sMax` and linear-in-time current `t • vTilde + vHat`. -/
noncomputable def linearInTimeReachDist
    (vTilde vHat : EuclideanSpace ℝ (Fin 2)) (sMax T : ℝ) : ℝ :=
  T * (Real.sqrt (sMax ^ 2 - (T * vTilde 1 / 2 + vHat 1) ^ 2) + T * vTilde 0 / 2 + vHat 0)
/-- Definitional unfolding of `Papers.arxiv_2607_03407.linearInTimeReachDist`. -/
theorem linearInTimeReachDist_def (vTilde vHat : EuclideanSpace ℝ (Fin 2)) (sMax T : ℝ) :
    linearInTimeReachDist vTilde vHat sMax T =
      T * (Real.sqrt (sMax ^ 2 - (T * vTilde 1 / 2 + vHat 1) ^ 2) +
        T * vTilde 0 / 2 + vHat 0) := by rfl
/-- Evaluation formula for `Papers.arxiv_2607_03407.linearInTimeReachDist`. -/
@[simp, grind =] lemma linearInTimeReachDist_apply
    (vTilde vHat : EuclideanSpace ℝ (Fin 2)) (sMax T : ℝ) :
    linearInTimeReachDist vTilde vHat sMax T =
      T * (Real.sqrt (sMax ^ 2 - (T * vTilde 1 / 2 + vHat 1) ^ 2) +
        T * vTilde 0 / 2 + vHat 0) := by rfl

/-- Product form relating `Papers.arxiv_2607_03407.linearInTimeReachDist` and
`Papers.arxiv_2607_03407.linearInTimeImplicitDenominator`. -/
theorem linearInTimeReachDist_eq_mul_denominator (vTilde vHat : EuclideanSpace ℝ (Fin 2))
    (sMax T : ℝ) : linearInTimeReachDist vTilde vHat sMax T =
      T * linearInTimeImplicitDenominator vTilde vHat sMax T := by rfl

/-- Quadratic expansion of `(T * vTilde 1 / 2 + vHat 1) ^ 2`. -/
theorem linearInTime_sq_eq (vTilde vHat : EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    (T * vTilde 1 / 2 + vHat 1) ^ 2 =
      (T * vTilde 1) ^ 2 / 4 + T * vTilde 1 * vHat 1 + vHat 1 ^ 2 := by ring

/-- Exact expanded radicand inside `Papers.arxiv_2607_03407.linearInTimeImplicitDenominator`,
verifying the `- T * vTilde 1 * vHat 1` sign of the cross-term. -/
theorem linearInTime_radicand_eq (vTilde vHat : EuclideanSpace ℝ (Fin 2)) (sMax T : ℝ) :
    sMax ^ 2 - (T * vTilde 1 / 2 + vHat 1) ^ 2 =
      sMax ^ 2 - (T * vTilde 1) ^ 2 / 4 - T * vTilde 1 * vHat 1 - vHat 1 ^ 2 := by ring

private lemma abs_coord_le_norm (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  have hsq : v i ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [euclid2_norm_sq_eq]; fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg v)] using Real.sqrt_le_sqrt hsq

/-- Positivity of `Papers.arxiv_2607_03407.linearInTimeImplicitDenominator` and strict
subcriticality of the average vertical current whenever `0 ≤ T` and
`‖linearInTimeCurrent vTilde vHat 0 t‖ < sMax` throughout `[0, T]`. -/
theorem linearInTimeImplicitDenominator_pos_of_norm_lt
    {vTilde vHat : EuclideanSpace ℝ (Fin 2)} {sMax T : ℝ} (hT : 0 ≤ T)
    (hvc : ∀ t ∈ Set.Icc 0 T, ‖linearInTimeCurrent vTilde vHat 0 t‖ < sMax) :
    |T * vTilde 1 / 2 + vHat 1| < sMax ∧
      0 < linearInTimeImplicitDenominator vTilde vHat sMax T := by
  have hmid := hvc (T / 2) ⟨by linarith, by linarith⟩
  have hnorm := sq_lt_sq'
    (by linarith [norm_nonneg (linearInTimeCurrent vTilde vHat 0 (T / 2))]) hmid
  rw [euclid2_norm_sq_eq] at hnorm
  simp only [linearInTimeCurrent_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    div_mul_eq_mul_div] at hnorm
  have h1_abs : |T * vTilde 1 / 2 + vHat 1| < sMax := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq ((norm_nonneg _).trans hmid.le)] using
      Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_nonneg (T * vTilde 0 / 2 + vHat 0)] :
        (T * vTilde 1 / 2 + vHat 1) ^ 2 < sMax ^ 2)
  have h0_sqrt : -(T * vTilde 0 / 2 + vHat 0) <
      Real.sqrt (sMax ^ 2 - (T * vTilde 1 / 2 + vHat 1) ^ 2) := (le_abs_self _).trans_lt <| by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  rw [linearInTimeImplicitDenominator_apply]; exact ⟨h1_abs, by linarith⟩

end LinearInTimeDefs

/-! ### 2. Concavity and Jensen upper bound for travel distance -/

section ConcavityAndJensen

/-- For `0 < sMax`, `z ↦ √(sMax ^ 2 - z ^ 2)` is strictly concave on `[-sMax, sMax]`. -/
theorem strictConcaveOn_sqrt_sq_sub_sq {sMax : ℝ} (hs : 0 < sMax) :
    StrictConcaveOn ℝ (Set.Icc (-sMax) sMax) (fun z ↦ Real.sqrt (sMax ^ 2 - z ^ 2)) := by
  let g : ℝ → ℝ := fun z ↦ Real.sqrt (sMax ^ 2 - z ^ 2)
  let g' : ℝ → ℝ := fun z ↦ -z / Real.sqrt (sMax ^ 2 - z ^ 2)
  let g'' : ℝ → ℝ := fun z ↦ -(sMax ^ 2) / Real.sqrt (sMax ^ 2 - z ^ 2) ^ 3
  have hpos_rad : ∀ z ∈ Set.Ioo (-sMax) sMax, 0 < sMax ^ 2 - z ^ 2 := fun z hz ↦ by
    linarith [sq_lt_sq' hz.1 hz.2]
  have hg_deriv : ∀ z ∈ Set.Ioo (-sMax) sMax, HasDerivAt g (g' z) z := fun z hz ↦ by
    have hrad : HasDerivAt (fun w : ℝ ↦ sMax ^ 2 - w ^ 2) (-2 * z) z := by
      convert (hasDerivAt_const z (sMax ^ 2)).fun_sub (hasDerivAt_pow 2 z) using 1; ring
    convert hrad.sqrt (hpos_rad z hz).ne' using 1; simp only [g']; ring
  have hg'_deriv : ∀ z ∈ Set.Ioo (-sMax) sMax, HasDerivAt g' (g'' z) z := fun z hz ↦ by
    have hpos_r := hpos_rad z hz; have hpos_s := Real.sqrt_pos.mpr hpos_r
    convert HasDerivAt.fun_div ((hasDerivAt_id' z).fun_neg) (hg_deriv z hz) hpos_s.ne' using 1
    simp only [g, g', g'']; field_simp [hpos_s.ne']; rw [Real.sq_sqrt hpos_r.le]; ring
  refine strictConcaveOn_of_deriv2_neg (convex_Icc (-sMax) sMax)
    (Continuous.sqrt (continuous_const.sub (continuous_pow 2))).continuousOn fun z hz ↦ ?_
  rw [interior_Icc] at hz
  have hd2 := (hg'_deriv z hz).congr_of_eventuallyEq (Filter.eventually_of_mem
    (isOpen_Ioo.mem_nhds hz) fun w hw ↦ (hg_deriv w hw).deriv)
  change deriv (deriv g) z < 0; rw [hd2.deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hs))
    (pow_pos (Real.sqrt_pos.mpr (hpos_rad z hz)) 3)

/-- For `0 < sMax`, `z ↦ √(sMax ^ 2 - z ^ 2)` is concave on `[-sMax, sMax]`. -/
theorem concaveOn_sqrt_sq_sub_sq {sMax : ℝ} (hs : 0 < sMax) :
    ConcaveOn ℝ (Set.Icc (-sMax) sMax) (fun z ↦ Real.sqrt (sMax ^ 2 - z ^ 2)) :=
  (strictConcaveOn_sqrt_sq_sub_sq hs).concaveOn

private lemma intervalIntegrable_coord {a b : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : IntervalIntegrable f volume a b) (i : Fin 2) :
    IntervalIntegrable (fun t ↦ f t i) volume a b :=
  ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hf.1,
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hf.2⟩

private lemma intervalIntegral_coord {a b : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : IntervalIntegrable f volume a b) (i : Fin 2) :
    ∫ t in a..b, f t i = (∫ t in a..b, f t) i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hf

private lemma integral_linearInTimeCurrent_coord
    (vTilde vHat x : EuclideanSpace ℝ (Fin 2)) (T : ℝ) (i : Fin 2) :
    ∫ t in (0 : ℝ)..T, linearInTimeCurrent vTilde vHat x t i =
      T ^ 2 * vTilde i / 2 + T * vHat i := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun τ ↦ (τ ^ 2 / 2) * vTilde i + τ * vHat i)
        (linearInTimeCurrent vTilde vHat x t i) t := fun t _ ↦ by
    have h1 := (by convert ((hasDerivAt_pow 2 t).div_const 2).mul_const (vTilde i) using 1; ring :
      HasDerivAt (fun τ : ℝ ↦ (τ ^ 2 / 2) * vTilde i) (t * vTilde i) t)
    simpa only [linearInTimeCurrent_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      one_mul] using h1.fun_add ((hasDerivAt_id' t).mul_const (vHat i))
  have hint := intervalIntegrable_coord
    ((continuous_linearInTimeCurrent vTilde vHat x).intervalIntegrable (μ := volume) 0 T) i
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring

private lemma isUUVTransportOn_linear_integral
    {vTilde vHat : EuclideanSpace ℝ (Fin 2)} {sMax T : ℝ} {y vw : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsUUVTransportOn (linearInTimeCurrent vTilde vHat) sMax 0 T y vw)
    (hvw : ContinuousOn vw (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, (vw t + linearInTimeCurrent vTilde vHat 0 t) = y T := by
  have hint : IntervalIntegrable (fun t ↦ vw t + linearInTimeCurrent vTilde vHat 0 t)
      volume 0 T :=
    (hvw.add (continuous_linearInTimeCurrent vTilde vHat
      0).continuousOn).intervalIntegrable_of_Icc hy.tf_pos.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.tf_pos.le hy.continuousOn
    (fun t ht ↦ by simpa only [linearInTimeCurrent_apply] using hy.hasDerivAt ht) hint
  rwa [hy.initial, sub_zero] at hftc

private lemma linear_coord_integrals_of_sum
    {vTilde vHat : EuclideanSpace ℝ (Fin 2)} {l T : ℝ} {vw : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hvw_int : IntervalIntegrable vw volume 0 T)
    (hsum : ∫ t in (0 : ℝ)..T, (vw t + linearInTimeCurrent vTilde vHat 0 t) =
      WithLp.toLp 2 ![l, 0]) :
    ∫ t in (0 : ℝ)..T, vw t 0 = l - (T ^ 2 * vTilde 0 / 2 + T * vHat 0) ∧
      ∫ t in (0 : ℝ)..T, vw t 1 = -(T ^ 2 * vTilde 1 / 2 + T * vHat 1) := by
  have hvc_int : IntervalIntegrable (fun t ↦ linearInTimeCurrent vTilde vHat 0 t) volume 0 T :=
    (continuous_linearInTimeCurrent vTilde vHat 0).intervalIntegrable 0 T
  have hcoord : ∀ i : Fin 2,
      (∫ t in (0 : ℝ)..T, vw t i) + (T ^ 2 * vTilde i / 2 + T * vHat i) = ![l, 0] i := fun i ↦ by
    have hsplit : (∫ t in (0 : ℝ)..T, vw t i) +
        (∫ t in (0 : ℝ)..T, linearInTimeCurrent vTilde vHat 0 t i) = ![l, 0] i := by
      rw [← intervalIntegral.integral_add (intervalIntegrable_coord hvw_int i)
        (intervalIntegrable_coord hvc_int i)]
      simpa only [PiLp.add_apply] using (intervalIntegral_coord (hvw_int.add hvc_int) i).trans
        (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u i) hsum)
    rwa [integral_linearInTimeCurrent_coord] at hsplit
  have h0 := hcoord 0; have h1 := hcoord 1
  simp only [Matrix.cons_val_zero] at h0
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
  exact ⟨by linarith, by linarith⟩

/-- For an admissible transport trajectory reaching `(l, 0)` at time `T` with continuous
propulsion `vw` bounded by `sMax`, the average second-component current satisfies
`|T * vTilde 1 / 2 + vHat 1| ≤ sMax`. -/
theorem linearInTime_abs_avg_second_le
    {vTilde vHat : EuclideanSpace ℝ (Fin 2)} {sMax l T : ℝ}
    {y vw : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsUUVTransportOn (linearInTimeCurrent vTilde vHat) sMax 0 T y vw)
    (hvw : ContinuousOn vw (Set.Icc 0 T)) (hyT : y T = WithLp.toLp 2 ![l, 0]) :
    |T * vTilde 1 / 2 + vHat 1| ≤ sMax := by
  have hT := hy.tf_pos
  have hvw_int : IntervalIntegrable vw volume 0 T := hvw.intervalIntegrable_of_Icc hT.le
  have hsum := isUUVTransportOn_linear_integral hy hvw; rw [hyT] at hsum
  have havg := (linear_coord_integrals_of_sum hvw_int hsum).2
  have habs_int : |∫ t in (0 : ℝ)..T, vw t 1| ≤ T * sMax :=
    (intervalIntegral.abs_integral_le_integral_abs hT.le).trans
      ((intervalIntegral.integral_mono_on hT.le (intervalIntegrable_coord hvw_int 1).abs
        (intervalIntegrable_const (μ := volume)) fun t ht ↦
          (abs_coord_le_norm (vw t) 1).trans (hy.norm_vw_le ht)).trans_eq
        (by simp [intervalIntegral.integral_const]))
  rw [havg, abs_neg, show T ^ 2 * vTilde 1 / 2 + T * vHat 1 = T * (T * vTilde 1 / 2 + vHat 1)
    by ring, abs_mul, abs_of_pos hT] at habs_int
  exact le_of_mul_le_mul_left habs_int hT

private lemma jensen_sqrt_integral_le
    {vTilde vHat : EuclideanSpace ℝ (Fin 2)} {sMax T : ℝ} (hsMax : 0 < sMax) (hT : 0 < T)
    {f : ℝ → ℝ} (hf_int : IntervalIntegrable f volume 0 T)
    (hf_bound : ∀ t ∈ Set.Icc 0 T, |f t| ≤ sMax)
    (havg : ∫ t in (0 : ℝ)..T, f t = -(T ^ 2 * vTilde 1 / 2 + T * vHat 1)) :
    ∫ t in (0 : ℝ)..T, Real.sqrt (sMax ^ 2 - f t ^ 2) ≤
      T * Real.sqrt (sMax ^ 2 - (T * vTilde 1 / 2 + vHat 1) ^ 2) := by
  let g : ℝ → ℝ := fun z ↦ Real.sqrt (sMax ^ 2 - z ^ 2)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hIoc_ne_top : volume (Set.Ioc (0 : ℝ) T) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hf_int_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hf_int
  have hjensen : ⨍ t in (0 : ℝ)..T, g (f t) ≤ g (⨍ t in (0 : ℝ)..T, f t) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hIoc_ne_top.lt_top⟩
    have : NeZero (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
      ⟨by rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioc, sub_zero, ENNReal.ofReal_eq_zero]
          linarith⟩
    simpa only [uIoc_of_le hT.le] using (concaveOn_sqrt_sq_sub_sq hsMax).le_map_average
      hg_cont.continuousOn isClosed_Icc ((ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun t ht ↦ abs_le.mp (hf_bound t (Ioc_subset_Icc_self ht)))) hf_int_on
      ((integrableOn_const (C := sMax) hIoc_ne_top).mono'
        (hg_cont.comp_aestronglyMeasurable hf_int_on.aestronglyMeasurable) <|
        (ae_restrict_iff' measurableSet_Ioc).mpr <| ae_of_all _ fun t _ ↦ by
          rw [Function.comp_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans_eq (Real.sqrt_sq hsMax.le))
  rw [interval_average_eq_div, interval_average_eq_div, sub_zero] at hjensen
  have havg_sq : ((∫ t in (0 : ℝ)..T, f t) / T) ^ 2 = (T * vTilde 1 / 2 + vHat 1) ^ 2 := by
    rw [havg]; field_simp [hT.ne']
  calc
    ∫ t in (0 : ℝ)..T, Real.sqrt (sMax ^ 2 - f t ^ 2) =
        T * ((∫ t in (0 : ℝ)..T, g (f t)) / T) := by dsimp only [g]; field_simp [hT.ne']
    _ ≤ T * g ((∫ t in (0 : ℝ)..T, f t) / T) := mul_le_mul_of_nonneg_left hjensen hT.le
    _ = T * Real.sqrt (sMax ^ 2 - (T * vTilde 1 / 2 + vHat 1) ^ 2) := by
        dsimp only [g]; rw [havg_sq]

private lemma coord0_le_sqrt_of_norm_le {sMax : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ ≤ sMax) : v 0 ≤ Real.sqrt (sMax ^ 2 - v 1 ^ 2) := by
  have hnorm := sq_le_sq' (by linarith [norm_nonneg v]) hv; rw [euclid2_norm_sq_eq] at hnorm
  exact (le_abs_self _).trans <| by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)

/-- Repaired reachability-distance upper bound: any admissible trajectory `(y, vw)` for
`Papers.arxiv_2607_03407.linearInTimeCurrent vTilde vHat` with `0 < sMax`, continuous
propulsion `vw` on `[0, T]`, and terminal position `(l, 0)` at time `T` satisfies
`l ≤ Papers.arxiv_2607_03407.linearInTimeReachDist vTilde vHat sMax T`. -/
theorem linearInTime_travelTime_le
    {vTilde vHat : EuclideanSpace ℝ (Fin 2)} {sMax l T : ℝ}
    (hsMax : 0 < sMax) {y vw : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsUUVTransportOn (linearInTimeCurrent vTilde vHat) sMax 0 T y vw)
    (hvw : ContinuousOn vw (Set.Icc 0 T)) (hyT : y T = WithLp.toLp 2 ![l, 0]) :
    l ≤ linearInTimeReachDist vTilde vHat sMax T := by
  have hT := hy.tf_pos
  have hvw_int : IntervalIntegrable vw volume 0 T := hvw.intervalIntegrable_of_Icc hT.le
  have hsum := isUUVTransportOn_linear_integral hy hvw; rw [hyT] at hsum
  obtain ⟨h0, h1⟩ := linear_coord_integrals_of_sum hvw_int hsum
  have hint_sqrt : IntervalIntegrable (fun t ↦ Real.sqrt (sMax ^ 2 - vw t 1 ^ 2)) volume 0 T :=
    ((Continuous.sqrt (continuous_const.sub (continuous_pow 2))).comp_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hvw)).intervalIntegrable_of_Icc
        hT.le
  have hle_sqrt := intervalIntegral.integral_mono_on hT.le (intervalIntegrable_coord hvw_int 0)
    hint_sqrt fun t ht ↦ coord0_le_sqrt_of_norm_le (hy.norm_vw_le ht)
  have hjensen := jensen_sqrt_integral_le (vTilde := vTilde) (vHat := vHat) hsMax hT
    (intervalIntegrable_coord hvw_int 1)
    (fun t ht ↦ (abs_coord_le_norm (vw t) 1).trans (hy.norm_vw_le ht)) h1
  rw [linearInTimeReachDist_apply]; linarith [hle_sqrt, hjensen]

end ConcavityAndJensen

/-! ### 3. Optimal constant propulsion, attainment, global optimality, and uniqueness -/

section OptimalityResults

/-- Constant optimal propulsion vector for reaching `(l, 0)` from the origin in time `Tstar` under
`Papers.arxiv_2607_03407.linearInTimeCurrent vTilde vHat` and maximum propulsion speed `sMax`. -/
noncomputable def linearInTimeOptPropulsion
    (vTilde vHat : EuclideanSpace ℝ (Fin 2)) (sMax Tstar : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt (sMax ^ 2 - (Tstar * vTilde 1 / 2 + vHat 1) ^ 2),
    -(Tstar * vTilde 1 / 2 + vHat 1)]
/-- Definitional unfolding of `Papers.arxiv_2607_03407.linearInTimeOptPropulsion`. -/
theorem linearInTimeOptPropulsion_def (vTilde vHat : EuclideanSpace ℝ (Fin 2)) (sMax Tstar : ℝ) :
    linearInTimeOptPropulsion vTilde vHat sMax Tstar =
      WithLp.toLp 2 ![Real.sqrt (sMax ^ 2 - (Tstar * vTilde 1 / 2 + vHat 1) ^ 2),
        -(Tstar * vTilde 1 / 2 + vHat 1)] := by rfl
/-- Coordinate evaluation of `Papers.arxiv_2607_03407.linearInTimeOptPropulsion`. -/
@[simp, grind =] lemma linearInTimeOptPropulsion_apply
    (vTilde vHat : EuclideanSpace ℝ (Fin 2)) (sMax Tstar : ℝ) (i : Fin 2) :
    linearInTimeOptPropulsion vTilde vHat sMax Tstar i =
      ![Real.sqrt (sMax ^ 2 - (Tstar * vTilde 1 / 2 + vHat 1) ^ 2),
        -(Tstar * vTilde 1 / 2 + vHat 1)] i := by rfl

/-- When `0 ≤ sMax` and `|Tstar * vTilde 1 / 2 + vHat 1| ≤ sMax`,
`Papers.arxiv_2607_03407.linearInTimeOptPropulsion` has Euclidean norm `sMax`. -/
theorem norm_linearInTimeOptPropulsion
    (vTilde vHat : EuclideanSpace ℝ (Fin 2)) {sMax : ℝ} (hsMax : 0 ≤ sMax) (Tstar : ℝ)
    (hperp : |Tstar * vTilde 1 / 2 + vHat 1| ≤ sMax) :
    ‖linearInTimeOptPropulsion vTilde vHat sMax Tstar‖ = sMax := by
  have hsq_le : (Tstar * vTilde 1 / 2 + vHat 1) ^ 2 ≤ sMax ^ 2 := by
    simpa only [sq_abs] using
      sq_le_sq' (by linarith [abs_nonneg (Tstar * vTilde 1 / 2 + vHat 1)]) hperp
  rw [← sq_eq_sq₀ (norm_nonneg _) hsMax, euclid2_norm_sq_eq]
  simp only [linearInTimeOptPropulsion_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, even_two, Even.neg_pow]
  rw [Real.sq_sqrt (sub_nonneg.mpr hsq_le)]; ring

/-- Optimal trajectory from the origin driven by the constant propulsion
`Papers.arxiv_2607_03407.linearInTimeOptPropulsion vTilde vHat sMax Tstar`. -/
noncomputable def linearInTimeOptTraj
    (vTilde vHat : EuclideanSpace ℝ (Fin 2)) (sMax Tstar t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  t • linearInTimeOptPropulsion vTilde vHat sMax Tstar + (t ^ 2 / 2) • vTilde + t • vHat
/-- Definitional unfolding of `Papers.arxiv_2607_03407.linearInTimeOptTraj`. -/
theorem linearInTimeOptTraj_def (vTilde vHat : EuclideanSpace ℝ (Fin 2)) (sMax Tstar t : ℝ) :
    linearInTimeOptTraj vTilde vHat sMax Tstar t =
      t • linearInTimeOptPropulsion vTilde vHat sMax Tstar + (t ^ 2 / 2) • vTilde + t • vHat := by
  rfl
/-- Evaluation formula for `Papers.arxiv_2607_03407.linearInTimeOptTraj`. -/
@[simp, grind =] lemma linearInTimeOptTraj_apply
    (vTilde vHat : EuclideanSpace ℝ (Fin 2)) (sMax Tstar t : ℝ) :
    linearInTimeOptTraj vTilde vHat sMax Tstar t =
      t • linearInTimeOptPropulsion vTilde vHat sMax Tstar + (t ^ 2 / 2) • vTilde + t • vHat := by
  rfl

/-- `Papers.arxiv_2607_03407.linearInTimeOptTraj` starts at the origin. -/
theorem linearInTimeOptTraj_zero (vTilde vHat : EuclideanSpace ℝ (Fin 2)) (sMax Tstar : ℝ) :
    linearInTimeOptTraj vTilde vHat sMax Tstar 0 = 0 := by simp [linearInTimeOptTraj_apply]

/-- Derivative of `Papers.arxiv_2607_03407.linearInTimeOptTraj` at any time `t`. -/
theorem hasDerivAt_linearInTimeOptTraj
    (vTilde vHat : EuclideanSpace ℝ (Fin 2)) (sMax Tstar t : ℝ) :
    HasDerivAt (linearInTimeOptTraj vTilde vHat sMax Tstar)
      (linearInTimeOptPropulsion vTilde vHat sMax Tstar +
        linearInTimeCurrent vTilde vHat (linearInTimeOptTraj vTilde vHat sMax Tstar t) t) t := by
  have h1 := (hasDerivAt_id' t).smul_const (linearInTimeOptPropulsion vTilde vHat sMax Tstar)
  have h2 := (by convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring :
    HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) t t).smul_const vTilde
  have h3 := (hasDerivAt_id' t).smul_const vHat
  have hfn : (fun τ : ℝ ↦
      τ • linearInTimeOptPropulsion vTilde vHat sMax Tstar + (τ ^ 2 / 2) • vTilde + τ • vHat) =
      linearInTimeOptTraj vTilde vHat sMax Tstar := by ext τ i; simp [linearInTimeOptTraj_apply]
  have hval : (1 : ℝ) • linearInTimeOptPropulsion vTilde vHat sMax Tstar + t • vTilde +
      (1 : ℝ) • vHat = linearInTimeOptPropulsion vTilde vHat sMax Tstar +
        linearInTimeCurrent vTilde vHat (linearInTimeOptTraj vTilde vHat sMax Tstar t) t := by
    simp only [one_smul, linearInTimeCurrent_apply, add_assoc]
  simpa only [hfn, hval] using (h1.fun_add h2).fun_add h3

/-- Attainment for the repaired implicit travel-time equation: if `Tstar > 0` solves
`Tstar = l / linearInTimeImplicitDenominator vTilde vHat sMax Tstar` with positive denominator and
`|Tstar * vTilde 1 / 2 + vHat 1| ≤ sMax`, then `linearInTimeOptPropulsion` has norm `sMax` and
`linearInTimeOptTraj` solves the transport ODE reaching `(l, 0)` at time `Tstar`. -/
theorem linearInTime_optimal_control_attains
    {vTilde vHat : EuclideanSpace ℝ (Fin 2)} {sMax l Tstar : ℝ}
    (hsMax : 0 < sMax) (hTstar : 0 < Tstar) (hperp : |Tstar * vTilde 1 / 2 + vHat 1| ≤ sMax)
    (hdenom : 0 < linearInTimeImplicitDenominator vTilde vHat sMax Tstar)
    (hEq : Tstar = l / linearInTimeImplicitDenominator vTilde vHat sMax Tstar) :
    ‖linearInTimeOptPropulsion vTilde vHat sMax Tstar‖ = sMax ∧
      IsUUVTransportOn (linearInTimeCurrent vTilde vHat) sMax 0 Tstar
        (linearInTimeOptTraj vTilde vHat sMax Tstar)
        (fun _ ↦ linearInTimeOptPropulsion vTilde vHat sMax Tstar) ∧
      linearInTimeOptTraj vTilde vHat sMax Tstar Tstar = WithLp.toLp 2 ![l, 0] := by
  have hnorm := norm_linearInTimeOptPropulsion vTilde vHat hsMax.le Tstar hperp
  have hcont : Continuous (linearInTimeOptTraj vTilde vHat sMax Tstar) := by
    rw [show linearInTimeOptTraj vTilde vHat sMax Tstar = fun t ↦
        t • linearInTimeOptPropulsion vTilde vHat sMax Tstar + (t ^ 2 / 2) • vTilde + t • vHat
      from funext fun t ↦ linearInTimeOptTraj_apply vTilde vHat sMax Tstar t]; fun_prop
  refine ⟨hnorm, ?_, ?_⟩
  · rw [isUUVTransportOn_iff]
    exact ⟨hTstar, linearInTimeOptTraj_zero vTilde vHat sMax Tstar, hcont.continuousOn,
      fun _ _ ↦ hnorm.le, fun t _ ↦ hasDerivAt_linearInTimeOptTraj vTilde vHat sMax Tstar t⟩
  · have hl := ((eq_div_iff hdenom.ne').mp hEq).symm
    ext i; fin_cases i
    · simp only [linearInTimeOptTraj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        linearInTimeOptPropulsion_apply, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
      rw [hl, linearInTimeImplicitDenominator_apply]; ring
    · simp only [linearInTimeOptTraj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        linearInTimeOptPropulsion_apply, Fin.isValue, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring

private lemma intervalIntegrable_tail {E : Type*} [NormedAddCommGroup E]
    {T Tstar : ℝ} (hlt : T ≤ Tstar) {f g : ℝ → E} (hg : ContinuousOn g (Set.Icc T Tstar))
    (hfg : ∀ t, T < t → f t = g t) : IntervalIntegrable f volume T Tstar :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt).mpr ((hg.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self).congr_fun (fun t ht ↦ (hfg t ht.1).symm) measurableSet_Ioc)

private lemma integral_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T Tstar : ℝ} (hlt : T ≤ Tstar) {f g : ℝ → E} (hfg : ∀ t, T < t → f t = g t) :
    ∫ t in T..Tstar, f t = ∫ t in T..Tstar, g t := by
  rw [intervalIntegral.integral_of_le hlt, intervalIntegral.integral_of_le hlt]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hfg t ht.1

private lemma tail_strict_integral_lt
    {vTilde vHat : EuclideanSpace ℝ (Fin 2)} {sMax T Tstar : ℝ} (hT : 0 < T) (hlt : T < Tstar)
    (hvc : ∀ t ∈ Set.Icc 0 Tstar, ‖linearInTimeCurrent vTilde vHat 0 t‖ < sMax) :
    ∫ t in T..Tstar, (-linearInTimeCurrent vTilde vHat 0 t 0) <
      ∫ t in T..Tstar, Real.sqrt (sMax ^ 2 - (-linearInTimeCurrent vTilde vHat 0 t 1) ^ 2) := by
  let vc : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ linearInTimeCurrent vTilde vHat 0 t
  let g : ℝ → ℝ := fun z ↦ Real.sqrt (sMax ^ 2 - z ^ 2)
  have hstrict : ∀ t ∈ Set.Icc T Tstar, -vc t 0 < g (-vc t 1) := fun t ht ↦ by
    have hlt_norm : ‖vc t‖ < sMax := hvc t ⟨hT.le.trans ht.1, ht.2⟩
    have hnorm := sq_lt_sq' (by linarith [norm_nonneg (vc t)]) hlt_norm
    rw [euclid2_norm_sq_eq] at hnorm
    have hsq : (-vc t 0) ^ 2 < sMax ^ 2 - (-vc t 1) ^ 2 := by rw [neg_sq, neg_sq]; linarith
    exact (le_abs_self _).trans_lt <| by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlt
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
      (continuous_linearInTimeCurrent vTilde vHat 0)).neg.continuousOn
    ((Continuous.sqrt (continuous_const.sub (continuous_pow 2))).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp
        (continuous_linearInTimeCurrent vTilde vHat 0)).neg).continuousOn
    (fun t ht ↦ (hstrict t (Ioc_subset_Icc_self ht)).le)
    ⟨Tstar, right_mem_Icc.mpr hlt.le, hstrict Tstar (right_mem_Icc.mpr hlt.le)⟩

/-- Global time-optimality of `Tstar` under subcritical current `‖vc(0, t)‖ < sMax` on
`[0, Tstar]`: if `Tstar > 0` solves `Tstar = l / linearInTimeImplicitDenominator ...`, then every
continuous-control admissible transport trajectory reaching `(l, 0)` at time `T` satisfies
`Tstar ≤ T`. -/
theorem linearInTime_optimal_time_le
    {vTilde vHat : EuclideanSpace ℝ (Fin 2)} {sMax l Tstar T : ℝ}
    (hsMax : 0 < sMax) (hTstar : 0 < Tstar)
    (hEq : Tstar = l / linearInTimeImplicitDenominator vTilde vHat sMax Tstar)
    (hvc : ∀ t ∈ Set.Icc 0 Tstar, ‖linearInTimeCurrent vTilde vHat 0 t‖ < sMax)
    {y vw : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsUUVTransportOn (linearInTimeCurrent vTilde vHat) sMax 0 T y vw)
    (hvw : ContinuousOn vw (Set.Icc 0 T)) (hyT : y T = WithLp.toLp 2 ![l, 0]) :
    Tstar ≤ T := by
  by_contra hlt; push Not at hlt
  have hT := hy.tf_pos
  have hdenom := (linearInTimeImplicitDenominator_pos_of_norm_lt hTstar.le hvc).2
  have hl_eq : l = linearInTimeReachDist vTilde vHat sMax Tstar := by
    rw [linearInTimeReachDist_eq_mul_denominator]; exact ((eq_div_iff hdenom.ne').mp hEq).symm
  let vc : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ linearInTimeCurrent vTilde vHat 0 t
  let vw' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t ≤ T then vw t else -vc t
  have htail : ∀ t, T < t → vw' t = -vc t := fun t ht ↦ by simp [vw', not_le.mpr ht]
  have hvw'_norm : ∀ t ∈ Set.Icc 0 Tstar, ‖vw' t‖ ≤ sMax := fun t ht ↦ by
    dsimp only [vw']; split_ifs with htT
    · exact hy.norm_vw_le ⟨ht.1, htT⟩
    · rw [norm_neg]; exact (hvc t ht).le
  have hvw'_int_0T : IntervalIntegrable vw' volume 0 T :=
    (hvw.congr fun t ht ↦ by simp [vw', ht.2]).intervalIntegrable_of_Icc hT.le
  have hvw'_int_TT := intervalIntegrable_tail hlt.le
    (continuous_linearInTimeCurrent vTilde vHat 0).neg.continuousOn htail
  have hvw'_int := hvw'_int_0T.trans hvw'_int_TT
  have hsum_tot : ∫ t in (0 : ℝ)..Tstar, (vw' t + vc t) = WithLp.toLp 2 ![l, 0] := by
    have h0T : ∫ t in (0 : ℝ)..T, (vw' t + vc t) = y T := by
      rw [intervalIntegral.integral_congr (g := fun t ↦ vw t + vc t) fun t ht ↦ by
        rw [uIcc_of_le hT.le] at ht; simp [vw', ht.2]]
      exact isUUVTransportOn_linear_integral hy hvw
    have hTT : ∫ t in T..Tstar, (vw' t + vc t) = 0 := by
      rw [integral_tail hlt.le (g := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
        fun t ht ↦ by simp [htail t ht], intervalIntegral.integral_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hvw'_int_0T.add ((continuous_linearInTimeCurrent vTilde vHat 0).intervalIntegrable 0 T))
      (hvw'_int_TT.add ((continuous_linearInTimeCurrent vTilde vHat 0).intervalIntegrable T Tstar)),
      h0T, hTT, add_zero, hyT]
  obtain ⟨hcoord0, hcoord1⟩ := linear_coord_integrals_of_sum hvw'_int hsum_tot
  let g : ℝ → ℝ := fun z ↦ Real.sqrt (sMax ^ 2 - z ^ 2)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hsqrt_int_0T : IntervalIntegrable (fun t ↦ g (vw' t 1)) volume 0 T :=
    (hg_cont.comp_continuousOn (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn
      hvw).congr fun t ht ↦ by simp [vw', ht.2])).intervalIntegrable_of_Icc hT.le
  have hsqrt_int_TT : IntervalIntegrable (fun t ↦ g (vw' t 1)) volume T Tstar :=
    intervalIntegrable_tail hlt.le (hg_cont.comp ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp
      (continuous_linearInTimeCurrent vTilde vHat 0)).neg).continuousOn
      fun t ht ↦ by rw [htail t ht]; rfl
  have h0_lt_tot : ∫ t in (0 : ℝ)..Tstar, vw' t 0 < ∫ t in (0 : ℝ)..Tstar, g (vw' t 1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_coord hvw'_int_0T 0) (intervalIntegrable_coord hvw'_int_TT 0),
      ← intervalIntegral.integral_add_adjacent_intervals hsqrt_int_0T hsqrt_int_TT]
    refine add_lt_add_of_le_of_lt (intervalIntegral.integral_mono_on hT.le
      (intervalIntegrable_coord hvw'_int_0T 0) hsqrt_int_0T
      fun t ht ↦ coord0_le_sqrt_of_norm_le (hvw'_norm t ⟨ht.1, ht.2.trans hlt.le⟩)) ?_
    rw [integral_tail hlt.le fun t ht ↦ congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0)
        (htail t ht),
      integral_tail hlt.le fun t ht ↦ congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ g (u 1))
        (htail t ht)]
    exact tail_strict_integral_lt hT hlt hvc
  have hjensen := jensen_sqrt_integral_le (vTilde := vTilde) (vHat := vHat) hsMax hTstar
    (intervalIntegrable_coord hvw'_int 1)
    (fun t ht ↦ (abs_coord_le_norm (vw' t) 1).trans (hvw'_norm t ht)) hcoord1
  have hlt_comb := lt_of_lt_of_le h0_lt_tot hjensen
  rw [hcoord0] at hlt_comb; rw [linearInTimeReachDist_apply] at hl_eq; linarith

/-- Uniqueness of the positive travel-time solution `T` to the repaired implicit equation in the
subcritical regime `‖linearInTimeCurrent vTilde vHat 0 t‖ < sMax` on `[0, max T₁ T₂]`. -/
theorem linearInTime_implicitTime_unique
    {vTilde vHat : EuclideanSpace ℝ (Fin 2)} {sMax l T₁ T₂ : ℝ}
    (hsMax : 0 < sMax) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hEq₁ : T₁ = l / linearInTimeImplicitDenominator vTilde vHat sMax T₁)
    (hEq₂ : T₂ = l / linearInTimeImplicitDenominator vTilde vHat sMax T₂)
    (hvc : ∀ t ∈ Set.Icc 0 (max T₁ T₂), ‖linearInTimeCurrent vTilde vHat 0 t‖ < sMax) :
    T₁ = T₂ := by
  have hvc₁ : ∀ t ∈ Set.Icc 0 T₁, ‖linearInTimeCurrent vTilde vHat 0 t‖ < sMax := fun t ht ↦
    hvc t ⟨ht.1, ht.2.trans (le_max_left T₁ T₂)⟩
  have hvc₂ : ∀ t ∈ Set.Icc 0 T₂, ‖linearInTimeCurrent vTilde vHat 0 t‖ < sMax := fun t ht ↦
    hvc t ⟨ht.1, ht.2.trans (le_max_right T₁ T₂)⟩
  obtain ⟨hperp₁, hden₁⟩ := linearInTimeImplicitDenominator_pos_of_norm_lt hT₁.le hvc₁
  obtain ⟨hperp₂, hden₂⟩ := linearInTimeImplicitDenominator_pos_of_norm_lt hT₂.le hvc₂
  obtain ⟨_, huuv₁, hreach₁⟩ := linearInTime_optimal_control_attains hsMax hT₁ hperp₁.le hden₁ hEq₁
  obtain ⟨_, huuv₂, hreach₂⟩ := linearInTime_optimal_control_attains hsMax hT₂ hperp₂.le hden₂ hEq₂
  exact le_antisymm
    (linearInTime_optimal_time_le hsMax hT₁ hEq₁ hvc₁ huuv₂ continuousOn_const hreach₂)
    (linearInTime_optimal_time_le hsMax hT₂ hEq₂ hvc₂ huuv₁ continuousOn_const hreach₁)

end OptimalityResults

/-! ### 4. Convergence-test instantiation and source-errata discrepancy witnesses -/

section Example1AndWitnesses

/-- Slope vector `[0, 1 / 500]` (`[0, 0.002]`) for the convergence-test linear-in-time
current. -/
noncomputable def example1VTilde : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 500]
/-- Definitional unfolding of `Papers.arxiv_2607_03407.example1VTilde`. -/
theorem example1VTilde_def : example1VTilde = WithLp.toLp 2 ![0, 1 / 500] := by rfl
/-- Coordinate evaluation of `Papers.arxiv_2607_03407.example1VTilde`. -/
@[simp, grind =] lemma example1VTilde_apply (i : Fin 2) :
    example1VTilde i = ![0, (500 : ℝ)⁻¹] i := by fin_cases i <;> simp [example1VTilde_def]

/-- Linear-in-time spatially constant ocean current `vc(x, t) = (0, 0.002 * t)` for the
convergence-test benchmark. -/
noncomputable def example1LinearCurrent (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := linearInTimeCurrent example1VTilde 0 x t
/-- Definitional unfolding of `Papers.arxiv_2607_03407.example1LinearCurrent`. -/
theorem example1LinearCurrent_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    example1LinearCurrent x t = linearInTimeCurrent example1VTilde 0 x t := by rfl
/-- Coordinate evaluation of `Papers.arxiv_2607_03407.example1LinearCurrent`. -/
@[simp, grind =] lemma example1LinearCurrent_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (i : Fin 2) : example1LinearCurrent x t i = ![0, t / 500] i := by
  rw [example1LinearCurrent_def, linearInTimeCurrent_apply]; fin_cases i <;> simp [div_eq_mul_inv]

/-- Explicit decimal form `(0, 0.002 * t)` of
`Papers.arxiv_2607_03407.example1LinearCurrent`. -/
theorem example1LinearCurrent_eq_decimal (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    example1LinearCurrent x t = WithLp.toLp 2 ![0, 0.002 * t] := by
  ext i; fin_cases i <;> [simp; (simp; ring)]

/-- With `vHat = 0`, `sMax = 1`, and `example1VTilde`, the cross-term vanishes and
`Papers.arxiv_2607_03407.linearInTimeImplicitDenominator` reduces to
`√(1 - (T / 500) ^ 2 / 4)`. -/
theorem example1_implicitDenominator_eq (T : ℝ) :
    linearInTimeImplicitDenominator example1VTilde 0 1 T = Real.sqrt (1 - (T / 500) ^ 2 / 4) := by
  rw [linearInTimeImplicitDenominator_apply]
  simp only [PiLp.zero_apply, example1VTilde_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, mul_zero, zero_div, add_zero]; ring_nf

/-- With `vHat = 0`, `sMax = 1`, and `example1VTilde`,
`Papers.arxiv_2607_03407.linearInTimeReachDist` reduces to `T * √(1 - (T / 500) ^ 2 / 4)`. -/
theorem example1_reachDist_eq (T : ℝ) :
    linearInTimeReachDist example1VTilde 0 1 T = T * Real.sqrt (1 - (T / 500) ^ 2 / 4) := by
  rw [linearInTimeReachDist_eq_mul_denominator, example1_implicitDenominator_eq]

/-- On `[0, 10]`, `Papers.arxiv_2607_03407.example1LinearCurrent` satisfies
`‖vc(x, t)‖ < 1 = sMax`. -/
theorem example1_norm_lt_one (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 10) :
    ‖example1LinearCurrent x t‖ < 1 := by
  have hsq : ‖example1LinearCurrent x t‖ ^ 2 < 1 ^ 2 := by
    rw [euclid2_norm_sq_eq]; simp only [example1LinearCurrent_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; nlinarith [ht.1, ht.2]
  simpa only [one_pow, Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using
    Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- Non-vacuous analytical witness for `Papers.arxiv_2607_03407.example1VTilde` (`sMax = 1`,
`vHat = 0`, `Tstar = 5 ∈ (0, 10]`): verifies `‖vc‖ < 1` on `[0, 5]` and attainment of
horizontal displacement `l = linearInTimeReachDist example1VTilde 0 1 5`. -/
theorem example1_witness :
    let Tstar : ℝ := 5
    let l : ℝ := linearInTimeReachDist example1VTilde 0 1 Tstar
    Tstar ∈ Set.Ioc (0 : ℝ) 10 ∧
      Tstar = l / linearInTimeImplicitDenominator example1VTilde 0 1 Tstar ∧
      (∀ t ∈ Set.Icc 0 Tstar, ‖linearInTimeCurrent example1VTilde 0 0 t‖ < 1) ∧
      IsUUVTransportOn (linearInTimeCurrent example1VTilde 0) 1 0 Tstar
        (linearInTimeOptTraj example1VTilde 0 1 Tstar)
        (fun _ ↦ linearInTimeOptPropulsion example1VTilde 0 1 Tstar) ∧
      linearInTimeOptTraj example1VTilde 0 1 Tstar Tstar = WithLp.toLp 2 ![l, 0] := by
  intro Tstar l
  have hvc : ∀ t ∈ Set.Icc 0 Tstar, ‖linearInTimeCurrent example1VTilde 0 0 t‖ < 1 :=
    fun t ht ↦ example1_norm_lt_one 0 ⟨ht.1, ht.2.trans (by norm_num)⟩
  obtain ⟨hperp, hden⟩ := linearInTimeImplicitDenominator_pos_of_norm_lt (by norm_num) hvc
  have hEq : Tstar = l / linearInTimeImplicitDenominator example1VTilde 0 1 Tstar := by
    dsimp only [l]; rw [linearInTimeReachDist_eq_mul_denominator]; field_simp [hden.ne']
  obtain ⟨_, huuv, hreach⟩ :=
    linearInTime_optimal_control_attains one_pos (by norm_num) hperp.le hden hEq
  exact ⟨⟨by norm_num, by norm_num⟩, hEq, hvc, huuv, hreach⟩

/-- Counterexample witnessing the radical cross-term sign discrepancy when `vHat ≠ 0`:
for `vTilde = (0, 1)`, `vHat = (0, 1)`, `sMax = 3`, and `T = 1` (`‖vc(0, t)‖ = t + 1 ≤ 2 < 3` on
`[0, 1]`), the exact denominator is `√(27 / 4)` whereas `+ T * vTilde 1 * vHat 1` gives
`√(35 / 4) ≠ √(27 / 4)`. -/
theorem linearInTime_signErratum_witness :
    let vTilde : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let vHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let sMax : ℝ := 3
    let T : ℝ := 1
    (∀ t ∈ Set.Icc 0 T, ‖linearInTimeCurrent vTilde vHat 0 t‖ < sMax) ∧
      linearInTimeImplicitDenominator vTilde vHat sMax T = Real.sqrt (27 / 4) ∧
      Real.sqrt (sMax ^ 2 - (T * vTilde 1) ^ 2 / 4 + T * vTilde 1 * vHat 1 - vHat 1 ^ 2) +
          T * vTilde 0 / 2 + vHat 0 = Real.sqrt (35 / 4) ∧
      Real.sqrt (35 / 4) ≠ Real.sqrt (27 / 4) := by
  intro vTilde vHat sMax T
  refine ⟨fun t ht ↦ ?_, ?_, ?_, fun h ↦ ?_⟩
  · have hsq : ‖linearInTimeCurrent vTilde vHat 0 t‖ ^ 2 < sMax ^ 2 := by
      rw [euclid2_norm_sq_eq]; simp only [linearInTimeCurrent_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, vTilde, vHat, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, add_zero, mul_one, zero_pow (by decide : 2 ≠ 0),
        zero_add]; nlinarith [ht.1, ht.2]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ sMax)] using
      Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  · rw [linearInTimeImplicitDenominator_apply]; simp only [vTilde, vHat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, T, sMax]; norm_num
  · simp only [vTilde, vHat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      T, sMax]; norm_num
  · have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- Counterexample witnessing the missing outer parentheses on `Tstar` in the unparenthesized
reachability inequality: for subcritical parameters `vTilde = 0`, `vHat = (1 / 2, 0)`,
`sMax = 1`, `Tstar = 2`, and `l = 3`, the optimal trajectory reaches `(l, 0)` at time `Tstar`
with `ContinuousOn vw` and obeys `l ≤ linearInTimeReachDist vTilde vHat sMax Tstar`, whereas the
unparenthesized inequality `l ≤ Tstar * √(...) + Tstar * vTilde 0 / 2 + vHat 0` fails
(`5 / 2 < 3`). -/
theorem linearInTime_parenthesesErratum_witness :
    let vTilde : EuclideanSpace ℝ (Fin 2) := 0
    let vHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let sMax : ℝ := 1
    let Tstar : ℝ := 2
    let l : ℝ := 3
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := linearInTimeOptTraj vTilde vHat sMax Tstar
    let vw : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ linearInTimeOptPropulsion vTilde vHat sMax Tstar
    (∀ t ∈ Set.Icc 0 Tstar, ‖linearInTimeCurrent vTilde vHat 0 t‖ < sMax) ∧
      IsUUVTransportOn (linearInTimeCurrent vTilde vHat) sMax 0 Tstar y vw ∧
      ContinuousOn vw (Set.Icc 0 Tstar) ∧
      y Tstar = WithLp.toLp 2 ![l, 0] ∧
      l ≤ linearInTimeReachDist vTilde vHat sMax Tstar ∧
      ¬ (l ≤ Tstar * Real.sqrt (sMax ^ 2 - (Tstar * vTilde 1) ^ 2 / 4 -
          Tstar * vTilde 1 * vHat 1 - vHat 1 ^ 2) + Tstar * vTilde 0 / 2 + vHat 0) ∧
      ¬ (l ≤ Tstar * Real.sqrt (sMax ^ 2 - (Tstar * vTilde 1) ^ 2 / 4 +
          Tstar * vTilde 1 * vHat 1 - vHat 1 ^ 2) + Tstar * vTilde 0 / 2 + vHat 0) := by
  intro vTilde vHat sMax Tstar l y vw
  have hvc : ∀ t ∈ Set.Icc 0 Tstar, ‖linearInTimeCurrent vTilde vHat 0 t‖ < sMax := by
    intro t _
    have hsq : ‖linearInTimeCurrent vTilde vHat 0 t‖ ^ 2 < sMax ^ 2 := by
      rw [euclid2_norm_sq_eq]; simp only [linearInTimeCurrent_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, vTilde, vHat, PiLp.zero_apply, mul_zero, zero_add,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sMax]; norm_num
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ sMax)] using
      Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  obtain ⟨hperp, hden⟩ := linearInTimeImplicitDenominator_pos_of_norm_lt (by norm_num) hvc
  have hden_eq : linearInTimeImplicitDenominator vTilde vHat sMax Tstar = 3 / 2 := by
    rw [linearInTimeImplicitDenominator_apply]
    simp only [vTilde, vHat, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Tstar, sMax]; norm_num
  have hEq : Tstar = l / linearInTimeImplicitDenominator vTilde vHat sMax Tstar := by
    rw [hden_eq]; norm_num [Tstar, l]
  obtain ⟨_, huuv, hreach⟩ :=
    linearInTime_optimal_control_attains one_pos (by norm_num) hperp.le hden hEq
  have hdist : l ≤ linearInTimeReachDist vTilde vHat sMax Tstar := by
    rw [linearInTimeReachDist_eq_mul_denominator, hden_eq]; norm_num [Tstar, l]
  refine ⟨hvc, huuv, continuousOn_const, hreach, hdist, ?_, ?_⟩ <;>
  · simp only [vTilde, vHat, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Tstar, sMax, l]; norm_num

end Example1AndWitnesses

end Papers.arxiv_2607_03407
