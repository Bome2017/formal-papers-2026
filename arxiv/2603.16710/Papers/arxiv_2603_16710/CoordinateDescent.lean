module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyang Mao, Weihua Gu, Wenbo Fan, Zhicheng Jin, Xiaokuan Zhao, "Design of Transit Networks:
Global Optimization of Continuous Approximation Models via Geometric Programming",
arXiv:2603.16710 (v1), https://arxiv.org/abs/2603.16710v1. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2603_16710.Heterogeneous
public import Papers.arxiv_2603_16710.HeterogeneousGP

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinate Descent Benchmark Algorithm for Heterogeneous Networks (Appendix C)

Formalization of the alternating block coordinate descent algorithm from Appendix C
of Haoyang Mao, Weihua Gu, Wenbo Fan, Zhicheng Jin, and Xiaokuan Zhao, *Design of Transit
Networks: Global Optimization of Continuous Approximation Models via Geometric Programming*
(`arXiv:2603.16710v1`).

## Main declarations

- **Block updates and capacity projection**:
  - `TransitNetwork.cdHeadwayNumerEW`, `TransitNetwork.cdHeadwayDenomEW`,
    `TransitNetwork.cdCandHeadwayEW`, `TransitNetwork.cdHeadwayNumerNS`,
    `TransitNetwork.cdHeadwayDenomNS`, `TransitNetwork.cdCandHeadwayNS`.
  - `TransitNetwork.cdDensityNumerEW`, `TransitNetwork.cdDensityDenomEW`,
    `TransitNetwork.cdCandDensityEW`, `TransitNetwork.cdDensityNumerNS`,
    `TransitNetwork.cdDensityDenomNS`, `TransitNetwork.cdCandDensityNS`.
  - `TransitNetwork.cdFeasibleHeadwayEW`, `TransitNetwork.cdFeasibleHeadwayNS`.
- **Single-coordinate block optimality & full sweep monotonicity**:
  - `TransitNetwork.cdCandHeadwayEW_isMinOn`, `TransitNetwork.cdFeasibleHeadwayEW_isMinOn`,
    `TransitNetwork.cdCandHeadwayNS_isMinOn`, `TransitNetwork.cdFeasibleHeadwayNS_isMinOn`,
    `TransitNetwork.cdCandDensityEW_isMinOn`, `TransitNetwork.cdCandDensityNS_isMinOn`.
  - `TransitNetwork.cdSweep`, `TransitNetwork.cdSweep_isPos`,
    `TransitNetwork.discreteHetTotalCost_cdSweep_le`, `TransitNetwork.cdProjectHeadways`,
    `TransitNetwork.cdProjectHeadways_isPos`, `TransitNetwork.cdProjectHeadways_satisfiesCapacity`,
    `TransitNetwork.discreteHetTotalCost_cdProjectHeadways_le`.
- **Appendix C formula discrepancies and counterexamples**:
  - `TransitNetwork.printedCdHeadwayEW`, `TransitNetwork.printedCdDensityEW`,
    `TransitNetwork.paperBenchmark_printedCdHeadwayEW_suboptimal`,
    `TransitNetwork.paperBenchmark_printedCdDensityEW_suboptimal`.

## Source correspondence

- `IEEE-conference-template-062824.tex`:
  - Appendix C:
    - `\label{Eq_coordinate_descent_hetnet_h}`: `cdCandHeadwayEW`, `cdCandHeadwayNS`,
      `cdCandHeadwayEW_isMinOn`, `cdCandHeadwayNS_isMinOn`, `printedCdHeadwayEW`.
    - `\label{Eq_coordinate_descent_hetnet_delta}`: `cdCandDensityEW`, `cdCandDensityNS`,
      `cdCandDensityEW_isMinOn`, `cdCandDensityNS_isMinOn`, `printedCdDensityEW`.
    - `\label{Eq_coordinate_descent_hetnet_h_update}` and Step 5 sweep: `cdFeasibleHeadwayEW`,
      `cdFeasibleHeadwayNS`, `cdFeasibleHeadwayEW_isMinOn`, `cdFeasibleHeadwayNS_isMinOn`,
      `cdSweep`, `cdSweep_isPos`, `discreteHetTotalCost_cdSweep_le`, `cdProjectHeadways`,
      `cdProjectHeadways_satisfiesCapacity`.

## Formalization Notes

Three typographical discrepancies occur in Appendix C of `arXiv:2603.16710v1`:
1. In `\label{Eq_coordinate_descent_hetnet_h}`, the numerator prints `2 \delta_{EW}^{(m-1)}` instead
   of `4 \delta_{EW}^{(m-1)}` (omitting the factor of `2` from summing over both `{E, W}`
   directions), and the denominator prints the `{E, W}`-only alighting+boarding sum
   `\Delta \sum_n (\lambda_{bo}^{EW} + \lambda_{al}^{EW})` rather than the 4-direction
   transferring+boarding sum `\Delta \sum_{n, i \in I} (\lambda_{bo}^i + \lambda_{tr}^i)` from
   `\label{Eq_Z_P_T_w}`.
2. In `\label{Eq_coordinate_descent_hetnet_delta}`, the numerator prints `\omega_w` instead of the
   perceived walking factor `\beta_w`, retains an uncancelled factor
   `2 \Delta` relative to the denominator (`\Delta / (4 v_w)` instead of `1 / (8 v_w)`), and
   prints `\pi_s / \mu` instead of `2 \pi_s / \mu` on the stop-cost term (omitting the factor of
   `2` from summing over all four operational directions `{E, W, N, S}`). See
   `paperBenchmark_printedCdHeadwayEW_suboptimal` and
   `paperBenchmark_printedCdDensityEW_suboptimal`.
-/

@[expose] public section

namespace Papers.arxiv_2603_16710

namespace TransitNetwork

/-! ### 1. Elementary `A / x + B * x` Block Minimization Lemmas -/

section RecipLinear

private theorem recipLinear_ge_two_mul_sqrt {A B x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 < x) :
    2 * Real.sqrt (A * B) ≤ A / x + B * x := by
  have hsq : 0 ≤ (Real.sqrt A / Real.sqrt x - Real.sqrt B * Real.sqrt x) ^ 2 := sq_nonneg _
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsub : (Real.sqrt A / Real.sqrt x - Real.sqrt B * Real.sqrt x) ^ 2 =
      Real.sqrt A ^ 2 / Real.sqrt x ^ 2 - 2 * (Real.sqrt A * Real.sqrt B) +
        Real.sqrt B ^ 2 * Real.sqrt x ^ 2 := by
    field_simp
    ring
  rw [hsub, Real.sq_sqrt hA, Real.sq_sqrt hB, Real.sq_sqrt hx.le, ← Real.sqrt_mul hA] at hsq
  linarith

private theorem recipLinear_at_sqrt_div {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    0 < Real.sqrt (A / B) ∧
      A / Real.sqrt (A / B) + B * Real.sqrt (A / B) = 2 * Real.sqrt (A * B) := by
  have hx : 0 < Real.sqrt (A / B) := Real.sqrt_pos.mpr (div_pos hA hB)
  refine ⟨hx, ?_⟩
  have hsq : Real.sqrt (A / B) ^ 2 = A / B := Real.sq_sqrt (div_nonneg hA.le hB.le)
  have hab : A * B = (B * Real.sqrt (A / B)) ^ 2 := by
    calc
      A * B = B ^ 2 * (A / B) := by field_simp [hB.ne']
      _ = B ^ 2 * Real.sqrt (A / B) ^ 2 := by rw [hsq]
      _ = (B * Real.sqrt (A / B)) ^ 2 := by ring
  have hsqrt_ab : Real.sqrt (A * B) = B * Real.sqrt (A / B) := by
    rw [hab, Real.sqrt_sq (mul_nonneg hB.le hx.le)]
  have hdiv : A / Real.sqrt (A / B) = B * Real.sqrt (A / B) := by
    rw [div_eq_iff hx.ne']
    calc
      A = B * (A / B) := by field_simp [hB.ne']
      _ = B * Real.sqrt (A / B) ^ 2 := by rw [hsq]
      _ = B * Real.sqrt (A / B) * Real.sqrt (A / B) := by ring
  rw [hdiv, hsqrt_ab]
  ring

private theorem recipLinear_isMinOn_Ioi {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    IsMinOn (fun x ↦ A / x + B * x) (Set.Ioi 0) (Real.sqrt (A / B)) := by
  intro x hx
  change A / Real.sqrt (A / B) + B * Real.sqrt (A / B) ≤ A / x + B * x
  rw [(recipLinear_at_sqrt_div hA hB).2]
  exact recipLinear_ge_two_mul_sqrt hA.le hB.le hx

private theorem recipLinear_isMinOn_Ioc {A B u : ℝ} (hA : 0 < A) (hB : 0 < B) (hu : 0 < u) :
    IsMinOn (fun x ↦ A / x + B * x) (Set.Ioc 0 u) (min (Real.sqrt (A / B)) u) := by
  by_cases hle : Real.sqrt (A / B) ≤ u
  · rw [min_eq_left hle]
    exact fun x hx ↦ recipLinear_isMinOn_Ioi hA hB hx.1
  · push Not at hle
    rw [min_eq_right hle.le]
    have hu2 : B * u ^ 2 < A := by
      have hsq : u ^ 2 < Real.sqrt (A / B) ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hu, abs_of_pos (Real.sqrt_pos.mpr (div_pos hA hB))]
        exact hle)
      rw [Real.sq_sqrt (div_nonneg hA.le hB.le), lt_div_iff₀ hB] at hsq
      linarith
    intro x hx
    change A / u + B * u ≤ A / x + B * x
    have hdiff : (A / x + B * x) - (A / u + B * u) =
        (u - x) * (A - B * x * u) / (x * u) := by
      field_simp [hx.1.ne', hu.ne']
      ring
    have hbxu : B * x * u ≤ B * u ^ 2 := by
      have h1 : B * x * u ≤ B * u * u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 hB.le) hu.le
      linarith [show B * u * u = B * u ^ 2 by ring]
    have hnum : 0 ≤ (u - x) * (A - B * x * u) :=
      mul_nonneg (sub_nonneg.mpr hx.2) (by linarith)
    have hquot : 0 ≤ (u - x) * (A - B * x * u) / (x * u) :=
      div_nonneg hnum (mul_pos hx.1 hu).le
    linarith

end RecipLinear

/-! ### 2. Block Coordinate Descent Update Formulas (Appendix C) -/

section Updates

/-- Numerator inside the radical of the exact east/west headway block minimizer
(`\label{Eq_coordinate_descent_hetnet_h}` corrected for the factor of `2` over `{E, W}`). -/
noncomputable def cdHeadwayNumerEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n' : Fin N) : ℝ :=
  4 * pol.deltaEW n' *
    (p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
     p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
     p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n)

/-- Denominator inside the radical of the exact east/west headway block minimizer
(`g.boTrEW n' / g.cellWidth`, corresponding to
`\Delta \sum_n (\lambda_{bo}^{EW} + \lambda_{tr}^{EW})`). -/
noncomputable def cdHeadwayDenomEW {N : ℕ} (g : DiscreteHetGrid N) (n' : Fin N) : ℝ :=
  g.boTrEW n' / g.cellWidth

/-- Unconstrained candidate east/west headway `\tilde{h}_{EW}(n')` minimizing `discreteHetTotalCost`
with respect to `h_{EW}(n') > 0`. -/
noncomputable def cdCandHeadwayEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n' : Fin N) : ℝ :=
  Real.sqrt (cdHeadwayNumerEW p g pol n' / cdHeadwayDenomEW g n')

/-- Numerator inside the radical of the exact north/south headway block minimizer. -/
noncomputable def cdHeadwayNumerNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n : Fin N) : ℝ :=
  4 * pol.deltaNS n *
    (p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
     p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
     p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n' : Fin N, pol.deltaEW n')

/-- Denominator inside the radical of the exact north/south headway block minimizer. -/
noncomputable def cdHeadwayDenomNS {N : ℕ} (g : DiscreteHetGrid N) (n : Fin N) : ℝ :=
  g.boTrNS n / g.cellWidth

/-- Unconstrained candidate north/south headway `\tilde{h}_{NS}(n)` minimizing
`discreteHetTotalCost` with respect to `h_{NS}(n) > 0`. -/
noncomputable def cdCandHeadwayNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n : Fin N) : ℝ :=
  Real.sqrt (cdHeadwayNumerNS p g pol n / cdHeadwayDenomNS g n)

/-- Numerator `A_{\delta,EW}(n') = \beta_w \text{boAlEW}(n') / (4 v_w)` of the `1 / \delta_{EW}(n')`
term in `discreteHetTotalCost`. -/
noncomputable def cdDensityNumerEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (n' : Fin N) : ℝ :=
  p.walkFactor * g.boAlEW n' / (4 * p.walkSpeed)

/-- Denominator `B_{\delta,EW}(n')` of the linear `\delta_{EW}(n')` term in
`discreteHetTotalCost`. -/
noncomputable def cdDensityDenomEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n' : Fin N) : ℝ :=
  2 * g.cellWidth *
    (p.unitLineCost * ((N : ℝ) * g.cellWidth) / p.vot +
     2 * p.unitStopCost / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n +
     (1 / pol.hEW n') *
       (p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
        p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
        p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n) +
     p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.qNS n) +
  p.stopDelay * g.flEW n'

/-- Exact east/west line density update `\delta_{EW}(n')` minimizing `discreteHetTotalCost`
with respect to `\delta_{EW}(n') > 0`. -/
noncomputable def cdCandDensityEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n' : Fin N) : ℝ :=
  Real.sqrt (cdDensityNumerEW p g n' / cdDensityDenomEW p g pol n')

/-- Numerator `A_{\delta,NS}(n) = \beta_w \text{boAlNS}(n) / (4 v_w)` of the `1 / \delta_{NS}(n)`
term in `discreteHetTotalCost`. -/
noncomputable def cdDensityNumerNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (n : Fin N) : ℝ :=
  p.walkFactor * g.boAlNS n / (4 * p.walkSpeed)

/-- Denominator `B_{\delta,NS}(n)` of the linear `\delta_{NS}(n)` term in `discreteHetTotalCost`. -/
noncomputable def cdDensityDenomNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n : Fin N) : ℝ :=
  2 * g.cellWidth *
    (p.unitLineCost * ((N : ℝ) * g.cellWidth) / p.vot +
     2 * p.unitStopCost / p.vot * g.cellWidth * ∑ n' : Fin N, pol.deltaEW n' +
     (1 / pol.hNS n) *
       (p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
        p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
        p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n' : Fin N, pol.deltaEW n') +
     p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n' : Fin N, pol.qEW n') +
  p.stopDelay * g.flNS n

/-- Exact north/south line density update `\delta_{NS}(n)` minimizing `discreteHetTotalCost`
with respect to `\delta_{NS}(n) > 0`. -/
noncomputable def cdCandDensityNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n : Fin N) : ℝ :=
  Real.sqrt (cdDensityNumerNS p g n / cdDensityDenomNS p g pol n)

/-- Capacity-projected feasible east/west headway update:
`\min\{\tilde{h}_{EW}(n'), C \delta_{EW}(n') / \lambda_{fl}^{EW}(n')\}` when
`\lambda_{fl}^{EW}(n') > 0`, and `\tilde{h}_{EW}(n')` when `\lambda_{fl}^{EW}(n') \le 0`. -/
noncomputable def cdFeasibleHeadwayEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n' : Fin N) : ℝ :=
  if 0 < g.peakFlEW n' then
    min (cdCandHeadwayEW p g pol n') (p.vehCapacity * pol.deltaEW n' / g.peakFlEW n')
  else
    cdCandHeadwayEW p g pol n'

/-- Capacity-projected feasible north/south headway update. -/
noncomputable def cdFeasibleHeadwayNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n : Fin N) : ℝ :=
  if 0 < g.peakFlNS n then
    min (cdCandHeadwayNS p g pol n) (p.vehCapacity * pol.deltaNS n / g.peakFlNS n)
  else
    cdCandHeadwayNS p g pol n

end Updates

/-! ### 3. Exact Cost Decomposition and Single-Coordinate Block Optimality -/

section BlockOptimality

private def setHEW {N : ℕ} (pol : DiscreteHetPolicy N) (n' : Fin N) (h : ℝ) : DiscreteHetPolicy N :=
  { pol with hEW := Function.update pol.hEW n' h }

private def setHNS {N : ℕ} (pol : DiscreteHetPolicy N) (n : Fin N) (h : ℝ) : DiscreteHetPolicy N :=
  { pol with hNS := Function.update pol.hNS n h }

private def setDeltaEW {N : ℕ} (pol : DiscreteHetPolicy N) (n' : Fin N) (d : ℝ) :
    DiscreteHetPolicy N :=
  { pol with deltaEW := Function.update pol.deltaEW n' d }

private def setDeltaNS {N : ℕ} (pol : DiscreteHetPolicy N) (n : Fin N) (d : ℝ) :
    DiscreteHetPolicy N :=
  { pol with deltaNS := Function.update pol.deltaNS n d }

private theorem sum_update_sub {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) (i : α)
    (v : ℝ) :
    (∑ j : α, Function.update f i v j) - (∑ j : α, f j) = v - f i := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem discreteHetTotalCost_setHEW_sub {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n' : Fin N) (h : ℝ) (hcw : g.cellWidth ≠ 0) :
    discreteHetTotalCost p g (setHEW pol n' h) - discreteHetTotalCost p g pol =
      ((g.cellWidth / 2) * cdHeadwayNumerEW p g pol n' / h +
        (g.cellWidth / 2) * cdHeadwayDenomEW g n' * h) -
      ((g.cellWidth / 2) * cdHeadwayNumerEW p g pol n' / pol.hEW n' +
        (g.cellWidth / 2) * cdHeadwayDenomEW g n' * pol.hEW n') := by
  rw [discreteHetTotalCost_def, discreteHetTotalCost_def, discreteHetAgencyCost_def,
    discreteHetAgencyCost_def, discreteHetPassengerCost_def, discreteHetPassengerCost_def]
  simp only [setHEW, DiscreteHetPolicy.qEW_def, DiscreteHetPolicy.qNS_def]
  have hq :
      (∑ k : Fin N, pol.deltaEW k / Function.update pol.hEW n' h k) -
        (∑ k : Fin N, pol.deltaEW k / pol.hEW k) =
      pol.deltaEW n' / h - pol.deltaEW n' / pol.hEW n' := by
    have hfn : (fun k ↦ pol.deltaEW k / Function.update pol.hEW n' h k) =
        Function.update (fun k ↦ pol.deltaEW k / pol.hEW k) n' (pol.deltaEW n' / h) := by
      ext k; by_cases hk : k = n' <;> simp [hk]
    rw [hfn, sum_update_sub]
  have hq_mul :
      (∑ k : Fin N, (pol.deltaEW k / Function.update pol.hEW n' h k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n)) -
      (∑ k : Fin N, (pol.deltaEW k / pol.hEW k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n)) =
      (pol.deltaEW n' / h - pol.deltaEW n' / pol.hEW n') *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n) := by
    simp_rw [← Finset.sum_mul, ← sub_mul, hq]
  have hw :
      (∑ k : Fin N, g.boTrEW k * (Function.update pol.hEW n' h k / 2)) -
        (∑ k : Fin N, g.boTrEW k * (pol.hEW k / 2)) =
      g.boTrEW n' * (h / 2) - g.boTrEW n' * (pol.hEW n' / 2) := by
    have hfn : (fun k ↦ g.boTrEW k * (Function.update pol.hEW n' h k / 2)) =
        Function.update (fun k ↦ g.boTrEW k * (pol.hEW k / 2)) n' (g.boTrEW n' * (h / 2)) := by
      ext k; by_cases hk : k = n' <;> simp [hk]
    rw [hfn, sum_update_sub]
  rw [cdHeadwayNumerEW, cdHeadwayDenomEW]
  have hsum_dist :
      (∑ k : Fin N, pol.deltaEW k / Function.update pol.hEW n' h k) =
        (∑ k : Fin N, pol.deltaEW k / pol.hEW k) +
          (pol.deltaEW n' / h - pol.deltaEW n' / pol.hEW n') := by linarith
  have hsum_time :
      (∑ k : Fin N, (pol.deltaEW k / Function.update pol.hEW n' h k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n)) =
      (∑ k : Fin N, (pol.deltaEW k / pol.hEW k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n)) +
      (pol.deltaEW n' / h - pol.deltaEW n' / pol.hEW n') *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n) := by linarith
  have hsum_wait :
      (∑ k : Fin N, g.boTrEW k * (Function.update pol.hEW n' h k / 2)) =
        (∑ k : Fin N, g.boTrEW k * (pol.hEW k / 2)) +
          (g.boTrEW n' * (h / 2) - g.boTrEW n' * (pol.hEW n' / 2)) := by linarith
  have h1 :
      (∑ x : Fin N,
        (pol.deltaEW x / pol.hEW x) *
          ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n)) =
      (∑ x : Fin N,
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n) *
          (pol.deltaEW x / pol.hEW x)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hden_cancel : (g.cellWidth / 2) * (g.boTrEW n' / g.cellWidth) = g.boTrEW n' / 2 := by
    field_simp [hcw]
  rw [hsum_dist, hsum_time, hsum_wait, hden_cancel, h1]
  generalize (∑ x : Fin N, g.boAlEW x / (4 * p.walkSpeed * pol.deltaEW x)) = S_alEW
  generalize (∑ x : Fin N, g.boAlNS x / (4 * p.walkSpeed * pol.deltaNS x)) = S_alNS
  ring

private theorem discreteHetTotalCost_setHNS_sub {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n : Fin N) (h : ℝ) (hcw : g.cellWidth ≠ 0) :
    discreteHetTotalCost p g (setHNS pol n h) - discreteHetTotalCost p g pol =
      ((g.cellWidth / 2) * cdHeadwayNumerNS p g pol n / h +
        (g.cellWidth / 2) * cdHeadwayDenomNS g n * h) -
      ((g.cellWidth / 2) * cdHeadwayNumerNS p g pol n / pol.hNS n +
        (g.cellWidth / 2) * cdHeadwayDenomNS g n * pol.hNS n) := by
  rw [discreteHetTotalCost_def, discreteHetTotalCost_def, discreteHetAgencyCost_def,
    discreteHetAgencyCost_def, discreteHetPassengerCost_def, discreteHetPassengerCost_def]
  simp only [setHNS, DiscreteHetPolicy.qEW_def, DiscreteHetPolicy.qNS_def]
  have hq :
      (∑ k : Fin N, pol.deltaNS k / Function.update pol.hNS n h k) -
        (∑ k : Fin N, pol.deltaNS k / pol.hNS k) =
      pol.deltaNS n / h - pol.deltaNS n / pol.hNS n := by
    have hfn : (fun k ↦ pol.deltaNS k / Function.update pol.hNS n h k) =
        Function.update (fun k ↦ pol.deltaNS k / pol.hNS k) n (pol.deltaNS n / h) := by
      ext k; by_cases hk : k = n <;> simp [hk]
    rw [hfn, sum_update_sub]
  have hq_mul :
      (∑ k : Fin N, (pol.deltaNS k / Function.update pol.hNS n h k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n')) -
      (∑ k : Fin N, (pol.deltaNS k / pol.hNS k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n')) =
      (pol.deltaNS n / h - pol.deltaNS n / pol.hNS n) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n') := by
    simp_rw [← Finset.sum_mul, ← sub_mul, hq]
  have hw :
      (∑ k : Fin N, g.boTrNS k * (Function.update pol.hNS n h k / 2)) -
        (∑ k : Fin N, g.boTrNS k * (pol.hNS k / 2)) =
      g.boTrNS n * (h / 2) - g.boTrNS n * (pol.hNS n / 2) := by
    have hfn : (fun k ↦ g.boTrNS k * (Function.update pol.hNS n h k / 2)) =
        Function.update (fun k ↦ g.boTrNS k * (pol.hNS k / 2)) n (g.boTrNS n * (h / 2)) := by
      ext k; by_cases hk : k = n <;> simp [hk]
    rw [hfn, sum_update_sub]
  rw [cdHeadwayNumerNS, cdHeadwayDenomNS]
  have hsum_dist :
      (∑ k : Fin N, pol.deltaNS k / Function.update pol.hNS n h k) =
        (∑ k : Fin N, pol.deltaNS k / pol.hNS k) +
          (pol.deltaNS n / h - pol.deltaNS n / pol.hNS n) := by linarith
  have hsum_time :
      (∑ k : Fin N, (pol.deltaNS k / Function.update pol.hNS n h k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n')) =
      (∑ k : Fin N, (pol.deltaNS k / pol.hNS k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n')) +
      (pol.deltaNS n / h - pol.deltaNS n / pol.hNS n) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n') := by linarith
  have hsum_wait :
      (∑ k : Fin N, g.boTrNS k * (Function.update pol.hNS n h k / 2)) =
        (∑ k : Fin N, g.boTrNS k * (pol.hNS k / 2)) +
          (g.boTrNS n * (h / 2) - g.boTrNS n * (pol.hNS n / 2)) := by linarith
  have h1 :
      (∑ x : Fin N,
        (pol.deltaEW x / pol.hEW x) *
          ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n)) =
      (∑ x : Fin N,
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n) *
          (pol.deltaEW x / pol.hEW x)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hden_cancel : (g.cellWidth / 2) * (g.boTrNS n / g.cellWidth) = g.boTrNS n / 2 := by
    field_simp [hcw]
  rw [hsum_dist, hsum_time, hsum_wait, hden_cancel, h1]
  generalize (∑ x : Fin N, g.boAlEW x / (4 * p.walkSpeed * pol.deltaEW x)) = S_alEW
  generalize (∑ x : Fin N, g.boAlNS x / (4 * p.walkSpeed * pol.deltaNS x)) = S_alNS
  ring

private theorem discreteHetTotalCost_setDeltaEW_sub {N : ℕ} (p : TransitParams)
    (g : DiscreteHetGrid N) (pol : DiscreteHetPolicy N) (n' : Fin N) (d : ℝ) :
    discreteHetTotalCost p g (setDeltaEW pol n' d) - discreteHetTotalCost p g pol =
      (cdDensityNumerEW p g n' / d + cdDensityDenomEW p g pol n' * d) -
      (cdDensityNumerEW p g n' / pol.deltaEW n' +
        cdDensityDenomEW p g pol n' * pol.deltaEW n') := by
  rw [discreteHetTotalCost_def, discreteHetTotalCost_def, discreteHetAgencyCost_def,
    discreteHetAgencyCost_def, discreteHetPassengerCost_def, discreteHetPassengerCost_def]
  simp only [setDeltaEW, DiscreteHetPolicy.qEW_def, DiscreteHetPolicy.qNS_def]
  have hd_sum :
      (∑ k : Fin N, Function.update pol.deltaEW n' d k) =
        (∑ k : Fin N, pol.deltaEW k) + (d - pol.deltaEW n') := by
    linarith [sum_update_sub pol.deltaEW n' d]
  have hq_sum :
      (∑ k : Fin N, Function.update pol.deltaEW n' d k / pol.hEW k) =
        (∑ k : Fin N, pol.deltaEW k / pol.hEW k) +
          (d / pol.hEW n' - pol.deltaEW n' / pol.hEW n') := by
    have hfn : (fun k ↦ Function.update pol.deltaEW n' d k / pol.hEW k) =
        Function.update (fun k ↦ pol.deltaEW k / pol.hEW k) n' (d / pol.hEW n') := by
      ext k; by_cases hk : k = n' <;> simp [hk]
    rw [hfn]
    linarith [sum_update_sub (fun k ↦ pol.deltaEW k / pol.hEW k) n' (d / pol.hEW n')]
  have hstop :
      (∑ k : Fin N, ∑ n : Fin N, Function.update pol.deltaEW n' d k * pol.deltaNS n) =
        (∑ k : Fin N, ∑ n : Fin N, pol.deltaEW k * pol.deltaNS n) +
          (d - pol.deltaEW n') * ∑ n : Fin N, pol.deltaNS n := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hd_sum]
    ring
  have htime_ew :
      (∑ k : Fin N, (Function.update pol.deltaEW n' d k / pol.hEW k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n)) =
      (∑ k : Fin N, (pol.deltaEW k / pol.hEW k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n)) +
      (d / pol.hEW n' - pol.deltaEW n' / pol.hEW n') *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n : Fin N, pol.deltaNS n) := by
    simp_rw [← Finset.sum_mul]
    rw [hq_sum]
    ring
  have htime_ns :
      (∑ n : Fin N, (pol.deltaNS n / pol.hNS n) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ k : Fin N, Function.update pol.deltaEW n' d k)) =
      (∑ n : Fin N, (pol.deltaNS n / pol.hNS n) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ k : Fin N, pol.deltaEW k)) +
      (∑ n : Fin N, pol.deltaNS n / pol.hNS n) * (p.stopDelay * (d - pol.deltaEW n')) := by
    rw [hd_sum]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  have hacc :
      (∑ k : Fin N, g.boAlEW k / (4 * p.walkSpeed * Function.update pol.deltaEW n' d k)) =
        (∑ k : Fin N, g.boAlEW k / (4 * p.walkSpeed * pol.deltaEW k)) +
          (g.boAlEW n' / (4 * p.walkSpeed * d) -
            g.boAlEW n' / (4 * p.walkSpeed * pol.deltaEW n')) := by
    have hfn : (fun k ↦ g.boAlEW k / (4 * p.walkSpeed * Function.update pol.deltaEW n' d k)) =
        Function.update (fun k ↦ g.boAlEW k / (4 * p.walkSpeed * pol.deltaEW k)) n'
          (g.boAlEW n' / (4 * p.walkSpeed * d)) := by
      ext k; by_cases hk : k = n' <;> simp [hk]
    rw [hfn]
    linarith [sum_update_sub (fun k ↦ g.boAlEW k / (4 * p.walkSpeed * pol.deltaEW k)) n'
      (g.boAlEW n' / (4 * p.walkSpeed * d))]
  have hfl :
      (∑ k : Fin N, g.flEW k * Function.update pol.deltaEW n' d k) =
        (∑ k : Fin N, g.flEW k * pol.deltaEW k) +
          (g.flEW n' * d - g.flEW n' * pol.deltaEW n') := by
    have hfn : (fun k ↦ g.flEW k * Function.update pol.deltaEW n' d k) =
        Function.update (fun k ↦ g.flEW k * pol.deltaEW k) n' (g.flEW n' * d) := by
      ext k; by_cases hk : k = n' <;> simp [hk]
    rw [hfn]
    linarith [sum_update_sub (fun k ↦ g.flEW k * pol.deltaEW k) n' (g.flEW n' * d)]
  rw [htime_ns, hd_sum, hq_sum, hstop, htime_ew, hacc, hfl, cdDensityNumerEW, cdDensityDenomEW]
  simp only [DiscreteHetPolicy.qNS_def]
  ring

private theorem discreteHetTotalCost_setDeltaNS_sub {N : ℕ} (p : TransitParams)
    (g : DiscreteHetGrid N) (pol : DiscreteHetPolicy N) (n : Fin N) (d : ℝ) :
    discreteHetTotalCost p g (setDeltaNS pol n d) - discreteHetTotalCost p g pol =
      (cdDensityNumerNS p g n / d + cdDensityDenomNS p g pol n * d) -
      (cdDensityNumerNS p g n / pol.deltaNS n +
        cdDensityDenomNS p g pol n * pol.deltaNS n) := by
  rw [discreteHetTotalCost_def, discreteHetTotalCost_def, discreteHetAgencyCost_def,
    discreteHetAgencyCost_def, discreteHetPassengerCost_def, discreteHetPassengerCost_def]
  simp only [setDeltaNS, DiscreteHetPolicy.qEW_def, DiscreteHetPolicy.qNS_def]
  have hd_sum :
      (∑ k : Fin N, Function.update pol.deltaNS n d k) =
        (∑ k : Fin N, pol.deltaNS k) + (d - pol.deltaNS n) := by
    linarith [sum_update_sub pol.deltaNS n d]
  have hq_sum :
      (∑ k : Fin N, Function.update pol.deltaNS n d k / pol.hNS k) =
        (∑ k : Fin N, pol.deltaNS k / pol.hNS k) + (d / pol.hNS n - pol.deltaNS n / pol.hNS n) := by
    have hfn : (fun k ↦ Function.update pol.deltaNS n d k / pol.hNS k) =
        Function.update (fun k ↦ pol.deltaNS k / pol.hNS k) n (d / pol.hNS n) := by
      ext k; by_cases hk : k = n <;> simp [hk]
    rw [hfn]
    linarith [sum_update_sub (fun k ↦ pol.deltaNS k / pol.hNS k) n (d / pol.hNS n)]
  have hstop :
      (∑ n' : Fin N, ∑ k : Fin N, pol.deltaEW n' * Function.update pol.deltaNS n d k) =
        (∑ n' : Fin N, ∑ k : Fin N, pol.deltaEW n' * pol.deltaNS k) +
          (∑ n' : Fin N, pol.deltaEW n') * (d - pol.deltaNS n) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hd_sum]
    ring
  have htime_ew :
      (∑ n' : Fin N, (pol.deltaEW n' / pol.hEW n') *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ k : Fin N, Function.update pol.deltaNS n d k)) =
      (∑ n' : Fin N, (pol.deltaEW n' / pol.hEW n') *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ k : Fin N, pol.deltaNS k)) +
      (∑ n' : Fin N, pol.deltaEW n' / pol.hEW n') * (p.stopDelay * (d - pol.deltaNS n)) := by
    rw [hd_sum]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  have htime_ns :
      (∑ k : Fin N, (Function.update pol.deltaNS n d k / pol.hNS k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n')) =
      (∑ k : Fin N, (pol.deltaNS k / pol.hNS k) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n')) +
      (d / pol.hNS n - pol.deltaNS n / pol.hNS n) *
        ((N : ℝ) / p.cruiseSpeed + p.stopDelay * ∑ n' : Fin N, pol.deltaEW n') := by
    simp_rw [← Finset.sum_mul]
    rw [hq_sum]
    ring
  have hacc :
      (∑ k : Fin N, g.boAlNS k / (4 * p.walkSpeed * Function.update pol.deltaNS n d k)) =
        (∑ k : Fin N, g.boAlNS k / (4 * p.walkSpeed * pol.deltaNS k)) +
          (g.boAlNS n / (4 * p.walkSpeed * d) -
            g.boAlNS n / (4 * p.walkSpeed * pol.deltaNS n)) := by
    have hfn : (fun k ↦ g.boAlNS k / (4 * p.walkSpeed * Function.update pol.deltaNS n d k)) =
        Function.update (fun k ↦ g.boAlNS k / (4 * p.walkSpeed * pol.deltaNS k)) n
          (g.boAlNS n / (4 * p.walkSpeed * d)) := by
      ext k; by_cases hk : k = n <;> simp [hk]
    rw [hfn]
    linarith [sum_update_sub (fun k ↦ g.boAlNS k / (4 * p.walkSpeed * pol.deltaNS k)) n
      (g.boAlNS n / (4 * p.walkSpeed * d))]
  have hfl :
      (∑ k : Fin N, g.flNS k * Function.update pol.deltaNS n d k) =
        (∑ k : Fin N, g.flNS k * pol.deltaNS k) +
          (g.flNS n * d - g.flNS n * pol.deltaNS n) := by
    have hfn : (fun k ↦ g.flNS k * Function.update pol.deltaNS n d k) =
        Function.update (fun k ↦ g.flNS k * pol.deltaNS k) n (g.flNS n * d) := by
      ext k; by_cases hk : k = n <;> simp [hk]
    rw [hfn]
    linarith [sum_update_sub (fun k ↦ g.flNS k * pol.deltaNS k) n (g.flNS n * d)]
  rw [htime_ew, hd_sum, hq_sum, hstop, htime_ns, hacc, hfl, cdDensityNumerNS, cdDensityDenomNS]
  simp only [DiscreteHetPolicy.qEW_def]
  ring

/-- **Unconstrained east/west headway block optimality**:
when `cdHeadwayNumerEW > 0` and `cdHeadwayDenomEW > 0` (with `g.cellWidth > 0`), `cdCandHeadwayEW`
is strictly positive and globally minimizes `discreteHetTotalCost` along coordinate `h_{EW}(n')`. -/
theorem cdCandHeadwayEW_isMinOn {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n' : Fin N} (hcw : 0 < g.cellWidth)
    (hnum : 0 < cdHeadwayNumerEW p g pol n') (hden : 0 < cdHeadwayDenomEW g n') :
    0 < cdCandHeadwayEW p g pol n' ∧
      IsMinOn (fun h ↦ discreteHetTotalCost p g { pol with hEW := Function.update pol.hEW n' h })
        (Set.Ioi 0) (cdCandHeadwayEW p g pol n') := by
  have hA : 0 < (g.cellWidth / 2) * cdHeadwayNumerEW p g pol n' := by positivity
  have hB : 0 < (g.cellWidth / 2) * cdHeadwayDenomEW g n' := by positivity
  have hratio : ((g.cellWidth / 2) * cdHeadwayNumerEW p g pol n') /
      ((g.cellWidth / 2) * cdHeadwayDenomEW g n') =
      cdHeadwayNumerEW p g pol n' / cdHeadwayDenomEW g n' := by
    have hcw2 : g.cellWidth / 2 ≠ 0 := by positivity
    field_simp
  refine ⟨Real.sqrt_pos.mpr (div_pos hnum hden), fun h hh ↦ ?_⟩
  change discreteHetTotalCost p g (setHEW pol n' (cdCandHeadwayEW p g pol n')) ≤
    discreteHetTotalCost p g (setHEW pol n' h)
  have hmin := recipLinear_isMinOn_Ioi hA hB hh
  change _ ≤ _ at hmin
  rw [hratio, ← cdCandHeadwayEW] at hmin
  linarith [discreteHetTotalCost_setHEW_sub p g pol n' (cdCandHeadwayEW p g pol n') hcw.ne',
    discreteHetTotalCost_setHEW_sub p g pol n' h hcw.ne']

/-- **Capacity-constrained east/west headway block optimality**: when `0 < g.peakFlEW n'`,
`cdFeasibleHeadwayEW p g pol n'` satisfies the capacity bound and minimizes `discreteHetTotalCost`
over all positive headways `h > 0` satisfying `g.peakFlEW n' / (pol.deltaEW n' / h) ≤ C`. -/
theorem cdFeasibleHeadwayEW_isMinOn {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n' : Fin N} (hp : p.IsPos) (hcw : 0 < g.cellWidth)
    (hd : 0 < pol.deltaEW n') (hfl : 0 < g.peakFlEW n')
    (hnum : 0 < cdHeadwayNumerEW p g pol n') (hden : 0 < cdHeadwayDenomEW g n') :
    0 < cdFeasibleHeadwayEW p g pol n' ∧
      g.peakFlEW n' / (pol.deltaEW n' / cdFeasibleHeadwayEW p g pol n') ≤ p.vehCapacity ∧
      IsMinOn (fun h ↦ discreteHetTotalCost p g { pol with hEW := Function.update pol.hEW n' h })
        {h : ℝ | 0 < h ∧ g.peakFlEW n' / (pol.deltaEW n' / h) ≤ p.vehCapacity}
        (cdFeasibleHeadwayEW p g pol n') := by
  let u := p.vehCapacity * pol.deltaEW n' / g.peakFlEW n'
  have hu : 0 < u := div_pos (mul_pos hp.vehCapacity_pos hd) hfl
  have hcand : 0 < cdCandHeadwayEW p g pol n' := Real.sqrt_pos.mpr (div_pos hnum hden)
  have hval : cdFeasibleHeadwayEW p g pol n' = min (cdCandHeadwayEW p g pol n') u := by
    simp [cdFeasibleHeadwayEW, hfl, u]
  have hpos : 0 < cdFeasibleHeadwayEW p g pol n' := by
    rw [hval]
    exact lt_min hcand hu
  have hcap_iff : ∀ h : ℝ, 0 < h →
      (g.peakFlEW n' / (pol.deltaEW n' / h) ≤ p.vehCapacity ↔ h ≤ u) := by
    intro h hh
    have hq : 0 < pol.deltaEW n' / h := div_pos hd hh
    rw [div_le_iff₀ hq, mul_div_assoc', le_div_iff₀ hh, le_div_iff₀ hfl]
    constructor <;> intro hle <;> nlinarith
  refine ⟨hpos, (hcap_iff _ hpos).mpr (by rw [hval]; exact min_le_right _ _), fun h hh ↦ ?_⟩
  have hA : 0 < (g.cellWidth / 2) * cdHeadwayNumerEW p g pol n' := by positivity
  have hB : 0 < (g.cellWidth / 2) * cdHeadwayDenomEW g n' := by positivity
  have hratio : ((g.cellWidth / 2) * cdHeadwayNumerEW p g pol n') /
      ((g.cellWidth / 2) * cdHeadwayDenomEW g n') =
      cdHeadwayNumerEW p g pol n' / cdHeadwayDenomEW g n' := by
    have hcw2 : g.cellWidth / 2 ≠ 0 := by positivity
    field_simp
  have hmin := recipLinear_isMinOn_Ioc hA hB hu ⟨hh.1, (hcap_iff h hh.1).mp hh.2⟩
  change _ ≤ _ at hmin
  rw [hratio, ← cdCandHeadwayEW, ← hval] at hmin
  change discreteHetTotalCost p g (setHEW pol n' (cdFeasibleHeadwayEW p g pol n')) ≤
    discreteHetTotalCost p g (setHEW pol n' h)
  linarith [discreteHetTotalCost_setHEW_sub p g pol n' (cdFeasibleHeadwayEW p g pol n') hcw.ne',
    discreteHetTotalCost_setHEW_sub p g pol n' h hcw.ne']

/-- **Unconstrained north/south headway block optimality**: `cdCandHeadwayNS` is strictly
positive and globally
minimizes `discreteHetTotalCost` along coordinate `h_{NS}(n) > 0`. -/
theorem cdCandHeadwayNS_isMinOn {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n : Fin N} (hcw : 0 < g.cellWidth)
    (hnum : 0 < cdHeadwayNumerNS p g pol n) (hden : 0 < cdHeadwayDenomNS g n) :
    0 < cdCandHeadwayNS p g pol n ∧
      IsMinOn (fun h ↦ discreteHetTotalCost p g { pol with hNS := Function.update pol.hNS n h })
        (Set.Ioi 0) (cdCandHeadwayNS p g pol n) := by
  have hA : 0 < (g.cellWidth / 2) * cdHeadwayNumerNS p g pol n := by positivity
  have hB : 0 < (g.cellWidth / 2) * cdHeadwayDenomNS g n := by positivity
  have hratio : ((g.cellWidth / 2) * cdHeadwayNumerNS p g pol n) /
      ((g.cellWidth / 2) * cdHeadwayDenomNS g n) =
      cdHeadwayNumerNS p g pol n / cdHeadwayDenomNS g n := by
    have hcw2 : g.cellWidth / 2 ≠ 0 := by positivity
    field_simp
  refine ⟨Real.sqrt_pos.mpr (div_pos hnum hden), fun h hh ↦ ?_⟩
  change discreteHetTotalCost p g (setHNS pol n (cdCandHeadwayNS p g pol n)) ≤
    discreteHetTotalCost p g (setHNS pol n h)
  have hmin := recipLinear_isMinOn_Ioi hA hB hh
  change _ ≤ _ at hmin
  rw [hratio, ← cdCandHeadwayNS] at hmin
  linarith [discreteHetTotalCost_setHNS_sub p g pol n (cdCandHeadwayNS p g pol n) hcw.ne',
    discreteHetTotalCost_setHNS_sub p g pol n h hcw.ne']

/-- **Capacity-constrained north/south headway block optimality**: when `0 < g.peakFlNS n`,
`cdFeasibleHeadwayNS p g pol n` satisfies the capacity bound and minimizes `discreteHetTotalCost`
over all positive headways `h > 0` satisfying `g.peakFlNS n / (pol.deltaNS n / h) ≤ C`. -/
theorem cdFeasibleHeadwayNS_isMinOn {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n : Fin N} (hp : p.IsPos) (hcw : 0 < g.cellWidth)
    (hd : 0 < pol.deltaNS n) (hfl : 0 < g.peakFlNS n)
    (hnum : 0 < cdHeadwayNumerNS p g pol n) (hden : 0 < cdHeadwayDenomNS g n) :
    0 < cdFeasibleHeadwayNS p g pol n ∧
      g.peakFlNS n / (pol.deltaNS n / cdFeasibleHeadwayNS p g pol n) ≤ p.vehCapacity ∧
      IsMinOn (fun h ↦ discreteHetTotalCost p g { pol with hNS := Function.update pol.hNS n h })
        {h : ℝ | 0 < h ∧ g.peakFlNS n / (pol.deltaNS n / h) ≤ p.vehCapacity}
        (cdFeasibleHeadwayNS p g pol n) := by
  let u := p.vehCapacity * pol.deltaNS n / g.peakFlNS n
  have hu : 0 < u := div_pos (mul_pos hp.vehCapacity_pos hd) hfl
  have hcand : 0 < cdCandHeadwayNS p g pol n := Real.sqrt_pos.mpr (div_pos hnum hden)
  have hval : cdFeasibleHeadwayNS p g pol n = min (cdCandHeadwayNS p g pol n) u := by
    simp [cdFeasibleHeadwayNS, hfl, u]
  have hpos : 0 < cdFeasibleHeadwayNS p g pol n := by
    rw [hval]
    exact lt_min hcand hu
  have hcap_iff : ∀ h : ℝ, 0 < h →
      (g.peakFlNS n / (pol.deltaNS n / h) ≤ p.vehCapacity ↔ h ≤ u) := by
    intro h hh
    have hq : 0 < pol.deltaNS n / h := div_pos hd hh
    rw [div_le_iff₀ hq, mul_div_assoc', le_div_iff₀ hh, le_div_iff₀ hfl]
    constructor <;> intro hle <;> nlinarith
  refine ⟨hpos, (hcap_iff _ hpos).mpr (by rw [hval]; exact min_le_right _ _), fun h hh ↦ ?_⟩
  have hA : 0 < (g.cellWidth / 2) * cdHeadwayNumerNS p g pol n := by positivity
  have hB : 0 < (g.cellWidth / 2) * cdHeadwayDenomNS g n := by positivity
  have hratio : ((g.cellWidth / 2) * cdHeadwayNumerNS p g pol n) /
      ((g.cellWidth / 2) * cdHeadwayDenomNS g n) =
      cdHeadwayNumerNS p g pol n / cdHeadwayDenomNS g n := by
    have hcw2 : g.cellWidth / 2 ≠ 0 := by positivity
    field_simp
  have hmin := recipLinear_isMinOn_Ioc hA hB hu ⟨hh.1, (hcap_iff h hh.1).mp hh.2⟩
  change _ ≤ _ at hmin
  rw [hratio, ← cdCandHeadwayNS, ← hval] at hmin
  change discreteHetTotalCost p g (setHNS pol n (cdFeasibleHeadwayNS p g pol n)) ≤
    discreteHetTotalCost p g (setHNS pol n h)
  linarith [discreteHetTotalCost_setHNS_sub p g pol n (cdFeasibleHeadwayNS p g pol n) hcw.ne',
    discreteHetTotalCost_setHNS_sub p g pol n h hcw.ne']

/-- **East/west line-density block optimality**:
`cdCandDensityEW` is strictly positive and globally minimizes `discreteHetTotalCost` along
coordinate `\delta_{EW}(n') > 0`. -/
theorem cdCandDensityEW_isMinOn {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n' : Fin N}
    (hnum : 0 < cdDensityNumerEW p g n') (hden : 0 < cdDensityDenomEW p g pol n') :
    0 < cdCandDensityEW p g pol n' ∧
      IsMinOn
        (fun d ↦ discreteHetTotalCost p g { pol with deltaEW := Function.update pol.deltaEW n' d })
        (Set.Ioi 0) (cdCandDensityEW p g pol n') := by
  refine ⟨Real.sqrt_pos.mpr (div_pos hnum hden), fun d hd ↦ ?_⟩
  change discreteHetTotalCost p g (setDeltaEW pol n' (cdCandDensityEW p g pol n')) ≤
    discreteHetTotalCost p g (setDeltaEW pol n' d)
  have hmin := recipLinear_isMinOn_Ioi hnum hden hd
  change _ ≤ _ at hmin
  rw [← cdCandDensityEW] at hmin
  linarith [discreteHetTotalCost_setDeltaEW_sub p g pol n' (cdCandDensityEW p g pol n'),
    discreteHetTotalCost_setDeltaEW_sub p g pol n' d]

/-- **North/south line-density block optimality**:
`cdCandDensityNS` is strictly positive and globally minimizes `discreteHetTotalCost` along
coordinate `\delta_{NS}(n) > 0`. -/
theorem cdCandDensityNS_isMinOn {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n : Fin N}
    (hnum : 0 < cdDensityNumerNS p g n) (hden : 0 < cdDensityDenomNS p g pol n) :
    0 < cdCandDensityNS p g pol n ∧
      IsMinOn
        (fun d ↦ discreteHetTotalCost p g { pol with deltaNS := Function.update pol.deltaNS n d })
        (Set.Ioi 0) (cdCandDensityNS p g pol n) := by
  refine ⟨Real.sqrt_pos.mpr (div_pos hnum hden), fun d hd ↦ ?_⟩
  change discreteHetTotalCost p g (setDeltaNS pol n (cdCandDensityNS p g pol n)) ≤
    discreteHetTotalCost p g (setDeltaNS pol n d)
  have hmin := recipLinear_isMinOn_Ioi hnum hden hd
  change _ ≤ _ at hmin
  rw [← cdCandDensityNS] at hmin
  linarith [discreteHetTotalCost_setDeltaNS_sub p g pol n (cdCandDensityNS p g pol n),
    discreteHetTotalCost_setDeltaNS_sub p g pol n d]

/-! ### 3b. Full Coordinate Descent Sweep Monotonicity and Capacity Projection (Appendix C) -/

private theorem cdHeadwayNumerEW_pos {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost) (n' : Fin N) :
    0 < cdHeadwayNumerEW p g pol n' := by
  have hN : (0 : ℝ) < (N : ℝ) * g.cellWidth := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · exact Fin.elim0 n'
    · exact mul_pos (Nat.cast_pos.mpr hNpos) hg.1
  have hsum : 0 < ∑ n : Fin N, pol.deltaNS n :=
    Finset.sum_pos (fun n _ ↦ hpol.2.1 n) ⟨n', Finset.mem_univ n'⟩
  have h1 : 0 ≤ p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot :=
    div_nonneg (mul_nonneg hp.unitVehDistCost_nonneg hN.le) hp.vot_pos.le
  have h2 : 0 ≤ p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) :=
    div_nonneg (mul_nonneg hp.unitVehTimeCost_nonneg hN.le)
      (mul_pos hp.vot_pos hp.cruiseSpeed_pos).le
  have h3 :
      0 ≤ p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hp.unitVehTimeCost_nonneg hp.stopDelay_nonneg)
      hp.vot_pos.le) hg.1.le) hsum.le
  have hbr : 0 < p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
      p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
      p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n := by
    rcases hcost with hd | ht
    · have : 0 < p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot :=
        div_pos (mul_pos hd hN) hp.vot_pos
      linarith
    · have : 0 < p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) :=
        div_pos (mul_pos ht hN) (mul_pos hp.vot_pos hp.cruiseSpeed_pos)
      linarith
  exact mul_pos (mul_pos (by norm_num) (hpol.1 n')) hbr

private theorem cdHeadwayNumerNS_pos {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost) (n : Fin N) :
    0 < cdHeadwayNumerNS p g pol n := by
  have hN : (0 : ℝ) < (N : ℝ) * g.cellWidth := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · exact Fin.elim0 n
    · exact mul_pos (Nat.cast_pos.mpr hNpos) hg.1
  have hsum : 0 < ∑ n' : Fin N, pol.deltaEW n' :=
    Finset.sum_pos (fun n' _ ↦ hpol.1 n') ⟨n, Finset.mem_univ n⟩
  have h1 : 0 ≤ p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot :=
    div_nonneg (mul_nonneg hp.unitVehDistCost_nonneg hN.le) hp.vot_pos.le
  have h2 : 0 ≤ p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) :=
    div_nonneg (mul_nonneg hp.unitVehTimeCost_nonneg hN.le)
      (mul_pos hp.vot_pos hp.cruiseSpeed_pos).le
  have h3 :
      0 ≤ p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n' : Fin N, pol.deltaEW n' :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hp.unitVehTimeCost_nonneg hp.stopDelay_nonneg)
      hp.vot_pos.le) hg.1.le) hsum.le
  have hbr : 0 < p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
      p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
      p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n' : Fin N, pol.deltaEW n' := by
    rcases hcost with hd | ht
    · have : 0 < p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot :=
        div_pos (mul_pos hd hN) hp.vot_pos
      linarith
    · have : 0 < p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) :=
        div_pos (mul_pos ht hN) (mul_pos hp.vot_pos hp.cruiseSpeed_pos)
      linarith
  exact mul_pos (mul_pos (by norm_num) (hpol.2.1 n)) hbr

private theorem cdDensityDenomEW_pos {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost) (n' : Fin N) :
    0 < cdDensityDenomEW p g pol n' := by
  have hnum := cdHeadwayNumerEW_pos hp hg hpol hcost n'
  have h4 : 0 < 4 * pol.deltaEW n' := mul_pos (by norm_num) (hpol.1 n')
  have hbr : 0 < p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
      p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
      p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n :=
    pos_of_mul_pos_right hnum h4.le
  have hN : 0 ≤ (N : ℝ) * g.cellWidth := mul_nonneg (Nat.cast_nonneg N) hg.1.le
  have h1 : 0 ≤ p.unitLineCost * ((N : ℝ) * g.cellWidth) / p.vot :=
    div_nonneg (mul_nonneg hp.unitLineCost_nonneg hN) hp.vot_pos.le
  have h2 : 0 ≤ 2 * p.unitStopCost / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hp.unitStopCost_nonneg)
      hp.vot_pos.le) hg.1.le) (Finset.sum_nonneg fun n _ ↦ (hpol.2.1 n).le)
  have h3 : 0 < (1 / pol.hEW n') *
      (p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
       p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
       p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n) :=
    mul_pos (one_div_pos.mpr (hpol.2.2.1 n')) hbr
  have h5 : 0 ≤ p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.qNS n :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hp.unitVehTimeCost_nonneg hp.stopDelay_nonneg)
      hp.vot_pos.le) hg.1.le) (Finset.sum_nonneg fun n _ ↦ (DiscreteHetPolicy.qNS_pos hpol n).le)
  have h6 : 0 ≤ p.stopDelay * g.flEW n' := mul_nonneg hp.stopDelay_nonneg (hg.2.2.2.2.2.1 n')
  have hcw : 0 < 2 * g.cellWidth := mul_pos (by norm_num) hg.1
  have htot : 0 < p.unitLineCost * ((N : ℝ) * g.cellWidth) / p.vot +
      2 * p.unitStopCost / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n +
      (1 / pol.hEW n') *
        (p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
         p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
         p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n) +
      p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.qNS n := by
    linarith
  have hmul : 0 < 2 * g.cellWidth * _ := mul_pos hcw htot
  dsimp only [cdDensityDenomEW]
  linarith

private theorem cdDensityDenomNS_pos {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost) (n : Fin N) :
    0 < cdDensityDenomNS p g pol n := by
  have hnum := cdHeadwayNumerNS_pos hp hg hpol hcost n
  have h4 : 0 < 4 * pol.deltaNS n := mul_pos (by norm_num) (hpol.2.1 n)
  have hbr : 0 < p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
      p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
      p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n' : Fin N, pol.deltaEW n' :=
    pos_of_mul_pos_right hnum h4.le
  have hN : 0 ≤ (N : ℝ) * g.cellWidth := mul_nonneg (Nat.cast_nonneg N) hg.1.le
  have h1 : 0 ≤ p.unitLineCost * ((N : ℝ) * g.cellWidth) / p.vot :=
    div_nonneg (mul_nonneg hp.unitLineCost_nonneg hN) hp.vot_pos.le
  have h2 : 0 ≤ 2 * p.unitStopCost / p.vot * g.cellWidth * ∑ n' : Fin N, pol.deltaEW n' :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hp.unitStopCost_nonneg)
      hp.vot_pos.le) hg.1.le) (Finset.sum_nonneg fun n' _ ↦ (hpol.1 n').le)
  have h3 : 0 < (1 / pol.hNS n) *
      (p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
       p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
       p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n' : Fin N, pol.deltaEW n') :=
    mul_pos (one_div_pos.mpr (hpol.2.2.2 n)) hbr
  have h5 : 0 ≤ p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n' : Fin N, pol.qEW n' :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hp.unitVehTimeCost_nonneg hp.stopDelay_nonneg)
      hp.vot_pos.le) hg.1.le) (Finset.sum_nonneg fun n' _ ↦ (DiscreteHetPolicy.qEW_pos hpol n').le)
  have h6 : 0 ≤ p.stopDelay * g.flNS n := mul_nonneg hp.stopDelay_nonneg (hg.2.2.2.2.2.2.1 n)
  have hcw : 0 < 2 * g.cellWidth := mul_pos (by norm_num) hg.1
  have htot : 0 < p.unitLineCost * ((N : ℝ) * g.cellWidth) / p.vot +
      2 * p.unitStopCost / p.vot * g.cellWidth * ∑ n' : Fin N, pol.deltaEW n' +
      (1 / pol.hNS n) *
        (p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
         p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
         p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n' : Fin N, pol.deltaEW n') +
      p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n' : Fin N, pol.qEW n' := by
    linarith
  have hmul : 0 < 2 * g.cellWidth * _ := mul_pos hcw htot
  dsimp only [cdDensityDenomNS]
  linarith

private theorem cdFeasibleHeadwayEW_pos_and_cap {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n' : Fin N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hnum : 0 < cdHeadwayNumerEW p g pol n') (hden : 0 < cdHeadwayDenomEW g n') :
    0 < cdFeasibleHeadwayEW p g pol n' ∧
      g.peakFlEW n' / (pol.deltaEW n' / cdFeasibleHeadwayEW p g pol n') ≤ p.vehCapacity := by
  by_cases hfl : 0 < g.peakFlEW n'
  · have h := cdFeasibleHeadwayEW_isMinOn hp hg.1 (hpol.1 n') hfl hnum hden
    exact ⟨h.1, h.2.1⟩
  · have hfl0 : g.peakFlEW n' = 0 := le_antisymm (not_lt.mp hfl) (hg.2.2.2.2.2.2.2.2.2.1 n')
    have hcand : 0 < cdCandHeadwayEW p g pol n' := Real.sqrt_pos.mpr (div_pos hnum hden)
    have hval : cdFeasibleHeadwayEW p g pol n' = cdCandHeadwayEW p g pol n' := by
      simp [cdFeasibleHeadwayEW, hfl]
    rw [hval, hfl0, zero_div]
    exact ⟨hcand, hp.vehCapacity_pos.le⟩

private theorem cdFeasibleHeadwayNS_pos_and_cap {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n : Fin N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hnum : 0 < cdHeadwayNumerNS p g pol n) (hden : 0 < cdHeadwayDenomNS g n) :
    0 < cdFeasibleHeadwayNS p g pol n ∧
      g.peakFlNS n / (pol.deltaNS n / cdFeasibleHeadwayNS p g pol n) ≤ p.vehCapacity := by
  by_cases hfl : 0 < g.peakFlNS n
  · have h := cdFeasibleHeadwayNS_isMinOn hp hg.1 (hpol.2.1 n) hfl hnum hden
    exact ⟨h.1, h.2.1⟩
  · have hfl0 : g.peakFlNS n = 0 := le_antisymm (not_lt.mp hfl) (hg.2.2.2.2.2.2.2.2.2.2 n)
    have hcand : 0 < cdCandHeadwayNS p g pol n := Real.sqrt_pos.mpr (div_pos hnum hden)
    have hval : cdFeasibleHeadwayNS p g pol n = cdCandHeadwayNS p g pol n := by
      simp [cdFeasibleHeadwayNS, hfl]
    rw [hval, hfl0, zero_div]
    exact ⟨hcand, hp.vehCapacity_pos.le⟩

private theorem cdFeasibleHeadwayEW_le_of_cap {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n' : Fin N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcap : g.peakFlEW n' / pol.qEW n' ≤ p.vehCapacity)
    (hnum : 0 < cdHeadwayNumerEW p g pol n') (hden : 0 < cdHeadwayDenomEW g n') :
    discreteHetTotalCost p g
      { pol with hEW := Function.update pol.hEW n' (cdFeasibleHeadwayEW p g pol n') } ≤
      discreteHetTotalCost p g pol := by
  by_cases hfl : 0 < g.peakFlEW n'
  · have h := (cdFeasibleHeadwayEW_isMinOn hp hg.1 (hpol.1 n') hfl hnum hden).2.2
      ⟨hpol.2.2.1 n', by simpa [DiscreteHetPolicy.qEW_def] using hcap⟩
    simpa [Function.update_eq_self] using h
  · have hval : cdFeasibleHeadwayEW p g pol n' = cdCandHeadwayEW p g pol n' := by
      simp [cdFeasibleHeadwayEW, hfl]
    rw [hval]
    have h := (cdCandHeadwayEW_isMinOn hg.1 hnum hden).2 (hpol.2.2.1 n')
    simpa [Function.update_eq_self] using h

private theorem cdFeasibleHeadwayNS_le_of_cap {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} {n : Fin N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcap : g.peakFlNS n / pol.qNS n ≤ p.vehCapacity)
    (hnum : 0 < cdHeadwayNumerNS p g pol n) (hden : 0 < cdHeadwayDenomNS g n) :
    discreteHetTotalCost p g
      { pol with hNS := Function.update pol.hNS n (cdFeasibleHeadwayNS p g pol n) } ≤
      discreteHetTotalCost p g pol := by
  by_cases hfl : 0 < g.peakFlNS n
  · have h := (cdFeasibleHeadwayNS_isMinOn hp hg.1 (hpol.2.1 n) hfl hnum hden).2.2
      ⟨hpol.2.2.2 n, by simpa [DiscreteHetPolicy.qNS_def] using hcap⟩
    simpa [Function.update_eq_self] using h
  · have hval : cdFeasibleHeadwayNS p g pol n = cdCandHeadwayNS p g pol n := by
      simp [cdFeasibleHeadwayNS, hfl]
    rw [hval]
    have h := (cdCandHeadwayNS_isMinOn hg.1 hnum hden).2 (hpol.2.2.2 n)
    simpa [Function.update_eq_self] using h

/-- Sequential east/west capacity-projected headway block pass across `n' : Fin N`
(Steps 2 & 4 of Appendix C). -/
noncomputable def cdStepHEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : DiscreteHetPolicy N :=
  (List.finRange N).foldl
    (fun q n' ↦ { q with hEW := Function.update q.hEW n' (cdFeasibleHeadwayEW p g q n') }) pol

/-- Sequential north/south capacity-projected headway block pass across `n : Fin N`
(Steps 2 & 4 of Appendix C). -/
noncomputable def cdStepHNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : DiscreteHetPolicy N :=
  (List.finRange N).foldl
    (fun q n ↦ { q with hNS := Function.update q.hNS n (cdFeasibleHeadwayNS p g q n) }) pol

/-- Sequential east/west line-density block pass across `n' : Fin N`
(Step 3 of Appendix C). -/
noncomputable def cdStepDeltaEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : DiscreteHetPolicy N :=
  (List.finRange N).foldl
    (fun q n' ↦ { q with deltaEW := Function.update q.deltaEW n' (cdCandDensityEW p g q n') }) pol

/-- Sequential north/south line-density block pass across `n : Fin N`
(Step 3 of Appendix C). -/
noncomputable def cdStepDeltaNS {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : DiscreteHetPolicy N :=
  (List.finRange N).foldl
    (fun q n ↦ { q with deltaNS := Function.update q.deltaNS n (cdCandDensityNS p g q n) }) pol

/-- Capacity-projecting headway pass (`Step 4` of Appendix C), updating all east/west and
north/south headways
via `cdFeasibleHeadwayEW` and `cdFeasibleHeadwayNS`. -/
noncomputable def cdProjectHeadways {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : DiscreteHetPolicy N :=
  cdStepHNS p g (cdStepHEW p g pol)

/-- One complete alternating block coordinate descent sweep (`Steps 2–5` of Appendix C) across
all `4 N` decision coordinates
`(h_{EW}, h_{NS}, \delta_{EW}, \delta_{NS})`. -/
noncomputable def cdSweep {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) : DiscreteHetPolicy N :=
  cdStepDeltaNS p g (cdStepDeltaEW p g (cdProjectHeadways p g pol))

private theorem cdStepHEW_spec {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (hp : p.IsPos) (hg : g.IsNonneg) (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrEW : ∀ n', 0 < g.boTrEW n') (pol : DiscreteHetPolicy N) (hpol : pol.IsPos) :
    (cdStepHEW p g pol).IsPos ∧
      (∀ n', g.peakFlEW n' / (cdStepHEW p g pol).qEW n' ≤ p.vehCapacity) ∧
      (∀ n, (cdStepHEW p g pol).deltaNS n = pol.deltaNS n) ∧
      (∀ n, (cdStepHEW p g pol).hNS n = pol.hNS n) ∧
      (discreteHetSatisfiesCapacity p g pol →
        discreteHetTotalCost p g (cdStepHEW p g pol) ≤ discreteHetTotalCost p g pol) := by
  suffices h : ∀ (L : List (Fin N)) (q : DiscreteHetPolicy N),
      q.IsPos →
      (∀ n' ∉ L, g.peakFlEW n' / q.qEW n' ≤ p.vehCapacity) →
      let q' := L.foldl
        (fun r n' ↦ { r with hEW := Function.update r.hEW n' (cdFeasibleHeadwayEW p g r n') }) q
      q'.IsPos ∧
        (∀ n', g.peakFlEW n' / q'.qEW n' ≤ p.vehCapacity) ∧
        (∀ n, q'.deltaNS n = q.deltaNS n) ∧
        (∀ n, q'.hNS n = q.hNS n) ∧
        ((∀ n' ∈ L, g.peakFlEW n' / q.qEW n' ≤ p.vehCapacity) →
          discreteHetTotalCost p g q' ≤ discreteHetTotalCost p g q) by
    have h0 := h (List.finRange N) pol hpol (fun n' hn' ↦ absurd (List.mem_finRange n') hn')
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, fun hcap ↦ h0.2.2.2.2 fun n' _ ↦ hcap.1 n'⟩
  intro L
  induction L with
  | nil =>
    intro q hq hcap
    exact ⟨hq, fun n' ↦ hcap n' (by simp), fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ le_rfl⟩
  | cons a tl ih =>
    intro q hq hcap_out
    have hnum := cdHeadwayNumerEW_pos hp hg hq hcost a
    have hden : 0 < cdHeadwayDenomEW g a := div_pos (hboTrEW a) hg.1
    have hfeas := cdFeasibleHeadwayEW_pos_and_cap hp hg hq hnum hden
    let q1 : DiscreteHetPolicy N :=
      { q with hEW := Function.update q.hEW a (cdFeasibleHeadwayEW p g q a) }
    have hq1_pos : q1.IsPos := by
      refine ⟨hq.1, hq.2.1, fun n' ↦ ?_, hq.2.2.2⟩
      by_cases hn : n' = a
      · subst hn; simpa [q1] using hfeas.1
      · simpa [q1, hn] using hq.2.2.1 n'
    have hq1_out : ∀ n' ∉ tl, g.peakFlEW n' / q1.qEW n' ≤ p.vehCapacity := by
      intro n' hn'
      by_cases hna : n' = a
      · subst hna; simpa [q1, DiscreteHetPolicy.qEW_def] using hfeas.2
      · have hnot : n' ∉ a :: tl := by simp [hna, hn']
        simpa [q1, DiscreteHetPolicy.qEW_def, hna] using hcap_out n' hnot
    have hih := ih q1 hq1_pos hq1_out
    refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, fun hcap_in ↦ ?_⟩
    have hstep1 := cdFeasibleHeadwayEW_le_of_cap hp hg hq (hcap_in a (by simp)) hnum hden
    have hstep2 := hih.2.2.2.2 fun n' hn' ↦ by
      by_cases hna : n' = a
      · subst hna; simpa [q1, DiscreteHetPolicy.qEW_def] using hfeas.2
      · simpa [q1, DiscreteHetPolicy.qEW_def, hna] using hcap_in n' (by simp [hn'])
    exact hstep2.trans hstep1

private theorem cdStepHNS_spec {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (hp : p.IsPos) (hg : g.IsNonneg) (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrNS : ∀ n, 0 < g.boTrNS n) (pol : DiscreteHetPolicy N) (hpol : pol.IsPos) :
    (cdStepHNS p g pol).IsPos ∧
      (∀ n, g.peakFlNS n / (cdStepHNS p g pol).qNS n ≤ p.vehCapacity) ∧
      (∀ n', (cdStepHNS p g pol).deltaEW n' = pol.deltaEW n') ∧
      (∀ n', (cdStepHNS p g pol).hEW n' = pol.hEW n') ∧
      ((∀ n, g.peakFlNS n / pol.qNS n ≤ p.vehCapacity) →
        discreteHetTotalCost p g (cdStepHNS p g pol) ≤ discreteHetTotalCost p g pol) := by
  suffices h : ∀ (L : List (Fin N)) (q : DiscreteHetPolicy N),
      q.IsPos →
      (∀ n ∉ L, g.peakFlNS n / q.qNS n ≤ p.vehCapacity) →
      let q' := L.foldl
        (fun r n ↦ { r with hNS := Function.update r.hNS n (cdFeasibleHeadwayNS p g r n) }) q
      q'.IsPos ∧
        (∀ n, g.peakFlNS n / q'.qNS n ≤ p.vehCapacity) ∧
        (∀ n', q'.deltaEW n' = q.deltaEW n') ∧
        (∀ n', q'.hEW n' = q.hEW n') ∧
        ((∀ n ∈ L, g.peakFlNS n / q.qNS n ≤ p.vehCapacity) →
          discreteHetTotalCost p g q' ≤ discreteHetTotalCost p g q) by
    have h0 := h (List.finRange N) pol hpol (fun n hn ↦ absurd (List.mem_finRange n) hn)
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, fun hcap ↦ h0.2.2.2.2 fun n _ ↦ hcap n⟩
  intro L
  induction L with
  | nil =>
    intro q hq hcap
    exact ⟨hq, fun n ↦ hcap n (by simp), fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ le_rfl⟩
  | cons a tl ih =>
    intro q hq hcap_out
    have hnum := cdHeadwayNumerNS_pos hp hg hq hcost a
    have hden : 0 < cdHeadwayDenomNS g a := div_pos (hboTrNS a) hg.1
    have hfeas := cdFeasibleHeadwayNS_pos_and_cap hp hg hq hnum hden
    let q1 : DiscreteHetPolicy N :=
      { q with hNS := Function.update q.hNS a (cdFeasibleHeadwayNS p g q a) }
    have hq1_pos : q1.IsPos := by
      refine ⟨hq.1, hq.2.1, hq.2.2.1, fun n ↦ ?_⟩
      by_cases hn : n = a
      · subst hn; simpa [q1] using hfeas.1
      · simpa [q1, hn] using hq.2.2.2 n
    have hq1_out : ∀ n ∉ tl, g.peakFlNS n / q1.qNS n ≤ p.vehCapacity := by
      intro n hn
      by_cases hna : n = a
      · subst hna; simpa [q1, DiscreteHetPolicy.qNS_def] using hfeas.2
      · have hnot : n ∉ a :: tl := by simp [hna, hn]
        simpa [q1, DiscreteHetPolicy.qNS_def, hna] using hcap_out n hnot
    have hih := ih q1 hq1_pos hq1_out
    refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, fun hcap_in ↦ ?_⟩
    have hstep1 := cdFeasibleHeadwayNS_le_of_cap hp hg hq (hcap_in a (by simp)) hnum hden
    have hstep2 := hih.2.2.2.2 fun n hn ↦ by
      by_cases hna : n = a
      · subst hna; simpa [q1, DiscreteHetPolicy.qNS_def] using hfeas.2
      · simpa [q1, DiscreteHetPolicy.qNS_def, hna] using hcap_in n (by simp [hn])
    exact hstep2.trans hstep1

private theorem cdStepDeltaEW_spec {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (hp : p.IsPos) (hg : g.IsNonneg) (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboAlEW : ∀ n', 0 < g.boAlEW n') (pol : DiscreteHetPolicy N) (hpol : pol.IsPos) :
    (cdStepDeltaEW p g pol).IsPos ∧
      discreteHetTotalCost p g (cdStepDeltaEW p g pol) ≤ discreteHetTotalCost p g pol := by
  suffices h : ∀ (L : List (Fin N)) (q : DiscreteHetPolicy N),
      q.IsPos →
      let q' := L.foldl
        (fun r n' ↦ { r with deltaEW := Function.update r.deltaEW n' (cdCandDensityEW p g r n') }) q
      q'.IsPos ∧ discreteHetTotalCost p g q' ≤ discreteHetTotalCost p g q by
    exact h (List.finRange N) pol hpol
  intro L
  induction L with
  | nil => intro q hq; exact ⟨hq, le_rfl⟩
  | cons a tl ih =>
    intro q hq
    have hnum : 0 < cdDensityNumerEW p g a :=
      div_pos (mul_pos hp.walkFactor_pos (hboAlEW a)) (mul_pos (by norm_num) hp.walkSpeed_pos)
    have hopt := cdCandDensityEW_isMinOn hnum (cdDensityDenomEW_pos hp hg hq hcost a)
    let q1 : DiscreteHetPolicy N :=
      { q with deltaEW := Function.update q.deltaEW a (cdCandDensityEW p g q a) }
    have hq1_pos : q1.IsPos := by
      refine ⟨fun n' ↦ ?_, hq.2.1, hq.2.2.1, hq.2.2.2⟩
      by_cases hn : n' = a
      · subst hn; simpa [q1] using hopt.1
      · simpa [q1, hn] using hq.1 n'
    have hstep1 : discreteHetTotalCost p g q1 ≤ discreteHetTotalCost p g q := by
      simpa [q1, Function.update_eq_self] using hopt.2 (hq.1 a)
    have hih := ih q1 hq1_pos
    exact ⟨hih.1, hih.2.trans hstep1⟩

private theorem cdStepDeltaNS_spec {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (hp : p.IsPos) (hg : g.IsNonneg) (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboAlNS : ∀ n, 0 < g.boAlNS n) (pol : DiscreteHetPolicy N) (hpol : pol.IsPos) :
    (cdStepDeltaNS p g pol).IsPos ∧
      discreteHetTotalCost p g (cdStepDeltaNS p g pol) ≤ discreteHetTotalCost p g pol := by
  suffices h : ∀ (L : List (Fin N)) (q : DiscreteHetPolicy N),
      q.IsPos →
      let q' := L.foldl
        (fun r n ↦ { r with deltaNS := Function.update r.deltaNS n (cdCandDensityNS p g r n) }) q
      q'.IsPos ∧ discreteHetTotalCost p g q' ≤ discreteHetTotalCost p g q by
    exact h (List.finRange N) pol hpol
  intro L
  induction L with
  | nil => intro q hq; exact ⟨hq, le_rfl⟩
  | cons a tl ih =>
    intro q hq
    have hnum : 0 < cdDensityNumerNS p g a :=
      div_pos (mul_pos hp.walkFactor_pos (hboAlNS a)) (mul_pos (by norm_num) hp.walkSpeed_pos)
    have hopt := cdCandDensityNS_isMinOn hnum (cdDensityDenomNS_pos hp hg hq hcost a)
    let q1 : DiscreteHetPolicy N :=
      { q with deltaNS := Function.update q.deltaNS a (cdCandDensityNS p g q a) }
    have hq1_pos : q1.IsPos := by
      refine ⟨hq.1, fun n ↦ ?_, hq.2.2.1, hq.2.2.2⟩
      by_cases hn : n = a
      · subst hn; simpa [q1] using hopt.1
      · simpa [q1, hn] using hq.2.1 n
    have hstep1 : discreteHetTotalCost p g q1 ≤ discreteHetTotalCost p g q := by
      simpa [q1, Function.update_eq_self] using hopt.2 (hq.2.1 a)
    have hih := ih q1 hq1_pos
    exact ⟨hih.1, hih.2.trans hstep1⟩

/-- `cdProjectHeadways` preserves strict policy positivity (`DiscreteHetPolicy.IsPos`). -/
theorem cdProjectHeadways_isPos {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrEW : ∀ n', 0 < g.boTrEW n') (hboTrNS : ∀ n, 0 < g.boTrNS n) :
    (cdProjectHeadways p g pol).IsPos :=
  (cdStepHNS_spec p g hp hg hcost hboTrNS _
    (cdStepHEW_spec p g hp hg hcost hboTrEW pol hpol).1).1

/-- `cdProjectHeadways` enforces `discreteHetSatisfiesCapacity` across all `2 N` corridors. -/
theorem cdProjectHeadways_satisfiesCapacity {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrEW : ∀ n', 0 < g.boTrEW n') (hboTrNS : ∀ n, 0 < g.boTrNS n) :
    discreteHetSatisfiesCapacity p g (cdProjectHeadways p g pol) := by
  have hEW := cdStepHEW_spec p g hp hg hcost hboTrEW pol hpol
  have hNS := cdStepHNS_spec p g hp hg hcost hboTrNS (cdStepHEW p g pol) hEW.1
  refine ⟨fun n' ↦ ?_, hNS.2.1⟩
  have hq : (cdProjectHeadways p g pol).qEW n' = (cdStepHEW p g pol).qEW n' := by
    change (cdStepHNS p g (cdStepHEW p g pol)).qEW n' = (cdStepHEW p g pol).qEW n'
    rw [DiscreteHetPolicy.qEW_def, DiscreteHetPolicy.qEW_def, hNS.2.2.1, hNS.2.2.2.1]
  rw [hq]
  exact hEW.2.1 n'

/-- `cdProjectHeadways` monotonically decreases `discreteHetTotalCost` from any capacity-feasible
positive policy. -/
theorem discreteHetTotalCost_cdProjectHeadways_le {N : ℕ} {p : TransitParams}
    {g : DiscreteHetGrid N} {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg)
    (hpol : pol.IsPos) (hcap : discreteHetSatisfiesCapacity p g pol)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrEW : ∀ n', 0 < g.boTrEW n') (hboTrNS : ∀ n, 0 < g.boTrNS n) :
    discreteHetTotalCost p g (cdProjectHeadways p g pol) ≤ discreteHetTotalCost p g pol := by
  have hEW := cdStepHEW_spec p g hp hg hcost hboTrEW pol hpol
  have hNS := cdStepHNS_spec p g hp hg hcost hboTrNS (cdStepHEW p g pol) hEW.1
  have hcapNS : ∀ n, g.peakFlNS n / (cdStepHEW p g pol).qNS n ≤ p.vehCapacity := by
    intro n
    have hq : (cdStepHEW p g pol).qNS n = pol.qNS n := by
      rw [DiscreteHetPolicy.qNS_def, DiscreteHetPolicy.qNS_def, hEW.2.2.1, hEW.2.2.2.1]
    rw [hq]
    exact hcap.2 n
  exact (hNS.2.2.2.2 hcapNS).trans (hEW.2.2.2.2 hcap)

/-- A full coordinate descent sweep `cdSweep` preserves strict policy positivity
(`DiscreteHetPolicy.IsPos`). -/
theorem cdSweep_isPos {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrEW : ∀ n', 0 < g.boTrEW n') (hboTrNS : ∀ n, 0 < g.boTrNS n)
    (hboAlEW : ∀ n', 0 < g.boAlEW n') (hboAlNS : ∀ n, 0 < g.boAlNS n) :
    (cdSweep p g pol).IsPos := by
  have hproj := cdProjectHeadways_isPos hp hg hpol hcost hboTrEW hboTrNS
  have hdEW := cdStepDeltaEW_spec p g hp hg hcost hboAlEW _ hproj
  exact (cdStepDeltaNS_spec p g hp hg hcost hboAlNS _ hdEW.1).1

/-- **Monotonic descent of the Appendix C sweep** (`\label{app3}`, Step 5): starting from any
capacity-feasible positive policy `pol`, one complete sweep `cdSweep p g pol` never increases
`discreteHetTotalCost`. -/
theorem discreteHetTotalCost_cdSweep_le {N : ℕ} {p : TransitParams} {g : DiscreteHetGrid N}
    {pol : DiscreteHetPolicy N} (hp : p.IsPos) (hg : g.IsNonneg) (hpol : pol.IsPos)
    (hcap : discreteHetSatisfiesCapacity p g pol)
    (hcost : 0 < p.unitVehDistCost ∨ 0 < p.unitVehTimeCost)
    (hboTrEW : ∀ n', 0 < g.boTrEW n') (hboTrNS : ∀ n, 0 < g.boTrNS n)
    (hboAlEW : ∀ n', 0 < g.boAlEW n') (hboAlNS : ∀ n, 0 < g.boAlNS n) :
    discreteHetTotalCost p g (cdSweep p g pol) ≤ discreteHetTotalCost p g pol := by
  have hproj_pos := cdProjectHeadways_isPos hp hg hpol hcost hboTrEW hboTrNS
  have hproj_le := discreteHetTotalCost_cdProjectHeadways_le hp hg hpol hcap hcost hboTrEW hboTrNS
  have hdEW := cdStepDeltaEW_spec p g hp hg hcost hboAlEW _ hproj_pos
  have hdNS := cdStepDeltaNS_spec p g hp hg hcost hboAlNS _ hdEW.1
  exact hdNS.2.trans (hdEW.2.trans hproj_le)

end BlockOptimality

/-! ### 4. Appendix C Formula Discrepancies and Counterexamples -/

section ErrataWitnesses

private theorem two_mul_sqrt_lt_recipLinear {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hne : x ^ 2 ≠ a / b) : 2 * Real.sqrt (a * b) < a / x + b * x := by
  refine lt_of_le_of_ne (recipLinear_ge_two_mul_sqrt ha.le hb.le hx) fun heq ↦ hne ?_
  have hsq : (a / x - b * x) ^ 2 = 0 := by
    have hid : (a / x - b * x) ^ 2 = (a / x + b * x) ^ 2 - 4 * ((a / x) * (b * x)) := by ring
    have hprod : (a / x) * (b * x) = a * b := by field_simp [hx.ne']
    have hrt : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
    rw [hid, ← heq, hprod,
      show (2 * Real.sqrt (a * b)) ^ 2 = 4 * Real.sqrt (a * b) ^ 2 by ring, hrt]
    ring
  have hdiff : a / x = b * x := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [div_eq_iff hx.ne'] at hdiff
  have hmul : b * x ^ 2 = a := by linarith [show b * x * x = b * x ^ 2 by ring]
  exact eq_div_of_mul_eq hb.ne' (by linarith)

/-- Verbatim printed candidate east/west headway formula in Appendix C, which prints `2
\delta_{EW}` instead of `4 \delta_{EW}`
in the numerator and divides by the `{E, W}`-only boarding+alighting row sum
`boAlEW_dir / g.cellWidth = \Delta \sum_n (\lambda_{bo}^{EW} + \lambda_{al}^{EW})` rather than
the 4-direction boarding+transferring row sum `g.boTrEW n' / g.cellWidth`. -/
noncomputable def printedCdHeadwayEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (boAlEW_dir : ℝ) (n' : Fin N) : ℝ :=
  Real.sqrt
    ((2 * pol.deltaEW n' *
      (p.unitVehDistCost * ((N : ℝ) * g.cellWidth) / p.vot +
       p.unitVehTimeCost * ((N : ℝ) * g.cellWidth) / (p.vot * p.cruiseSpeed) +
       p.unitVehTimeCost * p.stopDelay / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n)) /
     (boAlEW_dir / g.cellWidth))

/-- Verbatim printed east/west line-density formula in Appendix C
(`\label{Eq_coordinate_descent_hetnet_delta}` evaluated at `\omega_w = \beta_w`), which retains
an uncancelled factor `2 \Delta` relative to the denominator (`\Delta / (4 v_w)` instead of
`1 / (8 v_w)`) and prints `\pi_s / \mu` instead of `2 \pi_s / \mu` on the stop-cost term. -/
noncomputable def printedCdDensityEW {N : ℕ} (p : TransitParams) (g : DiscreteHetGrid N)
    (pol : DiscreteHetPolicy N) (n' : Fin N) : ℝ :=
  Real.sqrt
    ((p.walkFactor * g.boAlEW n' / (4 * p.walkSpeed)) /
     ((cdDensityDenomEW p g pol n' -
         2 * g.cellWidth *
           (p.unitStopCost / p.vot * g.cellWidth * ∑ n : Fin N, pol.deltaNS n)) /
       (2 * g.cellWidth)))

/-- Concrete Erratum 4a counterexample on `paperBenchmarkParams 25`,
`DiscreteHetGrid.ofDemandField 2 5 asymmetricBenchmarkDemand`, and `benchmarkDiscreteHetPolicy` at
row `n' = 0`: the verbatim printed update `printedCdHeadwayEW` (with `{E, W}`-only
boarding+alighting sum `boAlEW_dir = 26,500`) does not equal the true block minimizer
`cdCandHeadwayEW` and yields strictly higher `discreteHetTotalCost`. -/
theorem paperBenchmark_printedCdHeadwayEW_suboptimal :
    let p := paperBenchmarkParams 25
    let g := DiscreteHetGrid.ofDemandField 2 5 asymmetricBenchmarkDemand
    let pol := benchmarkDiscreteHetPolicy
    let boAlEW_dir : ℝ := (5 : ℝ) ^ 2 * ∑ n : Fin 2,
      ((asymmetricBenchmarkDemand.bo .east (cellCenter 2 5 n, cellCenter 2 5 0) +
        asymmetricBenchmarkDemand.al .east (cellCenter 2 5 n, cellCenter 2 5 0)) +
       (asymmetricBenchmarkDemand.bo .west (cellCenter 2 5 n, cellCenter 2 5 0) +
        asymmetricBenchmarkDemand.al .west (cellCenter 2 5 n, cellCenter 2 5 0)))
    let hpr := printedCdHeadwayEW p g pol boAlEW_dir 0
    0 < hpr ∧ hpr ≠ cdCandHeadwayEW p g pol 0 ∧
      discreteHetTotalCost p g
          { pol with hEW := Function.update pol.hEW 0 (cdCandHeadwayEW p g pol 0) } <
        discreteHetTotalCost p g { pol with hEW := Function.update pol.hEW 0 hpr } := by
  intro p g pol boAlEW_dir hpr
  have hcw : g.cellWidth = 5 := rfl
  have hboTr : g.boTrEW 0 = 18000 := by
    simp only [g, DiscreteHetGrid.ofDemandField_boTrEW, Fin.sum_univ_two,
      asymmetricBenchmarkDemand_bo, asymmetricBenchmarkDemand_tr, cellCenter_def]
    norm_num
  have hboAl_dir : boAlEW_dir = 26500 := by
    simp only [boAlEW_dir, Fin.sum_univ_two, asymmetricBenchmarkDemand_bo,
      asymmetricBenchmarkDemand_al, cellCenter_def]
    norm_num
  have hnum : cdHeadwayNumerEW p g pol 0 = 512 / 25 := by
    simp only [cdHeadwayNumerEW, p, g, pol, paperBenchmarkParams_unitVehDistCost,
      paperBenchmarkParams_unitVehTimeCost, paperBenchmarkParams_vot,
      paperBenchmarkParams_cruiseSpeed, paperBenchmarkParams_stopDelay,
      DiscreteHetGrid.ofDemandField_cellWidth, benchmarkDiscreteHetPolicy_deltaEW,
      benchmarkDiscreteHetPolicy_deltaNS, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hden : cdHeadwayDenomEW g 0 = 3600 := by rw [cdHeadwayDenomEW, hboTr, hcw]; norm_num
  have hcand_val : cdCandHeadwayEW p g pol 0 = Real.sqrt (32 / 5625) := by
    rw [cdCandHeadwayEW, hnum, hden]; norm_num
  have hpr_val : hpr = Real.sqrt (64 / 33125) := by
    dsimp only [hpr]
    rw [printedCdHeadwayEW, hboAl_dir, hcw]
    simp only [p, pol, paperBenchmarkParams_unitVehDistCost,
      paperBenchmarkParams_unitVehTimeCost, paperBenchmarkParams_vot,
      paperBenchmarkParams_cruiseSpeed, paperBenchmarkParams_stopDelay,
      benchmarkDiscreteHetPolicy_deltaEW, benchmarkDiscreteHetPolicy_deltaNS, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hpr_pos : 0 < hpr := by rw [hpr_val]; exact Real.sqrt_pos.mpr (by norm_num)
  have hsq_pr : hpr ^ 2 = 64 / 33125 := by rw [hpr_val, Real.sq_sqrt (by norm_num)]
  have hne : hpr ≠ cdCandHeadwayEW p g pol 0 := by
    rw [hpr_val, hcand_val]; intro heq
    have hsq := congrArg (fun x ↦ x ^ 2) heq
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  have hsub1 := discreteHetTotalCost_setHEW_sub p g pol 0 (cdCandHeadwayEW p g pol 0)
    (by rw [hcw]; norm_num)
  have hsub2 := discreteHetTotalCost_setHEW_sub p g pol 0 hpr (by rw [hcw]; norm_num)
  have hA : (g.cellWidth / 2) * cdHeadwayNumerEW p g pol 0 = 256 / 5 := by
    rw [hcw, hnum]; norm_num
  have hB : (g.cellWidth / 2) * cdHeadwayDenomEW g 0 = 9000 := by
    rw [hcw, hden]; norm_num
  have hat_opt := (recipLinear_at_sqrt_div (by norm_num : (0 : ℝ) < 256 / 5)
    (by norm_num : (0 : ℝ) < 9000)).2
  have hopt_eq : (256 / 5) / cdCandHeadwayEW p g pol 0 + 9000 * cdCandHeadwayEW p g pol 0 =
      2 * Real.sqrt ((256 / 5) * 9000) := by
    have hr : (256 / 5 : ℝ) / 9000 = 32 / 5625 := by norm_num
    rw [hcand_val, ← hr]; exact hat_opt
  have hpr_gt : 2 * Real.sqrt ((256 / 5) * 9000) < (256 / 5) / hpr + 9000 * hpr :=
    two_mul_sqrt_lt_recipLinear (by norm_num) (by norm_num) hpr_pos (by rw [hsq_pr]; norm_num)
  refine ⟨hpr_pos, hne, ?_⟩
  change discreteHetTotalCost p g (setHEW pol 0 (cdCandHeadwayEW p g pol 0)) <
    discreteHetTotalCost p g (setHEW pol 0 hpr)
  rw [hA, hB] at hsub1 hsub2
  linarith

/-- Concrete Erratum 4b counterexample on `paperBenchmarkParams 25`,
`DiscreteHetGrid.ofDemandField 2 5 asymmetricBenchmarkDemand`, and `benchmarkDiscreteHetPolicy` at
row `n' = 0`: `printedCdDensityEW` differs from `cdCandDensityEW` and yields strictly higher
`discreteHetTotalCost`. -/
theorem paperBenchmark_printedCdDensityEW_suboptimal :
    let p := paperBenchmarkParams 25
    let g := DiscreteHetGrid.ofDemandField 2 5 asymmetricBenchmarkDemand
    let pol := benchmarkDiscreteHetPolicy
    let dpr := printedCdDensityEW p g pol 0
    0 < dpr ∧ dpr ≠ cdCandDensityEW p g pol 0 ∧
      discreteHetTotalCost p g
          { pol with deltaEW := Function.update pol.deltaEW 0 (cdCandDensityEW p g pol 0) } <
        discreteHetTotalCost p g { pol with deltaEW := Function.update pol.deltaEW 0 dpr } := by
  intro p g pol dpr
  have huniv : (Finset.univ : Finset Direction) = {.east, .west, .north, .south} := by decide
  have hboAl : g.boAlEW 0 = 53000 := by
    simp only [g, DiscreteHetGrid.ofDemandField_boAlEW, Fin.sum_univ_two, huniv, Finset.mem_insert,
      Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, asymmetricBenchmarkDemand_bo, asymmetricBenchmarkDemand_al,
      cellCenter_def]
    norm_num
  have hflEW : g.flEW 0 = 73750 := by
    simp only [g, DiscreteHetGrid.ofDemandField_flEW, Fin.sum_univ_two,
      asymmetricBenchmarkDemand_fl_north, asymmetricBenchmarkDemand_fl_south, cellCenter_def]
    norm_num
  have hnum : cdDensityNumerEW p g 0 = 13250 := by
    rw [cdDensityNumerEW, hboAl]
    simp only [p, paperBenchmarkParams_walkFactor, paperBenchmarkParams_walkSpeed]; norm_num
  have hden : cdDensityDenomEW p g pol 0 = 16841 / 20 := by
    rw [cdDensityDenomEW, hflEW]
    simp only [p, g, pol, paperBenchmarkParams_unitLineCost, paperBenchmarkParams_unitStopCost,
      paperBenchmarkParams_unitVehDistCost, paperBenchmarkParams_unitVehTimeCost,
      paperBenchmarkParams_vot, paperBenchmarkParams_cruiseSpeed, paperBenchmarkParams_stopDelay,
      DiscreteHetGrid.ofDemandField_cellWidth, DiscreteHetPolicy.qNS_def,
      benchmarkDiscreteHetPolicy_deltaNS, benchmarkDiscreteHetPolicy_hEW,
      benchmarkDiscreteHetPolicy_hNS, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hcand_val : cdCandDensityEW p g pol 0 = Real.sqrt (265000 / 16841) := by
    rw [cdCandDensityEW, hnum, hden]; norm_num
  have hpr_val : dpr = Real.sqrt (2650000 / 16841) := by
    dsimp only [dpr]
    rw [printedCdDensityEW, hboAl, hden]
    simp only [p, g, paperBenchmarkParams_walkFactor, paperBenchmarkParams_walkSpeed,
      paperBenchmarkParams_unitStopCost, DiscreteHetGrid.ofDemandField_cellWidth]
    norm_num
  have hpr_pos : 0 < dpr := by rw [hpr_val]; exact Real.sqrt_pos.mpr (by norm_num)
  have hsq_pr : dpr ^ 2 = 2650000 / 16841 := by rw [hpr_val, Real.sq_sqrt (by norm_num)]
  have hne : dpr ≠ cdCandDensityEW p g pol 0 := by
    rw [hpr_val, hcand_val]; intro heq
    have hsq := congrArg (fun x ↦ x ^ 2) heq
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  have hsub1 := discreteHetTotalCost_setDeltaEW_sub p g pol 0 (cdCandDensityEW p g pol 0)
  have hsub2 := discreteHetTotalCost_setDeltaEW_sub p g pol 0 dpr
  have hat_opt := (recipLinear_at_sqrt_div (by norm_num : (0 : ℝ) < 13250)
    (by norm_num : (0 : ℝ) < 16841 / 20)).2
  have hopt_eq : 13250 / cdCandDensityEW p g pol 0 + (16841 / 20) * cdCandDensityEW p g pol 0 =
      2 * Real.sqrt (13250 * (16841 / 20)) := by
    have hr : (13250 : ℝ) / (16841 / 20) = 265000 / 16841 := by norm_num
    rw [hcand_val, ← hr]; exact hat_opt
  have hpr_gt : 2 * Real.sqrt (13250 * (16841 / 20)) <
      13250 / dpr + (16841 / 20) * dpr :=
    two_mul_sqrt_lt_recipLinear (by norm_num) (by norm_num) hpr_pos (by rw [hsq_pr]; norm_num)
  refine ⟨hpr_pos, hne, ?_⟩
  change discreteHetTotalCost p g (setDeltaEW pol 0 (cdCandDensityEW p g pol 0)) <
    discreteHetTotalCost p g (setDeltaEW pol 0 dpr)
  rw [hnum, hden] at hsub1 hsub2
  linarith

end ErrataWitnesses

end TransitNetwork

end Papers.arxiv_2603_16710
