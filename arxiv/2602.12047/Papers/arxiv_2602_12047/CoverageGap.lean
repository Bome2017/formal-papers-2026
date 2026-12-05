module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anutam Srinivasan, Antoine Leeman, Glen
   Chou, "Safety Beyond the Training Data: Robust Out-of-Distribution MPC via Conformalized
   System Level Synthesis", arXiv:2602.12047 (v1), https://arxiv.org/abs/2602.12047. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12047.EllipsoidalCalibration
public import Papers.arxiv_2602_12047.SystemLevelSynthesis

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Out-of-Distribution Coverage-Gap, Reachable-Tube, and Trajectory Error Bounds

Finite-sample and asymptotic coverage-gap upper bounds for distance-weighted conformal prediction
under Lipschitz spatial score drift, reachable-tube perturbation coverage bounds, and finite-horizon
trajectory-wide error-ellipsoid intersection guarantees for `arXiv:2602.12047v1` under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2602_12047.calibCoverageGap`, `Papers.arxiv_2602_12047.tightCoverageGapBound`,
  `Papers.arxiv_2602_12047.calibCoverageGap_le_tightCoverageGapBound`: weighted total-variation
  coverage gap, permutation-invariant tight bound, and reduction under independent scores with
  Lipschitz marginal drift.
- `Papers.arxiv_2602_12047.numGeomSeries`, `Papers.arxiv_2602_12047.denGeomSeries`,
  `Papers.arxiv_2602_12047.finiteRatioCoverageGapBound`,
  `Papers.arxiv_2602_12047.interpretableCoverageGapBound`,
  `Papers.arxiv_2602_12047.minAdjDiff`, `Papers.arxiv_2602_12047.maxAdjDiff`,
  `Papers.arxiv_2602_12047.calibCoverageGap_le_interpretableCoverageGapBound`: exact
  arithmetico-geometric closed forms, finite-sample ratio bound, adjacent sorted-distance spacings,
  and closed-form interpretable coverage-gap bound.
- `Papers.arxiv_2602_12047.asymptoticCoverageGapBound`,
  `Papers.arxiv_2602_12047.tendsto_finiteRatioCoverageGapBound_atTop`,
  `Papers.arxiv_2602_12047.eventually_tightCoverageGapBound_le_asymptotic`: large-sample
  $(1 - \rho^{d_{\max}})$-tightened coverage-gap limit as $N_{\mathrm{calib}} \to \infty$.
- `Papers.arxiv_2602_12047.tubeMaxAxisLength`, `Papers.arxiv_2602_12047.tubePenalty`,
  `Papers.arxiv_2602_12047.tube_error_coverage_ge`,
  `Papers.arxiv_2602_12047.tube_error_coverage_random_ge`: Euclidean tube diameter penalty
  $\gamma(\mathcal{R}_k) = 2\hat\varepsilon M(\mathcal{R}_k)$ and one-step error-ellipsoid coverage
  uniformly across deterministic or random state-control pairs in $\mathcal{R}_k$.
- `Papers.arxiv_2602_12047.stepTotalMiscoverage`,
  `Papers.arxiv_2602_12047.measureReal_iInter_ge_one_sub_sum`,
  `Papers.arxiv_2602_12047.trajectory_total_coverage_ge`,
  `Papers.arxiv_2602_12047.trajectory_total_coverage_random_ge`: per-step total miscoverage
  budget $\sigma_k$, finite probability intersection bound, and $T$-step trajectory-wide
  error-ellipsoid coverage for open-loop and closed-loop random trajectories.

## Source correspondence

In `l4dc2026-sample.tex` (`arXiv:2602.12047v1`):
- `\label{sec:theory}`, `\label{eq:final_bound}`: `calibCoverageGap`, `tightCoverageGapBound`,
  `calibCoverageGap_le_tightCoverageGapBound`, `numGeomSeries_eq_closedForm`,
  `denGeomSeries_eq_closedForm`, `finiteRatioCoverageGapBound`, `interpretableCoverageGapBound`,
  `tightCoverageGapBound_le_finiteRatioBound`, `finiteRatioBound_le_interpretableBound`,
  `calibCoverageGap_le_interpretableCoverageGapBound`.
- `\label{cor:cov_gap_infty}`: `asymptoticCoverageGapBound`,
  `tendsto_finiteRatioCoverageGapBound_atTop`, `eventually_tightCoverageGapBound_le_asymptotic`.
- `\label{thm:tube_gap}`,
  `\label{eq:near_by_cov}`: `tubeMaxAxisLength`, `tubePenalty`, `tubePenalty_slsJointTube_zero`,
  `tube_error_coverage_ge`, `tube_error_coverage_random_ge`.
- `\label{thm:total_coverage}`: `stepTotalMiscoverage`, `measureReal_iInter_ge_one_sub_sum`,
  `trajectory_total_coverage_ge`, `trajectory_total_coverage_random_ge`.

## Formalization notes

None in this module; see `Papers/arxiv_2602_12047/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Real Set Statistics WithLp
open scoped ENNReal

namespace Papers.arxiv_2602_12047

/-! ### 1. Calibration coverage gap, tight bound, series identities, and interpretable bound -/

/-- Weighted total-variation calibration coverage gap
$\sum_{i=0}^{n-1} \tilde w_i \, d_{\mathrm{TV}}(S^{i,k}, S^{k,k})$ between swapped and unswapped
joint score laws. -/
def calibCoverageGap {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (wTilde : Fin n → ℝ) (scores : Fin (n + 1) → Ω → ℝ) : ℝ :=
  ∑ i : Fin n, wTilde i *
    ProbabilityTheory.probTvDist
      (Statistics.swappedJointScoreLaw P scores i) (Statistics.jointScoreLaw P scores)

theorem calibCoverageGap_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (wTilde : Fin n → ℝ) (scores : Fin (n + 1) → Ω → ℝ) :
    calibCoverageGap P wTilde scores =
      ∑ i : Fin n, wTilde i *
        ProbabilityTheory.probTvDist
          (Statistics.swappedJointScoreLaw P scores i) (Statistics.jointScoreLaw P scores) := rfl

theorem calibCoverageGap_nonneg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {wTilde : Fin n → ℝ} (hw : ∀ i, 0 ≤ wTilde i) (scores : Fin (n + 1) → Ω → ℝ) :
    0 ≤ calibCoverageGap P wTilde scores :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (ProbabilityTheory.probTvDist_nonneg _ _)

/-- Distance-only tight coverage-gap upper bound
$\sum_{i=0}^{n-1} \frac{\rho^{d_i}}{1 + \sum_{j=0}^{n-1} \rho^{d_j}} \cdot 2 \varepsilon d_i$. -/
def tightCoverageGapBound {n : ℕ} (ρ ε : ℝ) (d : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (ρ ^ d i / (1 + ∑ j : Fin n, ρ ^ d j)) * 2 * ε * d i

theorem tightCoverageGapBound_def {n : ℕ} (ρ ε : ℝ) (d : Fin n → ℝ) :
    tightCoverageGapBound ρ ε d =
      ∑ i : Fin n, (ρ ^ d i / (1 + ∑ j : Fin n, ρ ^ d j)) * 2 * ε * d i := rfl

theorem tightCoverageGapBound_nonneg {n : ℕ} {ρ ε : ℝ} {d : Fin n → ℝ} (hρ : 0 ≤ ρ)
    (hε : 0 ≤ ε) (hd : ∀ i, 0 ≤ d i) :
    0 ≤ tightCoverageGapBound ρ ε d := by
  have hden : 0 ≤ 1 + ∑ j : Fin n, ρ ^ d j :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg hρ (d j))
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hρ (d i)) hden)
      zero_le_two) hε) (hd i)

/-- Permutation invariance of `tightCoverageGapBound` under any reindexing `σ : Fin n ≃ Fin n`. -/
theorem tightCoverageGapBound_comp_equiv {n : ℕ} (ρ ε : ℝ) (d : Fin n → ℝ) (σ : Fin n ≃ Fin n) :
    tightCoverageGapBound ρ ε (d ∘ σ) = tightCoverageGapBound ρ ε d := by
  rw [tightCoverageGapBound_def, tightCoverageGapBound_def]
  have hden : ∑ j : Fin n, ρ ^ d (σ j) = ∑ j : Fin n, ρ ^ d j :=
    Equiv.sum_comp σ (fun j ↦ ρ ^ d j)
  simp only [Function.comp_apply, hden]
  exact Equiv.sum_comp σ (fun i ↦ (ρ ^ d i / (1 + ∑ j : Fin n, ρ ^ d j)) * 2 * ε * d i)

/-- **Tight Coverage-Gap Bound**: for mutually independent measurable scores whose marginal TV
drift satisfies $d_{\mathrm{TV}}(S_{i,k}, S_{k,k}) \le \varepsilon \|(z, v) - (x_i, u_i)\|_2$,
`calibCoverageGap` is bounded above by `tightCoverageGapBound`. -/
theorem calibCoverageGap_le_tightCoverageGapBound {n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ρ ε : ℝ} (hρ : 0 ≤ ρ)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    (z : StateVec nx) (v : ControlVec nu) (scores : Fin (n + 1) → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun scores P) (hmeas : ∀ j, Measurable (scores j))
    (hlip : ∀ i : Fin n,
      ProbabilityTheory.probTvDist (P.map (scores i.castSucc)) (P.map (scores (Fin.last n))) ≤
        ε * jointDist z v (xCal i) (uCal i)) :
    calibCoverageGap P (calibNormWeight ρ xCal uCal z v) scores ≤
      tightCoverageGapBound ρ ε (fun i ↦ jointDist z v (xCal i) (uCal i)) := by
  rw [calibCoverageGap_def, tightCoverageGapBound_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hw_nonneg := calibNormWeight_nonneg xCal uCal z v hρ i
  have hstep : ProbabilityTheory.probTvDist (Statistics.swappedJointScoreLaw P scores i)
      (Statistics.jointScoreLaw P scores) ≤ 2 * (ε * jointDist z v (xCal i) (uCal i)) :=
    (Statistics.probTvDist_swappedJointScoreLaw_le_two_mul_marginal P hindep hmeas i).trans
      (mul_le_mul_of_nonneg_left (hlip i) zero_le_two)
  refine (mul_le_mul_of_nonneg_left hstep hw_nonneg).trans_eq ?_
  rw [calibNormWeight_eq_div]
  simp only [rhoWeight_def]
  ring

private lemma geom_sum_fin (r : ℝ) (hr : r ≠ 1) (n : ℕ) :
    ∑ i : Fin n, r ^ (i : ℕ) = (1 - r ^ n) / (1 - r) := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]; rw [ih]
    field_simp [h1r]; ring

private lemma arith_geom_sum_fin (r : ℝ) (hr : r ≠ 1) (n : ℕ) :
    ∑ i : Fin n, (i : ℝ) * r ^ (i : ℕ) =
      (r - (n : ℝ) * r ^ n + ((n : ℝ) - 1) * r ^ (n + 1)) / (1 - r) ^ 2 := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]; rw [ih, Nat.cast_succ]
    field_simp [h1r]; ring

/-- Numerator arithmetico-geometric series
$N_{\mathrm{sum}} = \sum_{i=0}^{n-1} \rho^{d_1} \rho^{d_{\min} i} (d_1 + d_{\max} i)$. -/
def numGeomSeries (ρ d₁ dMin dMax : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin n, ρ ^ d₁ * ρ ^ (dMin * (i : ℝ)) * (d₁ + dMax * (i : ℝ))

theorem numGeomSeries_def (ρ d₁ dMin dMax : ℝ) (n : ℕ) :
    numGeomSeries ρ d₁ dMin dMax n =
      ∑ i : Fin n, ρ ^ d₁ * ρ ^ (dMin * (i : ℝ)) * (d₁ + dMax * (i : ℝ)) := rfl

/-- Exact closed-form evaluation of `numGeomSeries` for $\rho > 0$ and $\rho^{d_{\min}} \ne 1$. -/
theorem numGeomSeries_eq_closedForm {ρ dMin : ℝ} (d₁ dMax : ℝ) (n : ℕ)
    (hρ : 0 < ρ) (hr : ρ ^ dMin ≠ 1) :
    numGeomSeries ρ d₁ dMin dMax n =
      ρ ^ d₁ * (d₁ * ((1 - ρ ^ ((n : ℝ) * dMin)) / (1 - ρ ^ dMin)) +
        dMax * ((ρ ^ dMin - (n : ℝ) * ρ ^ ((n : ℝ) * dMin) +
          ((n : ℝ) - 1) * ρ ^ (((n : ℝ) + 1) * dMin)) / (1 - ρ ^ dMin) ^ 2)) := by
  let r := ρ ^ dMin
  have hpow_i : ∀ k : ℕ, ρ ^ (dMin * (k : ℝ)) = r ^ k := fun k ↦ Real.rpow_mul_natCast hρ.le dMin k
  have hpow_n : ρ ^ ((n : ℝ) * dMin) = r ^ n := by
    rw [mul_comm, Real.rpow_mul_natCast hρ.le dMin n]
  have hpow_n1 : ρ ^ (((n : ℝ) + 1) * dMin) = r ^ (n + 1) := by
    have heq : ((n : ℝ) + 1) * dMin = dMin * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq, Real.rpow_mul_natCast hρ.le dMin (n + 1)]
  rw [numGeomSeries_def, hpow_n, hpow_n1]
  have hsum : (∑ i : Fin n, ρ ^ d₁ * ρ ^ (dMin * (i : ℝ)) * (d₁ + dMax * (i : ℝ))) =
      ρ ^ d₁ * (d₁ * (∑ i : Fin n, r ^ (i : ℕ)) + dMax * ∑ i : Fin n, (i : ℝ) * r ^ (i : ℕ)) := by
    simp only [hpow_i]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, geom_sum_fin r hr n, arith_geom_sum_fin r hr n]

/-- Denominator shifted geometric series
$D_{\mathrm{sum}} = 1 + \sum_{j=0}^{n-1} \rho^{d_1} \rho^{d_{\max} j}$. -/
def denGeomSeries (ρ d₁ dMax : ℝ) (n : ℕ) : ℝ :=
  1 + ∑ j : Fin n, ρ ^ d₁ * ρ ^ (dMax * (j : ℝ))

theorem denGeomSeries_def (ρ d₁ dMax : ℝ) (n : ℕ) :
    denGeomSeries ρ d₁ dMax n = 1 + ∑ j : Fin n, ρ ^ d₁ * ρ ^ (dMax * (j : ℝ)) := rfl

/-- Exact closed-form evaluation of `denGeomSeries` for $\rho > 0$ and $\rho^{d_{\max}} \ne 1$. -/
theorem denGeomSeries_eq_closedForm {ρ dMax : ℝ} (d₁ : ℝ) (n : ℕ)
    (hρ : 0 < ρ) (hr : ρ ^ dMax ≠ 1) :
    denGeomSeries ρ d₁ dMax n =
      1 + ρ ^ d₁ * ((1 - ρ ^ ((n : ℝ) * dMax)) / (1 - ρ ^ dMax)) := by
  rw [denGeomSeries_def, ← Finset.mul_sum]
  have hsum : (∑ j : Fin n, ρ ^ (dMax * (j : ℝ))) = ∑ j : Fin n, (ρ ^ dMax) ^ (j : ℕ) :=
    Finset.sum_congr rfl fun j _ ↦ Real.rpow_mul_natCast hρ.le dMax j
  rw [hsum, geom_sum_fin (ρ ^ dMax) hr n, mul_comm (n : ℝ) dMax,
    Real.rpow_mul_natCast hρ.le dMax n]

/-- Finite-sample ratio upper bound from $2 \varepsilon N_{\mathrm{sum}} / D_{\mathrm{sum}}$
obtained by dropping the leading $1 + {}$ in $D_{\mathrm{sum}}$ so $\rho^{d_1}$ cancels. -/
def finiteRatioCoverageGapBound (ρ ε d₁ dMin dMax : ℝ) (n : ℕ) : ℝ :=
  2 * ε *
    (d₁ * ((1 - ρ ^ ((n : ℝ) * dMin)) / (1 - ρ ^ dMin)) +
      dMax * ((ρ ^ dMin - (n : ℝ) * ρ ^ ((n : ℝ) * dMin) +
        ((n : ℝ) - 1) * ρ ^ (((n : ℝ) + 1) * dMin)) / (1 - ρ ^ dMin) ^ 2)) *
    ((1 - ρ ^ dMax) / (1 - ρ ^ ((n : ℝ) * dMax)))

theorem finiteRatioCoverageGapBound_def (ρ ε d₁ dMin dMax : ℝ) (n : ℕ) :
    finiteRatioCoverageGapBound ρ ε d₁ dMin dMax n =
      2 * ε *
        (d₁ * ((1 - ρ ^ ((n : ℝ) * dMin)) / (1 - ρ ^ dMin)) +
          dMax * ((ρ ^ dMin - (n : ℝ) * ρ ^ ((n : ℝ) * dMin) +
            ((n : ℝ) - 1) * ρ ^ (((n : ℝ) + 1) * dMin)) / (1 - ρ ^ dMin) ^ 2)) *
        ((1 - ρ ^ dMax) / (1 - ρ ^ ((n : ℝ) * dMax))) := rfl

/-- Closed-form interpretable coverage-gap upper bound
$2 \varepsilon \left(\frac{d_1}{1 - \rho^{d_{\min}}} +
\frac{d_{\max} \rho^{d_{\min}}}{(1 - \rho^{d_{\min}})^2}\right)$. -/
def interpretableCoverageGapBound (ρ ε d₁ dMin dMax : ℝ) : ℝ :=
  2 * ε * (d₁ / (1 - ρ ^ dMin) + dMax * ρ ^ dMin / (1 - ρ ^ dMin) ^ 2)

theorem interpretableCoverageGapBound_def (ρ ε d₁ dMin dMax : ℝ) :
    interpretableCoverageGapBound ρ ε d₁ dMin dMax =
      2 * ε * (d₁ / (1 - ρ ^ dMin) + dMax * ρ ^ dMin / (1 - ρ ^ dMin) ^ 2) := rfl

theorem interpretableCoverageGapBound_nonneg {ρ ε d₁ dMin dMax : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 ≤ ε) (hd₁ : 0 ≤ d₁) (hdMin : 0 < dMin)
    (hdMax : 0 ≤ dMax) :
    0 ≤ interpretableCoverageGapBound ρ ε d₁ dMin dMax := by
  have hr1 : 0 < 1 - ρ ^ dMin := sub_pos.mpr (Real.rpow_lt_one hρ.1.le hρ.2 hdMin)
  have hr0 : 0 ≤ ρ ^ dMin := Real.rpow_nonneg hρ.1.le dMin
  rw [interpretableCoverageGapBound_def]; positivity

private lemma step_bounds_telescope {n : ℕ} (hn : 0 < n) {d : Fin n → ℝ} {dMin dMax : ℝ}
    (hstep : ∀ i : ℕ, ∀ hi : i + 1 < n,
      dMin ≤ d ⟨i + 1, hi⟩ - d ⟨i, Nat.lt_of_succ_lt hi⟩ ∧
        d ⟨i + 1, hi⟩ - d ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ dMax) :
    ∀ k : Fin n,
      d ⟨0, hn⟩ + dMin * (k : ℝ) ≤ d k ∧ d k ≤ d ⟨0, hn⟩ + dMax * (k : ℝ) := by
  rintro ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih (Nat.lt_of_succ_lt hk)
    obtain ⟨hs1, hs2⟩ := hstep m hk
    simp only [Nat.cast_succ]
    exact ⟨by linarith, by linarith⟩

/-- Upper bound from `tightCoverageGapBound` to `finiteRatioCoverageGapBound` for any sorted
distance vector with adjacent differences in `[dMin, dMax]`. -/
theorem tightCoverageGapBound_le_finiteRatioBound {n : ℕ} (hn : 0 < n)
    {ρ ε dMin dMax : ℝ} {d : Fin n → ℝ} (hd₀ : 0 ≤ d ⟨0, hn⟩) (hdMin : 0 < dMin)
    (hdMax : dMin ≤ dMax) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 ≤ ε)
    (hstep : ∀ i : ℕ, ∀ hi : i + 1 < n,
      dMin ≤ d ⟨i + 1, hi⟩ - d ⟨i, Nat.lt_of_succ_lt hi⟩ ∧
        d ⟨i + 1, hi⟩ - d ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ dMax) :
    tightCoverageGapBound ρ ε d ≤
      finiteRatioCoverageGapBound ρ ε (d ⟨0, hn⟩) dMin dMax n := by
  have hdMax_pos : 0 < dMax := hdMin.trans_le hdMax
  have htel := step_bounds_telescope hn hstep
  have hr_ne : ρ ^ dMin ≠ 1 := (Real.rpow_lt_one hρ.1.le hρ.2 hdMin).ne
  have hs_lt : ρ ^ dMax < 1 := Real.rpow_lt_one hρ.1.le hρ.2 hdMax_pos
  have hns_lt : ρ ^ ((n : ℝ) * dMax) < 1 :=
    Real.rpow_lt_one hρ.1.le hρ.2 (mul_pos (Nat.cast_pos.mpr hn) hdMax_pos)
  have h1s_pos : 0 < 1 - ρ ^ dMax := sub_pos.mpr hs_lt
  have h1ns_pos : 0 < 1 - ρ ^ ((n : ℝ) * dMax) := sub_pos.mpr hns_lt
  have hd₁_pos : 0 < ρ ^ d ⟨0, hn⟩ := Real.rpow_pos_of_pos hρ.1 (d ⟨0, hn⟩)
  have hnum_le : ∑ i : Fin n, ρ ^ d i * d i ≤ numGeomSeries ρ (d ⟨0, hn⟩) dMin dMax n := by
    rw [numGeomSeries_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨hlo, hhi⟩ := htel i
    have hdi_nn : 0 ≤ d i := (add_nonneg hd₀ (mul_nonneg hdMin.le (Nat.cast_nonneg i))).trans hlo
    exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2.le hlo).trans_eq
      (Real.rpow_add hρ.1 _ _)) hhi hdi_nn
      (mul_nonneg (Real.rpow_nonneg hρ.1.le _) (Real.rpow_nonneg hρ.1.le _))
  have hden_le : denGeomSeries ρ (d ⟨0, hn⟩) dMax n ≤ 1 + ∑ j : Fin n, ρ ^ d j := by
    rw [denGeomSeries_def]
    refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) 1
    exact (Real.rpow_add hρ.1 _ _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2.le (htel j).2)
  let B : ℝ := (1 - ρ ^ ((n : ℝ) * dMax)) / (1 - ρ ^ dMax)
  have hB_pos : 0 < B := div_pos h1ns_pos h1s_pos
  have hden_gt : ρ ^ d ⟨0, hn⟩ * B ≤ denGeomSeries ρ (d ⟨0, hn⟩) dMax n := by
    rw [denGeomSeries_eq_closedForm (d ⟨0, hn⟩) n hρ.1 hs_lt.ne]; linarith
  have hsum_nn : 0 ≤ ∑ i : Fin n, ρ ^ d i * d i := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Real.rpow_nonneg hρ.1.le _)
      ((add_nonneg hd₀ (mul_nonneg hdMin.le (Nat.cast_nonneg i))).trans (htel i).1)
  have hdiv_le : (∑ i : Fin n, ρ ^ d i * d i) / (1 + ∑ j : Fin n, ρ ^ d j) ≤
      numGeomSeries ρ (d ⟨0, hn⟩) dMin dMax n / (ρ ^ d ⟨0, hn⟩ * B) :=
    (div_le_div_of_nonneg_left hsum_nn (mul_pos hd₁_pos hB_pos) (hden_gt.trans hden_le)).trans
      (div_le_div_of_nonneg_right hnum_le (mul_pos hd₁_pos hB_pos).le)
  have hrew : tightCoverageGapBound ρ ε d =
      2 * ε * ((∑ i : Fin n, ρ ^ d i * d i) / (1 + ∑ j : Fin n, ρ ^ d j)) := by
    rw [tightCoverageGapBound_def, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew]
  refine (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans_eq ?_
  rw [numGeomSeries_eq_closedForm (d ⟨0, hn⟩) dMax n hρ.1 hr_ne, finiteRatioCoverageGapBound_def]
  dsimp only [B]
  field_simp [hd₁_pos.ne', h1s_pos.ne', h1ns_pos.ne']

/-- Monotonicity step bounding `finiteRatioCoverageGapBound` above by the sample-size-independent
`interpretableCoverageGapBound` for every $n \ge 1$. -/
theorem finiteRatioBound_le_interpretableBound {n : ℕ} (hn : 0 < n)
    {ρ ε d₁ dMin dMax : ℝ} (hd₁ : 0 ≤ d₁) (hdMin : 0 < dMin) (hdMax : dMin ≤ dMax)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 ≤ ε) :
    finiteRatioCoverageGapBound ρ ε d₁ dMin dMax n ≤
      interpretableCoverageGapBound ρ ε d₁ dMin dMax := by
  have hdMax_pos : 0 < dMax := hdMin.trans_le hdMax
  have hr1 : ρ ^ dMin < 1 := Real.rpow_lt_one hρ.1.le hρ.2 hdMin
  have h1r_pos : 0 < 1 - ρ ^ dMin := sub_pos.mpr hr1
  have hns_lt : ρ ^ ((n : ℝ) * dMax) < 1 :=
    Real.rpow_lt_one hρ.1.le hρ.2 (mul_pos (Nat.cast_pos.mpr hn) hdMax_pos)
  have h1ns_pos : 0 < 1 - ρ ^ ((n : ℝ) * dMax) := sub_pos.mpr hns_lt
  have hnr_pos : 0 < ρ ^ ((n : ℝ) * dMin) := Real.rpow_pos_of_pos hρ.1 ((n : ℝ) * dMin)
  let A : ℝ := d₁ * ((1 - ρ ^ ((n : ℝ) * dMin)) / (1 - ρ ^ dMin)) +
    dMax * ((ρ ^ dMin - (n : ℝ) * ρ ^ ((n : ℝ) * dMin) +
      ((n : ℝ) - 1) * ρ ^ (((n : ℝ) + 1) * dMin)) / (1 - ρ ^ dMin) ^ 2)
  have hA_nn : 0 ≤ A := by
    have hnum0 : 0 ≤ numGeomSeries ρ d₁ dMin dMax n := by
      rw [numGeomSeries_def]
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hρ.1.le _) (Real.rpow_nonneg hρ.1.le _))
          (add_nonneg hd₁ (mul_nonneg hdMax_pos.le (Nat.cast_nonneg i)))
    rw [numGeomSeries_eq_closedForm d₁ dMax n hρ.1 hr1.ne] at hnum0
    exact nonneg_of_mul_nonneg_right hnum0 (Real.rpow_pos_of_pos hρ.1 d₁)
  have htail_nonpos :
      -(n : ℝ) * ρ ^ ((n : ℝ) * dMin) + ((n : ℝ) - 1) * ρ ^ (((n : ℝ) + 1) * dMin) ≤ 0 := by
    have hsplit : ρ ^ (((n : ℝ) + 1) * dMin) = ρ ^ ((n : ℝ) * dMin) * ρ ^ dMin := by
      rw [add_mul, one_mul, Real.rpow_add hρ.1]
    have hn1 : 0 ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
    rw [hsplit, show -(n : ℝ) * ρ ^ ((n : ℝ) * dMin) +
        ((n : ℝ) - 1) * (ρ ^ ((n : ℝ) * dMin) * ρ ^ dMin) =
        -(ρ ^ ((n : ℝ) * dMin) * (1 + ((n : ℝ) - 1) * (1 - ρ ^ dMin))) by ring]
    exact neg_nonpos.mpr (mul_nonneg hnr_pos.le (by positivity))
  have hA_le : A ≤ d₁ / (1 - ρ ^ dMin) + dMax * ρ ^ dMin / (1 - ρ ^ dMin) ^ 2 := by
    dsimp only [A]
    refine add_le_add ?_ ?_
    · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith) h1r_pos.le
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [hdMax_pos]) (sq_nonneg (1 - ρ ^ dMin))
  have hrat_le : (1 - ρ ^ dMax) / (1 - ρ ^ ((n : ℝ) * dMax)) ≤ 1 := by
    rw [div_le_one h1ns_pos]
    have hge : dMax ≤ (n : ℝ) * dMax := le_mul_of_one_le_left hdMax_pos.le (Nat.one_le_cast.mpr hn)
    linarith [Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2.le hge]
  rw [finiteRatioCoverageGapBound_def, interpretableCoverageGapBound_def]
  change 2 * ε * A * ((1 - ρ ^ dMax) / (1 - ρ ^ ((n : ℝ) * dMax))) ≤ _
  exact (mul_le_of_le_one_right (mul_nonneg (by positivity) hA_nn) hrat_le).trans
    (mul_le_mul_of_nonneg_left hA_le (by positivity))

/-- Combined finite-sample bound from `tightCoverageGapBound` directly to
`interpretableCoverageGapBound`. -/
theorem tightCoverageGapBound_le_interpretableCoverageGapBound {n : ℕ} (hn : 0 < n)
    {ρ ε dMin dMax : ℝ} {d : Fin n → ℝ} (hd₀ : 0 ≤ d ⟨0, hn⟩) (hdMin : 0 < dMin)
    (hdMax : dMin ≤ dMax) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 ≤ ε)
    (hstep : ∀ i : ℕ, ∀ hi : i + 1 < n,
      dMin ≤ d ⟨i + 1, hi⟩ - d ⟨i, Nat.lt_of_succ_lt hi⟩ ∧
        d ⟨i + 1, hi⟩ - d ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ dMax) :
    tightCoverageGapBound ρ ε d ≤
      interpretableCoverageGapBound ρ ε (d ⟨0, hn⟩) dMin dMax :=
  (tightCoverageGapBound_le_finiteRatioBound hn hd₀ hdMin hdMax hρ hε hstep).trans
    (finiteRatioBound_le_interpretableBound hn hd₀ hdMin hdMax hρ hε)

/-- Minimum adjacent spacing $d_{\min} = \min_{0 \le i \le m} (d_{i+1} - d_i)$ of a distance
vector of length $m + 2 \ge 2$. -/
def minAdjDiff {m : ℕ} (d : Fin (m + 2) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ d i.succ - d i.castSucc)

theorem minAdjDiff_def {m : ℕ} (d : Fin (m + 2) → ℝ) :
    minAdjDiff d =
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ d i.succ - d i.castSucc) := rfl

/-- Maximum adjacent spacing $d_{\max} = \max_{0 \le i \le m} (d_{i+1} - d_i)$ of a distance
vector of length $m + 2 \ge 2$. -/
def maxAdjDiff {m : ℕ} (d : Fin (m + 2) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ d i.succ - d i.castSucc)

theorem maxAdjDiff_def {m : ℕ} (d : Fin (m + 2) → ℝ) :
    maxAdjDiff d =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ d i.succ - d i.castSucc) := rfl

theorem minAdjDiff_le_sub {m : ℕ} (d : Fin (m + 2) → ℝ) (i : Fin (m + 1)) :
    minAdjDiff d ≤ d i.succ - d i.castSucc :=
  Finset.inf'_le (f := fun j : Fin (m + 1) ↦ d j.succ - d j.castSucc) (Finset.mem_univ i)

theorem sub_le_maxAdjDiff {m : ℕ} (d : Fin (m + 2) → ℝ) (i : Fin (m + 1)) :
    d i.succ - d i.castSucc ≤ maxAdjDiff d :=
  Finset.le_sup' (f := fun j : Fin (m + 1) ↦ d j.succ - d j.castSucc) (Finset.mem_univ i)

theorem minAdjDiff_le_maxAdjDiff {m : ℕ} (d : Fin (m + 2) → ℝ) :
    minAdjDiff d ≤ maxAdjDiff d :=
  (minAdjDiff_le_sub d 0).trans (sub_le_maxAdjDiff d 0)

theorem minAdjDiff_pos {m : ℕ} {d : Fin (m + 2) → ℝ} (hd : StrictMono d) :
    0 < minAdjDiff d :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ sub_pos.mpr (hd i.castSucc_lt_succ)

private lemma adjDiff_step_bounds {m : ℕ} (d : Fin (m + 2) → ℝ) (i : ℕ) (hi : i + 1 < m + 2) :
    minAdjDiff d ≤ d ⟨i + 1, hi⟩ - d ⟨i, Nat.lt_of_succ_lt hi⟩ ∧
      d ⟨i + 1, hi⟩ - d ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ maxAdjDiff d :=
  let j : Fin (m + 1) := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
  ⟨minAdjDiff_le_sub d j, sub_le_maxAdjDiff d j⟩

/-- **Interpretable Coverage-Gap Guarantee (Sorted Calibration Points)**: for $\rho \in (0, 1)$,
$\varepsilon \ge 0$, independent measurable scores with Lipschitz drift, and strictly increasing
calibration distances $d_0 < d_1 < \dots < d_{m+1}$, `calibCoverageGap` is bounded above by
`interpretableCoverageGapBound` with $d_{\min} = \mathrm{minAdjDiff}\,d$ and
$d_{\max} = \mathrm{maxAdjDiff}\,d$. -/
theorem calibCoverageGap_le_interpretableCoverageGapBound {m nx nu : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ρ ε : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 ≤ ε)
    (xCal : Fin (m + 2) → StateVec nx) (uCal : Fin (m + 2) → ControlVec nu)
    (z : StateVec nx) (v : ControlVec nu) (scores : Fin (m + 3) → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun scores P) (hmeas : ∀ j, Measurable (scores j))
    (hlip : ∀ i : Fin (m + 2),
      ProbabilityTheory.probTvDist
          (P.map (scores i.castSucc)) (P.map (scores (Fin.last (m + 2)))) ≤
        ε * jointDist z v (xCal i) (uCal i))
    (hsort : StrictMono (fun i : Fin (m + 2) ↦ jointDist z v (xCal i) (uCal i))) :
    let d := fun i : Fin (m + 2) ↦ jointDist z v (xCal i) (uCal i)
    calibCoverageGap P (calibNormWeight ρ xCal uCal z v) scores ≤
      interpretableCoverageGapBound ρ ε (d 0) (minAdjDiff d) (maxAdjDiff d) := by
  intro d
  exact (calibCoverageGap_le_tightCoverageGapBound P hρ.1.le xCal uCal z v scores
    hindep hmeas hlip).trans (tightCoverageGapBound_le_interpretableCoverageGapBound
    (Nat.succ_pos (m + 1)) (jointDist_nonneg z v (xCal 0) (uCal 0)) (minAdjDiff_pos hsort)
    (minAdjDiff_le_maxAdjDiff d) hρ hε (adjDiff_step_bounds d))

/-- **Interpretable Coverage-Gap Guarantee (Unsorted Calibration Points)**: for arbitrary
calibration ordering sorted into strictly increasing distances via `σ : Fin (m + 2) ≃ Fin (m + 2)`,
`calibCoverageGap` satisfies the same interpretable upper bound on `d ∘ σ`. -/
theorem calibCoverageGap_le_interpretableCoverageGapBound_of_equiv {m nx nu : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ρ ε : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 ≤ ε)
    (xCal : Fin (m + 2) → StateVec nx) (uCal : Fin (m + 2) → ControlVec nu)
    (z : StateVec nx) (v : ControlVec nu) (scores : Fin (m + 3) → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun scores P) (hmeas : ∀ j, Measurable (scores j))
    (hlip : ∀ i : Fin (m + 2),
      ProbabilityTheory.probTvDist
          (P.map (scores i.castSucc)) (P.map (scores (Fin.last (m + 2)))) ≤
        ε * jointDist z v (xCal i) (uCal i))
    (σ : Fin (m + 2) ≃ Fin (m + 2))
    (hsort : StrictMono (fun i : Fin (m + 2) ↦ jointDist z v (xCal (σ i)) (uCal (σ i)))) :
    let dSorted := fun i : Fin (m + 2) ↦ jointDist z v (xCal (σ i)) (uCal (σ i))
    calibCoverageGap P (calibNormWeight ρ xCal uCal z v) scores ≤
      interpretableCoverageGapBound ρ ε (dSorted 0) (minAdjDiff dSorted) (maxAdjDiff dSorted) := by
  intro dSorted
  have h1 := calibCoverageGap_le_tightCoverageGapBound P hρ.1.le xCal uCal z v scores
    hindep hmeas hlip
  rw [← tightCoverageGapBound_comp_equiv ρ ε (fun i ↦ jointDist z v (xCal i) (uCal i)) σ] at h1
  exact h1.trans (tightCoverageGapBound_le_interpretableCoverageGapBound (Nat.succ_pos (m + 1))
    (jointDist_nonneg z v (xCal (σ 0)) (uCal (σ 0))) (minAdjDiff_pos hsort)
    (minAdjDiff_le_maxAdjDiff dSorted) hρ hε (adjDiff_step_bounds dSorted))

/-! ### 2. Asymptotic coverage-gap bound as $N_{\mathrm{calib}} \to \infty$ -/

/-- Large-sample asymptotic coverage-gap bound
$2 \varepsilon \left(\frac{d_1}{1 - \rho^{d_{\min}}} +
\frac{d_{\max}\rho^{d_{\min}}}{(1 - \rho^{d_{\min}})^2}\right) (1 - \rho^{d_{\max}})$. -/
def asymptoticCoverageGapBound (ρ ε d₁ dMin dMax : ℝ) : ℝ :=
  interpretableCoverageGapBound ρ ε d₁ dMin dMax * (1 - ρ ^ dMax)

theorem asymptoticCoverageGapBound_def (ρ ε d₁ dMin dMax : ℝ) :
    asymptoticCoverageGapBound ρ ε d₁ dMin dMax =
      interpretableCoverageGapBound ρ ε d₁ dMin dMax * (1 - ρ ^ dMax) := rfl

theorem asymptoticCoverageGapBound_le_interpretable {ρ ε d₁ dMin dMax : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 ≤ ε) (hd₁ : 0 ≤ d₁) (hdMin : 0 < dMin)
    (hdMax : 0 ≤ dMax) :
    asymptoticCoverageGapBound ρ ε d₁ dMin dMax ≤
      interpretableCoverageGapBound ρ ε d₁ dMin dMax := by
  rw [asymptoticCoverageGapBound_def]
  exact mul_le_of_le_one_right (interpretableCoverageGapBound_nonneg hρ hε hd₁ hdMin hdMax)
    (by linarith [Real.rpow_pos_of_pos hρ.1 dMax])

/-- **Asymptotic Coverage-Gap Limit**: for $\rho \in (0, 1)$, $d_{\min} > 0$, and $d_{\max} > 0$,
`finiteRatioCoverageGapBound` converges as $n \to \infty$ to `asymptoticCoverageGapBound`. -/
theorem tendsto_finiteRatioCoverageGapBound_atTop {ρ dMin dMax : ℝ} (ε d₁ : ℝ)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hdMin : 0 < dMin) (hdMax : 0 < dMax) :
    Filter.Tendsto (fun n : ℕ ↦ finiteRatioCoverageGapBound ρ ε d₁ dMin dMax n)
      Filter.atTop (nhds (asymptoticCoverageGapBound ρ ε d₁ dMin dMax)) := by
  let r := ρ ^ dMin
  let s := ρ ^ dMax
  have hr0 : 0 ≤ r := Real.rpow_nonneg hρ.1.le dMin
  have hr1 : r < 1 := Real.rpow_lt_one hρ.1.le hρ.2 hdMin
  have hs0 : 0 ≤ s := Real.rpow_nonneg hρ.1.le dMax
  have hs1 : s < 1 := Real.rpow_lt_one hρ.1.le hρ.2 hdMax
  have hr_pow : Tendsto (fun n : ℕ ↦ r ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hr_npow : Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ n) atTop (nhds 0) :=
    tendsto_self_mul_const_pow_of_lt_one hr0 hr1
  have hs_pow : Tendsto (fun n : ℕ ↦ s ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1
  have hterm1 : Tendsto (fun n : ℕ ↦ d₁ * ((1 - r ^ n) / (1 - r))) atTop
      (nhds (d₁ / (1 - r))) := by
    have h := (tendsto_const_nhds (x := d₁)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hr_pow).div_const (1 - r))
    simpa only [sub_zero, mul_one_div] using h
  have hterm2 : Tendsto (fun n : ℕ ↦ dMax *
      ((r - (n : ℝ) * r ^ n + (((n : ℝ) * r ^ n) * r - r ^ n * r)) / (1 - r) ^ 2)) atTop
      (nhds (dMax * r / (1 - r) ^ 2)) := by
    have hnum := ((tendsto_const_nhds (x := r)).sub hr_npow).add
      ((hr_npow.mul (tendsto_const_nhds (x := r))).sub (hr_pow.mul (tendsto_const_nhds (x := r))))
    have h := (tendsto_const_nhds (x := dMax)).mul (hnum.div_const ((1 - r) ^ 2))
    simpa only [sub_zero, zero_mul, add_zero, mul_div_assoc] using h
  have hrat : Tendsto (fun n : ℕ ↦ (1 - s) / (1 - s ^ n)) atTop (nhds (1 - s)) := by
    have h := (tendsto_const_nhds (x := 1 - s)).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hs_pow) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simpa only [sub_zero, div_one] using (show Tendsto (fun n : ℕ ↦ (1 - s) / (1 - s ^ n))
      atTop (nhds ((1 - s) / (1 - 0))) from h)
  have hmain := ((tendsto_const_nhds (x := 2 * ε)).mul (hterm1.add hterm2)).mul hrat
  have heq : (fun n : ℕ ↦ finiteRatioCoverageGapBound ρ ε d₁ dMin dMax n) =
      fun n : ℕ ↦ 2 * ε * (d₁ * ((1 - r ^ n) / (1 - r)) +
        dMax * ((r - (n : ℝ) * r ^ n + (((n : ℝ) * r ^ n) * r - r ^ n * r)) / (1 - r) ^ 2)) *
        ((1 - s) / (1 - s ^ n)) := by
    funext n
    rw [finiteRatioCoverageGapBound_def]
    have h1 : ρ ^ ((n : ℝ) * dMin) = r ^ n := by rw [mul_comm, Real.rpow_mul_natCast hρ.1.le dMin n]
    have h2 : ρ ^ (((n : ℝ) + 1) * dMin) = r ^ n * r := by
      rw [add_mul, one_mul, Real.rpow_add hρ.1, h1]
    have h3 : ρ ^ ((n : ℝ) * dMax) = s ^ n := by rw [mul_comm, Real.rpow_mul_natCast hρ.1.le dMax n]
    rw [h1, h2, h3]; ring
  rw [heq, asymptoticCoverageGapBound_def, interpretableCoverageGapBound_def]
  exact hmain

/-- For an infinite sorted distance stream $d : \mathbb{N} \to \mathbb{R}$ with $d_0 \ge 0$ and
adjacent steps in $[d_{\min}, d_{\max}]$, `tightCoverageGapBound` on the first $n$ points is
eventually at most `asymptoticCoverageGapBound + δ` for every $\delta > 0$. -/
theorem eventually_tightCoverageGapBound_le_asymptotic {ρ ε dMin dMax : ℝ} {d : ℕ → ℝ}
    (hd₀ : 0 ≤ d 0) (hdMin : 0 < dMin) (hdMax : dMin ≤ dMax)
    (hstep : ∀ i : ℕ, dMin ≤ d (i + 1) - d i ∧ d (i + 1) - d i ≤ dMax)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in Filter.atTop,
      tightCoverageGapBound ρ ε (fun i : Fin n ↦ d i) ≤
        asymptoticCoverageGapBound ρ ε (d 0) dMin dMax + δ := by
  have hev_lt : ∀ᶠ n in Filter.atTop,
      finiteRatioCoverageGapBound ρ ε (d 0) dMin dMax n <
        asymptoticCoverageGapBound ρ ε (d 0) dMin dMax + δ :=
    (tendsto_order.mp (tendsto_finiteRatioCoverageGapBound_atTop ε (d 0) hρ hdMin
      (hdMin.trans_le hdMax))).2 _ (lt_add_of_pos_right _ hδ)
  filter_upwards [Filter.eventually_gt_atTop 0, hev_lt] with n hn hlt
  exact (tightCoverageGapBound_le_finiteRatioBound hn (d := fun i : Fin n ↦ d i)
    hd₀ hdMin hdMax hρ hε (fun i _ ↦ hstep i)).trans hlt.le

/-- **Asymptotic Calibration Coverage-Gap Limit**: for an infinite calibration sequence
`((xCal i, uCal i), yCal i)` whose Euclidean distances to the nominal test pair `(z, v)` grow
with adjacent steps in `[dMin, dMax]` (`0 < dMin ≤ dMax`) under independent scores and Lipschitz
marginal total-variation drift, `calibCoverageGap` on the first `n` calibration points is
eventually at most `asymptoticCoverageGapBound + δ` as `n → ∞` for every `δ > 0`. -/
theorem eventually_calibCoverageGap_le_asymptotic {nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ρ ε dMin dMax : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 ≤ ε) (hdMin : 0 < dMin) (hdMax : dMin ≤ dMax)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : ℕ → StateVec nx) (uCal : ℕ → ControlVec nu) (yCal : ℕ → Ω → StateVec nx)
    (z : StateVec nx) (v : ControlVec nu) (yTest : Ω → StateVec nx)
    (S : Matrix (Fin nx) (Fin nx) ℝ)
    (hyCal : ∀ i, Measurable (yCal i)) (hyTest : Measurable yTest)
    (hindep : ∀ n : ℕ, ProbabilityTheory.iIndepFun
      (calibAndTestScores S fHat (fun i : Fin n ↦ xCal i)
        (fun i : Fin n ↦ uCal i) (fun i : Fin n ↦ yCal i) z v yTest) P)
    (hlip : ∀ i : ℕ, ProbabilityTheory.probTvDist
        (P.map (fun ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω)))
        (P.map (fun ω ↦ ellipsoidalScore S fHat z v (yTest ω))) ≤
      ε * jointDist z v (xCal i) (uCal i))
    (hstep : ∀ i : ℕ,
      dMin ≤ jointDist z v (xCal (i + 1)) (uCal (i + 1)) -
        jointDist z v (xCal i) (uCal i) ∧
      jointDist z v (xCal (i + 1)) (uCal (i + 1)) -
        jointDist z v (xCal i) (uCal i) ≤ dMax)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in Filter.atTop,
      calibCoverageGap P
          (calibNormWeight ρ (fun i : Fin n ↦ xCal i) (fun i : Fin n ↦ uCal i) z v)
          (calibAndTestScores S fHat (fun i : Fin n ↦ xCal i)
            (fun i : Fin n ↦ uCal i) (fun i : Fin n ↦ yCal i) z v yTest) ≤
        asymptoticCoverageGapBound ρ ε (jointDist z v (xCal 0) (uCal 0)) dMin dMax + δ := by
  have hev := eventually_tightCoverageGapBound_le_asymptotic
    (d := fun i : ℕ ↦ jointDist z v (xCal i) (uCal i))
    (jointDist_nonneg z v (xCal 0) (uCal 0)) hdMin hdMax hstep hρ hε hδ
  filter_upwards [hev] with n hn
  refine (calibCoverageGap_le_tightCoverageGapBound P hρ.1.le
    (fun i : Fin n ↦ xCal i) (fun i : Fin n ↦ uCal i) z v _
    (hindep n) (measurable_calibAndTestScores S fHat _ _ z v (fun i ↦ hyCal i) hyTest)
    (fun i ↦ ?_)).trans hn
  have h1 :
      calibAndTestScores S fHat (fun i : Fin n ↦ xCal i) (fun i : Fin n ↦ uCal i)
        (fun i : Fin n ↦ yCal i) z v yTest i.castSucc =
      fun ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω) :=
    funext fun ω ↦ calibAndTestScores_castSucc S fHat _ _ _ z v yTest i ω
  have h2 :
      calibAndTestScores S fHat (fun i : Fin n ↦ xCal i) (fun i : Fin n ↦ uCal i)
        (fun i : Fin n ↦ yCal i) z v yTest (Fin.last n) =
      fun ω ↦ ellipsoidalScore S fHat z v (yTest ω) :=
    funext fun ω ↦ calibAndTestScores_last S fHat _ _ _ z v yTest ω
  rw [h1, h2]
  exact hlip i

/-! ### 3. Reachable-tube diameter penalty and perturbed one-step error coverage -/

/-- Maximum Euclidean extent $M(\mathcal{R}_k) := \mathrm{diam}(\mathcal{R}_k)$ of a joint
state-control reachable tube $\mathcal{R}_k \subseteq \mathbb{R}^{n_x} \times \mathbb{R}^{n_u}$. -/
def tubeMaxAxisLength {nx nu : ℕ} (R_k : Set (JointVec nx nu)) : ℝ :=
  Metric.diam R_k

theorem tubeMaxAxisLength_def {nx nu : ℕ} (R_k : Set (JointVec nx nu)) :
    tubeMaxAxisLength R_k = Metric.diam R_k := rfl

theorem tubeMaxAxisLength_nonneg {nx nu : ℕ} (R_k : Set (JointVec nx nu)) :
    0 ≤ tubeMaxAxisLength R_k :=
  Metric.diam_nonneg

/-- Reachable-tube coverage penalty $\gamma(\mathcal{R}_k) := 2 \hat\varepsilon M(\mathcal{R}_k)$.
-/
def tubePenalty {nx nu : ℕ} (εHat : ℝ) (R_k : Set (JointVec nx nu)) : ℝ :=
  2 * εHat * tubeMaxAxisLength R_k

theorem tubePenalty_def {nx nu : ℕ} (εHat : ℝ) (R_k : Set (JointVec nx nu)) :
    tubePenalty εHat R_k = 2 * εHat * tubeMaxAxisLength R_k := rfl

theorem tubePenalty_nonneg {nx nu : ℕ} {εHat : ℝ} (hε : 0 ≤ εHat)
    (R_k : Set (JointVec nx nu)) :
    0 ≤ tubePenalty εHat R_k :=
  mul_nonneg (mul_nonneg zero_le_two hε) (tubeMaxAxisLength_nonneg R_k)

@[simp, grind =]
theorem tubeMaxAxisLength_singleton {nx nu : ℕ} (p : JointVec nx nu) :
    tubeMaxAxisLength ({p} : Set (JointVec nx nu)) = 0 :=
  Metric.diam_singleton

@[simp, grind =]
theorem tubePenalty_singleton {nx nu : ℕ} (εHat : ℝ) (p : JointVec nx nu) :
    tubePenalty εHat ({p} : Set (JointVec nx nu)) = 0 := by
  simp [tubePenalty_def]

/-- At initial step $k = 0$, the SLS joint tube is a singleton, so `tubePenalty` vanishes. -/
@[grind =]
theorem tubePenalty_slsJointTube_zero {T nx nu : ℕ} (εHat : ℝ) (z : Fin T → StateVec nx)
    (v : Fin T → ControlVec nu) (Φx : Fin T → Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : Fin T → Fin T → Matrix (Fin nu) (Fin nx) ℝ) (hT : 0 < T) :
    tubePenalty εHat (slsJointTube z v Φx Φu ⟨0, hT⟩) = 0 := by
  simp only [slsJointTube_zero, tubePenalty_singleton]

/-- Any two state-control pairs in a bounded joint tube `R_k` satisfy
`jointDist x u z v ≤ tubeMaxAxisLength R_k`. -/
theorem jointDist_le_tubeMaxAxisLength {nx nu : ℕ} {x z : StateVec nx} {u v : ControlVec nu}
    {R_k : Set (JointVec nx nu)} (hx : toJointVec x u ∈ R_k) (hz : toJointVec z v ∈ R_k)
    (hbdd : Bornology.IsBounded R_k) :
    jointDist x u z v ≤ tubeMaxAxisLength R_k := by
  rw [jointDist_eq_dist, tubeMaxAxisLength_def]
  exact Metric.dist_le_diam_of_mem hbdd hx hz

/-- Measurability of the error-ellipsoid containment event `{ω | err ω ∈ errorEllipsoid S q(ω)}`
for measurable calibration states `yCal` and measurable residual `err`. -/
theorem measurableSet_dynamicsError_mem_errorEllipsoid {n nx nu : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {ρ α : ℝ} (hρ : 0 ≤ ρ) (hα1 : α < 1)
    (S : Matrix (Fin nx) (Fin nx) ℝ) (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    {yCal : Fin n → Ω → StateVec nx} (z : StateVec nx) (v : ControlVec nu)
    {err : Ω → StateVec nx} (hyCal : ∀ i, Measurable (yCal i)) (herr : Measurable err) :
    MeasurableSet {ω | err ω ∈ errorEllipsoid S
      (calibThreshold ρ α S fHat xCal uCal (fun i ↦ yCal i ω) z v)} := by
  simp only [mem_errorEllipsoid_iff, calibThreshold_def]
  exact Statistics.measurableSet_le_weightedConformalQuantile
    (calibNormWeight_nonneg xCal uCal z v hρ) (sub_pos.mpr hα1)
    (fun i ↦ measurable_ellipsoidalScore_comp S fHat (xCal i) (uCal i) (hyCal i))
    ((continuous_mahalanobisDist_right S 0).measurable.comp herr)

/-- **Reachable-Tube Error Coverage Guarantee (Random State-Control Pair)**: for a random pair
`(x ω, u ω)` whose nonconformity score `sTest ω` is measurable, independent of the calibration
scores, and within TV distance `εHat * tubeMaxAxisLength R_k` of the nominal score at `(z, v)`,
`dynamicsError (f ω) fHat (x ω) (u ω)` lies in `errorEllipsoid S q` with probability at least
$1 - \alpha - 2 \sum_i \tilde w_i^k d_{\mathrm{TV}}(S_{i,k}, S_{k,k}) - \gamma(\mathcal{R}_k)$. -/
theorem tube_error_coverage_random_ge {n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ρ α : ℝ} (εHat : ℝ)
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (S : Matrix (Fin nx) (Fin nx) ℝ) (f : Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (z : StateVec nx) (v : ControlVec nu) (x : Ω → StateVec nx) (u : Ω → ControlVec nu)
    (R_k : Set (JointVec nx nu))
    (hyCal : ∀ i, Measurable (yCal i)) (hfz : Measurable (fun ω ↦ f ω z v))
    (hsTest : Measurable (fun ω ↦ ellipsoidalScore S fHat (x ω) (u ω) (f ω (x ω) (u ω))))
    (hindep : ProbabilityTheory.iIndepFun
      (Fin.snoc (α := fun _ ↦ Ω → ℝ)
        (fun i ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω))
        (fun ω ↦ ellipsoidalScore S fHat (x ω) (u ω) (f ω (x ω) (u ω)))) P)
    (htube : ProbabilityTheory.probTvDist
        (P.map (fun ω ↦ ellipsoidalScore S fHat z v (f ω z v)))
        (P.map (fun ω ↦ ellipsoidalScore S fHat (x ω) (u ω) (f ω (x ω) (u ω)))) ≤
      εHat * tubeMaxAxisLength R_k) :
    1 - α - 2 * (∑ i : Fin n, calibNormWeight ρ xCal uCal z v i *
        ProbabilityTheory.probTvDist
          (P.map (fun ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω)))
          (P.map (fun ω ↦ ellipsoidalScore S fHat z v (f ω z v)))) -
      tubePenalty εHat R_k ≤
      P.real {ω | dynamicsError (f ω) fHat (x ω) (u ω) ∈
        errorEllipsoid S (calibThreshold ρ α S fHat xCal uCal (fun i ↦ yCal i ω) z v)} := by
  let sCal : Fin n → Ω → ℝ := fun i ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω)
  let sNom : Ω → ℝ := fun ω ↦ ellipsoidalScore S fHat z v (f ω z v)
  let sTest : Ω → ℝ := fun ω ↦ ellipsoidalScore S fHat (x ω) (u ω) (f ω (x ω) (u ω))
  let Svec : Fin (n + 1) → Ω → ℝ := Fin.snoc (α := fun _ ↦ Ω → ℝ) sCal sTest
  have hSvec_meas : ∀ j : Fin (n + 1), Measurable (Svec j) := by
    refine Fin.lastCases ?_ (fun i ↦ ?_)
    · simpa only [Svec, Fin.snoc_last] using hsTest
    · simpa only [Svec, Fin.snoc_castSucc] using
        measurable_ellipsoidalScore_comp S fHat (xCal i) (uCal i) (hyCal i)
  have hcov := Statistics.weighted_conformal_coverage_indep_ge P hα
    (calibNormWeight_nonneg xCal uCal z v hρ.1.le)
    (calibNormWeight_le_calibTestWeight xCal uCal z v hρ.1.le hρ.2)
    (sum_calibNormWeight_add_test_eq_one xCal uCal z v hρ.1.le) hindep hSvec_meas
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at hcov
  have hev : {ω | (sTest ω : EReal) ≤ Statistics.weightedConformalQuantile
        (calibNormWeight ρ xCal uCal z v) (calibTestWeight ρ xCal uCal z v)
        (fun i ↦ sCal i ω) (1 - α)} =
      {ω | dynamicsError (f ω) fHat (x ω) (u ω) ∈
        errorEllipsoid S (calibThreshold ρ α S fHat xCal uCal (fun i ↦ yCal i ω) z v)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, dynamicsError_mem_errorEllipsoid_iff, calibThreshold_def,
      sTest, sCal]
  rw [hev] at hcov
  have : IsProbabilityMeasure (P.map sNom) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_ellipsoidalScore_comp S fHat z v hfz).aemeasurable).mpr inferInstance
  have htri : ∑ i : Fin n, calibNormWeight ρ xCal uCal z v i *
        ProbabilityTheory.probTvDist (P.map (sCal i)) (P.map sTest) ≤
      (∑ i : Fin n, calibNormWeight ρ xCal uCal z v i *
        ProbabilityTheory.probTvDist (P.map (sCal i)) (P.map sNom)) +
      (∑ i : Fin n, calibNormWeight ρ xCal uCal z v i) *
        ProbabilityTheory.probTvDist (P.map sNom) (P.map sTest) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [calibNormWeight_nonneg xCal uCal z v hρ.1.le i,
      ProbabilityTheory.probTvDist_triangle (P.map (sCal i)) (P.map sNom) (P.map sTest)]
  have hmul_le : (∑ i : Fin n, calibNormWeight ρ xCal uCal z v i) *
      ProbabilityTheory.probTvDist (P.map sNom) (P.map sTest) ≤
      ProbabilityTheory.probTvDist (P.map sNom) (P.map sTest) :=
    mul_le_of_le_one_left (ProbabilityTheory.probTvDist_nonneg _ _)
      (sum_calibNormWeight_le_one xCal uCal z v hρ.1.le)
  rw [tubePenalty_def]
  linarith [htube]

/-- **Reachable-Tube Error Coverage Guarantee**: for any state-control pair `(x, u)` in a bounded
joint reachable tube `R_k` containing `(z, v)`, under independent calibration and perturbed test
scores with local Lipschitz score drift `probTvDist S_{k,k} S̃_{k,k} ≤ εHat * jointDist x u z v`,
$\Pr[\varepsilon(x, u) \in \mathcal{E}(z, v)] \ge 1 - \alpha - 2 \sum_i \tilde w_i^k
d_{\mathrm{TV}}(S_{i,k}, S_{k,k}) - \gamma(\mathcal{R}_k)$. -/
theorem tube_error_coverage_ge {n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ρ α εHat : ℝ}
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hεHat : 0 ≤ εHat)
    (S : Matrix (Fin nx) (Fin nx) ℝ) (f : Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (z x : StateVec nx) (v u : ControlVec nu) (R_k : Set (JointVec nx nu))
    (hx : toJointVec x u ∈ R_k) (hz : toJointVec z v ∈ R_k) (hbdd : Bornology.IsBounded R_k)
    (hyCal : ∀ i, Measurable (yCal i))
    (hfz : Measurable (fun ω ↦ f ω z v)) (hfx : Measurable (fun ω ↦ f ω x u))
    (hindep : ProbabilityTheory.iIndepFun
      (calibAndTestScores S fHat xCal uCal yCal x u (fun ω ↦ f ω x u)) P)
    (hlip : ProbabilityTheory.probTvDist
        (P.map (fun ω ↦ ellipsoidalScore S fHat z v (f ω z v)))
        (P.map (fun ω ↦ ellipsoidalScore S fHat x u (f ω x u))) ≤
      εHat * jointDist x u z v) :
    1 - α - 2 * (∑ i : Fin n, calibNormWeight ρ xCal uCal z v i *
        ProbabilityTheory.probTvDist
          (P.map (fun ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω)))
          (P.map (fun ω ↦ ellipsoidalScore S fHat z v (f ω z v)))) -
      tubePenalty εHat R_k ≤
      P.real {ω | dynamicsError (f ω) fHat x u ∈
        errorEllipsoid S (calibThreshold ρ α S fHat xCal uCal (fun i ↦ yCal i ω) z v)} :=
  tube_error_coverage_random_ge P εHat hρ hα S f fHat xCal uCal yCal z v
    (fun _ ↦ x) (fun _ ↦ u) R_k hyCal hfz (measurable_ellipsoidalScore_comp S fHat x u hfx)
    hindep (hlip.trans (mul_le_mul_of_nonneg_left (jointDist_le_tubeMaxAxisLength hx hz hbdd)
      hεHat))

/-! ### 4. Step miscoverage budget and trajectory-wide error coverage -/

/-- Total one-step miscoverage budget
$\sigma_k = \alpha_k + 2 \sum_{i=0}^{n-1} \tilde w_i^k d_{\mathrm{TV}}(S_{i,k}, S_{k,k}) +
\gamma(\mathcal{R}_k)$. -/
def stepTotalMiscoverage {n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ α εHat : ℝ) (S : Matrix (Fin nx) (Fin nx) ℝ)
    (f : Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    (yCal : Fin n → Ω → StateVec nx) (z : StateVec nx) (v : ControlVec nu)
    (R_k : Set (JointVec nx nu)) : ℝ :=
  α + 2 * (∑ i : Fin n, calibNormWeight ρ xCal uCal z v i *
    ProbabilityTheory.probTvDist
      (P.map (fun ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω)))
      (P.map (fun ω ↦ ellipsoidalScore S fHat z v (f ω z v)))) +
    tubePenalty εHat R_k

theorem stepTotalMiscoverage_def {n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ α εHat : ℝ) (S : Matrix (Fin nx) (Fin nx) ℝ)
    (f : Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    (yCal : Fin n → Ω → StateVec nx) (z : StateVec nx) (v : ControlVec nu)
    (R_k : Set (JointVec nx nu)) :
    stepTotalMiscoverage P ρ α εHat S f fHat xCal uCal yCal z v R_k =
      α + 2 * (∑ i : Fin n, calibNormWeight ρ xCal uCal z v i *
        ProbabilityTheory.probTvDist
          (P.map (fun ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω)))
          (P.map (fun ω ↦ ellipsoidalScore S fHat z v (f ω z v)))) +
        tubePenalty εHat R_k := rfl

theorem stepTotalMiscoverage_nonneg {n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ρ α εHat : ℝ} (hρ : 0 ≤ ρ) (hα : 0 ≤ α) (hε : 0 ≤ εHat)
    (S : Matrix (Fin nx) (Fin nx) ℝ)
    (f : Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    (yCal : Fin n → Ω → StateVec nx) (z : StateVec nx) (v : ControlVec nu)
    (R_k : Set (JointVec nx nu)) :
    0 ≤ stepTotalMiscoverage P ρ α εHat S f fHat xCal uCal yCal z v R_k := by
  rw [stepTotalMiscoverage_def]
  have hsum : 0 ≤ ∑ i : Fin n, calibNormWeight ρ xCal uCal z v i *
      ProbabilityTheory.probTvDist
        (P.map (fun ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω)))
        (P.map (fun ω ↦ ellipsoidalScore S fHat z v (f ω z v))) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (calibNormWeight_nonneg xCal uCal z v hρ i)
      (ProbabilityTheory.probTvDist_nonneg _ _)
  linarith [tubePenalty_nonneg hε R_k]

@[simp, grind =]
theorem stepTotalMiscoverage_singleton {n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ α εHat : ℝ) (S : Matrix (Fin nx) (Fin nx) ℝ)
    (f : Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu)
    (yCal : Fin n → Ω → StateVec nx) (z : StateVec nx) (v : ControlVec nu)
    (p : JointVec nx nu) :
    stepTotalMiscoverage P ρ α εHat S f fHat xCal uCal yCal z v {p} =
      α + 2 * ∑ i : Fin n, calibNormWeight ρ xCal uCal z v i *
        ProbabilityTheory.probTvDist
          (P.map (fun ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω)))
          (P.map (fun ω ↦ ellipsoidalScore S fHat z v (f ω z v))) := by
  simp [stepTotalMiscoverage_def]

/-- Boole's finite intersection lower bound: if each measurable event `E k` has probability at
least `1 - σ k`, then `P.real (⋂ k, E k) ≥ 1 - ∑ k, σ k`. -/
theorem measureReal_iInter_ge_one_sub_sum {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E : ι → Set Ω} {σ : ι → ℝ}
    (hE : ∀ k : ι, MeasurableSet (E k)) (hprob : ∀ k : ι, 1 - σ k ≤ P.real (E k)) :
    1 - ∑ k : ι, σ k ≤ P.real (⋂ k : ι, E k) := by
  have hcompl_inter : P.real (⋂ k : ι, E k)ᶜ = 1 - P.real (⋂ k : ι, E k) := by
    rw [MeasureTheory.measureReal_compl (MeasurableSet.iInter hE), probReal_univ]
  have hunion : P.real (⋂ k : ι, E k)ᶜ ≤ ∑ k : ι, P.real (E k)ᶜ := by
    rw [Set.compl_iInter]
    exact MeasureTheory.measureReal_iUnion_fintype_le (fun k : ι ↦ (E k)ᶜ)
  have hsum_le : ∑ k : ι, P.real (E k)ᶜ ≤ ∑ k : ι, σ k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [MeasureTheory.measureReal_compl (hE k), probReal_univ]
    linarith [hprob k]
  linarith

/-- **Trajectory-Wide Error Coverage Guarantee (Closed-Loop Random Trajectory)**: for a random
length-$T$ trajectory `(x k ω, u k ω)` satisfying the step-wise tube score conditions at every
step $k \in \mathrm{Fin}\,T$, the joint probability that $\varepsilon_k(x_k, u_k) \in
\mathcal{E}(z_k, v_k)$ holds across all $k \in \mathrm{Fin}\,T$ is at least
$1 - \sum_{k=0}^{T-1} \sigma_k$. -/
theorem trajectory_total_coverage_random_ge {T n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ρ : ℝ} {α : Fin T → ℝ} (εHat : Fin T → ℝ)
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1)
    (covSeq : Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (fStep : Fin T → Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (z : Fin T → StateVec nx) (v : Fin T → ControlVec nu)
    (x : Fin T → Ω → StateVec nx) (u : Fin T → Ω → ControlVec nu)
    (R_k : Fin T → Set (JointVec nx nu))
    (hyCal : ∀ i, Measurable (yCal i))
    (hfz : ∀ k, Measurable (fun ω ↦ fStep k ω (z k) (v k)))
    (hsTest : ∀ k, Measurable (fun ω ↦
      ellipsoidalScore (covSeq k) fHat (x k ω) (u k ω) (fStep k ω (x k ω) (u k ω))))
    (hindep : ∀ k, ProbabilityTheory.iIndepFun
      (Fin.snoc (α := fun _ ↦ Ω → ℝ)
        (fun i ω ↦ ellipsoidalScore (covSeq k) fHat (xCal i) (uCal i) (yCal i ω))
        (fun ω ↦
          ellipsoidalScore (covSeq k) fHat (x k ω) (u k ω) (fStep k ω (x k ω) (u k ω)))) P)
    (htube : ∀ k, ProbabilityTheory.probTvDist
        (P.map (fun ω ↦ ellipsoidalScore (covSeq k) fHat (z k) (v k) (fStep k ω (z k) (v k))))
        (P.map (fun ω ↦
          ellipsoidalScore (covSeq k) fHat (x k ω) (u k ω) (fStep k ω (x k ω) (u k ω)))) ≤
      εHat k * tubeMaxAxisLength (R_k k)) :
    1 - ∑ k : Fin T,
        stepTotalMiscoverage P ρ (α k) (εHat k) (covSeq k) (fStep k) fHat
          xCal uCal yCal (z k) (v k) (R_k k) ≤
      P.real (⋂ k : Fin T,
        {ω | dynamicsError (fStep k ω) fHat (x k ω) (u k ω) ∈
          errorEllipsoid (covSeq k)
            (calibThreshold ρ (α k) (covSeq k) fHat xCal uCal
              (fun i ↦ yCal i ω) (z k) (v k))}) := by
  refine measureReal_iInter_ge_one_sub_sum P (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [dynamicsError_mem_errorEllipsoid_iff, calibThreshold_def]
    exact Statistics.measurableSet_le_weightedConformalQuantile
      (calibNormWeight_nonneg xCal uCal (z k) (v k) hρ.1.le) (sub_pos.mpr (hα k).2)
      (fun i ↦ measurable_ellipsoidalScore_comp (covSeq k) fHat (xCal i) (uCal i) (hyCal i))
      (hsTest k)
  · have hstep := tube_error_coverage_random_ge P (εHat k) hρ (hα k) (covSeq k) (fStep k) fHat
      xCal uCal yCal (z k) (v k) (x k) (u k) (R_k k) hyCal (hfz k) (hsTest k) (hindep k) (htube k)
    rw [stepTotalMiscoverage_def]; linarith

/-- **Trajectory-Wide Error Coverage Guarantee**: for a length-$T$ trajectory `(x, u)` with
`(x k, u k) ∈ R_k k` inside bounded reachable tubes around `(z k, v k)`, under step-wise
calibration-test score independence and local Lipschitz drift, the joint probability that
$\varepsilon_k(x_k, u_k) \in \mathcal{E}(z_k, v_k)$ holds for all $k \in \mathrm{Fin}\,T$ is at
least $1 - \sum_{k=0}^{T-1} \sigma_k$. -/
theorem trajectory_total_coverage_ge {T n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ρ : ℝ} {α εHat : Fin T → ℝ}
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1)
    (hεHat : ∀ k, 0 ≤ εHat k) (covSeq : Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (fStep : Fin T → Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (z x : Fin T → StateVec nx) (v u : Fin T → ControlVec nu)
    (R_k : Fin T → Set (JointVec nx nu))
    (hx : ∀ k, toJointVec (x k) (u k) ∈ R_k k)
    (hz : ∀ k, toJointVec (z k) (v k) ∈ R_k k)
    (hbdd : ∀ k, Bornology.IsBounded (R_k k))
    (hyCal : ∀ i, Measurable (yCal i))
    (hfz : ∀ k, Measurable (fun ω ↦ fStep k ω (z k) (v k)))
    (hfx : ∀ k, Measurable (fun ω ↦ fStep k ω (x k) (u k)))
    (hindep : ∀ k, ProbabilityTheory.iIndepFun
      (calibAndTestScores (covSeq k) fHat xCal uCal yCal (x k) (u k)
        (fun ω ↦ fStep k ω (x k) (u k))) P)
    (hlip : ∀ k, ProbabilityTheory.probTvDist
        (P.map (fun ω ↦ ellipsoidalScore (covSeq k) fHat (z k) (v k) (fStep k ω (z k) (v k))))
        (P.map (fun ω ↦ ellipsoidalScore (covSeq k) fHat (x k) (u k) (fStep k ω (x k) (u k)))) ≤
      εHat k * jointDist (x k) (u k) (z k) (v k)) :
    1 - ∑ k : Fin T,
        stepTotalMiscoverage P ρ (α k) (εHat k) (covSeq k) (fStep k) fHat
          xCal uCal yCal (z k) (v k) (R_k k) ≤
      P.real (⋂ k : Fin T,
        {ω | dynamicsError (fStep k ω) fHat (x k) (u k) ∈
          errorEllipsoid (covSeq k)
            (calibThreshold ρ (α k) (covSeq k) fHat xCal uCal
              (fun i ↦ yCal i ω) (z k) (v k))}) :=
  trajectory_total_coverage_random_ge P εHat hρ hα covSeq fStep fHat xCal uCal yCal z v
    (fun k _ ↦ x k) (fun k _ ↦ u k) R_k hyCal hfz
    (fun k ↦ measurable_ellipsoidalScore_comp (covSeq k) fHat (x k) (u k) (hfx k))
    hindep fun k ↦ (hlip k).trans (mul_le_mul_of_nonneg_left
      (jointDist_le_tubeMaxAxisLength (hx k) (hz k) (hbdd k)) (hεHat k))

/-- **Trajectory-Wide Error Coverage Guarantee (Time-Homogeneous Dynamics)**: specialization of
`trajectory_total_coverage_ge` to a single time-homogeneous random dynamics map `f`, where every
step $k \in \mathrm{Fin}\,T$ evolves under `f` with `(x k, u k) ∈ R_k k` inside bounded reachable
tubes around `(z k, v k)`. -/
theorem trajectory_total_coverage_single_dynamics_ge {T n nx nu : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ρ : ℝ} {α εHat : Fin T → ℝ}
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1)
    (hεHat : ∀ k, 0 ≤ εHat k) (covSeq : Fin T → Matrix (Fin nx) (Fin nx) ℝ)
    (f : Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin n → StateVec nx) (uCal : Fin n → ControlVec nu) (yCal : Fin n → Ω → StateVec nx)
    (z x : Fin T → StateVec nx) (v u : Fin T → ControlVec nu)
    (R_k : Fin T → Set (JointVec nx nu))
    (hx : ∀ k, toJointVec (x k) (u k) ∈ R_k k)
    (hz : ∀ k, toJointVec (z k) (v k) ∈ R_k k)
    (hbdd : ∀ k, Bornology.IsBounded (R_k k))
    (hyCal : ∀ i, Measurable (yCal i))
    (hfz : ∀ k, Measurable (fun ω ↦ f ω (z k) (v k)))
    (hfx : ∀ k, Measurable (fun ω ↦ f ω (x k) (u k)))
    (hindep : ∀ k, ProbabilityTheory.iIndepFun
      (calibAndTestScores (covSeq k) fHat xCal uCal yCal (x k) (u k)
        (fun ω ↦ f ω (x k) (u k))) P)
    (hlip : ∀ k, ProbabilityTheory.probTvDist
        (P.map (fun ω ↦ ellipsoidalScore (covSeq k) fHat (z k) (v k) (f ω (z k) (v k))))
        (P.map (fun ω ↦ ellipsoidalScore (covSeq k) fHat (x k) (u k) (f ω (x k) (u k)))) ≤
      εHat k * jointDist (x k) (u k) (z k) (v k)) :
    1 - ∑ k : Fin T,
        stepTotalMiscoverage P ρ (α k) (εHat k) (covSeq k) f fHat
          xCal uCal yCal (z k) (v k) (R_k k) ≤
      P.real (⋂ k : Fin T,
        {ω | dynamicsError (f ω) fHat (x k) (u k) ∈
          errorEllipsoid (covSeq k)
            (calibThreshold ρ (α k) (covSeq k) fHat xCal uCal
              (fun i ↦ yCal i ω) (z k) (v k))}) :=
  trajectory_total_coverage_ge P hρ hα hεHat covSeq (fun _ ↦ f) fHat xCal uCal yCal z x v u
    R_k hx hz hbdd hyCal hfz hfx hindep hlip

/-- **Interpretable Coverage-Gap Guarantee (Distinct Calibration Distances)**: when the Euclidean
calibration-to-test distances $i \mapsto \|(z, v) - (x_i, u_i)\|_2$ are pairwise distinct
(`Function.Injective`), sorting via `Tuple.sort` produces a permutation `σ` with strictly
increasing sorted distances and the corresponding interpretable coverage-gap upper bound. -/
theorem calibCoverageGap_le_interpretableCoverageGapBound_of_injective {m nx nu : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ρ ε : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 ≤ ε)
    (xCal : Fin (m + 2) → StateVec nx) (uCal : Fin (m + 2) → ControlVec nu)
    (z : StateVec nx) (v : ControlVec nu) (scores : Fin (m + 3) → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun scores P) (hmeas : ∀ j, Measurable (scores j))
    (hlip : ∀ i : Fin (m + 2),
      ProbabilityTheory.probTvDist
          (P.map (scores i.castSucc)) (P.map (scores (Fin.last (m + 2)))) ≤
        ε * jointDist z v (xCal i) (uCal i))
    (hd_inj : Function.Injective (fun i : Fin (m + 2) ↦ jointDist z v (xCal i) (uCal i))) :
    ∃ σ : Fin (m + 2) ≃ Fin (m + 2),
      StrictMono (fun i : Fin (m + 2) ↦ jointDist z v (xCal (σ i)) (uCal (σ i))) ∧
        let dSorted := fun i : Fin (m + 2) ↦ jointDist z v (xCal (σ i)) (uCal (σ i))
        calibCoverageGap P (calibNormWeight ρ xCal uCal z v) scores ≤
          interpretableCoverageGapBound ρ ε (dSorted 0) (minAdjDiff dSorted)
            (maxAdjDiff dSorted) := by
  let d : Fin (m + 2) → ℝ := fun i ↦ jointDist z v (xCal i) (uCal i)
  let σ : Fin (m + 2) ≃ Fin (m + 2) := Tuple.sort d
  have hsort : StrictMono (fun i : Fin (m + 2) ↦ jointDist z v (xCal (σ i)) (uCal (σ i))) :=
    (Tuple.monotone_sort d).strictMono_of_injective (hd_inj.comp σ.injective)
  exact ⟨σ, hsort, calibCoverageGap_le_interpretableCoverageGapBound_of_equiv P hρ hε xCal uCal z v
    scores hindep hmeas hlip σ hsort⟩

/-- **Interpretable Coverage-Gap Guarantee (Ellipsoidal Scores)**: specialization of
`calibCoverageGap_le_interpretableCoverageGapBound` to `calibAndTestScores` for measurable
calibration and test next-states with independent scores and Lipschitz marginal TV drift. -/
theorem calibCoverageGap_ellipsoidal_le_interpretableCoverageGapBound {m nx nu : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ρ ε : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 ≤ ε)
    (S : Matrix (Fin nx) (Fin nx) ℝ) (f : Ω → StateVec nx → ControlVec nu → StateVec nx)
    (fHat : StateVec nx → ControlVec nu → StateVec nx)
    (xCal : Fin (m + 2) → StateVec nx) (uCal : Fin (m + 2) → ControlVec nu)
    (yCal : Fin (m + 2) → Ω → StateVec nx) (z : StateVec nx) (v : ControlVec nu)
    (hyCal : ∀ i, Measurable (yCal i)) (hf : Measurable (fun ω ↦ f ω z v))
    (hindep : ProbabilityTheory.iIndepFun
      (calibAndTestScores S fHat xCal uCal yCal z v (fun ω ↦ f ω z v)) P)
    (hlip : ∀ i : Fin (m + 2),
      ProbabilityTheory.probTvDist
          (P.map (fun ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω)))
          (P.map (fun ω ↦ ellipsoidalScore S fHat z v (f ω z v))) ≤
        ε * jointDist z v (xCal i) (uCal i))
    (hsort : StrictMono (fun i : Fin (m + 2) ↦ jointDist z v (xCal i) (uCal i))) :
    let d := fun i : Fin (m + 2) ↦ jointDist z v (xCal i) (uCal i)
    calibCoverageGap P (calibNormWeight ρ xCal uCal z v)
        (calibAndTestScores S fHat xCal uCal yCal z v (fun ω ↦ f ω z v)) ≤
      interpretableCoverageGapBound ρ ε (d 0) (minAdjDiff d) (maxAdjDiff d) := by
  refine calibCoverageGap_le_interpretableCoverageGapBound P hρ hε xCal uCal z v
    (calibAndTestScores S fHat xCal uCal yCal z v (fun ω ↦ f ω z v)) hindep
    (measurable_calibAndTestScores S fHat xCal uCal z v hyCal hf) (fun i ↦ ?_) hsort
  have h1 :
      calibAndTestScores S fHat xCal uCal yCal z v (fun ω ↦ f ω z v) i.castSucc =
      fun ω ↦ ellipsoidalScore S fHat (xCal i) (uCal i) (yCal i ω) :=
    funext fun ω ↦ calibAndTestScores_castSucc S fHat xCal uCal yCal z v (fun ω ↦ f ω z v) i ω
  have h2 :
      calibAndTestScores S fHat xCal uCal yCal z v (fun ω ↦ f ω z v) (Fin.last (m + 2)) =
      fun ω ↦ ellipsoidalScore S fHat z v (f ω z v) :=
    funext fun ω ↦ calibAndTestScores_last S fHat xCal uCal yCal z v (fun ω ↦ f ω z v) ω
  rw [h1, h2]
  exact hlip i

end Papers.arxiv_2602_12047
