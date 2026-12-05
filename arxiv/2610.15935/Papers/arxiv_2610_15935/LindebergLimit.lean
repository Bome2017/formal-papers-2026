module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Lodi, "A clarification of
   Fermi's formula for the maximum of partial sums", arXiv:2610.15935,
   https://arxiv.org/abs/2610.15935. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.15935/README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2610_15935.Basic
public import TauCeti.Probability.Distributions.FoldedNormal.Basic
import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.FunctionalLimit.LindebergDonsker
import PaperLib.Probability.FunctionalLimit.PathSlutsky
import TauCeti.Probability.Distributions.FoldedNormal.Quantile

/-!
# Functional Lindeberg Limit for the Maximum of Discrete Partial Sums

This file formalizes the variance-clock functional central limit theorem, discrete survival-limit
formula, error-function approximation, and fixed-threshold i.i.d. asymptotics from Alessandro
Lodi's note *A clarification of Fermi's formula for the maximum of partial sums*
(`arXiv:2610.15935`), proved under standard Lean axioms.

For a triangular array of row-wise independent centered square-integrable increments
$Y_{n,1}, \dots, Y_{n,n}$ with variances $\sigma_{n,k}^2$ and positive accumulated variance
$V_n = \sum_{k=1}^n \sigma_{n,k}^2 > 0$ ($n \ge 1$), using the Lindeberg tail ratio
$L_n(\varepsilon) = V_n^{-1} \sum_{k=1}^n \int_{\{|Y_{n,k}| > \varepsilon \sqrt{V_n}\}} Y_{n,k}^2$
(`lindebergRatio` from `Basic`), we define the accumulated-variance clock $t_{n,k} = V_n^{-1} V_k$
and the continuous polygonal partial-sum path `varianceClockPath` interpolating
$(t_{n,k}, \widetilde{S}_{n,k} / \sqrt{V_n})$ after filtering out zero-variance increments. We prove
$\sigma_{n,k}^2 / V_n \le \varepsilon^2 + L_n(\varepsilon)$ and
$\max_{1 \le k \le n} \sigma_{n,k}^2 / V_n \to 0$, establish weak convergence of `varianceClockPath`
to `ProbabilityTheory.stdWienerMeasure` without any equal-variance restriction, identify
`(stdWienerMeasure : Measure _).map ContinuousMap.supVal` with
`TauCeti.Probability.foldedNormalMeasure 0 1`, and deduce $P_n(M_n \le a_n) \to 2\Phi(b) - 1$ and
$P_n(M_n \le a_n) - \mathrm{erf}(a_n / \sqrt{2 V_n}) \to 0$ whenever $a_n \ge 0$ and
$a_n / \sqrt{V_n} \to b \ge 0$. For i.i.d. increments we deduce $L_n(\varepsilon) \to 0$ and, for
fixed $a > 0$, $P(M_n \le a) \to 0$ and $P(M_n > a) \to 1$, plus a concrete non-i.i.d. alternating
Gaussian witness on $\mathbb{N} \to \mathbb{R}$.

## Main declarations

* `Papers.«arxiv-2610.15935».varianceClock`,
  `Papers.«arxiv-2610.15935».variance_div_totalVariance_le_sq_add_lindebergRatio`,
  `Papers.«arxiv-2610.15935».tendsto_max_variance_div_totalVariance_zero`.
* `Papers.«arxiv-2610.15935».cleanIncrement`, `Papers.«arxiv-2610.15935».varianceClockPath`,
  `Papers.«arxiv-2610.15935».supVal_varianceClockPath`,
  `Papers.«arxiv-2610.15935».tendsto_varianceClockPath_stdWienerMeasure`,
  `Papers.«arxiv-2610.15935».map_supVal_stdWienerMeasure`.
* `Papers.«arxiv-2610.15935».tendsto_discreteSurvivalProb_of_lindeberg`,
  `Papers.«arxiv-2610.15935».tendsto_discreteSurvivalProb_sub_erf_of_lindeberg`,
  `Papers.«arxiv-2610.15935».lindeberg_limit_and_erf_approx`,
  `Papers.«arxiv-2610.15935».tendsto_lindebergRatio_of_iid`,
  `Papers.«arxiv-2610.15935».tendsto_discreteSurvivalProb_and_crossing_of_iid`,
  `Papers.«arxiv-2610.15935».exists_non_iid_lindeberg_limit_witness`.

## Source correspondence

* `\label{eq:lindeberg}`: `variance_div_totalVariance_le_sq_add_lindebergRatio`,
  `tendsto_max_variance_div_totalVariance_zero`, `varianceClock`, `cleanIncrement`,
  `varianceClockPath`, `supVal_varianceClockPath`, `tendsto_varianceClockPath_stdWienerMeasure`,
  `map_supVal_stdWienerMeasure`.
* `\label{prop:limit}`, `\label{eq:limit}`, `\label{eq:approx}`, `\label{eq:fixed}`:
  `tendsto_discreteSurvivalProb_of_lindeberg`, `tendsto_discreteSurvivalProb_sub_erf_of_lindeberg`,
  `lindeberg_limit_and_erf_approx`, `tendsto_lindebergRatio_of_iid`,
  `tendsto_discreteSurvivalProb_and_crossing_of_iid`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2610_15935

/-! ### Accumulated-variance clock and step-gap negligibility -/

/-- The accumulated-variance clock $t_{n,k} = V_n^{-1} V_k$ parametrizing partial sums up to
horizon $n$ by their share of the total variance $V_n$. -/
noncomputable def varianceClock {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n k : ℕ) : ℝ :=
  (totalVariance P Y n)⁻¹ * totalVariance P Y k

/-- Unfolding formula for `varianceClock`. -/
theorem varianceClock_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n k : ℕ) : varianceClock P Y n k = (totalVariance P Y n)⁻¹ * totalVariance P Y k := rfl

/-- At step zero, the variance clock starts at $0$: $t_{n,0} = 0$. -/
@[simp, grind =]
theorem varianceClock_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n : ℕ) : varianceClock P Y n 0 = 0 := by simp [varianceClock]

/-- When the accumulated variance $V_n$ is positive, the terminal variance-clock time equals $1$:
$t_{n,n} = 1$. -/
theorem varianceClock_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    {n : ℕ} (hV : 0 < totalVariance P Y n) : varianceClock P Y n n = 1 := inv_mul_cancel₀ hV.ne'

/-- Every variance-clock node $t_{n,k}$ is nonnegative. -/
theorem varianceClock_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n k : ℕ) : 0 ≤ varianceClock P Y n k :=
  mul_nonneg (inv_nonneg.2 (totalVariance_nonneg P Y n)) (totalVariance_nonneg P Y k)

/-- For fixed horizon $n$, the variance clock $k \mapsto t_{n,k}$ is monotone nondecreasing. -/
theorem varianceClock_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n : ℕ) : Monotone (varianceClock P Y n) := fun _ _ hk ↦
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hk)
      fun _ _ _ ↦ variance_nonneg _ P)
    (inv_nonneg.2 (totalVariance_nonneg P Y n))

/-- For every $k \le n$, the variance-clock coordinate $t_{n,k}$ is at most $1$. -/
theorem varianceClock_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    {n k : ℕ} (hk : k ≤ n) : varianceClock P Y n k ≤ 1 := by
  rcases (totalVariance_nonneg P Y n).eq_or_lt with h0 | hpos
  · simp [varianceClock, ← h0]
  · exact (varianceClock_mono P Y n hk).trans_eq (varianceClock_self hpos)

/-- One-step increment identity $t_{n,k+1} - t_{n,k} = \mathrm{Var}(Y_{k+1}) / V_n$ for the
variance clock. -/
theorem varianceClock_succ_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n k : ℕ) :
    varianceClock P Y n (k + 1) - varianceClock P Y n k =
      variance (Y (k + 1)) P / totalVariance P Y n := by
  rw [varianceClock_def, varianceClock_def, totalVariance_succ, mul_add, add_sub_cancel_left,
    div_eq_inv_mul]

/-- Each normalized increment variance $\mathrm{Var}(Y_k) / V_n$ ($1 \le k \le n$) on a
probability space is bounded above by $\varepsilon^2 + L_n(\varepsilon)$. -/
theorem variance_div_totalVariance_le_sq_add_lindebergRatio
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {n : ℕ} (hV : 0 < totalVariance P Y n)
    (hL2 : ∀ k ∈ Finset.Icc 1 n, MemLp (Y k) 2 P)
    (hmean : ∀ k ∈ Finset.Icc 1 n, ∫ ω, Y k ω ∂P = 0)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 n) (ε : ℝ) :
    variance (Y k) P / totalVariance P Y n ≤ ε ^ 2 + lindebergRatio P Y n ε := by
  have hvar : variance (Y k) P = ∫ ω, (Y k ω) ^ 2 ∂P :=
    variance_of_integral_eq_zero (hL2 k hk).aemeasurable (hmean k hk)
  have htrunc :=
    integral_sq_le_sq_add_setIntegral_abs_gt (hL2 k hk) (ε * √(totalVariance P Y n))
  rw [mul_pow, Real.sq_sqrt hV.le] at htrunc
  let f : ℕ → ℝ := fun j ↦ ∫ ω in {ω | ε * √(totalVariance P Y n) < |Y j ω|}, (Y j ω) ^ 2 ∂P
  have hle_sum : f k ≤ ∑ j ∈ Finset.Icc 1 n, f j :=
    Finset.single_le_sum (f := f) (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hk
  rw [div_le_iff₀ hV, hvar, add_mul, lindebergRatio_def, mul_comm (totalVariance P Y n)⁻¹,
    inv_mul_cancel_right₀ hV.ne']
  dsimp [f] at hle_sum; linarith

private lemma fold_max_zero_nonneg' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih

private lemma fold_max_zero_le' {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ j ∈ s, f j ≤ c) : s.fold max (0 : ℝ) f ≤ c := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hc
  | insert a t _ ih =>
    rw [Finset.fold_insert_idem]
    exact max_le (hf a (Finset.mem_insert_self a t))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma le_fold_max_zero' {ι : Type*} {s : Finset ι} (f : ι → ℝ) {j : ι} (hj : j ∈ s) :
    f j ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp at hj
  | insert _ _ _ ih =>
    rw [Finset.fold_insert_idem]
    exact (Finset.mem_insert.1 hj).elim (fun h ↦ h ▸ le_max_left _ _)
      fun hjt ↦ (ih hjt).trans (le_max_right _ _)

/-- Under the Lindeberg condition, the maximum normalized step variance
$\max_{1 \le k \le n} \mathrm{Var}(Y_{n,k}) / V_n$ (equivalently, the largest consecutive gap of
the variance clock) tends to $0$ as $n \to \infty$. -/
theorem tendsto_max_variance_div_totalVariance_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Y : (n : ℕ) → ℕ → Ω n → ℝ}
    (hL2 : ∀ n, ∀ k ∈ Finset.Icc 1 n, MemLp (Y n k) 2 (P n))
    (hmean : ∀ n, ∀ k ∈ Finset.Icc 1 n, ∫ ω, Y n k ω ∂P n = 0)
    (hV : ∀ n, 1 ≤ n → 0 < totalVariance (P n) (Y n) n)
    (hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ lindebergRatio (P n) (Y n) n ε) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (Finset.Icc 1 n).fold max (0 : ℝ)
      (fun k ↦ variance (Y n k) (P n) / totalVariance (P n) (Y n) n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hε : 0 < √(δ / 2) := Real.sqrt_pos.2 (half_pos hδ)
  filter_upwards [Filter.Ici_mem_atTop 1,
    (Metric.tendsto_nhds.1 (hlind √(δ / 2) hε)) (δ / 2) (half_pos hδ)] with n hn hln
  have hfold_nn := fold_max_zero_nonneg' (Finset.Icc 1 n)
    (fun k ↦ variance (Y n k) (P n) / totalVariance (P n) (Y n) n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hfold_nn]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (lindebergRatio_nonneg (P n) (Y n) n _)] at hln
  have hle : (Finset.Icc 1 n).fold max (0 : ℝ)
      (fun k ↦ variance (Y n k) (P n) / totalVariance (P n) (Y n) n) ≤
      δ / 2 + lindebergRatio (P n) (Y n) n √(δ / 2) := by
    refine fold_max_zero_le' (Finset.Icc 1 n)
      (add_nonneg (half_pos hδ).le (lindebergRatio_nonneg _ _ _ _)) fun k hk ↦ ?_
    have h1 := variance_div_totalVariance_le_sq_add_lindebergRatio
      (hV n hn) (hL2 n) (hmean n) hk √(δ / 2)
    rwa [Real.sq_sqrt (half_pos hδ).le] at h1
  linarith

/-! ### Zero-variance increment removal and the variance-clock polygonal path -/

/-- Zero-variance-filtered increment replacing $Y_k$ by $0$ whenever $\mathrm{Var}(Y_k) = 0$, so
that repeated variance-clock nodes carry identically zero increments at every sample point. -/
noncomputable def cleanIncrement {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  if variance (Y k) P = 0 then 0 else Y k ω

/-- Unfolding formula for `cleanIncrement`. -/
theorem cleanIncrement_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) : cleanIncrement P Y k ω = if variance (Y k) P = 0 then 0 else Y k ω := rfl

/-- Almost-everywhere measurability of `cleanIncrement P Y k` from that of `Y k`. -/
theorem aemeasurable_cleanIncrement {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {k : ℕ} (hY : AEMeasurable (Y k) P) :
    AEMeasurable (cleanIncrement P Y k) P := by
  by_cases hv : variance (Y k) P = 0
  · have h0 : cleanIncrement P Y k = fun _ ↦ (0 : ℝ) := funext fun _ ↦ by simp [cleanIncrement, hv]
    exact h0 ▸ aemeasurable_const
  · have heq : cleanIncrement P Y k = Y k := funext fun _ ↦ by simp [cleanIncrement, hv]
    exact heq ▸ hY

/-- Membership of `cleanIncrement P Y k` in $L^2(P)$ from that of `Y k`. -/
theorem memLp_cleanIncrement {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    {k : ℕ} (hY : MemLp (Y k) 2 P) : MemLp (cleanIncrement P Y k) 2 P := by
  by_cases hv : variance (Y k) P = 0
  · have h0 : cleanIncrement P Y k = 0 := funext fun _ ↦ by simp [cleanIncrement, hv]
    exact h0 ▸ MemLp.zero
  · have heq : cleanIncrement P Y k = Y k := funext fun _ ↦ by simp [cleanIncrement, hv]
    exact heq ▸ hY

/-- If $Y_k \in L^2(P)$ has expectation zero, then `cleanIncrement P Y k` equals $Y_k$
$P$-almost everywhere. -/
theorem cleanIncrement_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    {k : ℕ} (hL2 : MemLp (Y k) 2 P) (hmean : ∫ ω, Y k ω ∂P = 0) :
    cleanIncrement P Y k =ᵐ[P] Y k := by
  by_cases hv : variance (Y k) P = 0
  · have hsq_zero : ∫ ω, (Y k ω) ^ 2 ∂P = 0 := by
      rw [← variance_of_integral_eq_zero hL2.aemeasurable hmean, hv]
    have hae_sq := (integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun _ ↦ sq_nonneg _) hL2.integrable_sq).1 hsq_zero
    filter_upwards [hae_sq] with ω hω
    simp [cleanIncrement, hv, sq_eq_zero_iff.1 hω]
  · exact .of_forall fun ω ↦ by simp [cleanIncrement, hv]

private lemma ae_ball_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι)
    {p : ι → Ω → Prop} (hp : ∀ i ∈ s, ∀ᵐ ω ∂P, p i ω) : ∀ᵐ ω ∂P, ∀ i ∈ s, p i ω := by
  classical
  induction s using Finset.induction with
  | empty => exact .of_forall fun _ _ hi ↦ False.elim (Finset.notMem_empty _ hi)
  | insert a t _ ih =>
    filter_upwards [hp a (Finset.mem_insert_self a t),
      ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)] with ω ha ht i hi
    exact (Finset.mem_insert.1 hi).elim (fun h ↦ h ▸ ha) (ht i)

/-- Almost-everywhere agreement of partial sums of `cleanIncrement P Y` and `Y` for centered
$L^2(P)$ increments. -/
theorem partialSum_cleanIncrement_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {k : ℕ} (hL2 : ∀ i ∈ Finset.Icc 1 k, MemLp (Y i) 2 P)
    (hmean : ∀ i ∈ Finset.Icc 1 k, ∫ ω, Y i ω ∂P = 0) :
    partialSum (cleanIncrement P Y) k =ᵐ[P] partialSum Y k :=
  (ae_ball_finset (Finset.Icc 1 k) fun i hi ↦
    cleanIncrement_ae_eq (hL2 i hi) (hmean i hi)).mono fun _ hω ↦ partialSum_congr hω

/-- Almost-everywhere agreement of running maxima of `cleanIncrement P Y` and `Y` for centered
$L^2(P)$ increments. -/
theorem maxPartialSum_cleanIncrement_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {n : ℕ} (hL2 : ∀ i ∈ Finset.Icc 1 n, MemLp (Y i) 2 P)
    (hmean : ∀ i ∈ Finset.Icc 1 n, ∫ ω, Y i ω ∂P = 0) :
    maxPartialSum (cleanIncrement P Y) n =ᵐ[P] maxPartialSum Y n :=
  (ae_ball_finset (Finset.Icc 1 n) fun i hi ↦
    cleanIncrement_ae_eq (hL2 i hi) (hmean i hi)).mono fun _ hω ↦ maxPartialSum_congr hω

/-- Piecewise-linear unit ramp on $[t_{n,j}, t_{n,j+1}]$ for positive variance-clock steps, and
$0$ on zero-length steps. -/
noncomputable def varianceClockRamp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n j : ℕ) : C(unitInterval, ℝ) :=
  if varianceClock P Y n j < varianceClock P Y n (j + 1) then
    ⟨fun t : unitInterval ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one
      (((t : ℝ) - varianceClock P Y n j) /
        (varianceClock P Y n (j + 1) - varianceClock P Y n j)) : ℝ),
      continuous_subtype_val.comp <| continuous_projIcc.comp <|
        (continuous_subtype_val.sub continuous_const).div_const _⟩
  else 0

/-- Unfolding formula for `varianceClockRamp`. -/
theorem varianceClockRamp_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n j : ℕ) :
    varianceClockRamp P Y n j = if varianceClock P Y n j < varianceClock P Y n (j + 1) then
      ⟨fun t : unitInterval ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one
        (((t : ℝ) - varianceClock P Y n j) /
          (varianceClock P Y n (j + 1) - varianceClock P Y n j)) : ℝ),
        continuous_subtype_val.comp <| continuous_projIcc.comp <|
          (continuous_subtype_val.sub continuous_const).div_const _⟩ else 0 := rfl

private lemma varianceClockRamp_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n j : ℕ) (t : unitInterval) :
    varianceClockRamp P Y n j t ∈ Icc (0 : ℝ) 1 := by
  dsimp [varianceClockRamp]; split_ifs
  · exact (Set.projIcc (0 : ℝ) 1 zero_le_one _).2
  · exact ⟨le_rfl, zero_le_one⟩

private lemma scaledClean_eq_zero_of_not_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n j : ℕ) (ω : Ω)
    (h : ¬ varianceClock P Y n j < varianceClock P Y n (j + 1)) :
    (√(totalVariance P Y n))⁻¹ * cleanIncrement P Y (j + 1) ω = 0 := by
  have heq : varianceClock P Y n (j + 1) - varianceClock P Y n j = 0 :=
    sub_eq_zero.2 ((varianceClock_mono P Y n (Nat.le_succ j)).antisymm (not_lt.1 h)).symm
  rw [varianceClock_succ_sub] at heq
  rcases (totalVariance_nonneg P Y n).eq_or_lt with hV0 | hVpos
  · simp [← hV0]
  · simp [cleanIncrement, (div_eq_zero_iff.1 heq).resolve_right hVpos.ne']

private lemma varianceClockRamp_smul_of_le_left {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n j : ℕ) (ω : Ω) {t : unitInterval} (ht : (t : ℝ) ≤ varianceClock P Y n j) :
    ((√(totalVariance P Y n))⁻¹ * cleanIncrement P Y (j + 1) ω) *
      varianceClockRamp P Y n j t = 0 := by
  dsimp [varianceClockRamp]; split_ifs with hlt
  · simp [Set.projIcc_of_le_left zero_le_one
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 hlt).le)]
  · simp

private lemma varianceClockRamp_smul_of_right_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n j : ℕ) (ω : Ω) {t : unitInterval}
    (ht : varianceClock P Y n (j + 1) ≤ (t : ℝ)) :
    ((√(totalVariance P Y n))⁻¹ * cleanIncrement P Y (j + 1) ω) *
      varianceClockRamp P Y n j t =
        (√(totalVariance P Y n))⁻¹ * cleanIncrement P Y (j + 1) ω := by
  dsimp [varianceClockRamp]; split_ifs with hlt
  · have hdiv : 1 ≤ ((t : ℝ) - varianceClock P Y n j) /
        (varianceClock P Y n (j + 1) - varianceClock P Y n j) :=
      (one_le_div (sub_pos.2 hlt)).2 (sub_le_sub_right ht _)
    simp [Set.projIcc_of_right_le zero_le_one hdiv]
  · simp [scaledClean_eq_zero_of_not_lt P Y n j ω hlt]

/-- Continuous polygonal partial-sum path in `C(unitInterval, ℝ)` on the accumulated-variance
clock, linearly interpolating $(t_{n,k}, S_k(\widetilde{Y})(\omega) / \sqrt{V_n})$ for
$0 \le k \le n$ when $V_n > 0$ and vanishing when $V_n = 0$. -/
noncomputable def varianceClockPath {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : C(unitInterval, ℝ) :=
  ∑ j ∈ Finset.range n,
    ((√(totalVariance P Y n))⁻¹ * cleanIncrement P Y (j + 1) ω) • varianceClockRamp P Y n j

/-- Unfolding formula for `varianceClockPath`. -/
theorem varianceClockPath_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    varianceClockPath P Y n ω = ∑ j ∈ Finset.range n,
      ((√(totalVariance P Y n))⁻¹ * cleanIncrement P Y (j + 1) ω) • varianceClockRamp P Y n j :=
  rfl

/-- Almost-everywhere measurability of `varianceClockPath P Y n` into `C(unitInterval, ℝ)` from
almost-everywhere measurability of $Y_1, \dots, Y_n$. -/
theorem aemeasurable_varianceClockPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {n : ℕ} (hY : ∀ k ∈ Finset.Icc 1 n, AEMeasurable (Y k) P) :
    AEMeasurable (varianceClockPath P Y n) P :=
  Finset.aemeasurable_fun_sum (Finset.range n) fun j hj ↦
    ((aemeasurable_cleanIncrement (hY (j + 1) (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 j,
      Nat.succ_le_of_lt (Finset.mem_range.1 hj)⟩))).const_mul _).smul_const _

private lemma sum_range_fun_add_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    (∑ j ∈ Finset.range k, f (j + 1)) = ∑ i ∈ Finset.Icc 1 k, f i := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]

private lemma sum_range_scaledClean_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    (∑ j ∈ Finset.range k, (√(totalVariance P Y n))⁻¹ * cleanIncrement P Y (j + 1) ω) =
      partialSum (cleanIncrement P Y) k ω / √(totalVariance P Y n) := by
  rw [← Finset.mul_sum, sum_range_fun_add_one (fun i ↦ cleanIncrement P Y i ω), ← partialSum_def,
    div_eq_inv_mul]

/-- Node interpolation: for every $k \le n$ and every $t \in [0, 1]$ with
$(t : \mathbb{R}) = t_{n,k}$, `varianceClockPath P Y n ω t` equals
$S_k(\widetilde{Y})(\omega) / \sqrt{V_n}$. -/
theorem varianceClockPath_of_coe_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) {n k : ℕ} (hk : k ≤ n) (ω : Ω) {t : unitInterval}
    (ht : (t : ℝ) = varianceClock P Y n k) :
    varianceClockPath P Y n ω t =
      partialSum (cleanIncrement P Y) k ω / √(totalVariance P Y n) := by
  rw [varianceClockPath_def, ContinuousMap.coe_sum, Finset.sum_apply,
    ← Finset.sum_range_add_sum_Ico _ hk]
  have hleft : (∑ j ∈ Finset.range k,
        (((√(totalVariance P Y n))⁻¹ * cleanIncrement P Y (j + 1) ω) •
          varianceClockRamp P Y n j) t) =
      ∑ j ∈ Finset.range k, (√(totalVariance P Y n))⁻¹ * cleanIncrement P Y (j + 1) ω :=
    Finset.sum_congr rfl fun j hj ↦ (ContinuousMap.smul_apply _ _ _).trans <|
      varianceClockRamp_smul_of_right_le P Y n j ω
        (ht ▸ varianceClock_mono P Y n (Nat.succ_le_of_lt (Finset.mem_range.1 hj)))
  have hright : (∑ j ∈ Finset.Ico k n,
        (((√(totalVariance P Y n))⁻¹ * cleanIncrement P Y (j + 1) ω) •
          varianceClockRamp P Y n j) t) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ (ContinuousMap.smul_apply _ _ _).trans <|
      varianceClockRamp_smul_of_le_left P Y n j ω
        (ht ▸ varianceClock_mono P Y n (Finset.mem_Ico.1 hj).1)
  rw [hleft, hright, add_zero, sum_range_scaledClean_eq]

/-- At $t = 0$, `varianceClockPath P Y n ω 0` vanishes identically. -/
@[simp, grind =]
theorem varianceClockPath_apply_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : varianceClockPath P Y n ω 0 = 0 := by
  simpa using varianceClockPath_of_coe_eq P Y (Nat.zero_le n) ω
    (by simp : ((0 : unitInterval) : ℝ) = varianceClock P Y n 0)

private lemma varianceClockPath_on_subinterval {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) {n k : ℕ} (hk : k < n) (ω : Ω) {t : unitInterval}
    (ht₁ : varianceClock P Y n k ≤ (t : ℝ)) (ht₂ : (t : ℝ) ≤ varianceClock P Y n (k + 1)) :
    varianceClockPath P Y n ω t =
      partialSum (cleanIncrement P Y) k ω / √(totalVariance P Y n) +
        varianceClockRamp P Y n k t *
          ((√(totalVariance P Y n))⁻¹ * cleanIncrement P Y (k + 1) ω) := by
  rw [varianceClockPath_def, ContinuousMap.coe_sum, Finset.sum_apply,
    ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hk), Finset.sum_range_succ]
  have hleft : (∑ j ∈ Finset.range k,
        (((√(totalVariance P Y n))⁻¹ * cleanIncrement P Y (j + 1) ω) •
          varianceClockRamp P Y n j) t) =
      partialSum (cleanIncrement P Y) k ω / √(totalVariance P Y n) := by
    rw [← sum_range_scaledClean_eq]
    exact Finset.sum_congr rfl fun j hj ↦ (ContinuousMap.smul_apply _ _ _).trans <|
      varianceClockRamp_smul_of_right_le P Y n j ω
        ((varianceClock_mono P Y n (Nat.succ_le_of_lt (Finset.mem_range.1 hj))).trans ht₁)
  have hright : (∑ j ∈ Finset.Ico (k + 1) n,
        (((√(totalVariance P Y n))⁻¹ * cleanIncrement P Y (j + 1) ω) •
          varianceClockRamp P Y n j) t) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ (ContinuousMap.smul_apply _ _ _).trans <|
      varianceClockRamp_smul_of_le_left P Y n j ω
        (ht₂.trans (varianceClock_mono P Y n (Finset.mem_Ico.1 hj).1))
  rw [hleft, hright, add_zero, ContinuousMap.smul_apply, smul_eq_mul, mul_comm]

private lemma exists_subinterval_of_monotone {f : ℕ → ℝ} (hf : Monotone f) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {x : ℝ}, f 0 ≤ x → x ≤ f n → ∃ k < n, f k ≤ x ∧ x ≤ f (k + 1)
  | 0, hn, _, _, _ => absurd hn (by decide)
  | 1, _, _, hx₀, hx₁ => ⟨0, Nat.zero_lt_one, hx₀, hx₁⟩
  | m + 2, _, x, hx₀, hx₁ => by
      rcases le_or_gt x (f (m + 1)) with hle | hgt
      · obtain ⟨k, hk, hk₁, hk₂⟩ := exists_subinterval_of_monotone hf (Nat.succ_pos m) hx₀ hle
        exact ⟨k, Nat.lt_succ_of_lt hk, hk₁, hk₂⟩
      · exact ⟨m + 1, Nat.lt_succ_self (m + 1), hgt.le, hx₁⟩

/-- For every horizon $n$ and sample point $\omega$, the path maximum
`(varianceClockPath P Y n ω).supVal` equals
`maxPartialSum (cleanIncrement P Y) n ω / √(totalVariance P Y n)`. -/
theorem supVal_varianceClockPath {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (varianceClockPath P Y n ω).supVal =
      maxPartialSum (cleanIncrement P Y) n ω / √(totalVariance P Y n) := by
  rcases (totalVariance_nonneg P Y n).eq_or_lt with hV0 | hVpos
  · have hzero : varianceClockPath P Y n ω = 0 := by simp [varianceClockPath, ← hV0]
    simp [hzero, ← hV0]
  · have hn : 1 ≤ n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp at hVpos
      · exact Nat.one_le_iff_ne_zero.2 hn0
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.supVal_le_iff _ _).2 fun t ↦ ?_
      obtain ⟨k, hk_lt, ht₁, ht₂⟩ := exists_subinterval_of_monotone (varianceClock_mono P Y n) hn
        (by simpa using t.2.1) (by simpa [varianceClock_self hVpos] using t.2.2)
      rw [varianceClockPath_on_subinterval P Y hk_lt ω ht₁ ht₂]
      set θ : ℝ := varianceClockRamp P Y n k t
      obtain ⟨hθ₀, hθ₁⟩ := varianceClockRamp_mem_Icc P Y n k t
      have hconv : partialSum (cleanIncrement P Y) k ω / √(totalVariance P Y n) +
          θ * ((√(totalVariance P Y n))⁻¹ * cleanIncrement P Y (k + 1) ω) =
          (1 - θ) * (partialSum (cleanIncrement P Y) k ω / √(totalVariance P Y n)) +
            θ * (partialSum (cleanIncrement P Y) (k + 1) ω / √(totalVariance P Y n)) := by
        rw [partialSum_succ, div_eq_inv_mul, div_eq_inv_mul]; ring
      have hSk : partialSum (cleanIncrement P Y) k ω / √(totalVariance P Y n) ≤
          maxPartialSum (cleanIncrement P Y) n ω / √(totalVariance P Y n) :=
        div_le_div_of_nonneg_right (partialSum_le_maxPartialSum hk_lt.le ω) (Real.sqrt_nonneg _)
      have hSk1 : partialSum (cleanIncrement P Y) (k + 1) ω / √(totalVariance P Y n) ≤
          maxPartialSum (cleanIncrement P Y) n ω / √(totalVariance P Y n) :=
        div_le_div_of_nonneg_right
          (partialSum_le_maxPartialSum (Nat.succ_le_of_lt hk_lt) ω) (Real.sqrt_nonneg _)
      rw [hconv]
      exact (add_le_add (mul_le_mul_of_nonneg_left hSk (sub_nonneg.2 hθ₁))
        (mul_le_mul_of_nonneg_left hSk1 hθ₀)).trans_eq (by ring)
    · rw [div_le_iff₀ (Real.sqrt_pos.2 hVpos), maxPartialSum_le_iff]
      intro k hk
      let u : unitInterval := ⟨varianceClock P Y n k,
        ⟨varianceClock_nonneg P Y n k, varianceClock_le_one P Y hk⟩⟩
      have hu := (varianceClockPath P Y n ω).apply_le_supVal u
      rwa [varianceClockPath_of_coe_eq P Y hk ω rfl,
        div_le_iff₀ (Real.sqrt_pos.2 hVpos)] at hu

/-- For centered $L^2(P)$ increments, `(varianceClockPath P Y n ·).supVal` agrees $P$-almost
everywhere with `maxPartialSum Y n · / √(totalVariance P Y n)`. -/
theorem supVal_varianceClockPath_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {n : ℕ} (hL2 : ∀ k ∈ Finset.Icc 1 n, MemLp (Y k) 2 P)
    (hmean : ∀ k ∈ Finset.Icc 1 n, ∫ ω, Y k ω ∂P = 0) :
    (fun ω ↦ (varianceClockPath P Y n ω).supVal) =ᵐ[P]
      fun ω ↦ maxPartialSum Y n ω / √(totalVariance P Y n) :=
  (maxPartialSum_cleanIncrement_ae_eq hL2 hmean).mono fun ω hω ↦ by
    change (varianceClockPath P Y n ω).supVal = maxPartialSum Y n ω / √(totalVariance P Y n)
    rw [supVal_varianceClockPath, hω]

/-! ### Zero-padded broken-line bridge and weak convergence to Wiener measure -/

private def padRowLen (n : ℕ) : ℕ := (n + 1) * (n + 1) + n

private noncomputable def padSlot {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n j : ℕ) : ℕ :=
  ⌊(((n + 1) * (n + 1) : ℕ) : ℝ) * varianceClock P Y n j⌋₊ + j

private lemma strictMono_padSlot {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n : ℕ) : StrictMono (padSlot P Y n) :=
  fun _ _ hj ↦ add_lt_add_of_le_of_lt
    (Nat.floor_mono (mul_le_mul_of_nonneg_left (varianceClock_mono P Y n hj.le)
      (Nat.cast_nonneg _))) hj

private lemma padSlot_lt_padRowLen {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) {n j : ℕ} (hj : j < n) : padSlot P Y n j < padRowLen n := by
  have hfl : ⌊(((n + 1) * (n + 1) : ℕ) : ℝ) * varianceClock P Y n j⌋₊ ≤ (n + 1) * (n + 1) :=
    Nat.floor_le_of_le <| mul_le_of_le_one_right (Nat.cast_nonneg _)
      (varianceClock_le_one P Y hj.le)
  dsimp [padSlot, padRowLen]; omega

private lemma abs_padSlot_div_sub_varianceClock_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : ℕ → Ω → ℝ) {n j : ℕ} (hj : j ≤ n) :
    |(padSlot P Y n j : ℝ) / (padRowLen n : ℝ) - varianceClock P Y n j| ≤
      1 / ((n : ℝ) + 1) := by
  set N : ℕ := (n + 1) * (n + 1)
  set t : ℝ := varianceClock P Y n j
  have ht₀ : 0 ≤ t := varianceClock_nonneg P Y n j
  have ht₁ : t ≤ 1 := varianceClock_le_one P Y hj
  have hN_cast : (N : ℝ) = ((n : ℝ) + 1) ^ 2 := by dsimp [N]; push_cast; ring
  have hM_cast : (padRowLen n : ℝ) = (N : ℝ) + (n : ℝ) := by dsimp [padRowLen, N]; push_cast; rfl
  have hM_ge : ((n : ℝ) + 1) ^ 2 ≤ (padRowLen n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hM_pos : 0 < (padRowLen n : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
  have hN_nn : 0 ≤ (N : ℝ) := by rw [hN_cast]; positivity
  have hfl_le : (⌊(N : ℝ) * t⌋₊ : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (mul_nonneg hN_nn ht₀)
  have hfl_gt : (N : ℝ) * t - 1 < (⌊(N : ℝ) * t⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((N : ℝ) * t)]
  have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hj
  have hslot_cast : (padSlot P Y n j : ℝ) = (⌊(N : ℝ) * t⌋₊ : ℝ) + (j : ℝ) := by
    dsimp [padSlot, N, t]; push_cast; rfl
  have hnum : |(padSlot P Y n j : ℝ) - (padRowLen n : ℝ) * t| ≤ (n : ℝ) + 1 := by
    rw [hslot_cast, hM_cast, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [mul_le_of_le_one_right (Nat.cast_nonneg n) ht₁, Nat.cast_nonneg (α := ℝ) j]
    · linarith [mul_nonneg (Nat.cast_nonneg n) ht₀]
  have hrew : (padSlot P Y n j : ℝ) / (padRowLen n : ℝ) - t =
      ((padSlot P Y n j : ℝ) - (padRowLen n : ℝ) * t) / (padRowLen n : ℝ) := by
    field_simp [hM_pos.ne']
  rw [hrew, abs_div, abs_of_pos hM_pos]
  calc
    |(padSlot P Y n j : ℝ) - (padRowLen n : ℝ) * t| / (padRowLen n : ℝ)
      ≤ ((n : ℝ) + 1) / (padRowLen n : ℝ) := div_le_div_of_nonneg_right hnum hM_pos.le
    _ ≤ ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hM_ge
    _ = 1 / ((n : ℝ) + 1) := by
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        rw [sq, div_mul_eq_div_div, div_self hn1]

private noncomputable def padArray {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (Y : (n : ℕ) → ℕ → Ω n → ℝ) (n i : ℕ) (ω : Ω n) : ℝ :=
  ∑ j ∈ Finset.range n,
    if padSlot (P n) (Y n) n j = i then
      (√(totalVariance (P n) (Y n) n))⁻¹ * cleanIncrement (P n) (Y n) (j + 1) ω
    else 0

private lemma padArray_apply_slot {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (Y : (n : ℕ) → ℕ → Ω n → ℝ) {n j : ℕ} (hj : j < n)
    (ω : Ω n) :
    padArray P Y n (padSlot (P n) (Y n) n j) ω =
      (√(totalVariance (P n) (Y n) n))⁻¹ * cleanIncrement (P n) (Y n) (j + 1) ω := by
  dsimp [padArray]
  rw [Finset.sum_eq_single j]
  · simp
  · intro m _ hmj
    exact ite_eq_right fun h ↦ hmj ((strictMono_padSlot (P n) (Y n) n).injective h)
  · intro hnot; exact False.elim (hnot (Finset.mem_range.2 hj))

private lemma padArray_eq_zero_of_forall_ne {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (Y : (n : ℕ) → ℕ → Ω n → ℝ) {n i : ℕ}
    (hi : ∀ j < n, padSlot (P n) (Y n) n j ≠ i) (ω : Ω n) : padArray P Y n i ω = 0 :=
  Finset.sum_eq_zero fun j hj ↦ ite_eq_right (hi j (Finset.mem_range.1 hj))

private lemma iIndepFun_zeroPad {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {ι κ : Type*} {g : ι → κ} (hg : Function.Injective g)
    {X : ι → Ω₀ → ℝ} {Z : κ → Ω₀ → ℝ} (hindep : iIndepFun X μ)
    (hZX : ∀ a, Z (g a) = X a) (hZ0 : ∀ b, (∀ a, g a ≠ b) → Z b = 0) : iIndepFun Z μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  by_cases h0 : ∃ b ∈ S, (∀ a, g a ≠ b) ∧ (0 : ℝ) ∉ sets b
  · rcases h0 with ⟨b₀, hb₀S, hb₀g, h0not⟩
    have hemp : Z b₀ ⁻¹' sets b₀ = ∅ := by rw [hZ0 b₀ hb₀g]; ext ω; simp [h0not]
    have hInter : (⋂ b ∈ S, Z b ⁻¹' sets b) = ∅ :=
      eq_empty_of_subset_empty fun ω hω ↦ by have := mem_iInter₂.1 hω b₀ hb₀S; rwa [hemp] at this
    rw [hInter, measure_empty, eq_comm]
    exact Finset.prod_eq_zero hb₀S (by simp [hemp])
  · push Not at h0
    let S' : Finset ι := S.preimage g hg.injOn
    have hInter : (⋂ b ∈ S, Z b ⁻¹' sets b) = ⋂ a ∈ S', X a ⁻¹' sets (g a) := by
      ext ω; simp only [mem_iInter, Finset.mem_preimage, mem_preimage, S']
      refine ⟨fun h a haS ↦ hZX a ▸ h (g a) haS, fun h b hbS ↦ ?_⟩
      by_cases hb : ∃ a, g a = b
      · rcases hb with ⟨a, rfl⟩; exact (hZX a).symm ▸ h a hbS
      · push Not at hb; rw [hZ0 b hb]; exact h0 b hbS hb
    have hProd : (∏ b ∈ S, μ (Z b ⁻¹' sets b)) = ∏ a ∈ S', μ (X a ⁻¹' sets (g a)) := by
      have hsub : S'.image g ⊆ S := by
        intro b hb; rcases Finset.mem_image.1 hb with ⟨a, ha, rfl⟩; exact Finset.mem_preimage.1 ha
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_image fun _ _ _ _ h ↦ hg h]
        exact Finset.prod_congr rfl fun a _ ↦ by rw [hZX a]
      · intro b hbS hnot
        have hb : ∀ a, g a ≠ b := fun a hga ↦
          hnot (Finset.mem_image.2 ⟨a, Finset.mem_preimage.2 (hga ▸ hbS), hga⟩)
        have huniv : Z b ⁻¹' sets b = univ := by
          rw [hZ0 b hb]; exact eq_univ_of_forall fun _ ↦ h0 b hbS hb
        rw [huniv, measure_univ]
    rw [hInter, hProd]
    exact iIndepFun_iff_measure_inter_preimage_eq_mul.1 hindep S' (sets := fun a ↦ sets (g a))
      fun a ha ↦ hsets (g a) (Finset.mem_preimage.1 ha)

private lemma filter_range_eq_range_card {p : ℕ → Prop} [DecidablePred p]
    (hdown : ∀ ⦃a b : ℕ⦄, a ≤ b → p b → p a) :
    ∀ n : ℕ, (Finset.range n).filter p = Finset.range ((Finset.range n).filter p).card
  | 0 => by simp
  | n + 1 => by
      by_cases hpn : p n
      · rw [Finset.filter_true_of_mem fun j hj ↦
          hdown (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hpn, Finset.card_range]
      · rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hpn]
        exact filter_range_eq_range_card hdown n

private lemma sum_range_padArray_apply {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (Y : (n : ℕ) → ℕ → Ω n → ℝ) (n K : ℕ) (ω : Ω n) :
    (∑ i ∈ Finset.range K, padArray P Y n i ω) =
      ∑ j ∈ (Finset.range n).filter (fun j ↦ padSlot (P n) (Y n) n j < K),
        (√(totalVariance (P n) (Y n) n))⁻¹ * cleanIncrement (P n) (Y n) (j + 1) ω := by
  dsimp [padArray]; rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjK : padSlot (P n) (Y n) n j < K
  · rw [ite_eq_left hjK, Finset.sum_eq_single (padSlot (P n) (Y n) n j)]
    · simp
    · intro i _ hne; exact ite_eq_right (Ne.symm hne)
    · intro hnot; exact False.elim (hnot (Finset.mem_range.2 hjK))
  · rw [ite_eq_right hjK]
    exact Finset.sum_eq_zero fun i hi ↦
      ite_eq_right fun (heq : padSlot (P n) (Y n) n j = i) ↦ hjK (heq.symm ▸ Finset.mem_range.1 hi)

private lemma sum_range_integral_sq_padArray {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {Y : (n : ℕ) → ℕ → Ω n → ℝ} {n : ℕ}
    (hL2 : ∀ k ∈ Finset.Icc 1 n, MemLp (Y n k) 2 (P n))
    (hmean : ∀ k ∈ Finset.Icc 1 n, ∫ ω, Y n k ω ∂P n = 0) (K : ℕ) :
    (∑ i ∈ Finset.range K, ∫ ω, (padArray P Y n i ω) ^ 2 ∂P n) =
      varianceClock (P n) (Y n) n
        ((Finset.range n).filter (fun j ↦ padSlot (P n) (Y n) n j < K)).card := by
  classical
  have hterm_slot {j : ℕ} (hj : j < n) :
      (∫ ω, ((√(totalVariance (P n) (Y n) n))⁻¹ *
          cleanIncrement (P n) (Y n) (j + 1) ω) ^ 2 ∂P n) =
        (totalVariance (P n) (Y n) n)⁻¹ * variance (Y n (j + 1)) (P n) := by
    have hj_mem : j + 1 ∈ Finset.Icc 1 n :=
      Finset.mem_Icc.2 ⟨Nat.le_add_left 1 j, Nat.succ_le_of_lt hj⟩
    by_cases hv0 : variance (Y n (j + 1)) (P n) = 0
    · simp [cleanIncrement, hv0]
    · simp only [cleanIncrement, hv0, ↓reduceIte, mul_pow, integral_const_mul, inv_pow,
        Real.sq_sqrt (totalVariance_nonneg (P n) (Y n) n)]
      rw [variance_of_integral_eq_zero (hL2 (j + 1) hj_mem).aemeasurable (hmean (j + 1) hj_mem)]
  let S := (Finset.range n).filter (fun j ↦ padSlot (P n) (Y n) n j < K)
  have hS_eq : S = Finset.range S.card :=
    filter_range_eq_range_card
      (fun a b hab (hb : padSlot (P n) (Y n) n b < K) ↦
        ((strictMono_padSlot (P n) (Y n) n).monotone hab).trans_lt hb) n
  have hsub : S.image (padSlot (P n) (Y n) n) ⊆ Finset.range K := fun i hi ↦ by
    rcases Finset.mem_image.1 hi with ⟨j, hj, rfl⟩
    exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ (strictMono_padSlot (P n) (Y n) n).injective h]
    have hsum : (∑ x ∈ S, ∫ ω, (padArray P Y n (padSlot (P n) (Y n) n x) ω) ^ 2 ∂P n) =
        ∑ x ∈ S, (totalVariance (P n) (Y n) n)⁻¹ * variance (Y n (x + 1)) (P n) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      simp_rw [padArray_apply_slot P Y hjn]; exact hterm_slot hjn
    rw [hsum, hS_eq, ← Finset.mul_sum,
      sum_range_fun_add_one (fun i ↦ variance (Y n i) (P n)), ← totalVariance_def,
      ← varianceClock_def]
  · intro i hiK hnot
    have hzero : ∀ ω, padArray P Y n i ω = 0 := fun ω ↦
      padArray_eq_zero_of_forall_ne P Y (fun j hjn hslot ↦ hnot <|
        Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hjn,
          hslot.symm ▸ Finset.mem_range.1 hiK⟩, hslot⟩) ω
    simp [hzero]

private lemma isLindebergArray_padArray
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {Y : (n : ℕ) → ℕ → Ω n → ℝ}
    (hL2 : ∀ n, ∀ k ∈ Finset.Icc 1 n, MemLp (Y n k) 2 (P n))
    (hmean : ∀ n, ∀ k ∈ Finset.Icc 1 n, ∫ ω, Y n k ω ∂P n = 0)
    (hV : ∀ n, 1 ≤ n → 0 < totalVariance (P n) (Y n) n)
    (hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ lindebergRatio (P n) (Y n) n ε) atTop (𝓝 0)) :
    IsLindebergArray (padArray P Y) padRowLen P := by
  classical
  rw [isLindebergArray_iff]
  refine ⟨fun n i _ ↦ memLp_finsetSum (Finset.range n) fun j hj ↦ ?_, fun ε hε ↦ ?_⟩
  · by_cases hslot : padSlot (P n) (Y n) n j = i
    · simp only [hslot, ↓reduceIte]
      exact (memLp_cleanIncrement (hL2 n (j + 1) (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 j,
        Nat.succ_le_of_lt (Finset.mem_range.1 hj)⟩))).const_mul _
    · simp [hslot]
  · refine (hlind ε hε).congr' ?_
    filter_upwards [Filter.Ici_mem_atTop 1] with n hn
    have hVn : 0 < totalVariance (P n) (Y n) n := hV n hn
    have hrt_pos : 0 < √(totalVariance (P n) (Y n) n) := Real.sqrt_pos.2 hVn
    have hsub : (Finset.range n).image (padSlot (P n) (Y n) n) ⊆ Finset.range (padRowLen n) :=
      fun i hi ↦ by
        rcases Finset.mem_image.1 hi with ⟨j, hj, rfl⟩
        exact Finset.mem_range.2 (padSlot_lt_padRowLen (P n) (Y n) (Finset.mem_range.1 hj))
    symm; rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ (strictMono_padSlot (P n) (Y n) n).injective h]
      have hterm : ∀ j ∈ Finset.range n,
          (∫ ω in {ω | ε < |padArray P Y n (padSlot (P n) (Y n) n j) ω|},
              (padArray P Y n (padSlot (P n) (Y n) n j) ω) ^ 2 ∂P n) =
            (totalVariance (P n) (Y n) n)⁻¹ *
              ∫ ω in {ω | ε * √(totalVariance (P n) (Y n) n) < |Y n (j + 1) ω|},
                (Y n (j + 1) ω) ^ 2 ∂P n := by
        intro j hj
        have hjn : j < n := Finset.mem_range.1 hj
        have hj_mem : j + 1 ∈ Finset.Icc 1 n :=
          Finset.mem_Icc.2 ⟨Nat.le_add_left 1 j, Nat.succ_le_of_lt hjn⟩
        have hae_clean := cleanIncrement_ae_eq (hL2 n (j + 1) hj_mem) (hmean n (j + 1) hj_mem)
        have hmeas_clean : NullMeasurableSet
            {ω | ε < |(√(totalVariance (P n) (Y n) n))⁻¹ *
              cleanIncrement (P n) (Y n) (j + 1) ω|} (P n) :=
          (continuous_abs.measurable.comp_aemeasurable
            ((aemeasurable_cleanIncrement (hL2 n (j + 1) hj_mem).aemeasurable).const_mul
              _)).nullMeasurable measurableSet_Ioi
        have hmeas_Y : NullMeasurableSet
            {ω | ε * √(totalVariance (P n) (Y n) n) < |Y n (j + 1) ω|} (P n) :=
          (continuous_abs.measurable.comp_aemeasurable
            (hL2 n (j + 1) hj_mem).aemeasurable).nullMeasurable measurableSet_Ioi
        simp_rw [padArray_apply_slot P Y hjn]
        rw [← integral_indicator₀ hmeas_clean, ← integral_const_mul, ← integral_indicator₀ hmeas_Y]
        refine integral_congr_ae (hae_clean.mono fun ω hω ↦ ?_)
        have hiff : ε < |(√(totalVariance (P n) (Y n) n))⁻¹ * Y n (j + 1) ω| ↔
            ε * √(totalVariance (P n) (Y n) n) < |Y n (j + 1) ω| := by
          rw [abs_mul, abs_of_pos (inv_pos.2 hrt_pos), inv_mul_eq_div, lt_div_iff₀ hrt_pos]
        by_cases hgt : ε * √(totalVariance (P n) (Y n) n) < |Y n (j + 1) ω|
        · have hmem_clean : ω ∈ {ω' | ε < |(√(totalVariance (P n) (Y n) n))⁻¹ *
              cleanIncrement (P n) (Y n) (j + 1) ω'|} := by
            change ε < |(√(totalVariance (P n) (Y n) n))⁻¹ *
              cleanIncrement (P n) (Y n) (j + 1) ω|
            rw [hω]; exact hiff.2 hgt
          rw [indicator_of_mem hmem_clean, indicator_of_mem hgt, hω, mul_pow, inv_pow,
            Real.sq_sqrt hVn.le]
        · have hnot_clean : ω ∉ {ω' | ε < |(√(totalVariance (P n) (Y n) n))⁻¹ *
              cleanIncrement (P n) (Y n) (j + 1) ω'|} := by
            change ¬ ε < |(√(totalVariance (P n) (Y n) n))⁻¹ *
              cleanIncrement (P n) (Y n) (j + 1) ω|
            rw [hω]; exact mt hiff.1 hgt
          rw [indicator_of_notMem hnot_clean, indicator_of_notMem hgt]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sum_range_fun_add_one (fun k ↦
          ∫ ω in {ω | ε * √(totalVariance (P n) (Y n) n) < |Y n k ω|}, (Y n k ω) ^ 2 ∂P n),
        ← lindebergRatio_def]
    · intro i _ hnot
      have hzero : ∀ ω, padArray P Y n i ω = 0 := fun ω ↦
        padArray_eq_zero_of_forall_ne P Y (fun j hjn hslot ↦ hnot <|
          Finset.mem_image.2 ⟨j, Finset.mem_range.2 hjn, hslot⟩) ω
      have hemp : {ω : Ω n | ε < |padArray P Y n i ω|} = ∅ := by ext ω; simp [hzero ω, hε.not_gt]
      simp [hemp]

private lemma iIndepFun_padArray_row
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Y : (n : ℕ) → ℕ → Ω n → ℝ}
    (hindep : ∀ n, iIndepFun (fun k : Finset.Icc 1 n ↦ Y n k) (P n)) (n : ℕ) :
    iIndepFun (fun i : Fin (padRowLen n) ↦ padArray P Y n i) (P n) := by
  let g : Finset.Icc 1 n → Fin (padRowLen n) := fun k ↦
    ⟨padSlot (P n) (Y n) n (k.1 - 1),
      padSlot_lt_padRowLen (P n) (Y n) (by have := Finset.mem_Icc.1 k.2; omega)⟩
  have hg : Function.Injective g := fun k₁ k₂ h ↦ by
    have hsub := (strictMono_padSlot (P n) (Y n) n).injective (Fin.mk.inj h)
    have hk₁ := (Finset.mem_Icc.1 k₁.2).1; have hk₂ := (Finset.mem_Icc.1 k₂.2).1
    exact Subtype.ext (by omega)
  let X : Finset.Icc 1 n → Ω n → ℝ := fun k ω ↦
    (if variance (Y n k.1) (P n) = 0 then (0 : ℝ) else (√(totalVariance (P n) (Y n) n))⁻¹) *
      Y n k.1 ω
  have hX_indep : iIndepFun X (P n) :=
    (hindep n).comp (fun k y ↦ (if variance (Y n k.1) (P n) = 0 then 0
      else (√(totalVariance (P n) (Y n) n))⁻¹) * y) fun _ ↦ measurable_const_mul _
  refine iIndepFun_zeroPad hg hX_indep (fun k ↦ ?_) (fun i hi ↦ ?_)
  · ext ω
    have hk1 := (Finset.mem_Icc.1 k.2).1; have hk2 := (Finset.mem_Icc.1 k.2).2
    have hjn : k.1 - 1 < n := by omega
    have hj1 : k.1 - 1 + 1 = k.1 := by omega
    change padArray P Y n (padSlot (P n) (Y n) n (k.1 - 1)) ω = X k ω
    rw [padArray_apply_slot P Y hjn, hj1]; dsimp [X, cleanIncrement]; split_ifs <;> ring
  · ext ω
    exact padArray_eq_zero_of_forall_ne P Y (fun j hjn hslot ↦ by
      let k : Finset.Icc 1 n := ⟨j + 1, Finset.mem_Icc.2 ⟨Nat.le_add_left 1 j,
        Nat.succ_le_of_lt hjn⟩⟩
      exact hi k (Fin.ext (by dsimp [g, k]; exact hslot))) ω

private lemma tendsto_sum_floor_integral_sq_padArray
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Y : (n : ℕ) → ℕ → Ω n → ℝ}
    (hL2 : ∀ n, ∀ k ∈ Finset.Icc 1 n, MemLp (Y n k) 2 (P n))
    (hmean : ∀ n, ∀ k ∈ Finset.Icc 1 n, ∫ ω, Y n k ω ∂P n = 0)
    (hV : ∀ n, 1 ≤ n → 0 < totalVariance (P n) (Y n) n)
    (hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ lindebergRatio (P n) (Y n) n ε) atTop (𝓝 0))
    (t : unitInterval) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range ⌊(padRowLen n : ℝ) * (t : ℝ)⌋₊,
      ∫ ω, (padArray P Y n i ω) ^ 2 ∂P n) atTop (𝓝 (((1 : ℝ≥0) : ℝ) * (t : ℝ))) := by
  classical
  rw [NNReal.coe_one, one_mul]
  let maxGap : ℕ → ℝ := fun n ↦ (Finset.Icc 1 n).fold max (0 : ℝ)
    (fun k ↦ variance (Y n k) (P n) / totalVariance (P n) (Y n) n)
  have hmax_zero := tendsto_max_variance_div_totalVariance_zero hL2 hmean hV hlind
  have hinv_zero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlo : Tendsto (fun n : ℕ ↦ (t : ℝ) - 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (t : ℝ)) := by
    simpa using tendsto_const_nhds.sub (hinv_zero.const_mul 2)
  have hhi : Tendsto (fun n : ℕ ↦ (t : ℝ) + 1 / ((n : ℝ) + 1) + maxGap n) atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds.add hinv_zero).add hmax_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.Ici_mem_atTop 1] with n hn
    rw [sum_range_integral_sq_padArray (hL2 n) (hmean n)]
    set K := ⌊(padRowLen n : ℝ) * (t : ℝ)⌋₊
    set S := (Finset.range n).filter (fun j ↦ padSlot (P n) (Y n) n j < K)
    set J := S.card
    have hS_eq : S = Finset.range J := filter_range_eq_range_card
      (fun a b hab (hb : padSlot (P n) (Y n) n b < K) ↦
        ((strictMono_padSlot (P n) (Y n) n).monotone hab).trans_lt hb) n
    have hJn : J ≤ n := by simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.range n))
    rcases eq_or_lt_of_le hJn with hJ_eq | hJ_lt
    · rw [hJ_eq, varianceClock_self (hV n hn)]
      linarith [t.2.2, show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
    · have hJ_not : ¬ padSlot (P n) (Y n) n J < K := fun hJK ↦ by
        have hmem : J ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hJ_lt, hJK⟩
        rw [hS_eq] at hmem; exact (Finset.mem_range.1 hmem).ne rfl
      have hK_le : (K : ℝ) ≤ (padSlot (P n) (Y n) n J : ℝ) := Nat.cast_le.2 (not_lt.1 hJ_not)
      have hM_ge : (n : ℝ) + 1 ≤ (padRowLen n : ℝ) := by
        dsimp [padRowLen]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hM_pos : 0 < (padRowLen n : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
      have hK_gt : (padRowLen n : ℝ) * (t : ℝ) - 1 ≤ (K : ℝ) := by
        linarith [Nat.lt_floor_add_one ((padRowLen n : ℝ) * (t : ℝ))]
      have h1 : (t : ℝ) - 1 / (padRowLen n : ℝ) ≤
          (padSlot (P n) (Y n) n J : ℝ) / (padRowLen n : ℝ) := by
        rw [le_div_iff₀ hM_pos, sub_mul, div_mul_cancel₀ _ hM_pos.ne']; linarith
      have h2 : 1 / (padRowLen n : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hM_ge
      linarith [(abs_le.1 (abs_padSlot_div_sub_varianceClock_le (P n) (Y n) hJ_lt.le)).2]
  · filter_upwards [Filter.Ici_mem_atTop 1] with n hn
    rw [sum_range_integral_sq_padArray (hL2 n) (hmean n)]
    set K := ⌊(padRowLen n : ℝ) * (t : ℝ)⌋₊
    set S := (Finset.range n).filter (fun j ↦ padSlot (P n) (Y n) n j < K)
    set J := S.card
    have hS_eq : S = Finset.range J := filter_range_eq_range_card
      (fun a b hab (hb : padSlot (P n) (Y n) n b < K) ↦
        ((strictMono_padSlot (P n) (Y n) n).monotone hab).trans_lt hb) n
    have hJn : J ≤ n := by simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.range n))
    have hmax_nn : 0 ≤ maxGap n := fold_max_zero_nonneg' _ _
    rcases Nat.eq_zero_or_pos J with hJ0 | hJ_pos
    · rw [hJ0, varianceClock_zero]
      linarith [t.2.1, show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
    · have hmem : J - 1 ∈ S := by
        rw [hS_eq]; exact Finset.mem_range.2 (Nat.sub_lt hJ_pos Nat.zero_lt_one)
      have hslot_lt : padSlot (P n) (Y n) n (J - 1) < K := (Finset.mem_filter.1 hmem).2
      have hM_ge : (n : ℝ) + 1 ≤ (padRowLen n : ℝ) := by
        dsimp [padRowLen]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hM_pos : 0 < (padRowLen n : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
      have hK_le : (K : ℝ) ≤ (padRowLen n : ℝ) * (t : ℝ) :=
        Nat.floor_le (mul_nonneg hM_pos.le t.2.1)
      have hslot_le_t : (padSlot (P n) (Y n) n (J - 1) : ℝ) / (padRowLen n : ℝ) ≤ (t : ℝ) :=
        (div_le_iff₀ hM_pos).2 <| by
          have : (padSlot (P n) (Y n) n (J - 1) : ℝ) ≤ (K : ℝ) := Nat.cast_le.2 hslot_lt.le
          linarith
      have hJ1_le_n : J - 1 ≤ n := (Nat.sub_le J 1).trans hJn
      have hstep_eq : varianceClock (P n) (Y n) n J - varianceClock (P n) (Y n) n (J - 1) =
          variance (Y n J) (P n) / totalVariance (P n) (Y n) n := by
        have hJ_succ : J - 1 + 1 = J := Nat.sub_add_cancel hJ_pos
        simpa [hJ_succ] using varianceClock_succ_sub (P n) (Y n) n (J - 1)
      have hstep_le : variance (Y n J) (P n) / totalVariance (P n) (Y n) n ≤ maxGap n :=
        le_fold_max_zero' (fun k ↦ variance (Y n k) (P n) / totalVariance (P n) (Y n) n)
          (Finset.mem_Icc.2 ⟨hJ_pos, hJn⟩)
      linarith [(abs_le.1 (abs_padSlot_div_sub_varianceClock_le (P n) (Y n) hJ1_le_n)).1]

private lemma norm_varianceClockPath_sub_brokenLine_padArray_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : (n : ℕ) → Measure (Ω n))
    (Y : (n : ℕ) → ℕ → Ω n → ℝ) {n : ℕ} (hV : 0 < totalVariance (P n) (Y n) n) (ω : Ω n) :
    ‖varianceClockPath (P n) (Y n) n ω - brokenLine (padRowLen n) (fun i ↦ padArray P Y n i ω)‖ ≤
      (Finset.range n).fold max (0 : ℝ)
        (fun j ↦ |(√(totalVariance (P n) (Y n) n))⁻¹ * cleanIncrement (P n) (Y n) (j + 1) ω|) +
      (brokenLine (padRowLen n) (fun i ↦ padArray P Y n i ω)).modulusOfContinuity
        ((Finset.Icc 1 n).fold max (0 : ℝ)
          (fun k ↦ variance (Y n k) (P n) / totalVariance (P n) (Y n) n) +
          1 / ((n : ℝ) + 1)) := by
  have hn : 1 ≤ n :=
    (eq_or_ne n 0).elim (fun h0 ↦ by simp [h0] at hV) Nat.one_le_iff_ne_zero.2
  set Mstep : ℝ := (Finset.range n).fold max (0 : ℝ)
    (fun j ↦ |(√(totalVariance (P n) (Y n) n))⁻¹ * cleanIncrement (P n) (Y n) (j + 1) ω|)
  set δn : ℝ := (Finset.Icc 1 n).fold max (0 : ℝ)
    (fun k ↦ variance (Y n k) (P n) / totalVariance (P n) (Y n) n) + 1 / ((n : ℝ) + 1)
  set γ_bl := brokenLine (padRowLen n) (fun i ↦ padArray P Y n i ω)
  have hδn_nn : 0 ≤ δn := add_nonneg (fold_max_zero_nonneg' _ _) (by positivity)
  refine (ContinuousMap.norm_le _ (add_nonneg (fold_max_zero_nonneg' _ _)
    (γ_bl.modulusOfContinuity_nonneg δn))).2 fun t ↦ ?_
  obtain ⟨k, hk_lt, ht₁, ht₂⟩ := exists_subinterval_of_monotone
    (varianceClock_mono (P n) (Y n) n) hn (by simpa using t.2.1)
    (by simpa [varianceClock_self hV] using t.2.2)
  have hvc_eq := varianceClockPath_on_subinterval (P n) (Y n) hk_lt ω ht₁ ht₂
  have hM_ge1 : 1 ≤ padRowLen n := by dsimp [padRowLen]; omega
  have hM_pos : 0 < (padRowLen n : ℝ) := Nat.cast_pos.2 hM_ge1
  have hu_mem : (padSlot (P n) (Y n) n k : ℝ) / (padRowLen n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le,
      div_le_one_of_le₀ (Nat.cast_le.2 (padSlot_lt_padRowLen (P n) (Y n) hk_lt).le) hM_pos.le⟩
  let u : unitInterval := ⟨(padSlot (P n) (Y n) n k : ℝ) / (padRowLen n : ℝ), hu_mem⟩
  have hbl_u : γ_bl u = partialSum (cleanIncrement (P n) (Y n)) k ω /
      √(totalVariance (P n) (Y n) n) := by
    dsimp [γ_bl, u]; rw [brokenLine_node hM_ge1 _ hu_mem, sum_range_padArray_apply]
    have hfilt : (Finset.range n).filter
        (fun j ↦ padSlot (P n) (Y n) n j < padSlot (P n) (Y n) n k) = Finset.range k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range,
        (strictMono_padSlot (P n) (Y n) n).lt_iff_lt]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hk_lt, h⟩⟩
    rw [hfilt, sum_range_scaledClean_eq]
  have hdist_ut : dist u t ≤ δn := by
    rw [dist_comm, Subtype.dist_eq, Real.dist_eq]
    have htk : |(t : ℝ) - varianceClock (P n) (Y n) n k| ≤ (Finset.Icc 1 n).fold max (0 : ℝ)
        (fun j ↦ variance (Y n j) (P n) / totalVariance (P n) (Y n) n) := by
      rw [abs_of_nonneg (sub_nonneg.2 ht₁)]
      exact ((sub_le_sub_right ht₂ _).trans_eq (varianceClock_succ_sub (P n) (Y n) n k)).trans <|
        le_fold_max_zero' (fun j ↦ variance (Y n j) (P n) / totalVariance (P n) (Y n) n)
          (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 k, Nat.succ_le_of_lt hk_lt⟩)
    have hku := abs_padSlot_div_sub_varianceClock_le (P n) (Y n) hk_lt.le
    rw [abs_sub_comm] at hku
    have htri := abs_sub_le (t : ℝ) (varianceClock (P n) (Y n) n k) (u : ℝ)
    dsimp [u, δn] at htri ⊢; linarith
  have hmod : |γ_bl u - γ_bl t| ≤ γ_bl.modulusOfContinuity δn := by
    simpa only [Real.dist_eq] using γ_bl.dist_le_modulusOfContinuity hδn_nn hdist_ut
  obtain ⟨hθ₀, hθ₁⟩ := varianceClockRamp_mem_Icc (P n) (Y n) n k t
  have hstep_le : |varianceClockRamp (P n) (Y n) n k t *
      ((√(totalVariance (P n) (Y n) n))⁻¹ * cleanIncrement (P n) (Y n) (k + 1) ω)| ≤ Mstep := by
    rw [abs_mul, abs_of_nonneg hθ₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hθ₁).trans <| le_fold_max_zero'
      (fun j ↦ |(√(totalVariance (P n) (Y n) n))⁻¹ * cleanIncrement (P n) (Y n) (j + 1) ω|)
      (Finset.mem_range.2 hk_lt)
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs, hvc_eq, ← hbl_u]
  exact ((congrArg abs (by ring)).trans_le (abs_add_le _ _)).trans (add_le_add hstep_le hmod)

/-- Functional Lindeberg convergence on the accumulated-variance clock: under row-wise
independence, centered $L^2$ increments, positive accumulated variance for $n \ge 1$, and the
Lindeberg condition $L_n(\varepsilon) \to 0$, the laws of `varianceClockPath` converge weakly in
`ProbabilityMeasure C(unitInterval, ℝ)` to `ProbabilityTheory.stdWienerMeasure`. -/
theorem tendsto_varianceClockPath_stdWienerMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Y : (n : ℕ) → ℕ → Ω n → ℝ}
    (hindep : ∀ n, ProbabilityTheory.iIndepFun (fun k : Finset.Icc 1 n ↦ Y n k) (P n))
    (hL2 : ∀ n, ∀ k ∈ Finset.Icc 1 n, MemLp (Y n k) 2 (P n))
    (hmean : ∀ n, ∀ k ∈ Finset.Icc 1 n, ∫ ω, Y n k ω ∂P n = 0)
    (hV : ∀ n, 1 ≤ n → 0 < totalVariance (P n) (Y n) n)
    (hlind : ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto (fun n ↦ lindebergRatio (P n) (Y n) n ε) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (β := ProbabilityMeasure C(unitInterval, ℝ))
      (fun n ↦ ((P n).map (varianceClockPath (P n) (Y n) n)).toProbabilityMeasure)
      Filter.atTop (𝓝 ProbabilityTheory.stdWienerMeasure) := by
  have hk_top : Tendsto padRowLen atTop atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ by dsimp [padRowLen]; omega) tendsto_id
  have hindep_pad := iIndepFun_padArray_row hindep
  have hmean_pad : ∀ n, ∀ i < padRowLen n, ∫ ω, padArray P Y n i ω ∂P n = 0 := by
    intro n i _; dsimp [padArray]; rw [integral_finsetSum (Finset.range n)]
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      split_ifs with hslot
      · rw [integral_const_mul]; dsimp [cleanIncrement]; split_ifs with hv0
        · simp
        · rw [hmean n (j + 1) (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 j,
            Nat.succ_le_of_lt (Finset.mem_range.1 hj)⟩), mul_zero]
      · simp
    · intro j hj; split_ifs
      · exact ((memLp_cleanIncrement (hL2 n (j + 1) (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 j,
          Nat.succ_le_of_lt (Finset.mem_range.1 hj)⟩))).integrable one_le_two).const_mul _
      · exact integrable_zero _ _ _
  have hlind_pad := isLindebergArray_padArray hL2 hmean hV hlind
  have hvar_pad := tendsto_sum_floor_integral_sq_padArray hL2 hmean hV hlind
  let W_bl : (n : ℕ) → Ω n → C(unitInterval, ℝ) :=
    fun n ω ↦ brokenLine (padRowLen n) (fun i ↦ padArray P Y n i ω)
  let R : (n : ℕ) → Ω n → C(unitInterval, ℝ) :=
    fun n ω ↦ varianceClockPath (P n) (Y n) n ω - W_bl n ω
  have hW_meas : ∀ n, AEMeasurable (W_bl n) (P n) :=
    fun n ↦ aemeasurable_brokenLine_of_lt fun _ hi ↦ (hlind_pad.memLp n hi).aemeasurable
  have hvc_meas : ∀ n, AEMeasurable (varianceClockPath (P n) (Y n) n) (P n) :=
    fun n ↦ aemeasurable_varianceClockPath fun k hk ↦ (hL2 n k hk).aemeasurable
  have hR_meas : ∀ n, AEMeasurable (R n) (P n) := fun n ↦ (hvc_meas n).sub (hW_meas n)
  have hW_lim : Tendsto (fun n ↦ ((P n).map (W_bl n)).toProbabilityMeasure) atTop
      (𝓝 stdWienerMeasure) :=
    (tendsto_brokenLine_wienerMeasure_of_isLindebergArray
      hk_top hindep_pad hmean_pad hlind_pad hvar_pad).congr fun _ ↦ rfl
  have hR_prob : ∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤ ‖R n ω‖}) atTop (𝓝 0) := by
    intro ε hε; rw [ENNReal.tendsto_atTop_zero]; intro α hα
    obtain ⟨δ, hδ_pos, hmod_all⟩ :=
      forall_modulusOfContinuity_brokenLine_le_of_isLindebergArray hk_top hindep_pad hmean_pad
        hlind_pad hvar_pad (half_pos hε) ((ENNReal.half_pos hα.ne').ne')
    let δn : ℕ → ℝ := fun n ↦ (Finset.Icc 1 n).fold max (0 : ℝ)
      (fun k ↦ variance (Y n k) (P n) / totalVariance (P n) (Y n) n) + 1 / ((n : ℝ) + 1)
    have hδn_zero : Tendsto δn atTop (𝓝 0) := by
      simpa [δn] using (tendsto_max_variance_div_totalVariance_zero hL2 hmean hV hlind).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    have htail_zero : Tendsto (fun n ↦ ENNReal.ofReal
        ((ε / 3)⁻¹ ^ 2 * ∑ i ∈ Finset.range (padRowLen n),
          ∫ ω in {ω | ε / 3 < |padArray P Y n i ω|}, (padArray P Y n i ω) ^ 2 ∂P n))
        atTop (𝓝 0) := by
      have hreal : Tendsto (fun n ↦ (ε / 3)⁻¹ ^ 2 * ∑ i ∈ Finset.range (padRowLen n),
          ∫ ω in {ω | ε / 3 < |padArray P Y n i ω|}, (padArray P Y n i ω) ^ 2 ∂P n)
          atTop (𝓝 0) := by
        simpa using (hlind_pad.tendsto_sum_setIntegral (by positivity : 0 < ε / 3)).const_mul
          ((ε / 3)⁻¹ ^ 2)
      simpa using ENNReal.tendsto_ofReal hreal
    have hev_comb : ∀ᶠ n in atTop, 1 ≤ n ∧ δn n < δ ∧
        ENNReal.ofReal ((ε / 3)⁻¹ ^ 2 * ∑ i ∈ Finset.range (padRowLen n),
          ∫ ω in {ω | ε / 3 < |padArray P Y n i ω|}, (padArray P Y n i ω) ^ 2 ∂P n) < α / 2 := by
      filter_upwards [Filter.Ici_mem_atTop 1, hδn_zero.eventually (gt_mem_nhds hδ_pos),
        htail_zero.eventually (gt_mem_nhds (ENNReal.half_pos hα.ne'))] with n hn1 h1 h2
      exact ⟨hn1, h1, h2⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev_comb
    refine ⟨N₀, fun n hn ↦ ?_⟩
    obtain ⟨hn1, hδn_lt, htail_lt⟩ := hN₀ n hn
    let Mstep : Ω n → ℝ := fun ω ↦ (Finset.range n).fold max (0 : ℝ)
      (fun j ↦ |(√(totalVariance (P n) (Y n) n))⁻¹ * cleanIncrement (P n) (Y n) (j + 1) ω|)
    have hsub : {ω : Ω n | ε ≤ ‖R n ω‖} ⊆
        {ω : Ω n | ε / 3 < Mstep ω} ∪ {ω : Ω n | ε / 2 ≤ (W_bl n ω).modulusOfContinuity δ} := by
      intro ω (hω : ε ≤ ‖R n ω‖)
      have hle := hω.trans (norm_varianceClockPath_sub_brokenLine_padArray_le P Y (hV n hn1) ω)
      have hmod_mono := (W_bl n ω).modulusOfContinuity_mono hδn_lt.le
      by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hnot; linarith
    have hstep_meas : (P n) {ω | ε / 3 < Mstep ω} ≤ α / 2 := by
      have hsub_step : {ω : Ω n | ε / 3 < Mstep ω} ⊆
          ⋃ i : Fin (padRowLen n), {ω | ε / 3 < |padArray P Y n i ω|} := by
        intro ω (hω : ε / 3 < Mstep ω); by_contra hnot
        simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hnot
        refine not_le_of_gt hω (fold_max_zero_le' (Finset.range n) (by positivity) fun j hj ↦ ?_)
        have hjn : j < n := Finset.mem_range.1 hj
        let idx : Fin (padRowLen n) :=
          ⟨padSlot (P n) (Y n) n j, padSlot_lt_padRowLen (P n) (Y n) hjn⟩
        simpa [idx, padArray_apply_slot P Y hjn] using hnot idx
      have hterm_markov : ∀ i : Fin (padRowLen n),
          (P n) {ω | ε / 3 < |padArray P Y n i ω|} ≤ ENNReal.ofReal ((ε / 3)⁻¹ ^ 2 *
            ∫ ω in {ω | ε / 3 < |padArray P Y n i ω|}, (padArray P Y n i ω) ^ 2 ∂P n) := by
        intro i
        let A : Set (Ω n) := {ω | ε / 3 < |padArray P Y n i ω|}
        have hA_null : NullMeasurableSet A (P n) :=
          (continuous_abs.measurable.comp_aemeasurable
            (hlind_pad.memLp n i.2).aemeasurable).nullMeasurable measurableSet_Ioi
        rw [← MeasureTheory.ofReal_measureReal]; refine ENNReal.ofReal_le_ofReal ?_
        have hle_int : (ε / 3) ^ 2 * (P n).real A ≤ ∫ ω in A, (padArray P Y n i ω) ^ 2 ∂P n := by
          rw [show (ε / 3) ^ 2 * (P n).real A = ∫ _ in A, (ε / 3) ^ 2 ∂P n by
            rw [setIntegral_const, smul_eq_mul, mul_comm]]
          refine integral_mono_ae (integrable_const _)
            (hlind_pad.integrable_sq n i.2).integrableOn ?_
          filter_upwards [ae_restrict_mem₀ hA_null] with ω (hω : ε / 3 < |padArray P Y n i ω|)
          exact (pow_le_pow_left₀ (by positivity) hω.le 2).trans_eq (sq_abs _)
        rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀' (by positivity)]; exact hle_int
      exact (((measure_mono hsub_step).trans (measure_iUnion_fintype_le (P n) _)).trans
        (Finset.sum_le_sum fun i _ ↦ hterm_markov i)).trans <| by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _)
          (integral_nonneg fun _ ↦ sq_nonneg _),
          Fin.sum_univ_eq_sum_range (fun k ↦ (ε / 3)⁻¹ ^ 2 *
            ∫ ω in {ω | ε / 3 < |padArray P Y n k ω|}, (padArray P Y n k ω) ^ 2 ∂P n),
          ← Finset.mul_sum]
        exact htail_lt.le
    have hmod_meas : (P n) {ω | ε / 2 ≤ (W_bl n ω).modulusOfContinuity δ} ≤ α / 2 := by
      have hmap := hmod_all n
      rwa [Measure.map_apply_of_aemeasurable (hW_meas n)
        (measurableSet_le measurable_const (ContinuousMap.measurable_modulusOfContinuity δ))]
        at hmap
    exact (((measure_mono hsub).trans (measure_union_le _ _)).trans
      (add_le_add hstep_meas hmod_meas)).trans_eq (ENNReal.add_halves α)
  refine (ProbabilityMeasure.tendsto_add_of_tendsto_measure_norm_ge
    hW_meas hW_lim hR_meas hR_prob).congr fun n ↦ ?_
  rw [show (fun ω ↦ W_bl n ω + R n ω) = varianceClockPath (P n) (Y n) n by ext ω t; simp [W_bl, R]]

/-! ### Folded normal law of the Wiener running maximum and discrete survival limits -/

/-- Pushing `ProbabilityTheory.stdWienerMeasure` forward along `ContinuousMap.supVal` yields the
standard half-normal law `TauCeti.Probability.foldedNormalMeasure 0 1`. -/
theorem map_supVal_stdWienerMeasure :
    (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).map ContinuousMap.supVal =
      TauCeti.Probability.foldedNormalMeasure 0 1 := by
  have hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hcont := continuous_gluedWienerProcess
  have hlaw_rest := hasLaw_unitIntervalRestrict_stdWienerMeasure
    isPreBrownianReal_gluedWienerProcess hcont
  have hlaw_max := hfilt.hasLaw_processRunningMax_foldedNormalMeasure hcont gluedWienerProcess_zero
    (zero_lt_one : (0 : ℝ≥0) < 1)
  have hsup_eq : ContinuousMap.supVal ∘ unitIntervalRestrict gluedWienerProcess hcont =
      processRunningMax gluedWienerProcess 1 := by
    ext ω
    change (unitIntervalRestrict gluedWienerProcess hcont ω).supVal =
      processRunningMax gluedWienerProcess 1 ω
    refine le_antisymm ((ContinuousMap.supVal_le_iff _ _).2 fun t ↦ ?_)
      ((processRunningMax_le_iff (hcont ω) 1 _).2 fun t ht ↦ ?_)
    · rw [unitIntervalRestrict_apply]
      exact le_processRunningMax_of_mem_Icc (hcont ω) ⟨zero_le, by exact_mod_cast t.2.2⟩
    · let u : unitInterval := ⟨(t : ℝ), ⟨t.2, NNReal.coe_le_coe.2 ht.2⟩⟩
      have hu := (unitIntervalRestrict gluedWienerProcess hcont ω).apply_le_supVal u
      have ht_eq : (⟨u.1, u.2.1⟩ : ℝ≥0) = t := by ext; rfl
      simpa only [unitIntervalRestrict_apply, ht_eq] using hu
  rw [← hlaw_rest.map_eq,
    AEMeasurable.map_map_of_aemeasurable ContinuousMap.continuous_supVal.measurable.aemeasurable
      hlaw_rest.aemeasurable, hsup_eq, hlaw_max.map_eq]
  simp

/-- Discrete survival-probability limit under the Lindeberg condition: for a triangular array of
row-wise independent centered square-integrable increments with positive accumulated variance
$V_n > 0$ ($n \ge 1$) and $L_n(\varepsilon) \to 0$ for all $\varepsilon > 0$, if $a_n \ge 0$
($n \ge 1$) and $a_n / \sqrt{V_n} \to b \ge 0$, then
$Q_n(a_n) = P_n(M_n \le a_n) \to 2\Phi(b) - 1$. -/
theorem tendsto_discreteSurvivalProb_of_lindeberg
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Y : (n : ℕ) → ℕ → Ω n → ℝ}
    (hindep : ∀ n, ProbabilityTheory.iIndepFun (fun k : Finset.Icc 1 n ↦ Y n k) (P n))
    (hL2 : ∀ n, ∀ k ∈ Finset.Icc 1 n, MemLp (Y n k) 2 (P n))
    (hmean : ∀ n, ∀ k ∈ Finset.Icc 1 n, ∫ ω, Y n k ω ∂P n = 0)
    (hV : ∀ n, 1 ≤ n → 0 < totalVariance (P n) (Y n) n)
    (hlind : ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto (fun n ↦ lindebergRatio (P n) (Y n) n ε) Filter.atTop (𝓝 0))
    {a : ℕ → ℝ} {b : ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n) (hb : 0 ≤ b)
    (hab : Filter.Tendsto (fun n ↦ a n / √(totalVariance (P n) (Y n) n)) Filter.atTop (𝓝 b)) :
    Filter.Tendsto (fun n ↦ discreteSurvivalProb (P n) (Y n) n (a n)) Filter.atTop
      (𝓝 (2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) b - 1)) := by
  let hprob_fn : IsProbabilityMeasure (TauCeti.Probability.foldedNormalMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_foldedNormalMeasure 0 one_pos
  let μ_lim : ProbabilityMeasure ℝ := ⟨TauCeti.Probability.foldedNormalMeasure 0 1, hprob_fn⟩
  have hnull_lim : NullSingletonClass (μ_lim : Measure ℝ) :=
    TauCeti.Probability.nullSingletonClass_foldedNormalMeasure 0 1
  let S : (n : ℕ) → Ω n → ℝ := fun n ω ↦ (varianceClockPath (P n) (Y n) n ω).supVal
  have hvc_meas : ∀ n, AEMeasurable (varianceClockPath (P n) (Y n) n) (P n) :=
    fun n ↦ aemeasurable_varianceClockPath fun k hk ↦ (hL2 n k hk).aemeasurable
  have hS_meas : ∀ n, AEMeasurable (S n) (P n) :=
    fun n ↦ ContinuousMap.continuous_supVal.measurable.comp_aemeasurable (hvc_meas n)
  have hsup_lim := tendsto_supVal_of_tendsto_wienerMeasure hvc_meas
    (tendsto_varianceClockPath_stdWienerMeasure hindep hL2 hmean hV hlind)
  rw [show stdWienerMeasure.map ContinuousMap.supVal = μ_lim from
    ProbabilityMeasure.toMeasure_injective map_supVal_stdWienerMeasure] at hsup_lim
  have hpolya := ProbabilityMeasure.tendsto_kolmogorovCdfDist_of_tendsto hsup_lim
  let x : ℕ → ℝ := fun n ↦ a n / √(totalVariance (P n) (Y n) n)
  have hx_nhds : Tendsto x atTop (𝓝[Ici 0] b) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hab <| by
      filter_upwards [Filter.Ici_mem_atTop 1] with n hn
      exact div_nonneg (ha n hn) (Real.sqrt_nonneg _)
  have hG_b : cdf (TauCeti.Probability.foldedNormalMeasure 0 1) b =
      2 * cdf (gaussianReal 0 1) b - 1 := by
    rw [TauCeti.Probability.cdf_foldedNormalMeasure_of_nonneg one_pos hb, sub_zero, add_zero,
      div_one]
    ring
  have hG_lim : Tendsto (fun n ↦ cdf (μ_lim : Measure ℝ) (x n)) atTop
      (𝓝 (2 * cdf (gaussianReal 0 1) b - 1)) := by
    change Tendsto (fun n ↦ cdf (TauCeti.Probability.foldedNormalMeasure 0 1) (x n)) atTop _
    rw [← hG_b]
    exact ((TauCeti.Probability.continuous_cdf_foldedNormalMeasure
      one_pos).continuousOn b hb).tendsto.comp hx_nhds
  have hdiff_zero : Tendsto
      (fun n ↦ discreteSurvivalProb (P n) (Y n) n (a n) - cdf (μ_lim : Measure ℝ) (x n))
      atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero' (f := fun n ↦ ‖discreteSurvivalProb (P n) (Y n) n (a n) -
        cdf (μ_lim : Measure ℝ) (x n) - 0‖) (.of_forall fun _ ↦ norm_nonneg _) ?_ hpolya
    filter_upwards [Filter.Ici_mem_atTop 1] with n hn
    have hprob_S : IsProbabilityMeasure ((P n).map (S n)) :=
      { measure_univ := by rw [Measure.map_apply_of_aemeasurable (hS_meas n) MeasurableSet.univ,
          preimage_univ, measure_univ] }
    have hrt_pos : 0 < √(totalVariance (P n) (Y n) n) := Real.sqrt_pos.2 (hV n hn)
    have hcdf_eq : cdf (((P n).map (S n)).toProbabilityMeasure : Measure ℝ) (x n) =
        discreteSurvivalProb (P n) (Y n) n (a n) := by
      rw [Measure.coe_toProbabilityMeasure, Measure.cdf_map (P n) (S n) (hS_meas n) (x n)]
      refine measureReal_congr ((supVal_varianceClockPath_ae_eq (hL2 n) (hmean n)).mono
        fun ω hω ↦ ?_)
      dsimp only at hω
      change (varianceClockPath (P n) (Y n) n ω).supVal ≤
        a n / √(totalVariance (P n) (Y n) n) ↔ maxPartialSum (Y n) n ω ≤ a n
      rw [hω, div_le_div_iff_of_pos_right hrt_pos]
    rw [sub_zero, Real.norm_eq_abs, ← hcdf_eq]
    exact abs_sub_le_kolmogorovCdfDist
      (bddAbove_range_abs_cdf_sub (((P n).map (S n)).toProbabilityMeasure : Measure ℝ)
        (μ_lim : Measure ℝ)) (x n)
  simpa using hdiff_zero.add hG_lim

/-- Error-function approximation for the discrete survival probability under the Lindeberg
condition: under the same hypotheses as `tendsto_discreteSurvivalProb_of_lindeberg`,
$Q_n(a_n) - \mathrm{erf}(a_n / \sqrt{2 V_n}) \to 0$ as $n \to \infty$. -/
theorem tendsto_discreteSurvivalProb_sub_erf_of_lindeberg
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Y : (n : ℕ) → ℕ → Ω n → ℝ}
    (hindep : ∀ n, ProbabilityTheory.iIndepFun (fun k : Finset.Icc 1 n ↦ Y n k) (P n))
    (hL2 : ∀ n, ∀ k ∈ Finset.Icc 1 n, MemLp (Y n k) 2 (P n))
    (hmean : ∀ n, ∀ k ∈ Finset.Icc 1 n, ∫ ω, Y n k ω ∂P n = 0)
    (hV : ∀ n, 1 ≤ n → 0 < totalVariance (P n) (Y n) n)
    (hlind : ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto (fun n ↦ lindebergRatio (P n) (Y n) n ε) Filter.atTop (𝓝 0))
    {a : ℕ → ℝ} {b : ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n) (hb : 0 ≤ b)
    (hab : Filter.Tendsto (fun n ↦ a n / √(totalVariance (P n) (Y n) n)) Filter.atTop (𝓝 b)) :
    Filter.Tendsto (fun n ↦ discreteSurvivalProb (P n) (Y n) n (a n) -
      TauCeti.Real.erf (a n / √(2 * totalVariance (P n) (Y n) n))) Filter.atTop (𝓝 0) := by
  have hlim := tendsto_discreteSurvivalProb_of_lindeberg hindep hL2 hmean hV hlind ha hb hab
  rw [show 2 * cdf (gaussianReal 0 1) b - 1 = TauCeti.Real.erf (b / √2) by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one]; ring] at hlim
  have herf : Tendsto (fun n ↦ TauCeti.Real.erf (a n / √(2 * totalVariance (P n) (Y n) n)))
      atTop (𝓝 (TauCeti.Real.erf (b / √2))) :=
    ((TauCeti.Real.continuous_erf.tendsto (b / √2)).comp (hab.div_const √2)).congr fun n ↦
      congrArg TauCeti.Real.erf (by rw [Real.sqrt_mul zero_le_two, div_div, mul_comm √2])
  simpa using hlim.sub herf

/-- Combined discrete survival limit and error-function approximation under the Lindeberg
condition. -/
theorem lindeberg_limit_and_erf_approx
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Y : (n : ℕ) → ℕ → Ω n → ℝ}
    (hindep : ∀ n, ProbabilityTheory.iIndepFun (fun k : Finset.Icc 1 n ↦ Y n k) (P n))
    (hL2 : ∀ n, ∀ k ∈ Finset.Icc 1 n, MemLp (Y n k) 2 (P n))
    (hmean : ∀ n, ∀ k ∈ Finset.Icc 1 n, ∫ ω, Y n k ω ∂P n = 0)
    (hV : ∀ n, 1 ≤ n → 0 < totalVariance (P n) (Y n) n)
    (hlind : ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto (fun n ↦ lindebergRatio (P n) (Y n) n ε) Filter.atTop (𝓝 0))
    {a : ℕ → ℝ} {b : ℝ} (ha : ∀ n, 1 ≤ n → 0 ≤ a n) (hb : 0 ≤ b)
    (hab : Filter.Tendsto (fun n ↦ a n / √(totalVariance (P n) (Y n) n)) Filter.atTop (𝓝 b)) :
    Filter.Tendsto (fun n ↦ discreteSurvivalProb (P n) (Y n) n (a n)) Filter.atTop
        (𝓝 (2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) b - 1)) ∧
      Filter.Tendsto (fun n ↦ discreteSurvivalProb (P n) (Y n) n (a n) -
        TauCeti.Real.erf (a n / √(2 * totalVariance (P n) (Y n) n))) Filter.atTop (𝓝 0) :=
  ⟨tendsto_discreteSurvivalProb_of_lindeberg hindep hL2 hmean hV hlind ha hb hab,
    tendsto_discreteSurvivalProb_sub_erf_of_lindeberg hindep hL2 hmean hV hlind ha hb hab⟩

/-! ### Independent and identically distributed specialization and fixed-threshold limits -/

private lemma tendsto_setIntegral_sq_abs_gt_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hL2 : MemLp Z 2 P) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    Tendsto (fun n ↦ ∫ ω in {ω | c n < |Z ω|}, (Z ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have hmeas : ∀ n, NullMeasurableSet {ω | c n < |Z ω|} P := fun n ↦
    (continuous_abs.measurable.comp_aemeasurable hL2.aemeasurable).nullMeasurable measurableSet_Ioi
  have hlim_zero : ∀ ω, Tendsto
      (fun n ↦ ({ω' | c n < |Z ω'|}.indicator (fun ω' ↦ (Z ω') ^ 2)) ω) atTop (𝓝 0) := fun ω ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc.eventually (eventually_ge_atTop |Z ω|)] with n hn
    exact (indicator_of_notMem (not_lt.2 hn) _).symm
  have hdom : Tendsto
      (fun n ↦ ∫ ω, ({ω' | c n < |Z ω'|}.indicator (fun ω' ↦ (Z ω') ^ 2)) ω ∂P) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun ω ↦ (Z ω) ^ 2)
      (fun n ↦ hL2.integrable_sq.aestronglyMeasurable.indicator₀ (hmeas n)) hL2.integrable_sq
      (fun n ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        by_cases hω : c n < |Z ω|
        · rw [indicator_of_mem hω, abs_of_nonneg (sq_nonneg (Z ω))]
        · rw [indicator_of_notMem hω, abs_zero]; exact sq_nonneg (Z ω))
      (.of_forall hlim_zero)
  exact hdom.congr fun n ↦ integral_indicator₀ (hmeas n)

private lemma iid_totalVariance_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hident : ∀ k, 1 ≤ k → IdentDistrib (Y k) (Y 1) P P) (n : ℕ) :
    totalVariance P Y n = (n : ℝ) * variance (Y 1) P := by
  rw [totalVariance_def, Finset.sum_congr rfl fun k hk ↦
    (hident k (Finset.mem_Icc.1 hk).1).variance_eq, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]

/-- For identically distributed square-integrable increments $Y_1, Y_2, \dots$ with positive
variance $\mathrm{Var}(Y_1) > 0$, the Lindeberg ratio $L_n(\varepsilon)$ converges to $0$ as
$n \to \infty$ for every $\varepsilon > 0$. -/
theorem tendsto_lindebergRatio_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hident : ∀ k, 1 ≤ k → ProbabilityTheory.IdentDistrib (Y k) (Y 1) P P)
    (hL2 : MemLp (Y 1) 2 P) (hvar : 0 < ProbabilityTheory.variance (Y 1) P) :
    ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun n ↦ lindebergRatio P Y n ε) Filter.atTop (𝓝 0) := by
  intro ε hε
  have hc_top : Tendsto (fun n : ℕ ↦ ε * √((n : ℝ) * variance (Y 1) P)) atTop atTop :=
    Tendsto.const_mul_atTop hε <| Real.tendsto_sqrt_atTop.comp <|
      Tendsto.atTop_mul_const hvar tendsto_natCast_atTop_atTop
  have htail := (tendsto_setIntegral_sq_abs_gt_zero hL2 hc_top).const_mul (variance (Y 1) P)⁻¹
  rw [mul_zero] at htail
  refine htail.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      (∫ ω in {ω | ε * √(totalVariance P Y n) < |Y k ω|}, (Y k ω) ^ 2 ∂P) =
        ∫ ω in {ω | ε * √((n : ℝ) * variance (Y 1) P) < |Y 1 ω|}, (Y 1 ω) ^ 2 ∂P := by
    intro k hk
    have hid := hident k (Finset.mem_Icc.1 hk).1
    let S_set : Set ℝ := {y : ℝ | ε * √((n : ℝ) * variance (Y 1) P) < |y|}
    have hS_meas : MeasurableSet S_set :=
      measurableSet_lt measurable_const continuous_abs.measurable
    rw [iid_totalVariance_eq hident n]
    change ∫ ω in Y k ⁻¹' S_set, (Y k ω) ^ 2 ∂P = ∫ ω in Y 1 ⁻¹' S_set, (Y 1 ω) ^ 2 ∂P
    rw [← setIntegral_map hS_meas (measurable_id'.pow_const 2).aestronglyMeasurable
        hid.aemeasurable_fst (f := fun y : ℝ ↦ y ^ 2) (g := Y k), hid.map_eq,
      setIntegral_map hS_meas (measurable_id'.pow_const 2).aestronglyMeasurable hL2.aemeasurable
        (f := fun y : ℝ ↦ y ^ 2) (g := Y 1)]
  rw [lindebergRatio_def, Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, iid_totalVariance_eq hident n, mul_inv, mul_comm (n : ℝ)⁻¹,
    mul_assoc, inv_mul_cancel_left₀ hn0]

/-- Fixed-threshold survival and crossing limits for i.i.d. centered square-integrable increments
with positive variance: for every fixed threshold $a > 0$,
$\lim_{n \to \infty} P(M_n \le a) = 0$ and $\lim_{n \to \infty} P(M_n > a) = 1$. -/
theorem tendsto_discreteSurvivalProb_and_crossing_of_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Y P)
    (hident : ∀ k, 1 ≤ k → ProbabilityTheory.IdentDistrib (Y k) (Y 1) P P)
    (hL2 : MemLp (Y 1) 2 P) (hmean : ∫ ω, Y 1 ω ∂P = 0)
    (hvar : 0 < ProbabilityTheory.variance (Y 1) P) {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun n ↦ P.real {ω | maxPartialSum Y n ω ≤ a}) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun n ↦ P.real {ω | a < maxPartialSum Y n ω}) Filter.atTop (𝓝 1) := by
  have htot := iid_totalVariance_eq hident
  have hab : Tendsto (fun n ↦ a / √(totalVariance P Y n)) atTop (𝓝 0) := by
    simp_rw [htot, div_eq_mul_inv]
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp
        (Tendsto.atTop_mul_const hvar tendsto_natCast_atTop_atTop))).const_mul a
  have hsurv := tendsto_discreteSurvivalProb_of_lindeberg
    (P := fun _ ↦ P) (Y := fun _ ↦ Y) (fun _ ↦ hindep.precomp Subtype.val_injective)
    (fun _ k hk ↦ (hident k (Finset.mem_Icc.1 hk).1).memLp_iff.2 hL2)
    (fun _ k hk ↦ ((hident k (Finset.mem_Icc.1 hk).1).integral_eq).trans hmean)
    (fun n hn ↦ by rw [htot n]; exact mul_pos (Nat.cast_pos.2 hn) hvar)
    (tendsto_lindebergRatio_of_iid hident hL2 hvar)
    (a := fun _ ↦ a) (b := 0) (fun _ _ ↦ ha.le) le_rfl hab
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hsurv; norm_num at hsurv
  refine ⟨hsurv, ?_⟩
  have hcross : ∀ n, P.real {ω | a < maxPartialSum Y n ω} = 1 - discreteSurvivalProb P Y n a :=
    fun n ↦ (one_sub_discreteSurvivalProb_eq_probReal_lt
      (fun k hk ↦ ((hident k (Finset.mem_Icc.1 hk).1).memLp_iff.2 hL2).aemeasurable) a).symm
  simp_rw [hcross]; simpa using tendsto_const_nhds.sub hsurv

/-! ### Non-vacuity witness on a non-identically-distributed array with non-uniform clock -/

/-- Concrete non-i.i.d. Gaussian array witness on `ℕ → ℝ` under
`Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` with alternating step variances $4$ and $1$
($Y_{n,k}(\omega) = \omega_k$ for even $k$ and $2\omega_k$ for odd $k$), simultaneously exhibiting
non-identical step laws, a non-uniform variance clock ($t_{2,1} = 4/5 \ne 1/2$), joint
satisfiability of all hypotheses of `tendsto_discreteSurvivalProb_of_lindeberg` at $b = 1 > 0$,
and convergence of the discrete survival probabilities to $2\Phi(1) - 1$. -/
theorem exists_non_iid_lindeberg_limit_witness :
    let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    ∃ (Y : ℕ → ℕ → (ℕ → ℝ) → ℝ) (a : ℕ → ℝ),
      (¬ ProbabilityTheory.IdentDistrib (Y 2 2) (Y 2 1) P₀ P₀) ∧
      varianceClock P₀ (Y 2) 2 1 = 4 / 5 ∧
      (∀ n, ProbabilityTheory.iIndepFun (fun k : Finset.Icc 1 n ↦ Y n k) P₀) ∧
      (∀ n, ∀ k ∈ Finset.Icc 1 n, MemLp (Y n k) 2 P₀) ∧
      (∀ n, ∀ k ∈ Finset.Icc 1 n, ∫ ω, Y n k ω ∂P₀ = 0) ∧
      (∀ n, 1 ≤ n → 0 < totalVariance P₀ (Y n) n) ∧
      (∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun n ↦ lindebergRatio P₀ (Y n) n ε) Filter.atTop (𝓝 0)) ∧
      (∀ n, 1 ≤ n → 0 ≤ a n) ∧
      Filter.Tendsto (fun n ↦ a n / √(totalVariance P₀ (Y n) n)) Filter.atTop (𝓝 1) ∧
      Filter.Tendsto (fun n ↦ discreteSurvivalProb P₀ (Y n) n (a n)) Filter.atTop
        (𝓝 (2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 - 1)) := by
  intro P₀
  let c : ℕ → ℝ := fun k ↦ if Even k then 1 else 2
  let Y₀ : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ c k * ω k
  let Y : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun _ ↦ Y₀
  let a : ℕ → ℝ := fun n ↦ √(totalVariance P₀ Y₀ n)
  have hmp : ∀ k : ℕ, MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) P₀ (gaussianReal 0 1) :=
    fun k ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) k
  have hvar_Y₀ : ∀ k : ℕ, variance (Y₀ k) P₀ = (c k) ^ 2 := fun k ↦ by
    dsimp [Y₀]
    rw [variance_const_mul, show variance (fun ω : ℕ → ℝ ↦ ω k) P₀ = 1 by
      simpa [P₀] using (hmp k).variance_fun_comp measurable_id.aemeasurable, mul_one]
  have hvar1 : variance (Y₀ 1) P₀ = 4 := by rw [hvar_Y₀ 1]; simp [c, Nat.not_even_one]; norm_num
  have hvar2 : variance (Y₀ 2) P₀ = 1 := by rw [hvar_Y₀ 2]; simp [c]
  have hnot_id : ¬ IdentDistrib (Y₀ 2) (Y₀ 1) P₀ P₀ := fun hid ↦ by
    have hv := hid.variance_eq; rw [hvar1, hvar2] at hv; norm_num at hv
  have hV2 : totalVariance P₀ Y₀ 2 = 5 := by
    rw [totalVariance_succ, totalVariance_succ, totalVariance_zero, hvar1, hvar2]; norm_num
  have hclock2 : varianceClock P₀ Y₀ 2 1 = 4 / 5 := by
    rw [varianceClock_def, hV2, totalVariance_succ, totalVariance_zero, zero_add, hvar1]; norm_num
  have hindep : ∀ n, iIndepFun (fun k : Finset.Icc 1 n ↦ Y₀ k) P₀ := fun n ↦
    ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id).comp (fun k x ↦ c k * x) fun _ ↦ measurable_const_mul _).precomp
      Subtype.val_injective
  have hL2_Y₀ : ∀ k : ℕ, MemLp (Y₀ k) 2 P₀ := fun k ↦
    ((memLp_id_gaussianReal 2).comp_measurePreserving (hmp k)).const_mul (c k)
  have hmean_Y₀ : ∀ k : ℕ, ∫ ω, Y₀ k ω ∂P₀ = 0 := fun k ↦ by
    dsimp [Y₀]; rw [integral_const_mul, (hmp k).hasLaw.integral_eq]; simp
  have htot_ge : ∀ n : ℕ, (n : ℝ) ≤ totalVariance P₀ Y₀ n := fun n ↦ by
    calc (n : ℝ) = ∑ _ ∈ Finset.Icc 1 n, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.Icc 1 n, variance (Y₀ k) P₀ := Finset.sum_le_sum fun k _ ↦ by
          rw [hvar_Y₀ k]; dsimp [c]; split_ifs <;> norm_num
      _ = totalVariance P₀ Y₀ n := rfl
  have hV : ∀ n, 1 ≤ n → 0 < totalVariance P₀ Y₀ n := fun n hn ↦
    (Nat.cast_pos.2 hn).trans_le (htot_ge n)
  have hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ lindebergRatio P₀ Y₀ n ε) atTop (𝓝 0) := by
    intro ε hε
    have hc_top : Tendsto (fun n : ℕ ↦ (ε / 2) * √(n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (half_pos hε)
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hgauss_tail :=
      (tendsto_setIntegral_sq_abs_gt_zero (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
        hc_top).const_mul 4
    rw [mul_zero] at hgauss_tail
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgauss_tail
      (.of_forall fun n ↦ lindebergRatio_nonneg P₀ Y₀ n ε) ?_
    filter_upwards [Filter.Ici_mem_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hVn : 0 < totalVariance P₀ Y₀ n := hV n hn
    have hterm_le : ∀ k ∈ Finset.Icc 1 n,
        (∫ ω in {ω | ε * √(totalVariance P₀ Y₀ n) < |Y₀ k ω|}, (Y₀ k ω) ^ 2 ∂P₀) ≤
          4 * ∫ x : ℝ in {x | (ε / 2) * √(n : ℝ) < |x|}, x ^ 2 ∂gaussianReal 0 1 := by
      intro k _
      have hc_le : |c k| ≤ 2 := by dsimp [c]; split_ifs <;> norm_num
      have hsub : {ω : ℕ → ℝ | ε * √(totalVariance P₀ Y₀ n) < |Y₀ k ω|} ⊆
          {ω | (ε / 2) * √(n : ℝ) < |ω k|} := by
        intro ω (hω : ε * √(totalVariance P₀ Y₀ n) < |c k * ω k|)
        rw [abs_mul] at hω; change (ε / 2) * √(n : ℝ) < |ω k|
        linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (htot_ge n)) hε.le,
          mul_le_mul_of_nonneg_right hc_le (abs_nonneg (ω k))]
      have hsq_le : ∀ ω : ℕ → ℝ, (Y₀ k ω) ^ 2 ≤ 4 * (ω k) ^ 2 := fun ω ↦ by
        dsimp [Y₀, c]; split_ifs <;> nlinarith [sq_nonneg (ω k)]
      have hint_coord : Integrable (fun ω : ℕ → ℝ ↦ 4 * (ω k) ^ 2) P₀ :=
        (((memLp_id_gaussianReal 2).comp_measurePreserving (hmp k)).integrable_sq).const_mul 4
      let S_set : Set ℝ := {x : ℝ | (ε / 2) * √(n : ℝ) < |x|}
      have hS_meas : MeasurableSet S_set :=
        measurableSet_lt measurable_const continuous_abs.measurable
      let eval_k : (ℕ → ℝ) → ℝ := fun ω ↦ ω k
      have hmap_eq : (∫ ω in {ω | (ε / 2) * √(n : ℝ) < |ω k|}, 4 * (ω k) ^ 2 ∂P₀) =
          4 * ∫ x : ℝ in S_set, x ^ 2 ∂gaussianReal 0 1 := by
        rw [integral_const_mul]; congr 1
        change ∫ ω in eval_k ⁻¹' S_set, (eval_k ω) ^ 2 ∂P₀ = ∫ x in S_set, x ^ 2 ∂gaussianReal 0 1
        rw [← setIntegral_map hS_meas (measurable_id'.pow_const 2).aestronglyMeasurable
          (measurable_pi_apply k).aemeasurable (f := fun x : ℝ ↦ x ^ 2) (g := eval_k),
          (hmp k).map_eq]
      exact ((setIntegral_mono_set (hL2_Y₀ k).integrable_sq.integrableOn
        (.of_forall fun _ ↦ sq_nonneg _) (.of_forall hsub)).trans
        (setIntegral_mono (hL2_Y₀ k).integrable_sq.integrableOn hint_coord.integrableOn
          hsq_le)).trans_eq hmap_eq
    have hsum_le : (∑ k ∈ Finset.Icc 1 n,
          ∫ ω in {ω | ε * √(totalVariance P₀ Y₀ n) < |Y₀ k ω|}, (Y₀ k ω) ^ 2 ∂P₀) ≤
        (n : ℝ) * (4 * ∫ x : ℝ in {x | (ε / 2) * √(n : ℝ) < |x|}, x ^ 2 ∂gaussianReal 0 1) :=
      (Finset.sum_le_sum hterm_le).trans_eq (by simp [nsmul_eq_mul])
    have hinv_le : (totalVariance P₀ Y₀ n)⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ hn_pos (htot_ge n)
    have hconst_nn : 0 ≤ 4 * ∫ x : ℝ in {x | (ε / 2) * √(n : ℝ) < |x|},
        x ^ 2 ∂gaussianReal 0 1 := mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [lindebergRatio_def]
    exact ((mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hVn.le)).trans
      (mul_le_mul_of_nonneg_right hinv_le (mul_nonneg hn_pos.le hconst_nn))).trans_eq
      (inv_mul_cancel_left₀ hn_pos.ne' _)
  have ha : ∀ n, 1 ≤ n → 0 ≤ a n := fun _ _ ↦ Real.sqrt_nonneg _
  have hab : Tendsto (fun n ↦ a n / √(totalVariance P₀ Y₀ n)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop 1] with n hn
    exact (div_self (Real.sqrt_pos.2 (hV n hn)).ne').symm
  exact ⟨Y, a, hnot_id, hclock2, hindep, fun _ k _ ↦ hL2_Y₀ k, fun _ k _ ↦ hmean_Y₀ k,
    hV, hlind, ha, hab,
    tendsto_discreteSurvivalProb_of_lindeberg (P := fun _ ↦ P₀) (Y := Y) hindep
      (fun _ k _ ↦ hL2_Y₀ k) (fun _ k _ ↦ hmean_Y₀ k) hV hlind ha zero_le_one hab⟩

end Papers.arxiv_2610_15935
