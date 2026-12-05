module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu and Xian Yu, "Residuals-based Offline Reinforcement Learning", arXiv:2604.01378 (v1),
https://arxiv.org/abs/2604.01378. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2604.01378/README.md. -/

public import Papers.arxiv_2604_01378.FiniteSample

/-!
# Intended-Domain Non-Vacuity Witnesses for Residuals-Based Offline RL

This module constructs a concrete, non-degenerate continuous-state, continuous-action discounted
MDP and offline regression sequence on `ℝ` (`S = [-1, 1]`, `A = [0, 1]`, `γ = 1/2`, quadratic cost
`c(s, a) = (s^2 + a^2) / 2`, affine drift `f^\star(s, a) = s / 2 + a / 4`, symmetric two-point
additive noise `P_\varepsilon = \frac{1}{2}\delta_{-1/4} + \frac{1}{2}\delta_{1/4}`, and
non-degenerate sample space `\Omega = \mathrm{Bool}`) and verifies that all hypotheses of the
contraction, Lipschitz, consistency, and finite-sample concentration theorems hold simultaneously.

## Main declarations

* `Papers.«arxiv-2604.01378».demoStateSet`, `Papers.«arxiv-2604.01378».demoAction`,
  `Papers.«arxiv-2604.01378».demoCost`, `Papers.«arxiv-2604.01378».demoFStar`,
  `Papers.«arxiv-2604.01378».demoNoiseMeasure`, `Papers.«arxiv-2604.01378».demoKernel`,
  `Papers.«arxiv-2604.01378».demoProb`, `Papers.«arxiv-2604.01378».demoFHat`.
* `Papers.«arxiv-2604.01378».nontrivial_demoStateSet`,
  `Papers.«arxiv-2604.01378».nontrivial_demoAction`,
  `Papers.«arxiv-2604.01378».isUnifStateLipCost_demoCost`,
  `Papers.«arxiv-2604.01378».isUnifStateLipMap_demoFStar`,
  `Papers.«arxiv-2604.01378».isUnifWassersteinLipKernel_demoKernel`.
* `Papers.«arxiv-2604.01378».isUnifConsistentRegression_demoFHat`,
  `Papers.«arxiv-2604.01378».isEmpConsistentRegression_demoFHat`,
  `Papers.«arxiv-2604.01378».isUnifLLNValue_demo`,
  `Papers.«arxiv-2604.01378».hasUnifExpBoundFullInfoQ_demo`,
  `Papers.«arxiv-2604.01378».hasFiniteSampleRegressionBound_demo`.
* `Papers.«arxiv-2604.01378».demo_joint_hypotheses_satisfied`.

## Source correspondence

* `main.tex` (`arXiv:2604.01378v1`):
  * Intended-domain consistency check for `\label{thm:contraction}`, `\label{prop:QNs_lip}`,
    `\label{prop: Q lip continuous}`, `\label{thm:consistency}`, `\label{coro:vn consistency}`,
    `\label{lemma: hatQ_N - Q_N^*}`, `\label{lemma:finite sample lemma}`,
    `\label{thm:finite sample}`, and `\label{coro:fsg for vn}`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2604_01378

/-! ### 1. Non-degenerate continuous-state, continuous-action discounted MDP -/

section DemoMDP

/-- Compact convex state space `S = [-1, 1] ⊆ ℝ`. -/
def demoStateSet : Set ℝ := Set.Icc (-1 : ℝ) 1

/-- Nonemptiness of `demoStateSet`. -/
theorem demoStateSet_nonempty : demoStateSet.Nonempty :=
  ⟨0, by norm_num [demoStateSet]⟩

/-- Completeness of `demoStateSet`. -/
theorem demoStateSet_isComplete : IsComplete demoStateSet :=
  isClosed_Icc.isComplete

/-- Convexity of `demoStateSet`. -/
theorem demoStateSet_convex : Convex ℝ demoStateSet :=
  convex_Icc (-1 : ℝ) 1

/-- Non-degeneracy of `demoStateSet`: `S` contains distinct states `-1` and `1`. -/
theorem nontrivial_demoStateSet : Nontrivial demoStateSet := by
  refine ⟨⟨⟨-1, by norm_num [demoStateSet]⟩, ⟨1, by norm_num [demoStateSet]⟩, ?_⟩⟩
  intro h
  have hval := congrArg Subtype.val h
  norm_num at hval

/-- Compact continuous action space `A = [0, 1] ⊆ ℝ`. -/
abbrev demoAction : Type := Set.Icc (0 : ℝ) 1

/-- Non-degeneracy of `demoAction`: `A` contains distinct actions `0` and `1`. -/
theorem nontrivial_demoAction : Nontrivial demoAction := by
  refine ⟨⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ?_⟩⟩
  intro h
  have hval := congrArg Subtype.val h
  norm_num at hval

private lemma demoStateSet_abs_le (s : demoStateSet) : |(s : ℝ)| ≤ 1 :=
  abs_le.mpr ⟨s.2.1, s.2.2⟩

private lemma demoAction_abs_le (a : demoAction) : |(a : ℝ)| ≤ 1 :=
  abs_le.mpr ⟨by linarith [a.2.1], a.2.2⟩

/-- Bounded continuous quadratic immediate cost `c(s, a) = (s^2 + a^2) / 2` on `S × A`. -/
noncomputable def demoCost : (demoStateSet × demoAction) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : demoStateSet × demoAction ↦ ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 2)
    (by fun_prop) 1 fun p ↦ by
      have hs : |(p.1 : ℝ)| ≤ 1 := demoStateSet_abs_le p.1
      have ha : |(p.2 : ℝ)| ≤ 1 := demoAction_abs_le p.2
      have hs2 : (p.1 : ℝ) ^ 2 ≤ 1 := by nlinarith [abs_nonneg (p.1 : ℝ), sq_abs (p.1 : ℝ)]
      have ha2 : (p.2 : ℝ) ^ 2 ≤ 1 := by nlinarith [abs_nonneg (p.2 : ℝ), sq_abs (p.2 : ℝ)]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith

/-- Pointwise evaluation of `demoCost`. -/
@[simp, grind =]
theorem demoCost_apply (s : demoStateSet) (a : demoAction) :
    demoCost (s, a) = ((s : ℝ) ^ 2 + (a : ℝ) ^ 2) / 2 := rfl

/-- Uniform state-Lipschitz continuity of `demoCost` with `L_c = 1` (`\label{ass:cost}`). -/
theorem isUnifStateLipCost_demoCost : IsUnifStateLipCost demoStateSet demoCost 1 := by
  intro s₁ s₂ a
  rw [demoCost_apply, demoCost_apply, Real.norm_eq_abs, one_mul]
  have hdiff : ((s₁ : ℝ) ^ 2 + (a : ℝ) ^ 2) / 2 - ((s₂ : ℝ) ^ 2 + (a : ℝ) ^ 2) / 2 =
      (((s₁ : ℝ) + s₂) / 2) * ((s₁ : ℝ) - s₂) := by ring
  rw [hdiff, abs_mul]
  have hs1 : |(s₁ : ℝ)| ≤ 1 := demoStateSet_abs_le s₁
  have hs2 : |(s₂ : ℝ)| ≤ 1 := demoStateSet_abs_le s₂
  have htwo : (0 : ℝ) < 2 := zero_lt_two
  have hmid : |((s₁ : ℝ) + s₂) / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos htwo, div_le_one htwo]
    exact (abs_add_le _ _).trans (by linarith)
  exact (mul_le_mul_of_nonneg_right hmid (abs_nonneg _)).trans_eq (one_mul _)

/-- Ground-truth affine transition drift `f^\star(s, a) = s / 2 + a / 4`. -/
noncomputable def demoFStar (p : demoStateSet × demoAction) : ℝ :=
  (p.1 : ℝ) / 2 + (p.2 : ℝ) / 4

/-- Continuity of `demoFStar`. -/
theorem continuous_demoFStar : Continuous demoFStar := by
  unfold demoFStar
  fun_prop

/-- Uniform state-Lipschitz continuity of `demoFStar` with `L_f = 1/2`
(`\label{ass:f star lip}`). -/
theorem isUnifStateLipMap_demoFStar : IsUnifStateLipMap demoStateSet demoFStar (1 / 2) := by
  intro s₁ s₂ a
  simp only [demoFStar, Real.norm_eq_abs]
  have hdiff : ((s₁ : ℝ) / 2 + (a : ℝ) / 4) - ((s₂ : ℝ) / 2 + (a : ℝ) / 4) =
      (1 / 2 : ℝ) * ((s₁ : ℝ) - s₂) := by ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Symmetric two-point noise distribution
`P_\varepsilon = \frac{1}{2}(\delta_{-1/4} + \delta_{1/4})`. -/
noncomputable def demoNoiseMeasure : Measure ℝ :=
  MeasureTheory.uniformProbMeasure ![-1 / 4, 1 / 4]

instance instIsProbabilityMeasureDemoNoiseMeasure : IsProbabilityMeasure demoNoiseMeasure :=
  @MeasureTheory.isProbabilityMeasure_uniformProbMeasure _ _ _ _ ⟨0⟩ _

/-- Integral against `demoNoiseMeasure` evaluates to the two-point average. -/
theorem integral_demoNoiseMeasure (g : ℝ → ℝ) :
    ∫ e, g e ∂demoNoiseMeasure = (2 : ℝ)⁻¹ * (g (-1 / 4) + g (1 / 4)) := by
  rw [demoNoiseMeasure, MeasureTheory.integral_uniformProbMeasure ![-1 / 4, 1 / 4] g]
  simp [Fin.sum_univ_two, smul_eq_mul]

/-- True transition kernel `P(· | s, a) = P_\varepsilon.map (f^\star(s, a) + ·)`. -/
noncomputable def demoKernel (p : demoStateSet × demoAction) : Measure ℝ :=
  demoNoiseMeasure.map (fun eps : ℝ ↦ demoFStar p + eps)

instance instIsProbabilityMeasureDemoKernel (p : demoStateSet × demoAction) :
    IsProbabilityMeasure (demoKernel p) :=
  ⟨by
    have hmap : Measurable (fun eps : ℝ ↦ demoFStar p + eps) := measurable_const.add measurable_id
    rw [demoKernel, Measure.map_apply hmap MeasurableSet.univ]
    simp⟩

/-- Continuity of `p ↦ ∫ z, u z ∂(demoKernel p)` for bounded continuous `u`. -/
theorem continuous_integral_demoKernel (u : ℝ →ᵇ ℝ) :
    Continuous (fun p : demoStateSet × demoAction ↦ ∫ z, u z ∂(demoKernel p)) :=
  continuous_integral_additiveNoise demoFStar continuous_demoFStar demoNoiseMeasure u

/-- Measurability of `p ↦ demoKernel p B` for every measurable set `B ⊆ ℝ`. -/
theorem measurable_demoKernel {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (fun p : demoStateSet × demoAction ↦ demoKernel p B) := by
  have heq : (fun p : demoStateSet × demoAction ↦ demoKernel p B) =
      fun p ↦ ENNReal.ofReal (2 : ℝ)⁻¹ * B.indicator 1 (demoFStar p + (-1 / 4)) +
        ENNReal.ofReal (2 : ℝ)⁻¹ * B.indicator 1 (demoFStar p + (1 / 4)) := by
    funext p
    have hmap : Measurable (fun eps : ℝ ↦ demoFStar p + eps) :=
      measurable_const.add measurable_id
    rw [demoKernel, Measure.map_apply hmap hB,
      demoNoiseMeasure, MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply _ _ (hmap hB)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : ENNReal.ofReal (2 : ℝ)⁻¹ = ENNReal.ofReal (1 / 2) := by norm_num
    have h2 : (-1 / 4 : ℝ) = -(1 / 4 : ℝ) := by norm_num
    rw [h1, h2]
    congr 1 <;> congr 1
  rw [heq]
  have hind : Measurable (B.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hB
  exact (measurable_const.mul (hind.comp (continuous_demoFStar.measurable.add_const _))).add
    (measurable_const.mul (hind.comp (continuous_demoFStar.measurable.add_const _)))

/-- Uniform `1`-Wasserstein Lipschitz continuity of `demoKernel` with `L_p = 1/2`
(`\label{ass:P1}`). -/
theorem isUnifWassersteinLipKernel_demoKernel :
    IsUnifWassersteinLipKernel demoStateSet demoKernel (1 / 2) :=
  isUnifWassersteinLipKernel_additiveNoise demoStateSet demoFStar demoNoiseMeasure
    (by norm_num) isUnifStateLipMap_demoFStar

/-! ### 2. Non-degenerate sample space, noisy regression estimator, and consistency bounds -/

/-- Non-degenerate two-point sample space `Ω = Bool` with fair coin probability `ℙ`. -/
noncomputable def demoProb : Measure Bool :=
  MeasureTheory.uniformProbMeasure ![true, false]

instance instIsProbabilityMeasureDemoProb : IsProbabilityMeasure demoProb :=
  @MeasureTheory.isProbabilityMeasure_uniformProbMeasure _ _ _ _ ⟨0⟩ _

/-- Non-exact regression estimator `f̂_N(ω)(s, a) = f^\star(s, a) ± 1 / (N + 1)` with strictly
positive estimation error `1 / (N + 1)` for every sample size `N` and outcome `ω : Bool`. -/
noncomputable def demoFHat (N : ℕ) (ω : Bool) (p : demoStateSet × demoAction) : ℝ :=
  demoFStar p + (if ω then (1 : ℝ) else -1) / ((N : ℝ) + 1)

/-- Continuity of `demoFHat N ω`. -/
theorem continuous_demoFHat (N : ℕ) (ω : Bool) : Continuous (demoFHat N ω) :=
  continuous_demoFStar.add continuous_const

/-- Offline dataset states `s^{(i)} = 0 ∈ S`. -/
def demoSData (N : ℕ) (_ : Bool) (_ : Fin N) : demoStateSet :=
  ⟨0, by norm_num [demoStateSet]⟩

/-- Offline dataset actions `a^{(i)} = 0 ∈ A`. -/
def demoAData (N : ℕ) (_ : Bool) (_ : Fin N) : demoAction :=
  ⟨0, by norm_num⟩

/-- Alternating true noise realizations `ε^{(i)} ∈ {-1/4, 1/4}`. -/
noncomputable def demoEps (N : ℕ) (_ : Bool) (i : Fin N) : ℝ :=
  if Even i.1 then (-1 / 4 : ℝ) else (1 / 4 : ℝ)

/-- Offline dataset next states `s'^{(i)} = f^\star(s^{(i)}, a^{(i)}) + ε^{(i)}`. -/
noncomputable def demoSNext (N : ℕ) (ω : Bool) (i : Fin N) : ℝ :=
  demoFStar (demoSData N ω i, demoAData N ω i) + demoEps N ω i

/-- Every full-information scenario `f^\star(s, a) + ε^{(i)}` lies inside `S = [-1, 1]`. -/
theorem demo_mem_stateSet (N : ℕ) (ω : Bool) (s : demoStateSet) (a : demoAction) (i : Fin N) :
    demoFStar (s, a) + trueResidual demoFStar (demoSData N ω i) (demoAData N ω i)
      (demoSNext N ω i) ∈ demoStateSet := by
  have heps : trueResidual demoFStar (demoSData N ω i) (demoAData N ω i) (demoSNext N ω i) =
      demoEps N ω i := by
    simp [trueResidual_apply, demoSNext]
  rw [heps]
  have hs : |(s : ℝ)| ≤ 1 := demoStateSet_abs_le s
  have ha : |(a : ℝ)| ≤ 1 := demoAction_abs_le a
  have h1 : -1 ≤ (s : ℝ) := (abs_le.mp hs).1
  have h2 : (s : ℝ) ≤ 1 := (abs_le.mp hs).2
  have h3 : 0 ≤ (a : ℝ) := a.2.1
  have h4 : (a : ℝ) ≤ 1 := a.2.2
  simp only [demoStateSet, Set.mem_Icc, demoFStar, demoEps]
  split_ifs <;> constructor <;> linarith

private lemma demoFHat_sub_demoFStar_norm (N : ℕ) (ω : Bool) (p : demoStateSet × demoAction) :
    ‖demoFHat N ω p - demoFStar p‖ = ((N : ℝ) + 1)⁻¹ := by
  simp only [demoFHat, add_sub_cancel_left, Real.norm_eq_abs, abs_div]
  have hnum : |(if ω then (1 : ℝ) else -1)| = 1 := by
    cases ω <;> norm_num
  have hden : 0 < (N : ℝ) + 1 := by positivity
  rw [hnum, abs_of_pos hden, one_div]

private lemma altSign_sum_abs_le (N : ℕ) :
    |∑ i : Fin N, (if Even i.1 then (1 : ℝ) else -1)| ≤ 1 := by
  have hclosed : ∀ n : ℕ,
      ∑ i : Fin n, (if Even i.1 then (1 : ℝ) else -1) = if Even n then 0 else 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      by_cases hk : Even k
      · have hk1 : ¬ Even (k + 1) := by
          rw [Nat.even_add_one]
          exact not_not.mpr hk
        simp [hk, hk1]
      · have hk1 : Even (k + 1) := Nat.even_add_one.mpr hk
        simp [hk, hk1]
  rw [hclosed N]
  split_ifs <;> norm_num

private lemma abs_demoEps_avg_sub_integral_le (g : ℝ → ℝ) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    {N : ℕ} (hN : 0 < N) (y : ℝ) :
    |(N : ℝ)⁻¹ * ∑ i : Fin N, g (y + demoEps N true i) - ∫ e, g (y + e) ∂demoNoiseMeasure| ≤
      M / (N : ℝ) := by
  have hterm : ∀ i : Fin N,
      g (y + demoEps N true i) =
        (2 : ℝ)⁻¹ * (g (y + (-1 / 4)) + g (y + (1 / 4))) +
        (if Even i.1 then (1 : ℝ) else -1) * ((g (y + (-1 / 4)) - g (y + (1 / 4))) / 2) :=
    fun i ↦ by
      simp only [demoEps]
      split_ifs <;> ring
  have hsum :
      (N : ℝ)⁻¹ * ∑ i : Fin N, g (y + demoEps N true i) - ∫ e, g (y + e) ∂demoNoiseMeasure =
      ((N : ℝ)⁻¹ * ∑ i : Fin N, (if Even i.1 then (1 : ℝ) else -1)) *
        ((g (y + (-1 / 4)) - g (y + (1 / 4))) / 2) := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, integral_demoNoiseMeasure]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hNne]
    ring
  rw [hsum, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  have htwo : (0 : ℝ) < 2 := zero_lt_two
  have hg_diff : |(g (y + (-1 / 4)) - g (y + (1 / 4))) / 2| ≤ M := by
    rw [abs_div, abs_of_pos htwo, div_le_iff₀ htwo]
    calc
      |g (y + (-1 / 4)) - g (y + (1 / 4))|
          ≤ |g (y + (-1 / 4))| + |g (y + (1 / 4))| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM _) (hM _)
      _ = M * 2 := by ring
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  calc
    ((N : ℝ)⁻¹ * |∑ i : Fin N, (if Even i.1 then (1 : ℝ) else -1)|) *
        |(g (y + (-1 / 4)) - g (y + (1 / 4))) / 2|
        ≤ ((N : ℝ)⁻¹ * 1) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left (altSign_sum_abs_le N)
            (inv_nonneg.mpr (Nat.cast_nonneg N)))
            hg_diff (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) zero_le_one)
    _ = M / (N : ℝ) := by ring

/-- Uniform consistency of `demoFHat` (`\label{ass:regression estimate consistency}`). -/
theorem isUnifConsistentRegression_demoFHat :
    IsUnifConsistentRegression demoProb demoStateSet demoFHat demoFStar := by
  intro η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt η⁻¹
  refine tendsto_atTop_of_eventually_const (i₀ := N₀ + 1) fun N hN ↦ ?_
  have hset : {ω | ENNReal.ofReal η < ⨆ p : demoStateSet × demoAction,
      ‖demoFHat N ω p - demoFStar p‖ₑ} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    refine iSup_le fun p ↦ ?_
    rw [← ofReal_norm, demoFHat_sub_demoFStar_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN₀_lt : N₀ < N + 1 := Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self N₀) hN)
    have hη_lt : η⁻¹ < (N : ℝ) + 1 := hN₀.trans (by exact_mod_cast hN₀_lt)
    rw [inv_le_comm₀ hN_pos hη]
    exact hη_lt.le
  rw [hset]
  simp

/-- Empirical `L^1` consistency of `demoFHat` (`\label{ass:regression estimate consistency}`). -/
theorem isEmpConsistentRegression_demoFHat :
    IsEmpConsistentRegression demoProb demoFHat demoFStar demoSData demoAData := by
  rw [isEmpConsistentRegression_iff, tendstoInMeasure_iff_norm]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ε⁻¹
  refine tendsto_atTop_of_eventually_const (i₀ := N₀ + 1) fun N hN ↦ ?_
  have hset : {ω | ε ≤ ‖(N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖demoFHat N ω (demoSData N ω i, demoAData N ω i) -
        demoFStar (demoSData N ω i, demoAData N ω i)‖ - 0‖} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, sub_zero, mem_empty_iff_false, iff_false, not_le]
    have hN_pos_nat : 0 < N := Nat.lt_of_lt_of_le (Nat.succ_pos N₀) hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos_nat.ne'
    have havg : (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖demoFHat N ω (demoSData N ω i, demoAData N ω i) -
          demoFStar (demoSData N ω i, demoAData N ω i)‖ = ((N : ℝ) + 1)⁻¹ := by
      simp_rw [demoFHat_sub_demoFStar_norm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hNne]
    rw [havg, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN₀_lt : N₀ < N + 1 := Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self N₀) hN)
    have hε_lt : ε⁻¹ < (N : ℝ) + 1 := hN₀.trans (by exact_mod_cast hN₀_lt)
    rwa [inv_lt_comm₀ hN_pos hε]
  rw [hset]
  simp

/-- Uniform LLN for `V^\star` on `demoStateSet` (`\label{ass:LLN}`). -/
theorem isUnifLLNValue_demo :
    IsUnifLLNValue demoProb demoStateSet
      (extendValue demoStateSet demoStateSet_nonempty demoStateSet_isComplete demoStateSet_convex
        (trueV demoStateSet demoStateSet_nonempty demoStateSet_isComplete demoStateSet_convex
          demoCost (γ := 1 / 2) (hγ0 := by norm_num) (hγ1 := by norm_num) demoKernel
          continuous_integral_demoKernel))
      demoFStar
      (fun N ω i ↦ trueResidual demoFStar (demoSData N ω i) (demoAData N ω i) (demoSNext N ω i))
      demoNoiseMeasure := by
  let VStarExt := extendValue demoStateSet demoStateSet_nonempty demoStateSet_isComplete
    demoStateSet_convex
    (trueV demoStateSet demoStateSet_nonempty demoStateSet_isComplete demoStateSet_convex
      demoCost (γ := 1 / 2) (hγ0 := by norm_num) (hγ1 := by norm_num) demoKernel
      continuous_integral_demoKernel)
  intro η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖VStarExt‖ / η)
  refine tendsto_atTop_of_eventually_const (i₀ := N₀ + 1) fun N hN ↦ ?_
  have hN_pos_nat : 0 < N := Nat.lt_of_lt_of_le (Nat.succ_pos N₀) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hset : {ω | ENNReal.ofReal η < ⨆ p : demoStateSet × demoAction, ENNReal.ofReal
      |(N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (demoFStar p +
          trueResidual demoFStar (demoSData N ω i) (demoAData N ω i) (demoSNext N ω i)) -
        ∫ e, VStarExt (demoFStar p + e) ∂demoNoiseMeasure|} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    refine iSup_le fun p ↦ ENNReal.ofReal_le_ofReal ?_
    have heps : ∀ i : Fin N,
        trueResidual demoFStar (demoSData N ω i) (demoAData N ω i) (demoSNext N ω i) =
          demoEps N true i := fun i ↦ by
      simp [trueResidual_apply, demoSNext, demoEps]
    simp_rw [heps]
    have hbd := abs_demoEps_avg_sub_integral_le VStarExt
      (fun x ↦ VStarExt.norm_coe_le_norm x) hN_pos_nat (demoFStar p)
    refine hbd.trans ?_
    rw [div_le_iff₀ hN_pos]
    have hlt : ‖VStarExt‖ / η < (N : ℝ) :=
      hN₀.trans (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self N₀) hN)
    rw [div_lt_iff₀ hη] at hlt
    linarith
  rw [hset]
  simp

private lemma probReal_empty_le_exp (α C : ℝ) (hC : 0 ≤ C) (N : ℕ) :
    demoProb.real (∅ : Set Bool) ≤ C * Real.exp (- (N : ℝ) * α) := by
  rw [measureReal_empty]
  positivity

private lemma probReal_le_exp_of_small (B : Set Bool) {α M : ℝ} (hα : 0 < α)
    {N : ℕ} (hN : (N : ℝ) ≤ M) :
    demoProb.real B ≤ Real.exp (M * α + 1) * Real.exp (- (N : ℝ) * α) := by
  have h1 : demoProb.real B ≤ 1 := by
    rw [Measure.real]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have harg : 0 ≤ M * α + 1 + (- (N : ℝ) * α) := by
    have hmul : (N : ℝ) * α ≤ M * α := mul_le_mul_of_nonneg_right hN hα.le
    linarith
  have hexp : 1 ≤ Real.exp (M * α + 1 + (- (N : ℝ) * α)) := Real.one_le_exp harg
  rw [Real.exp_add] at hexp
  exact h1.trans hexp

/-- Exponential tail bound for `‖Q_N^\star - Q^\star‖` (`\label{ass:Q* - Q constant}`). -/
theorem hasUnifExpBoundFullInfoQ_demo :
    HasUnifExpBoundFullInfoQ demoProb demoStateSet demoStateSet_nonempty demoStateSet_isComplete
      demoStateSet_convex demoCost (γ := 1 / 2) (hγ0 := by norm_num) (hγ1 := by norm_num)
      demoFStar continuous_demoFStar
      (fun N ω i ↦ trueResidual demoFStar (demoSData N ω i) (demoAData N ω i) (demoSNext N ω i))
      demo_mem_stateSet demoKernel continuous_integral_demoKernel := by
  let VStarExt := extendValue demoStateSet demoStateSet_nonempty demoStateSet_isComplete
    demoStateSet_convex
    (trueV demoStateSet demoStateSet_nonempty demoStateSet_isComplete demoStateSet_convex
      demoCost (γ := 1 / 2) (hγ0 := by norm_num) (hγ1 := by norm_num) demoKernel
      continuous_integral_demoKernel)
  let QStar := trueQ demoStateSet demoStateSet_nonempty demoStateSet_isComplete demoStateSet_convex
    demoCost (γ := 1 / 2) (hγ0 := by norm_num) (hγ1 := by norm_num) demoKernel
    continuous_integral_demoKernel
  intro η hη
  refine ⟨Real.exp ((‖VStarExt‖ / η) * 1 + 1), Real.exp_pos _, 1, zero_lt_one, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases hle : (N : ℝ) ≤ ‖VStarExt‖ / η
  · exact probReal_le_exp_of_small _ zero_lt_one hle
  · push Not at hle
    have hset : {ω | η < ‖fullInfoQ demoStateSet demoCost (γ := 1 / 2) (hγ0 := by norm_num)
        (hγ1 := by norm_num) demoFStar continuous_demoFStar
        (fun i ↦ trueResidual demoFStar (demoSData N ω i) (demoAData N ω i) (demoSNext N ω i))
        (demo_mem_stateSet N ω) - QStar‖} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have hfp_bound := norm_fixedPoint_sub_fixedPoint_le
        (T₂ := trueBellmanOp demoStateSet demoStateSet_nonempty demoStateSet_isComplete
          demoStateSet_convex demoCost (1 / 2) demoKernel continuous_integral_demoKernel)
        (by norm_num : (1 / 2 : ℝ) < 1)
        (norm_fullInfoBellmanOp_sub_le demoStateSet demoCost (by norm_num) demoFStar
          continuous_demoFStar
          (fun i ↦ trueResidual demoFStar (demoSData N ω i) (demoAData N ω i) (demoSNext N ω i))
          (demo_mem_stateSet N ω))
        (fullInfoBellmanOp_fullInfoQ demoStateSet demoCost (γ := 1 / 2) (hγ0 := by norm_num)
          (hγ1 := by norm_num) demoFStar continuous_demoFStar
          (fun i ↦ trueResidual demoFStar (demoSData N ω i) (demoAData N ω i) (demoSNext N ω i))
          (demo_mem_stateSet N ω))
        (trueBellmanOp_trueQ demoStateSet demoStateSet_nonempty demoStateSet_isComplete
          demoStateSet_convex demoCost (γ := 1 / 2) (hγ0 := by norm_num) (hγ1 := by norm_num)
          demoKernel continuous_integral_demoKernel)
      have hop_norm :
          ‖fullInfoBellmanOp demoStateSet demoCost (1 / 2) demoFStar continuous_demoFStar
              (fun i ↦ trueResidual demoFStar (demoSData N ω i) (demoAData N ω i) (demoSNext N ω i))
              (demo_mem_stateSet N ω) QStar - QStar‖ ≤
            (1 / 2 : ℝ) * (‖VStarExt‖ / (N : ℝ)) := by
        rw [BoundedContinuousFunction.norm_le
          (mul_nonneg (by norm_num) (div_nonneg (norm_nonneg _) hN_pos.le))]
        intro ⟨s, a⟩
        have hq_eq : QStar (s, a) =
            trueBellmanOp demoStateSet demoStateSet_nonempty demoStateSet_isComplete
              demoStateSet_convex demoCost (1 / 2) demoKernel continuous_integral_demoKernel
              QStar (s, a) :=
          congrArg (fun f : (demoStateSet × demoAction) →ᵇ ℝ ↦ f (s, a))
            (trueBellmanOp_trueQ demoStateSet demoStateSet_nonempty demoStateSet_isComplete
              demoStateSet_convex demoCost (γ := 1 / 2) (hγ0 := by norm_num) (hγ1 := by norm_num)
              demoKernel continuous_integral_demoKernel).symm
        rw [FunLike.coe_sub, Pi.sub_apply, hq_eq,
          trueBellmanOp_eq_additiveNoise demoStateSet demoStateSet_nonempty demoStateSet_isComplete
            demoStateSet_convex demoCost (1 / 2) demoKernel continuous_integral_demoKernel
            demoFStar demoNoiseMeasure (fun _ _ ↦ rfl),
          fullInfoBellmanOp_apply]
        have hV_eq : ∀ i : Fin N,
            actionInfValue QStar
              ⟨demoFStar (s, a) +
                trueResidual demoFStar (demoSData N ω i) (demoAData N ω i) (demoSNext N ω i),
                demo_mem_stateSet N ω s a i⟩ =
            VStarExt (demoFStar (s, a) + demoEps N true i) := fun i ↦ by
          have heps : trueResidual demoFStar (demoSData N ω i) (demoAData N ω i) (demoSNext N ω i) =
              demoEps N true i := by
            simp [trueResidual_apply, demoSNext, demoEps]
          have hsub_eq :
              (⟨demoFStar (s, a) +
                trueResidual demoFStar (demoSData N ω i) (demoAData N ω i) (demoSNext N ω i),
                demo_mem_stateSet N ω s a i⟩ : demoStateSet) =
              stateProj demoStateSet demoStateSet_nonempty demoStateSet_isComplete
                demoStateSet_convex (demoFStar (s, a) + demoEps N true i) := by
            have hmem_pt : demoFStar (s, a) + demoEps N true i ∈ demoStateSet := by
              rw [← heps]
              exact demo_mem_stateSet N ω s a i
            have hcoe := stateProj_coe demoStateSet demoStateSet_nonempty demoStateSet_isComplete
              demoStateSet_convex ⟨demoFStar (s, a) + demoEps N true i, hmem_pt⟩
            have hval := congrArg Subtype.val hcoe
            ext
            dsimp only
            rw [heps, hval]
          dsimp only [VStarExt]
          rw [extendValue_apply, ← hsub_eq]
          rfl
        simp_rw [hV_eq]
        have hVStarExt :
            extendValue demoStateSet demoStateSet_nonempty demoStateSet_isComplete
              demoStateSet_convex (actionInfValue QStar) = VStarExt := rfl
        rw [hVStarExt]
        have hdiff :
            (demoCost (s, a) + (1 / 2 : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N,
              VStarExt (demoFStar (s, a) + demoEps N true i))) -
            (demoCost (s, a) + (1 / 2 : ℝ) * ∫ eps, VStarExt (demoFStar (s, a) + eps)
              ∂demoNoiseMeasure) =
            (1 / 2 : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, VStarExt (demoFStar (s, a) + demoEps N true i) -
              ∫ eps, VStarExt (demoFStar (s, a) + eps) ∂demoNoiseMeasure) := by ring
        rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left
          (abs_demoEps_avg_sub_integral_le VStarExt (fun x ↦ VStarExt.norm_coe_le_norm x) hN
            (demoFStar (s, a)))
          (by norm_num)
      have htot : ‖fullInfoQ demoStateSet demoCost (γ := 1 / 2) (hγ0 := by norm_num)
          (hγ1 := by norm_num) demoFStar continuous_demoFStar
          (fun i ↦ trueResidual demoFStar (demoSData N ω i) (demoAData N ω i) (demoSNext N ω i))
          (demo_mem_stateSet N ω) - QStar‖ ≤ ‖VStarExt‖ / (N : ℝ) := by
        calc
          ‖_‖ ≤ (1 - (1 / 2 : ℝ))⁻¹ * ((1 / 2 : ℝ) * (‖VStarExt‖ / (N : ℝ))) :=
            hfp_bound.trans (mul_le_mul_of_nonneg_left hop_norm (by norm_num))
          _ = ‖VStarExt‖ / (N : ℝ) := by ring
      refine htot.trans ?_
      rw [div_le_iff₀ hN_pos]
      rw [div_lt_iff₀ hη] at hle
      linarith
    rw [hset]
    exact probReal_empty_le_exp 1 _ (Real.exp_pos _).le N

/-- Finite-sample exponential tail bound for `demoFHat` (`\label{ass:regression constant}`). -/
theorem hasFiniteSampleRegressionBound_demo :
    HasFiniteSampleRegressionBound demoProb demoStateSet demoFHat demoFStar
      demoSData demoAData := by
  intro η hη
  refine ⟨⟨Real.exp (η⁻¹ * 1 + 1), Real.exp_pos _, fun N ↦ (N : ℝ) * 1,
      fun N hN ↦ mul_pos (Nat.cast_pos.mpr hN) zero_lt_one,
      Tendsto.atTop_mul_const zero_lt_one tendsto_natCast_atTop_atTop, fun N hN ↦ ?_⟩,
    ⟨Real.exp (η⁻¹ * 1 + 1), Real.exp_pos _, fun N ↦ (N : ℝ) * 1,
      fun N hN ↦ mul_pos (Nat.cast_pos.mpr hN) zero_lt_one,
      Tendsto.atTop_mul_const zero_lt_one tendsto_natCast_atTop_atTop, fun N hN ↦ ?_⟩⟩
  · by_cases hle : (N : ℝ) ≤ η⁻¹
    · simpa only [mul_one] using probReal_le_exp_of_small _ zero_lt_one hle
    · push Not at hle
      have hset : {ω | ENNReal.ofReal η < ⨆ p : demoStateSet × demoAction,
          ‖demoFHat N ω p - demoFStar p‖ₑ} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        refine iSup_le fun p ↦ ?_
        rw [← ofReal_norm, demoFHat_sub_demoFStar_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hη_lt : η⁻¹ < (N : ℝ) + 1 := hle.trans (by linarith)
        rw [inv_le_comm₀ hN_pos hη]
        exact hη_lt.le
      rw [hset]
      simpa only [mul_one] using probReal_empty_le_exp 1 _ (Real.exp_pos _).le N
  · by_cases hle : (N : ℝ) ≤ η⁻¹
    · simpa only [mul_one] using probReal_le_exp_of_small _ zero_lt_one hle
    · push Not at hle
      have hset : {ω | η < (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖demoFStar (demoSData N ω i, demoAData N ω i) -
            demoFHat N ω (demoSData N ω i, demoAData N ω i)‖} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        have havg : (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖demoFStar (demoSData N ω i, demoAData N ω i) -
              demoFHat N ω (demoSData N ω i, demoAData N ω i)‖ = ((N : ℝ) + 1)⁻¹ := by
          have hsym : ∀ i : Fin N,
              ‖demoFStar (demoSData N ω i, demoAData N ω i) -
                demoFHat N ω (demoSData N ω i, demoAData N ω i)‖ = ((N : ℝ) + 1)⁻¹ := fun i ↦ by
            rw [norm_sub_rev, demoFHat_sub_demoFStar_norm]
          simp_rw [hsym]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hNne]
        rw [havg]
        have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hη_lt : η⁻¹ < (N : ℝ) + 1 := hle.trans (by linarith)
        rw [inv_le_comm₀ hN_pos hη]
        exact hη_lt.le
      rw [hset]
      simpa only [mul_one] using probReal_empty_le_exp 1 _ (Real.exp_pos _).le N

/-- Joint non-vacuity check: on the non-degenerate MDP `(demoStateSet, demoAction, demoKernel,
demoCost, 1/2)` and regression sequence `demoFHat`, both asymptotic consistency
(`\label{thm:consistency}`) and finite-sample exponential concentration
(`\label{thm:finite sample}`) hold simultaneously. -/
theorem demo_joint_hypotheses_satisfied {η : ℝ} (hη : 0 < η) :
    TendstoInMeasure demoProb
      (fun N ω ↦ residualsQ demoStateSet demoStateSet_nonempty demoStateSet_isComplete
        demoStateSet_convex demoCost (γ := 1 / 2) (hγ0 := by norm_num) (hγ1 := by norm_num)
        (demoFHat N ω) (continuous_demoFHat N ω)
        (fun i ↦ empiricalResidual (demoFHat N ω) (demoSData N ω i) (demoAData N ω i)
          (demoSNext N ω i)))
      atTop
      (fun _ ↦ trueQ demoStateSet demoStateSet_nonempty demoStateSet_isComplete
        demoStateSet_convex demoCost (γ := 1 / 2) (hγ0 := by norm_num) (hγ1 := by norm_num)
        demoKernel continuous_integral_demoKernel) ∧
    ∃ Γ : ℝ, 0 < Γ ∧ ∃ γRate : ℕ → ℝ, (∀ N, 0 < N → 0 < γRate N) ∧
      Tendsto γRate atTop atTop ∧ ∀ N : ℕ, 0 < N →
        demoProb.real {ω | η < ‖residualsQ demoStateSet demoStateSet_nonempty
          demoStateSet_isComplete demoStateSet_convex demoCost (γ := 1 / 2)
          (hγ0 := by norm_num) (hγ1 := by norm_num) (demoFHat N ω) (continuous_demoFHat N ω)
          (fun i ↦ empiricalResidual (demoFHat N ω) (demoSData N ω i) (demoAData N ω i)
            (demoSNext N ω i)) -
          trueQ demoStateSet demoStateSet_nonempty demoStateSet_isComplete demoStateSet_convex
            demoCost (γ := 1 / 2) (hγ0 := by norm_num) (hγ1 := by norm_num) demoKernel
            continuous_integral_demoKernel‖} ≤
          Γ * Real.exp (- γRate N) :=
  ⟨tendstoInMeasure_residualsQ demoProb demoStateSet demoStateSet_nonempty demoStateSet_isComplete
      demoStateSet_convex demoCost (γ := 1 / 2) (hγ0 := by norm_num) (hγ1 := by norm_num)
      isUnifStateLipCost_demoCost demoFStar (by norm_num) isUnifStateLipMap_demoFStar
      (by norm_num) demoNoiseMeasure demoKernel continuous_integral_demoKernel (fun _ _ ↦ rfl)
      demoFHat continuous_demoFHat demoSData demoAData demoSNext
      isUnifConsistentRegression_demoFHat isEmpConsistentRegression_demoFHat isUnifLLNValue_demo,
    prob_norm_residualsQ_sub_trueQ_gt_le demoProb demoStateSet demoStateSet_nonempty
      demoStateSet_isComplete demoStateSet_convex demoCost (γ := 1 / 2) (hγ0 := by norm_num)
      (hγ1 := by norm_num) isUnifStateLipCost_demoCost (fStar := demoFStar)
      isUnifStateLipMap_demoFStar (by norm_num) continuous_demoFStar demoKernel
      continuous_integral_demoKernel demoFHat continuous_demoFHat demoSData demoAData demoSNext
      demo_mem_stateSet hasUnifExpBoundFullInfoQ_demo hasFiniteSampleRegressionBound_demo hη⟩

end DemoMDP

end Papers.arxiv_2604_01378
