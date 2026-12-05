module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, "On the Peak
   Estimation of Scalar Polynomial Systems via Integrability", arXiv:2610.26132,
   https://arxiv.org/abs/2610.26132. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2610_26132.ArtificialFlow
public import Papers.arxiv_2610_26132.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Papers.arxiv_2610_26132.Integrability
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Characteristic Coordinates and Measure Concentration for the Superposition Principle

This module defines `StoppedCompactifiedTrajectory` together with its canonical Borel measurable
structure, proves `C^1` test-function extension across the angle chart `angleChartMap`, derives
the angle-coordinate continuity equation, establishes concentration of the occupation and
terminal measures on the reachable set `ℛ` (`eq:superposition_concentration`), and constructs
the local `C^1` inverse characteristic map `(B, Θ)` (`eq:superposition_characteristic_coords`).

## Main declarations

- `Papers.«arxiv-2610.26132».StoppedCompactifiedTrajectory`: stopped physical-time compactified
  trajectory `(τ, γ)` on `[0, τ] ⊆ [0, T]`.
- `Papers.«arxiv-2610.26132».angleBox`: the angle-coordinate domain `[0, T] × [-π / 2, π / 2]`.
- `Papers.«arxiv-2610.26132».initialAngleSet`: image of `𝒴_0` under `angleOfPoint`.
- `Papers.«arxiv-2610.26132».angle_continuity_equation`: continuity equation pulled back to
  `angleBox` for all `C^1` test functions on `ℝ × ℝ`.
- `Papers.«arxiv-2610.26132».superposition_concentration`: concentration of `ν` and `ηT` on the
  compact reachable set `ℛ_α` (`eq:superposition_concentration`).
- `Papers.«arxiv-2610.26132».exists_characteristic_inverse`: `C^1` inverse characteristic
  coordinates `(B, Θ)` on an open neighborhood of `ℛ_α` (`eq:superposition_characteristic_coords`).

## Source correspondence

Corresponds to `root.tex` (`arXiv:2610.26132`, Section 4,
`\label{prop:compactified_superposition}`, equations `\label{eq:superposition_concentration}` and
`\label{eq:superposition_characteristic_coords}`).
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2610_26132

/-! ### Stopped Compactified Trajectories and Measurability -/

/-- A stopped physical-time solution `(τ, γ)` of the compactified dynamics
(`def:compactified_measures` and `prop:compactified_superposition`), parametrized on
`[0, τ] ⊆ [0, T]` with `w(t) > 0` before stopping. -/
structure StoppedCompactifiedTrajectory (f : ℝ[X]) (q : ℕ) (T xMin xMax : ℝ) where
  /-- Stopping physical time `τ ∈ [0, T]`. -/
  tau : ℝ
  /-- Membership `τ ∈ [0, T]`. -/
  htau : tau ∈ Icc 0 T
  /-- Compactified trajectory `γ(t) = (z(t), w(t))`. -/
  gamma : ℝ → ℝ × ℝ
  /-- Initial state lies in `𝒴_0`. -/
  hinit : gamma 0 ∈ compactInitialSet q xMin xMax
  /-- Trajectory remains in `ℬ_q` on `[0, τ]`. -/
  hmem : ∀ t ∈ Icc 0 tau, gamma t ∈ compactStateSpace q
  /-- Strictly positive `w`-coordinate before stopping (`0 ≤ t < τ`). -/
  hpos_w : ∀ t ∈ Ico 0 tau, 0 < (gamma t).2
  /-- Continuity on `[0, τ]` (including any blow-up endpoint `w(τ) = 0`). -/
  hcont : ContinuousOn gamma (Icc 0 tau)
  /-- Physical-time ODE `γ'(t) = w(t)^{-ρ} (F_z(γ(t)), F_w(γ(t)))` on `(0, τ)`. -/
  hderiv : ∀ t ∈ Ioo 0 tau,
    HasDerivAt gamma
      ((gamma t).2 ^ (-(integrabilityExponent f.natDegree : ℤ)) •
        (MvPolynomial.eval ![(gamma t).1, (gamma t).2] (compactVectorFieldZ f q),
         MvPolynomial.eval ![(gamma t).1, (gamma t).2] (compactVectorFieldW f q))) t

/-- Canonical Borel measurable space on `StoppedCompactifiedTrajectory` induced by
`(s.tau, s.gamma)`. -/
noncomputable instance instMeasurableSpaceStoppedCompactifiedTrajectory
    (f : ℝ[X]) (q : ℕ) (T xMin xMax : ℝ) :
    MeasurableSpace (StoppedCompactifiedTrajectory f q T xMin xMax) :=
  MeasurableSpace.comap (fun s ↦ (s.tau, s.gamma)) inferInstance

private lemma measurable_stoppedTrajectory_pair (f : ℝ[X]) (q : ℕ) (T xMin xMax : ℝ) :
    Measurable (fun s : StoppedCompactifiedTrajectory f q T xMin xMax ↦ (s.tau, s.gamma)) :=
  fun _ hs ↦ ⟨_, hs, rfl⟩

/-- Measurability of the stopping time projection `s ↦ s.tau`. -/
theorem measurable_stoppedTrajectory_tau (f : ℝ[X]) (q : ℕ) (T xMin xMax : ℝ) :
    Measurable (fun s : StoppedCompactifiedTrajectory f q T xMin xMax ↦ s.tau) :=
  measurable_fst.comp (measurable_stoppedTrajectory_pair f q T xMin xMax)

/-- Measurability of evaluation at a fixed time `s ↦ s.gamma t`. -/
theorem measurable_stoppedTrajectory_eval (f : ℝ[X]) (q : ℕ) (T xMin xMax t : ℝ) :
    Measurable (fun s : StoppedCompactifiedTrajectory f q T xMin xMax ↦ s.gamma t) :=
  (measurable_pi_apply t).comp
    (measurable_snd.comp (measurable_stoppedTrajectory_pair f q T xMin xMax))

/-- Measurability of the initial evaluation map `e_0(τ, γ) = (0, γ(0))`. -/
theorem measurable_stoppedTrajectory_init (f : ℝ[X]) (q : ℕ) (T xMin xMax : ℝ) :
    Measurable
      (fun s : StoppedCompactifiedTrajectory f q T xMin xMax ↦ ((0 : ℝ), s.gamma 0)) :=
  measurable_const.prodMk (measurable_stoppedTrajectory_eval f q T xMin xMax 0)

/-- Measurability of the terminal evaluation map `e_T(τ, γ) = (τ, γ(τ))`. -/
theorem measurable_stoppedTrajectory_term (f : ℝ[X]) (q : ℕ) (T xMin xMax : ℝ) :
    Measurable
      (fun s : StoppedCompactifiedTrajectory f q T xMin xMax ↦ (s.tau, s.gamma s.tau)) := by
  let approx : ℕ → StoppedCompactifiedTrajectory f q T xMin xMax → ℝ × ℝ :=
    fun n s ↦ s.gamma ((Nat.floor (max s.tau 0 * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n)
  have happrox_meas : ∀ n : ℕ, Measurable (approx n) := by
    intro n A hA
    let idx : StoppedCompactifiedTrajectory f q T xMin xMax → ℕ :=
      fun s ↦ Nat.floor (max s.tau 0 * (2 : ℝ) ^ n)
    have hidx_meas : Measurable idx :=
      Nat.measurable_floor.comp
        (((measurable_stoppedTrajectory_tau f q T xMin xMax).max measurable_const).mul_const _)
    have heq_set : approx n ⁻¹' A =
        ⋃ k : ℕ, (idx ⁻¹' {k}) ∩
          ((fun s : StoppedCompactifiedTrajectory f q T xMin xMax ↦
            s.gamma ((k : ℝ) / (2 : ℝ) ^ n)) ⁻¹' A) := by
      ext s
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, approx, idx]
      constructor
      · intro hs
        exact ⟨Nat.floor (max s.tau 0 * (2 : ℝ) ^ n), rfl, hs⟩
      · rintro ⟨k, rfl, hs⟩
        exact hs
    rw [heq_set]
    exact MeasurableSet.iUnion fun k ↦ (hidx_meas (measurableSet_singleton k)).inter
      ((measurable_stoppedTrajectory_eval f q T xMin xMax ((k : ℝ) / (2 : ℝ) ^ n)) hA)
  have hlim : ∀ s : StoppedCompactifiedTrajectory f q T xMin xMax,
      Tendsto (fun n ↦ approx n s) atTop (𝓝 (s.gamma s.tau)) := by
    intro s
    have htau0 : 0 ≤ s.tau := s.htau.1
    have hmax : max s.tau 0 = s.tau := max_eq_left htau0
    let tSeq : ℕ → ℝ := fun n ↦ (Nat.floor (s.tau * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n
    have htSeq_mem : ∀ n : ℕ, tSeq n ∈ Icc 0 s.tau := fun n ↦ by
      dsimp [tSeq]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      refine ⟨div_nonneg (Nat.cast_nonneg _) h2pos.le, ?_⟩
      rw [div_le_iff₀ h2pos]
      exact Nat.floor_le (mul_nonneg htau0 h2pos.le)
    have htSeq_tendsto : Tendsto tSeq atTop (𝓝[Icc 0 s.tau] s.tau) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall htSeq_mem⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hle1 : tSeq n ≤ s.tau := (htSeq_mem n).2
      have hgt1 : s.tau - (1 / 2 : ℝ) ^ n < tSeq n := by
        dsimp [tSeq]
        have hfl := Nat.lt_floor_add_one (s.tau * (2 : ℝ) ^ n)
        rw [sub_lt_iff_lt_add, one_div_pow, ← add_div, lt_div_iff₀ h2pos]
        exact hfl
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1)]
      have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hn
      linarith
    have hga : Tendsto (fun n ↦ s.gamma (tSeq n)) atTop (𝓝 (s.gamma s.tau)) :=
      (s.hcont s.tau ⟨htau0, le_rfl⟩).tendsto.comp htSeq_tendsto
    simpa [approx, tSeq, hmax] using hga
  exact (measurable_stoppedTrajectory_tau f q T xMin xMax).prodMk
    (measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr hlim))

/-! ### Angle-Coordinate Domains and `C^1` Test Function Extension -/

/-- The angle-coordinate space-time rectangle `[0, T] × [-π / 2, π / 2]`. -/
noncomputable def angleBox (T : ℝ) : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)

/-- Definitional formula for `angleBox`. -/
theorem angleBox_def (T : ℝ) :
    angleBox T = Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2) := rfl

/-- Membership characterization for `angleBox`. -/
@[simp] theorem mem_angleBox_iff {T : ℝ} {p : ℝ × ℝ} :
    p ∈ angleBox T ↔ p.1 ∈ Icc 0 T ∧ p.2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := Iff.rfl

/-- Image of the compactified initial set `𝒴_0` under `angleOfPoint`. -/
noncomputable def initialAngleSet (q : ℕ) (xMin xMax : ℝ) : Set ℝ :=
  angleOfPoint '' compactInitialSet q xMin xMax

/-- Definitional formula for `initialAngleSet`. -/
theorem initialAngleSet_def (q : ℕ) (xMin xMax : ℝ) :
    initialAngleSet q xMin xMax = angleOfPoint '' compactInitialSet q xMin xMax := rfl

/-- `initialAngleSet q xMin xMax` is compact and contained in `(-π / 2, π / 2)`. -/
theorem initialAngleSet_isCompact_and_subset {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    (xMin xMax : ℝ) :
    IsCompact (initialAngleSet q xMin xMax) ∧
      initialAngleSet q xMin xMax ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hsub : initialAngleSet q xMin xMax ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← compactifyPoint_image_Icc_eq_compactInitialSet hq hq0] at hp
    obtain ⟨x, -, rfl⟩ := hp
    have hw : 0 < (compactifyPoint q x).2 := compactifyPoint_snd_pos hq x
    simp only [angleOfPoint_def, hw, ↓reduceIte]
    exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hcont_on : ContinuousOn angleOfPoint (compactInitialSet q xMin xMax) := by
    intro p hp
    rw [← compactifyPoint_image_Icc_eq_compactInitialSet hq hq0] at hp
    obtain ⟨x, -, rfl⟩ := hp
    have hw : 0 < (compactifyPoint q x).2 := compactifyPoint_snd_pos hq x
    have hev : angleOfPoint =ᶠ[𝓝 (compactifyPoint q x)]
        fun r : ℝ × ℝ ↦ Real.arctan (r.1 / r.2) := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hw] with r hr
      simp only [angleOfPoint_def, hr, ↓reduceIte]
    have hc : ContinuousAt (fun r : ℝ × ℝ ↦ Real.arctan (r.1 / r.2)) (compactifyPoint q x) :=
      Real.continuous_arctan.continuousAt.comp
        (continuousAt_fst.div continuousAt_snd hw.ne')
    exact (hc.congr hev.symm).continuousWithinAt
  exact ⟨(compactInitialSet_isCompact hq hq0 xMin xMax).image_of_continuousOn hcont_on, hsub⟩

private lemma exists_chart_partition_cutoff :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) ∧
      (∀ x ∈ Icc (1 / 2 : ℝ) 2, ρ x = 1) ∧
      (tsupport ρ ⊆ Ioo (1 / 4 : ℝ) 3) := by
  have hsub : Icc (1 / 2 : ℝ) 2 ⊆ Ioo (1 / 4 : ℝ) 3 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨ρ, hρ_cd, hρ_rng, hρ_one, -, hρ_tsupp⟩ :=
    isCompact_Icc.exists_contDiff_cutoff isOpen_Ioo hsub
  exact ⟨ρ, hρ_cd, fun x ↦ hρ_rng ⟨x, rfl⟩,
    fun x hx ↦ interior_subset (hρ_one hx), hρ_tsupp⟩

private lemma contDiff_piecewise_open_support {g : ℝ × ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hgU : ContDiffOn ℝ 1 g U) (hgV : EqOn g 0 V) :
    ContDiff ℝ 1 g := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hx : x ∈ U ∪ V := hUV ▸ mem_univ x
  rcases hx with hxU | hxV
  · exact hgU.contDiffAt (hU.mem_nhds hxU)
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hxV, fun _ hy ↦ hgV hy⟩)

private noncomputable def chartPartCutoff : ℝ → ℝ :=
  exists_chart_partition_cutoff.choose

private lemma contDiff_chartPartCutoff : ContDiff ℝ ∞ chartPartCutoff :=
  exists_chart_partition_cutoff.choose_spec.1

private lemma chartPartCutoff_eq_one {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 2) :
    chartPartCutoff x = 1 :=
  exists_chart_partition_cutoff.choose_spec.2.2.1 x hx

private lemma tsupport_chartPartCutoff_subset : tsupport chartPartCutoff ⊆ Ioo (1 / 4 : ℝ) 3 :=
  exists_chart_partition_cutoff.choose_spec.2.2.2

private noncomputable def chartExtMid (ψ : ℝ × ℝ → ℝ) (Y : ℝ × ℝ × ℝ) : ℝ :=
  if 1 / 4 < Y.2.2 then chartPartCutoff Y.2.2 * ψ (Y.1, Real.arctan (Y.2.1 / Y.2.2)) else 0

private lemma contDiff_chartExtMid {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (chartExtMid ψ) := by
  refine contDiff_piecewise_open_support
    (isOpen_lt (continuous_const (y := (1 / 4 : ℝ))) (continuous_snd.comp continuous_snd))
    ((isClosed_tsupport chartPartCutoff).preimage
      (continuous_snd.comp continuous_snd)).isOpen_compl ?_ ?_ ?_
  · ext Y
    simp only [mem_union, mem_ofPred_eq, mem_compl_iff, mem_preimage, Function.comp_apply,
      mem_univ, iff_true]
    by_cases h : 1 / 4 < Y.2.2
    · exact Or.inl h
    · exact Or.inr fun hmem ↦ by linarith [(tsupport_chartPartCutoff_subset hmem).1]
  · have hρY : ContDiff ℝ 1 (fun Y : ℝ × ℝ × ℝ ↦ chartPartCutoff Y.2.2) :=
      (contDiff_chartPartCutoff.of_le (by simp)).comp (contDiff_snd.comp contDiff_snd)
    have hdiv : ContDiffOn ℝ 1 (fun Y : ℝ × ℝ × ℝ ↦ Y.2.1 / Y.2.2)
        {Y : ℝ × ℝ × ℝ | 1 / 4 < Y.2.2} :=
      (contDiff_fst.comp contDiff_snd).contDiffOn.div
        (contDiff_snd.comp contDiff_snd).contDiffOn fun _ hY ↦ by
          dsimp [mem_ofPred_eq] at hY; linarith
    have hatan : ContDiffOn ℝ 1 (fun Y : ℝ × ℝ × ℝ ↦ Real.arctan (Y.2.1 / Y.2.2))
        {Y : ℝ × ℝ × ℝ | 1 / 4 < Y.2.2} :=
      Real.contDiff_arctan.comp_contDiffOn hdiv
    have harg : ContDiffOn ℝ 1 (fun Y : ℝ × ℝ × ℝ ↦ (Y.1, Real.arctan (Y.2.1 / Y.2.2)))
        {Y : ℝ × ℝ × ℝ | 1 / 4 < Y.2.2} :=
      contDiff_fst.contDiffOn.prodMk hatan
    exact (hρY.contDiffOn.mul (hψ.comp_contDiffOn harg)).congr fun Y hY ↦ by
      dsimp [mem_ofPred_eq] at hY
      simp only [chartExtMid, hY, ↓reduceIte]
      rfl
  · intro Y hY
    change Y.2.2 ∉ tsupport chartPartCutoff at hY
    dsimp [chartExtMid]
    split_ifs
    · rw [image_eq_zero_of_notMem_tsupport hY, zero_mul]
    · rfl

private noncomputable def chartExtRight (ψ : ℝ × ℝ → ℝ) (Y : ℝ × ℝ × ℝ) : ℝ :=
  if 1 / 4 < Y.2.1 then
    (1 - chartPartCutoff Y.2.2) * chartPartCutoff Y.2.1 *
      ψ (Y.1, Real.pi / 2 - Real.arctan (Y.2.2 / Y.2.1))
  else 0

private lemma contDiff_chartExtRight {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (chartExtRight ψ) := by
  refine contDiff_piecewise_open_support
    (isOpen_lt (continuous_const (y := (1 / 4 : ℝ))) (continuous_fst.comp continuous_snd))
    ((isClosed_tsupport chartPartCutoff).preimage
      (continuous_fst.comp continuous_snd)).isOpen_compl ?_ ?_ ?_
  · ext Y
    simp only [mem_union, mem_ofPred_eq, mem_compl_iff, mem_preimage, Function.comp_apply,
      mem_univ, iff_true]
    by_cases h : 1 / 4 < Y.2.1
    · exact Or.inl h
    · exact Or.inr fun hmem ↦ by linarith [(tsupport_chartPartCutoff_subset hmem).1]
  · have hρW : ContDiff ℝ 1 (fun Y : ℝ × ℝ × ℝ ↦ 1 - chartPartCutoff Y.2.2) :=
      contDiff_const.sub ((contDiff_chartPartCutoff.of_le (by simp)).comp
        (contDiff_snd.comp contDiff_snd))
    have hρZ : ContDiff ℝ 1 (fun Y : ℝ × ℝ × ℝ ↦ chartPartCutoff Y.2.1) :=
      (contDiff_chartPartCutoff.of_le (by simp)).comp (contDiff_fst.comp contDiff_snd)
    have hdiv : ContDiffOn ℝ 1 (fun Y : ℝ × ℝ × ℝ ↦ Y.2.2 / Y.2.1)
        {Y : ℝ × ℝ × ℝ | 1 / 4 < Y.2.1} :=
      (contDiff_snd.comp contDiff_snd).contDiffOn.div
        (contDiff_fst.comp contDiff_snd).contDiffOn fun _ hY ↦ by
          dsimp [mem_ofPred_eq] at hY; linarith
    have hatan : ContDiffOn ℝ 1
        (fun Y : ℝ × ℝ × ℝ ↦ Real.pi / 2 - Real.arctan (Y.2.2 / Y.2.1))
        {Y : ℝ × ℝ × ℝ | 1 / 4 < Y.2.1} :=
      contDiff_const.contDiffOn.sub (Real.contDiff_arctan.comp_contDiffOn hdiv)
    have harg : ContDiffOn ℝ 1
        (fun Y : ℝ × ℝ × ℝ ↦ (Y.1, Real.pi / 2 - Real.arctan (Y.2.2 / Y.2.1)))
        {Y : ℝ × ℝ × ℝ | 1 / 4 < Y.2.1} :=
      contDiff_fst.contDiffOn.prodMk hatan
    exact ((hρW.mul hρZ).contDiffOn.mul (hψ.comp_contDiffOn harg)).congr fun Y hY ↦ by
      dsimp [mem_ofPred_eq] at hY
      simp only [chartExtRight, hY, ↓reduceIte]
      rfl
  · intro Y hY
    change Y.2.1 ∉ tsupport chartPartCutoff at hY
    dsimp [chartExtRight]
    split_ifs
    · rw [image_eq_zero_of_notMem_tsupport hY, mul_zero, zero_mul]
    · rfl

private noncomputable def chartExtLeft (ψ : ℝ × ℝ → ℝ) (Y : ℝ × ℝ × ℝ) : ℝ :=
  if Y.2.1 < -(1 / 4) then
    (1 - chartPartCutoff Y.2.2) * chartPartCutoff (-Y.2.1) *
      ψ (Y.1, -(Real.pi / 2) + Real.arctan (Y.2.2 / (-Y.2.1)))
  else 0

private lemma contDiff_chartExtLeft {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (chartExtLeft ψ) := by
  refine contDiff_piecewise_open_support
    (isOpen_lt (continuous_fst.comp continuous_snd) (continuous_const (y := -(1 / 4 : ℝ))))
    ((isClosed_tsupport chartPartCutoff).preimage
      (continuous_neg.comp (continuous_fst.comp continuous_snd))).isOpen_compl ?_ ?_ ?_
  · ext Y
    simp only [mem_union, mem_ofPred_eq, mem_compl_iff, mem_preimage, Function.comp_apply,
      mem_univ, iff_true]
    by_cases h : Y.2.1 < -(1 / 4)
    · exact Or.inl h
    · exact Or.inr fun hmem ↦ by linarith [(tsupport_chartPartCutoff_subset hmem).1]
  · have hρW : ContDiff ℝ 1 (fun Y : ℝ × ℝ × ℝ ↦ 1 - chartPartCutoff Y.2.2) :=
      contDiff_const.sub ((contDiff_chartPartCutoff.of_le (by simp)).comp
        (contDiff_snd.comp contDiff_snd))
    have hρZ : ContDiff ℝ 1 (fun Y : ℝ × ℝ × ℝ ↦ chartPartCutoff (-Y.2.1)) :=
      (contDiff_chartPartCutoff.of_le (by simp)).comp ((contDiff_fst.comp contDiff_snd).neg)
    have hdiv : ContDiffOn ℝ 1 (fun Y : ℝ × ℝ × ℝ ↦ Y.2.2 / (-Y.2.1))
        {Y : ℝ × ℝ × ℝ | Y.2.1 < -(1 / 4)} :=
      (contDiff_snd.comp contDiff_snd).contDiffOn.div
        ((contDiff_fst.comp contDiff_snd).neg).contDiffOn fun _ hY ↦ by
          dsimp [mem_ofPred_eq] at hY; linarith
    have hatan : ContDiffOn ℝ 1
        (fun Y : ℝ × ℝ × ℝ ↦ -(Real.pi / 2) + Real.arctan (Y.2.2 / (-Y.2.1)))
        {Y : ℝ × ℝ × ℝ | Y.2.1 < -(1 / 4)} :=
      contDiff_const.contDiffOn.add (Real.contDiff_arctan.comp_contDiffOn hdiv)
    have harg : ContDiffOn ℝ 1
        (fun Y : ℝ × ℝ × ℝ ↦ (Y.1, -(Real.pi / 2) + Real.arctan (Y.2.2 / (-Y.2.1))))
        {Y : ℝ × ℝ × ℝ | Y.2.1 < -(1 / 4)} :=
      contDiff_fst.contDiffOn.prodMk hatan
    exact (hρW.mul hρZ).contDiffOn.mul (hψ.comp_contDiffOn harg) |>.congr fun Y hY ↦ by
      dsimp [mem_ofPred_eq] at hY
      simp only [chartExtLeft, hY, ↓reduceIte]
      rfl
  · intro Y hY
    change -Y.2.1 ∉ tsupport chartPartCutoff at hY
    dsimp [chartExtLeft]
    split_ifs
    · rw [image_eq_zero_of_notMem_tsupport hY, mul_zero, zero_mul]
    · rfl

private lemma chartExt_sum_eq_on {q : ℕ} (hq : Even q) (hq0 : 0 < q) (ψ : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hα_ioo : p.2 ∈ Ioo (-(3 * Real.pi / 4)) (3 * Real.pi / 4))
    (hW_gt : -(1 / 4 : ℝ) < (angleParam q p.2).2) :
    chartExtMid ψ (angleChartMap q p) + chartExtRight ψ (angleChartMap q p) +
      chartExtLeft ψ (angleChartMap q p) = ψ p := by
  set z := (angleParam q p.2).1
  set w := (angleParam q p.2).2
  have hN_pos : 0 < trigNormPow q p.2 ^ ((1 : ℝ) / q) :=
    Real.rpow_pos_of_pos (trigNormPow_pos hq hq0 p.2) _
  have hmid_val : chartExtMid ψ (angleChartMap q p) = chartPartCutoff w * ψ p := by
    dsimp [chartExtMid]
    rw [angleChartMap_fst, angleChartMap_snd]
    split_ifs with hw
    · have hcos_pos : 0 < Real.cos p.2 := by
        have : 0 < Real.cos p.2 / trigNormPow q p.2 ^ ((1 : ℝ) / q) := by
          change 0 < w; linarith
        exact (div_pos_iff_of_pos_right hN_pos).mp this
      have hα_mid : p.2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        refine ⟨?_, ?_⟩
        · by_contra hle
          have hcos_nonpos : Real.cos p.2 ≤ 0 := by
            have h1 : Real.sin (p.2 + Real.pi / 2) ≤ 0 :=
              Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [hα_ioo.1])
            simpa [Real.sin_add_pi_div_two] using h1
          linarith
        · by_contra hle
          have hcos_nonpos : Real.cos p.2 ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hle)
              (by linarith [hα_ioo.2, Real.pi_pos])
          linarith
      have hzw : z / w = Real.tan p.2 := by
        dsimp [z, w]
        rw [angleParam_def, div_div_div_cancel_right₀ hN_pos.ne', Real.tan_eq_sin_div_cos]
      rw [show (angleParam q p.2).1 / (angleParam q p.2).2 = z / w from rfl, hzw,
        Real.arctan_tan hα_mid.1 hα_mid.2]
    · have hnot : w ∉ tsupport chartPartCutoff :=
        fun hm ↦ hw (tsupport_chartPartCutoff_subset hm).1
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  have hright_val :
      chartExtRight ψ (angleChartMap q p) = (1 - chartPartCutoff w) * chartPartCutoff z * ψ p := by
    dsimp [chartExtRight]
    rw [angleChartMap_fst, angleChartMap_snd]
    split_ifs with hz
    · have hsin_pos : 0 < Real.sin p.2 := by
        have : 0 < Real.sin p.2 / trigNormPow q p.2 ^ ((1 : ℝ) / q) := by
          change 0 < z; linarith
        exact (div_pos_iff_of_pos_right hN_pos).mp this
      have hα_pos : 0 < p.2 := by
        by_contra hle
        have hsin_nonpos : Real.sin p.2 ≤ 0 :=
          Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hle)
            (by linarith [hα_ioo.1, Real.pi_pos])
        linarith
      have hwz : w / z = Real.tan (Real.pi / 2 - p.2) := by
        dsimp [z, w]
        rw [angleParam_def, div_div_div_cancel_right₀ hN_pos.ne', Real.tan_eq_sin_div_cos,
          Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      rw [show (angleParam q p.2).2 / (angleParam q p.2).1 = w / z from rfl, hwz,
        Real.arctan_tan (by linarith [hα_ioo.2]) (by linarith), sub_sub_cancel]
    · have hnot : z ∉ tsupport chartPartCutoff :=
        fun hm ↦ hz (tsupport_chartPartCutoff_subset hm).1
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, zero_mul]
  have hleft_val :
      chartExtLeft ψ (angleChartMap q p) =
        (1 - chartPartCutoff w) * chartPartCutoff (-z) * ψ p := by
    dsimp [chartExtLeft]
    rw [angleChartMap_fst, angleChartMap_snd]
    split_ifs with hz
    · have hsin_neg : Real.sin p.2 < 0 := by
        have : Real.sin p.2 / trigNormPow q p.2 ^ ((1 : ℝ) / q) < 0 := by
          change z < 0; linarith
        exact (div_neg_iff.mp this).elim (fun h ↦ False.elim (by linarith [h.2])) And.left
      have hα_neg : p.2 < 0 := by
        by_contra hle
        have hsin_nonneg : 0 ≤ Real.sin p.2 :=
          Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.mp hle)
            (by linarith [hα_ioo.2, Real.pi_pos])
        linarith
      have hwz : w / (-z) = Real.tan (p.2 + Real.pi / 2) := by
        dsimp [z, w]
        rw [angleParam_def, ← neg_div, div_div_div_cancel_right₀ hN_pos.ne',
          Real.tan_eq_sin_div_cos, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, div_neg]
      rw [show (angleParam q p.2).2 / -(angleParam q p.2).1 = w / (-z) from rfl, hwz,
        Real.arctan_tan (by linarith [hα_ioo.1]) (by linarith),
        show -(Real.pi / 2) + (p.2 + Real.pi / 2) = p.2 by ring]
    · have hnot : -z ∉ tsupport chartPartCutoff :=
        fun hm ↦ by linarith [(tsupport_chartPartCutoff_subset hm).1]
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, zero_mul]
  have hpq : z ^ q + w ^ q = 1 := angleParam_pow_sum hq hq0 p.2
  have hsum_one :
      chartPartCutoff w + (1 - chartPartCutoff w) * chartPartCutoff z +
        (1 - chartPartCutoff w) * chartPartCutoff (-z) = 1 := by
    by_cases hw_ge : 1 / 2 ≤ w
    · have hw_le : w ≤ 2 := by
        have hw1 : |w| ≤ 1 := le_of_pow_le_pow_left₀ hq0.ne' zero_le_one (by
          rw [hq.pow_abs, one_pow]; linarith [hq.pow_nonneg z])
        linarith [(abs_le.mp hw1).2]
      rw [chartPartCutoff_eq_one ⟨hw_ge, hw_le⟩]
      ring
    · have hw_abs : |w| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, (not_le.mp hw_ge).le⟩
      rcases hq with ⟨m, rfl⟩
      have hm1 : 1 ≤ m := by omega
      have hw_pow_le : w ^ (m + m) ≤ 1 / 4 := by
        have h1 : |w| ^ (m + m) ≤ (1 / 2 : ℝ) ^ (m + m) :=
          pow_le_pow_left₀ (abs_nonneg w) hw_abs _
        have h2 : (1 / 2 : ℝ) ^ (m + m) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        rw [← Even.pow_abs ⟨m, rfl⟩ w]
        linarith
      have hz_pow_ge : 3 / 4 ≤ z ^ (m + m) := by linarith
      have hz_gt : 1 / 2 < |z| := by
        by_contra hle
        have h1 : |z| ^ (m + m) ≤ (1 / 2 : ℝ) ^ (m + m) :=
          pow_le_pow_left₀ (abs_nonneg z) (not_lt.mp hle) _
        have h2 : (1 / 2 : ℝ) ^ (m + m) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        rw [← Even.pow_abs ⟨m, rfl⟩ z] at hz_pow_ge
        linarith
      have hz1 : |z| ≤ 1 := le_of_pow_le_pow_left₀ hq0.ne' zero_le_one (by
        rw [Even.pow_abs ⟨m, rfl⟩, one_pow]; linarith [Even.pow_nonneg ⟨m, rfl⟩ w])
      rcases le_total 0 z with hz0 | hz0
      · rw [abs_of_nonneg hz0] at hz_gt hz1
        have hρz : chartPartCutoff z = 1 := chartPartCutoff_eq_one ⟨hz_gt.le, by linarith⟩
        have hρLz : chartPartCutoff (-z) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
          linarith [(tsupport_chartPartCutoff_subset hm).1]
        rw [hρz, hρLz]; ring
      · rw [abs_of_nonpos hz0] at hz_gt hz1
        have hρz : chartPartCutoff z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
          linarith [(tsupport_chartPartCutoff_subset hm).1]
        have hρLz : chartPartCutoff (-z) = 1 := chartPartCutoff_eq_one ⟨hz_gt.le, by linarith⟩
        rw [hρz, hρLz]; ring
  rw [hmid_val, hright_val, hleft_val]
  calc chartPartCutoff w * ψ p + (1 - chartPartCutoff w) * chartPartCutoff z * ψ p +
        (1 - chartPartCutoff w) * chartPartCutoff (-z) * ψ p
      = (chartPartCutoff w + (1 - chartPartCutoff w) * chartPartCutoff z +
          (1 - chartPartCutoff w) * chartPartCutoff (-z)) * ψ p := by ring
    _ = ψ p := by rw [hsum_one, one_mul]

/-- Every `C^1` function `ψ` on `ℝ × ℝ` admits a `C^1` extension `φ` on `ℝ × ℝ × ℝ` matching
`ψ` along `angleChartMap q` on an open neighborhood of `angleBox T`. -/
theorem exists_chartTestExtension (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T : ℝ} {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∃ φ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ 1 φ ∧
      ∀ p ∈ angleBox T,
        φ (angleChartMap q p) = ψ p ∧
        liouvilleDifferential f q φ (angleChartMap q p) = fderiv ℝ ψ p (extArtField f q p) := by
  let φ : ℝ × ℝ × ℝ → ℝ := fun Y ↦ chartExtMid ψ Y + chartExtRight ψ Y + chartExtLeft ψ Y
  have hφ_cd : ContDiff ℝ 1 φ :=
    ((contDiff_chartExtMid hψ).add (contDiff_chartExtRight hψ)).add (contDiff_chartExtLeft hψ)
  let V : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.2 ∈ Ioo (-(3 * Real.pi / 4)) (3 * Real.pi / 4) ∧
      -(1 / 4 : ℝ) < (angleParam q p.2).2}
  have hV_open : IsOpen V :=
    (isOpen_Ioo.preimage continuous_snd).inter
      (isOpen_lt (continuous_const (y := -(1 / 4 : ℝ)))
        (((contDiff_snd.comp (contDiff_angleParam hq hq0)).continuous).comp continuous_snd))
  have heq_V : EqOn (φ ∘ angleChartMap q) ψ V :=
    fun p hp ↦ chartExt_sum_eq_on hq hq0 ψ hp.1 hp.2
  refine ⟨φ, hφ_cd, fun p hp ↦ ?_⟩
  have hpV : p ∈ V := by
    refine ⟨⟨by linarith [hp.2.1, Real.pi_pos], by linarith [hp.2.2, Real.pi_pos]⟩, ?_⟩
    have hm := angleParam_mem_compactStateSpace hq hq0 hp.2
    rw [mem_compactStateSpace_iff] at hm
    linarith [hm.2]
  refine ⟨heq_V hpV, ?_⟩
  have hcomp_deriv : HasDerivAt (fun s ↦ φ (angleChartMap q (artFlow f q s p)))
      (fderiv ℝ ψ p (extArtField f q p)) 0 := by
    have hd_psi : HasDerivAt (fun s ↦ ψ (artFlow f q s p))
        (fderiv ℝ ψ p (extArtField f q p)) 0 := by
      have h1 := ((hψ.differentiable one_ne_zero).differentiableAt
        (x := artFlow f q 0 p)).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_artFlow f hq hq0 0 p)
      rw [artFlow_zero] at h1
      exact h1
    have hflow_cont : Continuous (fun s ↦ artFlow f q s p) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_artFlow f hq hq0 s p).continuousAt
    have hev_s : (fun s ↦ φ (angleChartMap q (artFlow f q s p))) =ᶠ[𝓝 0]
        (fun s ↦ ψ (artFlow f q s p)) := by
      have h0 : artFlow f q 0 p ∈ V := by rw [artFlow_zero]; exact hpV
      filter_upwards [(hV_open.preimage hflow_cont).mem_nhds h0] with s hs
      exact heq_V hs
    exact hd_psi.congr_of_eventuallyEq hev_s
  have hchart_deriv : HasDerivAt (fun s ↦ angleChartMap q (artFlow f q s p))
      ((angleParam q p.2).2 ^ integrabilityExponent f.natDegree,
       MvPolynomial.eval ![(angleParam q p.2).1, (angleParam q p.2).2] (compactVectorFieldZ f q),
       MvPolynomial.eval ![(angleParam q p.2).1, (angleParam q p.2).2] (compactVectorFieldW f q))
      0 := by
    have hband0 : (artFlow f q 0 p).2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [artFlow_zero]; exact hp.2
    have ht_d0 := hasDerivAt_artFlow_fst_of_mem_Icc f hq hq0 hband0
    have hα_d0 := hasDerivAt_artFlow_snd_of_mem_Icc f hq hq0 hband0
    have hres := hasDerivAt_angleChartMap_of_artODE f hq hq0
      (t := fun s ↦ (artFlow f q s p).1) (α := fun s ↦ (artFlow f q s p).2) (θ := 0)
      ht_d0 hα_d0
    rw [artFlow_zero] at hres
    exact hres
  have hchain := ((hφ_cd.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt 0
    hchart_deriv
  have huniq := hchain.unique hcomp_deriv
  rw [artFlow_zero] at huniq
  rw [← huniq, liouvilleDifferential_def, angleChartMap_snd]
  set c1 := (angleParam q p.2).2 ^ integrabilityExponent f.natDegree
  set c2 := MvPolynomial.eval ![(angleParam q p.2).1, (angleParam q p.2).2]
    (compactVectorFieldZ f q)
  set c3 := MvPolynomial.eval ![(angleParam q p.2).1, (angleParam q p.2).2]
    (compactVectorFieldW f q)
  have hsplit : (c1, c2, c3) =
      c1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        c2 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        c3 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, mul_comm c1, mul_comm c2, mul_comm c3]

/-! ### Pulled-Back Angle Continuity Equation and Measure Concentration -/

/-- Continuity equation pulled back along `angleChartInv` to `angleBox T`. -/
theorem angle_continuity_equation {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T xMin xMax C : ℝ} (hT : 0 < T) {η₀ ν ηT : Measure (ℝ × ℝ × ℝ)}
    (hsol : IsWeightedContinuitySolution f q T xMin xMax C η₀ ν ηT)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ p, fderiv ℝ ψ p (extArtField f q p) ∂(ν.map angleChartInv) =
      (∫ p, ψ p ∂(ηT.map angleChartInv)) - ∫ p, ψ p ∂(η₀.map angleChartInv) := by
  obtain ⟨h0_prob, h1_fin, h2_fin, h0_supp, h1_supp, h2_supp, -, hcont⟩ := hsol
  obtain ⟨φ, hφ_cd, hφ_prop⟩ := exists_chartTestExtension f (T := T) hq hq0 hψ
  have hL_cont : Continuous (liouvilleDifferential f q φ) := by
    have hEq : liouvilleDifferential f q φ = fun Y : ℝ × ℝ × ℝ ↦
        fderiv ℝ φ Y (1, 0, 0) * Y.2.2 ^ integrabilityExponent f.natDegree +
          fderiv ℝ φ Y (0, 1, 0) * MvPolynomial.eval ![Y.2.1, Y.2.2] (compactVectorFieldZ f q) +
          fderiv ℝ φ Y (0, 0, 1) * MvPolynomial.eval ![Y.2.1, Y.2.2] (compactVectorFieldW f q) :=
      funext fun Y ↦ liouvilleDifferential_def f q φ Y
    rw [hEq]
    have hfd : Continuous (fderiv ℝ φ) := hφ_cd.continuous_fderiv one_ne_zero
    have hp : Continuous (fun Y : ℝ × ℝ × ℝ ↦ (![Y.2.1, Y.2.2] : Fin 2 → ℝ)) :=
      continuous_pi fun i ↦ Fin.cases continuous_snd.fst
        (fun j ↦ Fin.cases continuous_snd.snd (fun k ↦ Fin.elim0 k) j) i
    have hmvp : ∀ Q : MvPolynomial (Fin 2) ℝ, Continuous (fun p ↦ MvPolynomial.eval p Q) :=
      fun Q ↦ by simp_rw [MvPolynomial.eval_eq]; fun_prop
    exact (((hfd.clm_apply continuous_const).mul (continuous_snd.snd.pow _)).add
      ((hfd.clm_apply continuous_const).mul ((hmvp _).comp hp))).add
      ((hfd.clm_apply continuous_const).mul ((hmvp _).comp hp))
  have hψ_d_cont : Continuous (fun p ↦ fderiv ℝ ψ p (extArtField f q p)) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply (contDiff_extArtField f hq hq0).continuous
  have h0_supp' : η₀ (compactSpaceTime q T)ᶜ = 0 := by
    refine measure_mono_null (compl_subset_compl.mpr fun Y hY ↦ ?_) h0_supp
    rw [mem_compactInitialSpaceTime_iff] at hY
    rw [mem_compactSpaceTime_iff]
    exact ⟨⟨by linarith [hY.1], by linarith [hY.1, hT]⟩, hY.2.1⟩
  have hmap_int : ∀ (μ : Measure (ℝ × ℝ × ℝ)), IsFiniteMeasure μ →
      μ (compactSpaceTime q T)ᶜ = 0 →
      ∀ (g₁ : ℝ × ℝ × ℝ → ℝ) (g₂ : ℝ × ℝ → ℝ),
        Continuous g₁ → Continuous g₂ →
        (∀ p ∈ angleBox T, g₁ (angleChartMap q p) = g₂ p) →
        ∫ p, g₂ p ∂(μ.map angleChartInv) = ∫ Y, g₁ Y ∂μ := by
    intro μ _ hsupp g₁ g₂ _ hg₂ hag
    rw [integral_map measurable_angleChartInv.aemeasurable hg₂.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hsupp] with Y hY
    have hY' : Y ∈ compactSpaceTime q T := hY
    rw [← hag (angleChartInv Y) (angleChartInv_mem hY'), angleChartMap_angleChartInv hq hq0 hY']
  rw [hmap_int ν h1_fin h1_supp (liouvilleDifferential f q φ)
        (fun p ↦ fderiv ℝ ψ p (extArtField f q p)) hL_cont hψ_d_cont
        (fun p hp ↦ (hφ_prop p hp).2),
      hmap_int ηT h2_fin h2_supp φ ψ hφ_cd.continuous hψ.continuous
        (fun p hp ↦ (hφ_prop p hp).1),
      hmap_int η₀ inferInstance h0_supp' φ ψ hφ_cd.continuous hψ.continuous
        (fun p hp ↦ (hφ_prop p hp).1)]
  exact hcont φ hφ_cd

/-- Reachable set `ℛ_α` in `angleBox T` starting from `{0} × initialAngleSet q xMin xMax`
within artificial time `S`. -/
noncomputable def reachableAngleSet (f : ℝ[X]) (q : ℕ) (T xMin xMax S : ℝ) : Set (ℝ × ℝ) :=
  ((fun u : ℝ × (ℝ × ℝ) ↦ artFlow f q u.1 u.2) ''
    (Icc 0 S ×ˢ ({(0 : ℝ)} ×ˢ initialAngleSet q xMin xMax))) ∩ angleBox T

/-- **Equation (14) (`eq:superposition_concentration`)**: the pulled-back occupation and terminal
measures assign zero mass outside the compact reachable set `reachableAngleSet f q T xMin xMax S`.
-/
theorem superposition_concentration {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T xMin xMax C S : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hCS : C < S)
    (hexit : ∀ p ∈ angleBox T, artFlow f q S p ∉ angleBox T)
    {η₀ ν ηT : Measure (ℝ × ℝ × ℝ)}
    (hsol : IsWeightedContinuitySolution f q T xMin xMax C η₀ ν ηT) :
    IsCompact (reachableAngleSet f q T xMin xMax S) ∧
      (ν.map angleChartInv) (angleBox T \ reachableAngleSet f q T xMin xMax S) = 0 ∧
      (ηT.map angleChartInv) (angleBox T \ reachableAngleSet f q T xMin xMax S) = 0 := by
  have hS_pos : 0 < S := lt_of_le_of_lt hC hCS
  let m₀ : Measure (ℝ × ℝ) := η₀.map angleChartInv
  let mν : Measure (ℝ × ℝ) := ν.map angleChartInv
  let mT : Measure (ℝ × ℝ) := ηT.map angleChartInv
  obtain ⟨hI0_comp, hI0_sub⟩ := initialAngleSet_isCompact_and_subset hq hq0 xMin xMax
  let K₀_α : Set (ℝ × ℝ) := {(0 : ℝ)} ×ˢ initialAngleSet q xMin xMax
  have hK₀_comp : IsCompact K₀_α := isCompact_singleton.prod hI0_comp
  have hflow_cont : Continuous (fun u : ℝ × (ℝ × ℝ) ↦ artFlow f q u.1 u.2) :=
    (contDiff_artFlow f hq hq0).continuous.comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd)))
  let Q_α : Set (ℝ × ℝ) :=
    (fun u : ℝ × (ℝ × ℝ) ↦ artFlow f q u.1 u.2) '' (Icc 0 S ×ˢ K₀_α)
  have hQ_comp : IsCompact Q_α := (isCompact_Icc.prod hK₀_comp).image hflow_cont
  have hB_comp : IsCompact (angleBox T) := isCompact_Icc.prod isCompact_Icc
  have hR_comp : IsCompact (reachableAngleSet f q T xMin xMax S) := hQ_comp.inter hB_comp
  have hExit_comp : IsCompact (artFlow f q S '' angleBox T) :=
    hB_comp.image (hflow_cont.comp (continuous_const.prodMk continuous_id))
  have hm₀_supp : m₀ K₀_αᶜ = 0 := by
    dsimp [m₀]
    rw [Measure.map_apply measurable_angleChartInv (hK₀_comp.isClosed.isOpen_compl.measurableSet)]
    refine measure_mono_null (fun Y hY ↦ ?_) hsol.2.2.2.1
    intro hinit
    rw [mem_compactInitialSpaceTime_iff] at hinit
    apply hY
    refine ⟨?_, ⟨Y.2, hinit.2, (angleChartInv_snd Y).symm⟩⟩
    rw [angleChartInv_fst, mem_singleton_iff]
    exact hinit.1
  have hmν_supp : mν (angleBox T)ᶜ = 0 := by
    dsimp [mν]
    rw [Measure.map_apply measurable_angleChartInv (hB_comp.isClosed.isOpen_compl.measurableSet)]
    refine measure_mono_null (fun Y hY ↦ ?_) hsol.2.2.2.2.1
    intro hst
    exact hY (angleChartInv_mem hst)
  have hmT_supp : mT (angleBox T)ᶜ = 0 := by
    dsimp [mT]
    rw [Measure.map_apply measurable_angleChartInv (hB_comp.isClosed.isOpen_compl.measurableSet)]
    refine measure_mono_null (fun Y hY ↦ ?_) hsol.2.2.2.2.2.1
    intro hst
    exact hY (angleChartInv_mem hst)
  have _h1_fin : IsFiniteMeasure ν := hsol.2.1
  have _h2_fin : IsFiniteMeasure ηT := hsol.2.2.1
  have hmν_fin : IsFiniteMeasure mν := Measure.isFiniteMeasure_map _ _
  have hmT_fin : IsFiniteMeasure mT := Measure.isFiniteMeasure_map _ _
  let U_null : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | ∃ r > 0, mν (Metric.ball p r) = 0 ∧ mT (Metric.ball p r) = 0}
  have hU_open : IsOpen U_null := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨r, hr, h1, h2⟩
    refine Filter.mem_of_superset (Metric.ball_mem_nhds p hr) fun y hy ↦ ?_
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy
    exact ⟨δ, hδ, measure_mono_null hsub h1, measure_mono_null hsub h2⟩
  have hsub_null : angleBox T \ reachableAngleSet f q T xMin xMax S ⊆ U_null := by
    rintro pStar ⟨hpB, hpNotR⟩
    have hpNotQ : pStar ∉ Q_α := fun hpQ ↦ hpNotR ⟨hpQ, hpB⟩
    have hpNotEx : pStar ∉ artFlow f q S '' angleBox T := by
      rintro ⟨p₀, hp₀, rfl⟩
      exact hexit p₀ hp₀ hpB
    have hK_avoid_closed : IsClosed (Q_α ∪ artFlow f q S '' angleBox T) :=
      (hQ_comp.union hExit_comp).isClosed
    have hp_compl : pStar ∈ (Q_α ∪ artFlow f q S '' angleBox T)ᶜ :=
      fun h ↦ h.elim hpNotQ hpNotEx
    obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hK_avoid_closed.isOpen_compl pStar hp_compl
    let bump : ContDiffBump pStar := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    let h : ℝ × ℝ → ℝ := bump
    have hh_cd : ContDiff ℝ ∞ h := bump.contDiff
    have hh_nonneg : ∀ p, 0 ≤ h p := fun p ↦ bump.nonneg
    have hh_one : h pStar = 1 :=
      bump.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
    have hh_avoid : ∀ p ∈ Q_α ∪ artFlow f q S '' angleBox T, h p = 0 := by
      intro p hp
      by_contra hne
      have hmem_supp : p ∈ Function.support h := Function.mem_support.mpr hne
      rw [bump.support_eq] at hmem_supp
      exact hball_sub hmem_supp hp
    let G : ℝ → (ℝ × ℝ) → ℝ := fun θ p ↦ h (artFlow f q θ p)
    have hG_cd : ContDiff ℝ ∞ (fun u : ℝ × (ℝ × ℝ) ↦ G u.1 u.2) :=
      hh_cd.comp ((contDiff_artFlow f hq hq0).comp
        (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
          (contDiff_snd.comp contDiff_snd))))
    let ψ : ℝ × ℝ → ℝ := fun p ↦ ∫ θ in (0 : ℝ)..S, G θ p
    have hψ_cd : ContDiff ℝ 1 ψ := by
      rw [contDiff_one_iff_fderiv]
      let fd_inr : ℝ × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ := fun u ↦
        (fderiv ℝ (fun v : ℝ × (ℝ × ℝ) ↦ G v.1 v.2) u).comp
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
      have hfd_inr_cont : Continuous fd_inr :=
        (hG_cd.continuous_fderiv (by simp)).clm_comp continuous_const
      have hfd_slice : ∀ (θ : ℝ) (p : ℝ × ℝ), fderiv ℝ (G θ) p = fd_inr (θ, p) := by
        intro θ p
        have htot : HasFDerivAt (fun w : ℝ × (ℝ × ℝ) ↦ G w.1 w.2)
            (fderiv ℝ (fun w : ℝ × (ℝ × ℝ) ↦ G w.1 w.2) (θ, p)) (θ, p) :=
          ((hG_cd.differentiable (by simp)).differentiableAt (x := (θ, p))).hasFDerivAt
        have hinr : HasFDerivAt (fun x : ℝ × ℝ ↦ (θ, x))
            (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) p :=
          (hasFDerivAt_const θ p).prodMk (hasFDerivAt_id p)
        exact (htot.comp p hinr).fderiv
      have hder_cont : Continuous (fun u : ℝ × (ℝ × ℝ) ↦ ‖fderiv ℝ (G u.1) u.2‖) := by
        have heq : (fun u : ℝ × (ℝ × ℝ) ↦ ‖fderiv ℝ (G u.1) u.2‖) =
            fun u ↦ ‖fd_inr u‖ := funext fun u ↦ by rw [hfd_slice]
        rw [heq]
        exact continuous_norm.comp hfd_inr_cont
      have hm_fd : ∀ p, Continuous (fun θ ↦ fderiv ℝ (G θ) p) := by
        intro p
        have heq : (fun θ ↦ fderiv ℝ (G θ) p) = fun θ ↦ fd_inr (θ, p) :=
          funext fun θ ↦ hfd_slice θ p
        rw [heq]
        exact hfd_inr_cont.comp (continuous_id.prodMk continuous_const)
      have hhas : ∀ p : ℝ × ℝ, HasFDerivAt ψ (∫ θ in Ioc 0 S, fderiv ℝ (G θ) p) p := by
        intro p₀
        have hbox_comp : IsCompact (Icc 0 S ×ˢ Metric.closedBall p₀ 1) :=
          isCompact_Icc.prod (isCompact_closedBall p₀ 1)
        obtain ⟨M, hM⟩ := hbox_comp.exists_bound_of_continuousOn hder_cont.continuousOn
        have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
          (μ := volume.restrict (Ioc 0 S))
          (F := fun p θ ↦ G θ p) (F' := fun p θ ↦ fderiv ℝ (G θ) p) (x₀ := p₀)
          (Metric.ball_mem_nhds p₀ zero_lt_one)
          (Eventually.of_forall fun p ↦
            ((hG_cd.comp (contDiff_id.prodMk contDiff_const)).continuous).aestronglyMeasurable)
          ((hG_cd.comp (contDiff_id.prodMk contDiff_const)).continuous.integrableOn_Ioc)
          (hm_fd p₀).aestronglyMeasurable
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ p hp
            have hbound := hM (θ, p) ⟨Ioc_subset_Icc_self hθ, Metric.ball_subset_closedBall hp⟩
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hbound
            exact hbound)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (Eventually.of_forall fun θ p _ ↦
            ((hG_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
              p).hasFDerivAt)
        have hψ_eq : (fun p ↦ ∫ θ in Ioc 0 S, G θ p) = ψ := funext fun p ↦ by
          dsimp [ψ]
          rw [intervalIntegral.integral_of_le hS_pos.le]
        rwa [hψ_eq] at hres
      refine ⟨fun p ↦ (hhas p).differentiableAt, ?_⟩
      have heq_fd : fderiv ℝ ψ = fun p ↦ ∫ θ in Ioc 0 S, fderiv ℝ (G θ) p :=
        funext fun p ↦ (hhas p).fderiv
      rw [heq_fd, continuous_iff_continuousAt]
      intro p₀
      have hbox_comp : IsCompact (Icc 0 S ×ˢ Metric.closedBall p₀ 1) :=
        isCompact_Icc.prod (isCompact_closedBall p₀ 1)
      obtain ⟨M, hM⟩ := hbox_comp.exists_bound_of_continuousOn hder_cont.continuousOn
      refine continuousAt_of_dominated (μ := volume.restrict (Ioc 0 S))
        (bound := fun _ ↦ M) (Eventually.of_forall fun p ↦ (hm_fd p).aestronglyMeasurable) ?_
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        have hbound := hM (θ, p) ⟨Ioc_subset_Icc_self hθ, Metric.ball_subset_closedBall hp⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hbound
        exact hbound
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
        have hfd_p : Continuous (fun p ↦ fderiv ℝ (G θ) p) := by
          have heq : (fun p ↦ fderiv ℝ (G θ) p) = fun p ↦ fd_inr (θ, p) :=
            funext fun p ↦ hfd_slice θ p
          rw [heq]
          exact hfd_inr_cont.comp (continuous_const.prodMk continuous_id)
        exact hfd_p.continuousAt
    have hψ_nonneg : ∀ p, 0 ≤ ψ p := fun p ↦
      intervalIntegral.integral_nonneg hS_pos.le fun θ _ ↦ hh_nonneg _
    have hψ_zero_init : ∀ p ∈ K₀_α, ψ p = 0 := fun p hp ↦ by
      dsimp [ψ]
      have hcongr : ∫ θ in (0 : ℝ)..S, G θ p = ∫ _ in (0 : ℝ)..S, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        have hθ_icc : θ ∈ Icc 0 S := by
          rw [uIcc_of_le hS_pos.le] at hθ
          exact hθ
        exact hh_avoid _ (Or.inl ⟨(θ, p), ⟨hθ_icc, hp⟩, rfl⟩)
      rw [hcongr, intervalIntegral.integral_zero]
    have hψ_liouv : ∀ p ∈ angleBox T, fderiv ℝ ψ p (extArtField f q p) = -h p := by
      intro p hp
      have hd_flow : HasDerivAt (fun s ↦ ψ (artFlow f q s p))
          (fderiv ℝ ψ p (extArtField f q p)) 0 := by
        have h1 :=
          ((hψ_cd.differentiable one_ne_zero (artFlow f q 0 p)).hasFDerivAt).comp_hasDerivAt 0
            (hasDerivAt_artFlow f hq hq0 0 p)
        rw [artFlow_zero] at h1
        exact h1
      have hshift : (fun s ↦ ψ (artFlow f q s p)) =
          fun s ↦ (∫ u in (0 : ℝ)..(S + s), G u p) - ∫ u in (0 : ℝ)..s, G u p := by
        ext s
        dsimp [ψ, G]
        have hcomp_add : (fun θ ↦ h (artFlow f q θ (artFlow f q s p))) =
            fun θ ↦ h (artFlow f q (θ + s) p) := funext fun θ ↦ by
          rw [← artFlow_add f hq hq0]
        rw [hcomp_add, intervalIntegral.integral_comp_add_right (fun u ↦ h (artFlow f q u p)) s,
          zero_add]
        have hint_c : IntervalIntegrable (fun u ↦ h (artFlow f q u p)) volume 0 s :=
          ((hG_cd.comp (contDiff_id.prodMk contDiff_const)).continuous).intervalIntegrable _ _
        have hint_c2 : IntervalIntegrable (fun u ↦ h (artFlow f q u p)) volume s (S + s) :=
          ((hG_cd.comp (contDiff_id.prodMk contDiff_const)).continuous).intervalIntegrable _ _
        linarith [intervalIntegral.integral_add_adjacent_intervals hint_c hint_c2]
      have hg_cont : Continuous (fun u ↦ G u p) :=
        (hG_cd.comp (contDiff_id.prodMk contDiff_const)).continuous
      have hd1 : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..(S + s), G u p) (G S p) 0 := by
        have h1 := intervalIntegral.integral_hasDerivAt_right
          (hg_cont.intervalIntegrable 0 (S + 0))
          (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
        have h2 := h1.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add S)
        simpa [Function.comp_def] using h2
      have hd2 : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, G u p) (G 0 p) 0 :=
        intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 0)
          (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
      have hd_sub := hd1.sub hd2
      change HasDerivAt (fun s ↦ (∫ u in (0 : ℝ)..(S + s), G u p) - ∫ u in (0 : ℝ)..s, G u p)
        (G S p - G 0 p) 0 at hd_sub
      rw [← hshift] at hd_sub
      have heq_d := hd_flow.unique hd_sub
      have hGS : G S p = 0 := hh_avoid _ (Or.inr ⟨p, hp, rfl⟩)
      have hG0 : G 0 p = h p := by simp [G, artFlow_zero]
      linarith
    have hcont_ψ := angle_continuity_equation hq hq0 hT hsol hψ_cd
    have hint_m0 : ∫ p, ψ p ∂m₀ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_iff.mpr hm₀_supp] with p hp
      exact hψ_zero_init p hp
    have hint_mν : ∫ p, fderiv ℝ ψ p (extArtField f q p) ∂mν = -∫ p, h p ∂mν := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hmν_supp] with p hp
      exact hψ_liouv p hp
    rw [hint_m0, sub_zero, hint_mν] at hcont_ψ
    have h1_nn : 0 ≤ ∫ p, h p ∂mν := integral_nonneg hh_nonneg
    have h2_nn : 0 ≤ ∫ p, ψ p ∂mT := integral_nonneg hψ_nonneg
    have h1_zero : ∫ p, h p ∂mν = 0 := by linarith
    have h2_zero : ∫ p, ψ p ∂mT = 0 := by linarith
    have hψ_pos : 0 < ψ pStar := by
      dsimp [ψ]
      rw [intervalIntegral.integral_of_le hS_pos.le]
      have hcont_G0 : Continuous (fun θ ↦ G θ pStar) :=
        hG_cd.continuous.comp (continuous_id.prodMk continuous_const)
      refine (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun θ ↦ hh_nonneg _)
        hcont_G0.integrableOn_Ioc).mpr ?_
      have hG0_pos : 0 < G 0 pStar := by simp [G, artFlow_zero, hh_one]
      obtain ⟨δ₀, hδ₀, hball0⟩ := Metric.isOpen_iff.mp
        (isOpen_lt continuous_const hcont_G0) 0 hG0_pos
      have hsub_ioc : Ioo 0 (min S δ₀) ⊆
          Function.support (fun θ ↦ h (artFlow f q θ pStar)) := by
        intro θ hθ
        exact Function.mem_support.mpr (ne_of_gt (hball0 (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ.1]
          exact lt_of_lt_of_le hθ.2 (min_le_right _ _))))
      have hvol_pos : 0 < (volume.restrict (Ioc 0 S)) (Ioo 0 (min S δ₀)) := by
        rw [Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (min_le_left _ _))),
          Real.volume_Ioo, sub_zero]
        exact ENNReal.ofReal_pos.mpr (lt_min hS_pos hδ₀)
      exact lt_of_lt_of_le hvol_pos (measure_mono hsub_ioc)
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp
      (isOpen_lt continuous_const hh_cd.continuous) pStar (by linarith : (1 / 2 : ℝ) < h pStar)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.mp
      (isOpen_lt continuous_const hψ_cd.continuous) pStar
      (half_lt_self hψ_pos)
    let δ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
    refine ⟨δ, hδ_pos, ?_, ?_⟩
    · have hmeas_le := mul_meas_ge_le_integral_of_nonneg (μ := mν)
        (Eventually.of_forall hh_nonneg) (hh_cd.continuous.integrable_of_hasCompactSupport
          (by
            rw [hasCompactSupport_def, bump.support_eq]
            exact (isCompact_closedBall pStar r).of_isClosed_subset isClosed_closure
              (Metric.isClosed_closedBall.closure_subset_iff.mpr Metric.ball_subset_closedBall)))
        (1 / 2 : ℝ)
      rw [h1_zero] at hmeas_le
      have hsub_ge : Metric.ball pStar δ ⊆ {p | 1 / 2 ≤ h p} := fun p hp ↦
        (hb₁ (Metric.ball_subset_ball (min_le_left _ _) hp)).le
      have hreal_zero : mν.real {p | 1 / 2 ≤ h p} = 0 :=
        le_antisymm (by linarith) measureReal_nonneg
      have hzero_ge : mν {p | 1 / 2 ≤ h p} = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal_zero
        exact hreal_zero.resolve_right (measure_ne_top _ _)
      exact measure_mono_null hsub_ge hzero_ge
    · have hmeas_le := mul_meas_ge_le_integral_of_nonneg (μ := mT)
        (Eventually.of_forall hψ_nonneg)
        (Integrable.of_bound hψ_cd.continuous.aestronglyMeasurable
          (∫ θ in (0 : ℝ)..S, (1 : ℝ)) (Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nonneg p)]
            dsimp [ψ]
            exact intervalIntegral.integral_mono_on hS_pos.le
              ((hG_cd.comp (contDiff_id.prodMk contDiff_const)).continuous.intervalIntegrable _ _)
              (intervalIntegrable_const) fun θ _ ↦ bump.le_one))
        (ψ pStar / 2)
      rw [h2_zero] at hmeas_le
      have hsub_ge : Metric.ball pStar δ ⊆ {p | ψ pStar / 2 ≤ ψ p} := fun p hp ↦
        (hb₂ (Metric.ball_subset_ball (min_le_right _ _) hp)).le
      have hreal_zero : mT.real {p | ψ pStar / 2 ≤ ψ p} = 0 :=
        le_antisymm (by nlinarith) measureReal_nonneg
      have hzero_ge : mT {p | ψ pStar / 2 ≤ ψ p} = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal_zero
        exact hreal_zero.resolve_right (measure_ne_top _ _)
      exact measure_mono_null hsub_ge hzero_ge
  let balls := {B : Set (ℝ × ℝ) | IsOpen B ∧ mν B = 0 ∧ mT B = 0}
  have hcov_balls : U_null ⊆ ⋃ B ∈ balls, B := by
    rintro p ⟨r, hr, h1, h2⟩
    exact mem_iUnion₂.mpr ⟨Metric.ball p r, ⟨Metric.isOpen_ball, h1, h2⟩, Metric.mem_ball_self hr⟩
  obtain ⟨F_cov, hF_count, hF_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun B : balls ↦ (B : Set (ℝ × ℝ)))
      (fun B ↦ B.2.1)
  have hU_null_meas : mν U_null = 0 ∧ mT U_null = 0 := by
    have hsub_U : U_null ⊆ ⋃ B ∈ F_cov, (B : Set (ℝ × ℝ)) := by
      rw [hF_eq]
      intro p hp
      obtain ⟨B, hB, hpB⟩ := mem_iUnion₂.mp (hcov_balls hp)
      exact mem_iUnion.mpr ⟨⟨B, hB⟩, hpB⟩
    refine ⟨measure_mono_null hsub_U ((measure_biUnion_null_iff hF_count).mpr fun B _ ↦ B.2.2.1),
            measure_mono_null hsub_U ((measure_biUnion_null_iff hF_count).mpr fun B _ ↦ B.2.2.2)⟩
  exact ⟨hR_comp, measure_mono_null hsub_null hU_null_meas.1,
    measure_mono_null hsub_null hU_null_meas.2⟩

/-! ### Characteristic Coordinates `(B, Θ)` via the Inverse Function Theorem -/

/-- The characteristic domain
`𝒟_α = {(α₀, θ) ∈ initialAngleSet × [0, S] : Φ_θ(0, α₀) ∈ angleBox T}`. -/
noncomputable def characteristicAngleDomain (f : ℝ[X]) (q : ℕ) (T xMin xMax S : ℝ) :
    Set (ℝ × ℝ) :=
  {u ∈ initialAngleSet q xMin xMax ×ˢ Icc 0 S | artFlow f q u.2 (0, u.1) ∈ angleBox T}

/-- **Characteristic coordinates (`eq:superposition_characteristic_coords`)**: the flow map
`F_char(α₀, θ) = artFlow f q θ (0, α₀)` restricts to a bijection from `characteristicAngleDomain`
onto `reachableAngleSet`, and admits a `C^1` inverse `F_inv = (B, Θ)` on an open neighborhood `U`
of `reachableAngleSet` satisfying `fderiv ℝ F_inv p (extArtField f q p) = (0, 1)` on
`reachableAngleSet`. -/
theorem exists_characteristic_inverse (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T xMin xMax S : ℝ} (hT : 0 < T) :
    ∃ (U : Set (ℝ × ℝ)) (F_inv : ℝ × ℝ → ℝ × ℝ),
      IsOpen U ∧
      reachableAngleSet f q T xMin xMax S ⊆ U ∧
      Measurable F_inv ∧
      ContDiffOn ℝ 1 F_inv U ∧
      (∀ u ∈ characteristicAngleDomain f q T xMin xMax S,
        artFlow f q u.2 (0, u.1) ∈ U ∧ F_inv (artFlow f q u.2 (0, u.1)) = u) ∧
      (∀ p ∈ reachableAngleSet f q T xMin xMax S,
        F_inv p ∈ characteristicAngleDomain f q T xMin xMax S ∧
        artFlow f q (F_inv p).2 (0, (F_inv p).1) = p ∧
        fderiv ℝ F_inv p (extArtField f q p) = (0, 1)) := by
  let D_α := characteristicAngleDomain f q T xMin xMax S
  let R_α := reachableAngleSet f q T xMin xMax S
  let F_char : ℝ × ℝ → ℝ × ℝ := fun u ↦ artFlow f q u.2 (0, u.1)
  have hF_cd : ContDiff ℝ ∞ F_char :=
    (contDiff_artFlow f hq hq0).comp
      (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst))
  obtain ⟨hI0_comp, hI0_sub⟩ := initialAngleSet_isCompact_and_subset hq hq0 xMin xMax
  have hB_comp : IsCompact (angleBox T) := isCompact_Icc.prod isCompact_Icc
  have hD_comp : IsCompact D_α :=
    (hI0_comp.prod isCompact_Icc).inter_right (hB_comp.isClosed.preimage hF_cd.continuous)
  have hF_image : F_char '' D_α = R_α := by
    ext p
    simp only [D_α, R_α, F_char, characteristicAngleDomain, reachableAngleSet, mem_image,
      mem_ofPred_eq, mem_prod, mem_inter_iff]
    constructor
    · rintro ⟨⟨α₀, θ⟩, ⟨⟨hα₀, hθ⟩, hpB⟩, rfl⟩
      exact ⟨⟨(θ, (0, α₀)), ⟨hθ, ⟨rfl, hα₀⟩⟩, rfl⟩, hpB⟩
    · rintro ⟨⟨⟨θ, ⟨t₀, α₀⟩⟩, ⟨hθ, ⟨ht₀, hα₀⟩⟩, rfl⟩, hpB⟩
      subst ht₀
      exact ⟨(α₀, θ), ⟨⟨hα₀, hθ⟩, hpB⟩, rfl⟩
  have hD_traj : ∀ u ∈ D_α, ∀ s ∈ Icc 0 u.2, artFlow f q s (0, u.1) ∈ angleBox T := by
    rintro ⟨α₀, θ⟩ ⟨⟨hα₀, hθ⟩, hpB⟩ s hs
    have h0_mem : (0, α₀) ∈ angleBox T :=
      ⟨⟨le_rfl, hT.le⟩, ⟨(hI0_sub hα₀).1.le, (hI0_sub hα₀).2.le⟩⟩
    by_contra hnot
    exact artFlow_nonreturn f hq hq0 hT h0_mem hs.1 hs.2 hnot hpB
  have hF_injOn : Set.InjOn F_char D_α := by
    rintro ⟨α₁, θ₁⟩ hu₁ ⟨α₂, θ₂⟩ hu₂ heq
    obtain ⟨hα, hθ⟩ := artFlow_characteristic_injective f hq hq0 hT
      (hI0_sub hu₁.1.1) (hI0_sub hu₂.1.1) hu₁.1.2.1 hu₂.1.2.1
      (hD_traj (α₁, θ₁) hu₁) (hD_traj (α₂, θ₂) hu₂) heq
    exact Prod.ext hα hθ
  by_cases hD_empty : D_α = ∅
  · have hR_empty : R_α = ∅ := by rw [← hF_image, hD_empty, image_empty]
    refine ⟨∅, fun _ ↦ (0, 0), isOpen_empty,
      by change R_α ⊆ ∅; rw [hR_empty],
      measurable_const, contDiffOn_empty,
      fun u hu ↦ by change u ∈ D_α at hu; rw [hD_empty] at hu; exact False.elim hu,
      fun p hp ↦ by change p ∈ R_α at hp; rw [hR_empty] at hp; exact False.elim hp⟩
  have hD_ne : D_α.Nonempty := nonempty_iff_ne_empty.mpr hD_empty
  have hloc : ∀ u ∈ D_α, ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (r : ℝ),
      0 < r ∧ Metric.closedBall u r ⊆ e.source ∧
      (∀ x ∈ e.source, e x = F_char x) ∧
      ContDiffOn ℝ 1 e.symm e.target := by
    intro u hu
    have hbij := artFlow_characteristic_fderiv_bijective f hq hq0 (θ := u.2) (hI0_sub hu.1.1)
    let eLin : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ F_char u)
        (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    have hstrict := (hF_cd.contDiffAt (x := u)).hasStrictFDerivAt_fderiv (by simp)
    have hlin_eq : (eLin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ F_char u :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    have hstrict_e : HasStrictFDerivAt F_char (eLin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) u :=
      hlin_eq ▸ hstrict
    let e := hstrict_e.toOpenPartialHomeomorph F_char
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.mp e.open_source u hstrict_e.mem_toOpenPartialHomeomorph_source
    refine ⟨e, r / 2, half_pos hr, ?_, fun _ _ ↦ rfl, ?_⟩
    · exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
    · exact hstrict_e.contDiffOn_toOpenPartialHomeomorph_symm (n := 1)
        ((hF_cd.of_le (by simp)).contDiffOn)
  choose e_of r_of hr_pos hball_sub he_toFun he_symm_cd using hloc
  classical
  let covSet : ℝ × ℝ → Set (ℝ × ℝ) := fun u ↦
    if hu : u ∈ D_α then Metric.ball u (r_of u hu) else ∅
  obtain ⟨F_raw, hF_raw_cov⟩ :=
    hD_comp.elim_finite_subcover (fun u ↦ covSet u)
      (fun u ↦ by
        dsimp [covSet]
        split_ifs
        · exact Metric.isOpen_ball
        · exact isOpen_empty)
      (fun u hu ↦ mem_iUnion.mpr
        ⟨u, by dsimp [covSet]; rw [dite_eq_left hu]; exact Metric.mem_ball_self (hr_pos u hu)⟩)
  let F_fin : Finset (ℝ × ℝ) := F_raw.filter (· ∈ D_α)
  have hF_fin_sub : ∀ u ∈ F_fin, u ∈ D_α := fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hF_fin_cov : D_α ⊆ ⋃ u ∈ F_fin, covSet u := by
    intro u hu
    obtain ⟨v, hv_raw, huv⟩ := mem_iUnion₂.mp (hF_raw_cov hu)
    by_cases hvD : v ∈ D_α
    · exact mem_iUnion₂.mpr ⟨v, Finset.mem_filter.mpr ⟨hv_raw, hvD⟩, huv⟩
    · dsimp [covSet] at huv
      rw [dite_eq_right hvD] at huv
      exact False.elim huv
  let W₀ : Set (ℝ × ℝ) := ⋃ u ∈ F_fin, covSet u
  have hW₀_open : IsOpen W₀ := isOpen_biUnion fun u _ ↦ by
    dsimp [covSet]
    split_ifs
    · exact Metric.isOpen_ball
    · exact isOpen_empty
  have hD_sub_W₀ : D_α ⊆ W₀ := hF_fin_cov
  have hW₀_clos_comp : IsCompact (closure W₀) := by
    let K_union : Set (ℝ × ℝ) :=
      ⋃ u ∈ F_fin, if hu : u ∈ D_α then Metric.closedBall u (r_of u hu) else ∅
    have hK_comp : IsCompact K_union := F_fin.isCompact_biUnion fun u _ ↦ by
      split_ifs
      · exact isCompact_closedBall _ _
      · exact isCompact_empty
    have hW₀_sub_K : W₀ ⊆ K_union := iUnion₂_mono fun u _ ↦ by
      dsimp [covSet]
      split_ifs
      · exact Metric.ball_subset_closedBall
      · exact Subset.rfl
    exact hK_comp.of_isClosed_subset isClosed_closure
      (hK_comp.isClosed.closure_subset_iff.mpr hW₀_sub_K)
  have hex_delta : ∃ δ > 0, Set.InjOn F_char {u ∈ W₀ | Metric.infDist u D_α < δ} := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ x y : ℝ × ℝ,
        x ∈ W₀ ∧ Metric.infDist x D_α < 1 / ((n : ℝ) + 1) ∧
        y ∈ W₀ ∧ Metric.infDist y D_α < 1 / ((n : ℝ) + 1) ∧
        F_char x = F_char y ∧ x ≠ y := by
      intro n
      have h1 := hno (1 / ((n : ℝ) + 1)) (by positivity)
      rw [Set.InjOn] at h1
      push Not at h1
      obtain ⟨x, hx, y, hy, heq, hne⟩ := h1
      exact ⟨x, y, hx.1, hx.2, hy.1, hy.2, heq, hne⟩
    choose x y hxW hxD hyW hyD heq_xy hne_xy using hseq
    obtain ⟨xStar, hxStar_clos, φ, hφ_mono, hx_lim⟩ :=
      hW₀_clos_comp.tendsto_subseq fun n ↦ subset_closure (hxW n)
    obtain ⟨yStar, hyStar_clos, ψ, hψ_mono, hy_lim⟩ :=
      hW₀_clos_comp.tendsto_subseq fun n ↦ subset_closure (hyW (φ n))
    let idx := φ ∘ ψ
    have hx_lim' : Tendsto (fun n ↦ x (idx n)) atTop (𝓝 xStar) :=
      hx_lim.comp hψ_mono.tendsto_atTop
    have hy_lim' : Tendsto (fun n ↦ y (idx n)) atTop (𝓝 yStar) := hy_lim
    have hinf_zero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((idx n : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h1.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have hxStar_D : xStar ∈ D_α := by
      rw [hD_comp.isClosed.mem_iff_infDist_zero hD_ne]
      refine le_antisymm ?_ Metric.infDist_nonneg
      have hcont_d : Tendsto (fun n ↦ Metric.infDist (x (idx n)) D_α) atTop
          (𝓝 (Metric.infDist xStar D_α)) :=
        (Metric.continuous_infDist_pt D_α).continuousAt.tendsto.comp hx_lim'
      exact le_of_tendsto_of_tendsto hcont_d hinf_zero
        (Eventually.of_forall fun n ↦ (hxD (idx n)).le)
    have hyStar_D : yStar ∈ D_α := by
      rw [hD_comp.isClosed.mem_iff_infDist_zero hD_ne]
      refine le_antisymm ?_ Metric.infDist_nonneg
      have hcont_d : Tendsto (fun n ↦ Metric.infDist (y (idx n)) D_α) atTop
          (𝓝 (Metric.infDist yStar D_α)) :=
        (Metric.continuous_infDist_pt D_α).continuousAt.tendsto.comp hy_lim'
      exact le_of_tendsto_of_tendsto hcont_d hinf_zero
        (Eventually.of_forall fun n ↦ (hyD (idx n)).le)
    have hF_eq_star : F_char xStar = F_char yStar := by
      have h1 := (hF_cd.continuous.continuousAt.tendsto).comp hx_lim'
      have h2 := (hF_cd.continuous.continuousAt.tendsto).comp hy_lim'
      have h2' : Tendsto (fun n ↦ F_char (x (idx n))) atTop (𝓝 (F_char yStar)) :=
        h2.congr fun n ↦ (heq_xy (idx n)).symm
      exact tendsto_nhds_unique h1 h2'
    have hxy_eq : xStar = yStar := hF_injOn hxStar_D hyStar_D hF_eq_star
    subst hxy_eq
    let eStar := e_of xStar hxStar_D
    have hev_x : ∀ᶠ n in atTop, x (idx n) ∈ eStar.source :=
      hx_lim' (eStar.open_source.mem_nhds
        ((hball_sub xStar hxStar_D) (Metric.mem_closedBall_self (hr_pos xStar hxStar_D).le)))
    have hev_y : ∀ᶠ n in atTop, y (idx n) ∈ eStar.source :=
      hy_lim' (eStar.open_source.mem_nhds
        ((hball_sub xStar hxStar_D) (Metric.mem_closedBall_self (hr_pos xStar hxStar_D).le)))
    obtain ⟨n, hnx, hny⟩ := (hev_x.and hev_y).exists
    have h1 := he_toFun xStar hxStar_D (x (idx n)) hnx
    have h2 := he_toFun xStar hxStar_D (y (idx n)) hny
    rw [heq_xy (idx n), ← h2] at h1
    exact hne_xy (idx n) (eStar.injOn hnx hny h1)
  obtain ⟨δ, hδ_pos, hW_inj⟩ := hex_delta
  let W_open : Set (ℝ × ℝ) := {u ∈ W₀ | Metric.infDist u D_α < δ}
  have hW_open : IsOpen W_open :=
    hW₀_open.inter (isOpen_lt (Metric.continuous_infDist_pt D_α) continuous_const)
  have hD_sub_W : D_α ⊆ W_open := fun u hu ↦
    ⟨hD_sub_W₀ hu, by rw [(hD_comp.isClosed.mem_iff_infDist_zero hD_ne).mp hu]; exact hδ_pos⟩
  let pieceU : ℝ × ℝ → Set (ℝ × ℝ) := fun u₀ ↦
    if hu₀ : u₀ ∈ D_α then
      (e_of u₀ hu₀).target ∩ (e_of u₀ hu₀).symm ⁻¹' (W_open ∩ (e_of u₀ hu₀).source)
    else ∅
  have hpieceU_open : ∀ u₀, IsOpen (pieceU u₀) := by
    intro u₀
    dsimp [pieceU]
    split_ifs with hu₀
    · exact (e_of u₀ hu₀).continuousOn_symm.isOpen_inter_preimage
        (e_of u₀ hu₀).open_target (hW_open.inter (e_of u₀ hu₀).open_source)
    · exact isOpen_empty
  have hpieceU_eq_im : ∀ u₀ (hu₀ : u₀ ∈ D_α),
      pieceU u₀ = F_char '' (W_open ∩ (e_of u₀ hu₀).source) := by
    intro u₀ hu₀
    dsimp [pieceU]
    rw [dite_eq_left hu₀]
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_image]
    constructor
    · rintro ⟨hp_tgt, hp_src⟩
      refine ⟨(e_of u₀ hu₀).symm p, hp_src, ?_⟩
      rw [← he_toFun u₀ hu₀ _ hp_src.2, (e_of u₀ hu₀).right_inv hp_tgt]
    · rintro ⟨u, ⟨huW, hu_src⟩, rfl⟩
      rw [← he_toFun u₀ hu₀ u hu_src]
      refine ⟨(e_of u₀ hu₀).map_source hu_src, ?_⟩
      rw [(e_of u₀ hu₀).left_inv hu_src]
      exact ⟨huW, hu_src⟩
  let U : Set (ℝ × ℝ) := ⋃ u₀ ∈ F_fin, pieceU u₀
  have hU_open : IsOpen U := isOpen_biUnion fun u₀ _ ↦ hpieceU_open u₀
  have hU_eq_im : U = F_char '' W_open := by
    ext p
    simp only [U, mem_iUnion, mem_image]
    constructor
    · rintro ⟨u₀, hu₀F, hp⟩
      have hu₀D : u₀ ∈ D_α := hF_fin_sub u₀ hu₀F
      rw [hpieceU_eq_im u₀ hu₀D] at hp
      obtain ⟨u, ⟨huW, _⟩, rfl⟩ := hp
      exact ⟨u, huW, rfl⟩
    · rintro ⟨u, huW, rfl⟩
      obtain ⟨u₀, hu₀F, hu_cov⟩ := mem_iUnion₂.mp huW.1
      have hu₀D : u₀ ∈ D_α := hF_fin_sub u₀ hu₀F
      dsimp [covSet] at hu_cov
      rw [dite_eq_left hu₀D] at hu_cov
      have hu_src : u ∈ (e_of u₀ hu₀D).source :=
        (hball_sub u₀ hu₀D) (Metric.ball_subset_closedBall hu_cov)
      refine ⟨u₀, hu₀F, ?_⟩
      rw [hpieceU_eq_im u₀ hu₀D]
      exact ⟨u, ⟨huW, hu_src⟩, rfl⟩
  have hR_sub_U : R_α ⊆ U := by
    rw [← hF_image, hU_eq_im]
    exact image_mono hD_sub_W
  let F_inv : ℝ × ℝ → ℝ × ℝ := fun p ↦
    if hp : ∃ u ∈ W_open, F_char u = p then hp.choose else (0, 0)
  have hFinv_left : ∀ u ∈ W_open, F_char u ∈ U ∧ F_inv (F_char u) = u := by
    intro u huW
    have hpU : F_char u ∈ U := by rw [hU_eq_im]; exact ⟨u, huW, rfl⟩
    have hex : ∃ v ∈ W_open, F_char v = F_char u := ⟨u, huW, rfl⟩
    dsimp [F_inv]
    rw [dite_eq_left hex]
    exact ⟨hpU, hW_inj hex.choose_spec.1 huW hex.choose_spec.2⟩
  have hFinv_right : ∀ p ∈ U, F_inv p ∈ W_open ∧ F_char (F_inv p) = p := by
    intro p hpU
    rw [hU_eq_im] at hpU
    obtain ⟨u, huW, rfl⟩ := hpU
    have hex : ∃ v ∈ W_open, F_char v = F_char u := ⟨u, huW, rfl⟩
    dsimp [F_inv]
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have hFinv_cd : ContDiffOn ℝ 1 F_inv U := by
    intro p hpU
    obtain ⟨u₀, hu₀F, hp_piece⟩ := mem_iUnion₂.mp hpU
    have hu₀D : u₀ ∈ D_α := hF_fin_sub u₀ hu₀F
    have hsub_tgt : pieceU u₀ ⊆ (e_of u₀ hu₀D).target := by
      dsimp [pieceU]; rw [dite_eq_left hu₀D]; exact inter_subset_left
    have hcd_piece : ContDiffOn ℝ 1 F_inv (pieceU u₀) := by
      refine ((he_symm_cd u₀ hu₀D).mono hsub_tgt).congr fun q hq_p ↦ ?_
      rw [hpieceU_eq_im u₀ hu₀D] at hq_p
      obtain ⟨u, ⟨huW, hu_src⟩, rfl⟩ := hq_p
      rw [(hFinv_left u huW).2, ← he_toFun u₀ hu₀D u hu_src, (e_of u₀ hu₀D).left_inv hu_src]
    exact (hcd_piece.contDiffAt ((hpieceU_open u₀).mem_nhds hp_piece)).contDiffWithinAt
  have hFinv_meas : Measurable F_inv := by
    intro A hA
    have heq_pre : F_inv ⁻¹' A =
        (Subtype.val '' ((U.domRestrict F_inv) ⁻¹' A)) ∪
          (Uᶜ ∩ ((fun _ : ℝ × ℝ ↦ (0, 0)) ⁻¹' A)) := by
      ext p
      simp only [mem_preimage, mem_union, mem_image, Subtype.exists, exists_and_right,
        exists_eq_right, mem_inter_iff]
      by_cases hpU : p ∈ U
      · simp [hpU, Set.domRestrict_apply]
      · have hval : F_inv p = (0, 0) := by
          dsimp [F_inv]
          rw [dite_eq_right]
          rintro ⟨u, huW, rfl⟩
          exact hpU (hFinv_left u huW).1
        simp [hpU, hval]
    rw [heq_pre]
    have hcont_sub : Continuous (U.domRestrict F_inv) :=
      continuousOn_iff_continuous_domRestrict.mp hFinv_cd.continuousOn
    refine MeasurableSet.union ?_ (hU_open.measurableSet.compl.inter (measurable_const hA))
    exact (MeasurableEmbedding.subtype_coe hU_open.measurableSet).measurableSet_image.mpr
      (hcont_sub.measurable hA)
  refine ⟨U, F_inv, hU_open, hR_sub_U, hFinv_meas, hFinv_cd,
    fun u huD ↦ hFinv_left u (hD_sub_W huD), fun p hpR ↦ ?_⟩
  have hpR' : p ∈ R_α := hpR
  rw [← hF_image] at hpR'
  obtain ⟨u, huD, rfl⟩ := hpR'
  have hinv_eq : F_inv (F_char u) = u := (hFinv_left u (hD_sub_W huD)).2
  refine ⟨by rwa [hinv_eq], by rw [hinv_eq], ?_⟩
  have hev_s : (fun s : ℝ ↦ F_inv (artFlow f q s (F_char u))) =ᶠ[𝓝 0]
      fun s : ℝ ↦ (u.1, u.2 + s) := by
    have hcont_s : Continuous (fun s : ℝ ↦ (u.1, u.2 + s)) :=
      continuous_const.prodMk (continuous_const.add continuous_id)
    have h0_mem : (u.1, u.2 + 0) ∈ W_open := by simpa using hD_sub_W huD
    filter_upwards [(hW_open.preimage hcont_s).mem_nhds h0_mem] with s hs
    have hflow_eq : artFlow f q s (F_char u) = F_char (u.1, u.2 + s) := by
      dsimp [F_char]
      rw [← artFlow_add f hq hq0, add_comm]
    rw [hflow_eq, (hFinv_left (u.1, u.2 + s) hs).2]
  have hd_rhs : HasDerivAt (fun s : ℝ ↦ (u.1, u.2 + s)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) u.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add u.2)
  have hd_lhs : HasDerivAt (fun s : ℝ ↦ F_inv (artFlow f q s (F_char u)))
      (fderiv ℝ F_inv (F_char u) (extArtField f q (F_char u))) 0 := by
    have hdiff_inv : DifferentiableAt ℝ F_inv (artFlow f q 0 (F_char u)) := by
      rw [artFlow_zero]
      exact (hFinv_cd.differentiableOn one_ne_zero).differentiableAt
        (hU_open.mem_nhds (hR_sub_U hpR))
    have h1 := hdiff_inv.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_artFlow f hq hq0 0 (F_char u))
    rw [artFlow_zero] at h1
    exact h1
  exact (hd_lhs.congr_of_eventuallyEq hev_s.symm).unique hd_rhs

end Papers.arxiv_2610_26132


