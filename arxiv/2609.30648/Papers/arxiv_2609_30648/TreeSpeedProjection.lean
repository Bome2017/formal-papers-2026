module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamer Oraby, András Telcs, "Random walk in
   a non-homogeneous random environment on some random trees and the non-negative integers",
   arXiv:2609.30648, https://arxiv.org/abs/2609.30648. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30648.Environment
public import Papers.arxiv_2609_30648.EnvironmentCascade
public import Papers.arxiv_2609_30648.HalfLineCrossing
public import Papers.arxiv_2609_30648.HalfLineSpeed
public import Papers.arxiv_2609_30648.RSSTModel
public import Papers.arxiv_2609_30648.RootedTreeWalk

import PaperLib.Probability.RandomWalk.ElectricalNetwork.NashWilliams
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Half-Line Speed (Theorem 3), Case-1 Errata, Conjecture 1, and RSST Distance Projection

Formalizes Section 2 half-line speed results from Oraby and Telcs (`arXiv:2609.30648v1`) under
standard Lean axioms:
* Theorem 3 (`\label{theoremZ1}`): quenched and annealed positive speed `(1 - s_w) / (1 + s_w)`
  under Condition B, Jensen's inequality on `log(1 / r_n)`, and the sharp repaired zero-speed
  theorem.
* Case-1 errata counterexamples to the final sentence of Theorem 3 (`main__1_.tex` line 170):
  (1) a two-point product environment failing Condition B yet satisfying Condition A, `α = +∞`,
  `s_w = 1/2 < 1`, and positive speed `v_L = 1/3 > 0`; and (2) the multiplicative cascade at line
  183 with `s_w = 1`, `α = 2`, Condition A, `¬ HasCondB`, and zero speed `v_L = 0`.
* Conjecture 1 (`\label{conj_1}`): `HalfLineLogScaleSpeedPhaseTransitionConjecture`.
* Exact birth-death distance projection for `RSSTw` (`rsstProjectedConductance`,
  `markovChainLaw_rsst_map_length`, `markovChainLaw_rsstAmbient_map_length`) and product-space
  mutual independence of effective step ratios `s_k = (d_k^+ r_{k + 1})⁻¹`.
-/

public section

namespace Papers.arxiv_2609_30648

open Filter Finset MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Measurability, Half-Line Transience, Theorem 3, Jensen, and Repaired Zero-Speed -/

section HalfLineSpeedTheorems

/-- The speed event `{x : ℕ → ℕ | x n / n → v}` is measurable. -/
theorem measurableSet_tendsto_halfLineSpeed (v : ℝ) :
    MeasurableSet {x : ℕ → ℕ | Tendsto (fun n : ℕ ↦ (x n : ℝ) / (n : ℝ)) atTop (𝓝 v)} :=
  MeasureTheory.measurableSet_tendsto_fun
    (fun n ↦ ((measurable_of_countable _).comp (measurable_pi_apply n)).div_const _)
    measurable_const

/-- The tree-walk speed event `{x : ℕ → List ℕ | (x n).length / n → v}` is measurable. -/
theorem measurableSet_tendsto_treeWalkSpeed (v : ℝ) :
    MeasurableSet {x : ℕ → List ℕ |
      Tendsto (fun n : ℕ ↦ ((x n).length : ℝ) / (n : ℝ)) atTop (𝓝 v)} :=
  MeasureTheory.measurableSet_tendsto_fun
    (fun n ↦ ((measurable_of_countable (fun l : List ℕ ↦ (l.length : ℝ))).comp
      (measurable_pi_apply n)).div_const _)
    measurable_const

/-- A positive half-line conductance network `u` with summable edge resistances `∑ (u j)⁻¹ < ∞`
is transient at `0`. -/
theorem isTransient_halfLineKernel_of_summable_inv {u : ℕ → ℝ≥0} (hu : ∀ j, 0 < u j)
    (hsum : Summable fun j : ℕ ↦ ((u j : ℝ))⁻¹) : (halfLineKernel u).IsTransient 0 := by
  have htr : (infConductanceKernel (halfLineConductance u)).IsTransient 0 :=
    isTransient_infConductanceKernel_of_ray_summable (isLocallyFiniteConductance_halfLine u)
      (connected_conductanceSupportGraph_halfLine hu) Function.injective_id rfl
      (fun n ↦ by simpa [halfLineConductance_step_right] using hu n)
      (by simpa [halfLineConductance_step_right] using hsum)
  simpa only [halfLineKernel_def] using htr

/-- If a positive conductance sequence `u` satisfies `halfLineStepRatio u k ≤ (c k)⁻¹` for all
`k ≥ 1` with `c k → cLim > 1`, then the edge resistances `(u j)⁻¹` are summable. -/
theorem summable_inv_of_stepRatio_le {u : ℕ → ℝ≥0} {c : ℕ → ℝ} {cLim : ℝ} (hu : ∀ j, 0 < u j)
    (hcLim : 1 < cLim) (hc_tend : Tendsto c atTop (𝓝 cLim))
    (hle : ∀ k ≥ 1, halfLineStepRatio u k ≤ (c k)⁻¹) :
    Summable fun j : ℕ ↦ ((u j : ℝ))⁻¹ := by
  set q : ℝ := (1 + cLim) / 2
  have hq1 : 1 < q := by dsimp [q]; linarith
  have hqc : q < cLim := by dsimp [q]; linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc_tend.eventually (Ioi_mem_nhds hqc))
  have hstep : ∀ m : ℕ, ((u (N + m) : ℝ))⁻¹ ≤ ((u N : ℝ))⁻¹ * (q⁻¹) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hu_pos : 0 < (u (N + m) : ℝ) := NNReal.coe_pos.mpr (hu (N + m))
      have hu_succ_pos : 0 < (u (N + m + 1) : ℝ) := NNReal.coe_pos.mpr (hu (N + m + 1))
      have hrat : ((u (N + m + 1) : ℝ))⁻¹ =
          ((u (N + m) : ℝ))⁻¹ * halfLineStepRatio u (N + m + 1) := by
        rw [halfLineStepRatio_succ]; field_simp [hu_pos.ne', hu_succ_pos.ne']
      have hc_ge : q ≤ c (N + m + 1) := (hN (N + m + 1) (by omega)).le
      have hle' : halfLineStepRatio u (N + m + 1) ≤ q⁻¹ :=
        (hle (N + m + 1) (by omega)).trans (inv_anti₀ hq0 hc_ge)
      rw [show N + (m + 1) = N + m + 1 by omega, hrat, pow_succ]
      calc ((u (N + m) : ℝ))⁻¹ * halfLineStepRatio u (N + m + 1)
          ≤ (((u N : ℝ))⁻¹ * (q⁻¹) ^ m) * q⁻¹ :=
            mul_le_mul ih hle' (halfLineStepRatio_nonneg u _) (by positivity)
        _ = ((u N : ℝ))⁻¹ * ((q⁻¹) ^ m * q⁻¹) := by ring
  have hgeom : Summable fun m : ℕ ↦ ((u N : ℝ))⁻¹ * (q⁻¹) ^ m :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hq0.le)
      (inv_lt_one_of_one_lt₀ hq1)).mul_left _
  exact (summable_nat_add_iff N).mp (hgeom.of_nonneg_of_le (fun _ ↦ by positivity)
    fun m ↦ by simpa [add_comm m N] using hstep m)

/-- Deterministic half-line speed when `halfLineStepRatio u k` is eventually constant
`sLim ∈ (0,1)`. Used across the errata counterexamples to evaluate the exact positive speed
`(1 - sLim) / (1 + sLim)` after Borel–Cantelli reduction. -/
theorem hasHalfLineSpeed_of_eventually_stepRatio_eq {u : ℕ → ℝ≥0} {sLim : ℝ}
    (hu : ∀ j, 0 < u j) (hs0 : 0 < sLim) (hs1 : sLim < 1)
    (heq : ∀ᶠ k : ℕ in atTop, halfLineStepRatio u k = sLim) :
    HasHalfLineSpeed (markovChainLaw (Measure.dirac 0) (halfLineKernel u))
      ((1 - sLim) / (1 + sLim)) := by
  let c : ℕ → ℝ := fun k ↦ (halfLineStepRatio u k)⁻¹
  have hc_pos : ∀ k ≥ 1, 0 < c k := fun k hk ↦ inv_pos.mpr (halfLineStepRatio_pos hu hk)
  have hc_tend : Tendsto c atTop (𝓝 sLim⁻¹) :=
    (Tendsto.congr' (heq.mono fun _ h ↦ h.symm) tendsto_const_nhds).inv₀ hs0.ne'
  have hcLim : 1 < sLim⁻¹ := one_lt_inv₀ hs0 |>.mpr hs1
  have hle : ∀ k ≥ 1, halfLineStepRatio u k ≤ (c k)⁻¹ := fun k _ ↦ by simp [c]
  have htr : (halfLineKernel u).IsTransient 0 :=
    isTransient_halfLineKernel_of_summable_inv hu
      (summable_inv_of_stepRatio_le hu hcLim hc_tend hle)
  have hind : iIndepFun (fun (i : {k : ℕ // 1 ≤ k}) (_ : Unit) ↦ halfLineStepRatio u i.1)
      (Measure.dirac Unit.unit) := by
    rw [iIndepFun_iff]
    intro S f' hf'
    have hsub : ∀ i ∈ S, f' i = ∅ ∨ f' i = Set.univ := fun i hi ↦ by
      obtain ⟨_, _, hAi⟩ := hf' i hi
      rcases Set.eq_empty_or_nonempty (f' i) with h0 | ⟨⟨⟩, hmem⟩
      · exact Or.inl h0
      · exact Or.inr (Set.eq_univ_iff_forall.mpr fun ⟨⟩ ↦ hmem)
    by_cases hex : ∃ i ∈ S, f' i = ∅
    · obtain ⟨i₀, hi₀, h0⟩ := hex
      have hinter : (⋂ i ∈ S, f' i) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          have := Set.mem_iInter₂.mp hx i₀ hi₀
          rwa [h0] at this
      rw [hinter, measure_empty, Finset.prod_eq_zero hi₀ (by simp [h0])]
    · push Not at hex
      have huniv : ∀ i ∈ S, f' i = Set.univ := fun i hi ↦
        (hsub i hi).resolve_left (hex i hi).ne_empty
      have hinter : (⋂ i ∈ S, f' i) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iInter₂.mpr fun i hi ↦ by simp [huniv i hi]
      rw [hinter, measure_univ, Finset.prod_eq_one fun i hi ↦ by simp [huniv i hi]]
  have hhit := ae_tendsto_halfLineHitting_div_quenched_of_bounded
    (Ω := Unit) (Q := Measure.dirac Unit.unit) (u := fun _ ↦ u)
    (s := fun k _ ↦ halfLineStepRatio u k) (c := c) (cLim := sLim⁻¹) (sLim := sLim)
    (Eventually.of_forall fun _ ↦ hu)
    (Eventually.of_forall fun _ _ _ ↦ rfl)
    (fun _ _ ↦ measurable_const)
    hind
    (fun k _ ↦ Eventually.of_forall fun _ ↦ halfLineStepRatio_nonneg u k)
    hcLim hc_pos hc_tend
    (fun k hk ↦ Eventually.of_forall fun _ ↦ hle k hk)
    (by
      simpa [integral_dirac] using
        Tendsto.congr' (heq.mono fun _ h ↦ h.symm) tendsto_const_nhds)
  rw [ae_dirac_iff (by measurability)] at hhit
  have hL : 0 < (1 + sLim) / (1 - sLim) := div_pos (by linarith) (by linarith)
  simpa [inv_div] using ae_tendsto_halfLine_speed_of_hitting_newlemma3 hu htr hL hhit

/-- **Theorem 3 (`\label{theoremZ1}`, quenched):** under `IsRandomWeightEnv Q r`, `HasCondB Q r`,
and `HasMeanInvRatio Q r s_w`, we have `0 ≤ s_w < 1`, positive limiting velocity
`v_L = (1 - s_w) / (1 + s_w) > 0`, and `HasHalfLineSpeed` holds with speed `v_L` for
`Q`-a.e. `ω`. -/
theorem theorem3_quenched {Ω_w : Type*} [MeasurableSpace Ω_w] {Q : Measure Ω_w}
    [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ} {s_w : ℝ} (henv : IsRandomWeightEnv Q r)
    (hB : HasCondB Q r) (hs : HasMeanInvRatio Q r s_w) :
    0 ≤ s_w ∧ s_w < 1 ∧ 0 < (1 - s_w) / (1 + s_w) ∧
      ∀ᵐ ω ∂Q, HasHalfLineSpeed (halfLineQuenchedKernel r (fun _ hn ↦ henv.measurable hn) ω)
        ((1 - s_w) / (1 + s_w)) := by
  have hs0 : 0 ≤ s_w := hs.nonneg henv
  have hs1 : s_w < 1 := hB.lt_one_of_hasMeanInvRatio hs
  have hv_pos : 0 < (1 - s_w) / (1 + s_w) := div_pos (by linarith) (by linarith)
  have hL : 0 < (1 + s_w) / (1 - s_w) := div_pos (by linarith) (by linarith)
  obtain ⟨c, cLim, hcLim, hc_pos, hc_tend, hrc⟩ := hasCondB_iff.mp hB
  have hae_le : ∀ᵐ ω ∂Q, ∀ n ≥ 1, c n ≤ r n ω :=
    ae_all_iff.mpr fun n ↦ if hn : 1 ≤ n then (hrc n hn).mono fun _ h _ ↦ h
      else Eventually.of_forall fun _ h ↦ absurd h hn
  refine ⟨hs0, hs1, hv_pos, ?_⟩
  filter_upwards [henv.ae_forall_pos, hae_le,
    ae_tendsto_halfLineHitting_div_quenched_newlemma1 henv hB hs] with ω hpos hleω hhit
  rw [halfLineQuenchedKernel_apply] at hhit ⊢
  have hu_pos : ∀ j, 0 < halfLineEdgeWeights r ω j := halfLineEdgeWeights_pos hpos
  have htr : (halfLineKernel (halfLineEdgeWeights r ω)).IsTransient 0 :=
    isTransient_halfLineKernel_of_summable_inv hu_pos
      (summable_inv_of_stepRatio_le hu_pos hcLim hc_tend fun k hk ↦ by
        rw [halfLineStepRatio_halfLineEdgeWeights hpos hk]
        exact inv_anti₀ (hc_pos k hk) (hleω k hk))
  simpa [inv_div] using ae_tendsto_halfLine_speed_of_hitting_newlemma3 hu_pos htr hL hhit

/-- **Theorem 3 (`\label{theoremZ1}`, annealed):** under `IsRandomWeightEnv Q r`, `HasCondB Q r`,
and `HasMeanInvRatio Q r s_w`, the annealed half-line RWRE has speed `(1 - s_w) / (1 + s_w)`. -/
theorem theorem3_annealed {Ω_w : Type*} [MeasurableSpace Ω_w] {Q : Measure Ω_w}
    [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ} {s_w : ℝ} (henv : IsRandomWeightEnv Q r)
    (hB : HasCondB Q r) (hs : HasMeanInvRatio Q r s_w) :
    HasHalfLineSpeed (halfLineAnnealedMeasure Q r fun _ hn ↦ henv.measurable hn)
      ((1 - s_w) / (1 + s_w)) := by
  rw [hasHalfLineSpeed_iff, ae_halfLineAnnealedMeasure_iff_ae_quenched Q r
    (fun _ hn ↦ henv.measurable hn) (measurableSet_tendsto_halfLineSpeed _)]
  exact (theorem3_quenched henv hB hs).2.2.2.mono fun _ h ↦ (hasHalfLineSpeed_iff _ _).mp h

/-- Jensen's inequality for `Real.log` on a positive integrable random variable:
`E[log X] ≤ log(E[X])`. -/
theorem integral_log_le_log_integral {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {X : Ω → ℝ} (hpos : ∀ᵐ ω ∂Q, 0 < X ω)
    (hX : Integrable X Q) (hlog : Integrable (fun ω ↦ Real.log (X ω)) Q) :
    ∫ ω, Real.log (X ω) ∂Q ≤ Real.log (∫ ω, X ω ∂Q) := by
  have hm_pos : 0 < ∫ ω, X ω ∂Q := by
    have hnn : 0 ≤ᵐ[Q] X := hpos.mono fun _ h ↦ h.le
    have hne : ∫ ω, X ω ∂Q ≠ 0 := by
      intro h0
      have hzero : X =ᵐ[Q] 0 := (integral_eq_zero_iff_of_nonneg_ae hnn hX).mp h0
      have hfalse : ∀ᵐ ω ∂Q, False := by
        filter_upwards [hpos, hzero] with ω hp hz
        exact absurd (hz : X ω = 0) hp.ne'
      have huniv0 : Q Set.univ = 0 := by
        simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using ae_iff.mp hfalse
      exact absurd huniv0 (by simp)
    exact lt_of_le_of_ne (integral_nonneg_of_ae hnn) hne.symm
  set m := ∫ ω, X ω ∂Q
  have hpt : ∀ᵐ ω ∂Q, Real.log (X ω) ≤ Real.log m + (X ω - m) / m := by
    filter_upwards [hpos] with ω hω
    have h1 := Real.log_le_sub_one_of_pos (div_pos hω hm_pos)
    rw [Real.log_div hω.ne' hm_pos.ne'] at h1
    have : X ω / m - 1 = (X ω - m) / m := by field_simp [hm_pos.ne']
    linarith
  have hint_rhs : Integrable (fun ω ↦ Real.log m + (X ω - m) / m) Q :=
    (integrable_const _).add (((hX.sub (integrable_const m)).div_const m))
  have hint_eq : ∫ ω, (Real.log m + (X ω - m) / m) ∂Q = Real.log m := by
    have h1 : ∫ ω, (Real.log m + (X ω - m) / m) ∂Q =
        (∫ _ : Ω, Real.log m ∂Q) + ∫ ω, (X ω - m) / m ∂Q :=
      integral_add (integrable_const _) ((hX.sub (integrable_const m)).div_const m)
    have h2 : ∫ ω, (X ω - m) / m ∂Q = (m - ∫ _ : Ω, m ∂Q) / m := by
      rw [integral_div, integral_sub hX (integrable_const m)]
    rw [h1, h2]; simp
  exact (integral_mono_ae hlog hint_rhs hpt).trans_eq hint_eq

/-- **Jensen's inequality remark (`main__1_.tex` line 179):** for any `IsRandomWeightEnv Q r` with
`HasMeanInvRatio Q r s_w` and `s_w < 1` (in particular under `HasCondB Q r`), we have
`E_Q[log(1 / r_n)] ≤ log(E_Q[1 / r_n])` for all `n ≥ 1`, eventually `E_Q[log(1 / r_n)] < 0`,
and whenever `0 < s_w`, `log s_w < 0` with `E_Q[log(1 / r_n)] ≤ log(s_w + ε)` eventually. -/
theorem theorem3_jensen_log_inv_le {Ω_w : Type*} [MeasurableSpace Ω_w] {Q : Measure Ω_w}
    [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ} {s_w : ℝ} (henv : IsRandomWeightEnv Q r)
    (hB : HasCondB Q r) (hs : HasMeanInvRatio Q r s_w)
    (hlog : ∀ n ≥ 1, Integrable (fun ω ↦ Real.log (r n ω)) Q) :
    0 ≤ s_w ∧ s_w < 1 ∧
      (∀ n ≥ 1, ∫ ω, Real.log (r n ω)⁻¹ ∂Q ≤ Real.log (∫ ω, (r n ω)⁻¹ ∂Q)) ∧
      (∀ᶠ n : ℕ in atTop, ∫ ω, Real.log (r n ω)⁻¹ ∂Q < 0) := by
  have hs0 : 0 ≤ s_w := hs.nonneg henv
  have hs1 : s_w < 1 := hB.lt_one_of_hasMeanInvRatio hs
  have hjensen : ∀ n ≥ 1, ∫ ω, Real.log (r n ω)⁻¹ ∂Q ≤ Real.log (∫ ω, (r n ω)⁻¹ ∂Q) := by
    intro n hn
    have hlog_inv : Integrable (fun ω ↦ Real.log (r n ω)⁻¹) Q :=
      (hlog n hn).neg.congr (Eventually.of_forall fun ω ↦ (Real.log_inv (r n ω)).symm)
    exact integral_log_le_log_integral ((henv.ae_pos hn).mono fun _ h ↦ inv_pos.mpr h)
      ((hasMeanInvRatio_iff.mp hs).1 n hn) hlog_inv
  refine ⟨hs0, hs1, hjensen, ?_⟩
  have hev_lt : ∀ᶠ n : ℕ in atTop, ∫ ω, (r n ω)⁻¹ ∂Q < 1 :=
    (hasMeanInvRatio_iff.mp hs).2.eventually (Iio_mem_nhds hs1)
  filter_upwards [eventually_ge_atTop 1, hev_lt] with n hn hlt
  have hpos_int : 0 < ∫ ω, (r n ω)⁻¹ ∂Q := by
    have hnn : 0 ≤ᵐ[Q] fun ω ↦ (r n ω)⁻¹ := (henv.ae_pos hn).mono fun _ h ↦ (inv_pos.mpr h).le
    have hne : ∫ ω, (r n ω)⁻¹ ∂Q ≠ 0 := by
      intro h0
      have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn
        ((hasMeanInvRatio_iff.mp hs).1 n hn)).mp h0
      have hfalse : ∀ᵐ ω ∂Q, False := by
        filter_upwards [henv.ae_pos hn, hzero] with ω hp hz
        exact (inv_pos.mpr hp).ne' hz
      have huniv0 : Q Set.univ = 0 := by simpa using ae_iff.mp hfalse
      exact absurd huniv0 (by simp)
    exact lt_of_le_of_ne (integral_nonneg_of_ae hnn) hne.symm
  exact (hjensen n hn).trans_lt (Real.log_neg hpos_int hlt)

/-- **Repaired zero-speed Theorem 3:** whenever `Q(1 - ε ≤ (r_k)⁻¹) → 1` for every `ε ∈ (0, 1)`,
the half-line RWRE has speed `0` quenched `Q`-a.s. and annealed `S`-a.s. (replacing the false
"Condition B fails ⇒ v_L = 0" clause of Theorem 3). -/
theorem theorem3_zero_speed_repaired {Ω_w : Type*} [MeasurableSpace Ω_w] {Q : Measure Ω_w}
    [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ} (henv : IsRandomWeightEnv Q r)
    (hprob : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun k : ℕ ↦ Q.real {ω | 1 - ε ≤ (r k ω)⁻¹}) atTop (𝓝 1)) :
    (∀ᵐ ω ∂Q, HasHalfLineSpeed (halfLineQuenchedKernel r (fun _ hn ↦ henv.measurable hn) ω) 0) ∧
      HasHalfLineSpeed (halfLineAnnealedMeasure Q r fun _ hn ↦ henv.measurable hn) 0 :=
  ae_tendsto_halfLineSpeed_zero_of_ae_prob_ge_tendsto_one henv hprob

end HalfLineSpeedTheorems

/-! ### 2. Case-1 Errata Counterexamples for Theorem 3 and Conjecture 1 -/

section Theorem3ErrataAndConjecture1

/-- Independent product of two-point Bernoulli ratio distributions `Ber(a n, b n, p n)` on
`ℕ → ℝ`. -/
noncomputable def twoPointEnvMeasure (a b : ℕ → ℝ) (p : ℕ → unitInterval) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun n ↦ bernoulliMeasure (a n) (b n) (p n)

/-- Definitional unfolding of `twoPointEnvMeasure`. -/
theorem twoPointEnvMeasure_def (a b : ℕ → ℝ) (p : ℕ → unitInterval) :
    twoPointEnvMeasure a b p = Measure.infinitePi fun n ↦ bernoulliMeasure (a n) (b n) (p n) := by
  rfl

/-- Setwise evaluation of `twoPointEnvMeasure`. -/
@[simp, grind =] theorem twoPointEnvMeasure_apply (a b : ℕ → ℝ) (p : ℕ → unitInterval)
    (s : Set (ℕ → ℝ)) :
    twoPointEnvMeasure a b p s =
      (Measure.infinitePi fun n ↦ bernoulliMeasure (a n) (b n) (p n)) s := by
  rfl

/-- `twoPointEnvMeasure a b p` is a probability measure. -/
instance instIsProbabilityMeasureTwoPointEnv (a b : ℕ → ℝ) (p : ℕ → unitInterval) :
    IsProbabilityMeasure (twoPointEnvMeasure a b p) := by
  rw [twoPointEnvMeasure_def]; infer_instance

/-- Marginal law of coordinate `n` under `twoPointEnvMeasure a b p`. -/
theorem hasLaw_coord_twoPointEnv (a b : ℕ → ℝ) (p : ℕ → unitInterval) (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω n) (bernoulliMeasure (a n) (b n) (p n))
      (twoPointEnvMeasure a b p) :=
  ⟨(measurable_pi_apply n).aemeasurable, by
    rw [twoPointEnvMeasure_def]
    exact (measurePreserving_eval_infinitePi
      (fun k ↦ bernoulliMeasure (a k) (b k) (p k)) n).map_eq⟩

/-- Coordinate evaluations form an `IsRandomWeightEnv` when `a n > 0` and `b n > 0` for `n ≥ 1`. -/
theorem isRandomWeightEnv_twoPointEnv {a b : ℕ → ℝ} {p : ℕ → unitInterval}
    (ha : ∀ n ≥ 1, 0 < a n) (hb : ∀ n ≥ 1, 0 < b n) :
    IsRandomWeightEnv (twoPointEnvMeasure a b p) (fun n ω ↦ ω n) := by
  rw [twoPointEnvMeasure_def]
  refine isRandomWeightEnv_infinitePi _ fun n hn ↦ ?_
  have hs : MeasurableSet {x : ℝ | ¬ 0 < x} :=
    (measurableSet_lt measurable_const measurable_id).compl
  rw [ae_iff, bernoulliMeasure_apply_of_notMem_of_notMem _ hs (by simp [ha n hn])
    (by simp [hb n hn])]

/-- Exact expectation of `f (ω n)` under `twoPointEnvMeasure a b p`. -/
theorem integral_comp_twoPointEnv (a b : ℕ → ℝ) (p : ℕ → unitInterval) (n : ℕ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (ω n) ∂(twoPointEnvMeasure a b p) =
      (p n : ℝ) * f (a n) + (1 - (p n : ℝ)) * f (b n) := by
  have hlaw := hasLaw_coord_twoPointEnv a b p n
  have hid : (fun ω : ℕ → ℝ ↦ f (ω n)) = f ∘ (fun ω : ℕ → ℝ ↦ ω n) := rfl
  calc ∫ ω, f (ω n) ∂(twoPointEnvMeasure a b p)
      = ∫ x, f x ∂(bernoulliMeasure (a n) (b n) (p n)) := by
          rw [hid, ← hlaw.integral_comp hf.aestronglyMeasurable]
    _ = (p n : ℝ) * f (a n) + (1 - (p n : ℝ)) * f (b n) := by
          rw [integral_bernoulliMeasure]
          simp only [smul_eq_mul]

/-- Integrability of `f (ω n)` under `twoPointEnvMeasure a b p` for any measurable `f : ℝ → ℝ`. -/
theorem integrable_comp_twoPointEnv (a b : ℕ → ℝ) (p : ℕ → unitInterval) (n : ℕ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun ω ↦ f (ω n)) (twoPointEnvMeasure a b p) := by
  have hlaw := hasLaw_coord_twoPointEnv a b p n
  have hs : MeasurableSet {x : ℝ | ¬ ‖f x‖ ≤ max ‖f (a n)‖ ‖f (b n)‖} :=
    (measurableSet_le hf.norm measurable_const).compl
  have hbdd : ∀ᵐ x ∂(bernoulliMeasure (a n) (b n) (p n)),
      ‖f x‖ ≤ max ‖f (a n)‖ ‖f (b n)‖ := by
    rw [ae_iff, bernoulliMeasure_apply_of_notMem_of_notMem _ hs (by simp) (by simp)]
  have hint : Integrable f (bernoulliMeasure (a n) (b n) (p n)) :=
    Integrable.of_bound hf.aestronglyMeasurable _ hbdd
  have hint_map : Integrable f (Measure.map (fun ω : ℕ → ℝ ↦ ω n) (twoPointEnvMeasure a b p)) :=
    hlaw.map_eq ▸ hint
  exact (integrable_map_measure hint_map.aestronglyMeasurable
    (measurable_pi_apply n).aemeasurable).mp hint_map

/-- `MemLp 2` of `f (ω n)` under `twoPointEnvMeasure a b p` for any measurable `f : ℝ → ℝ`. -/
theorem memLp_two_comp_twoPointEnv (a b : ℕ → ℝ) (p : ℕ → unitInterval) (n : ℕ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    MemLp (fun ω ↦ f (ω n)) 2 (twoPointEnvMeasure a b p) := by
  have hs : MeasurableSet {x : ℝ | ¬ ‖f x‖ ≤ max ‖f (a n)‖ ‖f (b n)‖} :=
    (measurableSet_le hf.norm measurable_const).compl
  have hbdd : ∀ᵐ ω ∂(twoPointEnvMeasure a b p),
      ‖f (ω n)‖ ≤ max ‖f (a n)‖ ‖f (b n)‖ := by
    have hlaw := hasLaw_coord_twoPointEnv a b p n
    rw [ae_iff]
    have hset : {ω : ℕ → ℝ | ¬ ‖f (ω n)‖ ≤ max ‖f (a n)‖ ‖f (b n)‖} =
        (fun ω : ℕ → ℝ ↦ ω n) ⁻¹' {x | ¬ ‖f x‖ ≤ max ‖f (a n)‖ ‖f (b n)‖} := rfl
    rw [hset, ← Measure.map_apply (measurable_pi_apply n) hs, hlaw.map_eq,
      bernoulliMeasure_apply_of_notMem_of_notMem _ hs (by simp) (by simp)]
  exact MemLp.of_bound (hf.comp (measurable_pi_apply n)).aestronglyMeasurable
    (max ‖f (a n)‖ ‖f (b n)‖) hbdd

/-- First Borel–Cantelli for `twoPointEnvMeasure`: if `∑ (p n : ℝ) < ∞`, then a.s. eventually
`ω n = b n`. -/
theorem ae_eventually_eq_twoPointEnv_of_summable {a b : ℕ → ℝ} {p : ℕ → unitInterval}
    (hsum : Summable fun n : ℕ ↦ (p n : ℝ)) :
    ∀ᵐ ω ∂(twoPointEnvMeasure a b p), ∀ᶠ n : ℕ in atTop, ω n = b n := by
  have hmeas_ne : ∀ n : ℕ,
      twoPointEnvMeasure a b p {ω : ℕ → ℝ | ω n ≠ b n} ≤ ENNReal.ofReal (p n : ℝ) := by
    intro n
    have hlaw := hasLaw_coord_twoPointEnv a b p n
    have hset : {ω : ℕ → ℝ | ω n ≠ b n} = (fun ω : ℕ → ℝ ↦ ω n) ⁻¹' ({b n}ᶜ) := rfl
    rw [hset, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton _).compl,
      hlaw.map_eq]
    by_cases hab : a n = b n
    · rw [hab, bernoulliMeasure_self_eq_dirac,
        Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      simp
    · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _).compl
        (by simp [hab]) (by simp)]
      exact le_of_eq ENNReal.ofReal_coe_nnreal.symm
  have htsum : ∑' n : ℕ, twoPointEnvMeasure a b p {ω : ℕ → ℝ | ω n ≠ b n} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hmeas_ne)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (p n).2.1) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [MeasureTheory.ae_eventually_notMem htsum] with ω hω
  exact hω.mono fun n hn ↦ by simpa using hn

/-- Probability sequence `p_n = 1 / (n + 2)^2 ∈ [0, 1]` used in errata counterexamples. -/
noncomputable def invSqShiftProb (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 2) ^ 2, by positivity,
    (div_le_one (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩

/-- Coercion of `invSqShiftProb n` to `ℝ`. -/
@[simp, grind =] theorem invSqShiftProb_coe (n : ℕ) :
    (invSqShiftProb n : ℝ) = 1 / ((n : ℝ) + 2) ^ 2 := by rfl

/-- Summability of `invSqShiftProb`. -/
theorem summable_invSqShiftProb : Summable fun n : ℕ ↦ (invSqShiftProb n : ℝ) := by
  have h := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  exact h.congr fun n ↦ by simp [invSqShiftProb_coe]

/-- Product measure for Counterexample 1 to Theorem 3 line 170: `r_n = 1/2` with probability
`1 / (n + 2)^2`, else `r_n = 2`. -/
noncomputable def theorem3ErratumMeasure : Measure (ℕ → ℝ) :=
  twoPointEnvMeasure (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (2 : ℝ)) invSqShiftProb

/-- Definitional unfolding of `theorem3ErratumMeasure`. -/
theorem theorem3ErratumMeasure_def :
    theorem3ErratumMeasure =
      twoPointEnvMeasure (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (2 : ℝ)) invSqShiftProb := by rfl

instance instIsProbabilityMeasureTheorem3Erratum : IsProbabilityMeasure theorem3ErratumMeasure := by
  rw [theorem3ErratumMeasure_def]; infer_instance

/-- **Case-1 Erratum Counterexample 1 for Theorem 3 (`main__1_.tex` line 170):**
Constructs a product environment `(Q, r)` satisfying `IsRandomWeightEnv`, `HasCondA`,
`HasLogDrift Q r ⊤`, `HasMeanInvRatio Q r (1 / 2)` (`s_w = 1/2 < 1`), and `¬ HasCondB Q r`,
yet having strictly positive speed `v_L = 1 / 3 > 0` quenched `Q`-a.s. and annealed `S`-a.s.
This refutes both halves of the line-170 claim "If Condition B fails, then `v_L = 0`, and
consequently `s_w > 1`." -/
theorem theorem3_erratum_counterexample :
    let Q := theorem3ErratumMeasure
    let r : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    ∃ henv : IsRandomWeightEnv Q r,
      HasCondA Q r ∧ HasLogDrift Q r ⊤ ∧ HasMeanInvRatio Q r (1 / 2) ∧ ¬ HasCondB Q r ∧
      (∀ᵐ ω ∂Q, HasHalfLineSpeed (halfLineQuenchedKernel r (fun _ hn ↦ henv.measurable hn) ω)
        (1 / 3)) ∧
      HasHalfLineSpeed (halfLineAnnealedMeasure Q r fun _ hn ↦ henv.measurable hn) (1 / 3) := by
  intro Q r
  have hQ : Q = twoPointEnvMeasure (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (2 : ℝ)) invSqShiftProb :=
    theorem3ErratumMeasure_def
  have henv : IsRandomWeightEnv Q r :=
    hQ ▸ isRandomWeightEnv_twoPointEnv (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
  have hCondA : HasCondA Q r := by
    rw [hasCondA_iff]
    refine ⟨fun n _ ↦ hQ ▸ memLp_two_comp_twoPointEnv _ _ _ n Real.measurable_log, ?_⟩
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdom : Summable fun k : ℕ ↦ 4 * (invSqShiftProb (k + 2) : ℝ) :=
      ((summable_nat_add_iff 2).mpr summable_invSqShiftProb).mul_left 4
    refine hdom.of_nonneg_of_le (fun k ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) fun k ↦ ?_
    rw [hQ, variance_log_of_hasLaw_bernoulliMeasure (hasLaw_coord_twoPointEnv _ _ _ (k + 2))]
    have hlog_ge : Real.log 2 ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
      Real.log_le_log two_pos (by exact_mod_cast Nat.le_add_left 2 k)
    have hdiff : (Real.log (1 / 2 : ℝ) - Real.log 2) ^ 2 = 4 * (Real.log 2) ^ 2 := by
      rw [one_div, Real.log_inv]; ring
    rw [hdiff]
    have hp0 : (0 : ℝ) ≤ (invSqShiftProb (k + 2) : ℝ) := (invSqShiftProb (k + 2)).2.1
    have hle1 : 1 - (invSqShiftProb (k + 2) : ℝ) ≤ 1 := sub_le_self 1 hp0
    have hnum : 4 * (Real.log 2) ^ 2 * (invSqShiftProb (k + 2) : ℝ) *
        (1 - (invSqShiftProb (k + 2) : ℝ)) ≤
        4 * (Real.log 2) ^ 2 * (invSqShiftProb (k + 2) : ℝ) :=
      mul_le_of_le_one_right (by positivity) hle1
    have hden : (Real.log 2) ^ 2 ≤ (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog2.le hlog_ge 2
    calc 4 * (Real.log 2) ^ 2 * (invSqShiftProb (k + 2) : ℝ) *
          (1 - (invSqShiftProb (k + 2) : ℝ)) / (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2
        ≤ (4 * (Real.log 2) ^ 2 * (invSqShiftProb (k + 2) : ℝ)) / (Real.log 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hlog2) hden
      _ = 4 * (invSqShiftProb (k + 2) : ℝ) := by field_simp [hlog2.ne']
  have hp_tend : Tendsto (fun n : ℕ ↦ (invSqShiftProb n : ℝ)) atTop (𝓝 0) :=
    summable_invSqShiftProb.tendsto_atTop_zero
  have hLogDrift : HasLogDrift Q r ⊤ := by
    rw [hasLogDrift_iff]
    refine ⟨fun n _ ↦ hQ ▸ integrable_comp_twoPointEnv _ _ _ n Real.measurable_log, ?_⟩
    rw [EReal.tendsto_coe_nhds_top_iff]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hint_eq (n : ℕ) : ∫ ω, Real.log (r n ω) ∂Q =
        (1 - 2 * (invSqShiftProb n : ℝ)) * Real.log 2 := by
      rw [hQ, integral_comp_twoPointEnv _ _ _ n Real.measurable_log, one_div, Real.log_inv]; ring
    have hint_tend : Tendsto (fun n : ℕ ↦ ∫ ω, Real.log (r n ω) ∂Q) atTop (𝓝 (Real.log 2)) := by
      have hlim : Tendsto (fun n : ℕ ↦ (1 - 2 * (invSqShiftProb n : ℝ)) * Real.log 2)
          atTop (𝓝 ((1 - 2 * (0 : ℝ)) * Real.log 2)) :=
        (tendsto_const_nhds.sub (hp_tend.const_mul 2)).mul_const (Real.log 2)
      simpa [hint_eq] using hlim
    exact Filter.Tendsto.atTop_mul_pos hlog2 tendsto_natCast_atTop_atTop hint_tend
  have hMeanInv : HasMeanInvRatio Q r (1 / 2) := by
    rw [hasMeanInvRatio_iff]
    refine ⟨fun n _ ↦ hQ ▸ integrable_comp_twoPointEnv _ _ _ n measurable_inv, ?_⟩
    have hint_eq (n : ℕ) : ∫ ω, (r n ω)⁻¹ ∂Q =
        (1 / 2 : ℝ) + (3 / 2 : ℝ) * (invSqShiftProb n : ℝ) := by
      rw [hQ, integral_comp_twoPointEnv _ _ _ n measurable_inv]; ring
    have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + (3 / 2 : ℝ) * (invSqShiftProb n : ℝ))
        atTop (𝓝 ((1 / 2 : ℝ) + (3 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.add (hp_tend.const_mul (3 / 2 : ℝ))
    simpa [hint_eq] using hlim
  have hNotB : ¬ HasCondB Q r := by
    intro hB
    obtain ⟨c, cLim, hcLim, _, hc_tend, hrc⟩ := hasCondB_iff.mp hB
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hc_tend.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < cLim)))
    let n := max N 1
    have hcn : (1 / 2 : ℝ) < c n := hN n (le_max_left _ _)
    have hzero : Q {ω : ℕ → ℝ | ω n = 1 / 2} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hrc n (le_max_right _ _)))
      simp only [Set.mem_ofPred_eq, not_le] at hω ⊢; linarith
    have hpos : 0 < Q {ω : ℕ → ℝ | ω n = 1 / 2} := by
      have hlaw := hasLaw_coord_twoPointEnv (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (2 : ℝ))
        invSqShiftProb n
      have hset : {ω : ℕ → ℝ | ω n = 1 / 2} = (fun ω : ℕ → ℝ ↦ ω n) ⁻¹' {(1 / 2 : ℝ)} := rfl
      rw [hQ, hset, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton _),
        hlaw.map_eq, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
          (by simp) (by norm_num)]
      have hp_pos : (0 : ℝ) < (invSqShiftProb n : ℝ) := by rw [invSqShiftProb_coe]; positivity
      exact_mod_cast hp_pos
    exact hpos.ne' hzero
  have hq : ∀ᵐ ω ∂Q, HasHalfLineSpeed
      (halfLineQuenchedKernel r (fun _ hn ↦ henv.measurable hn) ω) (1 / 3) := by
    have hae_eq : ∀ᵐ ω ∂Q, ∀ᶠ n : ℕ in atTop, ω n = 2 :=
      hQ ▸ ae_eventually_eq_twoPointEnv_of_summable summable_invSqShiftProb
    filter_upwards [henv.ae_forall_pos, hae_eq] with ω hpos hev
    rw [halfLineQuenchedKernel_apply]
    have hstep : ∀ᶠ k : ℕ in atTop,
        halfLineStepRatio (halfLineEdgeWeights r ω) k = (1 / 2 : ℝ) := by
      filter_upwards [eventually_ge_atTop 1, hev] with k hk h2
      have hrk : r k ω = 2 := h2
      rw [halfLineStepRatio_halfLineEdgeWeights hpos hk, hrk]; norm_num
    have hspd := hasHalfLineSpeed_of_eventually_stepRatio_eq (halfLineEdgeWeights_pos hpos)
      (by norm_num) (by norm_num) hstep
    rwa [show ((1 - (1 / 2 : ℝ)) / (1 + (1 / 2 : ℝ))) = 1 / 3 by norm_num] at hspd
  have ha : HasHalfLineSpeed (halfLineAnnealedMeasure Q r fun _ hn ↦ henv.measurable hn) (1 / 3)
    := by
    rw [hasHalfLineSpeed_iff, ae_halfLineAnnealedMeasure_iff_ae_quenched Q r
      (fun _ hn ↦ henv.measurable hn) (measurableSet_tendsto_halfLineSpeed _)]
    exact hq.mono fun _ h ↦ (hasHalfLineSpeed_iff _ _).mp h
  exact ⟨henv, hCondA, hLogDrift, hMeanInv, hNotB, hq, ha⟩

/-- Probability sequence `p_n = 1 / (n + 1) ∈ [0, 1]` for the `s_w = 1` cascade at line 183. -/
noncomputable def invSuccProb (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 1), by positivity,
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

/-- Coercion of `invSuccProb n` to `ℝ`. -/
@[simp, grind =] theorem invSuccProb_coe (n : ℕ) :
    (invSuccProb n : ℝ) = 1 / ((n : ℝ) + 1) := by rfl

/-- Product measure for Counterexample 2 (`main__1_.tex` line 183): `r_n = exp 2` with probability
`1 / (n + 1)` and `r_n = 1` otherwise. -/
noncomputable def theorem3CascadeMeasure : Measure (ℕ → ℝ) :=
  twoPointEnvMeasure (fun _ ↦ Real.exp 2) (fun _ ↦ 1) invSuccProb

/-- Definitional unfolding of `theorem3CascadeMeasure`. -/
theorem theorem3CascadeMeasure_def :
    theorem3CascadeMeasure =
      twoPointEnvMeasure (fun _ ↦ Real.exp 2) (fun _ ↦ 1) invSuccProb := by rfl

instance instIsProbabilityMeasureTheorem3Cascade : IsProbabilityMeasure theorem3CascadeMeasure := by
  rw [theorem3CascadeMeasure_def]; infer_instance

private lemma summable_one_div_nat_mul_log_sq :
    Summable fun k : ℕ ↦ 1 / (((k + 2 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2) := by
  let f : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)
  suffices hf : Summable f from (summable_nat_add_iff 2).mpr hf
  rw [← summable_condensed_iff_of_eventually_nonneg]
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hp : Summable fun k : ℕ ↦ (1 / (Real.log 2) ^ 2) * (1 / (k : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
    refine (summable_congr_atTop ?_).mp hp
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    dsimp only [f]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    field_simp [hlog2.ne', hk_pos.ne']
  · filter_upwards [eventually_ge_atTop 2] with n _
    exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (Real.log (n : ℝ))))
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_k : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
    have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log hk_pos (by exact_mod_cast Nat.le_succ k)
    dsimp only [f]; gcongr; exact_mod_cast Nat.le_succ k

/-- **Case-1 Erratum Counterexample 2 for Theorem 3 (`main__1_.tex` lines 170, 183):**
The multiplicative cascade with `r_n = exp 2` with probability `1 / (n + 1)` and `r_n = 1`
otherwise satisfies `IsRandomWeightEnv`, `HasCondA`, `¬ HasCondB`, `HasLogDrift Q r 2`, and
`HasMeanInvRatio Q r 1` (`s_w = 1`, NOT `s_w > 1`), with zero speed `v_L = 0` quenched and
annealed. -/
theorem theorem3_cascade_s_w_one :
    let Q := theorem3CascadeMeasure
    let r : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    ∃ henv : IsRandomWeightEnv Q r,
      HasCondA Q r ∧ ¬ HasCondB Q r ∧ HasMeanInvRatio Q r 1 ∧ HasLogDrift Q r 2 ∧
      (∀ᵐ ω ∂Q, HasHalfLineSpeed (halfLineQuenchedKernel r (fun _ hn ↦ henv.measurable hn) ω) 0) ∧
      HasHalfLineSpeed (halfLineAnnealedMeasure Q r fun _ hn ↦ henv.measurable hn) 0 := by
  intro Q r
  have hQ : Q = twoPointEnvMeasure (fun _ ↦ Real.exp 2) (fun _ ↦ 1) invSuccProb :=
    theorem3CascadeMeasure_def
  have henv : IsRandomWeightEnv Q r :=
    hQ ▸ isRandomWeightEnv_twoPointEnv (fun _ _ ↦ Real.exp_pos 2) (fun _ _ ↦ zero_lt_one)
  have hCondA : HasCondA Q r := by
    rw [hasCondA_iff]
    refine ⟨fun n _ ↦ hQ ▸ memLp_two_comp_twoPointEnv _ _ _ n Real.measurable_log, ?_⟩
    refine (summable_one_div_nat_mul_log_sq.mul_left 4).of_nonneg_of_le
      (fun k ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) fun k ↦ ?_
    rw [hQ, variance_log_of_hasLaw_bernoulliMeasure (hasLaw_coord_twoPointEnv _ _ _ (k + 2)),
      Real.log_exp, Real.log_one, sub_zero, invSuccProb_coe]
    have hlog_pos : 0 < Real.log ((k + 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k + 2))
    have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have h1 : 1 - 1 / (((k + 2 : ℕ) : ℝ) + 1) ≤ 1 := sub_le_self 1 (by positivity)
    have h2 : 1 / (((k + 2 : ℕ) : ℝ) + 1) ≤ 1 / ((k + 2 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hk_pos (by linarith)
    have hnum : (2 : ℝ) ^ 2 * (1 / (((k + 2 : ℕ) : ℝ) + 1)) *
        (1 - 1 / (((k + 2 : ℕ) : ℝ) + 1)) ≤ 4 * (1 / ((k + 2 : ℕ) : ℝ)) := by
      calc (2 : ℝ) ^ 2 * (1 / (((k + 2 : ℕ) : ℝ) + 1)) * (1 - 1 / (((k + 2 : ℕ) : ℝ) + 1))
          ≤ (2 : ℝ) ^ 2 * (1 / (((k + 2 : ℕ) : ℝ) + 1)) * 1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 4 * (1 / ((k + 2 : ℕ) : ℝ)) := by linarith
    calc (2 : ℝ) ^ 2 * (1 / (((k + 2 : ℕ) : ℝ) + 1)) * (1 - 1 / (((k + 2 : ℕ) : ℝ) + 1)) /
          (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2
        ≤ (4 * (1 / ((k + 2 : ℕ) : ℝ))) / (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = 4 * (1 / (((k + 2 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2)) := by
          field_simp [hk_pos.ne', hlog_pos.ne']
  have hp_tend : Tendsto (fun n : ℕ ↦ (invSuccProb n : ℝ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [invSuccProb_coe] using hlim
  have hNotB : ¬ HasCondB Q r := by
    intro hB
    obtain ⟨c, cLim, hcLim, _, hc_tend, hrc⟩ := hasCondB_iff.mp hB
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hc_tend.eventually (Ioi_mem_nhds hcLim))
    let n := max N 1
    have hcn : 1 < c n := hN n (le_max_left _ _)
    have hzero : Q {ω : ℕ → ℝ | ω n = 1} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hrc n (le_max_right _ _)))
      simp only [Set.mem_ofPred_eq, not_le] at hω ⊢; linarith
    have hpos : 0 < Q {ω : ℕ → ℝ | ω n = 1} := by
      have hlaw := hasLaw_coord_twoPointEnv (fun _ ↦ Real.exp 2) (fun _ ↦ 1) invSuccProb n
      have hset : {ω : ℕ → ℝ | ω n = 1} = (fun ω : ℕ → ℝ ↦ ω n) ⁻¹' {(1 : ℝ)} := rfl
      have hne : Real.exp 2 ≠ 1 := ne_of_gt (Real.one_lt_exp_iff.mpr (by norm_num))
      rw [hQ, hset, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton _),
        hlaw.map_eq, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
          (by simp [hne]) (by simp)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 1
      have hsymm : (0 : ℝ) < (unitInterval.symm (invSuccProb n) : ℝ) := by
        rw [unitInterval.coe_symm_eq, invSuccProb_coe]
        have : 1 / ((n : ℝ) + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      exact_mod_cast hsymm
    exact hpos.ne' hzero
  have hMeanInv : HasMeanInvRatio Q r 1 := by
    rw [hasMeanInvRatio_iff]
    refine ⟨fun n _ ↦ hQ ▸ integrable_comp_twoPointEnv _ _ _ n measurable_inv, ?_⟩
    have hint_eq (n : ℕ) : ∫ ω, (r n ω)⁻¹ ∂Q =
        (invSuccProb n : ℝ) * (Real.exp 2)⁻¹ + (1 - (invSuccProb n : ℝ)) * 1 := by
      rw [hQ, integral_comp_twoPointEnv _ _ _ n measurable_inv, inv_one]
    have hlim : Tendsto (fun n : ℕ ↦
        (invSuccProb n : ℝ) * (Real.exp 2)⁻¹ + (1 - (invSuccProb n : ℝ)) * 1)
        atTop (𝓝 (0 * (Real.exp 2)⁻¹ + (1 - 0) * 1)) :=
      (hp_tend.mul_const (Real.exp 2)⁻¹).add ((tendsto_const_nhds.sub hp_tend).mul_const 1)
    rw [show (0 : ℝ) * (Real.exp 2)⁻¹ + (1 - 0) * 1 = 1 by norm_num] at hlim
    exact hlim.congr fun n ↦ (hint_eq n).symm
  have hLogDrift : HasLogDrift Q r 2 := by
    rw [hasLogDrift_iff]
    refine ⟨fun n _ ↦ hQ ▸ integrable_comp_twoPointEnv _ _ _ n Real.measurable_log, ?_⟩
    have hreal : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, Real.log (r n ω) ∂Q) atTop (𝓝 2) := by
      have hint_eq (n : ℕ) : (n : ℝ) * ∫ ω, Real.log (r n ω) ∂Q =
          2 * (1 - (invSuccProb n : ℝ)) := by
        rw [hQ, integral_comp_twoPointEnv _ _ _ n Real.measurable_log, Real.log_exp, Real.log_one,
          invSuccProb_coe]
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp [hpos.ne']; ring
      have hlim : Tendsto (fun n : ℕ ↦ 2 * (1 - (invSuccProb n : ℝ))) atTop (𝓝 (2 * (1 - 0))) :=
        (tendsto_const_nhds.sub hp_tend).const_mul 2
      simpa [hint_eq] using hlim
    exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
  have hprob : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun k : ℕ ↦ Q.real {ω | 1 - ε ≤ (r k ω)⁻¹}) atTop (𝓝 1) := by
    intro ε hε
    have hge (k : ℕ) : 1 - (invSuccProb k : ℝ) ≤ Q.real {ω | 1 - ε ≤ (r k ω)⁻¹} := by
      have hsub : {ω : ℕ → ℝ | ω k = 1} ⊆ {ω : ℕ → ℝ | 1 - ε ≤ (r k ω)⁻¹} := by
        intro ω hω; simp only [Set.mem_ofPred_eq, r] at hω ⊢; rw [hω]; linarith [hε.1]
      have hlaw := hasLaw_coord_twoPointEnv (fun _ ↦ Real.exp 2) (fun _ ↦ 1) invSuccProb k
      have hne : Real.exp 2 ≠ 1 := ne_of_gt (Real.one_lt_exp_iff.mpr (by norm_num))
      have hmeas_eq : Q.real {ω : ℕ → ℝ | ω k = 1} = 1 - (invSuccProb k : ℝ) := by
        have hset : {ω : ℕ → ℝ | ω k = 1} = (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' {(1 : ℝ)} := rfl
        rw [hQ, measureReal_def, hset,
          ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton _), hlaw.map_eq,
          bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
            (by simp [hne]) (by simp)]
        simp [unitInterval.coe_symm_eq]
      rw [← hmeas_eq]
      exact measureReal_mono hsub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp_tend)
      tendsto_const_nhds hge (fun _ ↦ measureReal_le_one)
  obtain ⟨hq, ha⟩ := theorem3_zero_speed_repaired henv hprob
  exact ⟨henv, hCondA, hNotB, hMeanInv, hLogDrift, hq, ha⟩

/-- **Conjecture 1 (`\label{conj_1}`, `main__1_.tex` lines 185–187):**
Under Condition A and `s_w = 1`, the logarithmic drift parameter `α` determines a phase transition
at `α = 1` in the logarithmic-scale speed `lim_n (log |X_n| / log n)` of the half-line RWRE
(vanishing for `α < 1` and taking a deterministic value in `(0, 1]` for `α > 1`).
(The paper writes "under conditions A and B", though Condition B forces `s_w < 1`; the motivating
cascade at line 183 satisfies Condition A with `s_w = 1`, so this statement captures the
non-vacuous Condition A regime.) -/
def HalfLineLogScaleSpeedPhaseTransitionConjecture.{u} : Prop :=
  ∃ vLog : EReal → ℝ,
    (∀ α : EReal, α < 1 → vLog α = 0) ∧
    (∀ α : EReal, (1 : EReal) < α → 0 < vLog α ∧ vLog α ≤ 1) ∧
    ∀ {Ω_w : Type u} [MeasurableSpace Ω_w] (Q : Measure Ω_w) [IsProbabilityMeasure Q]
      (r : ℕ → Ω_w → ℝ) (α : EReal) (henv : IsRandomWeightEnv Q r),
      HasCondA Q r → HasMeanInvRatio Q r 1 → HasLogDrift Q r α → α ≠ 1 →
      ∀ᵐ x ∂(halfLineAnnealedMeasure Q r fun _ hn ↦ henv.measurable hn),
        Tendsto (fun n : ℕ ↦ Real.log (x n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 (vLog α))

/-- Definitional unfolding of `HalfLineLogScaleSpeedPhaseTransitionConjecture`. -/
theorem halfLineLogScaleSpeedPhaseTransitionConjecture_def.{u} :
    HalfLineLogScaleSpeedPhaseTransitionConjecture.{u} =
      (∃ vLog : EReal → ℝ,
        (∀ α : EReal, α < 1 → vLog α = 0) ∧
        (∀ α : EReal, (1 : EReal) < α → 0 < vLog α ∧ vLog α ≤ 1) ∧
        ∀ {Ω_w : Type u} [MeasurableSpace Ω_w] (Q : Measure Ω_w) [IsProbabilityMeasure Q]
          (r : ℕ → Ω_w → ℝ) (α : EReal) (henv : IsRandomWeightEnv Q r),
          HasCondA Q r → HasMeanInvRatio Q r 1 → HasLogDrift Q r α → α ≠ 1 →
          ∀ᵐ x ∂(halfLineAnnealedMeasure Q r fun _ hn ↦ henv.measurable hn),
            Tendsto (fun n : ℕ ↦ Real.log (x n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 (vLog α))) := by
  rfl

/-- Under `HasCondB Q r`, `s_w < 1` holds automatically, so the literal phrase "when `s_w = 1`
under conditions A and B" in `main__1_.tex` line 186 is incompatible (`¬ (HasCondB Q r ∧
HasMeanInvRatio Q r 1)`). -/
theorem not_hasMeanInvRatio_one_of_hasCondB {Ω_w : Type*} [MeasurableSpace Ω_w]
    {Q : Measure Ω_w} [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ}
    (hB : HasCondB Q r) (hs : HasMeanInvRatio Q r 1) : False :=
  (hB.lt_one_of_hasMeanInvRatio hs).ne rfl

end Theorem3ErrataAndConjecture1

/-! ### 3. RSST Birth-Death Distance-Projection Coupling and Product Independence -/

section RSSTDistanceProjection

/-- Projected half-line conductance `u_j = Z_{j + 1} w_0(j + 1)` associated with an SST of
out-degrees `deg` and level-constant edge conductances `w₀`. -/
def rsstProjectedConductance (deg : ℕ → ℕ) (w₀ : ℕ → ℝ≥0) (j : ℕ) : ℝ≥0 :=
  (rsstGenSize deg (j + 1) : ℝ≥0) * w₀ (j + 1)

/-- Function-level unfolding of `rsstProjectedConductance`. -/
theorem rsstProjectedConductance_def (deg : ℕ → ℕ) (w₀ : ℕ → ℝ≥0) :
    rsstProjectedConductance deg w₀ = fun j ↦ (rsstGenSize deg (j + 1) : ℝ≥0) * w₀ (j + 1) := by
  rfl

/-- Pointwise evaluation of `rsstProjectedConductance`. -/
@[simp, grind =] theorem rsstProjectedConductance_apply (deg : ℕ → ℕ) (w₀ : ℕ → ℝ≥0) (j : ℕ) :
    rsstProjectedConductance deg w₀ j = (rsstGenSize deg (j + 1) : ℝ≥0) * w₀ (j + 1) := by
  rfl

/-- Positivity of `rsstProjectedConductance` when `deg ≥ 1` and `w₀ k > 0` for `k ≥ 1`. -/
theorem rsstProjectedConductance_pos {deg : ℕ → ℕ} (hdeg : ∀ n, 1 ≤ deg n)
    {w₀ : ℕ → ℝ≥0} (hw₀ : ∀ k ≥ 1, 0 < w₀ k) (j : ℕ) :
    0 < rsstProjectedConductance deg w₀ j :=
  mul_pos (Nat.cast_pos.mpr (rsstGenSize_pos fun k _ ↦ hdeg k)) (hw₀ (j + 1) (by omega))

/-- Exact effective step ratio `q_k / p_k = w_k / (d_k^+ w_{k + 1})` of the projected half-line
chain on `RSSTw` (`main__1_.tex` line 199). -/
theorem halfLineStepRatio_rsstProjectedConductance {deg : ℕ → ℕ} (hdeg : ∀ n, 1 ≤ deg n)
    {w₀ : ℕ → ℝ≥0} {k : ℕ} (hk : 1 ≤ k) :
    halfLineStepRatio (rsstProjectedConductance deg w₀) k =
      (w₀ k : ℝ) / ((deg k : ℝ) * (w₀ (k + 1) : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [halfLineStepRatio_succ, rsstProjectedConductance_apply, rsstProjectedConductance_apply]
  conv_lhs => rhs; rw [rsstGenSize_succ]
  push_cast
  have hZ : (rsstGenSize deg (m + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (rsstGenSize_pos fun i _ ↦ hdeg i).ne'
  field_simp [hZ]

/-- Specialization of `halfLineStepRatio_rsstProjectedConductance` to multiplicative edge weights
`w₀ k = (envWeight r k ω).toNNReal`: `halfLineStepRatio u k = ((deg k : ℝ) * r (k + 1) ω)⁻¹`. -/
theorem halfLineStepRatio_rsstProjectedConductance_envWeight {Ω_w : Type*} {deg : ℕ → ℕ}
    (hdeg : ∀ n, 1 ≤ deg n) {r : ℕ → Ω_w → ℝ} {ω : Ω_w} (hr : ∀ j ≥ 1, 0 < r j ω)
    {k : ℕ} (hk : 1 ≤ k) :
    halfLineStepRatio (rsstProjectedConductance deg (halfLineEdgeWeights r ω)) k =
      ((deg k : ℝ) * r (k + 1) ω)⁻¹ := by
  rw [halfLineStepRatio_rsstProjectedConductance hdeg hk, halfLineEdgeWeights_apply,
    halfLineEdgeWeights_apply,
    Real.coe_toNNReal _ (envWeight_nonneg fun i hi ↦ (hr i (Finset.mem_Icc.mp hi).1).le),
    Real.coe_toNNReal _ (envWeight_nonneg fun i hi ↦ (hr i (Finset.mem_Icc.mp hi).1).le),
    envWeight_succ]
  have hw : envWeight r k ω ≠ 0 :=
    (envWeight_pos fun i hi ↦ hr i (Finset.mem_Icc.mp hi).1).ne'
  have hd : (deg k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg k; omega)
  have hrk : r (k + 1) ω ≠ 0 := (hr (k + 1) (by omega)).ne'
  field_simp [hw, hd, hrk]

private lemma rsstConductance_const_snoc (deg : ℕ → ℕ) (w₀ : ℕ → ℝ≥0)
    (v : SphericallySymmetricVertex deg) (j : ℕ) (hj : j < deg v.1.length) :
    rsstConductance deg (fun k _ ↦ w₀ k) v (v.snoc j hj) = w₀ (v.1.length + 1) := by
  have hch : v.snoc j hj ≠ .root deg ∧ (v.snoc j hj).parent = v :=
    SphericallySymmetricVertex.eq_snoc_parent_iff.mp ⟨j, hj, rfl⟩
  rw [rsstConductance_apply, ite_eq_left_iff.mpr fun h ↦ absurd hch h,
    SphericallySymmetricVertex.snoc_val, List.length_append, List.length_singleton]

private lemma rsstConductance_const_parent (deg : ℕ → ℕ) (w₀ : ℕ → ℝ≥0)
    {v : SphericallySymmetricVertex deg} (hv : v ≠ .root deg) :
    rsstConductance deg (fun k _ ↦ w₀ k) v v.parent = w₀ v.1.length := by
  have h1 : ¬ (v.parent ≠ .root deg ∧ v.parent.parent = v) := by
    rintro ⟨_, heq⟩
    have hlen := congrArg (fun u : SphericallySymmetricVertex deg ↦ u.1.length) heq
    rw [SphericallySymmetricVertex.parent_val, SphericallySymmetricVertex.parent_val,
      List.length_dropLast, List.length_dropLast] at hlen
    have hvlen : 0 < v.1.length := List.length_pos_iff.mpr fun hnil ↦
      hv (Subtype.ext (by rw [SphericallySymmetricVertex.root_val, hnil]))
    omega
  rw [rsstConductance_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hv, rfl⟩ h]

private def rsstChildrenFinset (deg : ℕ → ℕ) (v : SphericallySymmetricVertex deg) :
    Finset (SphericallySymmetricVertex deg) :=
  (Finset.univ : Finset (Fin (deg v.1.length))).image fun j ↦ v.snoc j.1 j.2

private lemma card_rsstChildrenFinset (deg : ℕ → ℕ) (v : SphericallySymmetricVertex deg) :
    (rsstChildrenFinset deg v).card = deg v.1.length := by
  rw [rsstChildrenFinset, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have hval := congrArg Subtype.val hij
    simp only [SphericallySymmetricVertex.snoc_val, List.append_cancel_left_eq,
      List.singleton_inj] at hval
    exact Fin.ext hval

private lemma mem_rsstChildrenFinset_iff (deg : ℕ → ℕ) (v u : SphericallySymmetricVertex deg) :
    u ∈ rsstChildrenFinset deg v ↔ u ≠ .root deg ∧ u.parent = v := by
  rw [← SphericallySymmetricVertex.eq_snoc_parent_iff, rsstChildrenFinset, Finset.mem_image]
  constructor
  · rintro ⟨j, _, rfl⟩; exact ⟨j.1, j.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩

private lemma support_rsstConductance_subset (deg : ℕ → ℕ) (w₀ : ℕ → ℝ≥0)
    (v : SphericallySymmetricVertex deg) :
    Function.support (rsstConductance deg (fun k _ ↦ w₀ k) v) ⊆
      ((if v = .root deg then rsstChildrenFinset deg v
        else insert v.parent (rsstChildrenFinset deg v) : Finset _) : Set _) := by
  intro u hu
  simp only [Function.mem_support, ne_eq, rsstConductance_apply] at hu
  split_ifs at hu with h1 h2
  · have hmem : u ∈ rsstChildrenFinset deg v := (mem_rsstChildrenFinset_iff deg v u).mpr h1
    split_ifs <;> simp [hmem]
  · have hne : v ≠ .root deg := h2.1
    simp only [hne, ↓reduceIte, Finset.coe_insert, Set.mem_insert_iff, h2.2.symm, true_or]
  · exact absurd rfl hu

/-- Total vertex conductance at the root of a level-weighted SST is `deg 0 * w₀ 1`. -/
theorem infVertexConductance_rsst_root (deg : ℕ → ℕ) (w₀ : ℕ → ℝ≥0) :
    infVertexConductance (rsstConductance deg (fun k _ ↦ w₀ k)) (.root deg) =
      (deg 0 : ℝ) * (w₀ 1 : ℝ) := by
  have hsub := support_rsstConductance_subset deg w₀ (.root deg)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hsub
  rw [infVertexConductance_eq_sum _ _ hsub]
  have hterm : ∀ u ∈ rsstChildrenFinset deg (.root deg),
      (rsstConductance deg (fun k _ ↦ w₀ k) (.root deg) u : ℝ) = (w₀ 1 : ℝ) := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := SphericallySymmetricVertex.eq_snoc_parent_iff.mpr
      ((mem_rsstChildrenFinset_iff deg (.root deg) u).mp hu)
    rw [rsstConductance_const_snoc, SphericallySymmetricVertex.root_val, List.length_nil, zero_add]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_rsstChildrenFinset,
    SphericallySymmetricVertex.root_val, List.length_nil, nsmul_eq_mul]

/-- Total vertex conductance at a non-root vertex `v` of a level-weighted SST is
`w₀ (v.1.length) + deg (v.1.length) * w₀ (v.1.length + 1)`. -/
theorem infVertexConductance_rsst_ne_root (deg : ℕ → ℕ) (w₀ : ℕ → ℝ≥0)
    {v : SphericallySymmetricVertex deg} (hv : v ≠ .root deg) :
    infVertexConductance (rsstConductance deg (fun k _ ↦ w₀ k)) v =
      (w₀ v.1.length : ℝ) + (deg v.1.length : ℝ) * (w₀ (v.1.length + 1) : ℝ) := by
  have hsub := support_rsstConductance_subset deg w₀ v
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv] at hsub
  have hnotmem : v.parent ∉ rsstChildrenFinset deg v := by
    rw [mem_rsstChildrenFinset_iff]; rintro ⟨_, heq⟩
    have hlen := congrArg (fun u : SphericallySymmetricVertex deg ↦ u.1.length) heq
    rw [SphericallySymmetricVertex.parent_val, SphericallySymmetricVertex.parent_val,
      List.length_dropLast, List.length_dropLast] at hlen
    have hvlen : 0 < v.1.length := List.length_pos_iff.mpr fun hnil ↦
      hv (Subtype.ext (by rw [SphericallySymmetricVertex.root_val, hnil]))
    omega
  rw [infVertexConductance_eq_sum _ _ hsub, Finset.sum_insert hnotmem,
    rsstConductance_const_parent deg w₀ hv]
  have hterm : ∀ u ∈ rsstChildrenFinset deg v,
      (rsstConductance deg (fun k _ ↦ w₀ k) v u : ℝ) = (w₀ (v.1.length + 1) : ℝ) := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := SphericallySymmetricVertex.eq_snoc_parent_iff.mpr
      ((mem_rsstChildrenFinset_iff deg v u).mp hu)
    rw [rsstConductance_const_snoc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_rsstChildrenFinset, nsmul_eq_mul]

/-- One-step transition kernel projection: pushing `infConductanceKernel` of a level-weighted SST
forward along vertex depth `v ↦ v.1.length` yields
`halfLineKernel (rsstProjectedConductance deg w₀)`. -/
theorem infConductanceKernel_rsst_map_length {deg : ℕ → ℕ} (hdeg : ∀ n, 1 ≤ deg n)
    {w₀ : ℕ → ℝ≥0} (hw₀ : ∀ k ≥ 1, 0 < w₀ k) (v : SphericallySymmetricVertex deg) :
    (infConductanceKernel (rsstConductance deg (fun k _ ↦ w₀ k)) v).map (fun u ↦ u.1.length) =
      halfLineKernel (rsstProjectedConductance deg w₀) v.1.length := by
  classical
  let c := rsstConductance deg (fun k _ ↦ w₀ k)
  let u := rsstProjectedConductance deg w₀
  have hu_pos : ∀ j, 0 < u j := rsstProjectedConductance_pos hdeg hw₀
  have hfin : (Function.support (c v)).Finite :=
    (isLocallyFiniteConductance_rsst deg _).finite_support v
  have hmeas_len : Measurable (fun w : SphericallySymmetricVertex deg ↦ w.1.length) :=
    measurable_of_countable _
  have hpos_v : 0 < infVertexConductance c v := by
    by_cases hv : v = .root deg
    · rw [hv, infVertexConductance_rsst_root]
      exact mul_pos (Nat.cast_pos.mpr (hdeg 0)) (NNReal.coe_pos.mpr (hw₀ 1 le_rfl))
    · rw [infVertexConductance_rsst_ne_root deg w₀ hv]
      have hvlen : 1 ≤ v.1.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr fun hnil ↦
        hv (Subtype.ext (by rw [SphericallySymmetricVertex.root_val, hnil])))
      exact add_pos (NNReal.coe_pos.mpr (hw₀ _ hvlen))
        (mul_pos (Nat.cast_pos.mpr (hdeg _)) (NNReal.coe_pos.mpr (hw₀ _ (by omega))))
  let S : Finset (SphericallySymmetricVertex deg) :=
    if v = .root deg then rsstChildrenFinset deg v
    else insert v.parent (rsstChildrenFinset deg v)
  have hmeas_set (m : ℕ) : (infConductanceKernel c v).map (fun w ↦ w.1.length) {m} =
      ∑ w ∈ S.filter (fun w ↦ w.1.length = m),
        ENNReal.ofReal ((c v w : ℝ) / infVertexConductance c v) := by
    rw [Measure.map_apply hmeas_len (measurableSet_singleton m), infConductanceKernel_apply]
    split_ifs with h
    · rw [Measure.sum_apply _ (hmeas_len (measurableSet_singleton m))]
      have hsub := support_rsstConductance_subset deg w₀ v
      have hsum_eq : (∑' w : SphericallySymmetricVertex deg,
          (ENNReal.ofReal ((c v w : ℝ) / infVertexConductance c v) • Measure.dirac w)
            ((fun w : SphericallySymmetricVertex deg ↦ w.1.length) ⁻¹' {m})) =
          ∑ w ∈ S, (ENNReal.ofReal ((c v w : ℝ) / infVertexConductance c v) • Measure.dirac w)
            ((fun w : SphericallySymmetricVertex deg ↦ w.1.length) ⁻¹' {m}) := by
        refine tsum_eq_sum fun w hw ↦ ?_
        have hc0 : c v w = 0 := by
          by_contra hne
          exact hw (Finset.mem_coe.mp (hsub (Function.mem_support.mpr hne)))
        simp [hc0]
      rw [hsum_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (hmeas_len (measurableSet_singleton m))]
      by_cases hwm : w.1.length = m
      · simp [hwm]
      · simp [hwm]
    · exact absurd ⟨hfin, hpos_v⟩ h
  refine Measure.ext_of_singleton fun m ↦ ?_
  rw [hmeas_set m]
  by_cases hv : v = .root deg
  · subst hv
    have hS : S = rsstChildrenFinset deg (.root deg) := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hlen_root : (SphericallySymmetricVertex.root deg).1.length = 0 := by simp
    rw [hS, hlen_root, halfLineKernel_zero_of_pos (hu_pos 0)]
    have hfilt : (rsstChildrenFinset deg (.root deg)).filter (fun w ↦ w.1.length = m) =
        if m = 1 then rsstChildrenFinset deg (.root deg) else ∅ := by
      ext w
      simp only [Finset.mem_filter]
      split_ifs with hm
      · subst hm
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        obtain ⟨j, hj, rfl⟩ := SphericallySymmetricVertex.eq_snoc_parent_iff.mpr
          ((mem_rsstChildrenFinset_iff deg (.root deg) w).mp h)
        simp
      · refine ⟨fun ⟨h, hlen⟩ ↦ ?_, by simp⟩
        obtain ⟨j, hj, rfl⟩ := SphericallySymmetricVertex.eq_snoc_parent_iff.mpr
          ((mem_rsstChildrenFinset_iff deg (.root deg) w).mp h)
        exact absurd (by simp : (SphericallySymmetricVertex.snoc (.root deg) j hj).1.length = 1)
          (hlen ▸ hm)
    rw [hfilt]
    split_ifs with hm
    · subst hm
      rw [Measure.dirac_apply' _ (measurableSet_singleton 1), Set.indicator_of_mem rfl,
        Pi.one_apply]
      have hterm : ∀ w ∈ rsstChildrenFinset deg (.root deg),
          ENNReal.ofReal ((c (.root deg) w : ℝ) / infVertexConductance c (.root deg)) =
            ENNReal.ofReal ((w₀ 1 : ℝ) / ((deg 0 : ℝ) * (w₀ 1 : ℝ))) := by
        intro w hw
        obtain ⟨j, hj, rfl⟩ := SphericallySymmetricVertex.eq_snoc_parent_iff.mpr
          ((mem_rsstChildrenFinset_iff deg (.root deg) w).mp hw)
        dsimp only [c]
        rw [rsstConductance_const_snoc, infVertexConductance_rsst_root,
          SphericallySymmetricVertex.root_val, List.length_nil, zero_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_rsstChildrenFinset,
        SphericallySymmetricVertex.root_val, List.length_nil, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have h0 : (deg 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg 0; omega)
      have h1 : (w₀ 1 : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hw₀ 1 le_rfl)).ne'
      rw [show (deg 0 : ℝ) * ((w₀ 1 : ℝ) / ((deg 0 : ℝ) * (w₀ 1 : ℝ))) = 1 by
        field_simp [h0, h1], ENNReal.ofReal_one]
    · simp [hm]
  · have hlen_ne : v.1.length ≠ 0 := fun hnil ↦
      hv (Subtype.ext (by rw [SphericallySymmetricVertex.root_val,
        List.length_eq_zero_iff.mp hnil]))
    obtain ⟨k, hk⟩ : ∃ k : ℕ, v.1.length = k + 1 := Nat.exists_eq_succ_of_ne_zero hlen_ne
    have hS : S = insert v.parent (rsstChildrenFinset deg v) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hv
    have hpar_len : v.parent.1.length = k := by
      rw [SphericallySymmetricVertex.parent_val, List.length_dropLast, hk, Nat.add_sub_cancel]
    have hch_len : ∀ w ∈ rsstChildrenFinset deg v, w.1.length = k + 2 := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := SphericallySymmetricVertex.eq_snoc_parent_iff.mpr
        ((mem_rsstChildrenFinset_iff deg v w).mp hw)
      simp [hk]
    rw [hS, hk, Finset.filter_insert]
    have hden_pos : (0 : ℝ) < (w₀ (k + 1) : ℝ) + (deg (k + 1) : ℝ) * (w₀ (k + 2) : ℝ) :=
      add_pos (NNReal.coe_pos.mpr (hw₀ (k + 1) (by omega)))
        (mul_pos (Nat.cast_pos.mpr (hdeg (k + 1))) (NNReal.coe_pos.mpr (hw₀ (k + 2) (by omega))))
    have hratio_eq : halfLineStepRatio u (k + 1) =
        (w₀ (k + 1) : ℝ) / ((deg (k + 1) : ℝ) * (w₀ (k + 2) : ℝ)) := by
      simpa [u] using halfLineStepRatio_rsstProjectedConductance hdeg (k := k + 1) (by omega)
    by_cases hmk : m = k
    · subst hmk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hpar_len h]
      have hfilt_ch : (rsstChildrenFinset deg v).filter (fun w ↦ w.1.length = m) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hw; rw [hch_len w hw]; omega
      rw [hfilt_ch, Finset.sum_insert (by simp), Finset.sum_empty, add_zero,
        halfLineKernel_succ_apply_left hu_pos m]
      dsimp only [c]
      rw [rsstConductance_const_parent deg w₀ hv, infVertexConductance_rsst_ne_root deg w₀ hv, hk,
        hratio_eq]
      have hd_ne : (deg (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg (m + 1); omega)
      have hw2_ne : (w₀ (m + 2) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hw₀ (m + 2) (by omega))).ne'
      congr 1
      field_simp [hd_ne, hw2_ne, hden_pos.ne']
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hpar_len.symm.trans h).symm hmk]
      by_cases hmk2 : m = k + 2
      · subst hmk2
        have hfilt_ch : (rsstChildrenFinset deg v).filter (fun w ↦ w.1.length = k + 2) =
            rsstChildrenFinset deg v :=
          Finset.filter_true_of_mem fun w hw ↦ hch_len w hw
        rw [hfilt_ch, halfLineKernel_succ_apply_right hu_pos k]
        have hterm : ∀ w ∈ rsstChildrenFinset deg v,
            ENNReal.ofReal ((c v w : ℝ) / infVertexConductance c v) =
              ENNReal.ofReal ((w₀ (k + 2) : ℝ) /
                ((w₀ (k + 1) : ℝ) + (deg (k + 1) : ℝ) * (w₀ (k + 2) : ℝ))) := by
          intro w hw
          obtain ⟨j, hj, rfl⟩ := SphericallySymmetricVertex.eq_snoc_parent_iff.mpr
            ((mem_rsstChildrenFinset_iff deg v w).mp hw)
          dsimp only [c]
          rw [rsstConductance_const_snoc, infVertexConductance_rsst_ne_root deg w₀ hv, hk]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_rsstChildrenFinset, hk,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          hratio_eq]
        have hd_ne : (deg (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg (k + 1); omega)
        have hw2_ne : (w₀ (k + 2) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hw₀ (k + 2) (by omega))).ne'
        congr 1
        field_simp [hd_ne, hw2_ne, hden_pos.ne']
        ring
      · have hfilt_ch : (rsstChildrenFinset deg v).filter (fun w ↦ w.1.length = m) = ∅ := by
          ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hw; rw [hch_len w hw]; exact Ne.symm hmk2
        rw [hfilt_ch, Finset.sum_empty,
          halfLineKernel_apply_singleton_eq_zero hu_pos (by omega) (by omega)]

/-- **Subtype RSST distance projection (`main__1_.tex` lines 199–203):** the distance-to-root
process `n ↦ (X_n).1.length` of a level-weighted RW on `SphericallySymmetricVertex deg` has the
exact law of the half-line Markov chain `halfLineKernel (rsstProjectedConductance deg w₀)` started
at `0`. -/
theorem markovChainLaw_rsst_map_length {deg : ℕ → ℕ} (hdeg : ∀ n, 1 ≤ deg n)
    {w₀ : ℕ → ℝ≥0} (hw₀ : ∀ k ≥ 1, 0 < w₀ k) :
    (markovChainLaw (Measure.dirac (.root deg))
        (infConductanceKernel (rsstConductance deg (fun k _ ↦ w₀ k)))).map
        (fun x n ↦ (x n).1.length) =
      markovChainLaw (Measure.dirac 0) (halfLineKernel (rsstProjectedConductance deg w₀)) := by
  have hcomp := Measure.markovChainLaw_map_comp (Measure.dirac (.root deg))
    (infConductanceKernel (rsstConductance deg (fun k _ ↦ w₀ k)))
    (halfLineKernel (rsstProjectedConductance deg w₀))
    (measurable_of_countable (fun v : SphericallySymmetricVertex deg ↦ v.1.length))
    (infConductanceKernel_rsst_map_length hdeg hw₀)
  simpa [Measure.map_dirac' (measurable_of_countable _), SphericallySymmetricVertex.root_val]
    using hcomp

/-- **Ambient `List ℕ` RSST distance projection (`main__1_.tex` lines 199–203):** pushing the
ambient `rsstAmbientConductance` Markov chain law on `ℕ → List ℕ` forward under
`x ↦ (fun n ↦ (x n).length)` recovers `markovChainLaw (Measure.dirac 0) (halfLineKernel ...)`. -/
theorem markovChainLaw_rsstAmbient_map_length {deg : ℕ → ℕ} (hdeg : ∀ n, 1 ≤ deg n)
    {w₀ : ℕ → ℝ≥0} (hw₀ : ∀ k ≥ 1, 0 < w₀ k) :
    (markovChainLaw (Measure.dirac ([] : List ℕ))
        (infConductanceKernel (rsstAmbientConductance deg (fun k _ ↦ w₀ k)))).map
        (fun x n ↦ (x n).length) =
      markovChainLaw (Measure.dirac 0) (halfLineKernel (rsstProjectedConductance deg w₀)) := by
  have hsub : (markovChainLaw (Measure.dirac (.root deg))
      (infConductanceKernel (rsstConductance deg (fun k _ ↦ w₀ k)))).map (fun x n ↦ (x n).1) =
      markovChainLaw (Measure.dirac ([] : List ℕ))
        (infConductanceKernel (rsstAmbientConductance deg (fun k _ ↦ w₀ k))) := by
    have hpos : ∀ u ∈ rsstValidSet deg,
        0 < infVertexConductance (rsstAmbientConductance deg (fun k _ ↦ w₀ k)) u := by
      intro u hu
      have hfin := (isLocallyFiniteConductance_rsstAmbient deg (fun k _ ↦ w₀ k)).finite_support u
      let u' : SphericallySymmetricVertex deg := ⟨u, hu⟩
      have hsub_eq : infVertexConductance (rsstAmbientConductance deg (fun k _ ↦ w₀ k)) u =
          infVertexConductance (rsstConductance deg (fun k _ ↦ w₀ k)) u' := by
        have h1 := infVertexConductance_restrictConductance (⟨u, hu⟩ : rsstValidSet deg) hfin
          (fun v hv ↦ rsstAmbientConductance_eq_zero_of_notMem deg _ (Or.inr hv))
        rw [restrictConductance_rsstAmbientConductance] at h1
        exact h1.symm
      rw [hsub_eq]
      by_cases hroot : u' = SphericallySymmetricVertex.root deg
      · rw [hroot, infVertexConductance_rsst_root]
        exact mul_pos (Nat.cast_pos.mpr (hdeg 0)) (NNReal.coe_pos.mpr (hw₀ 1 le_rfl))
      · rw [infVertexConductance_rsst_ne_root deg w₀ hroot]
        have hlen : 1 ≤ u.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr fun hnil ↦
          hroot (Subtype.ext (by rw [SphericallySymmetricVertex.root_val]; exact hnil)))
        exact add_pos (NNReal.coe_pos.mpr (hw₀ _ hlen))
          (mul_pos (Nat.cast_pos.mpr (hdeg _)) (NNReal.coe_pos.mpr (hw₀ _ (by omega))))
    have hroot_mem : ([] : List ℕ) ∈ rsstValidSet deg := by
      rw [mem_rsstValidSet_iff]; intro i hi; simp at hi
    have hmap := markovChainLaw_map_subtype_val
      (isLocallyFiniteConductance_rsstAmbient deg (fun k _ ↦ w₀ k))
      (fun _ _ h ↦ rsstAmbientConductance_eq_zero_of_notMem deg _ h) hpos hroot_mem
    rw [restrictConductance_rsstAmbientConductance] at hmap
    have hroot_eq : (⟨[], hroot_mem⟩ : rsstValidSet deg) =
        SphericallySymmetricVertex.root deg :=
      Subtype.ext (SphericallySymmetricVertex.root_val deg).symm
    rwa [hroot_eq] at hmap
  have hmeas_len : Measurable (fun (x : ℕ → List ℕ) (n : ℕ) ↦ (x n).length) :=
    measurable_pi_iff.mpr fun n ↦ (measurable_of_countable _).comp (measurable_pi_apply n)
  have hmeas_val : Measurable (fun (x : ℕ → SphericallySymmetricVertex deg) (n : ℕ) ↦ (x n).1) :=
    measurable_pi_iff.mpr fun n ↦ measurable_subtype_coe.comp (measurable_pi_apply n)
  rw [← hsub, Measure.map_map hmeas_len hmeas_val]
  exact markovChainLaw_rsst_map_length hdeg hw₀

/-- Speed equivalence between the ambient RSSTw walk and its projected half-line birth-death chain.
-/
theorem hasTreeWalkSpeed_iff_hasHalfLineSpeed_rsstAmbient {deg : ℕ → ℕ} (hdeg : ∀ n, 1 ≤ deg n)
    {w₀ : ℕ → ℝ≥0} (hw₀ : ∀ k ≥ 1, 0 < w₀ k) (v : ℝ) :
    HasTreeWalkSpeed
        (markovChainLaw (Measure.dirac ([] : List ℕ))
          (infConductanceKernel (rsstAmbientConductance deg (fun k _ ↦ w₀ k)))) v ↔
      HasHalfLineSpeed
        (markovChainLaw (Measure.dirac 0)
          (halfLineKernel (rsstProjectedConductance deg w₀))) v := by
  have hmeas_len : Measurable (fun (x : ℕ → List ℕ) (n : ℕ) ↦ (x n).length) :=
    measurable_pi_iff.mpr fun n ↦ (measurable_of_countable _).comp (measurable_pi_apply n)
  rw [hasTreeWalkSpeed_iff, hasHalfLineSpeed_iff, ← markovChainLaw_rsstAmbient_map_length hdeg hw₀,
    ae_map_iff hmeas_len.aemeasurable (measurableSet_tendsto_halfLineSpeed v)]

/-- Under `IsRSST P dPlus D` and `IsRandomWeightEnv Q r`, the effective step ratios
`s_k(ω₁, ω₂) = (d_k^+(ω₁) * r_{k + 1}(ω₂))⁻¹` (`k ≥ 1`) are mutually independent under `P.prod Q`.
-/
theorem iIndepFun_prod_rsst_env {Ω_d Ω_w : Type*} [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]
    {P : Measure Ω_d} {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {r : ℕ → Ω_w → ℝ}
    (hRSST : IsRSST P dPlus D) (henv : IsRandomWeightEnv Q r) :
    iIndepFun (fun (i : {k : ℕ // 1 ≤ k}) (ω : Ω_d × Ω_w) ↦
      ((dPlus i.1 ω.1 : ℝ) * r (i.1 + 1) ω.2)⁻¹) (P.prod Q) := by
  have hd_ind : iIndepFun (fun (i : {k : ℕ // 1 ≤ k}) (ω₁ : Ω_d) ↦ dPlus i.1 ω₁) P :=
    hRSST.iIndepFun.precomp Subtype.val_injective
  have hr_ind : iIndepFun (fun (i : {k : ℕ // 1 ≤ k}) (ω₂ : Ω_w) ↦ r (i.1 + 1) ω₂) Q := by
    have hinj : Function.Injective
        (fun i : {k : ℕ // 1 ≤ k} ↦ (⟨i.1 + 1, by omega⟩ : {k : ℕ // 1 ≤ k})) :=
      fun _ _ h ↦ Subtype.ext (Nat.succ.inj (congrArg Subtype.val h))
    exact henv.iIndepFun.precomp hinj
  have hpair_ind : iIndepFun (fun (i : {k : ℕ // 1 ≤ k}) (ω : Ω_d × Ω_w) ↦
      (dPlus i.1 ω.1, r (i.1 + 1) ω.2)) (P.prod Q) := by
    classical
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let Z : {k : ℕ // 1 ≤ k} → Ω_d × Ω_w → ℕ × ℝ := fun i ω ↦ (dPlus i.1 ω.1, r (i.1 + 1) ω.2)
    have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
      ((hRSST.measurable i.1).comp measurable_fst).prodMk
        ((henv.measurable (by omega : 1 ≤ i.1 + 1)).comp measurable_snd)
    have hS_meas : MeasurableSet (⋂ i ∈ S, Z i ⁻¹' sets i) :=
      Finset.measurableSet_biInter S fun i hi ↦ (hsets i hi).preimage (hZ_meas i)
    let f : {k : ℕ // 1 ≤ k} → ℕ → ℝ≥0∞ := fun i x ↦
      if hi : i ∈ S then Q ((fun ω₂ ↦ r (i.1 + 1) ω₂) ⁻¹' (Prod.mk x ⁻¹' sets i)) else 1
    have hf_meas : ∀ i, Measurable (f i) := fun _ ↦ measurable_of_countable _
    have hf_ind : iIndepFun (fun i ω₁ ↦ f i (dPlus i.1 ω₁)) P := hd_ind.comp f hf_meas
    have hprod_eq : (P.prod Q) (⋂ i ∈ S, Z i ⁻¹' sets i) =
        ∫⁻ ω₁, ∏ i ∈ S, f i (dPlus i.1 ω₁) ∂P := by
      rw [Measure.prod_apply hS_meas]
      refine lintegral_congr fun ω₁ ↦ ?_
      have hpre : Prod.mk ω₁ ⁻¹' (⋂ i ∈ S, Z i ⁻¹' sets i) =
          ⋂ i ∈ S, (fun ω₂ ↦ r (i.1 + 1) ω₂) ⁻¹' (Prod.mk (dPlus i.1 ω₁) ⁻¹' sets i) := by
        ext ω₂; simp [Z]
      rw [hpre, hr_ind.meas_biInter fun i hi ↦
        ⟨Prod.mk (dPlus i.1 ω₁) ⁻¹' sets i, (hsets i hi).preimage measurable_prodMk_left, rfl⟩]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [f, hi]
    rw [hprod_eq, lintegral_prod_eq_prod_lintegral_of_indepFun S (fun i ω₁ ↦ f i (dPlus i.1 ω₁))
      hf_ind fun i ↦ (hf_meas i).comp (hRSST.measurable i.1)]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Measure.prod_apply ((hsets i hi).preimage (hZ_meas i))]
    refine lintegral_congr fun ω₁ ↦ ?_
    simp [f, hi, Z, Set.preimage]
  exact hpair_ind.comp (fun _ (p : ℕ × ℝ) ↦ ((p.1 : ℝ) * p.2)⁻¹)
    (fun _ ↦ ((measurable_of_countable _).comp measurable_fst |>.mul measurable_snd).inv)

end RSSTDistanceProjection

end Papers.arxiv_2609_30648
