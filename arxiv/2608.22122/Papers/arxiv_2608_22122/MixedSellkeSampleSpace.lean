/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Izyumtseva, Wasiur R. KhudaBukhsh, M.
   Gabriela M. Gomes, Grzegorz A. Rempala, "From Individual-Based Stochastic Epidemics to
   Heterogeneous SIR Equations", arXiv:2608.22122v1, https://arxiv.org/abs/2608.22122v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_22122.MixedSellkeModel
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Count

import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Canonical Product Space, Thresholds, and Recovery Clock for the Mixed-Sellke Model

This module constructs the canonical product probability space
`(MixedSellkeSampleSpace, mixedSellkeMeasure μ)`, the i.i.d. resistance thresholds
`witnessThreshold j`, and the unit-rate recovery Poisson process `witnessClock`, proving their
exact marginal laws, mutual independence, and pathwise càdlàg/unit-jump regularity.

## Main declarations

- `Papers.«arxiv-2608.22122».MixedSellkeSampleSpace` and
  `Papers.«arxiv-2608.22122».mixedSellkeMeasure`: product space `(ℕ → ℝ × ℝ) × (ℕ → ℝ≥0)` with
  probability measure `(μ × Exp(1))^ℕ × Exp(1)^ℕ`.
- `Papers.«arxiv-2608.22122».witnessThreshold`: i.i.d. Sellke thresholds with law
  `mixedSellkeThresholdLaw μ`.
- `Papers.«arxiv-2608.22122».witnessClockNat` and
  `Papers.«arxiv-2608.22122».witnessClock`: monotone right-continuous unit-jump Poisson recovery
  clock `Y_R` with `Poisson(x)` marginals.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_22122

/-- Canonical product sample space `(ℕ → ℝ × ℝ) × (ℕ → ℝ≥0)` for a mixed-Sellke epidemic:
the first factor carries i.i.d. `(Λ_j, E_j)` pairs and the second factor carries the unit-rate
exponential interarrival sequence generating the recovery Poisson clock `Y_R`. -/
abbrev MixedSellkeSampleSpace : Type :=
  (ℕ → ℝ × ℝ) × (ℕ → ℝ≥0)

/-- Product probability measure on `MixedSellkeSampleSpace` built from `(μ × Exp(1))^ℕ` and
`Exp(1)^ℕ` on `ℝ≥0`. -/
noncomputable def mixedSellkeMeasure (μ : Measure ℝ) : Measure MixedSellkeSampleSpace :=
  (Measure.infinitePi fun _ : ℕ ↦ μ.prod (expMeasure 1)).prod
    (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1)

/-- `mixedSellkeMeasure μ` is a probability measure whenever `μ` is. -/
instance isProbabilityMeasure_mixedSellkeMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (mixedSellkeMeasure μ) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure one_pos
  dsimp only [mixedSellkeMeasure]
  infer_instance

section CoordinatesAndLaws

private noncomputable def clampPosReal (x : ℝ) : ℝ :=
  if 0 < x then x else 1

private lemma clampPosReal_pos (x : ℝ) : 0 < clampPosReal x := by
  unfold clampPosReal
  split_ifs with h
  · exact h
  · exact one_pos

private lemma measurable_clampPosReal : Measurable clampPosReal :=
  Measurable.ite measurableSet_Ioi measurable_id measurable_const

/-- Pathwise Sellke resistance threshold `Q_j(ω)` on `MixedSellkeSampleSpace`, clamping the
`Exp(1)` coordinate off a null set to remain strictly positive everywhere. -/
noncomputable def witnessThreshold (j : ℕ) (ω : MixedSellkeSampleSpace) : ℝ≥0∞ :=
  sellkeThresholdOfPair ((ω.1 j).1, clampPosReal (ω.1 j).2)

/-- Strict positivity `0 < witnessThreshold j ω` everywhere on `MixedSellkeSampleSpace`. -/
theorem witnessThreshold_pos (j : ℕ) (ω : MixedSellkeSampleSpace) :
    0 < witnessThreshold j ω := by
  unfold witnessThreshold
  rw [sellkeThresholdOfPair_def]
  by_cases h : (ω.1 j).1 ≤ 0
  · simp [h]
  · simp only [h, ite_false, ENNReal.ofReal_pos]
    exact div_pos (clampPosReal_pos _) (not_le.mp h)

/-- Measurability of `witnessThreshold j`. -/
theorem measurable_witnessThreshold (j : ℕ) : Measurable (witnessThreshold j) := by
  unfold witnessThreshold
  have hpair : Measurable fun ω : MixedSellkeSampleSpace ↦
      ((ω.1 j).1, clampPosReal (ω.1 j).2) :=
    (measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)).prodMk
      (measurable_clampPosReal.comp (measurable_snd.comp ((measurable_pi_apply j).comp
        measurable_fst)))
  exact measurable_sellkeThresholdOfPair.comp hpair

/-- Common unconditional threshold distribution `witnessThreshold j ~ mixedSellkeThresholdLaw μ`. -/
theorem hasLaw_witnessThreshold (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ℕ) :
    HasLaw (witnessThreshold j) (mixedSellkeThresholdLaw μ) (mixedSellkeMeasure μ) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure one_pos
  let P₁ := Measure.infinitePi fun _ : ℕ ↦ μ.prod (expMeasure (1 : ℝ))
  have hmp_fst : MeasurePreserving Prod.fst (mixedSellkeMeasure μ) P₁ := measurePreserving_fst
  have hmp_eval : MeasurePreserving (Function.eval j) P₁ (μ.prod (expMeasure (1 : ℝ))) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ.prod (expMeasure (1 : ℝ))) j
  have hmp_pair : MeasurePreserving (fun ω : MixedSellkeSampleSpace ↦ ω.1 j)
      (mixedSellkeMeasure μ) (μ.prod (expMeasure (1 : ℝ))) := hmp_eval.comp hmp_fst
  have hmp_snd : MeasurePreserving (fun ω : MixedSellkeSampleSpace ↦ (ω.1 j).2)
      (mixedSellkeMeasure μ) (expMeasure (1 : ℝ)) := measurePreserving_snd.comp hmp_pair
  have hae_pos : ∀ᵐ ω ∂(mixedSellkeMeasure μ), 0 < (ω.1 j).2 :=
    hmp_snd.quasiMeasurePreserving.ae (ae_pos_expMeasure 1)
  have hcongr : (fun ω ↦ sellkeThresholdOfPair (ω.1 j)) =ᵐ[mixedSellkeMeasure μ]
      witnessThreshold j := by
    filter_upwards [hae_pos] with ω hω
    simp [witnessThreshold, clampPosReal, hω]
  have hraw : HasLaw (fun ω : MixedSellkeSampleSpace ↦ sellkeThresholdOfPair (ω.1 j))
      (mixedSellkeThresholdLaw μ) (mixedSellkeMeasure μ) := by
    refine ⟨(measurable_sellkeThresholdOfPair.comp hmp_pair.measurable).aemeasurable, ?_⟩
    rw [mixedSellkeThresholdLaw_def, ← hmp_pair.map_eq,
      Measure.map_map measurable_sellkeThresholdOfPair hmp_pair.measurable]
    rfl
  exact ⟨(measurable_witnessThreshold j).aemeasurable,
    (Measure.map_congr hcongr.symm).trans hraw.map_eq⟩

/-- Mutual independence of `(witnessThreshold j)_{j ≥ 0}` under `mixedSellkeMeasure μ`. -/
theorem iIndepFun_witnessThreshold (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun witnessThreshold (mixedSellkeMeasure μ) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure one_pos
  let P₁ := Measure.infinitePi fun _ : ℕ ↦ μ.prod (expMeasure (1 : ℝ))
  let f : ℝ × ℝ → ℝ≥0∞ := fun p ↦ sellkeThresholdOfPair (p.1, clampPosReal p.2)
  have hf : Measurable f :=
    measurable_sellkeThresholdOfPair.comp
      (measurable_fst.prodMk (measurable_clampPosReal.comp measurable_snd))
  have hind₁ : iIndepFun (fun (j : ℕ) (u : ℕ → ℝ × ℝ) ↦ f (u j)) P₁ :=
    iIndepFun_infinitePi fun _ ↦ hf
  have hmp_fst : MeasurePreserving Prod.fst (mixedSellkeMeasure μ) P₁ := measurePreserving_fst
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_witnessThreshold]
  have hmap_lhs : (mixedSellkeMeasure μ).map (fun ω j ↦ witnessThreshold j ω) =
      P₁.map (fun u j ↦ f (u j)) := by
    have hcomp : (fun ω j ↦ witnessThreshold j ω) =
        (fun (u : ℕ → ℝ × ℝ) (j : ℕ) ↦ f (u j)) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) measurable_fst, hmp_fst.map_eq]
  have hmap_rhs : (fun j ↦ (mixedSellkeMeasure μ).map (witnessThreshold j)) =
      fun j ↦ P₁.map (fun u ↦ f (u j)) := by
    funext j
    have hcomp : witnessThreshold j = (fun u : ℕ → ℝ × ℝ ↦ f (u j)) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) measurable_fst, hmp_fst.map_eq]
  rw [hmap_lhs, hmap_rhs]
  exact hind₁.map_fun_eq_infinitePi_map fun j ↦ hf.comp (measurable_pi_apply j)

private def goodInterarrivals : Set (ℕ → ℝ≥0) :=
  {w | Tendsto (fun n ↦ arrival (fun k u ↦ u k) n w) atTop atTop ∧ ∀ k, 0 < w k}

private lemma tendsto_arrival_atTop_iff_forall_exists (w : ℕ → ℝ≥0) :
    Tendsto (fun n ↦ arrival (fun k u ↦ u k) n w) atTop atTop ↔
      ∀ M : ℕ, ∃ n : ℕ, (M : ℝ≥0) ≤ arrival (fun k u ↦ u k) n w := by
  constructor
  · intro h M
    obtain ⟨n, hn⟩ := eventually_atTop.mp (h (Ici_mem_atTop (M : ℝ≥0)))
    exact ⟨n, hn n le_rfl⟩
  · intro h
    rw [tendsto_atTop]
    intro b
    let M : ℕ := ⌈(b : ℝ)⌉₊
    have hbM : b ≤ (M : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]
      exact Nat.le_ceil (b : ℝ)
    obtain ⟨n₀, hn₀⟩ := h M
    refine eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
    exact hbM.trans (hn₀.trans (monotone_arrival (fun k u ↦ u k) w hn))

private lemma measurableSet_goodInterarrivals : MeasurableSet goodInterarrivals := by
  have heq : goodInterarrivals =
      (⋂ M : ℕ, ⋃ n : ℕ, {w : ℕ → ℝ≥0 | (M : ℝ≥0) ≤ arrival (fun k u ↦ u k) n w}) ∩
        (⋂ k : ℕ, {w : ℕ → ℝ≥0 | 0 < w k}) := by
    ext w
    simp [goodInterarrivals, tendsto_arrival_atTop_iff_forall_exists]
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun n ↦ ?_
    exact measurableSet_le measurable_const
      (measurable_arrival (fun k ↦ measurable_pi_apply k) n)
  · refine MeasurableSet.iInter fun k ↦ ?_
    exact measurableSet_lt measurable_const (measurable_pi_apply k)

private noncomputable def clampInterarrivals (w : ℕ → ℝ≥0) : ℕ → ℝ≥0 :=
  let _ : Decidable (w ∈ goodInterarrivals) := Classical.propDecidable _
  if w ∈ goodInterarrivals then w else fun _ ↦ 1

private lemma clampInterarrivals_mem_good (w : ℕ → ℝ≥0) :
    clampInterarrivals w ∈ goodInterarrivals := by
  classical
  unfold clampInterarrivals
  split_ifs with hw
  · exact hw
  · refine ⟨(tendsto_arrival_atTop_iff_forall_exists _).mpr fun M ↦ ⟨M, ?_⟩, fun _ ↦ one_pos⟩
    simp [arrival_def]

private lemma measurable_clampInterarrivals_apply (k : ℕ) :
    Measurable fun ω : MixedSellkeSampleSpace ↦ clampInterarrivals ω.2 k := by
  classical
  have heq : (fun ω : MixedSellkeSampleSpace ↦ clampInterarrivals ω.2 k) =
      fun ω ↦ if ω.2 ∈ goodInterarrivals then ω.2 k else 1 := by
    ext ω
    unfold clampInterarrivals
    split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite (measurableSet_goodInterarrivals.preimage measurable_snd)
    ((measurable_pi_apply k).comp measurable_snd) measurable_const

private lemma arrival_clamp_eq (n : ℕ) (ω : MixedSellkeSampleSpace) :
    arrival (fun k (u : MixedSellkeSampleSpace) ↦ clampInterarrivals u.2 k) n ω =
      arrival (fun k u ↦ u k) n (clampInterarrivals ω.2) := by
  simp [arrival_def]

private lemma tendsto_arrival_clamp (ω : MixedSellkeSampleSpace) :
    Tendsto (fun n ↦ arrival (fun k (u : MixedSellkeSampleSpace) ↦ clampInterarrivals u.2 k) n ω)
      atTop atTop := by
  simpa only [arrival_clamp_eq] using (clampInterarrivals_mem_good ω.2).1

/-- Integer-valued unit-rate recovery Poisson clock `Y_R(x, ω) ∈ ℕ` on `MixedSellkeSampleSpace`,
clamping off a null set to ensure strict positivity and unboundedness of interarrival sums. -/
noncomputable def witnessClockNat (x : ℝ) (ω : MixedSellkeSampleSpace) : ℕ :=
  renewalCountNat (fun k (u : MixedSellkeSampleSpace) ↦ clampInterarrivals u.2 k)
    x.toNNReal ω

/-- Real-valued unit-rate recovery Poisson clock `Y_R(x, ω) ∈ ℝ` on `MixedSellkeSampleSpace`. -/
noncomputable def witnessClock (x : ℝ) (ω : MixedSellkeSampleSpace) : ℝ :=
  (witnessClockNat x ω : ℝ)

/-- Definitional relation `witnessClock x ω = (witnessClockNat x ω : ℝ)`. -/
theorem witnessClock_eq_cast (x : ℝ) (ω : MixedSellkeSampleSpace) :
    witnessClock x ω = (witnessClockNat x ω : ℝ) := by
  unfold witnessClock
  rfl

/-- Zero value `witnessClockNat 0 ω = 0`. -/
theorem witnessClockNat_zero (ω : MixedSellkeSampleSpace) : witnessClockNat 0 ω = 0 := by
  unfold witnessClockNat
  have hlim := tendsto_arrival_clamp ω
  rw [Real.toNNReal_zero, renewalCountNat_eq_iff hlim]
  refine ⟨by simp [arrival_zero], ?_⟩
  rw [arrival_succ, arrival_zero, zero_add]
  exact (clampInterarrivals_mem_good ω.2).2 0

/-- Zero value `witnessClock 0 ω = 0`. -/
theorem witnessClock_zero (ω : MixedSellkeSampleSpace) : witnessClock 0 ω = 0 := by
  rw [witnessClock_eq_cast, witnessClockNat_zero, Nat.cast_zero]

/-- Pathwise monotonicity of `witnessClockNat · ω`. -/
theorem monotone_witnessClockNat (ω : MixedSellkeSampleSpace) :
    Monotone (witnessClockNat · ω) := by
  intro x y hxy
  unfold witnessClockNat
  exact monotone_renewalCountNat
    (fun k (u : MixedSellkeSampleSpace) ↦ clampInterarrivals u.2 k) ω (Real.toNNReal_mono hxy)

/-- Pathwise monotonicity of `witnessClock · ω`. -/
theorem monotone_witnessClock (ω : MixedSellkeSampleSpace) :
    Monotone (witnessClock · ω) := by
  intro x y hxy
  dsimp only
  rw [witnessClock_eq_cast, witnessClock_eq_cast]
  exact Nat.cast_le.mpr (monotone_witnessClockNat ω hxy)

/-- Unboundedness `witnessClockNat t ω → ∞` as `t → ∞`. -/
theorem tendsto_witnessClockNat_atTop (ω : MixedSellkeSampleSpace) :
    Tendsto (fun t : ℝ≥0 ↦ witnessClockNat (t : ℝ) ω) atTop atTop := by
  have hcnt := tendsto_renewalCountNat_atTop (tendsto_arrival_clamp ω)
  simpa only [witnessClockNat, Real.toNNReal_coe] using hcnt

/-- Right-continuity (local right-constancy) of `witnessClock · ω` at every `x : ℝ`. -/
theorem witnessClock_eventually_eq_nhdsGE (x : ℝ) (ω : MixedSellkeSampleSpace) :
    ∀ᶠ y in 𝓝[≥] x, witnessClock y ω = witnessClock x ω := by
  have hev := eventually_renewalCountNat_eq_nhdsGE
    (T := fun k (u : MixedSellkeSampleSpace) ↦ clampInterarrivals u.2 k) x.toNNReal ω
  have htend : Tendsto Real.toNNReal (𝓝[≥] x) (𝓝[≥] x.toNNReal) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.toNNReal
      (continuous_real_toNNReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ Real.toNNReal_mono hy)
  filter_upwards [htend hev] with y hy
  change (renewalCountNat (fun k u ↦ clampInterarrivals u.2 k) y.toNNReal ω : ℝ) =
    (renewalCountNat (fun k u ↦ clampInterarrivals u.2 k) x.toNNReal ω : ℝ)
  rw [hy]

/-- Unit-jump left-limit bound: for every `x > 0`, `witnessClock x ω - witnessClock y ω ≤ 1`
on an open left neighborhood `(x - δ, x)`. -/
theorem witnessClock_jump_le_one {x : ℝ} (hx : 0 < x) (ω : MixedSellkeSampleSpace) :
    ∃ δ > 0, ∀ y ∈ Ico (x - δ) x, witnessClock x ω - witnessClock y ω ≤ 1 := by
  let T : ℕ → MixedSellkeSampleSpace → ℝ≥0 := fun k u ↦ clampInterarrivals u.2 k
  have hlim := tendsto_arrival_clamp ω
  cases hn : renewalCountNat T x.toNNReal ω with
  | zero =>
    refine ⟨x / 2, half_pos hx, fun y _ ↦ ?_⟩
    have hx0 : witnessClock x ω = 0 := by simp [witnessClock, witnessClockNat, T, hn]
    rw [hx0, zero_sub]
    have hy0 : 0 ≤ witnessClock y ω := Nat.cast_nonneg _
    linarith
  | succ m =>
    have hle_x : arrival T (m + 1) ω ≤ x.toNNReal := by
      have := arrival_renewalCountNat_le (T := T) hlim x.toNNReal
      rwa [hn] at this
    have harr_lt : arrival T m ω < arrival T (m + 1) ω := by
      rw [arrival_succ]
      exact lt_add_of_pos_right _ ((clampInterarrivals_mem_good ω.2).2 m)
    have harr_lt_x : (arrival T m ω : ℝ) < x := by
      have h1 : (arrival T m ω : ℝ) < (x.toNNReal : ℝ) :=
        NNReal.coe_lt_coe.mpr (harr_lt.trans_le hle_x)
      rwa [Real.coe_toNNReal x hx.le] at h1
    let δ : ℝ := x - (arrival T m ω : ℝ)
    refine ⟨δ, sub_pos.mpr harr_lt_x, fun y hy ↦ ?_⟩
    have hy_ge : (arrival T m ω : ℝ) ≤ y := by
      dsimp only [δ] at hy
      linarith [hy.1]
    have hy_nnreal : arrival T m ω ≤ y.toNNReal :=
      (Real.le_toNNReal_iff_coe_le (le_trans (NNReal.coe_nonneg _) hy_ge)).mpr hy_ge
    have hm_le : m ≤ renewalCountNat T y.toNNReal ω :=
      (le_renewalCountNat_iff (T := T) hlim).mpr hy_nnreal
    have hnx : witnessClock x ω = (m + 1 : ℝ) := by
      simp [witnessClock, witnessClockNat, T, hn]
    have hny : (m : ℝ) ≤ witnessClock y ω := Nat.cast_le.mpr hm_le
    linarith

private lemma nnrealExpMeasure_one_map_toReal :
    (nnrealExpMeasure (1 : ℝ)).map NNReal.toReal = expMeasure 1 := by
  rw [nnrealExpMeasure_def, Measure.map_map NNReal.continuous_coe.measurable
    continuous_real_toNNReal.measurable]
  have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[expMeasure 1] id := by
    filter_upwards [ae_pos_expMeasure 1] with r hr
    exact Real.coe_toNNReal r hr.le
  rw [Measure.map_congr hae, Measure.map_id]

/-- One-dimensional Poisson marginals `witnessClock x ~ Poisson(x.toNNReal)` for `x : ℝ`
(agreeing with `Poisson(x)` when `x ≥ 0`). -/
theorem hasLaw_witnessClock (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    HasLaw (witnessClock x) ((poissonMeasure x.toNNReal).map (Nat.cast : ℕ → ℝ))
      (mixedSellkeMeasure μ) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure one_pos
  let P₂ := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (1 : ℝ)
  let T₀ : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun k w ↦ w k
  have hind₂ : iIndepFun T₀ P₂ := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hlaw_real : ∀ k : ℕ, HasLaw (fun w ↦ (T₀ k w : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ)) P₂ := by
    intro k
    have hmp : MeasurePreserving (Function.eval k) P₂ (nnrealExpMeasure (1 : ℝ)) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure (1 : ℝ)) k
    refine ⟨(NNReal.continuous_coe.measurable.comp hmp.measurable).aemeasurable, ?_⟩
    rw [show (fun w ↦ (T₀ k w : ℝ)) = NNReal.toReal ∘ Function.eval k from rfl,
      ← Measure.map_map NNReal.continuous_coe.measurable hmp.measurable, hmp.map_eq]
    simpa only [NNReal.coe_one] using nnrealExpMeasure_one_map_toReal
  have hae_arr : ∀ᵐ w ∂P₂, Tendsto (fun n ↦ arrival T₀ n w) atTop atTop :=
    ae_tendsto_arrival_atTop_of_expMeasure hind₂ hlaw_real
  have hae_pos : ∀ᵐ w ∂P₂, ∀ k : ℕ, 0 < w k := by
    rw [ae_all_iff]
    intro k
    filter_upwards [ae_pos_of_hasLaw_expMeasure (hlaw_real k)] with w hw
    exact NNReal.coe_pos.mp hw
  have hae_good₂ : ∀ᵐ w ∂P₂, w ∈ goodInterarrivals := hae_arr.and hae_pos
  have hmp_snd : MeasurePreserving Prod.snd (mixedSellkeMeasure μ) P₂ := measurePreserving_snd
  have hae_good : ∀ᵐ ω ∂(mixedSellkeMeasure μ), ω.2 ∈ goodInterarrivals :=
    hmp_snd.quasiMeasurePreserving.ae hae_good₂
  have hlaw_count : HasLaw (renewalCountNat T₀ x.toNNReal) (poissonMeasure x.toNNReal) P₂ := by
    have h := hasLaw_renewalCountNat_poissonMeasure (r := (1 : ℝ≥0))
      hind₂ hlaw_real x.toNNReal
    rwa [one_mul] at h
  have hlaw_cast : HasLaw (fun ω : MixedSellkeSampleSpace ↦ (renewalCountNat T₀ x.toNNReal ω.2 : ℝ))
      ((poissonMeasure x.toNNReal).map (Nat.cast : ℕ → ℝ)) (mixedSellkeMeasure μ) := by
    have hm_cnt : Measurable (renewalCountNat T₀ x.toNNReal) :=
      measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) x.toNNReal
    refine ⟨(measurable_from_top.comp (hm_cnt.comp hmp_snd.measurable)).aemeasurable, ?_⟩
    rw [show (fun ω : MixedSellkeSampleSpace ↦ (renewalCountNat T₀ x.toNNReal ω.2 : ℝ)) =
        (Nat.cast : ℕ → ℝ) ∘ renewalCountNat T₀ x.toNNReal ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_from_top (hm_cnt.comp hmp_snd.measurable),
      ← Measure.map_map hm_cnt hmp_snd.measurable, hmp_snd.map_eq, hlaw_count.map_eq]
  have hcongr : (fun ω : MixedSellkeSampleSpace ↦ (renewalCountNat T₀ x.toNNReal ω.2 : ℝ)) =ᵐ[
      mixedSellkeMeasure μ] witnessClock x := by
    filter_upwards [hae_good] with ω hω
    have hclamp : clampInterarrivals ω.2 = ω.2 := ite_eq_left hω
    have harr_eq : ∀ n, arrival T₀ n ω.2 =
        arrival (fun k (u : MixedSellkeSampleSpace) ↦ clampInterarrivals u.2 k) n ω := by
      intro n
      rw [arrival_clamp_eq, hclamp]
    have hrc_eq : renewalCount (fun k (u : MixedSellkeSampleSpace) ↦ clampInterarrivals u.2 k)
        x.toNNReal ω = renewalCount T₀ x.toNNReal ω.2 := by
      simp only [renewalCount_def, harr_eq]
    have hm_nat : renewalCountNat T₀ x.toNNReal ω.2 =
        renewalCountNat (fun k (u : MixedSellkeSampleSpace) ↦ clampInterarrivals u.2 k)
          x.toNNReal ω := by
      rw [← Nat.cast_inj (R := ℝ≥0∞), natCast_renewalCountNat hω.1,
        natCast_renewalCountNat (tendsto_arrival_clamp ω), hrc_eq]
    simp only [witnessClock, witnessClockNat, hm_nat]
  have hm_wc : Measurable (witnessClock x) :=
    measurable_from_top.comp
      (measurable_renewalCountNat measurable_clampInterarrivals_apply x.toNNReal)
  exact ⟨hm_wc.aemeasurable, (Measure.map_congr hcongr.symm).trans hlaw_cast.map_eq⟩

end CoordinatesAndLaws

end Papers.arxiv_2608_22122
