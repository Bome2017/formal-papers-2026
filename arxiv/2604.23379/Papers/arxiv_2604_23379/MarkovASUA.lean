module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lillian Ates, Zachary Chapman, John Estes,
   Tyler Jackson, "Average Steps until Absorption on Random Walks on Sea Dragon Trees",
   arXiv:2604.23379v1, https://arxiv.org/abs/2604.23379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.ElectricalNetwork.CommuteTime
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix

import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Average Steps Until Absorption (ASUA) and Absorbing Markov Chains

Foundational framework for *Average Steps until Absorption* (ASUA) on finite simple graphs,
corresponding to Section 1 and the sum/commute definitions in Section 6 of
Ates–Chapman–Estes–Jackson (`arXiv:2604.23379v1`):

- `Papers.arxiv_2604_23379.asua`: the expected number of steps `t(G, v, u)` until absorption at
  `u` along a simple random walk started at `v`, defined canonically via
  `G.randomWalkKernel.meanHittingTime` on the discrete measurable space `⊤` so that graph
  theorems require no extraneous `[MeasurableSpace V]` parameters.
- `Papers.arxiv_2604_23379.totalASUA` and `Papers.arxiv_2604_23379.commuteASUA`: the vertex-sum
  `t_σ(G, u)` and round-trip commute ASUA `t'(G, v, u)`, together with the
  Chandra–Raghavan–Ruzzo–Smolensky effective-resistance formula on connected graphs.
- Uniqueness of solutions to the discrete Poisson ASUA equations
  (`Papers.arxiv_2604_23379.asua_eq_of_poisson`), isomorphism invariance
  (`Papers.arxiv_2604_23379.Iso.asua_eq`), and the absorbing Markov chain matrices
  `Q = transientMatrix`, `R = absorptionVector`, `T = absorbingTransitionMatrix = D * A`,
  invertibility of `I - Q`, the fundamental matrix `N = (I - Q)⁻¹`, `N · [1] = [t]`,
  `lim_{k → ∞} Q^k = 0`, and convergence of the Neumann series `∑' k, Q^k = N`.

## Main declarations

- `Papers.arxiv_2604_23379.asua`, `Papers.arxiv_2604_23379.totalASUA`,
  `Papers.arxiv_2604_23379.commuteASUA`.
- `Papers.arxiv_2604_23379.asua_eq_toReal_meanHittingTime`,
  `Papers.arxiv_2604_23379.commuteASUA_eq_toReal_commuteTime`,
  `Papers.arxiv_2604_23379.commuteASUA_eq_two_mul_ncard_edgeSet_mul_effectiveResistance`.
- `Papers.arxiv_2604_23379.asua_self`, `Papers.arxiv_2604_23379.asua_nonneg`,
  `Papers.arxiv_2604_23379.one_le_asua_of_ne`,
  `Papers.arxiv_2604_23379.asua_eq_one_add_sum_indicator`,
  `Papers.arxiv_2604_23379.asua_eq_one_add_sum_neighborFinset`,
  `Papers.arxiv_2604_23379.asua_eq_of_poisson`,
  `Papers.arxiv_2604_23379.asua_eq_of_poisson_neighborFinset`,
  `Papers.arxiv_2604_23379.Iso.asua_eq`.
- `Papers.arxiv_2604_23379.transientMatrix`, `Papers.arxiv_2604_23379.absorptionVector`,
  `Papers.arxiv_2604_23379.absorbingTransitionMatrix`, `Papers.arxiv_2604_23379.degreeInvMatrix`,
  `Papers.arxiv_2604_23379.absorbingAdjMatrix`, `Papers.arxiv_2604_23379.fundamentalMatrix`,
  `Papers.arxiv_2604_23379.absorbingTransitionMatrix_eq_mul`,
  `Papers.arxiv_2604_23379.isUnit_one_sub_transientMatrix`,
  `Papers.arxiv_2604_23379.isUnit_det_one_sub_transientMatrix`,
  `Papers.arxiv_2604_23379.fundamentalMatrix_mul_one_sub`,
  `Papers.arxiv_2604_23379.one_sub_mul_fundamentalMatrix`,
  `Papers.arxiv_2604_23379.eq_asua_iff_one_sub_transientMatrix_mulVec_eq_one`,
  `Papers.arxiv_2604_23379.fundamentalMatrix_mulVec_one_eq_asua`,
  `Papers.arxiv_2604_23379.tendsto_transientMatrix_pow_zero`,
  `Papers.arxiv_2604_23379.hasSum_transientMatrix_pow_eq_fundamentalMatrix`,
  `Papers.arxiv_2604_23379.tsum_transientMatrix_pow_eq_fundamentalMatrix`.

## Source correspondence

`chapters/introduction.tex` & `chapters/conclusion.tex`:
- Section 1 (`t(G, v, u)`): `asua`, `asua_eq_toReal_meanHittingTime`.
- Section 1.1 (`T = [[Q, R], [0, I]]`, `T = D · A`, `N = (I - Q)⁻¹`, `lim_{k → ∞} Q^k = 0`,
  `N · [1] = [t]`): `transientMatrix`, `absorptionVector`, `absorbingTransitionMatrix`,
  `degreeInvMatrix`, `absorbingAdjMatrix`, `fundamentalMatrix`,
  `absorbingTransitionMatrix_eq_mul`, `tendsto_transientMatrix_pow_zero`,
  `hasSum_transientMatrix_pow_eq_fundamentalMatrix`,
  `tsum_transientMatrix_pow_eq_fundamentalMatrix`, `fundamentalMatrix_mulVec_one_eq_asua`.
- Section 1.2 (unique solution to `N⁻¹ · [t] = [1]`):
  `isUnit_one_sub_transientMatrix`, `eq_asua_iff_one_sub_transientMatrix_mulVec_eq_one`,
  `asua_eq_of_poisson`.
- Section 6 (`t_σ(G, u)`, `t'(G, v, u)`): `totalASUA`, `commuteASUA`,
  `commuteASUA_eq_toReal_commuteTime`,
  `commuteASUA_eq_two_mul_ncard_edgeSet_mul_effectiveResistance`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability SimpleGraph
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2604_23379

/-! ### 1. Core ASUA Definitions and Measurability Bridge -/

section CoreDefs

private lemma measurableSpace_eq_top_of_finite {α : Type*} [Finite α]
    [m : MeasurableSpace α] [MeasurableSingletonClass α] : m = ⊤ := by
  ext s
  simp only [MeasurableSpace.measurableSet_top, iff_true]
  exact Set.toFinite s |>.measurableSet

private noncomputable def discreteMeanHittingTime {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v u : V) : ℝ≥0∞ :=
  @Kernel.meanHittingTime V ⊤
    (@SimpleGraph.randomWalkKernel V _ ⊤ (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial) G)
    (@SimpleGraph.instIsMarkovKernelRandomWalkKernel V _ ⊤
      (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial) G)
    v u

/-- **Average Steps until Absorption (ASUA)** `t(G, v, u)`: the expected number of steps for a
simple random walk on a finite graph `G` started at `v` to hit absorbing vertex `u` (`0` if `u` is
unreachable from `v`). -/
@[nolint defsWithUnderscore]
noncomputable def asua {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V) : ℝ :=
  (discreteMeanHittingTime G v u).toReal

/-- Definitional expansion of `asua`. -/
theorem asua_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V) :
    asua G v u =
      (@Kernel.meanHittingTime V ⊤
        (@SimpleGraph.randomWalkKernel V _ ⊤
          (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial) G)
        (@SimpleGraph.instIsMarkovKernelRandomWalkKernel V _ ⊤
          (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial) G)
        v u).toReal := by
  rfl

/-- For any measurable structure with measurable singletons on a finite vertex type `V`,
`(G.randomWalkKernel.meanHittingTime v u).toReal` agrees with `asua G v u`. -/
theorem asua_eq_toReal_meanHittingTime {V : Type*} [Fintype V] [m : MeasurableSpace V]
    [hm : MeasurableSingletonClass V] (G : SimpleGraph V) (v u : V) :
    (G.randomWalkKernel.meanHittingTime v u).toReal = asua G v u := by
  have hm_eq : m = ⊤ := measurableSpace_eq_top_of_finite
  subst hm_eq
  have hsing : hm = @MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial := Subsingleton.elim _ _
  subst hsing
  exact (asua_def G v u).symm

/-- **Sum total of ASUAs** `t_σ(G, u) = ∑ v, t(G, v, u)` over all starting vertices `v : V`. -/
@[nolint defsWithUnderscore]
noncomputable def totalASUA {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) : ℝ :=
  ∑ v : V, asua G v u

/-- Definitional expansion of `totalASUA`. -/
theorem totalASUA_def {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    totalASUA G u = ∑ v : V, asua G v u := by
  rfl

/-- **Round-trip commute ASUA** `t'(G, v, u) = t(G, v, u) + t(G, u, v)`, the expected number of
steps to walk from `v` to `u` and back to `v`. -/
@[nolint defsWithUnderscore]
noncomputable def commuteASUA {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V) : ℝ :=
  asua G v u + asua G u v

/-- Definitional expansion of `commuteASUA`. -/
theorem commuteASUA_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V) :
    commuteASUA G v u = asua G v u + asua G u v := by
  rfl

/-- Symmetry of the commute ASUA: `commuteASUA G v u = commuteASUA G u v`. -/
theorem commuteASUA_symm {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V) :
    commuteASUA G v u = commuteASUA G u v :=
  add_comm _ _

/-- On any finite connected graph `G`, every mean hitting time of `G.randomWalkKernel` is finite
(`≠ ⊤`). -/
theorem meanHittingTime_ne_top_of_connected {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) (x y : V) :
    G.randomWalkKernel.meanHittingTime x y ≠ ⊤ := by
  have hcomm := commuteTime_randomWalkKernel_ne_top hG x y
  rw [Kernel.commuteTime_def, ENNReal.add_ne_top] at hcomm
  exact hcomm.1

/-- On a finite connected graph `G`, `commuteASUA G v u` equals the real commute time
`(G.randomWalkKernel.commuteTime v u).toReal`. -/
theorem commuteASUA_eq_toReal_commuteTime {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) (v u : V) :
    commuteASUA G v u = (G.randomWalkKernel.commuteTime v u).toReal := by
  rw [commuteASUA_def, ← asua_eq_toReal_meanHittingTime, ← asua_eq_toReal_meanHittingTime,
    Kernel.commuteTime_def,
    ENNReal.toReal_add (meanHittingTime_ne_top_of_connected hG v u)
      (meanHittingTime_ne_top_of_connected hG u v)]

/-- **Commute-time effective-resistance formula for `commuteASUA`.** On a finite connected simple
graph `G`, for distinct vertices `v ≠ u`,
`commuteASUA G v u = 2 * (G.edgeSet.ncard : ℝ) * effectiveResistance G.unitConductance v u`. -/
theorem commuteASUA_eq_two_mul_ncard_edgeSet_mul_effectiveResistance {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {v u : V} (hvu : v ≠ u) :
    commuteASUA G v u =
      2 * (G.edgeSet.ncard : ℝ) * effectiveResistance G.unitConductance v u := by
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := @MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial
  rw [commuteASUA_eq_toReal_commuteTime hG v u]
  exact commuteTime_randomWalkKernel_toReal hG hvu

end CoreDefs

/-! ### 2. First-Step ASUA Equations, Poisson Uniqueness, and Isomorphism Invariance -/

section PoissonAndIso

private lemma randomWalkKernel_real_singleton {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) {v : V}
    (hv : 0 < (G.neighborSet v).ncard) (w : V) :
    (G.randomWalkKernel v).real {w} =
      by classical exact if G.Adj v w then ((G.neighborSet v).ncard : ℝ)⁻¹ else 0 := by
  classical
  have hcond : 0 < vertexConductance G.unitConductance v := by
    rw [vertexConductance_unitConductance]
    exact Nat.cast_pos.mpr hv
  rw [randomWalkKernel_def, conductanceKernel_real_singleton_of_pos hcond,
    vertexConductance_unitConductance]
  by_cases hadj : G.Adj v w
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h, unitConductance_of_adj hadj, NNReal.coe_one,
      one_div]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj, unitConductance_of_not_adj hadj,
      NNReal.coe_zero, zero_div]

private lemma integral_randomWalkKernel_eq {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) {v : V}
    (hv : 0 < (G.neighborSet v).ncard) (f : V → ℝ) :
    ∫ w, f w ∂(G.randomWalkKernel v) =
      ((G.neighborSet v).ncard : ℝ)⁻¹ * ∑ w : V, (G.neighborSet v).indicator f w := by
  classical
  have hint : Integrable f (G.randomWalkKernel v) := Integrable.of_finite
  rw [integral_fintype hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [smul_eq_mul, randomWalkKernel_real_singleton G hv w]
  by_cases hadj : G.Adj v w
  · have hw : w ∈ G.neighborSet v := hadj
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h, Set.indicator_of_mem hw, mul_comm]
  · have hw : w ∉ G.neighborSet v := hadj
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj, zero_mul, Set.indicator_of_notMem hw, mul_zero]

/-- On a connected graph, any vertex distinct from `u` has at least one neighbor, so
`0 < (G.neighborSet v).ncard`. -/
theorem ncard_neighborSet_pos_of_ne {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {v u : V} (hvu : v ≠ u) :
    0 < (G.neighborSet v).ncard := by
  have : Nontrivial V := ⟨v, u, hvu⟩
  obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
  rw [Set.ncard_pos]
  exact ⟨w, hw⟩

private lemma asua_self_aux {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (u : V) :
    asua G u u = 0 := by
  rw [← asua_eq_toReal_meanHittingTime, Kernel.meanHittingTime_def,
    Kernel.meanSetHittingTime_eq_zero_of_mem _ (measurableSet_singleton u) rfl, ENNReal.toReal_zero]

/-- At the absorbing vertex `u`, `asua G u u = 0`. -/
@[simp]
theorem asua_self {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    asua G u u = 0 :=
  @asua_self_aux V _ ⊤ (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial) G u

/-- At the absorbing vertex `u`, `commuteASUA G u u = 0`. -/
@[simp]
theorem commuteASUA_self {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    commuteASUA G u u = 0 := by
  rw [commuteASUA_def, asua_self, add_zero]

/-- Every ASUA value `asua G v u` is nonnegative. -/
theorem asua_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (v u : V) :
    0 ≤ asua G v u := by
  rw [asua_def]
  exact ENNReal.toReal_nonneg

private lemma one_le_asua_of_ne_aux {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) {v u : V}
    (hvu : v ≠ u) : 1 ≤ asua G v u := by
  rw [← asua_eq_toReal_meanHittingTime]
  have hne : G.randomWalkKernel.meanHittingTime v u ≠ ⊤ :=
    meanHittingTime_ne_top_of_connected hG v u
  have h1 := G.randomWalkKernel.one_le_meanHittingTime_of_ne hvu
  simpa using ENNReal.toReal_mono hne h1

/-- On a finite connected graph `G`, every non-absorbing vertex `v ≠ u` satisfies
`1 ≤ asua G v u`. -/
theorem one_le_asua_of_ne {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {v u : V} (hvu : v ≠ u) : 1 ≤ asua G v u :=
  @one_le_asua_of_ne_aux V _ ⊤ (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial) G hG v u hvu

private lemma asua_eq_one_add_sum_indicator_aux {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) {v u : V}
    (hvu : v ≠ u) :
    asua G v u =
      1 + ((G.neighborSet v).ncard : ℝ)⁻¹ *
        ∑ w : V, (G.neighborSet v).indicator (fun w ↦ asua G w u) w := by
  have hfin : ∀ w : V, G.randomWalkKernel.meanSetHittingTime {u} w ≠ ⊤ := fun w ↦ by
    rw [← Kernel.meanHittingTime_def]
    exact meanHittingTime_ne_top_of_connected hG w u
  have hstep := G.randomWalkKernel.meanSetHittingTime_eq_one_add_lintegral
    (measurableSet_singleton u) (Set.mem_singleton_iff.not.mpr hvu)
  have hlint : ∫⁻ w, G.randomWalkKernel.meanSetHittingTime {u} w ∂(G.randomWalkKernel v) ≠ ⊤ := by
    intro htop
    exact hfin v (by rw [hstep, htop, add_top])
  have htoReal : (G.randomWalkKernel.meanHittingTime v u).toReal =
      1 + ∫ w, (G.randomWalkKernel.meanHittingTime w u).toReal ∂(G.randomWalkKernel v) := by
    simp_rw [Kernel.meanHittingTime_def]
    rw [hstep, ENNReal.toReal_add ENNReal.one_ne_top hlint, ENNReal.toReal_one,
      integral_toReal (G.randomWalkKernel.measurable_meanSetHittingTime
        (measurableSet_singleton u)).aemeasurable
        (Filter.Eventually.of_forall fun w ↦ (hfin w).lt_top)]
  rw [← asua_eq_toReal_meanHittingTime, htoReal]
  simp_rw [asua_eq_toReal_meanHittingTime]
  rw [integral_randomWalkKernel_eq G (ncard_neighborSet_pos_of_ne hG hvu)]

/-- **First-step ASUA equation (indicator sum form).** For a connected finite graph `G` and `v ≠ u`,
`asua G v u = 1 + (G.neighborSet v).ncard⁻¹ * ∑ w, (G.neighborSet v).indicator (asua G · u) w`. -/
theorem asua_eq_one_add_sum_indicator {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {v u : V} (hvu : v ≠ u) :
    asua G v u =
      1 + ((G.neighborSet v).ncard : ℝ)⁻¹ *
        ∑ w : V, (G.neighborSet v).indicator (fun w ↦ asua G w u) w :=
  @asua_eq_one_add_sum_indicator_aux V _ ⊤
    (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial) G hG v u hvu

/-- **First-step ASUA equation (`neighborFinset` form).** For a connected locally finite graph `G`
and `v ≠ u`, `asua G v u = 1 + (G.degree v : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset v, asua G w u`. -/
theorem asua_eq_one_add_sum_neighborFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {v u : V} (hvu : v ≠ u) :
    asua G v u = 1 + (G.degree v : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset v, asua G w u := by
  classical
  have h := asua_eq_one_add_sum_indicator hG hvu
  rw [G.ncard_neighborSet v] at h
  have hsum : ∑ w : V, (G.neighborSet v).indicator (fun w ↦ asua G w u) w =
      ∑ w ∈ G.neighborFinset v, asua G w u := by
    rw [Finset.sum_indicator_eq_sum_filter]
    refine Finset.sum_congr (by ext w; simp [mem_neighborFinset]) fun _ _ ↦ rfl
  rwa [hsum] at h

private lemma asua_eq_of_poisson_aux {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) {u : V} {f : V → ℝ}
    (hzero : f u = 0)
    (heq : ∀ v ≠ u, f v =
      1 + ((G.neighborSet v).ncard : ℝ)⁻¹ * ∑ w : V, (G.neighborSet v).indicator f w)
    (v : V) : f v = asua G v u := by
  rw [← asua_eq_toReal_meanHittingTime, Kernel.meanHittingTime_def]
  refine G.randomWalkKernel.eq_toReal_meanSetHittingTime_of_bounded (measurableSet_singleton u)
    (fun w ↦ by rw [← Kernel.meanHittingTime_def]; exact meanHittingTime_ne_top_of_connected hG w u)
    (measurable_of_countable f)
    ⟨∑ w : V, |f w|, fun w ↦ Finset.single_le_sum (fun x _ ↦ abs_nonneg (f x)) (Finset.mem_univ w)⟩
    (fun w hw ↦ by rw [Set.mem_singleton_iff.mp hw, hzero])
    (fun w hw ↦ by
      have hwu : w ≠ u := Set.mem_singleton_iff.not.mp hw
      rw [integral_randomWalkKernel_eq G (ncard_neighborSet_pos_of_ne hG hwu)]
      exact heq w hwu)
    v

/-- **Uniqueness of solutions to the discrete Poisson ASUA equations.** On a connected finite graph
`G`, any real-valued vertex function `f : V → ℝ` vanishing at `u` and satisfying
`f v = 1 + (G.neighborSet v).ncard⁻¹ * ∑ w : V, (G.neighborSet v).indicator f w` for every `v ≠ u`
coincides identically with `fun v ↦ asua G v u`. -/
theorem asua_eq_of_poisson {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {u : V} {f : V → ℝ} (hzero : f u = 0)
    (heq : ∀ v ≠ u, f v =
      1 + ((G.neighborSet v).ncard : ℝ)⁻¹ * ∑ w : V, (G.neighborSet v).indicator f w)
    (v : V) : f v = asua G v u :=
  @asua_eq_of_poisson_aux V _ ⊤ (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial)
    G hG u f hzero heq v

/-- **`neighborFinset` variant of discrete Poisson ASUA uniqueness.** -/
theorem asua_eq_of_poisson_neighborFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {u : V} {f : V → ℝ} (hzero : f u = 0)
    (heq : ∀ v ≠ u, f v = 1 + (G.degree v : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset v, f w)
    (v : V) : f v = asua G v u := by
  refine asua_eq_of_poisson hG hzero (fun w hw ↦ ?_) v
  classical
  have hsum : ∑ x : V, (G.neighborSet w).indicator f x = ∑ x ∈ G.neighborFinset w, f x := by
    rw [Finset.sum_indicator_eq_sum_filter]
    refine Finset.sum_congr (by ext x; simp [mem_neighborFinset]) fun _ _ ↦ rfl
  rw [hsum, G.ncard_neighborSet w]
  exact heq w hw

private lemma randomWalkKernel_map_iso {V W : Type*} [Fintype V] [Fintype W]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (x : V) :
    (G.randomWalkKernel x).map φ = H.randomWalkKernel (φ x) := by
  classical
  apply Measure.ext_iff_singleton.mpr
  intro y
  have hmeas : Measurable (φ : V → W) := measurable_of_countable _
  rw [Measure.map_apply hmeas (measurableSet_singleton y)]
  have hpre : (φ : V → W) ⁻¹' {y} = {φ.symm y} := by
    ext z; simp [RelIso.eq_symm_apply]
  rw [hpre]
  have hdeg_eq : (G.neighborSet x).ncard = (H.neighborSet (φ x)).ncard := by
    have himg : φ '' G.neighborSet x = H.neighborSet (φ x) := by
      ext w
      simp only [Set.mem_image, mem_neighborSet]
      refine ⟨?_, fun h ↦ ⟨φ.symm w, (φ.map_adj_iff.mp (by simpa using h)),
        φ.apply_symm_apply w⟩⟩
      rintro ⟨z, hz, rfl⟩
      exact φ.map_adj_iff.mpr hz
    rw [← himg, Set.ncard_image_of_injective _ φ.injective]
  rw [randomWalkKernel_def, randomWalkKernel_def]
  rcases Nat.eq_zero_or_pos (G.neighborSet x).ncard with h0 | hpos
  · have h0' : (H.neighborSet (φ x)).ncard = 0 := hdeg_eq ▸ h0
    have hvc1 : vertexConductance G.unitConductance x = 0 := by
      rw [vertexConductance_unitConductance, h0, Nat.cast_zero]
    have hvc2 : vertexConductance H.unitConductance (φ x) = 0 := by
      rw [vertexConductance_unitConductance, h0', Nat.cast_zero]
    rw [conductanceKernel_apply_of_eq_zero hvc1, conductanceKernel_apply_of_eq_zero hvc2,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hxy : x = φ.symm y
    · simp [hxy]
    · simp [hxy, show φ x ≠ y from fun h ↦ hxy (by simpa [RelIso.eq_symm_apply] using h)]
  · have hpos' : 0 < (H.neighborSet (φ x)).ncard := hdeg_eq ▸ hpos
    have hvc1 : 0 < vertexConductance G.unitConductance x := by
      rw [vertexConductance_unitConductance]; exact Nat.cast_pos.mpr hpos
    have hvc2 : 0 < vertexConductance H.unitConductance (φ x) := by
      rw [vertexConductance_unitConductance]; exact Nat.cast_pos.mpr hpos'
    rw [conductanceKernel_apply_singleton_of_pos hvc1,
      conductanceKernel_apply_singleton_of_pos hvc2,
      vertexConductance_unitConductance, vertexConductance_unitConductance, hdeg_eq]
    have hadj : G.Adj x (φ.symm y) ↔ H.Adj (φ x) y := by
      simpa [RelIso.apply_symm_apply] using (φ.map_adj_iff (v := x) (w := φ.symm y)).symm
    by_cases hxy : G.Adj x (φ.symm y)
    · have hxy' : H.Adj (φ x) y := hadj.mp hxy
      rw [unitConductance_of_adj hxy, unitConductance_of_adj hxy']
    · have hxy' : ¬ H.Adj (φ x) y := fun h ↦ hxy (hadj.mpr h)
      rw [unitConductance_of_not_adj hxy, unitConductance_of_not_adj hxy']

private lemma iso_asua_eq_aux {V W : Type*} [Fintype V] [Fintype W]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v u : V) :
    asua H (e v) (e u) = asua G v u := by
  rw [← asua_eq_toReal_meanHittingTime, ← asua_eq_toReal_meanHittingTime,
    Kernel.meanHittingTime_def, Kernel.meanHittingTime_def]
  congr 1
  have hmap : (markovChainLaw (Measure.dirac v) G.randomWalkKernel).map (fun ω n ↦ e (ω n)) =
      markovChainLaw (Measure.dirac (e v)) H.randomWalkKernel := by
    have hmeas : Measurable (e : V → W) := measurable_of_countable _
    simpa [Measure.map_dirac' hmeas] using
      Measure.markovChainLaw_map_comp (Measure.dirac v) G.randomWalkKernel H.randomWalkKernel
        hmeas (randomWalkKernel_map_iso e)
  have hlaw : HasLaw (fun ω n ↦ e (ω n)) (markovChainLaw (Measure.dirac (e v)) H.randomWalkKernel)
      (markovChainLaw (Measure.dirac v) G.randomWalkKernel) :=
    ⟨(measurable_pi_iff.mpr fun n ↦ (measurable_of_countable _).comp
      (measurable_pi_apply n)).aemeasurable, hmap⟩
  have hhit := hlaw.lintegral_hittingAfter_eq (A := {e u}) (measurableSet_singleton _)
  rw [lintegral_dirac' (e v) (H.randomWalkKernel.measurable_meanSetHittingTime
    (measurableSet_singleton _))] at hhit
  have hset : ∀ ω : ℕ → V,
      ENat.toENNReal (hittingAfter (fun n ω' ↦ e (ω' n)) {e u} 0 ω) =
        ENat.toENNReal (hittingAfter (fun n ω' ↦ ω' n) {u} 0 ω) := fun ω ↦ by
    congr 1
    apply WithTop.eq_of_forall_le_coe_iff
    intro m
    simp only [hittingAfter_le_iff, Set.mem_singleton_iff, e.injective.eq_iff]
  rw [← hhit, Kernel.meanSetHittingTime_def]
  exact lintegral_congr hset

/-- **Isomorphism invariance of ASUA.** For any finite graphs `G`, `H`, isomorphism `e : G ≃g H`,
and vertices `v, u`, `asua H (e v) (e u) = asua G v u`. -/
theorem Iso.asua_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v u : V) :
    asua H (e v) (e u) = asua G v u :=
  @iso_asua_eq_aux V W _ _ ⊤ (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial)
    ⊤ (@MeasurableSingletonClass.mk W ⊤ fun _ ↦ trivial) G H e v u

end PoissonAndIso

/-! ### 3. Absorbing Markov Chain Matrices, Fundamental Matrix, and Neumann Series -/

section AbsorbingMatrices

section MatrixDefs

variable {V : Type*}

/-- The **transient transition matrix** `Q(G, u)` of the random walk on `G` absorbed at `u`,
indexed by the transient vertices `{v : V // v ≠ u}`. -/
@[nolint defsWithUnderscore]
noncomputable def transientMatrix (G : SimpleGraph V) (u : V) :
    Matrix {v : V // v ≠ u} {v : V // v ≠ u} ℝ := by
  classical
  exact Matrix.of fun x y ↦ if G.Adj x.1 y.1 then ((G.neighborSet x.1).ncard : ℝ)⁻¹ else 0

/-- Definitional expansion of `transientMatrix`. -/
theorem transientMatrix_def (G : SimpleGraph V) (u : V) :
    transientMatrix G u =
      @Matrix.of {v : V // v ≠ u} {v : V // v ≠ u} ℝ fun x y ↦
        @ite ℝ (G.Adj x.1 y.1) (Classical.propDecidable _)
          ((G.neighborSet x.1).ncard : ℝ)⁻¹ 0 := by
  rfl

/-- Entry formula for `transientMatrix`. -/
@[simp]
theorem transientMatrix_apply (G : SimpleGraph V) (u : V) (x y : {v : V // v ≠ u}) :
    transientMatrix G u x y = by
      classical exact if G.Adj x.1 y.1 then ((G.neighborSet x.1).ncard : ℝ)⁻¹ else 0 := by
  rfl

/-- Entry evaluation of `transientMatrix` assuming adjacency. -/
theorem transientMatrix_apply_of_adj {G : SimpleGraph V} {u : V} {x y : {v : V // v ≠ u}}
    (h : G.Adj x.1 y.1) : transientMatrix G u x y = ((G.neighborSet x.1).ncard : ℝ)⁻¹ := by
  classical
  rw [transientMatrix_apply]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Entry evaluation of `transientMatrix` assuming non-adjacency. -/
theorem transientMatrix_apply_of_not_adj {G : SimpleGraph V} {u : V} {x y : {v : V // v ≠ u}}
    (h : ¬ G.Adj x.1 y.1) : transientMatrix G u x y = 0 := by
  classical
  rw [transientMatrix_apply]
  exact ite_eq_right_iff.mpr fun hy ↦ absurd hy h

private lemma transientMatrix_nonneg (G : SimpleGraph V) (u : V)
    (x y : {v : V // v ≠ u}) : 0 ≤ transientMatrix G u x y := by
  by_cases hadj : G.Adj x.1 y.1
  · rw [transientMatrix_apply_of_adj hadj]
    positivity
  · rw [transientMatrix_apply_of_not_adj hadj]

/-- The **absorption transition column** `R(G, u)` from transient states `{v : V // v ≠ u}`
directly into the absorbing vertex `u`. -/
@[nolint defsWithUnderscore]
noncomputable def absorptionVector (G : SimpleGraph V) (u : V) : {v : V // v ≠ u} → ℝ := by
  classical
  exact fun x ↦ if G.Adj x.1 u then ((G.neighborSet x.1).ncard : ℝ)⁻¹ else 0

/-- Definitional expansion of `absorptionVector`. -/
theorem absorptionVector_def (G : SimpleGraph V) (u : V) :
    absorptionVector G u = fun x ↦
      @ite ℝ (G.Adj x.1 u) (Classical.propDecidable _)
        ((G.neighborSet x.1).ncard : ℝ)⁻¹ 0 := by
  rfl

/-- Evaluation of `absorptionVector`. -/
@[simp]
theorem absorptionVector_apply (G : SimpleGraph V) (u : V) (x : {v : V // v ≠ u}) :
    absorptionVector G u x = by
      classical exact if G.Adj x.1 u then ((G.neighborSet x.1).ncard : ℝ)⁻¹ else 0 := by
  rfl

/-- The **canonical absorbing Markov transition matrix** `T(G, u) = [[Q, R], [0, I]]` on
`{v : V // v ≠ u} ⊕ Unit`. -/
@[nolint defsWithUnderscore]
noncomputable def absorbingTransitionMatrix (G : SimpleGraph V) (u : V) :
    Matrix ({v : V // v ≠ u} ⊕ Unit) ({v : V // v ≠ u} ⊕ Unit) ℝ := by
  classical
  exact Matrix.fromBlocks (transientMatrix G u) (fun x _ ↦ absorptionVector G u x) 0 1

/-- Top-left block of `absorbingTransitionMatrix`: the transient matrix `Q`. -/
@[simp]
theorem absorbingTransitionMatrix_inl_inl (G : SimpleGraph V) (u : V)
    (x y : {v : V // v ≠ u}) :
    absorbingTransitionMatrix G u (.inl x) (.inl y) = transientMatrix G u x y := by
  rfl

/-- Top-right block of `absorbingTransitionMatrix`: the absorption column `R`. -/
@[simp]
theorem absorbingTransitionMatrix_inl_inr (G : SimpleGraph V) (u : V)
    (x : {v : V // v ≠ u}) (z : Unit) :
    absorbingTransitionMatrix G u (.inl x) (.inr z) = absorptionVector G u x := by
  rfl

/-- Bottom-left block of `absorbingTransitionMatrix` vanishes (`0`). -/
@[simp]
theorem absorbingTransitionMatrix_inr_inl (G : SimpleGraph V) (u : V)
    (z : Unit) (y : {v : V // v ≠ u}) :
    absorbingTransitionMatrix G u (.inr z) (.inl y) = 0 := by
  rfl

/-- Bottom-right block of `absorbingTransitionMatrix` equals `1`. -/
@[simp]
theorem absorbingTransitionMatrix_inr_inr (G : SimpleGraph V) (u : V) (z₁ z₂ : Unit) :
    absorbingTransitionMatrix G u (.inr z₁) (.inr z₂) = 1 := by
  cases z₁; cases z₂; rfl

/-- The **inverse-degree diagonal matrix** `D(G, u)` for the absorbing chain on
`{v : V // v ≠ u} ⊕ Unit`, with `((G.neighborSet x.1).ncard : ℝ)⁻¹` on transient states and `1`
at the absorbing state. -/
@[nolint defsWithUnderscore]
noncomputable def degreeInvMatrix (G : SimpleGraph V) (u : V) :
    Matrix ({v : V // v ≠ u} ⊕ Unit) ({v : V // v ≠ u} ⊕ Unit) ℝ := by
  classical
  exact Matrix.diagonal (Sum.elim (fun x : {v : V // v ≠ u} ↦ ((G.neighborSet x.1).ncard : ℝ)⁻¹)
    (fun _ : Unit ↦ (1 : ℝ)))

/-- The **absorbing adjacency matrix** `A(G, u)` on `{v : V // v ≠ u} ⊕ Unit`, matching `G`'s
adjacency from transient states and having a single self-loop `1` at the absorbing state. -/
@[nolint defsWithUnderscore]
noncomputable def absorbingAdjMatrix (G : SimpleGraph V) (u : V) :
    Matrix ({v : V // v ≠ u} ⊕ Unit) ({v : V // v ≠ u} ⊕ Unit) ℝ := by
  classical
  exact Matrix.of fun a b ↦ match a, b with
    | .inl x, .inl y => if G.Adj x.1 y.1 then 1 else 0
    | .inl x, .inr _ => if G.Adj x.1 u then 1 else 0
    | .inr _, .inl _ => 0
    | .inr _, .inr _ => 1

/-- Entry evaluation of `degreeInvMatrix` on the transient diagonal block. -/
@[simp]
theorem degreeInvMatrix_apply_inl_inl (G : SimpleGraph V) (u : V) (x y : {v : V // v ≠ u}) :
    degreeInvMatrix G u (.inl x) (.inl y) =
      by classical exact if x = y then ((G.neighborSet x.1).ncard : ℝ)⁻¹ else 0 := by
  classical
  simp [degreeInvMatrix, Matrix.diagonal_apply]

/-- Entry evaluation of `degreeInvMatrix` on off-diagonal `inl`/`inr` blocks. -/
@[simp]
theorem degreeInvMatrix_apply_inl_inr (G : SimpleGraph V) (u : V) (x : {v : V // v ≠ u})
    (z : Unit) : degreeInvMatrix G u (.inl x) (.inr z) = 0 := by
  classical
  simp [degreeInvMatrix]

/-- Entry evaluation of `degreeInvMatrix` on off-diagonal `inr`/`inl` blocks. -/
@[simp]
theorem degreeInvMatrix_apply_inr_inl (G : SimpleGraph V) (u : V) (z : Unit)
    (y : {v : V // v ≠ u}) : degreeInvMatrix G u (.inr z) (.inl y) = 0 := by
  classical
  simp [degreeInvMatrix]

/-- Entry evaluation of `degreeInvMatrix` on the absorbing block. -/
@[simp]
theorem degreeInvMatrix_apply_inr_inr (G : SimpleGraph V) (u : V) (z₁ z₂ : Unit) :
    degreeInvMatrix G u (.inr z₁) (.inr z₂) = 1 := by
  cases z₁; cases z₂
  classical
  simp [degreeInvMatrix]

/-- Entry evaluation of `absorbingAdjMatrix` on transient-to-transient pairs. -/
@[simp]
theorem absorbingAdjMatrix_apply_inl_inl (G : SimpleGraph V) (u : V) (x y : {v : V // v ≠ u}) :
    absorbingAdjMatrix G u (.inl x) (.inl y) =
      by classical exact if G.Adj x.1 y.1 then 1 else 0 := by
  rfl

/-- Entry evaluation of `absorbingAdjMatrix` on transient-to-absorbing pairs. -/
@[simp]
theorem absorbingAdjMatrix_apply_inl_inr (G : SimpleGraph V) (u : V) (x : {v : V // v ≠ u})
    (z : Unit) : absorbingAdjMatrix G u (.inl x) (.inr z) =
      by classical exact if G.Adj x.1 u then 1 else 0 := by
  rfl

/-- Entry evaluation of `absorbingAdjMatrix` on absorbing-to-transient pairs. -/
@[simp]
theorem absorbingAdjMatrix_apply_inr_inl (G : SimpleGraph V) (u : V) (z : Unit)
    (y : {v : V // v ≠ u}) : absorbingAdjMatrix G u (.inr z) (.inl y) = 0 := by
  rfl

/-- Entry evaluation of `absorbingAdjMatrix` on absorbing-to-absorbing pairs. -/
@[simp]
theorem absorbingAdjMatrix_apply_inr_inr (G : SimpleGraph V) (u : V) (z₁ z₂ : Unit) :
    absorbingAdjMatrix G u (.inr z₁) (.inr z₂) = 1 := by
  rfl

end MatrixDefs

section MatrixAlgebra

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Factorization `T = D · A` for the absorbing Markov transition matrix.** -/
theorem absorbingTransitionMatrix_eq_mul (G : SimpleGraph V) (u : V) :
    absorbingTransitionMatrix G u = degreeInvMatrix G u * absorbingAdjMatrix G u := by
  classical
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · rcases a with x | ⟨⟩ <;> rcases b with y | ⟨⟩ <;> simp
  · intro c _ hca
    rcases a with x | ⟨⟩ <;> rcases c with z | ⟨⟩
    · have hzx : z ≠ x := fun h ↦ hca (h ▸ rfl)
      rw [degreeInvMatrix_apply_inl_inl]
      split_ifs with h
      · exact absurd h.symm hzx
      · rw [zero_mul]
    · simp
    · simp
    · exact absurd rfl hca
  · intro h
    exact absurd (Finset.mem_univ a) h

private lemma finset_univ_eq_insert_subtype (u : V) :
    (Finset.univ : Finset V) =
      insert u ((Finset.univ : Finset {v : V // v ≠ u}).image Subtype.val) := by
  ext w
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_iff]
  exact (eq_or_ne w u).imp_right fun h ↦ ⟨⟨w, h⟩, trivial, rfl⟩

/-- The **fundamental matrix** `N = (I - Q)⁻¹` of the random walk on `G` absorbed at `u`. -/
@[nolint defsWithUnderscore]
noncomputable def fundamentalMatrix (G : SimpleGraph V) (u : V) :
    Matrix {v : V // v ≠ u} {v : V // v ≠ u} ℝ :=
  (1 - transientMatrix G u)⁻¹

/-- Definitional expansion of `fundamentalMatrix`. -/
theorem fundamentalMatrix_def (G : SimpleGraph V) (u : V) :
    fundamentalMatrix G u = (1 - transientMatrix G u)⁻¹ := by
  rfl

private lemma transientMatrix_mulVec_apply (G : SimpleGraph V) (u : V)
    (f : {v : V // v ≠ u} → ℝ) (x : {v : V // v ≠ u}) :
    (transientMatrix G u *ᵥ f) x =
      ((G.neighborSet x.1).ncard : ℝ)⁻¹ *
        ∑ w : V, (G.neighborSet x.1).indicator
          (fun w ↦ if h : w = u then 0 else f ⟨w, h⟩) w := by
  classical
  let g : V → ℝ := fun w ↦ if h : w = u then 0 else f ⟨w, h⟩
  have hpart :
      ∑ w : V, (G.neighborSet x.1).indicator g w =
        ∑ y : {v : V // v ≠ u}, if G.Adj x.1 y.1 then f y else 0 := by
    have hsplit :
        ∑ w : V, (G.neighborSet x.1).indicator g w =
          (if G.Adj x.1 u then g u else 0) +
            ∑ y : {v : V // v ≠ u}, (G.neighborSet x.1).indicator g y.1 := by
      have hu_not : u ∉ ((Finset.univ : Finset {v : V // v ≠ u}).image Subtype.val) := by simp
      rw [finset_univ_eq_insert_subtype u, Finset.sum_insert hu_not,
        Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
      congr 1
    have hgu : g u = 0 := by simp [g]
    rw [hgu, ite_self, zero_add] at hsplit
    rw [hsplit]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hgy : g y.1 = f y := by simp [g, y.2]
    by_cases hadj : G.Adj x.1 y.1
    · have hm : y.1 ∈ G.neighborSet x.1 := hadj
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hadj hn, Set.indicator_of_mem hm, hgy]
    · have hnm : y.1 ∉ G.neighborSet x.1 := hadj
      rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hadj, Set.indicator_of_notMem hnm]
  rw [hpart, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change transientMatrix G u x y * f y =
    ((G.neighborSet x.1).ncard : ℝ)⁻¹ * (if G.Adj x.1 y.1 then f y else 0)
  by_cases hadj : G.Adj x.1 y.1
  · rw [transientMatrix_apply_of_adj hadj, ite_eq_left_iff.mpr fun hn ↦ absurd hadj hn]
  · rw [transientMatrix_apply_of_not_adj hadj, ite_eq_right_iff.mpr fun hy ↦ absurd hy hadj,
      zero_mul, mul_zero]

private lemma eq_zero_of_one_sub_transientMatrix_mulVec_eq_zero_aux [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) {u : V}
    {f : {v : V // v ≠ u} → ℝ} (hf : (1 - transientMatrix G u) *ᵥ f = 0) : f = 0 := by
  let g : V → ℝ := fun w ↦ if h : w = u then 0 else f ⟨w, h⟩
  have hharm : ∀ w ∉ (∅ : Set V) ∪ {u}, g w = ∫ y, g y ∂(G.randomWalkKernel w) := fun w hw ↦ by
    have hwu : w ≠ u := by simpa using hw
    have hx := congrFun hf ⟨w, hwu⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hx
    rw [integral_randomWalkKernel_eq G (ncard_neighborSet_pos_of_ne hG hwu)]
    have hgw : g w = f ⟨w, hwu⟩ := by simp [g, hwu]
    rw [hgw]
    exact hx.trans (transientMatrix_mulVec_apply G u f ⟨w, hwu⟩)
  have hhit : ∀ w : V, markovChainLaw (Measure.dirac w) G.randomWalkKernel
      {ω | hittingAfter (fun k ω' ↦ ω' k) (∅ ∪ {u}) 0 ω ≠ ⊤} = 1 := fun w ↦ by
    rw [Set.empty_union]
    refine G.randomWalkKernel.hittingAfter_ne_top_of_meanSetHittingTime_ne_top
      (measurableSet_singleton u) ?_
    rw [← Kernel.meanHittingTime_def]
    exact meanHittingTime_ne_top_of_connected hG w u
  ext ⟨w, hwu⟩
  have hg := G.randomWalkKernel.eq_hitBeforeProb_of_bounded MeasurableSet.empty
    (measurableSet_singleton u) (Set.empty_disjoint _) hhit (measurable_of_countable g)
    ⟨∑ x : V, |g x|, fun x ↦ Finset.single_le_sum (fun y _ ↦ abs_nonneg (g y)) (Finset.mem_univ x)⟩
    (fun _ hx ↦ absurd hx (Set.notMem_empty _))
    (fun x hx ↦ by simp [g, Set.mem_singleton_iff.mp hx])
    hharm w
  rw [Kernel.hitBeforeProb_empty_left] at hg
  simpa [g, hwu] using hg

/-- For a finite connected graph `G`, `(1 - transientMatrix G u) *ᵥ f = 0` forces `f = 0`. -/
private lemma eq_zero_of_one_sub_transientMatrix_mulVec_eq_zero {G : SimpleGraph V}
    (hG : G.Connected) {u : V} {f : {v : V // v ≠ u} → ℝ}
    (hf : (1 - transientMatrix G u) *ᵥ f = 0) : f = 0 :=
  @eq_zero_of_one_sub_transientMatrix_mulVec_eq_zero_aux V _ _ ⊤
    (@MeasurableSingletonClass.mk V ⊤ fun _ ↦ trivial) G hG u f hf

/-- On a connected finite graph `G`, the matrix `I - Q` is invertible (`IsUnit`). -/
theorem isUnit_one_sub_transientMatrix {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    IsUnit (1 - transientMatrix G u) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro f₁ f₂ hf
  have hzero : (1 - transientMatrix G u) *ᵥ (f₁ - f₂) = 0 := by
    rw [Matrix.mulVec_sub, hf, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_one_sub_transientMatrix_mulVec_eq_zero hG hzero)

/-- On a connected finite graph `G`, `det (I - Q)` is a unit in `ℝ`. -/
theorem isUnit_det_one_sub_transientMatrix {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    IsUnit (1 - transientMatrix G u).det :=
  (Matrix.isUnit_iff_isUnit_det (1 - transientMatrix G u)).mp
    (isUnit_one_sub_transientMatrix hG u)

/-- Right inverse identity `N * (I - Q) = I` on a connected finite graph. -/
theorem fundamentalMatrix_mul_one_sub {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    fundamentalMatrix G u * (1 - transientMatrix G u) = 1 := by
  rw [fundamentalMatrix_def]
  exact Matrix.nonsing_inv_mul _ (isUnit_det_one_sub_transientMatrix hG u)

/-- Left inverse identity `(I - Q) * N = I` on a connected finite graph. -/
theorem one_sub_mul_fundamentalMatrix {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    (1 - transientMatrix G u) * fundamentalMatrix G u = 1 := by
  rw [fundamentalMatrix_def]
  exact Matrix.mul_nonsing_inv _ (isUnit_det_one_sub_transientMatrix hG u)

/-- **Linear system characterization of ASUA.** For a connected finite graph `G`
and absorbing vertex `u`, a transient vector `f : {v : V // v ≠ u} → ℝ` satisfies
`f = (fun x ↦ asua G x.1 u)` if and only if `(1 - Q) *ᵥ f = 1`. -/
theorem eq_asua_iff_one_sub_transientMatrix_mulVec_eq_one {G : SimpleGraph V}
    (hG : G.Connected) (u : V) (f : {v : V // v ≠ u} → ℝ) :
    f = (fun x ↦ asua G x.1 u) ↔ (1 - transientMatrix G u) *ᵥ f = 1 := by
  have hvec : (1 - transientMatrix G u) *ᵥ (fun x : {v : V // v ≠ u} ↦ asua G x.1 u) = 1 := by
    ext x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.one_apply,
      transientMatrix_mulVec_apply, asua_eq_one_add_sum_indicator hG x.2]
    have hfun : (fun w ↦ if h : w = u then 0 else asua G w u) = fun w ↦ asua G w u := by
      ext w
      split_ifs with hw
      · rw [hw, asua_self]
      · rfl
    rw [hfun]
    ring
  constructor
  · rintro rfl
    exact hvec
  · intro hf
    exact Matrix.mulVec_injective_of_isUnit
      (isUnit_one_sub_transientMatrix hG u) (hf.trans hvec.symm)

/-- **Fundamental-matrix ASUA theorem (`N · [1] = [t]`).** On a connected finite graph `G`,
multiplying `N = (I - Q)⁻¹` by the all-ones vector yields the transient ASUA vector
`fun x ↦ asua G x.1 u`. -/
theorem fundamentalMatrix_mulVec_one_eq_asua {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    fundamentalMatrix G u *ᵥ (1 : {v : V // v ≠ u} → ℝ) = fun x ↦ asua G x.1 u := by
  have ht : (1 - transientMatrix G u) *ᵥ (fun x : {v : V // v ≠ u} ↦ asua G x.1 u) = 1 :=
    (eq_asua_iff_one_sub_transientMatrix_mulVec_eq_one hG u _).mp rfl
  calc
    fundamentalMatrix G u *ᵥ (1 : {v : V // v ≠ u} → ℝ)
        = fundamentalMatrix G u *ᵥ
            ((1 - transientMatrix G u) *ᵥ fun x ↦ asua G x.1 u) := by rw [ht]
    _ = (fundamentalMatrix G u * (1 - transientMatrix G u)) *ᵥ fun x ↦ asua G x.1 u := by
        rw [Matrix.mulVec_mulVec]
    _ = fun x ↦ asua G x.1 u := by rw [fundamentalMatrix_mul_one_sub hG u, Matrix.one_mulVec]

private lemma transientMatrix_pow_nonneg (G : SimpleGraph V) (u : V) (k : ℕ)
    (x y : {v : V // v ≠ u}) : 0 ≤ ((transientMatrix G u) ^ k) x y := by
  induction k generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (transientMatrix_nonneg G u x z) (ih z y)

private lemma transientMatrix_rowSum_le_one (G : SimpleGraph V) (u : V)
    (x : {v : V // v ≠ u}) : ∑ y : {v : V // v ≠ u}, transientMatrix G u x y ≤ 1 := by
  classical
  have hsum : ∑ y : {v : V // v ≠ u}, transientMatrix G u x y =
      ((G.neighborSet x.1).ncard : ℝ)⁻¹ *
        ∑ y : {v : V // v ≠ u}, if G.Adj x.1 y.1 then 1 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hadj : G.Adj x.1 y.1
    · rw [transientMatrix_apply_of_adj hadj, ite_eq_left_iff.mpr fun h ↦ absurd hadj h, mul_one]
    · rw [transientMatrix_apply_of_not_adj hadj, ite_eq_right_iff.mpr fun h ↦ absurd h hadj,
        mul_zero]
  have hsplit : (∑ y : {v : V // v ≠ u}, if G.Adj x.1 y.1 then (1 : ℝ) else 0) +
      (if G.Adj x.1 u then 1 else 0) = ((G.neighborSet x.1).ncard : ℝ) := by
    have hu_not : u ∉ ((Finset.univ : Finset {v : V // v ≠ u}).image Subtype.val) := by simp
    have hcount : ∑ w : V, (if G.Adj x.1 w then (1 : ℝ) else 0) =
        ((G.neighborSet x.1).ncard : ℝ) := by
      rw [G.ncard_neighborSet x.1, ← G.card_neighborFinset_eq_degree,
        show G.neighborFinset x.1 = Finset.univ.filter (fun w ↦ G.Adj x.1 w) from by
          ext w; simp [mem_neighborFinset],
        Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
    rw [← hcount, finset_univ_eq_insert_subtype u, Finset.sum_insert hu_not,
      Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h), add_comm]
  rw [hsum]
  rcases Nat.eq_zero_or_pos (G.neighborSet x.1).ncard with h0 | hpos
  · rw [h0, Nat.cast_zero, inv_zero, zero_mul]
    exact zero_le_one
  · have hposR : (0 : ℝ) < (G.neighborSet x.1).ncard := Nat.cast_pos.mpr hpos
    have hle : ∑ y : {v : V // v ≠ u}, (if G.Adj x.1 y.1 then (1 : ℝ) else 0) ≤
        ((G.neighborSet x.1).ncard : ℝ) := by
      have h01 : (0 : ℝ) ≤ if G.Adj x.1 u then 1 else 0 := by split_ifs <;> norm_num
      linarith
    calc
      ((G.neighborSet x.1).ncard : ℝ)⁻¹ *
          ∑ y : {v : V // v ≠ u}, (if G.Adj x.1 y.1 then (1 : ℝ) else 0)
          ≤ ((G.neighborSet x.1).ncard : ℝ)⁻¹ * ((G.neighborSet x.1).ncard : ℝ) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hposR.le)
      _ = 1 := inv_mul_cancel₀ hposR.ne'

private lemma transientMatrix_rowSum_lt_one_of_adj {G : SimpleGraph V} {u : V}
    {x : {v : V // v ≠ u}} (hadj : G.Adj x.1 u) :
    ∑ y : {v : V // v ≠ u}, transientMatrix G u x y < 1 := by
  classical
  have hpos : 0 < (G.neighborSet x.1).ncard := by
    rw [Set.ncard_pos]
    exact ⟨u, hadj⟩
  have hposR : (0 : ℝ) < (G.neighborSet x.1).ncard := Nat.cast_pos.mpr hpos
  have hsum : ∑ y : {v : V // v ≠ u}, transientMatrix G u x y =
      ((G.neighborSet x.1).ncard : ℝ)⁻¹ *
        ∑ y : {v : V // v ≠ u}, if G.Adj x.1 y.1 then 1 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : G.Adj x.1 y.1
    · rw [transientMatrix_apply_of_adj hy, ite_eq_left_iff.mpr fun h ↦ absurd hy h, mul_one]
    · rw [transientMatrix_apply_of_not_adj hy, ite_eq_right_iff.mpr fun h ↦ absurd h hy,
        mul_zero]
  have hcount : (∑ y : {v : V // v ≠ u}, if G.Adj x.1 y.1 then (1 : ℝ) else 0) + 1 =
      ((G.neighborSet x.1).ncard : ℝ) := by
    have hu_not : u ∉ ((Finset.univ : Finset {v : V // v ≠ u}).image Subtype.val) := by simp
    have hfull : ∑ w : V, (if G.Adj x.1 w then (1 : ℝ) else 0) =
        ((G.neighborSet x.1).ncard : ℝ) := by
      rw [G.ncard_neighborSet x.1, ← G.card_neighborFinset_eq_degree,
        show G.neighborFinset x.1 = Finset.univ.filter (fun w ↦ G.Adj x.1 w) from by
          ext w; simp [mem_neighborFinset],
        Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
    rw [← hfull, finset_univ_eq_insert_subtype u, Finset.sum_insert hu_not,
      Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h),
      ite_eq_left_iff.mpr fun h ↦ absurd hadj h, add_comm]
  rw [hsum]
  calc
    ((G.neighborSet x.1).ncard : ℝ)⁻¹ *
        ∑ y : {v : V // v ≠ u}, (if G.Adj x.1 y.1 then (1 : ℝ) else 0)
        < ((G.neighborSet x.1).ncard : ℝ)⁻¹ * ((G.neighborSet x.1).ncard : ℝ) :=
          mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hposR)
    _ = 1 := inv_mul_cancel₀ hposR.ne'

private noncomputable def rowSum (G : SimpleGraph V) (u : V) (k : ℕ)
    (x : {v : V // v ≠ u}) : ℝ :=
  ∑ y : {v : V // v ≠ u}, ((transientMatrix G u) ^ k) x y

private lemma rowSum_add (G : SimpleGraph V) (u : V) (a b : ℕ) (x : {v : V // v ≠ u}) :
    rowSum G u (a + b) x =
      ∑ z : {v : V // v ≠ u}, ((transientMatrix G u) ^ a) x z * rowSum G u b z := by
  simp only [rowSum, pow_add, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.mul_sum]

private lemma rowSum_zero (G : SimpleGraph V) (u : V) (x : {v : V // v ≠ u}) :
    rowSum G u 0 x = 1 := by
  simp [rowSum, pow_zero, Matrix.one_apply]

private lemma rowSum_succ (G : SimpleGraph V) (u : V) (k : ℕ) (x : {v : V // v ≠ u}) :
    rowSum G u (k + 1) x = ∑ z : {v : V // v ≠ u}, transientMatrix G u x z * rowSum G u k z := by
  simpa [Nat.add_comm, pow_one] using rowSum_add G u 1 k x

private lemma rowSum_le_one (G : SimpleGraph V) (u : V) (k : ℕ) (x : {v : V // v ≠ u}) :
    rowSum G u k x ≤ 1 := by
  induction k generalizing x with
  | zero => rw [rowSum_zero]
  | succ k ih =>
    rw [rowSum_succ]
    calc
      ∑ z : {v : V // v ≠ u}, transientMatrix G u x z * rowSum G u k z
          ≤ ∑ z : {v : V // v ≠ u}, transientMatrix G u x z * 1 :=
            Finset.sum_le_sum fun z _ ↦
              mul_le_mul_of_nonneg_left (ih z) (transientMatrix_nonneg G u x z)
      _ = ∑ z : {v : V // v ≠ u}, transientMatrix G u x z := by simp
      _ ≤ 1 := transientMatrix_rowSum_le_one G u x

private lemma rowSum_antitone (G : SimpleGraph V) (u : V) (x : {v : V // v ≠ u}) :
    Antitone fun k ↦ rowSum G u k x := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  induction k generalizing x with
  | zero =>
    rw [rowSum_zero]
    simpa [rowSum, pow_one] using transientMatrix_rowSum_le_one G u x
  | succ k ih =>
    rw [rowSum_succ, rowSum_succ]
    exact Finset.sum_le_sum fun z _ ↦
      mul_le_mul_of_nonneg_left (ih z) (transientMatrix_nonneg G u x z)

private lemma rowSum_walk_lt_one {G : SimpleGraph V} {v t : V} (w : G.Walk v t) :
    ∀ (hv : v ≠ t), rowSum G t w.length ⟨v, hv⟩ < 1 := by
  induction w with
  | nil => intro hv; exact absurd rfl hv
  | cons hadj rest ih =>
    intro hv
    rename_i v z t
    by_cases hz : z = t
    · have hadj' : G.Adj v t := hz ▸ hadj
      have h1 : rowSum G t 1 ⟨v, hv⟩ < 1 := by
        simpa [rowSum, pow_one] using transientMatrix_rowSum_lt_one_of_adj (x := ⟨v, hv⟩) hadj'
      exact (rowSum_antitone G t ⟨v, hv⟩ (Nat.succ_le_succ (Nat.zero_le _))).trans_lt h1
    · have ih' : rowSum G t rest.length ⟨z, hz⟩ < 1 := ih hz
      rw [Walk.length_cons, rowSum_succ]
      have hposQ : 0 < transientMatrix G t ⟨v, hv⟩ ⟨z, hz⟩ := by
        rw [transientMatrix_apply_of_adj hadj, inv_pos, Nat.cast_pos, Set.ncard_pos]
        exact ⟨z, hadj⟩
      have hstrict :
          ∑ y : {x : V // x ≠ t}, transientMatrix G t ⟨v, hv⟩ y * rowSum G t rest.length y <
            ∑ y : {x : V // x ≠ t}, transientMatrix G t ⟨v, hv⟩ y := by
        refine Finset.sum_lt_sum (fun y _ ↦ ?_) ⟨⟨z, hz⟩, Finset.mem_univ _, ?_⟩
        · simpa using mul_le_mul_of_nonneg_left (rowSum_le_one G t rest.length y)
            (transientMatrix_nonneg G t ⟨v, hv⟩ y)
        · simpa using mul_lt_mul_of_pos_left ih' hposQ
      exact hstrict.trans_le (transientMatrix_rowSum_le_one G t ⟨v, hv⟩)

/-- **Nilpotent-limit theorem for the transient matrix (`lim_{k → ∞} Q^k = 0`).** On any finite
connected graph `G` with absorbing vertex `u`, `(transientMatrix G u) ^ k → 0` entrywise as
`k → ∞`. -/
theorem tendsto_transientMatrix_pow_zero {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    Filter.Tendsto (fun k : ℕ ↦ (transientMatrix G u) ^ k) Filter.atTop (nhds 0) := by
  classical
  change Filter.Tendsto (fun k : ℕ ↦ fun x y ↦ ((transientMatrix G u) ^ k) x y)
    Filter.atTop (nhds fun _ _ ↦ (0 : ℝ))
  rw [tendsto_pi_nhds]
  intro x
  rw [tendsto_pi_nhds]
  intro y
  let wfn : {v : V // v ≠ u} → ℕ := fun z ↦ (hG.preconnected z.1 u).some.length
  let M : ℕ := Finset.univ.sup wfn + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hrow_M : ∀ z : {v : V // v ≠ u}, rowSum G u M z < 1 := fun z ↦ by
    have hw := rowSum_walk_lt_one (hG.preconnected z.1 u).some z.2
    have hle : wfn z ≤ M := (Finset.le_sup (Finset.mem_univ z)).trans (Nat.le_succ _)
    exact (rowSum_antitone G u z hle).trans_lt hw
  let hne : (Finset.univ : Finset {v : V // v ≠ u}).Nonempty := ⟨x, Finset.mem_univ x⟩
  let θ : ℝ := Finset.univ.sup' hne (fun z ↦ rowSum G u M z)
  have hθ_nonneg : 0 ≤ θ :=
    (Finset.sum_nonneg fun z _ ↦ transientMatrix_pow_nonneg G u M x z).trans
      (Finset.le_sup' (fun z ↦ rowSum G u M z) (Finset.mem_univ x))
  have hθ_lt_one : θ < 1 := (Finset.sup'_lt_iff hne).mpr fun z _ ↦ hrow_M z
  have hpow_M : ∀ (q : ℕ) (z : {v : V // v ≠ u}), rowSum G u (q * M) z ≤ θ ^ q := by
    intro q
    induction q with
    | zero =>
      intro z
      rw [Nat.zero_mul, rowSum_zero, pow_zero]
    | succ q ih =>
      intro z
      have hadd : (q + 1) * M = M + q * M := by ring
      rw [hadd, rowSum_add]
      calc
        ∑ w : {v : V // v ≠ u}, ((transientMatrix G u) ^ M) z w * rowSum G u (q * M) w
            ≤ ∑ w : {v : V // v ≠ u}, ((transientMatrix G u) ^ M) z w * θ ^ q :=
              Finset.sum_le_sum fun w _ ↦
                mul_le_mul_of_nonneg_left (ih w) (transientMatrix_pow_nonneg G u M z w)
        _ = rowSum G u M z * θ ^ q := by rw [← Finset.sum_mul]; rfl
        _ ≤ θ * θ ^ q :=
              mul_le_mul_of_nonneg_right
                (Finset.le_sup' (fun a ↦ rowSum G u M a) (Finset.mem_univ z))
                (pow_nonneg hθ_nonneg q)
        _ = θ ^ (q + 1) := (pow_succ' θ q).symm
  have hbound : ∀ k : ℕ, ((transientMatrix G u) ^ k) x y ≤ θ ^ (k / M) := fun k ↦ by
    have hle_sum : ((transientMatrix G u) ^ k) x y ≤ rowSum G u k x :=
      Finset.single_le_sum (fun w _ ↦ transientMatrix_pow_nonneg G u k x w) (Finset.mem_univ y)
    have hdiv : (k / M) * M ≤ k := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le k M
    exact hle_sum.trans ((rowSum_antitone G u x hdiv).trans (hpow_M (k / M) x))
  have htend_div : Filter.Tendsto (fun k : ℕ ↦ k / M) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b * M, fun k hk ↦ ?_⟩
    exact (Nat.le_div_iff_mul_le hM_pos).mpr hk
  have htend_pow : Filter.Tendsto (fun k : ℕ ↦ θ ^ (k / M)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nonneg hθ_lt_one).comp htend_div
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_pow
    (fun k ↦ transientMatrix_pow_nonneg G u k x y) hbound

private lemma sum_range_pow_mul_one_sub {R : Type*} [Ring R] (a : R) (n : ℕ) :
    (∑ k ∈ Finset.range n, a ^ k) * (1 - a) = 1 - a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    noncomm_ring

/-- **Neumann series for the fundamental matrix (`∑' k, Q^k = N`).** On any connected finite graph
`G` with absorbing vertex `u`, the power series `∑_{k=0}^∞ Q^k` converges to `N = (I - Q)⁻¹`. -/
theorem hasSum_transientMatrix_pow_eq_fundamentalMatrix {G : SimpleGraph V}
    (hG : G.Connected) (u : V) :
    HasSum (fun k : ℕ ↦ (transientMatrix G u) ^ k) (fundamentalMatrix G u) := by
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, (transientMatrix G u) ^ k =
      fundamentalMatrix G u - (transientMatrix G u) ^ n * fundamentalMatrix G u := fun n ↦ by
    calc
      ∑ k ∈ Finset.range n, (transientMatrix G u) ^ k
          = (∑ k ∈ Finset.range n, (transientMatrix G u) ^ k) *
              ((1 - transientMatrix G u) * fundamentalMatrix G u) := by
            rw [one_sub_mul_fundamentalMatrix hG u, Matrix.mul_one]
      _ = ((∑ k ∈ Finset.range n, (transientMatrix G u) ^ k) *
            (1 - transientMatrix G u)) * fundamentalMatrix G u := by rw [Matrix.mul_assoc]
      _ = (1 - (transientMatrix G u) ^ n) * fundamentalMatrix G u := by
            rw [sum_range_pow_mul_one_sub]
      _ = fundamentalMatrix G u - (transientMatrix G u) ^ n * fundamentalMatrix G u := by
            rw [Matrix.sub_mul, Matrix.one_mul]
  have hmul : Filter.Tendsto (fun n : ℕ ↦ (transientMatrix G u) ^ n * fundamentalMatrix G u)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_transientMatrix_pow_zero hG u).mul tendsto_const_nhds
  have htendMat : Filter.Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (transientMatrix G u) ^ k)
      Filter.atTop (nhds (fundamentalMatrix G u)) := by
    have hsub : Filter.Tendsto
        (fun n : ℕ ↦ fundamentalMatrix G u - (transientMatrix G u) ^ n * fundamentalMatrix G u)
        Filter.atTop (nhds (fundamentalMatrix G u)) := by
      simpa using tendsto_const_nhds.sub hmul
    exact hsub.congr fun n ↦ (hpart n).symm
  change HasSum (fun (k : ℕ) (x y : {v : V // v ≠ u}) ↦ ((transientMatrix G u) ^ k) x y)
    (fun x y ↦ fundamentalMatrix G u x y)
  rw [Pi.hasSum]
  intro x
  rw [Pi.hasSum]
  intro y
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ transientMatrix_pow_nonneg G u k x y)]
  have hxy := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htendMat x) y)
  refine hxy.congr fun n ↦ ?_
  rw [Matrix.sum_apply]

/-- Infinite-sum form of the Neumann series: `∑' k : ℕ, (transientMatrix G u) ^ k = N`. -/
theorem tsum_transientMatrix_pow_eq_fundamentalMatrix {G : SimpleGraph V}
    (hG : G.Connected) (u : V) :
    ∑' k : ℕ, (transientMatrix G u) ^ k = fundamentalMatrix G u :=
  (hasSum_transientMatrix_pow_eq_fundamentalMatrix hG u).tsum_eq

end MatrixAlgebra

end AbsorbingMatrices

end Papers.arxiv_2604_23379

end
