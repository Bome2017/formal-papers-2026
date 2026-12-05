/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose de Brito, Felipe Lara, Tran Van Thang,
   "Splitting Proximal Point Algorithms for the Sum of Prox-Convex Functions", arXiv:2601.06970,
   https://arxiv.org/abs/2601.06970. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_06970/README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2601_06970.PermutedMethod

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stochastic Random-Order Splitting Proximal Point Algorithm (`arXiv:2601.06970`)

This module formalizes Section 3.2 of José de Brito, Felipe Lara, and Tran Van Thang,
*Splitting Proximal Point Algorithms for the Sum of Prox-Convex Functions* (`arXiv:2601.06970`):

- Bernoulli product probability space `(ℕ → Fin N, ℙ)` over the finite uniform distribution on
  `Fin N`, with explicit finite-cylinder product formula (`bernoulliSeqMeasure_cylinder`) and
  i.i.d. coordinate process `bernoulliCoord k ω := ω k`.
- Adapted shifted filtration `bernoulliFiltration N k := blockSigma (fun i ω ↦ ω i) (Set.Iio k)`
  (`σ(r₀, …, r_{k-1})`, with `bernoulliFiltration N 0 = ⊥`), ensuring `r_k` is independent of
  `ℱ_k` while `x_k` is `ℱ_k`-measurable.
- Method 2: `stochasticOrbit`, feasibility `stochasticOrbit_mem_K`,
  relational uniqueness `eq_stochasticOrbit_of_mem_proxSetOn`, adaptedness, and uniform
  deterministic step/diameter bounds.
- Conditional one-step descent inequality (Proposition 3.2,
  `\eqref{bound:sto}`): `stochasticOrbit_condExp_descent`.
- Supermartingale convergence theorem (Theorem 3.2):
  `supermartingale_convergence_thm`, derived from `MeasureTheory.IsAlmostSupermartingale`.
- Almost sure convergence of Method 2 iterates to a random global minimizer under
  Robbins–Monro step sizes in proper real inner product spaces and `EuclideanSpace ℝ (Fin d)`
  (Theorem 3.3): `stochasticOrbit_ae_tendsto_isMinOn`.

## Main declarations

- `Papers.arxiv_2601_06970.bernoulliSeqMeasure`,
  `Papers.arxiv_2601_06970.bernoulliSeqMeasure_cylinder`
- `Papers.arxiv_2601_06970.bernoulliCoord`, `Papers.arxiv_2601_06970.bernoulliFiltration`
- `Papers.arxiv_2601_06970.indep_bernoulliCoord_bernoulliFiltration`
- `Papers.arxiv_2601_06970.stochasticOrbit`, `Papers.arxiv_2601_06970.stochasticOrbit_mem_K`,
  `Papers.arxiv_2601_06970.eq_stochasticOrbit_of_mem_proxSetOn`
- `Papers.arxiv_2601_06970.stochasticOrbit_condExp_descent`
- `Papers.arxiv_2601_06970.supermartingale_convergence_thm`
- `Papers.arxiv_2601_06970.stochasticOrbit_ae_tendsto_isMinOn` (Theorem 3.3)
-/

public section

namespace Papers.arxiv_2601_06970

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology VariationalAnalysis
  PaperLib.VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace MeasureTheory ProbabilityTheory

section BernoulliSpace

/-- Uniform Bernoulli product measure `ℙ = (uniformFinMeasure N)^ℕ` on infinite index sequences
`ℕ → Fin N` for `N ≥ 1`. -/
noncomputable def bernoulliSeqMeasure (N : ℕ) [NeZero N] : Measure (ℕ → Fin N) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure N (Nat.succ_le_of_lt (NeZero.pos N))

/-- Definitional unfolding of `Papers.arxiv_2601_06970.bernoulliSeqMeasure`. -/
theorem bernoulliSeqMeasure_def (N : ℕ) [NeZero N] :
    bernoulliSeqMeasure N =
      Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure N (Nat.succ_le_of_lt (NeZero.pos N)) := by
  rfl

/-- `Papers.arxiv_2601_06970.bernoulliSeqMeasure` is a probability measure on `ℕ → Fin N`. -/
instance instIsProbabilityMeasureBernoulliSeqMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (bernoulliSeqMeasure N) := by
  rw [bernoulliSeqMeasure_def]
  infer_instance

/-- Finite cylinder probability formula for `bernoulliSeqMeasure`:
`ℙ({ω | ∀ i ∈ s, ω i = a i}) = ∏ i ∈ s, (N : ℝ≥0∞)⁻¹`. -/
theorem bernoulliSeqMeasure_cylinder (N : ℕ) [NeZero N] (s : Finset ℕ) (a : ℕ → Fin N) :
    bernoulliSeqMeasure N {ω : ℕ → Fin N | ∀ i ∈ s, ω i = a i} =
      ∏ _ ∈ s, (N : ℝ≥0∞)⁻¹ := by
  have hset :
      {ω : ℕ → Fin N | ∀ i ∈ s, ω i = a i} =
        Set.pi (s : Set ℕ) fun i ↦ ({a i} : Set (Fin N)) := by
    ext ω
    simp [Set.mem_pi]
  rw [hset, bernoulliSeqMeasure_def, Measure.infinitePi_pi _ (fun i _ ↦ measurableSet_singleton _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact uniformFinMeasure_apply_singleton N (Nat.succ_le_of_lt (NeZero.pos N)) (a i)

/-- The `k`-th random index coordinate `r_k(ω) = ω k` on `ℕ → Fin N`. -/
def bernoulliCoord {N : ℕ} (k : ℕ) (ω : ℕ → Fin N) : Fin N :=
  ω k

/-- Definitional unfolding of `Papers.arxiv_2601_06970.bernoulliCoord`. -/
theorem bernoulliCoord_def {N : ℕ} (k : ℕ) (ω : ℕ → Fin N) :
    bernoulliCoord k ω = ω k := by
  rfl

/-- Evaluation of `Papers.arxiv_2601_06970.bernoulliCoord`. -/
@[simp, grind =]
theorem bernoulliCoord_apply {N : ℕ} (k : ℕ) (ω : ℕ → Fin N) :
    bernoulliCoord k ω = ω k := by
  rfl

/-- Each coordinate `bernoulliCoord k` is measurable. -/
theorem measurable_bernoulliCoord {N : ℕ} (k : ℕ) :
    Measurable (bernoulliCoord (N := N) k) :=
  measurable_pi_apply k

/-- Pushforward law of `bernoulliCoord k` under `bernoulliSeqMeasure N` is uniform on `Fin N`. -/
theorem map_bernoulliCoord (N : ℕ) [NeZero N] (k : ℕ) :
    (bernoulliSeqMeasure N).map (bernoulliCoord k) =
      uniformFinMeasure N (Nat.succ_le_of_lt (NeZero.pos N)) := by
  rw [bernoulliSeqMeasure_def]
  exact Measure.infinitePi_map_eval
    (μ := fun _ : ℕ ↦ uniformFinMeasure N (Nat.succ_le_of_lt (NeZero.pos N))) k

/-- Coordinate random variables `bernoulliCoord` are mutually independent under
`bernoulliSeqMeasure N`. -/
theorem iIndepFun_bernoulliCoord (N : ℕ) [NeZero N] :
    iIndepFun (bernoulliCoord (N := N)) (bernoulliSeqMeasure N) := by
  rw [bernoulliSeqMeasure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi _

/-- Natural filtration `ℱ_k := σ(r₀, …, r_{k-1})` generated by coordinates strictly before `k`
(`ℱ_0 = ⊥`). -/
def bernoulliFiltration (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin N)) where
  seq k := TauCeti.Probability.blockSigma (fun i (ω : ℕ → Fin N) ↦ ω i) (Set.Iio k)
  mono' _ _ hab := TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hab)
  le' _ := TauCeti.Probability.blockSigma_le _ (fun i _ ↦ measurable_pi_apply i)

/-- At `k = 0`, `bernoulliFiltration N 0 = ⊥`. -/
@[simp]
theorem bernoulliFiltration_zero (N : ℕ) : bernoulliFiltration N 0 = ⊥ := by
  have h0 : (Set.Iio 0 : Set ℕ) = ∅ := by ext; simp
  change TauCeti.Probability.blockSigma (fun i (ω : ℕ → Fin N) ↦ ω i) (Set.Iio 0) = ⊥
  rw [h0, TauCeti.Probability.blockSigma_empty]

/-- For every `i < k`, `bernoulliCoord i` is `bernoulliFiltration N k`-measurable. -/
theorem measurable_bernoulliCoord_filtration {N : ℕ} {i k : ℕ} (hik : i < k) :
    Measurable[bernoulliFiltration N k] (bernoulliCoord (N := N) i) :=
  TauCeti.Probability.measurable_blockSigma_of_mem hik

/-- The `k`-th coordinate `bernoulliCoord k` is independent of `bernoulliFiltration N k`. -/
theorem indep_bernoulliCoord_bernoulliFiltration (N : ℕ) [NeZero N] (k : ℕ) :
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (bernoulliCoord (N := N) k) inferInstance)
      (bernoulliFiltration N k) (bernoulliSeqMeasure N) := by
  have hindep :
      ProbabilityTheory.Indep
        (TauCeti.Probability.blockSigma (fun i (ω : ℕ → Fin N) ↦ ω i) {k})
        (TauCeti.Probability.blockSigma (fun i (ω : ℕ → Fin N) ↦ ω i) (Set.Iio k))
        (bernoulliSeqMeasure N) :=
    TauCeti.Probability.indep_blockSigma_of_disjoint (iIndepFun_bernoulliCoord N)
      (fun i ↦ measurable_pi_apply i) (Set.disjoint_singleton_left.mpr (lt_irrefl k))
  have hle :
      MeasurableSpace.comap (bernoulliCoord (N := N) k) inferInstance ≤
        TauCeti.Probability.blockSigma (fun i (ω : ℕ → Fin N) ↦ ω i) {k} :=
    (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i (ω : ℕ → Fin N) ↦ ω i) (Set.mem_singleton k)).comap_le
  exact indep_of_indep_of_le_left hindep hle

end BernoulliSpace

section StochasticSequence

/-- Canonical `proxOn` realization of Method 2:
`x_{k+1}(ω) = proxOn (f (ω k)) K (β k) (x_k ω)` starting from `x₀`. -/
noncomputable def stochasticOrbit {N : ℕ} {H : Type*} [PseudoEMetricSpace H]
    (f : Fin N → H → EReal) (K : Set H) (β : ℕ → ℝ≥0) (x₀ : H) : ℕ → (ℕ → Fin N) → H :=
  Nat.rec (fun _ ↦ x₀) fun k cur ω ↦ proxOn (f (ω k)) K (β k) (cur ω)

/-- Initial iterate of `Papers.arxiv_2601_06970.stochasticOrbit`. -/
@[simp, grind =]
theorem stochasticOrbit_zero {N : ℕ} {H : Type*} [PseudoEMetricSpace H]
    (f : Fin N → H → EReal) (K : Set H) (β : ℕ → ℝ≥0) (x₀ : H) (ω : ℕ → Fin N) :
    stochasticOrbit f K β x₀ 0 ω = x₀ := by
  rfl

/-- Inductive step of `Papers.arxiv_2601_06970.stochasticOrbit`. -/
@[simp, grind =]
theorem stochasticOrbit_succ {N : ℕ} {H : Type*} [PseudoEMetricSpace H]
    (f : Fin N → H → EReal) (K : Set H) (β : ℕ → ℝ≥0) (x₀ : H) (k : ℕ) (ω : ℕ → Fin N) :
    stochasticOrbit f K β x₀ (k + 1) ω =
      proxOn (f (ω k)) K (β k) (stochasticOrbit f K β x₀ k ω) := by
  rfl

/-- Every iterate `stochasticOrbit f K β x₀ k ω` remains in `K` when `x₀ ∈ K` and each
component `f i` is prox-convex on `K` at `β k`. -/
theorem stochasticOrbit_mem_K {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : Fin N → H → EReal} {K : Set H} {β : ℕ → ℝ≥0} {x₀ : H} {α : ℝ}
    (hx₀ : x₀ ∈ K) (hpc : ∀ k : ℕ, ∀ i : Fin N, IsProxConvexAtOn α (β k) (f i) K K)
    (hbot : ∀ i y, f i y ≠ ⊥) (hdom : ∀ i, ∃ y₀ ∈ K, f i y₀ ≠ ⊤)
    (k : ℕ) (ω : ℕ → Fin N) :
    stochasticOrbit f K β x₀ k ω ∈ K := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [stochasticOrbit_succ]
    exact (hpc k (ω k)).proxOn_mem_K (hbot (ω k)) (hdom (ω k)) ih

/-- At every step `k` and sample `ω`, `x_{k+1}(ω) ∈ proxSetOn (f (ω k)) K (β k) (x_k ω)`. -/
theorem stochasticOrbit_mem_proxSetOn {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : Fin N → H → EReal} {K : Set H} {β : ℕ → ℝ≥0} {x₀ : H} {α : ℝ}
    (hx₀ : x₀ ∈ K) (hpc : ∀ k : ℕ, ∀ i : Fin N, IsProxConvexAtOn α (β k) (f i) K K)
    (hbot : ∀ i y, f i y ≠ ⊥) (hdom : ∀ i, ∃ y₀ ∈ K, f i y₀ ≠ ⊤)
    (k : ℕ) (ω : ℕ → Fin N) :
    stochasticOrbit f K β x₀ (k + 1) ω ∈
      proxSetOn (f (ω k)) K (β k) (stochasticOrbit f K β x₀ k ω) := by
  rw [stochasticOrbit_succ]
  exact (hpc k (ω k)).proxOn_mem_proxSetOn
    (stochasticOrbit_mem_K hx₀ hpc hbot hdom k ω)

/-- Any stochastic sequence `x : ℕ → (ℕ → Fin N) → H` satisfying `x 0 ω = x₀` and
`x (k + 1) ω ∈ proxSetOn (f (ω k)) K (β k) (x k ω)` for all `k, ω` coincides with
`stochasticOrbit f K β x₀`. -/
theorem eq_stochasticOrbit_of_mem_proxSetOn {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : Fin N → H → EReal} {K : Set H} {β : ℕ → ℝ≥0} {x₀ : H} {α : ℝ}
    (hx₀ : x₀ ∈ K) (hpc : ∀ k : ℕ, ∀ i : Fin N, IsProxConvexAtOn α (β k) (f i) K K)
    (hbot : ∀ i y, f i y ≠ ⊥) (hdom : ∀ i, ∃ y₀ ∈ K, f i y₀ ≠ ⊤)
    {x : ℕ → (ℕ → Fin N) → H} (hx0 : ∀ ω, x 0 ω = x₀)
    (hstep : ∀ k ω, x (k + 1) ω ∈ proxSetOn (f (ω k)) K (β k) (x k ω)) :
    ∀ k ω, x k ω = stochasticOrbit f K β x₀ k ω := by
  intro k
  induction k with
  | zero =>
    intro ω
    rw [hx0 ω, stochasticOrbit_zero]
  | succ k ih =>
    intro ω
    have hmem : stochasticOrbit f K β x₀ k ω ∈ K :=
      stochasticOrbit_mem_K hx₀ hpc hbot hdom k ω
    rw [stochasticOrbit_succ,
      (hpc k (ω k)).eq_proxOn_iff_mem_proxSetOn (hbot (ω k)) (hdom (ω k)) hmem, ← ih ω]
    exact hstep k ω

/-- Adapted measurability: `stochasticOrbit f K β x₀ k` is `bernoulliFiltration N k`-measurable
whenever `K` is closed and each component is prox-convex on `K`. -/
theorem measurable_stochasticOrbit {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {f : Fin N → H → EReal} {K : Set H} {β : ℕ → ℝ≥0} {x₀ : H} {α : ℝ}
    (hx₀ : x₀ ∈ K) (hK : IsClosed K)
    (hpc : ∀ k : ℕ, ∀ i : Fin N, IsProxConvexAtOn α (β k) (f i) K K)
    (hbot : ∀ i y, f i y ≠ ⊥) (hdom : ∀ i, ∃ y₀ ∈ K, f i y₀ ≠ ⊤)
    (k : ℕ) :
    Measurable[bernoulliFiltration N k] (stochasticOrbit f K β x₀ k) := by
  classical
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    intro s hs
    have hcoord : Measurable[bernoulliFiltration N (k + 1)] (bernoulliCoord (N := N) k) :=
      measurable_bernoulliCoord_filtration (Nat.lt_succ_self k)
    have hprev : Measurable[bernoulliFiltration N (k + 1)] (stochasticOrbit f K β x₀ k) :=
      ih.mono ((bernoulliFiltration N).mono k.le_succ) le_rfl
    let safeProx : Fin N → H → H := fun i z ↦ K.piecewise (proxOn (f i) K (β k)) (fun _ ↦ x₀) z
    have hsafe_meas : ∀ i : Fin N, Measurable (safeProx i) := fun i ↦ by
      have hcont : ContinuousOn (proxOn (f i) K (β k)) K :=
        ((hpc k i).lipschitzOnWith_one_proxOn (hbot i) (hdom i)).continuousOn
      exact hcont.measurable_piecewise continuous_const.continuousOn hK.measurableSet
    have hpre_eq :
        stochasticOrbit f K β x₀ (k + 1) ⁻¹' s =
          ⋃ i : Fin N,
            ({ω : ℕ → Fin N | bernoulliCoord k ω = i} ∩
              {ω : ℕ → Fin N | safeProx i (stochasticOrbit f K β x₀ k ω) ∈ s}) := by
      ext ω
      simp only [Set.mem_preimage, stochasticOrbit_succ, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq, bernoulliCoord_apply]
      constructor
      · intro hω
        refine ⟨ω k, rfl, ?_⟩
        have hmemK := stochasticOrbit_mem_K hx₀ hpc hbot hdom k ω
        simpa only [safeProx, piecewise_eq_of_mem _ _ _ hmemK] using hω
      · rintro ⟨i, rfl, hi⟩
        have hmemK := stochasticOrbit_mem_K hx₀ hpc hbot hdom k ω
        simpa only [safeProx, piecewise_eq_of_mem _ _ _ hmemK] using hi
    rw [hpre_eq]
    refine MeasurableSet.iUnion fun i ↦ MeasurableSet.inter ?_ ?_
    · exact hcoord (measurableSet_singleton i)
    · exact ((hsafe_meas i).comp hprev) hs

/-- Uniform deterministic pathwise norm bound on `stochasticOrbit`:
`‖stochasticOrbit f K β x₀ k ω - x₀‖ ≤ 2 * L * ∑ j ∈ Finset.range k, (β j : ℝ)`. -/
theorem norm_stochasticOrbit_sub_le {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : Fin N → H → EReal} {K : Set H} {β : ℕ → ℝ≥0} {x₀ : H} {α L : ℝ}
    (hx₀ : x₀ ∈ K) (hpc : ∀ k : ℕ, ∀ i : Fin N, IsProxConvexAtOn α (β k) (f i) K K)
    (hbot : ∀ i y, f i y ≠ ⊥) (htop : ∀ i, ∀ y ∈ K, f i y ≠ ⊤)
    (hL : 0 ≤ L)
    (hlip : ∀ i : Fin N, ∀ u ∈ K, ∀ v ∈ K, |(f i u).toReal - (f i v).toReal| ≤ L * ‖u - v‖)
    (k : ℕ) (ω : ℕ → Fin N) :
    ‖stochasticOrbit f K β x₀ k ω - x₀‖ ≤ 2 * L * ∑ j ∈ Finset.range k, (β j : ℝ) := by
  have hdom : ∀ i, ∃ y₀ ∈ K, f i y₀ ≠ ⊤ := fun i ↦ ⟨x₀, hx₀, htop i x₀ hx₀⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have htri :
        ‖stochasticOrbit f K β x₀ (k + 1) ω - x₀‖ ≤
          ‖stochasticOrbit f K β x₀ (k + 1) ω - stochasticOrbit f K β x₀ k ω‖ +
            ‖stochasticOrbit f K β x₀ k ω - x₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hxk_K : stochasticOrbit f K β x₀ k ω ∈ K :=
      stochasticOrbit_mem_K hx₀ hpc hbot hdom k ω
    have hxk1_K : stochasticOrbit f K β x₀ (k + 1) ω ∈ K :=
      stochasticOrbit_mem_K hx₀ hpc hbot hdom (k + 1) ω
    have hstep_mem := stochasticOrbit_mem_proxSetOn hx₀ hpc hbot hdom k ω
    have hstep_bd :
        ‖stochasticOrbit f K β x₀ (k + 1) ω - stochasticOrbit f K β x₀ k ω‖ ≤
          2 * (β k : ℝ) * L := by
      refine norm_sub_le_of_mem_proxSetOn_lipschitzOn (hpc k (ω k)).beta_pos (hbot (ω k))
        hxk_K (htop (ω k) _ hxk_K) hstep_mem hL ?_
      have h1 := hlip (ω k) _ hxk_K _ hxk1_K
      rw [norm_sub_rev] at h1
      exact (le_abs_self _).trans h1
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- Uniform deterministic `L^1`-integrability of `ω ↦ ‖stochasticOrbit ... k ω - x‖ ^ 2`. -/
theorem integrable_norm_sq_stochasticOrbit {N : ℕ} [NeZero N] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {f : Fin N → H → EReal} {K : Set H} {β : ℕ → ℝ≥0} {x₀ : H} {α L : ℝ}
    (hx₀ : x₀ ∈ K) (hK : IsClosed K)
    (hpc : ∀ k : ℕ, ∀ i : Fin N, IsProxConvexAtOn α (β k) (f i) K K)
    (hbot : ∀ i y, f i y ≠ ⊥) (htop : ∀ i, ∀ y ∈ K, f i y ≠ ⊤)
    (hL : 0 ≤ L)
    (hlip : ∀ i : Fin N, ∀ u ∈ K, ∀ v ∈ K, |(f i u).toReal - (f i v).toReal| ≤ L * ‖u - v‖)
    (k : ℕ) (x : H) :
    Integrable (fun ω ↦ ‖stochasticOrbit f K β x₀ k ω - x‖ ^ 2) (bernoulliSeqMeasure N) := by
  have hdom : ∀ i, ∃ y₀ ∈ K, f i y₀ ≠ ⊤ := fun i ↦ ⟨x₀, hx₀, htop i x₀ hx₀⟩
  have hmeas : Measurable (fun ω ↦ ‖stochasticOrbit f K β x₀ k ω - x‖ ^ 2) := by
    have hxk := (measurable_stochasticOrbit hx₀ hK hpc hbot hdom k).mono
      ((bernoulliFiltration N).le k) le_rfl
    exact ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).measurable.comp hxk
  set R : ℝ := ‖x₀ - x‖ + 2 * L * ∑ j ∈ Finset.range k, (β j : ℝ)
  refine (integrable_const (R ^ 2)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have htri : ‖stochasticOrbit f K β x₀ k ω - x‖ ≤
      ‖stochasticOrbit f K β x₀ k ω - x₀‖ + ‖x₀ - x‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hbd := norm_stochasticOrbit_sub_le hx₀ hpc hbot htop hL hlip k ω
  have hle_R : ‖stochasticOrbit f K β x₀ k ω - x‖ ≤ R := by dsimp only [R]; linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hle_R 2

end StochasticSequence

section StochasticConvergence

/-- **Proposition 3.2 (`\label{stochastic-descent}`, `\eqref{bound:sto}`)**: conditional one-step
quadratic descent for Method 2 with respect to the adapted filtration
`ℱ_k = σ(r₀, …, r_{k-1})`: for every `x ∈ K` and `k : ℕ`,
`𝔼[‖x_{k+1} - x‖^2 | ℱ_k] ≤ ‖x_k - x‖^2 - (2 * β_k / (α * N)) * (f(x_k) - f(x)) +
  4 * β_k^2 * L^2 / α` almost surely under `bernoulliSeqMeasure N`. -/
theorem stochasticOrbit_condExp_descent {N : ℕ} [NeZero N] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {f : Fin N → H → EReal} {K : Set H} {β : ℕ → ℝ≥0} {x₀ : H} {α L : ℝ}
    (hx₀ : x₀ ∈ K) (hK : IsClosed K)
    (hpc : ∀ k : ℕ, ∀ i : Fin N, IsProxConvexAtOn α (β k) (f i) K K)
    (hbot : ∀ i y, f i y ≠ ⊥) (htop : ∀ i, ∀ y ∈ K, f i y ≠ ⊤)
    (hL : 0 ≤ L)
    (hlip : ∀ i : Fin N, ∀ u ∈ K, ∀ v ∈ K, |(f i u).toReal - (f i v).toReal| ≤ L * ‖u - v‖)
    (k : ℕ) {x : H} (hxK : x ∈ K) :
    (bernoulliSeqMeasure N)[
        fun ω ↦ ‖stochasticOrbit f K β x₀ (k + 1) ω - x‖ ^ 2 | bernoulliFiltration N k] ≤ᵐ[
        bernoulliSeqMeasure N]
      fun ω ↦
        ‖stochasticOrbit f K β x₀ k ω - x‖ ^ 2 -
          (2 * (β k : ℝ) / (α * (N : ℝ))) *
            (realSumObj f (stochasticOrbit f K β x₀ k ω) - realSumObj f x) +
          (4 * (β k : ℝ) ^ 2 * L ^ 2) / α := by
  classical
  have hdom : ∀ i, ∃ y₀ ∈ K, f i y₀ ≠ ⊤ := fun i ↦ ⟨x, hxK, htop i x hxK⟩
  have hα : 0 < α := (hpc k ⟨0, NeZero.pos N⟩).alpha_pos
  have hβk : (0 : ℝ) < β k := NNReal.coe_pos.mpr (hpc k ⟨0, NeZero.pos N⟩).beta_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let g : H × Fin N → ℝ := fun p ↦
    if p.1 ∈ K then ‖proxOn (f p.2) K (β k) p.1 - x‖ ^ 2 else ‖x₀ - x‖ ^ 2
  have hg_meas : StronglyMeasurable g := by
    have hg_sum : g = fun p : H × Fin N ↦ ∑ i : Fin N,
        if p.2 = i then (K.piecewise (fun z ↦ ‖proxOn (f i) K (β k) z - x‖ ^ 2)
          (fun _ ↦ ‖x₀ - x‖ ^ 2) p.1) else 0 := by
      ext ⟨z, j⟩
      rw [Finset.sum_eq_single j]
      · by_cases hz : z ∈ K <;> simp [g, hz]
      · intro i _ hij; simp [hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hg_sum]
    refine Measurable.stronglyMeasurable (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    have hslice : Measurable (fun z : H ↦
        K.piecewise (fun z ↦ ‖proxOn (f i) K (β k) z - x‖ ^ 2) (fun _ ↦ ‖x₀ - x‖ ^ 2) z) := by
      have hcont : ContinuousOn (fun z : H ↦ ‖proxOn (f i) K (β k) z - x‖ ^ 2) K := by
        have h1 : ContinuousOn (proxOn (f i) K (β k)) K :=
          ((hpc k i).lipschitzOnWith_one_proxOn (hbot i) (hdom i)).continuousOn
        exact ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).comp_continuousOn
          h1
      exact hcont.measurable_piecewise continuous_const.continuousOn hK.measurableSet
    exact Measurable.ite (measurable_snd (measurableSet_singleton i)) (hslice.comp measurable_fst)
      measurable_const
  have hg_comp :
      (fun ω ↦ g (stochasticOrbit f K β x₀ k ω, bernoulliCoord k ω)) =
        fun ω ↦ ‖stochasticOrbit f K β x₀ (k + 1) ω - x‖ ^ 2 := by
    ext ω
    have hmemK := stochasticOrbit_mem_K hx₀ hpc hbot hdom k ω
    simp [g, hmemK, bernoulliCoord_apply, stochasticOrbit_succ]
  have hint_comp :
      Integrable (fun ω ↦ g (stochasticOrbit f K β x₀ k ω, bernoulliCoord k ω))
        (bernoulliSeqMeasure N) := by
    rw [hg_comp]
    exact integrable_norm_sq_stochasticOrbit hx₀ hK hpc hbot htop hL hlip (k + 1) x
  have hcond :=
    TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      ((bernoulliFiltration N).le k)
      (measurable_stochasticOrbit hx₀ hK hpc hbot hdom k)
      (measurable_bernoulliCoord k)
      (indep_bernoulliCoord_bernoulliFiltration N k)
      hg_meas hint_comp
  rw [hg_comp, map_bernoulliCoord N k] at hcond
  filter_upwards [hcond] with ω hω
  rw [hω, ProbabilityTheory.integral_uniformFinMeasure N (Nat.succ_le_of_lt (NeZero.pos N))]
  have hxk_K : stochasticOrbit f K β x₀ k ω ∈ K :=
    stochasticOrbit_mem_K hx₀ hpc hbot hdom k ω
  have hg_val : ∀ n : Fin N,
      g (stochasticOrbit f K β x₀ k ω, n) =
        ‖proxOn (f n) K (β k) (stochasticOrbit f K β x₀ k ω) - x‖ ^ 2 := fun n ↦ by
    simp [g, hxk_K]
  simp_rw [hg_val]
  have hcomp_ineq : ∀ n : Fin N,
      ‖proxOn (f n) K (β k) (stochasticOrbit f K β x₀ k ω) - x‖ ^ 2 ≤
        ‖stochasticOrbit f K β x₀ k ω - x‖ ^ 2 -
          (2 * (β k : ℝ) / α) *
            ((f n (stochasticOrbit f K β x₀ k ω)).toReal - (f n x).toReal) +
          (4 * (β k : ℝ) ^ 2 * L ^ 2) / α := by
    intro n
    set z : H := stochasticOrbit f K β x₀ k ω
    set p : H := proxOn (f n) K (β k) z
    have hp_mem : p ∈ proxSetOn (f n) K (β k) z := (hpc k n).proxOn_mem_proxSetOn hxk_K
    have hp_K : p ∈ K := (hpc k n).proxOn_mem_K (hbot n) (hdom n) hxk_K
    have hdesc := three_point_prox_descent (hpc k n) (hbot n) (hdom n) hxk_K hp_mem hxK
      (htop n x hxK)
    have hstep_bd : ‖p - z‖ ≤ 2 * (β k : ℝ) * L := by
      refine norm_sub_le_of_mem_proxSetOn_lipschitzOn (hpc k n).beta_pos (hbot n) hxk_K
        (htop n z hxk_K) hp_mem hL ?_
      have h1 := hlip n z hxk_K p hp_K
      rw [norm_sub_rev] at h1
      exact (le_abs_self _).trans h1
    have hlip_diff : (f n z).toReal - (f n p).toReal ≤ 2 * (β k : ℝ) * L ^ 2 := by
      have h1 := (le_abs_self _).trans (hlip n z hxk_K p hp_K)
      rw [norm_sub_rev] at h1
      have h2 := mul_le_mul_of_nonneg_left hstep_bd hL
      linarith
    have hmul : (2 * (β k : ℝ) / α) * ((f n p).toReal - (f n x).toReal) ≤
        ‖z - x‖ ^ 2 - ‖p - x‖ ^ 2 := by
      have hpos : 0 < 2 * (β k : ℝ) / α := by positivity
      have hm := mul_le_mul_of_nonneg_left hdesc hpos.le
      have hcancel :
          (2 * (β k : ℝ) / α) * (α / (2 * (β k : ℝ)) * (‖z - x‖ ^ 2 - ‖p - x‖ ^ 2)) =
            ‖z - x‖ ^ 2 - ‖p - x‖ ^ 2 := by
        field_simp [hα.ne', hβk.ne']
      linarith
    have hsub_id :
        (f n p).toReal - (f n x).toReal =
          ((f n z).toReal - (f n x).toReal) - ((f n z).toReal - (f n p).toReal) := by ring
    have hmul2 :
        -(2 * (β k : ℝ) / α) * ((f n p).toReal - (f n x).toReal) ≤
          -(2 * (β k : ℝ) / α) * ((f n z).toReal - (f n x).toReal) +
            (4 * (β k : ℝ) ^ 2 * L ^ 2) / α := by
      have hpos : 0 ≤ 2 * (β k : ℝ) / α := by positivity
      have hlin := mul_le_mul_of_nonneg_left hlip_diff hpos
      have hmul_id : (2 * (β k : ℝ) / α) * (2 * (β k : ℝ) * L ^ 2) =
          (4 * (β k : ℝ) ^ 2 * L ^ 2) / α := by
        field_simp [hα.ne']; ring
      linarith
    linarith
  have hsum_le :
      ∑ n : Fin N, ‖proxOn (f n) K (β k) (stochasticOrbit f K β x₀ k ω) - x‖ ^ 2 ≤
        (N : ℝ) * (‖stochasticOrbit f K β x₀ k ω - x‖ ^ 2 + (4 * (β k : ℝ) ^ 2 * L ^ 2) / α) -
          (2 * (β k : ℝ) / α) *
            (realSumObj f (stochasticOrbit f K β x₀ k ω) - realSumObj f x) := by
    have h1 := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hcomp_ineq n
    have hsum_const :
        ∑ _ : Fin N,
            (‖stochasticOrbit f K β x₀ k ω - x‖ ^ 2 + (4 * (β k : ℝ) ^ 2 * L ^ 2) / α) =
          (N : ℝ) *
            (‖stochasticOrbit f K β x₀ k ω - x‖ ^ 2 + (4 * (β k : ℝ) ^ 2 * L ^ 2) / α) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_f :
        ∑ n : Fin N,
            (2 * (β k : ℝ) / α) *
              ((f n (stochasticOrbit f K β x₀ k ω)).toReal - (f n x).toReal) =
          (2 * (β k : ℝ) / α) *
            (realSumObj f (stochasticOrbit f K β x₀ k ω) - realSumObj f x) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, realSumObj_apply, realSumObj_apply]
    have hrhs_split :
        ∑ n : Fin N,
            (‖stochasticOrbit f K β x₀ k ω - x‖ ^ 2 -
              (2 * (β k : ℝ) / α) *
                ((f n (stochasticOrbit f K β x₀ k ω)).toReal - (f n x).toReal) +
              (4 * (β k : ℝ) ^ 2 * L ^ 2) / α) =
          (∑ _ : Fin N,
            (‖stochasticOrbit f K β x₀ k ω - x‖ ^ 2 + (4 * (β k : ℝ) ^ 2 * L ^ 2) / α)) -
          (∑ n : Fin N,
            (2 * (β k : ℝ) / α) *
              ((f n (stochasticOrbit f K β x₀ k ω)).toReal - (f n x).toReal)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hrhs_split, hsum_const, hsum_f] at h1
    exact h1
  have havg := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
  have hcancel_rhs :
      (N : ℝ)⁻¹ *
          ((N : ℝ) * (‖stochasticOrbit f K β x₀ k ω - x‖ ^ 2 + (4 * (β k : ℝ) ^ 2 * L ^ 2) / α) -
            (2 * (β k : ℝ) / α) *
              (realSumObj f (stochasticOrbit f K β x₀ k ω) - realSumObj f x)) =
        ‖stochasticOrbit f K β x₀ k ω - x‖ ^ 2 -
          (2 * (β k : ℝ) / (α * (N : ℝ))) *
            (realSumObj f (stochasticOrbit f K β x₀ k ω) - realSumObj f x) +
          (4 * (β k : ℝ) ^ 2 * L ^ 2) / α := by
    field_simp [hN_pos.ne', hα.ne']
    ring
  linarith

/-- **Theorem 3.2**: supermartingale convergence theorem for
nonnegative adapted sequences `(Y_k)`, `(Z_k)`, `(W_k)` with `Y_k ∈ L^1(μ)`,
`𝔼[Y_{k+1} | ℱ_k] ≤ Y_k - Z_k + W_k`, and `∑ W_k < ∞` a.e. -/
theorem supermartingale_convergence_thm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    {Y Z W : ℕ → Ω → ℝ}
    (hY_adp : StronglyAdapted ℱ Y) (hZ_adp : StronglyAdapted ℱ Z) (hW_adp : StronglyAdapted ℱ W)
    (hY_int : ∀ k, Integrable (Y k) μ)
    (hY0 : ∀ k, 0 ≤ᵐ[μ] Y k) (hZ0 : ∀ k, 0 ≤ᵐ[μ] Z k) (hW0 : ∀ k, 0 ≤ᵐ[μ] W k)
    (hrec : ∀ k, μ[Y (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ Y k ω - Z k ω + W k ω)
    (hW_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ W k ω)) :
    (∀ᵐ ω ∂μ, Summable (fun k ↦ Z k ω)) ∧
      ∀ᵐ ω ∂μ, ∃ y ≥ 0, Tendsto (fun k ↦ Y k ω) atTop (𝓝 y) := by
  have hasm : IsAlmostSupermartingale Y 0 Z W ℱ μ := by
    refine isAlmostSupermartingale_iff.mpr ⟨hY_adp, stronglyAdapted_const ℱ 0, hZ_adp, hW_adp,
      hY_int, hY0, fun _ ↦ ae_of_all _ (fun _ ↦ le_rfl), hZ0, hW0, fun k ↦ ?_⟩
    simpa only [Pi.zero_apply, add_zero, one_mul] using hrec k
  exact hasm.ae_summable_and_exists_tendsto (ae_of_all _ fun _ ↦ summable_zero) hW_sum

/-- **Theorem 3.3**: on a proper real inner product space (such as `ℝⁿ = EuclideanSpace ℝ (Fin d)`),
under closed `K`, `IsProxConvexAtOn α (β k) (f i) K K` (`0 < α`, `0 < β k`), common Lipschitz
constant `L ≥ 0` on `K`, Robbins–Monro step sizes `∑ β_k = ∞` and `∑ β_k ^ 2 < ∞`, and
nonemptiness of `argmin_K f`, the stochastic iterates `stochasticOrbit f K β x₀ k` converge
almost surely under `bernoulliSeqMeasure N` to a (samplewise) global minimizer of `realSumObj f`
on `K`. -/
theorem stochasticOrbit_ae_tendsto_isMinOn {N : ℕ} [NeZero N] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {f : Fin N → H → EReal} {K : Set H} {β : ℕ → ℝ≥0} {x₀ : H} {α L : ℝ}
    (hx₀ : x₀ ∈ K) (hK : IsClosed K)
    (hpc : ∀ k : ℕ, ∀ i : Fin N, IsProxConvexAtOn α (β k) (f i) K K)
    (hbot : ∀ i y, f i y ≠ ⊥) (htop : ∀ i, ∀ y ∈ K, f i y ≠ ⊤)
    (hL : 0 ≤ L)
    (hlip : ∀ i : Fin N, ∀ u ∈ K, ∀ v ∈ K, |(f i u).toReal - (f i v).toReal| ≤ L * ‖u - v‖)
    (hβ_nsum : ¬ Summable (fun k ↦ (β k : ℝ)))
    (hβ_sq : Summable (fun k ↦ (β k : ℝ) ^ 2))
    (hmin : ∃ x_star ∈ K, IsMinOn (realSumObj f) K x_star) :
    ∀ᵐ ω ∂bernoulliSeqMeasure N,
      ∃ x_star ∈ K, IsMinOn (realSumObj f) K x_star ∧
        Tendsto (fun k ↦ stochasticOrbit f K β x₀ k ω) atTop (𝓝 x_star) := by
  classical
  have hdom : ∀ i, ∃ y₀ ∈ K, f i y₀ ≠ ⊤ := fun i ↦ ⟨x₀, hx₀, htop i x₀ hx₀⟩
  have hα : 0 < α := (hpc 0 ⟨0, NeZero.pos N⟩).alpha_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let argMinSet : Set H := {y ∈ K | IsMinOn (realSumObj f) K y}
  obtain ⟨w0, hw0K, hw0_min⟩ := hmin
  have harg_ne : argMinSet.Nonempty := ⟨w0, hw0K, hw0_min⟩
  obtain ⟨D_set, hD_sub, hD_count, hD_dense⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace argMinSet).exists_countable_dense_subset
  have hD_ne : D_set.Nonempty := by
    by_contra hD_empty
    rw [Set.not_nonempty_iff_eq_empty] at hD_empty
    rw [hD_empty, closure_empty, Set.subset_empty_iff] at hD_dense
    exact harg_ne.ne_empty hD_dense
  have hD_enc : Countable D_set := hD_count.to_subtype
  have hf_cont : ContinuousOn (realSumObj f) K := continuousOn_realSumObj_of_lipschitz hlip
  have hanchor : ∀ w : D_set,
      (∀ᵐ ω ∂bernoulliSeqMeasure N,
        Summable (fun k ↦ (β k : ℝ) * (realSumObj f (stochasticOrbit f K β x₀ k ω) -
          realSumObj f w.1))) ∧
      (∀ᵐ ω ∂bernoulliSeqMeasure N,
        ∃ v ≥ 0, Tendsto (fun k ↦ ‖stochasticOrbit f K β x₀ k ω - w.1‖ ^ 2) atTop (𝓝 v)) := by
    intro w
    have hw_mem : w.1 ∈ argMinSet := hD_sub w.2
    have hwK : w.1 ∈ K := hw_mem.1
    have hw_min : IsMinOn (realSumObj f) K w.1 := hw_mem.2
    let Y : ℕ → (ℕ → Fin N) → ℝ := fun k ω ↦ ‖stochasticOrbit f K β x₀ k ω - w.1‖ ^ 2
    let Z : ℕ → (ℕ → Fin N) → ℝ := fun k ω ↦
      (2 * (β k : ℝ) / (α * (N : ℝ))) *
        (realSumObj f (stochasticOrbit f K β x₀ k ω) - realSumObj f w.1)
    let W : ℕ → (ℕ → Fin N) → ℝ := fun k _ ↦ (4 * (β k : ℝ) ^ 2 * L ^ 2) / α
    have hY_adp : StronglyAdapted (bernoulliFiltration N) Y := fun k ↦
      ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).measurable.comp
        (measurable_stochasticOrbit hx₀ hK hpc hbot hdom k) |>.stronglyMeasurable
    have hZ_adp : StronglyAdapted (bernoulliFiltration N) Z := fun k ↦ by
      let gZ : H → ℝ := K.piecewise
        (fun z ↦ (2 * (β k : ℝ) / (α * (N : ℝ))) * (realSumObj f z - realSumObj f w.1))
        (fun _ ↦ 0)
      have hgZ_meas : Measurable gZ :=
        (continuousOn_const.mul (hf_cont.sub continuousOn_const)).measurable_piecewise
          continuous_const.continuousOn hK.measurableSet
      have hZ_eq : Z k = fun ω ↦ gZ (stochasticOrbit f K β x₀ k ω) := by
        ext ω
        have hmemK := stochasticOrbit_mem_K hx₀ hpc hbot hdom k ω
        simp only [gZ, Z, piecewise_eq_of_mem _ _ _ hmemK]
      rw [hZ_eq]
      exact (hgZ_meas.comp (measurable_stochasticOrbit hx₀ hK hpc hbot hdom k)).stronglyMeasurable
    have hW_adp : StronglyAdapted (bernoulliFiltration N) W := fun _ ↦ stronglyMeasurable_const
    have hY_int : ∀ k, Integrable (Y k) (bernoulliSeqMeasure N) := fun k ↦
      integrable_norm_sq_stochasticOrbit hx₀ hK hpc hbot htop hL hlip k w.1
    have hY0 : ∀ k, 0 ≤ᵐ[bernoulliSeqMeasure N] Y k := fun _ ↦
      ae_of_all _ fun _ ↦ sq_nonneg _
    have hZ0 : ∀ k, 0 ≤ᵐ[bernoulliSeqMeasure N] Z k := fun k ↦ ae_of_all _ fun ω ↦ by
      have hmemK := stochasticOrbit_mem_K hx₀ hpc hbot hdom k ω
      have hgap : 0 ≤ realSumObj f (stochasticOrbit f K β x₀ k ω) - realSumObj f w.1 :=
        sub_nonneg.mpr (isMinOn_iff.mp hw_min _ hmemK)
      have hcoef : 0 ≤ 2 * (β k : ℝ) / (α * (N : ℝ)) := by positivity
      exact mul_nonneg hcoef hgap
    have hW0 : ∀ k, 0 ≤ᵐ[bernoulliSeqMeasure N] W k := fun _ ↦ ae_of_all _ fun _ ↦ by positivity
    have hrec : ∀ k,
        (bernoulliSeqMeasure N)[Y (k + 1) | bernoulliFiltration N k] ≤ᵐ[bernoulliSeqMeasure N]
          fun ω ↦ Y k ω - Z k ω + W k ω := fun k ↦
      stochasticOrbit_condExp_descent hx₀ hK hpc hbot htop hL hlip k hwK
    have hW_sum : ∀ᵐ ω ∂bernoulliSeqMeasure N, Summable (fun k ↦ W k ω) :=
      ae_of_all _ fun _ ↦ ((hβ_sq.mul_left _).mul_right _).div_const _
    obtain ⟨hZ_sum, hY_conv⟩ := supermartingale_convergence_thm (bernoulliFiltration N)
      hY_adp hZ_adp hW_adp hY_int hY0 hZ0 hW0 hrec hW_sum
    refine ⟨?_, hY_conv⟩
    filter_upwards [hZ_sum] with ω hω
    have heq : (fun k ↦ (β k : ℝ) * (realSumObj f (stochasticOrbit f K β x₀ k ω) -
        realSumObj f w.1)) = fun k ↦ (α * (N : ℝ) / 2) * Z k ω := by
      ext k
      dsimp only [Z]
      field_simp [hα.ne', hN_pos.ne']
    rw [heq]
    exact hω.mul_left _
  have hae_all : ∀ᵐ ω ∂bernoulliSeqMeasure N, ∀ w : D_set,
      Summable (fun k ↦ (β k : ℝ) * (realSumObj f (stochasticOrbit f K β x₀ k ω) -
        realSumObj f w.1)) ∧
      ∃ v ≥ 0, Tendsto (fun k ↦ ‖stochasticOrbit f K β x₀ k ω - w.1‖ ^ 2) atTop (𝓝 v) := by
    rw [ae_all_iff]
    exact fun w ↦ eventually_and.mpr ⟨(hanchor w).1, (hanchor w).2⟩
  filter_upwards [hae_all] with ω hω
  obtain ⟨w_base, hw_base_mem⟩ := hD_ne
  let w0' : D_set := ⟨w_base, hw_base_mem⟩
  have hw0'_mem : w0'.1 ∈ argMinSet := hD_sub w0'.2
  have hmemK : ∀ k, stochasticOrbit f K β x₀ k ω ∈ K := fun k ↦
    stochasticOrbit_mem_K hx₀ hpc hbot hdom k ω
  obtain ⟨hgap_sum, v0, _, hv0⟩ := hω w0'
  obtain ⟨φ, hφ_strict, hφ_gap⟩ := exists_subseq_gap_tendsto_zero (fun k ↦ (β k).coe_nonneg)
    (fun k ↦ sub_nonneg.mpr (isMinOn_iff.mp hw0'_mem.2 _ (hmemK k))) hβ_nsum hgap_sum
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ k : ℕ, dist (stochasticOrbit f K β x₀ k ω) w0'.1 ≤ R := by
    obtain ⟨C, hC⟩ := hv0.bddAbove_range
    refine ⟨Real.sqrt (max C 0), fun k ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : ‖stochasticOrbit f K β x₀ k ω - w0'.1‖ ^ 2 ≤ max C 0 :=
      (hC (Set.mem_range_self k)).trans (le_max_left C 0)
    exact Real.le_sqrt_of_sq_le hle
  have hbdd : Bornology.IsBounded (Metric.closedBall w0'.1 R) := isBounded_closedBall
  obtain ⟨x_star, _, ψ, hψ_strict, hψ_lim⟩ :=
    tendsto_subseq_of_bounded hbdd fun m ↦ mem_closedBall.mpr (hR (φ m))
  have hx_starK : x_star ∈ K :=
    hK.mem_of_tendsto hψ_lim (Eventually.of_forall fun j ↦ hmemK (φ (ψ j)))
  have hval_lim1 : Tendsto (fun j ↦ realSumObj f (stochasticOrbit f K β x₀ (φ (ψ j)) ω)) atTop
      (𝓝 (realSumObj f x_star)) :=
    (hf_cont x_star hx_starK).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hψ_lim, Eventually.of_forall fun j ↦ hmemK (φ (ψ j))⟩)
  have hval_lim2 : Tendsto (fun j ↦ realSumObj f (stochasticOrbit f K β x₀ (φ (ψ j)) ω)) atTop
      (𝓝 (realSumObj f w0'.1)) := by
    have h1 : Tendsto (fun m ↦ realSumObj f (stochasticOrbit f K β x₀ (φ m) ω)) atTop
        (𝓝 (realSumObj f w0'.1)) := by
      simpa only [sub_add_cancel, zero_add] using hφ_gap.add_const (realSumObj f w0'.1)
    exact h1.comp hψ_strict.tendsto_atTop
  have hval_eq : realSumObj f x_star = realSumObj f w0'.1 :=
    tendsto_nhds_unique hval_lim1 hval_lim2
  have hx_star_min : IsMinOn (realSumObj f) K x_star := by
    rw [isMinOn_iff]
    intro y hyK
    rw [hval_eq]
    exact isMinOn_iff.mp hw0'_mem.2 y hyK
  have hconv : Tendsto (fun k ↦ stochasticOrbit f K β x₀ k ω) atTop (𝓝 x_star) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    have hx_star_clos : x_star ∈ closure D_set := hD_dense ⟨hx_starK, hx_star_min⟩
    obtain ⟨w_i, hw_i_mem, hw_i_ball⟩ :=
      Metric.mem_closure_iff.mp hx_star_clos (ε / 3) (by positivity)
    obtain ⟨_, v_i, hv_i0, hv_i_lim⟩ := hω ⟨w_i, hw_i_mem⟩
    have hnorm_lim :
        Tendsto (fun k ↦ ‖stochasticOrbit f K β x₀ k ω - w_i‖) atTop (𝓝 (Real.sqrt v_i)) := by
      have hsq := hv_i_lim.sqrt
      exact hsq.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    have hnorm_subseq :
        Tendsto (fun j ↦ ‖stochasticOrbit f K β x₀ (φ (ψ j)) ω - w_i‖) atTop
          (𝓝 ‖x_star - w_i‖) :=
      (hψ_lim.sub tendsto_const_nhds).norm
    have hlim_eq : Real.sqrt v_i = ‖x_star - w_i‖ :=
      tendsto_nhds_unique (hnorm_lim.comp (hφ_strict.comp hψ_strict).tendsto_atTop) hnorm_subseq
    rw [hlim_eq] at hnorm_lim
    have hev := Metric.tendsto_nhds.mp hnorm_lim (ε / 3) (by positivity)
    filter_upwards [hev] with k hk
    rw [Real.dist_eq] at hk ⊢
    have hk_bound : ‖stochasticOrbit f K β x₀ k ω - w_i‖ < ‖x_star - w_i‖ + ε / 3 := by
      linarith [(abs_lt.mp hk).2]
    have hw_dist : ‖x_star - w_i‖ < ε / 3 := by rwa [dist_eq_norm] at hw_i_ball
    have htri : ‖stochasticOrbit f K β x₀ k ω - x_star‖ ≤
        ‖stochasticOrbit f K β x₀ k ω - w_i‖ + ‖w_i - x_star‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev w_i x_star] at htri
    rw [sub_zero, abs_of_nonneg (norm_nonneg _)]
    linarith
  exact ⟨x_star, hx_starK, hx_star_min, hconv⟩

end StochasticConvergence

end Papers.arxiv_2601_06970
