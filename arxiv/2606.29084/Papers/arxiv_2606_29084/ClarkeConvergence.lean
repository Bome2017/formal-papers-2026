module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Saman Babaie-Kafaki, Zohre
   Aminifard, "An Approximate Conjugate Subgradient Algorithm with Matrix Parameter for
   Derivative-Free Nonsmooth Optimization Problems", arXiv:2606.29084,
   https://arxiv.org/abs/2606.29084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29084.DiscreteGradient
public import Papers.arxiv_2606_29084.MatrixDirection

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Discrete-Gradient Clarke-Stationarity Convergence and Intended-Domain Sharpness

Formalization under standard Lean axioms of the outer discrete-gradient Clarke-stationarity
algorithm (`DG-Clarke`), its practical finite stopping test and Goldstein model-covering bounds,
asymptotic Clarke stationarity of accumulation points under finite-sample Goldstein consistency as
well as directly under parameterized discrete-gradient consistency, bounded-error
approximate Clarke stationarity, and an intended-domain discrete-gradient positive-collinearity
counterexample from Morteza Kimiaei, Saman Babaie-Kafaki, and Zohre Aminifard, *"An Approximate
Conjugate Subgradient Algorithm with Matrix Parameter for Derivative-Free Nonsmooth Optimization
Problems"*, `arXiv:2606.29084v1`.

## Main declarations

- **Outer discrete-gradient stationarity bridge & practical stopping**:
  `isModelGoldsteinStationary_iff_norm_minNormElem_le`,
  `dgClarke_norm_minNormElem_covering_le`,
  `dgClarke_tendsto_covering_minNorm_zero`,
  `exists_dgClarke_practical_stop`, `dgClarkeStopIndex`, `dgClarkeStopIndex_spec`,
  `dgClarkeStopIndex_le`, `not_dgClarke_stop_of_lt_dgClarkeStopIndex`,
  `dgClarkePracticalReturn`, `dgClarkePracticalReturn_spec`.
- **Asymptotic Clarke stationarity & bounded-error approximate stationarity**:
  `mapClusterPt_shift_succ_iff`,
  `dgClarke_tendsto_infDist_goldsteinSubdiff_zero`,
  `isClarkeStationary_of_mapClusterPt_dgClarke`,
  `isClarkeStationary_of_mapClusterPt_dgClarke_unshifted`,
  `dgClarke_exists_mapClusterPt_of_levelSet`,
  `dgClarke_convergence`,
  `isClarkeStationary_of_mapClusterPt_dgClarke_isClarkeDGConsistent`,
  `dgClarke_convergence_of_isClarkeDGConsistent`,
  `isEpsClarkeStationary_of_mapClusterPt_bounded_error`,
  `isEpsClarkeStationary_of_mapClusterPt_dgClarke_unshifted_bounded_error`.
- **Intended-domain counterexample, sharpness, & joint non-vacuity**:
  `exists_matCSG_pos_collinear_zero_on_smoothHypotFun`,
  `exists_dgClarke_bounded_error_not_clarkeStationary`,
  `exists_dgClarke_convergence_witness_on_smoothHypotFun`.

## Source correspondence

Anchored to `MatrixCG.tex` (`arXiv:2606.29084v1`):

- Section 6 (`\label{sec:clarke_stationarity}`, lines 2533–2598, Algorithm 3 `\label{alg:clarke}`):
  `isModelGoldsteinStationary_iff_norm_minNormElem_le`, `dgClarke_norm_minNormElem_covering_le`,
  `dgClarke_tendsto_covering_minNorm_zero`, `exists_dgClarke_practical_stop`, `dgClarkeStopIndex`,
  and `dgClarkePracticalReturn`.
- Section 6 (`\label{eq:dg_consistency_outer}`, Theorem 4 `\label{thm:clarke_convergence}`,
  lines 2599–2724): `mapClusterPt_shift_succ_iff`, `isClarkeStationary_of_mapClusterPt_dgClarke`,
  `dgClarke_convergence`, `dgClarke_convergence_of_isClarkeDGConsistent`, and
  `exists_dgClarke_convergence_witness_on_smoothHypotFun`.
- Section 2.5 (lines 1227–1230, uniform model-error bound $\bar\delta_k \le \bar\delta$):
  `isEpsClarkeStationary_of_mapClusterPt_bounded_error` and
  `exists_dgClarke_bounded_error_not_clarkeStationary`.
- Section 3 (`\label{thm.angle-enforce}`, `\label{dkCSG}`, `\label{e.dcorr}`–`\label{e.angle}`):
  `exists_matCSG_pos_collinear_zero_on_smoothHypotFun`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2606_29084

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

/-! ### Private Topological, Variational, and Finite-Sample Helpers -/

private lemma map_add_one_atTop :
    Filter.map (fun ν : ℕ ↦ ν + 1) Filter.atTop = Filter.atTop := by
  ext s
  simp only [Filter.mem_map, Filter.mem_atTop_sets, Set.mem_preimage]
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨N + 1, fun m hm ↦ ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M, fun ν hν ↦ hM (ν + 1) (by omega)⟩⟩
  have hsub : N ≤ m - 1 := by omega
  have heq : m - 1 + 1 = m := by omega
  exact heq ▸ hN (m - 1) hsub

private lemma exists_strictMono_tendsto_of_mapClusterPt {n : ℕ} {u : ℕ → Euc n} {xStar : Euc n}
    (hcl : MapClusterPt xStar Filter.atTop u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (fun j ↦ u (φ j)) Filter.atTop (nhds xStar) := by
  have hfreq : ∀ k : ℕ, ∀ N : ℕ, ∃ m ≥ N, dist (u m) xStar < (k + 1 : ℝ)⁻¹ := fun k ↦ by
    have hball : Metric.ball xStar ((k + 1 : ℝ)⁻¹) ∈ nhds xStar :=
      Metric.ball_mem_nhds xStar (by positivity)
    exact Filter.frequently_atTop.1 (mapClusterPt_iff_frequently.1 hcl _ hball)
  let φ : ℕ → ℕ := Nat.rec (hfreq 0 0).choose fun k prev ↦ (hfreq (k + 1) (prev + 1)).choose
  have hφ_lt : ∀ k, φ k < φ (k + 1) := fun k ↦
    Nat.lt_of_succ_le (hfreq (k + 1) (φ k + 1)).choose_spec.1
  have hφ_dist : ∀ k, dist (u (φ k)) xStar < (k + 1 : ℝ)⁻¹ := by
    intro k
    cases k with
    | zero => exact (hfreq 0 0).choose_spec.2
    | succ m => exact (hfreq (m + 1) (φ m + 1)).choose_spec.2
  refine ⟨φ, strictMono_nat_of_lt_succ hφ_lt, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hφ_dist k).le)
    (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma mapClusterPt_of_strictMono_tendsto {n : ℕ} {u : ℕ → Euc n} {φ : ℕ → ℕ}
    {xStar : Euc n} (hφ : StrictMono φ)
    (hlim : Filter.Tendsto (fun j ↦ u (φ j)) Filter.atTop (nhds xStar)) :
    MapClusterPt xStar Filter.atTop u := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  rw [Filter.frequently_atTop]
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 (hlim.eventually hs)
  exact fun N ↦ ⟨φ (max J N), (le_max_right J N).trans (hφ.id_le _), hJ _ (le_max_left J N)⟩

private lemma exists_mem_of_subset_add_closedBall {n : ℕ} {A B : Set (Euc n)} {δ r : ℝ}
    (hsub : A ⊆ B + Metric.closedBall 0 r) (hA : ∃ v ∈ A, ‖v‖ ≤ δ) :
    ∃ w ∈ B, ‖w‖ ≤ δ + r := by
  rcases hA with ⟨v, hvA, hv_norm⟩
  rcases hsub hvA with ⟨w, hwB, e, he, hwe⟩
  rw [Metric.mem_closedBall, dist_zero_right] at he
  exact ⟨w, hwB, (eq_sub_of_add_eq hwe).symm ▸ (norm_sub_le v e).trans (add_le_add hv_norm he)⟩

private lemma mem_clarkeGradSet_of_tendsto_goldsteinSubdiff {n : ℕ} {f : Euc n → ℝ}
    (hf : LocallyLipschitz f) {u w : ℕ → Euc n} {ε : ℕ → ℝ} {xStar wStar : Euc n}
    (hu : Filter.Tendsto u Filter.atTop (nhds xStar))
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hw_mem : ∀ k, w k ∈ NonsmoothOptimization.goldsteinSubdiff f (ε k) (u k))
    (hw_lim : Filter.Tendsto w Filter.atTop (nhds wStar)) :
    wStar ∈ NonsmoothOptimization.clarkeGradSet f xStar := by
  by_contra hw_notMem
  obtain ⟨Λ, α, hlt, hgt⟩ := geometric_hahn_banach_closed_point
    (NonsmoothOptimization.convex_clarkeGradSet f xStar)
    (NonsmoothOptimization.isClosed_clarkeGradSet f xStar) hw_notMem
  set β : ℝ := (α + Λ wStar) / 2
  have hαβ : α < β := by dsimp [β]; linarith
  have hβw : β < Λ wStar := by dsimp [β]; linarith
  have hρ_exists : ∃ ρ > 0, ∀ y ∈ Metric.ball xStar ρ,
      ∀ g ∈ NonsmoothOptimization.clarkeGradSet f y, Λ g ≤ β := by
    by_contra hno
    push Not at hno
    choose y hy_b g hg_mem hg_gt using fun k : ℕ ↦ hno ((k + 1 : ℝ)⁻¹) (by positivity)
    have hy_lim : Filter.Tendsto y Filter.atTop (nhds xStar) :=
      tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (Metric.mem_ball.1 (hy_b k)).le)
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hy_bdd : Bornology.IsBounded (Set.range y) :=
      (Metric.isBounded_ball (x := xStar) (r := 1)).subset <| by
        rintro _ ⟨k, rfl⟩
        exact Metric.ball_subset_ball (inv_le_one_of_one_le₀ (by linarith)) (hy_b k)
    obtain ⟨M, -, hM⟩ := exists_norm_le_on_isBounded_clarkeGradSet hf hy_bdd
    obtain ⟨g₀, -, ψ, hψ, hg_lim⟩ :=
      (isCompact_closedBall (0 : Euc n) M).tendsto_subseq fun k ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hM (y k) ⟨k, rfl⟩ (g k) (hg_mem k)
    have hg₀_mem : g₀ ∈ NonsmoothOptimization.clarkeGradSet f xStar :=
      mem_clarkeGradSet_of_tendsto hf (hy_lim.comp hψ.tendsto_atTop) (fun k ↦ hg_mem (ψ k)) hg_lim
    have hle : β ≤ Λ g₀ :=
      ge_of_tendsto ((Λ.continuous.tendsto g₀).comp hg_lim) (.of_forall fun k ↦ (hg_gt (ψ k)).le)
    linarith [hlt g₀ hg₀_mem]
  obtain ⟨ρ, hρ, hball_le⟩ := hρ_exists
  have hev : ∀ᶠ k in Filter.atTop, Λ (w k) ≤ β := by
    filter_upwards [hu.eventually (Metric.ball_mem_nhds xStar (half_pos hρ)),
      hε.eventually (Iio_mem_nhds (half_pos hρ))] with k huk hεk
    have hsub : NonsmoothOptimization.goldsteinSubdiff f (ε k) (u k) ⊆ {z | Λ z ≤ β} := by
      rw [NonsmoothOptimization.goldsteinSubdiff_def]
      refine closure_minimal (convexHull_min ?_ ((convex_Iic β).linear_preimage Λ.toLinearMap))
        (isClosed_Iic.preimage Λ.continuous)
      rintro g hg
      rcases NonsmoothOptimization.mem_clarkeGradBall_iff.1 hg with ⟨y, hy, hgy⟩
      have hy_ball : y ∈ Metric.ball xStar ρ := Metric.mem_ball.2 <|
        (dist_triangle y (u k) xStar).trans_lt
          ((add_lt_add_of_le_of_lt (Metric.mem_closedBall.1 hy) huk).trans
            ((add_lt_add_left hεk _).trans_eq (add_halves ρ)))
      exact hball_le y hy_ball g hgy
    exact hsub (hw_mem k)
  have hlim_le : Λ wStar ≤ β := le_of_tendsto ((Λ.continuous.tendsto wStar).comp hw_lim) hev
  linarith

private lemma minNormElem_singleton {n : ℕ} (g : Euc n) :
    minNormElem {g} (Finset.singleton_nonempty g) = g := by
  have hmem := minNormElem_mem {g} (Finset.singleton_nonempty g)
  rwa [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hmem

private lemma clarkeGradSet_smoothHypotFun_eq (w : Euc 2) :
    NonsmoothOptimization.clarkeGradSet smoothHypotFun w = {(smoothHypotFun w)⁻¹ • w} := by
  have h1 : HasStrictFDerivAt (fun z : Euc 2 ↦ 1 + ‖z‖ ^ 2) (2 • innerSL ℝ w) w := by
    convert (hasStrictFDerivAt_const (1 : ℝ) w).add (hasStrictFDerivAt_norm_sq w) using 1
    simp
  have h2 := h1.sqrt (show (1 : ℝ) + ‖w‖ ^ 2 ≠ 0 by positivity)
  have heq : (1 / (2 * Real.sqrt (1 + ‖w‖ ^ 2))) • (2 • innerSL ℝ w) =
      InnerProductSpace.toDual ℝ (Euc 2) ((smoothHypotFun w)⁻¹ • w) := by
    ext u
    simp only [smul_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, smoothHypotFun_def]
    have hs : Real.sqrt (1 + ‖w‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp
  rw [heq,
    show (fun y : Euc 2 ↦ Real.sqrt (1 + ‖y‖ ^ 2)) = smoothHypotFun from
      (funext smoothHypotFun_def).symm] at h2
  exact h2.clarkeGradSet_eq_singleton

/-! ### Outer-Step Goldstein Stationarity Bridge and Practical Stopping (`DG-Clarke`) -/

section DGClarkeAlgorithm

/-- Equivalence between model Goldstein stationarity `IsModelGoldsteinStationary δ (V : Set _)` and
the minimal-norm threshold `‖minNormElem V hV‖ ≤ δ` for a nonempty finite sample `V`. -/
theorem isModelGoldsteinStationary_iff_norm_minNormElem_le {n : ℕ} {δ : ℝ}
    (V : Finset (Euc n)) (hV : V.Nonempty) :
    IsModelGoldsteinStationary δ (V : Set (Euc n)) ↔ ‖minNormElem V hV‖ ≤ δ :=
  isModelGoldsteinStationary_iff.trans (norm_minNormElem_le_iff_exists V hV).symm

/-- Outer-iteration minimal-norm covering bound for `DG-Clarke`: if the discrete-gradient sample
`V (ν + 1)` at `x (ν + 1)` has minimal-norm residual at most `δSeq ν` and satisfies the Goldstein
inclusion with error `δBar ν`, and if a finite model `G ν` covers the Goldstein subdifferential up
to `ηSeq ν`, then `‖minNormElem (G ν) hG‖ ≤ δSeq ν + δBar ν + ηSeq ν`. -/
theorem dgClarke_norm_minNormElem_covering_le {n : ℕ} {f : Euc n → ℝ}
    {x : ℕ → Euc n} {V G : ℕ → Finset (Euc n)} {δSeq εSeq δBar ηSeq : ℕ → ℝ} {ν : ℕ}
    (hV : (V (ν + 1)).Nonempty) (hG : (G ν).Nonempty)
    (hstat : ‖minNormElem (V (ν + 1)) hV‖ ≤ δSeq ν)
    (hcovV : convexHull ℝ (V (ν + 1) : Set (Euc n)) ⊆
      NonsmoothOptimization.goldsteinSubdiff f (εSeq ν) (x (ν + 1)) + Metric.closedBall 0 (δBar ν))
    (hcovG : NonsmoothOptimization.goldsteinSubdiff f (εSeq ν) (x (ν + 1)) ⊆
      convexHull ℝ (G ν : Set (Euc n)) + Metric.closedBall 0 (ηSeq ν)) :
    ‖minNormElem (G ν) hG‖ ≤ δSeq ν + δBar ν + ηSeq ν := by
  rw [← isModelGoldsteinStationary_iff_norm_minNormElem_le] at hstat ⊢
  exact isModelGoldsteinStationary_of_dg_covering hcovV hcovG hstat

/-- Asymptotic decay of minimal-norm residuals for finite Goldstein covering models along outer
`DG-Clarke` iterations when `δSeq`, `δBar`, and `ηSeq` tend to zero. -/
theorem dgClarke_tendsto_covering_minNorm_zero {n : ℕ} {f : Euc n → ℝ}
    {x : ℕ → Euc n} {V G : ℕ → Finset (Euc n)} {δSeq εSeq δBar ηSeq : ℕ → ℝ}
    (hV : ∀ ν, (V (ν + 1)).Nonempty) (hG : ∀ ν, (G ν).Nonempty)
    (hstat : ∀ ν, ‖minNormElem (V (ν + 1)) (hV ν)‖ ≤ δSeq ν)
    (hcovV : ∀ ν, convexHull ℝ (V (ν + 1) : Set (Euc n)) ⊆
      NonsmoothOptimization.goldsteinSubdiff f (εSeq ν) (x (ν + 1)) + Metric.closedBall 0 (δBar ν))
    (hcovG : ∀ ν, NonsmoothOptimization.goldsteinSubdiff f (εSeq ν) (x (ν + 1)) ⊆
      convexHull ℝ (G ν : Set (Euc n)) + Metric.closedBall 0 (ηSeq ν))
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hδBar : Filter.Tendsto δBar Filter.atTop (nhds 0))
    (hη : Filter.Tendsto ηSeq Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun ν ↦ ‖minNormElem (G ν) (hG ν)‖) Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun ν ↦ dgClarke_norm_minNormElem_covering_le (hV ν) (hG ν) (hstat ν) (hcovV ν) (hcovG ν))
    (by simpa using (hδ.add hδBar).add hη)

/-- Practical finite stopping existence for `DG-Clarke`: whenever `δSeq → 0` and `εSeq → 0`, for
every positive tolerance `η > 0` there exists an outer iteration `ν` with `δSeq ν ≤ η` and
`εSeq ν ≤ η`. -/
theorem exists_dgClarke_practical_stop {δSeq εSeq : ℕ → ℝ}
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ ν : ℕ, δSeq ν ≤ η ∧ εSeq ν ≤ η :=
  ((hδ.eventually (Iic_mem_nhds hη)).and (hε.eventually (Iic_mem_nhds hη))).exists

/-- First outer iteration index `ν` at which the practical `DG-Clarke` stopping condition
`δSeq ν ≤ η ∧ εSeq ν ≤ η` is satisfied. -/
noncomputable def dgClarkeStopIndex {δSeq εSeq : ℕ → ℝ}
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    {η : ℝ} (hη : 0 < η) : ℕ :=
  @Nat.find (fun ν ↦ δSeq ν ≤ η ∧ εSeq ν ≤ η) (Classical.decPred _)
    (exists_dgClarke_practical_stop hδ hε hη)

/-- Definitional unfolding of `dgClarkeStopIndex`. -/
theorem dgClarkeStopIndex_def {δSeq εSeq : ℕ → ℝ}
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    {η : ℝ} (hη : 0 < η) :
    dgClarkeStopIndex hδ hε hη =
      @Nat.find (fun ν ↦ δSeq ν ≤ η ∧ εSeq ν ≤ η) (Classical.decPred _)
        (exists_dgClarke_practical_stop hδ hε hη) := rfl

/-- At `dgClarkeStopIndex hδ hε hη`, both `δSeq` and `εSeq` are bounded by `η`. -/
theorem dgClarkeStopIndex_spec {δSeq εSeq : ℕ → ℝ}
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    {η : ℝ} (hη : 0 < η) :
    δSeq (dgClarkeStopIndex hδ hε hη) ≤ η ∧ εSeq (dgClarkeStopIndex hδ hε hη) ≤ η :=
  @Nat.find_spec (fun ν ↦ δSeq ν ≤ η ∧ εSeq ν ≤ η) (Classical.decPred _)
    (exists_dgClarke_practical_stop hδ hε hη)

/-- Minimality of `dgClarkeStopIndex`: any outer index `ν` satisfying `δSeq ν ≤ η ∧ εSeq ν ≤ η`
is at least `dgClarkeStopIndex hδ hε hη`. -/
theorem dgClarkeStopIndex_le {δSeq εSeq : ℕ → ℝ}
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    {η : ℝ} (hη : 0 < η) {ν : ℕ} (hstop : δSeq ν ≤ η ∧ εSeq ν ≤ η) :
    dgClarkeStopIndex hδ hε hη ≤ ν :=
  @Nat.find_min' (fun k ↦ δSeq k ≤ η ∧ εSeq k ≤ η) (Classical.decPred _)
    (exists_dgClarke_practical_stop hδ hε hη) ν hstop

/-- Before `dgClarkeStopIndex hδ hε hη`, the practical stopping condition has not yet occurred. -/
theorem not_dgClarke_stop_of_lt_dgClarkeStopIndex {δSeq εSeq : ℕ → ℝ}
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : k < dgClarkeStopIndex hδ hε hη) :
    ¬ (δSeq k ≤ η ∧ εSeq k ≤ η) :=
  @Nat.find_min (fun ν ↦ δSeq ν ≤ η ∧ εSeq ν ≤ η) (Classical.decPred _)
    (exists_dgClarke_practical_stop hδ hε hη) k hk

/-- Practical iterate `x (dgClarkeStopIndex hδ hε hη + 1)` returned by `DG-Clarke` when the finite
stopping test triggers at tolerance `η > 0`. -/
noncomputable def dgClarkePracticalReturn {n : ℕ} (x : ℕ → Euc n) {δSeq εSeq : ℕ → ℝ}
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    {η : ℝ} (hη : 0 < η) : Euc n :=
  x (dgClarkeStopIndex hδ hε hη + 1)

/-- Definitional unfolding of `dgClarkePracticalReturn`. -/
theorem dgClarkePracticalReturn_def {n : ℕ} (x : ℕ → Euc n) {δSeq εSeq : ℕ → ℝ}
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    {η : ℝ} (hη : 0 < η) :
    dgClarkePracticalReturn x hδ hε hη = x (dgClarkeStopIndex hδ hε hη + 1) := rfl

/-- Practical stopping guarantee at `dgClarkePracticalReturn`: the stopping tolerances hold, the
sampled minimal-norm stationarity residual at the returned point is at most `η`, and monotone outer
iterates remain in the initial sublevel set. -/
theorem dgClarkePracticalReturn_spec {n : ℕ} {f : Euc n → ℝ} {x : ℕ → Euc n}
    {V : ℕ → Finset (Euc n)} {δSeq εSeq : ℕ → ℝ}
    (hV : ∀ ν, (V (ν + 1)).Nonempty)
    (hstat : ∀ ν, ‖minNormElem (V (ν + 1)) (hV ν)‖ ≤ δSeq ν)
    (hmon : ∀ ν, f (x (ν + 1)) ≤ f (x ν))
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    {η : ℝ} (hη : 0 < η) :
    let νStop := dgClarkeStopIndex hδ hε hη
    δSeq νStop ≤ η ∧ εSeq νStop ≤ η ∧
      ‖minNormElem (V (νStop + 1)) (hV νStop)‖ ≤ η ∧
      f (dgClarkePracticalReturn x hδ hε hη) ≤ f (x 0) := by
  set νStop := dgClarkeStopIndex hδ hε hη
  obtain ⟨hδ_le, hε_le⟩ := dgClarkeStopIndex_spec hδ hε hη
  have hlev : ∀ k : ℕ, f (x k) ≤ f (x 0) := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ m ih => exact (hmon m).trans ih
  exact ⟨hδ_le, hε_le, (hstat νStop).trans hδ_le, hlev (νStop + 1)⟩

end DGClarkeAlgorithm

/-! ### Asymptotic Clarke Stationarity and Bounded-Error Approximate Stationarity -/

section ClarkeConvergenceTheorems

/-- Cluster points of the shifted sequence `ν ↦ x (ν + 1)` coincide with cluster points of the
unshifted sequence `x`. -/
theorem mapClusterPt_shift_succ_iff {n : ℕ} (x : ℕ → Euc n) (xStar : Euc n) :
    MapClusterPt xStar Filter.atTop (fun ν ↦ x (ν + 1)) ↔
      MapClusterPt xStar Filter.atTop x := by
  simp only [MapClusterPt, show (fun ν ↦ x (ν + 1)) = x ∘ (fun ν ↦ ν + 1) from rfl,
    ← Filter.map_map, map_add_one_atTop]

/-- Along idealized `DG-Clarke` outer iterations with vanishing stationarity thresholds `δSeq → 0`
and model errors `δBar → 0`, the distance from `0` to `goldsteinSubdiff f (εSeq ν) (x (ν + 1))`
converges to zero. -/
theorem dgClarke_tendsto_infDist_goldsteinSubdiff_zero {n : ℕ} {f : Euc n → ℝ}
    {x : ℕ → Euc n} {V : ℕ → Finset (Euc n)} {δSeq εSeq δBar : ℕ → ℝ}
    (hV : ∀ ν, (V (ν + 1)).Nonempty)
    (hcov : ∀ ν, convexHull ℝ (V (ν + 1) : Set (Euc n)) ⊆
      NonsmoothOptimization.goldsteinSubdiff f (εSeq ν) (x (ν + 1)) + Metric.closedBall 0 (δBar ν))
    (hstat : ∀ ν, ‖minNormElem (V (ν + 1)) (hV ν)‖ ≤ δSeq ν)
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hδBar : Filter.Tendsto δBar Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun ν ↦ Metric.infDist 0 (NonsmoothOptimization.goldsteinSubdiff f (εSeq ν) (x (ν + 1))))
      Filter.atTop (nhds 0) :=
  tendsto_infDist_goldsteinSubdiff_of_asymptotic_consistency hcov
    (fun ν ↦ (isModelGoldsteinStationary_iff_norm_minNormElem_le (V (ν + 1)) (hV ν)).2 (hstat ν))
    hδ hδBar

/-- Variational convergence core for `DG-Clarke`: every accumulation point `xStar` of the shifted
outer sequence `ν ↦ x (ν + 1)` under finite-sample Goldstein consistency with `δSeq → 0`,
`εSeq → 0`, and `δBar → 0` is a Clarke stationary point of `f`. -/
theorem isClarkeStationary_of_mapClusterPt_dgClarke {n : ℕ} {f : Euc n → ℝ}
    (hf : LocallyLipschitz f) {x : ℕ → Euc n} {V : ℕ → Finset (Euc n)}
    {δSeq εSeq δBar : ℕ → ℝ} {xStar : Euc n}
    (hV : ∀ ν, (V (ν + 1)).Nonempty)
    (hcov : ∀ ν, convexHull ℝ (V (ν + 1) : Set (Euc n)) ⊆
      NonsmoothOptimization.goldsteinSubdiff f (εSeq ν) (x (ν + 1)) + Metric.closedBall 0 (δBar ν))
    (hstat : ∀ ν, ‖minNormElem (V (ν + 1)) (hV ν)‖ ≤ δSeq ν)
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    (hδBar : Filter.Tendsto δBar Filter.atTop (nhds 0))
    (hcl : MapClusterPt xStar Filter.atTop (fun ν ↦ x (ν + 1))) :
    IsClarkeStationary f xStar := by
  obtain ⟨φ, hφ, hx_lim⟩ := exists_strictMono_tendsto_of_mapClusterPt hcl
  have hv_lim : Filter.Tendsto (fun j ↦ ‖minNormElem (V (φ j + 1)) (hV (φ j))‖)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hstat (φ j)) (hδ.comp hφ.tendsto_atTop)
  exact isClarkeStationary_of_tendsto_dg_model hf hx_lim (fun j ↦ hcov (φ j))
    (fun j ↦ minNormElem_mem (V (φ j + 1)) (hV (φ j))) hv_lim
    (hε.comp hφ.tendsto_atTop) (hδBar.comp hφ.tendsto_atTop)

/-- Unshifted cluster-point corollary for `DG-Clarke`: every accumulation point `xStar` of `x` is
a Clarke stationary point of `f`. -/
theorem isClarkeStationary_of_mapClusterPt_dgClarke_unshifted {n : ℕ} {f : Euc n → ℝ}
    (hf : LocallyLipschitz f) {x : ℕ → Euc n} {V : ℕ → Finset (Euc n)}
    {δSeq εSeq δBar : ℕ → ℝ} {xStar : Euc n}
    (hV : ∀ ν, (V (ν + 1)).Nonempty)
    (hcov : ∀ ν, convexHull ℝ (V (ν + 1) : Set (Euc n)) ⊆
      NonsmoothOptimization.goldsteinSubdiff f (εSeq ν) (x (ν + 1)) + Metric.closedBall 0 (δBar ν))
    (hstat : ∀ ν, ‖minNormElem (V (ν + 1)) (hV ν)‖ ≤ δSeq ν)
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    (hδBar : Filter.Tendsto δBar Filter.atTop (nhds 0))
    (hcl : MapClusterPt xStar Filter.atTop x) :
    IsClarkeStationary f xStar :=
  isClarkeStationary_of_mapClusterPt_dgClarke hf hV hcov hstat hδ hε hδBar
    ((mapClusterPt_shift_succ_iff x xStar).2 hcl)

/-- Existence of accumulation points in the initial sublevel set when `f` is locally Lipschitz,
`Bornology.IsBounded (initialLevelSet f (x 0))` holds, and `f (x ν) ≤ f (x 0)` for all `ν`. -/
theorem dgClarke_exists_mapClusterPt_of_levelSet {n : ℕ} {f : Euc n → ℝ}
    (hf : LocallyLipschitz f) {x : ℕ → Euc n}
    (hbd : Bornology.IsBounded (initialLevelSet f (x 0)))
    (hlev : ∀ ν, f (x ν) ≤ f (x 0)) :
    ∃ xStar, f xStar ≤ f (x 0) ∧
      MapClusterPt xStar Filter.atTop (fun ν ↦ x (ν + 1)) ∧
      MapClusterPt xStar Filter.atTop x := by
  obtain ⟨xStar, hxStar_mem, φ, hφ, hx_lim⟩ :=
    (isCompact_initialLevelSet_of_locallyLipschitz hf hbd).tendsto_subseq fun ν ↦
      mem_initialLevelSet_iff.2 (hlev (ν + 1))
  have hcl_shift : MapClusterPt xStar Filter.atTop (fun ν ↦ x (ν + 1)) :=
    mapClusterPt_of_strictMono_tendsto hφ hx_lim
  exact ⟨xStar, mem_initialLevelSet_iff.1 hxStar_mem, hcl_shift,
    (mapClusterPt_shift_succ_iff x xStar).1 hcl_shift⟩

/-- Asymptotic Clarke-stationarity convergence of the idealized `DG-Clarke` outer method under
local Lipschitz continuity, boundedness and invariance of the initial sublevel set, and the
finite-sample Goldstein consistency inclusion with vanishing tolerances `δSeq → 0`, `εSeq → 0`,
and `δBar → 0`: shifted accumulation points exist, and every accumulation point of either
`ν ↦ x (ν + 1)` or `x` is a Clarke stationary point of `f`. -/
theorem dgClarke_convergence {n : ℕ} {f : Euc n → ℝ} (hf : LocallyLipschitz f)
    {x : ℕ → Euc n} {V : ℕ → Finset (Euc n)} {δSeq εSeq δBar : ℕ → ℝ}
    (hbd : Bornology.IsBounded (initialLevelSet f (x 0))) (hlev : ∀ ν, f (x ν) ≤ f (x 0))
    (hV : ∀ ν, (V (ν + 1)).Nonempty)
    (hcov : ∀ ν, convexHull ℝ (V (ν + 1) : Set (Euc n)) ⊆
      NonsmoothOptimization.goldsteinSubdiff f (εSeq ν) (x (ν + 1)) + Metric.closedBall 0 (δBar ν))
    (hstat : ∀ ν, ‖minNormElem (V (ν + 1)) (hV ν)‖ ≤ δSeq ν)
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    (hδBar : Filter.Tendsto δBar Filter.atTop (nhds 0)) :
    (∃ xStar, MapClusterPt xStar Filter.atTop (fun ν ↦ x (ν + 1))) ∧
      (∀ xStar, MapClusterPt xStar Filter.atTop (fun ν ↦ x (ν + 1)) →
        IsClarkeStationary f xStar) ∧
      (∀ xStar, MapClusterPt xStar Filter.atTop x → IsClarkeStationary f xStar) := by
  obtain ⟨xStar, -, hcl_shift, -⟩ := dgClarke_exists_mapClusterPt_of_levelSet hf hbd hlev
  exact ⟨⟨xStar, hcl_shift⟩,
    fun z hz ↦ isClarkeStationary_of_mapClusterPt_dgClarke hf hV hcov hstat hδ hε hδBar hz,
    fun z hz ↦
      isClarkeStationary_of_mapClusterPt_dgClarke_unshifted hf hV hcov hstat hδ hε hδBar hz⟩

/-- Direct variational convergence at a cluster point `xStar` under the parameterized neighborhood
discrete-gradient consistency property `IsClarkeDGConsistent f z ω`, without assuming an external
model-error sequence `δBar`. -/
theorem isClarkeStationary_of_mapClusterPt_dgClarke_isClarkeDGConsistent {n : ℕ} {f : Euc n → ℝ}
    (hf : LocallyLipschitz f) {z : ℝ → ℝ} {ω : ℝ} (hdg : IsClarkeDGConsistent f z ω)
    {x : ℕ → Euc n} {V : ℕ → Finset (Euc n)} {δSeq εSeq lamSeq : ℕ → ℝ} {xStar : Euc n}
    (hε_nonneg : ∀ ν, 0 ≤ εSeq ν) (hlam_pos : ∀ ν, 0 < lamSeq ν)
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    (hlam : Filter.Tendsto lamSeq Filter.atTop (nhds 0))
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hV : ∀ ν, (V (ν + 1)).Nonempty)
    (hsamp : ∀ ν, ∀ g ∈ V (ν + 1), ∃ y ∈ Metric.closedBall (x (ν + 1)) (εSeq ν),
      g ∈ discreteGradientSetParam f z ω y (lamSeq ν))
    (hstat : ∀ ν, ‖minNormElem (V (ν + 1)) (hV ν)‖ ≤ δSeq ν)
    (hcl : MapClusterPt xStar Filter.atTop (fun ν ↦ x (ν + 1))) :
    IsClarkeStationary f xStar := by
  obtain ⟨φ, hφ, hx_lim⟩ := exists_strictMono_tendsto_of_mapClusterPt hcl
  have hε_sub : Filter.Tendsto (fun j ↦ εSeq (φ j)) Filter.atTop (nhds 0) :=
    hε.comp hφ.tendsto_atTop
  have hlam_sub : Filter.Tendsto (fun j ↦ lamSeq (φ j)) Filter.atTop (nhds 0) :=
    hlam.comp hφ.tendsto_atTop
  have hδ_sub : Filter.Tendsto (fun j ↦ δSeq (φ j)) Filter.atTop (nhds 0) :=
    hδ.comp hφ.tendsto_atTop
  have hex_gold : ∀ η > 0,
      ∃ w ∈ NonsmoothOptimization.goldsteinSubdiff f η xStar, ‖w‖ ≤ 2 * η := by
    intro η hη
    obtain ⟨lam₀, hlam₀, r, hr, hinc⟩ := isClarkeDGConsistent_iff.1 hdg xStar η hη
    have hev_x := hx_lim.eventually (Metric.ball_mem_nhds xStar (half_pos hr))
    have hev_ε : ∀ᶠ j in Filter.atTop, εSeq (φ j) < r / 2 := by
      filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 hε_sub).eventually
        (Iio_mem_nhds (half_pos hr))] with j hj
      rwa [sub_zero, Real.norm_of_nonneg (hε_nonneg (φ j))] at hj
    have hev_lam : ∀ᶠ j in Filter.atTop, lamSeq (φ j) ∈ Set.Ioo 0 lam₀ := by
      filter_upwards [hlam_sub.eventually (Iio_mem_nhds hlam₀)] with j hj
      exact ⟨hlam_pos (φ j), hj⟩
    have hev_δ := hδ_sub.eventually (Iic_mem_nhds hη)
    obtain ⟨j, hxj, hεj, hlamj, hδj⟩ := (hev_x.and (hev_ε.and (hev_lam.and hev_δ))).exists
    have hcov_j : convexHull ℝ (V (φ j + 1) : Set (Euc n)) ⊆
        NonsmoothOptimization.goldsteinSubdiff f η xStar + Metric.closedBall 0 η := by
      refine convexHull_min ?_ ((convex_goldsteinSubdiff f η xStar).add (convex_closedBall 0 η))
      intro g hg
      obtain ⟨y, hy_cb, hg_dg⟩ := hsamp (φ j) g (Finset.mem_coe.1 hg)
      have hy_ball : y ∈ Metric.ball xStar r := Metric.mem_ball.2 <|
        (dist_triangle y (x (φ j + 1)) xStar).trans_lt
          ((add_lt_add_of_le_of_lt (Metric.mem_closedBall.1 hy_cb) hxj).trans
            ((add_lt_add_left hεj _).trans_eq (add_halves r)))
      exact Set.add_subset_add_right
        (NonsmoothOptimization.clarkeGradBall_subset_goldsteinSubdiff f η xStar)
        (hinc y hy_ball (lamSeq (φ j)) hlamj hg_dg)
    obtain ⟨w, hw, hwn⟩ := exists_mem_of_subset_add_closedBall hcov_j
      ⟨minNormElem (V (φ j + 1)) (hV (φ j)), minNormElem_mem (V (φ j + 1)) (hV (φ j)),
        (hstat (φ j)).trans hδj⟩
    exact ⟨w, hw, hwn.trans_eq (by ring)⟩
  choose w hw_mem hw_norm using fun k : ℕ ↦ hex_gold ((k + 1 : ℝ)⁻¹) (by positivity)
  have hη_lim : Filter.Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹) Filter.atTop (nhds 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hw_zero : Filter.Tendsto w Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) hw_norm
      (by simpa using hη_lim.const_mul 2)
  rw [isClarkeStationary_iff]
  exact mem_clarkeGradSet_of_tendsto_goldsteinSubdiff hf tendsto_const_nhds hη_lim hw_mem hw_zero

/-- Direct Clarke-stationarity convergence of `DG-Clarke` under `LocallyLipschitz f`,
`IsClarkeDGConsistent f z ω`, and `Bornology.IsBounded (initialLevelSet f (x 0))`: when samples in
`V (ν + 1)` are drawn from `discreteGradientSetParam f z ω y (lamSeq ν)` at points
`y ∈ closedBall (x (ν + 1)) (εSeq ν)` with `εSeq → 0`, `lamSeq → 0`, and `δSeq → 0`, accumulation
points exist and every accumulation point of `ν ↦ x (ν + 1)` or `x` is Clarke stationary. -/
theorem dgClarke_convergence_of_isClarkeDGConsistent {n : ℕ} {f : Euc n → ℝ}
    (hf : LocallyLipschitz f) {z : ℝ → ℝ} {ω : ℝ} (hdg : IsClarkeDGConsistent f z ω)
    {x : ℕ → Euc n} {V : ℕ → Finset (Euc n)} {δSeq εSeq lamSeq : ℕ → ℝ}
    (hbd : Bornology.IsBounded (initialLevelSet f (x 0))) (hlev : ∀ ν, f (x ν) ≤ f (x 0))
    (hε_nonneg : ∀ ν, 0 ≤ εSeq ν) (hlam_pos : ∀ ν, 0 < lamSeq ν)
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    (hlam : Filter.Tendsto lamSeq Filter.atTop (nhds 0))
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hV : ∀ ν, (V (ν + 1)).Nonempty)
    (hsamp : ∀ ν, ∀ g ∈ V (ν + 1), ∃ y ∈ Metric.closedBall (x (ν + 1)) (εSeq ν),
      g ∈ discreteGradientSetParam f z ω y (lamSeq ν))
    (hstat : ∀ ν, ‖minNormElem (V (ν + 1)) (hV ν)‖ ≤ δSeq ν) :
    (∃ xStar, MapClusterPt xStar Filter.atTop (fun ν ↦ x (ν + 1))) ∧
      (∀ xStar, MapClusterPt xStar Filter.atTop (fun ν ↦ x (ν + 1)) →
        IsClarkeStationary f xStar) ∧
      (∀ xStar, MapClusterPt xStar Filter.atTop x → IsClarkeStationary f xStar) := by
  obtain ⟨xStar, -, hcl_shift, -⟩ := dgClarke_exists_mapClusterPt_of_levelSet hf hbd hlev
  have hshift : ∀ u, MapClusterPt u Filter.atTop (fun ν ↦ x (ν + 1)) → IsClarkeStationary f u :=
    fun u hu ↦ isClarkeStationary_of_mapClusterPt_dgClarke_isClarkeDGConsistent hf hdg hε_nonneg
      hlam_pos hε hlam hδ hV hsamp hstat hu
  exact ⟨⟨xStar, hcl_shift⟩, hshift, fun u hu ↦ hshift u ((mapClusterPt_shift_succ_iff x u).2 hu)⟩

/-- Bounded-model-error approximate Clarke stationarity: if the total model error satisfies a
uniform bound `δBar ν ≤ δMax` (`0 ≤ δMax`) while `δSeq → 0` and `εSeq → 0`, then every
accumulation point `xStar` of `ν ↦ x (ν + 1)` satisfies `IsEpsClarkeStationary f δMax xStar`. -/
theorem isEpsClarkeStationary_of_mapClusterPt_bounded_error {n : ℕ} {f : Euc n → ℝ}
    (hf : LocallyLipschitz f) {x : ℕ → Euc n} {V : ℕ → Finset (Euc n)}
    {δSeq εSeq δBar : ℕ → ℝ} {δMax : ℝ} {xStar : Euc n} (hδMax : 0 ≤ δMax)
    (hV : ∀ ν, (V (ν + 1)).Nonempty)
    (hcov : ∀ ν, convexHull ℝ (V (ν + 1) : Set (Euc n)) ⊆
      NonsmoothOptimization.goldsteinSubdiff f (εSeq ν) (x (ν + 1)) + Metric.closedBall 0 (δBar ν))
    (hstat : ∀ ν, ‖minNormElem (V (ν + 1)) (hV ν)‖ ≤ δSeq ν)
    (hδBar_le : ∀ ν, δBar ν ≤ δMax)
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    (hcl : MapClusterPt xStar Filter.atTop (fun ν ↦ x (ν + 1))) :
    IsEpsClarkeStationary f δMax xStar := by
  obtain ⟨φ, hφ, hx_lim⟩ := exists_strictMono_tendsto_of_mapClusterPt hcl
  have hδ_sub : Filter.Tendsto (fun j ↦ δSeq (φ j)) Filter.atTop (nhds 0) :=
    hδ.comp hφ.tendsto_atTop
  choose w hw_mem hw_norm using fun j ↦
    exists_mem_of_subset_add_closedBall (hcov (φ j))
      ⟨minNormElem (V (φ j + 1)) (hV (φ j)), minNormElem_mem (V (φ j + 1)) (hV (φ j)),
        hstat (φ j)⟩
  have hw_le_max : ∀ j, ‖w j‖ ≤ δSeq (φ j) + δMax := fun j ↦ by
    linarith [hw_norm j, hδBar_le (φ j)]
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 (hδ_sub.eventually (Iic_mem_nhds zero_lt_one))
  let wShift : ℕ → Euc n := fun k ↦ w (k + J)
  have hR_nonneg : 0 ≤ δMax + 1 := add_nonneg hδMax zero_le_one
  have hwShift_cb : ∀ k, wShift k ∈ Metric.closedBall (0 : Euc n) (δMax + 1) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : δSeq (φ (k + J)) ≤ 1 := hJ (k + J) (Nat.le_add_left J k)
    linarith [hw_le_max (k + J), hR_nonneg]
  obtain ⟨wStar, -, ψ, hψ, hw_lim⟩ :=
    (isCompact_closedBall (0 : Euc n) (δMax + 1)).tendsto_subseq hwShift_cb
  let idx : ℕ → ℕ := fun k ↦ φ (ψ k + J)
  have hidx_tendsto : Filter.Tendsto idx Filter.atTop Filter.atTop :=
    hφ.tendsto_atTop.comp ((tendsto_add_atTop_nat J).comp hψ.tendsto_atTop)
  have hwStar_mem : wStar ∈ NonsmoothOptimization.clarkeGradSet f xStar :=
    mem_clarkeGradSet_of_tendsto_goldsteinSubdiff hf
      ((hx_lim.comp (tendsto_add_atTop_nat J)).comp hψ.tendsto_atTop)
      (hε.comp hidx_tendsto)
      (fun k ↦ hw_mem (ψ k + J)) hw_lim
  have hnorm_tendsto : Filter.Tendsto (fun k ↦ ‖wShift (ψ k)‖) Filter.atTop (nhds ‖wStar‖) :=
    hw_lim.norm
  have hub_tendsto : Filter.Tendsto (fun k ↦ δSeq (idx k) + δMax) Filter.atTop (nhds δMax) := by
    simpa using (hδ.comp hidx_tendsto).add_const δMax
  have hwStar_norm : ‖wStar‖ ≤ δMax :=
    le_of_tendsto_of_tendsto hnorm_tendsto hub_tendsto
      (.of_forall fun k ↦ hw_le_max (ψ k + J))
  exact isEpsClarkeStationary_iff.2 ⟨wStar, hwStar_mem, hwStar_norm⟩

/-- Unshifted bounded-model-error approximate Clarke stationarity: under `δBar ν ≤ δMax`
(`0 ≤ δMax`), `δSeq → 0`, and `εSeq → 0`, every accumulation point of `x` satisfies
`IsEpsClarkeStationary f δMax xStar`. -/
theorem isEpsClarkeStationary_of_mapClusterPt_dgClarke_unshifted_bounded_error {n : ℕ}
    {f : Euc n → ℝ} (hf : LocallyLipschitz f) {x : ℕ → Euc n} {V : ℕ → Finset (Euc n)}
    {δSeq εSeq δBar : ℕ → ℝ} {δMax : ℝ} {xStar : Euc n} (hδMax : 0 ≤ δMax)
    (hV : ∀ ν, (V (ν + 1)).Nonempty)
    (hcov : ∀ ν, convexHull ℝ (V (ν + 1) : Set (Euc n)) ⊆
      NonsmoothOptimization.goldsteinSubdiff f (εSeq ν) (x (ν + 1)) + Metric.closedBall 0 (δBar ν))
    (hstat : ∀ ν, ‖minNormElem (V (ν + 1)) (hV ν)‖ ≤ δSeq ν)
    (hδBar_le : ∀ ν, δBar ν ≤ δMax)
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    (hcl : MapClusterPt xStar Filter.atTop x) :
    IsEpsClarkeStationary f δMax xStar :=
  isEpsClarkeStationary_of_mapClusterPt_bounded_error hf hδMax hV hcov hstat hδBar_le hδ hε
    ((mapClusterPt_shift_succ_iff x xStar).2 hcl)

end ClarkeConvergenceTheorems

/-! ### Intended-Domain Discrete-Gradient Counterexample, Sharpness, and Joint Non-Vacuity -/

section IntendedDomainWitnesses

private def dgVec2 (a b : ℝ) : Euc 2 := WithLp.toLp 2 ![a, b]

@[simp] private lemma dgVec2_zero (a b : ℝ) : dgVec2 a b 0 = a := rfl
@[simp] private lemma dgVec2_one (a b : ℝ) : dgVec2 a b 1 = b := rfl

private lemma norm_sq_dgVec2 (a b : ℝ) : ‖dgVec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [dgVec2, Real.norm_eq_abs, sq_abs]

private lemma smoothHypotFun_dgVec2 (a b : ℝ) :
    smoothHypotFun (dgVec2 a b) = Real.sqrt (1 + a ^ 2 + b ^ 2) := by
  rw [smoothHypotFun_def, norm_sq_dgVec2, add_assoc]

/-- Intended-domain discrete-gradient positive-collinearity counterexample on `smoothHypotFun`:
while `smoothHypotFun : EuclideanSpace ℝ (Fin 2) → ℝ` satisfies `LocallyLipschitz`,
`IsClarkeDGConsistent smoothHypotFun (fun t ↦ t ^ 2) 1`, and bounded `initialLevelSet` at every
point, there exist distinct points `x₀, x₁` with `smoothHypotFun x₁ < smoothHypotFun x₀`, nonempty
singleton discrete-gradient samples `V₀, V₁` built from valid unit directions, dominant pivot
coordinates, hypercube vertices, and positive steps `lam₀, lam₁`, minimal-norm sequence `vSeq` with
`vSeq 0 = minNormElem V₀ hV₀ ≠ 0` and `vSeq 1 = minNormElem V₁ hV₁ ≠ 0`, and a diagonal matrix
sequence `BSeq` such that `dMat := matCSGDir vSeq BSeq 1 ≠ 0` enters the bounded-angle correction
branch for every `ϱ ∈ (0, 1)`, yet `safeguardedMatCSGDir ϱ (vSeq 1) dMat = 0` and
`⟪vSeq 1, safeguardedMatCSGDir ϱ (vSeq 1) dMat⟫_ℝ = 0`, whereas
`fallbackMatCSGDir ϱ (vSeq 1) dMat = -vSeq 1 ≠ 0` satisfies the bounded-angle inequality. -/
theorem exists_matCSG_pos_collinear_zero_on_smoothHypotFun :
    LocallyLipschitz smoothHypotFun ∧
    IsClarkeDGConsistent smoothHypotFun (fun t ↦ t ^ 2) 1 ∧
    (∀ x₀ : Euc 2, Bornology.IsBounded (initialLevelSet smoothHypotFun x₀)) ∧
    ∃ (x₀ x₁ d₀ d₁ e₀ e₁ : Euc 2) (lam₀ lam₁ : ℝ) (i₀ i₁ : Fin 2)
      (V₀ V₁ : Finset (Euc 2)) (hV₀ : V₀.Nonempty) (hV₁ : V₁.Nonempty)
      (vSeq : ℕ → Euc 2) (BSeq : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      x₀ ≠ x₁ ∧ smoothHypotFun x₁ < smoothHypotFun x₀ ∧
      d₀ ∈ unitDirections 2 ∧ IsMaxAbsCoord d₀ i₀ ∧ e₀ ∈ hypercubeVertices 2 ∧ 0 < lam₀ ∧
      d₁ ∈ unitDirections 2 ∧ IsMaxAbsCoord d₁ i₁ ∧ e₁ ∈ hypercubeVertices 2 ∧ 0 < lam₁ ∧
      V₀ = {discreteGradient smoothHypotFun x₀ d₀ e₀ (fun t ↦ t ^ 2) lam₀ 1 i₀} ∧
      V₁ = {discreteGradient smoothHypotFun x₁ d₁ e₁ (fun t ↦ t ^ 2) lam₁ 1 i₁} ∧
      vSeq 0 = minNormElem V₀ hV₀ ∧ vSeq 1 = minNormElem V₁ hV₁ ∧
      vSeq 0 ≠ 0 ∧ vSeq 1 ≠ 0 ∧
      (∃ sVec : ℕ → Fin 2 → ℝ, ∀ k, BSeq k = diagScaleMatrix (sVec k)) ∧
      matCSGDir vSeq BSeq 1 ≠ 0 ∧
      ∀ ϱ ∈ Set.Ioo (0 : ℝ) 1,
        -ϱ * Real.sqrt (‖vSeq 1‖ ^ 2 * ‖matCSGDir vSeq BSeq 1‖ ^ 2) <
          ⟪vSeq 1, matCSGDir vSeq BSeq 1⟫_ℝ ∧
        safeguardedMatCSGDir ϱ (vSeq 1) (matCSGDir vSeq BSeq 1) = 0 ∧
        ⟪vSeq 1, safeguardedMatCSGDir ϱ (vSeq 1) (matCSGDir vSeq BSeq 1)⟫_ℝ = 0 ∧
        fallbackMatCSGDir ϱ (vSeq 1) (matCSGDir vSeq BSeq 1) = -vSeq 1 ∧
        fallbackMatCSGDir ϱ (vSeq 1) (matCSGDir vSeq BSeq 1) ≠ 0 ∧
        ⟪vSeq 1, fallbackMatCSGDir ϱ (vSeq 1) (matCSGDir vSeq BSeq 1)⟫_ℝ ≤
          -ϱ * ‖vSeq 1‖ * ‖fallbackMatCSGDir ϱ (vSeq 1) (matCSGDir vSeq BSeq 1)‖ := by
  refine ⟨locallyLipschitz_smoothHypotFun, isClarkeDGConsistent_smoothHypotFun,
    isBounded_initialLevelSet_smoothHypotFun, ?_⟩
  let x₀ : Euc 2 := dgVec2 2 0
  let x₁ : Euc 2 := dgVec2 1 0
  let d₀ : Euc 2 := dgVec2 1 0
  let e₀ : Euc 2 := dgVec2 1 1
  let zSq : ℝ → ℝ := fun t ↦ t ^ 2
  have hx_ne : x₀ ≠ x₁ := fun h ↦ by
    have h0 := congrArg (fun u : Euc 2 ↦ u 0) h
    norm_num [x₀, x₁] at h0
  have hfx_lt : smoothHypotFun x₁ < smoothHypotFun x₀ := by
    rw [smoothHypotFun_dgVec2, smoothHypotFun_dgVec2]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd₀_unit : d₀ ∈ unitDirections 2 := by
    rw [mem_unitDirections_iff, ← Real.sqrt_sq (norm_nonneg _), norm_sq_dgVec2]
    norm_num
  have hi₀_max : IsMaxAbsCoord d₀ 0 := by
    rw [isMaxAbsCoord_iff]
    intro j; fin_cases j <;> simp [d₀, dgVec2]
  have he₀_vert : e₀ ∈ hypercubeVertices 2 := by
    rw [mem_hypercubeVertices_iff]
    intro j; fin_cases j <;> simp [e₀, dgVec2]
  let g₀ : Euc 2 := discreteGradient smoothHypotFun x₀ d₀ e₀ zSq 1 1 0
  let g₁ : Euc 2 := discreteGradient smoothHypotFun x₁ d₀ e₀ zSq 1 1 0
  have hg₀_zero_pos : 0 < g₀ 0 := by
    dsimp [g₀]
    rw [discreteGradient_apply_self]
    have hsum : ∑ m ∈ Finset.univ.erase (0 : Fin 2),
        discreteGradient smoothHypotFun x₀ d₀ e₀ zSq 1 1 0 m * d₀ m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm0 : m ≠ 0 := Finset.ne_of_mem_erase hm
      fin_cases m
      · exact False.elim (hm0 rfl)
      · simp [d₀]
    have hd00 : (1 : ℝ) * d₀ 0 = 1 := by simp [d₀]
    have hx0_add : x₀ + (1 : ℝ) • d₀ = dgVec2 3 0 := by
      ext j; fin_cases j <;> norm_num [x₀, d₀]
    rw [hsum, mul_zero, sub_zero, hd00, div_one, hx0_add, smoothHypotFun_dgVec2,
      smoothHypotFun_dgVec2, sub_pos]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hg₀_one_pos : 0 < g₀ 1 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    dsimp [g₀]
    rw [discreteGradient_apply_of_ne smoothHypotFun x₀ d₀ e₀ zSq 1 1 h10]
    have hp1 : dgEvalPoint x₀ d₀ e₀ zSq 1 1 (1 : Fin 2).castSucc = dgVec2 4 0 := by
      ext m; fin_cases m <;> norm_num [dgEvalPoint_def, dgOffsetVec_apply, x₀, d₀, e₀, zSq]
    have hp2 : dgEvalPoint x₀ d₀ e₀ zSq 1 1 (1 : Fin 2).succ = dgVec2 4 1 := by
      ext m; fin_cases m <;> norm_num [dgEvalPoint_def, dgOffsetVec_apply, x₀, d₀, e₀, zSq]
    have hden : zSq 1 * (1 : ℝ) ^ ((1 : Fin 2).val + 1) * e₀ 1 = 1 := by norm_num [zSq, e₀]
    rw [hp1, hp2, hden, div_one, smoothHypotFun_dgVec2, smoothHypotFun_dgVec2, sub_pos]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hg₁_zero_pos : 0 < g₁ 0 := by
    dsimp [g₁]
    rw [discreteGradient_apply_self]
    have hsum : ∑ m ∈ Finset.univ.erase (0 : Fin 2),
        discreteGradient smoothHypotFun x₁ d₀ e₀ zSq 1 1 0 m * d₀ m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm0 : m ≠ 0 := Finset.ne_of_mem_erase hm
      fin_cases m
      · exact False.elim (hm0 rfl)
      · simp [d₀]
    have hd00 : (1 : ℝ) * d₀ 0 = 1 := by simp [d₀]
    have hx1_add : x₁ + (1 : ℝ) • d₀ = dgVec2 2 0 := by
      ext j; fin_cases j <;> norm_num [x₁, d₀]
    rw [hsum, mul_zero, sub_zero, hd00, div_one, hx1_add, smoothHypotFun_dgVec2,
      smoothHypotFun_dgVec2, sub_pos]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ hg₀_zero_pos.ne' (congrArg (fun u : Euc 2 ↦ u 0) h0)
  have hg₁_ne : g₁ ≠ 0 := fun h0 ↦ hg₁_zero_pos.ne' (congrArg (fun u : Euc 2 ↦ u 0) h0)
  let V₀ : Finset (Euc 2) := {g₀}
  let V₁ : Finset (Euc 2) := {g₁}
  have hV₀ : V₀.Nonempty := Finset.singleton_nonempty g₀
  have hV₁ : V₁.Nonempty := Finset.singleton_nonempty g₁
  let vSeq : ℕ → Euc 2
    | 0 => minNormElem V₀ hV₀
    | _ + 1 => minNormElem V₁ hV₁
  have hvSeq0 : vSeq 0 = g₀ := minNormElem_singleton g₀
  have hvSeq1 : vSeq 1 = g₁ := minNormElem_singleton g₁
  have hv0_ne : vSeq 0 ≠ 0 := hvSeq0 ▸ hg₀_ne
  have hv1_ne : vSeq 1 ≠ 0 := hvSeq1 ▸ hg₁_ne
  let sVec : Fin 2 → ℝ := fun j ↦ -2 * (vSeq 1 j / vSeq 0 j)
  let BSeq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ diagScaleMatrix sVec
  have hB_diag : ∃ s : ℕ → Fin 2 → ℝ, ∀ k, BSeq k = diagScaleMatrix (s k) :=
    ⟨fun _ ↦ sVec, fun _ ↦ rfl⟩
  have hdMat_eq : matCSGDir vSeq BSeq 1 = vSeq 1 := by
    rw [matCSGDir_succ, matCSGDir_zero]
    ext j
    simp only [PiLp.add_apply, PiLp.neg_apply, BSeq, toEuclideanLin_diagScaleMatrix_apply, sVec]
    have hv0j_ne : vSeq 0 j ≠ 0 := by
      rw [hvSeq0]
      fin_cases j
      · exact hg₀_zero_pos.ne'
      · exact hg₀_one_pos.ne'
    have hmul : -2 * (vSeq 1 j / vSeq 0 j) * -vSeq 0 j = 2 * vSeq 1 j := by
      have hdiv := div_mul_cancel₀ (vSeq 1 j) hv0j_ne
      linarith
    linarith
  have hdMat_smul : matCSGDir vSeq BSeq 1 = (1 : ℝ) • vSeq 1 := by rw [hdMat_eq, one_smul]
  have hdMat_ne : matCSGDir vSeq BSeq 1 ≠ 0 := hdMat_eq ▸ hv1_ne
  refine ⟨x₀, x₁, d₀, d₀, e₀, e₀, 1, 1, 0, 0, V₀, V₁, hV₀, hV₁, vSeq, BSeq,
    hx_ne, hfx_lt, hd₀_unit, hi₀_max, he₀_vert, zero_lt_one, hd₀_unit, hi₀_max, he₀_vert,
    zero_lt_one, rfl, rfl, rfl, rfl, hv0_ne, hv1_ne, hB_diag, hdMat_ne, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨hbranch, hcos, -, -, -⟩ :=
    rawCorrectedDir_eq_zero_of_pos_smul hϱ zero_lt_one hv1_ne hdMat_smul
  obtain ⟨hsafe, hsafe_inner⟩ :=
    safeguardedMatCSGDir_eq_zero_of_pos_smul hϱ zero_lt_one hv1_ne hdMat_smul
  have hfb_eq : fallbackMatCSGDir ϱ (vSeq 1) (matCSGDir vSeq BSeq 1) = -vSeq 1 := by
    rw [fallbackMatCSGDir_def, hcos]
    simp only [↓reduceIte]
    split_ifs with hle
    · linarith
    · rfl
  obtain ⟨hfb_ne, hfb_angle⟩ := bounded_angle_fallbackMatCSGDir hϱ hv1_ne hdMat_ne
  exact ⟨hbranch, hsafe, hsafe_inner, hfb_eq, hfb_ne, hfb_angle⟩

/-- Sharpness of `isEpsClarkeStationary_of_mapClusterPt_bounded_error`: on `smoothHypotFun`, when
the total model error bound `δMax > 0` does not tend to zero, all hypotheses of
`isEpsClarkeStationary_of_mapClusterPt_bounded_error` hold for a sequence whose accumulation point
`xStar` satisfies `IsEpsClarkeStationary smoothHypotFun δMax xStar` yet is not an exact Clarke
stationary point (`¬ IsClarkeStationary smoothHypotFun xStar`). -/
theorem exists_dgClarke_bounded_error_not_clarkeStationary :
    ∃ (x : ℕ → Euc 2) (V : ℕ → Finset (Euc 2)) (hV : ∀ ν, (V (ν + 1)).Nonempty)
      (δSeq εSeq δBar : ℕ → ℝ) (δMax : ℝ) (xStar : Euc 2),
      0 < δMax ∧
      (∀ ν, convexHull ℝ (V (ν + 1) : Set (Euc 2)) ⊆
        NonsmoothOptimization.goldsteinSubdiff smoothHypotFun (εSeq ν) (x (ν + 1)) +
          Metric.closedBall 0 (δBar ν)) ∧
      (∀ ν, ‖minNormElem (V (ν + 1)) (hV ν)‖ ≤ δSeq ν) ∧
      (∀ ν, δBar ν ≤ δMax) ∧
      Filter.Tendsto δSeq Filter.atTop (nhds 0) ∧
      Filter.Tendsto εSeq Filter.atTop (nhds 0) ∧
      MapClusterPt xStar Filter.atTop (fun ν ↦ x (ν + 1)) ∧
      IsEpsClarkeStationary smoothHypotFun δMax xStar ∧
      ¬ IsClarkeStationary smoothHypotFun xStar := by
  let xStar : Euc 2 := dgVec2 1 0
  let gStar : Euc 2 := (smoothHypotFun xStar)⁻¹ • xStar
  have hxStar_norm : ‖xStar‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_dgVec2]
    norm_num
  have hfx_pos : 0 < smoothHypotFun xStar := by
    rw [smoothHypotFun_dgVec2]; positivity
  have hgStar_norm : ‖gStar‖ = (smoothHypotFun xStar)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hfx_pos.le), hxStar_norm, mul_one]
  have hδMax_pos : 0 < ‖gStar‖ := by rw [hgStar_norm]; exact inv_pos.2 hfx_pos
  let x : ℕ → Euc 2 := fun _ ↦ xStar
  let V : ℕ → Finset (Euc 2) := fun _ ↦ {0}
  have hV : ∀ ν, (V (ν + 1)).Nonempty := fun _ ↦ Finset.singleton_nonempty 0
  let δSeq : ℕ → ℝ := fun _ ↦ 0
  let εSeq : ℕ → ℝ := fun _ ↦ 0
  let δBar : ℕ → ℝ := fun _ ↦ ‖gStar‖
  have hcov : ∀ ν, convexHull ℝ (V (ν + 1) : Set (Euc 2)) ⊆
      NonsmoothOptimization.goldsteinSubdiff smoothHypotFun (εSeq ν) (x (ν + 1)) +
        Metric.closedBall 0 (δBar ν) := fun ν ↦ by
    rw [Finset.coe_singleton, convexHull_singleton, Set.singleton_subset_iff]
    have hg_gold : gStar ∈ NonsmoothOptimization.goldsteinSubdiff smoothHypotFun 0 xStar :=
      clarkeGradSet_subset_goldsteinSubdiff smoothHypotFun le_rfl xStar
        (by rw [clarkeGradSet_smoothHypotFun_eq xStar]; rfl)
    refine ⟨gStar, hg_gold, -gStar, ?_, add_neg_cancel gStar⟩
    simp [δBar, Metric.mem_closedBall, dist_zero_right]
  have hstat : ∀ ν, ‖minNormElem (V (ν + 1)) (hV ν)‖ ≤ δSeq ν := fun ν ↦ by
    change ‖minNormElem {0} (Finset.singleton_nonempty 0)‖ ≤ 0
    rw [minNormElem_singleton, norm_zero]
  have hcl : MapClusterPt xStar Filter.atTop (fun ν ↦ x (ν + 1)) :=
    mapClusterPt_of_strictMono_tendsto strictMono_id tendsto_const_nhds
  have heps : IsEpsClarkeStationary smoothHypotFun ‖gStar‖ xStar :=
    isEpsClarkeStationary_of_mapClusterPt_bounded_error locallyLipschitz_smoothHypotFun
      hδMax_pos.le hV hcov hstat (fun _ ↦ le_rfl) tendsto_const_nhds tendsto_const_nhds hcl
  have hnot_stat : ¬ IsClarkeStationary smoothHypotFun xStar := by
    rw [isClarkeStationary_iff, clarkeGradSet_smoothHypotFun_eq xStar, Set.mem_singleton_iff]
    intro h0
    change 0 = gStar at h0
    have hnorm0 : ‖gStar‖ = 0 := by rw [← h0, norm_zero]
    exact hδMax_pos.ne' hnorm0
  exact ⟨x, V, hV, δSeq, εSeq, δBar, ‖gStar‖, xStar, hδMax_pos, hcov, hstat, fun _ ↦ le_rfl,
    tendsto_const_nhds, tendsto_const_nhds, hcl, heps, hnot_stat⟩

/-- Joint intended-domain non-vacuity witness for `dgClarke_convergence` and
`dgClarke_convergence_of_isClarkeDGConsistent` on `smoothHypotFun`: starting from the
non-stationary initial iterate `x 0 = (1, 0)`, a strictly decreasing sequence `x` with singleton
discrete-gradient samples `V (ν + 1)` simultaneously satisfies all hypotheses of both convergence
theorems and converges to the unique Clarke stationary point `0`. -/
theorem exists_dgClarke_convergence_witness_on_smoothHypotFun :
    ∃ (x : ℕ → Euc 2) (V : ℕ → Finset (Euc 2)) (hV : ∀ ν, (V (ν + 1)).Nonempty)
      (δSeq εSeq lamSeq δBar : ℕ → ℝ),
      ¬ IsClarkeStationary smoothHypotFun (x 0) ∧
      Bornology.IsBounded (initialLevelSet smoothHypotFun (x 0)) ∧
      (∀ ν, smoothHypotFun (x (ν + 1)) < smoothHypotFun (x ν)) ∧
      (∀ ν, smoothHypotFun (x ν) ≤ smoothHypotFun (x 0)) ∧
      (∀ ν, 0 ≤ εSeq ν) ∧ (∀ ν, 0 < lamSeq ν) ∧
      Filter.Tendsto εSeq Filter.atTop (nhds 0) ∧
      Filter.Tendsto lamSeq Filter.atTop (nhds 0) ∧
      Filter.Tendsto δSeq Filter.atTop (nhds 0) ∧
      Filter.Tendsto δBar Filter.atTop (nhds 0) ∧
      (∀ ν, ∀ g ∈ V (ν + 1), ∃ y ∈ Metric.closedBall (x (ν + 1)) (εSeq ν),
        g ∈ discreteGradientSetParam smoothHypotFun (fun t ↦ t ^ 2) 1 y (lamSeq ν)) ∧
      (∀ ν, convexHull ℝ (V (ν + 1) : Set (Euc 2)) ⊆
        NonsmoothOptimization.goldsteinSubdiff smoothHypotFun (εSeq ν) (x (ν + 1)) +
          Metric.closedBall 0 (δBar ν)) ∧
      (∀ ν, ‖minNormElem (V (ν + 1)) (hV ν)‖ ≤ δSeq ν) ∧
      Filter.Tendsto x Filter.atTop (nhds 0) ∧
      IsClarkeStationary smoothHypotFun 0 := by
  let x : ℕ → Euc 2 := fun ν ↦ dgVec2 ((ν + 1 : ℝ)⁻¹) 0
  let d₀ : Euc 2 := dgVec2 1 0
  let e₀ : Euc 2 := dgVec2 1 1
  have hd₀_unit : d₀ ∈ unitDirections 2 := by
    rw [mem_unitDirections_iff, ← Real.sqrt_sq (norm_nonneg _), norm_sq_dgVec2]
    norm_num
  have hi₀_max : IsMaxAbsCoord d₀ 0 := by
    rw [isMaxAbsCoord_iff]
    intro j; fin_cases j <;> simp [d₀, dgVec2]
  have he₀_vert : e₀ ∈ hypercubeVertices 2 := by
    rw [mem_hypercubeVertices_iff]
    intro j; fin_cases j <;> simp [e₀, dgVec2]
  let εSeq : ℕ → ℝ := fun ν ↦ (ν + 1 : ℝ)⁻¹
  let lamSeq : ℕ → ℝ := fun ν ↦ (ν + 1 : ℝ)⁻¹
  let gSeq : ℕ → Euc 2 := fun ν ↦
    discreteGradient smoothHypotFun (x (ν + 1)) d₀ e₀ (fun t ↦ t ^ 2) (lamSeq ν) 1 0
  let V : ℕ → Finset (Euc 2) := fun ν ↦
    match ν with
    | 0 => {discreteGradient smoothHypotFun (x 0) d₀ e₀ (fun t ↦ t ^ 2) 1 1 0}
    | k + 1 => {gSeq k}
  have hV : ∀ ν, (V (ν + 1)).Nonempty := fun ν ↦ Finset.singleton_nonempty (gSeq ν)
  let δSeq : ℕ → ℝ := fun ν ↦ ‖gSeq ν‖
  have hinv_tendsto : Filter.Tendsto εSeq Filter.atTop (nhds 0) := by
    simpa [εSeq, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hx_tendsto : Filter.Tendsto x Filter.atTop (nhds 0) := by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun ν ↦ ?_) hinv_tendsto
    rw [dist_zero_right, ← Real.sqrt_sq (norm_nonneg _), norm_sq_dgVec2, zero_pow two_ne_zero,
      add_zero, Real.sqrt_sq (by positivity)]
  have hx0_not_stat : ¬ IsClarkeStationary smoothHypotFun (x 0) := by
    rw [isClarkeStationary_iff, clarkeGradSet_smoothHypotFun_eq (x 0), Set.mem_singleton_iff]
    intro h0
    have hc := congrArg (fun u : Euc 2 ↦ u 0) h0
    simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, x, Nat.cast_zero, zero_add, inv_one,
      dgVec2_zero, mul_one] at hc
    have hfx_pos : 0 < smoothHypotFun (dgVec2 1 0) := by
      rw [smoothHypotFun_dgVec2]; positivity
    exact (inv_pos.2 hfx_pos).ne' hc.symm
  have hdec : ∀ ν, smoothHypotFun (x (ν + 1)) < smoothHypotFun (x ν) := fun ν ↦ by
    dsimp [x]
    rw [smoothHypotFun_dgVec2, smoothHypotFun_dgVec2]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hlt_inv : ((ν + 1 : ℕ) + 1 : ℝ)⁻¹ < ((ν : ℝ) + 1)⁻¹ :=
      inv_strictAnti₀ (by positivity) (by push_cast; linarith)
    have hsq_lt : (((ν + 1 : ℕ) + 1 : ℝ)⁻¹) ^ 2 < (((ν : ℝ) + 1)⁻¹) ^ 2 :=
      pow_lt_pow_left₀ hlt_inv (by positivity) two_ne_zero
    linarith
  have hlev : ∀ ν, smoothHypotFun (x ν) ≤ smoothHypotFun (x 0) := fun ν ↦ by
    induction ν with
    | zero => exact le_rfl
    | succ k ih => exact (hdec k).le.trans ih
  have hg_mem_param : ∀ ν,
      gSeq ν ∈ discreteGradientSetParam smoothHypotFun (fun t ↦ t ^ 2) 1 (x (ν + 1)) (lamSeq ν) :=
    fun ν ↦ by
      rw [discreteGradientSetParam_def]
      exact subset_closure (subset_convexHull ℝ _ ⟨d₀, hd₀_unit, 0, hi₀_max, e₀, he₀_vert, rfl⟩)
  have hsamp : ∀ ν, ∀ g ∈ V (ν + 1), ∃ y ∈ Metric.closedBall (x (ν + 1)) (εSeq ν),
      g ∈ discreteGradientSetParam smoothHypotFun (fun t ↦ t ^ 2) 1 y (lamSeq ν) := by
    intro ν g hg
    rw [Finset.mem_singleton] at hg
    subst hg
    exact ⟨x (ν + 1), Metric.mem_closedBall_self (by dsimp [εSeq]; positivity), hg_mem_param ν⟩
  have hδ_tendsto : Filter.Tendsto δSeq Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨lam₀, hlam₀, r, hr, hinc⟩ :=
      isClarkeDGConsistent_iff.1 isClarkeDGConsistent_smoothHypotFun 0 (η / 3) (by linarith)
    filter_upwards [(hx_tendsto.comp (tendsto_add_atTop_nat 1)).eventually
      (Metric.ball_mem_nhds 0 hr),
      hinv_tendsto.eventually (Iio_mem_nhds hlam₀)] with ν hxν hlamν
    have hg_cov := hinc (x (ν + 1)) hxν (lamSeq ν) ⟨by dsimp [lamSeq]; positivity, hlamν⟩
      (hg_mem_param ν)
    rcases hg_cov with ⟨u, hu, b, hb, hub⟩
    rcases NonsmoothOptimization.mem_clarkeGradBall_iff.1 hu with ⟨w, hw, hwu⟩
    rw [clarkeGradSet_smoothHypotFun_eq w, Set.mem_singleton_iff] at hwu
    subst hwu
    rw [Metric.mem_closedBall, dist_zero_right] at hw hb
    have hinv_le : (smoothHypotFun w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <| by
      rw [smoothHypotFun_def, Real.one_le_sqrt]; nlinarith [sq_nonneg ‖w‖]
    have hinv_nn : 0 ≤ (smoothHypotFun w)⁻¹ :=
      inv_nonneg.2 (by rw [smoothHypotFun_def]; exact Real.sqrt_nonneg _)
    have hu_le : ‖(smoothHypotFun w)⁻¹ • w‖ ≤ η / 3 := by
      rw [norm_smul, Real.norm_of_nonneg hinv_nn]
      exact (mul_le_of_le_one_left (norm_nonneg w) hinv_le).trans hw
    have hg_le : ‖gSeq ν‖ ≤ 2 * (η / 3) := by
      rw [← hub]
      linarith [norm_add_le ((smoothHypotFun w)⁻¹ • w) b]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg (gSeq ν))]
    linarith
  have h0_stat : IsClarkeStationary smoothHypotFun 0 := by
    rw [isClarkeStationary_iff, clarkeGradSet_smoothHypotFun_eq 0, smul_zero,
      Set.mem_singleton_iff]
  have hcov : ∀ ν, convexHull ℝ (V (ν + 1) : Set (Euc 2)) ⊆
      NonsmoothOptimization.goldsteinSubdiff smoothHypotFun (εSeq ν) (x (ν + 1)) +
        Metric.closedBall 0 (δSeq ν) := fun ν ↦ by
    change convexHull ℝ (({gSeq ν} : Finset (Euc 2)) : Set (Euc 2)) ⊆ _
    rw [Finset.coe_singleton, convexHull_singleton, Set.singleton_subset_iff]
    have h0_cb : (0 : Euc 2) ∈ Metric.closedBall (x (ν + 1)) (εSeq ν) := by
      rw [Metric.mem_closedBall, dist_zero_left, ← Real.sqrt_sq (norm_nonneg _),
        norm_sq_dgVec2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by positivity)]
      exact inv_anti₀ (by positivity) (by push_cast; linarith)
    have h0_gold : (0 : Euc 2) ∈
        NonsmoothOptimization.goldsteinSubdiff smoothHypotFun (εSeq ν) (x (ν + 1)) :=
      NonsmoothOptimization.clarkeGradBall_subset_goldsteinSubdiff smoothHypotFun (εSeq ν)
        (x (ν + 1)) (NonsmoothOptimization.mem_clarkeGradBall_iff.2
          ⟨0, h0_cb, isClarkeStationary_iff.1 h0_stat⟩)
    exact ⟨0, h0_gold, gSeq ν, by simp [δSeq, Metric.mem_closedBall], zero_add (gSeq ν)⟩
  have hstat : ∀ ν, ‖minNormElem (V (ν + 1)) (hV ν)‖ ≤ δSeq ν := fun ν ↦ by
    change ‖minNormElem {gSeq ν} (Finset.singleton_nonempty (gSeq ν))‖ ≤ ‖gSeq ν‖
    rw [minNormElem_singleton]
  exact ⟨x, V, hV, δSeq, εSeq, lamSeq, δSeq, hx0_not_stat,
    isBounded_initialLevelSet_smoothHypotFun (x 0), hdec, hlev,
    (fun ν ↦ by dsimp [εSeq]; positivity), (fun ν ↦ by dsimp [lamSeq]; positivity),
    hinv_tendsto, hinv_tendsto, hδ_tendsto, hδ_tendsto, hsamp, hcov, hstat, hx_tendsto, h0_stat⟩

end IntendedDomainWitnesses

end Papers.arxiv_2606_29084
