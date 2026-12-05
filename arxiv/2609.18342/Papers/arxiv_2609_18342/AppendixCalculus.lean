module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "A Robust Perceptron Cycling
   Theorem and Applications", arXiv:2609.18342 (v2), https://arxiv.org/abs/2609.18342. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Finite-Dimensional Calculus Results for Limit-Path Analysis

This module formalizes the finite-dimensional calculus tools used in the limit-path analysis of
approximate perceptron trajectories: the finite-dimensional Arzelà–Ascoli theorem on compact
intervals, Rademacher differentiability and the fundamental theorem of calculus for Lipschitz
paths in finite-dimensional normed spaces, the one-dimensional Lebesgue density theorem with its
finite-partition and sequence-extraction corollaries, and the differentiability of a finite maximum
of functions sharing a common value and derivative at a point.

## Main declarations

* `Papers.«arxiv-2609.18342».exists_subseq_tendstoUniformlyOn_Icc_of_equicontinuous`:
  finite-dimensional Arzelà–Ascoli theorem on a compact interval `[a, b]`.
* `Papers.«arxiv-2609.18342».exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith`:
  Arzelà–Ascoli corollary for uniformly bounded sequences with a common Lipschitz constant on
  `[a, b]`, yielding a global Lipschitz limit function.
* `Papers.«arxiv-2609.18342».absolutelyContinuousOnInterval_of_lipschitzOnWith_Icc`: a function
  Lipschitz on `[a, b]` is absolutely continuous on `[a, b]`.
* `Papers.«arxiv-2609.18342».ae_differentiableAt_of_lipschitzOnWith_Icc`: a function into a
  finite-dimensional real normed space that is Lipschitz on `[a, b]` is differentiable almost
  everywhere on `[a, b]`.
* `Papers.«arxiv-2609.18342».ae_norm_deriv_le_of_lipschitzOnWith_Icc`: the derivative of a
  `K`-Lipschitz function on `[a, b]` has norm at most `K` almost everywhere on `[a, b]`.
* `Papers.«arxiv-2609.18342».intervalIntegrable_deriv_of_lipschitzOnWith_Icc`: the derivative of a
  function into a finite-dimensional real normed space that is Lipschitz on `[a, b]` is interval
  integrable on every subinterval of `[a, b]`.
* `Papers.«arxiv-2609.18342».intervalIntegral_deriv_eq_sub_of_lipschitzOnWith_Icc`: fundamental
  theorem of calculus for Lipschitz paths into a finite-dimensional real normed space.
* `Papers.«arxiv-2609.18342».sub_le_neg_mul_of_lipschitzOnWith_Icc_of_ae_deriv_le`: scalar
  decrease estimate `h t - h s ≤ -c * (t - s)` from an almost-everywhere upper bound
  `deriv h ≤ -c`.
* `Papers.«arxiv-2609.18342».IsLebesgueDensityPoint`: predicate stating that a point is a
  one-dimensional Lebesgue density point of a subset of `ℝ`.
* `Papers.«arxiv-2609.18342».ae_isLebesgueDensityPoint`: one-dimensional Lebesgue density theorem.
* `Papers.«arxiv-2609.18342».exists_seq_tendsto_zero_mem_of_isLebesgueDensityPoint`: extraction of
  a sequence of nonzero offsets converging to `0` staying inside `M` at any density point of `M`.
* `Papers.«arxiv-2609.18342».ae_isLebesgueDensityPoint_of_finite_partition` and
  `Papers.«arxiv-2609.18342».ae_isLebesgueDensityPoint_of_finset_partition`: finite measurable
  partition corollaries of the Lebesgue density theorem on `[a, b]`.
* `Papers.«arxiv-2609.18342».hasDerivAt_finset_sup'` and
  `Papers.«arxiv-2609.18342».hasDerivAt_of_eventuallyEq_finset_sup'`: differentiability of a finite
  maximum of real-valued functions sharing a common value and derivative at a point.

## Source correspondence

Formalizes Appendix A of `arXiv:2609.18342v2`:
* `\label{thm:appendix-aa}`: `exists_subseq_tendstoUniformlyOn_Icc_of_equicontinuous`,
  `exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith`.
* `\label{thm:appendix-lipschitz}`: `absolutelyContinuousOnInterval_of_lipschitzOnWith_Icc`,
  `ae_differentiableAt_of_lipschitzOnWith_Icc`, `ae_norm_deriv_le_of_lipschitzOnWith_Icc`,
  `intervalIntegrable_deriv_of_lipschitzOnWith_Icc`,
  `intervalIntegral_deriv_eq_sub_of_lipschitzOnWith_Icc`,
  `sub_le_neg_mul_of_lipschitzOnWith_Icc_of_ae_deriv_le`.
* `\label{thm:appendix-density}`: `IsLebesgueDensityPoint`, `ae_isLebesgueDensityPoint`,
  `exists_seq_tendsto_zero_mem_of_isLebesgueDensityPoint`,
  `ae_isLebesgueDensityPoint_of_finite_partition`,
  `ae_isLebesgueDensityPoint_of_finset_partition`.
* `\label{lem:appendix-finite-max}`: `hasDerivAt_finset_sup'`,
  `hasDerivAt_of_eventuallyEq_finset_sup'`.
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

namespace Papers.arxiv_2609_18342

/-! ### Finite-dimensional Arzelà–Ascoli theorem -/

section ArzelaAscoli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A uniformly bounded and uniformly equicontinuous sequence of functions from a compact interval
`[a, b]` into a finite-dimensional real normed space admits a subsequence that converges uniformly
on `[a, b]` to a function continuous on `[a, b]`. -/
theorem exists_subseq_tendstoUniformlyOn_Icc_of_equicontinuous {a b : ℝ} {f : ℕ → ℝ → E}
    (hbdd : ∃ M : ℝ, ∀ n, ∀ t ∈ Icc a b, ‖f n t‖ ≤ M)
    (hequi : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |s - t| < δ → ‖f n s - f n t‖ < ε) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → E),
      StrictMono φ ∧ ContinuousOn g (Icc a b) ∧
      TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop (Icc a b) := by
  classical
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨M, hM⟩ := hbdd
  have hcont : ∀ n, Continuous (fun x : Icc a b ↦ f n x.1) := by
    intro n
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := hequi ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [dist_eq_norm]
    exact hδ_bound n y.1 y.2 x.1 x.2 (by simpa [Subtype.dist_eq, Real.dist_eq] using hy)
  let F : ℕ → (Icc a b →ᵇ E) := fun n ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun x : Icc a b ↦ f n x.1, hcont n⟩
  have hF_in : ∀ (u : Icc a b →ᵇ E) (x : Icc a b),
      u ∈ range F → u x ∈ Metric.closedBall (0 : E) M := by
    rintro _ x ⟨n, rfl⟩
    simpa [F, Metric.mem_closedBall, dist_zero_right] using hM n x.1 x.2
  have hF_eq : Equicontinuous ((↑) : range F → Icc a b → E) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := hequi ε hε
    refine ⟨δ, hδ, fun y hy u ↦ ?_⟩
    obtain ⟨n, hn⟩ := u.2
    rw [← hn]
    have hst : |y.1 - x.1| < δ := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hy
    simpa [F, dist_eq_norm, dist_comm] using
      hδ_bound n x.1 x.2 y.1 y.2 (by simpa [abs_sub_comm] using hst)
  have hcomp : IsCompact (closure (range F)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : E) M)
      (isCompact_closedBall (0 : E) M) (range F) hF_in hF_eq
  obtain ⟨G, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  let g : ℝ → E := fun t ↦ if ht : t ∈ Icc a b then G ⟨t, ht⟩ else 0
  refine ⟨φ, g, hφ, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (Icc a b).domRestrict g = G := by
      ext ⟨t, ht⟩
      dsimp [Set.domRestrict, g]
      rw [dite_eq_left ht]
    rw [hEq]
    exact G.continuous
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
    have hdist : dist (G ⟨t, ht⟩) (F (φ k) ⟨t, ht⟩) ≤ dist G (F (φ k)) :=
      BoundedContinuousFunction.dist_coe_le_dist (f := G) (g := F (φ k)) ⟨t, ht⟩
    have hlt : dist (F (φ k)) G < ε := hN k hk
    have hgt : dist (G ⟨t, ht⟩) (f (φ k) t) < ε :=
      lt_of_le_of_lt hdist (by simpa [dist_comm] using hlt)
    dsimp [g]
    rw [dite_eq_left ht]
    exact hgt

private lemma lipschitzWith_one_clamp (a b : ℝ) :
    LipschitzWith 1 (fun t : ℝ ↦ max a (min b t)) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 : |max a (min b s) - max a (min b t)| ≤ max |(a : ℝ) - a| |min b s - min b t| :=
    abs_max_sub_max_le_max a (min b s) a (min b t)
  have h2 : |min b s - min b t| ≤ max |(b : ℝ) - b| |s - t| :=
    abs_min_sub_min_le_max b s b t
  have h1' : |max a (min b s) - max a (min b t)| ≤ |min b s - min b t| := by
    simpa [sub_self, abs_zero, max_eq_right (abs_nonneg (min b s - min b t))] using h1
  have h2' : |min b s - min b t| ≤ |s - t| := by
    simpa [sub_self, abs_zero, max_eq_right (abs_nonneg (s - t))] using h2
  exact h1'.trans h2'

/-- A uniformly bounded sequence of functions into a finite-dimensional real normed space that share
a common Lipschitz constant `K` on `[a, b]` admits a subsequence converging uniformly on `[a, b]`
to a globally `K`-Lipschitz function. -/
theorem exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith {a b : ℝ} {K : ℝ≥0}
    {f : ℕ → ℝ → E}
    (hbdd : ∃ M : ℝ, ∀ n, ∀ t ∈ Icc a b, ‖f n t‖ ≤ M)
    (hlip : ∀ n, LipschitzOnWith K (f n) (Icc a b)) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → E),
      StrictMono φ ∧ LipschitzWith K g ∧
      TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop (Icc a b) := by
  by_cases hab : a ≤ b
  · have hequi : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        |s - t| < δ → ‖f n s - f n t‖ < ε := by
      intro ε hε
      refine ⟨ε / ((K : ℝ) + 1), div_pos hε (by positivity), fun n s hs t ht hst ↦ ?_⟩
      have hdist : dist (f n s) (f n t) ≤ (K : ℝ) * dist s t := (hlip n).dist_le_mul s hs t ht
      rw [dist_eq_norm, Real.dist_eq] at hdist
      calc
        ‖f n s - f n t‖ ≤ (K : ℝ) * |s - t| := hdist
        _ ≤ (K : ℝ) * (ε / ((K : ℝ) + 1)) := by
          exact mul_le_mul_of_nonneg_left hst.le (NNReal.coe_nonneg K)
        _ < ε := by
          have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hK1]
          nlinarith [NNReal.coe_nonneg K]
    obtain ⟨φ, g₀, hφ, _, hconv₀⟩ :=
      exists_subseq_tendstoUniformlyOn_Icc_of_equicontinuous hbdd hequi
    have hg₀_lip : LipschitzOnWith K g₀ (Icc a b) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
      have hs_lim : Tendsto (fun k ↦ f (φ k) s) atTop (𝓝 (g₀ s)) := hconv₀.tendsto_at hs
      have ht_lim : Tendsto (fun k ↦ f (φ k) t) atTop (𝓝 (g₀ t)) := hconv₀.tendsto_at ht
      exact le_of_tendsto (hs_lim.dist ht_lim)
        (Eventually.of_forall fun k ↦ (hlip (φ k)).dist_le_mul s hs t ht)
    let g : ℝ → E := fun t ↦ g₀ (max a (min b t))
    have hclamp_mem : ∀ t : ℝ, max a (min b t) ∈ Icc a b := fun t ↦
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hg_lip : LipschitzWith K g := by
      have hcomp := hg₀_lip.comp
        ((lipschitzWith_one_clamp a b).lipschitzOnWith (s := Set.univ))
        (fun t _ ↦ hclamp_mem t)
      simpa [g, Function.comp_def, mul_one, lipschitzOnWith_univ] using hcomp
    have hconv : TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop (Icc a b) := by
      refine hconv₀.congr_right fun t ht ↦ ?_
      have hclamp : max a (min b t) = t := by
        rw [min_eq_right ht.2, max_eq_right ht.1]
      simp [g, hclamp]
    exact ⟨φ, g, hφ, hg_lip, hconv⟩
  · have hIcc : Icc a b = ∅ := Icc_eq_empty hab
    refine ⟨id, fun _ ↦ 0, strictMono_id, LipschitzWith.const' 0, ?_⟩
    rw [hIcc]
    exact tendstoUniformlyOn_empty

end ArzelaAscoli

/-! ### Lipschitz paths, Rademacher differentiability, and integration -/

section LipschitzPaths

variable {E : Type*} [NormedAddCommGroup E]

/-- A function that is Lipschitz on `[a, b]` with `a ≤ b` is absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_of_lipschitzOnWith_Icc {a b : ℝ} {K : ℝ≥0} {f : ℝ → E}
    (hab : a ≤ b) (hf : LipschitzOnWith K f (Icc a b)) :
    AbsolutelyContinuousOnInterval f a b :=
  (uIcc_of_le hab ▸ hf).absolutelyContinuousOnInterval

variable [NormedSpace ℝ E]

/-- A function into a finite-dimensional real normed space that is Lipschitz on `[a, b]` is
differentiable at almost every point of `[a, b]`. -/
theorem ae_differentiableAt_of_lipschitzOnWith_Icc [FiniteDimensional ℝ E] {a b : ℝ} {K : ℝ≥0}
    {f : ℝ → E} (hf : LipschitzOnWith K f (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ f t := by
  by_cases hab : a ≤ b
  · rw [ae_restrict_iff' measurableSet_Icc]
    have hbv : BoundedVariationOn f (uIcc a b) :=
      (absolutelyContinuousOnInterval_of_lipschitzOnWith_Icc hab hf).boundedVariationOn
    filter_upwards [hbv.ae_differentiableAt_of_mem_uIcc] with t ht hmem
    exact ht (uIcc_of_le hab ▸ hmem)
  · simp [Icc_eq_empty hab]

/-- The derivative of a `K`-Lipschitz function on `[a, b]` has norm at most `K` almost everywhere
on `[a, b]`. -/
theorem ae_norm_deriv_le_of_lipschitzOnWith_Icc {a b : ℝ} {K : ℝ≥0} {f : ℝ → E}
    (hf : LipschitzOnWith K f (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ‖deriv f t‖ ≤ (K : ℝ) := by
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ?_
  exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hf

private lemma ae_deriv_coord_eq_coord_deriv [FiniteDimensional ℝ E] {a b : ℝ} {K : ℝ≥0}
    {f : ℝ → E} (hf : LipschitzOnWith K f (Icc a b)) (L : E →L[ℝ] ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc a b), deriv (fun r ↦ L (f r)) t = L (deriv f t) := by
  filter_upwards [ae_differentiableAt_of_lipschitzOnWith_Icc hf] with t ht
  exact (HasFDerivAt.comp_hasDerivAt t L.hasFDerivAt ht.hasDerivAt).deriv

/-- The derivative of a function into a finite-dimensional real normed space that is Lipschitz on
`[a, b]` is interval integrable on every subinterval `s..t` with `s, t ∈ [a, b]`. -/
theorem intervalIntegrable_deriv_of_lipschitzOnWith_Icc [FiniteDimensional ℝ E] {a b s t : ℝ}
    {K : ℝ≥0} {f : ℝ → E} (hf : LipschitzOnWith K f (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable (deriv f) volume s t := by
  let e := Module.finBasis ℝ E
  let L : Fin (Module.finrank ℝ E) → (E →L[ℝ] ℝ) := fun i ↦ (e.coord i).toContinuousLinearMap
  have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  have hf_st : LipschitzOnWith K f (uIcc s t) := hf.mono hsub
  have hint_coord : ∀ i, IntervalIntegrable (deriv (fun r ↦ L i (f r))) volume s t := fun i ↦
    (((L i).lipschitzWith.comp_lipschitzOnWith
      hf_st).absolutelyContinuousOnInterval).intervalIntegrable_deriv
  have hint_sum : IntervalIntegrable
      (∑ i : Fin (Module.finrank ℝ E), fun r ↦ deriv (fun u ↦ L i (f u)) r • e i)
      volume s t :=
    IntervalIntegrable.sum Finset.univ fun i _ ↦
      (hint_coord i).smul_continuousOn (g := fun _ ↦ e i) continuousOn_const
  refine hint_sum.congr_ae ?_
  have hae : ∀ᵐ r ∂volume.restrict (Icc a b), ∀ i, deriv (fun u ↦ L i (f u)) r = L i (deriv f r) :=
    ae_all_iff.mpr fun i ↦ ae_deriv_coord_eq_coord_deriv hf (L i)
  rw [ae_restrict_iff' measurableSet_Icc] at hae
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hae] with r hr hr_mem
  have hr_Icc : r ∈ Icc a b := hsub (uIoc_subset_uIcc hr_mem)
  simp only [Finset.sum_apply]
  have hterm : ∀ i, deriv (fun u ↦ L i (f u)) r • e i = (e.repr (deriv f r) i) • e i := fun i ↦ by
    rw [hr hr_Icc i]
    rfl
  simp_rw [hterm]
  exact e.sum_repr (deriv f r)

/-- Fundamental theorem of calculus for Lipschitz paths into a finite-dimensional real normed
space: if `f : ℝ → E` is Lipschitz on `[a, b]`, then `∫ r in s..t, deriv f r = f t - f s` for all
`s, t ∈ [a, b]`. -/
theorem intervalIntegral_deriv_eq_sub_of_lipschitzOnWith_Icc [FiniteDimensional ℝ E] {a b s t : ℝ}
    {K : ℝ≥0} {f : ℝ → E} (hf : LipschitzOnWith K f (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ∫ r in s..t, deriv f r = f t - f s := by
  let e := Module.finBasis ℝ E
  let L : Fin (Module.finrank ℝ E) → (E →L[ℝ] ℝ) := fun i ↦ (e.coord i).toContinuousLinearMap
  have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  have hf_st : LipschitzOnWith K f (uIcc s t) := hf.mono hsub
  have hac_coord : ∀ i, AbsolutelyContinuousOnInterval (fun r ↦ L i (f r)) s t := fun i ↦
    ((L i).lipschitzWith.comp_lipschitzOnWith hf_st).absolutelyContinuousOnInterval
  have hint_coord : ∀ i, IntervalIntegrable (fun r ↦ deriv (fun u ↦ L i (f u)) r • e i)
      volume s t := fun i ↦
    (hac_coord i).intervalIntegrable_deriv.smul_continuousOn (g := fun _ ↦ e i) continuousOn_const
  have hcongr : ∫ r in s..t, deriv f r =
      ∫ r in s..t, ∑ i, deriv (fun u ↦ L i (f u)) r • e i := by
    apply intervalIntegral.integral_congr_ae
    have hae : ∀ᵐ r ∂volume.restrict (Icc a b),
        ∀ i, deriv (fun u ↦ L i (f u)) r = L i (deriv f r) :=
      ae_all_iff.mpr fun i ↦ ae_deriv_coord_eq_coord_deriv hf (L i)
    rw [ae_restrict_iff' measurableSet_Icc] at hae
    filter_upwards [hae] with r hr hr_mem
    have hr_Icc : r ∈ Icc a b := hsub (uIoc_subset_uIcc hr_mem)
    have hterm : ∀ i, deriv (fun u ↦ L i (f u)) r • e i = (e.repr (deriv f r) i) • e i := fun i ↦ by
      rw [hr hr_Icc i]
      rfl
    simp_rw [hterm]
    exact (e.sum_repr (deriv f r)).symm
  rw [hcongr, intervalIntegral.integral_finsetSum fun i _ ↦ hint_coord i]
  simp_rw [intervalIntegral.integral_smul_const, (hac_coord _).integral_deriv_eq_sub,
    ← map_sub]
  have hsub_term : ∀ i, (L i (f t - f s)) • e i = (e.repr (f t - f s) i) • e i := fun _ ↦ rfl
  simp_rw [hsub_term]
  exact e.sum_repr (f t - f s)

/-- Scalar decrease estimate for Lipschitz functions: if `h : ℝ → ℝ` is Lipschitz on `[a, b]` and
`deriv h r ≤ -c` for almost every `r ∈ [a, b]`, then `h t - h s ≤ -c * (t - s)` for all
`s, t ∈ [a, b]` with `s ≤ t`. -/
theorem sub_le_neg_mul_of_lipschitzOnWith_Icc_of_ae_deriv_le {a b c s t : ℝ} {K : ℝ≥0}
    {h : ℝ → ℝ} (hh : LipschitzOnWith K h (Icc a b))
    (hderiv : ∀ᵐ r ∂volume.restrict (Icc a b), deriv h r ≤ -c)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    h t - h s ≤ -c * (t - s) := by
  have hftc : ∫ r in s..t, deriv h r = h t - h s :=
    intervalIntegral_deriv_eq_sub_of_lipschitzOnWith_Icc hh hs ht
  have hint : IntervalIntegrable (deriv h) volume s t :=
    intervalIntegrable_deriv_of_lipschitzOnWith_Icc hh hs ht
  have hle : ∀ᵐ r ∂volume.restrict (Icc s t), deriv h r ≤ -c :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 ht.2) hderiv
  calc
    h t - h s = ∫ r in s..t, deriv h r := hftc.symm
    _ ≤ ∫ _ in s..t, (-c) :=
      intervalIntegral.integral_mono_ae_restrict hst hint intervalIntegrable_const hle
    _ = -c * (t - s) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

end LipschitzPaths

/-! ### One-dimensional Lebesgue density theorem -/

section LebesgueDensity

/-- A point `t : ℝ` is a one-dimensional Lebesgue density point of `M ⊆ ℝ` if the proportion of
`(t - r, t + r)` occupied by `M` converges to `1` as `r ↓ 0`. -/
def IsLebesgueDensityPoint (M : Set ℝ) (t : ℝ) : Prop :=
  Tendsto (fun r : ℝ ↦ volume.real (M ∩ Ioo (t - r) (t + r)) / (2 * r)) (𝓝[>] 0) (𝓝 1)

@[simp, grind =]
theorem isLebesgueDensityPoint_iff (M : Set ℝ) (t : ℝ) :
    IsLebesgueDensityPoint M t ↔
      Tendsto (fun r : ℝ ↦ volume.real (M ∩ Ioo (t - r) (t + r)) / (2 * r)) (𝓝[>] 0) (𝓝 1) := by
  unfold IsLebesgueDensityPoint; rfl

/-- One-dimensional Lebesgue density theorem: almost every point of a subset `M ⊆ ℝ` (in
particular, of any Lebesgue measurable subset) is a Lebesgue density point of `M`. -/
theorem ae_isLebesgueDensityPoint (M : Set ℝ) :
    ∀ᵐ t ∂volume.restrict M, IsLebesgueDensityPoint M t := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) M] with t ht
  rw [isLebesgueDensityPoint_iff]
  have ht_real : Tendsto (fun r : ℝ ↦ (volume (M ∩ Metric.closedBall t r) /
      volume (Metric.closedBall t r)).toReal) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt ENNReal.toReal (1 : ENNReal) :=
      ENNReal.continuousAt_toReal (by simp)
    have hcomp := hcont.tendsto.comp ht
    simpa [Function.comp_def, ENNReal.toReal_one] using hcomp
  refine ht_real.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hIoo_eq : volume (M ∩ Ioo (t - r) (t + r)) = volume (M ∩ Metric.closedBall t r) := by
    rw [Real.closedBall_eq_Icc]
    refine measure_eq_measure_of_null_sdiff (inter_subset_inter_right M Ioo_subset_Icc_self) ?_
    have hnull : volume ({t - r} ∪ {t + r} : Set ℝ) = 0 := by
      refine le_antisymm ((measure_union_le {t - r} {t + r}).trans ?_) bot_le
      simp [measure_singleton]
    refine measure_mono_null ?_ hnull
    rintro x ⟨⟨hxM, hx_Icc⟩, hx_not⟩
    have hx_not_Ioo : x ∉ Ioo (t - r) (t + r) := fun h ↦ hx_not ⟨hxM, h⟩
    rcases eq_or_lt_of_le hx_Icc.1 with h1 | h1
    · exact Or.inl h1.symm
    · rcases eq_or_lt_of_le hx_Icc.2 with h2 | h2
      · exact Or.inr h2
      · exact (hx_not_Ioo ⟨h1, h2⟩).elim
  rw [ENNReal.toReal_div, ← hIoo_eq, Real.volume_closedBall,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * r)]
  rfl

/-- At any Lebesgue density point `t` of `M ⊆ ℝ`, there exists a sequence of nonzero real numbers
`h n → 0` such that `t + h n ∈ M` for all `n`. -/
theorem exists_seq_tendsto_zero_mem_of_isLebesgueDensityPoint {M : Set ℝ} {t : ℝ}
    (ht : IsLebesgueDensityPoint M t) :
    ∃ h : ℕ → ℝ, (∀ n, h n ≠ 0) ∧ Tendsto h atTop (𝓝 0) ∧ ∀ n, t + h n ∈ M := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < volume.real (M ∩ Ioo (t - r) (t + r)) / (2 * r) :=
    ht.eventually (Ioi_mem_nhds zero_lt_one)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₀, hr₀, hr₀_prop⟩ := hev
  let r : ℕ → ℝ := fun n ↦ r₀ / ((n : ℝ) + 2)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ div_pos hr₀ (by positivity)
  have hr_lt : ∀ n, r n < r₀ := fun n ↦ by
    dsimp [r]
    exact div_lt_self hr₀ (by linarith : (1 : ℝ) < (n : ℝ) + 2)
  have hex : ∀ n, ∃ x ∈ (M ∩ Ioo (t - r n) (t + r n)) \ {t}, True := fun n ↦ by
    have hpos_div : 0 < volume.real (M ∩ Ioo (t - r n) (t + r n)) / (2 * r n) :=
      hr₀_prop (by simpa [Real.dist_eq, abs_of_pos (hr_pos n)] using hr_lt n) (hr_pos n)
    have hpos : 0 < volume.real (M ∩ Ioo (t - r n) (t + r n)) := by
      have h2r : 0 < 2 * r n := mul_pos two_pos (hr_pos n)
      exact (div_pos_iff_of_pos_right h2r).mp hpos_div
    have hvol_ne : volume (M ∩ Ioo (t - r n) (t + r n)) ≠ 0 := fun h0 ↦ by
      simp [Measure.real, h0] at hpos
    have hsdiff_ne : volume ((M ∩ Ioo (t - r n) (t + r n)) \ {t}) ≠ 0 := by
      rwa [measure_sdiff_null (measure_singleton t)]
    have hnonempty : ((M ∩ Ioo (t - r n) (t + r n)) \ {t}).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      exact hsdiff_ne (by simp [hempty])
    obtain ⟨x, hx⟩ := hnonempty
    exact ⟨x, hx, trivial⟩
  choose x hx _ using hex
  refine ⟨fun n ↦ x n - t, ?_, ?_, ?_⟩
  · intro n
    exact sub_ne_zero.mpr (hx n).2
  · have htend : Tendsto (fun n : ℕ ↦ r₀ * ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using hinv.const_mul r₀
    refine squeeze_zero_norm (a := fun n : ℕ ↦ r₀ * ((n : ℝ) + 2)⁻¹) (fun n ↦ ?_) htend
    rw [Real.norm_eq_abs]
    have hxIoo := (hx n).1.2
    have hlt : |x n - t| < r n := abs_lt.mpr ⟨by linarith [hxIoo.1], by linarith [hxIoo.2]⟩
    simpa [r, div_eq_mul_inv] using hlt.le
  · intro n
    simpa [add_sub_cancel] using (hx n).1.1

/-- Finite measurable partition corollary of the Lebesgue density theorem (indexed by a `Finset`):
if `[a, b]` is partitioned into finitely many pairwise disjoint measurable sets `M i` (`i ∈ S`),
then almost every `t ∈ [a, b]` belongs to a unique `M i` with `i ∈ S` and is a Lebesgue density
point of that `M i`. -/
theorem ae_isLebesgueDensityPoint_of_finset_partition {ι : Type*} {S : Finset ι} {M : ι → Set ℝ}
    {a b : ℝ} (hmeas : ∀ i ∈ S, MeasurableSet (M i))
    (hdisj : (S : Set ι).PairwiseDisjoint M)
    (hcover : (⋃ i ∈ S, M i) = Icc a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      ∃! i, i ∈ S ∧ t ∈ M i ∧ IsLebesgueDensityPoint (M i) t := by
  have hrestrict : volume.restrict (Icc a b) =
      Measure.sum (fun i : S ↦ volume.restrict (M i.1)) := by
    have hUnion : (⋃ i ∈ S, M i) = ⋃ i : S, M i.1 := by
      ext t
      simp
    rw [← hcover, hUnion]
    exact Measure.restrict_iUnion
      (fun i j hij ↦ hdisj i.2 j.2 (Subtype.coe_ne_coe.mpr hij))
      (fun i ↦ hmeas i.1 i.2)
  rw [hrestrict, Measure.ae_sum_iff]
  intro ⟨i, hi⟩
  filter_upwards [ae_restrict_mem (hmeas i hi), ae_isLebesgueDensityPoint (M i)] with t ht hdens
  refine ⟨i, ⟨hi, ht, hdens⟩, ?_⟩
  rintro j ⟨hj, htj, _⟩
  by_contra hne
  exact (disjoint_left.mp (hdisj hj hi hne) htj ht).elim

/-- Finite measurable partition corollary of the Lebesgue density theorem (indexed by a `[Finite]`
type): if `[a, b]` is partitioned into finitely many pairwise disjoint measurable sets `M i`, then
almost every `t ∈ [a, b]` is a Lebesgue density point of the unique `M i` containing it. -/
theorem ae_isLebesgueDensityPoint_of_finite_partition {ι : Type*} [Finite ι] {M : ι → Set ℝ}
    {a b : ℝ} (hmeas : ∀ i, MeasurableSet (M i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (M i) (M j)))
    (hcover : (⋃ i, M i) = Icc a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      ∃! i, t ∈ M i ∧ IsLebesgueDensityPoint (M i) t := by
  have hrestrict : volume.restrict (Icc a b) = Measure.sum (fun i : ι ↦ volume.restrict (M i)) := by
    rw [← hcover]
    exact Measure.restrict_iUnion hdisj hmeas
  rw [hrestrict, Measure.ae_sum_iff]
  intro i
  filter_upwards [ae_restrict_mem (hmeas i), ae_isLebesgueDensityPoint (M i)] with t ht hdens
  refine ⟨i, ⟨ht, hdens⟩, ?_⟩
  rintro j ⟨htj, _⟩
  by_contra hne
  exact (disjoint_left.mp (hdisj hne) htj ht).elim

end LebesgueDensity

/-! ### Derivative of a finite maximum -/

section FiniteMax

/-- If finitely many real-valued functions `f i` (`i ∈ S`, `S` nonempty) all share the same value
`a` and derivative `c` at `t₀`, then their pointwise maximum `t ↦ S.sup' hS (fun i ↦ f i t)` is
differentiable at `t₀` with derivative `c`. -/
theorem hasDerivAt_finset_sup' {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {f : ι → ℝ → ℝ} {t₀ a c : ℝ}
    (hval : ∀ i ∈ S, f i t₀ = a)
    (hderiv : ∀ i ∈ S, HasDerivAt (f i) c t₀) :
    HasDerivAt (fun t ↦ S.sup' hS (fun i ↦ f i t)) c t₀ := by
  have hsup0 : S.sup' hS (fun i ↦ f i t₀) = a := by
    refine le_antisymm (Finset.sup'_le hS _ fun i hi ↦ (hval i hi).le) ?_
    exact (hval hS.choose hS.choose_spec).symm.le.trans
      (Finset.le_sup' (fun i ↦ f i t₀) hS.choose_spec)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hall : ∀ i ∈ S, ∀ᶠ t in 𝓝 t₀, ‖f i t - a - (t - t₀) • c‖ ≤ ε * ‖t - t₀‖ := by
    intro i hi
    have hli := (hasDerivAt_iff_isLittleO.mp (hderiv i hi)).bound hε
    simpa [hval i hi] using hli
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ i ∈ S, ‖f i t - a - (t - t₀) • c‖ ≤ ε * ‖t - t₀‖ :=
    (Filter.eventually_all_finset (I := S)).mpr hall
  filter_upwards [hev] with t ht
  rw [hsup0, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_le]
  constructor
  · have h1 := (abs_le.mp
      (by simpa [Real.norm_eq_abs, smul_eq_mul] using ht hS.choose hS.choose_spec)).1
    have h2 : f hS.choose t ≤ S.sup' hS (fun i ↦ f i t) :=
      Finset.le_sup' (fun i ↦ f i t) hS.choose_spec
    linarith
  · have hup : S.sup' hS (fun i ↦ f i t) ≤ a + (t - t₀) * c + ε * |t - t₀| := by
      refine Finset.sup'_le hS _ fun i hi ↦ ?_
      have h1 := (abs_le.mp (by simpa [Real.norm_eq_abs, smul_eq_mul] using ht i hi)).2
      linarith
    linarith

/-- Local neighborhood form of the derivative of a finite maximum: if `g` agrees near `t₀` with
the pointwise maximum of finitely many real-valued functions sharing the same value `a` and
derivative `c` at `t₀`, then `g` has derivative `c` at `t₀`. -/
theorem hasDerivAt_of_eventuallyEq_finset_sup' {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {t₀ a c : ℝ}
    (hval : ∀ i ∈ S, f i t₀ = a)
    (hderiv : ∀ i ∈ S, HasDerivAt (f i) c t₀)
    (hfg : g =ᶠ[𝓝 t₀] fun t ↦ S.sup' hS (fun i ↦ f i t)) :
    HasDerivAt g c t₀ :=
  (hasDerivAt_finset_sup' hS hval hderiv).congr_of_eventuallyEq hfg

end FiniteMax

end Papers.arxiv_2609_18342
