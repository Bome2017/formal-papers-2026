module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amandip Sangha, "Recovering Riemannian
   Geometry from Diffusion", arXiv:2601.17166, https://arxiv.org/abs/2601.17166. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17166.MetricRecovery
public import Papers.arxiv_2601_17166.OrnsteinUhlenbeckGenerator
public import Papers.arxiv_2601_17166.OrnsteinUhlenbeckSemigroup

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Midpoint
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Ornstein–Uhlenbeck Diffusion Semigroup, Calculus, and Metric Recovery

This module completes the multidimensional Ornstein–Uhlenbeck instantiation on
`OUSpace n := EuclideanSpace ℝ (Fin (n + 2))` equipped with the standard Gaussian measure
`ouMeasure n := stdGaussian (OUSpace n)`, built on top of `OrnsteinUhlenbeckSemigroup.lean` and
`OrnsteinUhlenbeckGenerator.lean`.

## Main declarations

* `Papers.arxiv_2601_17166.ouStronglyLocal`: strong locality of the Dirichlet form of
  `ouL2Semigroup n` on its full Dirichlet domain `inDirichletDomain (ouL2Semigroup n)`.
* `Papers.arxiv_2601_17166.ouDiffusionSemigroup`,
  `Papers.arxiv_2601_17166.ouFirstOrderDiffusionCalculus`,
  `Papers.arxiv_2601_17166.ouHasPosDefCometric`, and
  `Papers.arxiv_2601_17166.recoveredMetric_ou_inner`: full instantiation of the diffusion
  reconstruction framework and verification that `recoveredMetric` recovers the standard
  Euclidean inner product on `OUSpace n`.

## Source correspondence

* `main.tex` (`arXiv:2601.17166v1`):
  * Intended-domain witness for Assumptions 2.1–2.2 (`\label{ass:D}` and Section 2.1) and
    Theorem 4.1 on `ℝ^{n+2}` (`n + 2 ≥ 2`) with the
    standard Gaussian invariant measure.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian Manifold NNReal RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2601_17166

/-! ### 1. Dirichlet-form core approximation, weak gradients, and strong locality -/

section StrongLocality

variable {n : ℕ}

private lemma ouL2Semigroup_continuousOn (u : Lp ℝ 2 (ouMeasure n)) :
    ContinuousOn (fun t : ℝ ↦ ouL2Semigroup n t u) (Ici 0) := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbd : ∀ s ∈ Ici (0 : ℝ),
      ‖ouL2Semigroup n s u - ouL2Semigroup n t u‖ ≤ ‖ouL2Semigroup n |s - t| u - u‖ := by
    intro s hs
    rcases le_total t s with hts | hst
    · have hsub : 0 ≤ s - t := sub_nonneg.mpr hts
      rw [abs_of_nonneg hsub]
      nth_rw 1 [show s = t + (s - t) by ring]
      rw [ouL2Semigroup_add ht hsub, ContinuousLinearMap.comp_apply, ← map_sub]
      exact ouL2Semigroup_norm_le ht _
    · have hsub : 0 ≤ t - s := sub_nonneg.mpr hst
      rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      nth_rw 1 [show t = s + (t - s) by ring]
      rw [ouL2Semigroup_add hs hsub, ContinuousLinearMap.comp_apply, ← norm_neg, neg_sub, ← map_sub]
      exact ouL2Semigroup_norm_le hs _
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall hbd) ?_
  have hmaps : Tendsto (fun s : ℝ ↦ |s - t|) (𝓝[Ici (0 : ℝ)] t) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun s ↦ abs_nonneg _)
    have h0 : Tendsto (fun s : ℝ ↦ |s - t|) (𝓝 t) (𝓝 0) := by
      simpa using ((continuous_id.sub (continuous_const (y := t))).abs.tendsto t)
    exact h0.mono_left nhdsWithin_le_nhds
  exact (tendsto_iff_norm_sub_tendsto_zero.mp (ouL2Semigroup_tendsto_zero u)).comp hmaps

private lemma ouSemigroup_inner_convexOn (u : Lp ℝ 2 (ouMeasure n)) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun t ↦ ⟪ouL2Semigroup n t u, u⟫_ℝ) := by
  refine TauCeti.convexOn_of_midpoint (convex_Ici 0)
    ((ouL2Semigroup_continuousOn u).inner continuousOn_const).upperSemicontinuousOn ?_
  intro s hs t ht
  have hs2 : 0 ≤ s / 2 := by linarith [Set.mem_Ici.mp hs]
  have ht2 : 0 ≤ t / 2 := by linarith [Set.mem_Ici.mp ht]
  have hmid : midpoint ℝ s t = s / 2 + t / 2 := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]; ring
  have hs_eq : ⟪ouL2Semigroup n s u, u⟫_ℝ = ‖ouL2Semigroup n (s / 2) u‖ ^ 2 := by
    nth_rw 1 [show s = s / 2 + s / 2 by ring]
    rw [ouL2Semigroup_add hs2 hs2, ContinuousLinearMap.comp_apply, ouL2Semigroup_symm hs2,
      real_inner_self_eq_norm_sq]
  have ht_eq : ⟪ouL2Semigroup n t u, u⟫_ℝ = ‖ouL2Semigroup n (t / 2) u‖ ^ 2 := by
    nth_rw 1 [show t = t / 2 + t / 2 by ring]
    rw [ouL2Semigroup_add ht2 ht2, ContinuousLinearMap.comp_apply, ouL2Semigroup_symm ht2,
      real_inner_self_eq_norm_sq]
  have hm_eq : ⟪ouL2Semigroup n (midpoint ℝ s t) u, u⟫_ℝ =
      ⟪ouL2Semigroup n (s / 2) u, ouL2Semigroup n (t / 2) u⟫_ℝ := by
    rw [hmid, ouL2Semigroup_add hs2 ht2, ContinuousLinearMap.comp_apply, ouL2Semigroup_symm hs2,
      real_inner_comm]
  rw [hs_eq, ht_eq, hm_eq]
  have hnn : 0 ≤ ‖ouL2Semigroup n (s / 2) u - ouL2Semigroup n (t / 2) u‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hnn
  linarith

private lemma ouDirichletApprox_nonneg {t : ℝ} (ht : 0 < t) (u : Lp ℝ 2 (ouMeasure n)) :
    0 ≤ t⁻¹ * ⟪u - ouL2Semigroup n t u, u⟫_ℝ := by
  have ht2 : 0 ≤ t / 2 := by linarith
  have heq : ⟪ouL2Semigroup n t u, u⟫_ℝ = ‖ouL2Semigroup n (t / 2) u‖ ^ 2 := by
    nth_rw 1 [show t = t / 2 + t / 2 by ring]
    rw [ouL2Semigroup_add ht2 ht2, ContinuousLinearMap.comp_apply, ouL2Semigroup_symm ht2,
      real_inner_self_eq_norm_sq]
  have hle : ‖ouL2Semigroup n (t / 2) u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (ouL2Semigroup_norm_le ht2 u) 2
  rw [inner_sub_left, real_inner_self_eq_norm_sq, heq]
  exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hle)

private lemma ouDirichletApprox_antitoneOn (u : Lp ℝ 2 (ouMeasure n)) :
    AntitoneOn (fun t : ℝ ↦ t⁻¹ * ⟪u - ouL2Semigroup n t u, u⟫_ℝ) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hsec := (ouSemigroup_inner_convexOn u).secant_mono_aux2 (x := 0) (y := t₁) (z := t₂)
      Set.self_mem_Ici (le_of_lt ht₂) ht₁ hlt
    simp only [ouL2Semigroup_zero, ContinuousLinearMap.id_apply, sub_zero] at hsec
    have h1 : t₁⁻¹ * ⟪u - ouL2Semigroup n t₁ u, u⟫_ℝ =
        -((⟪ouL2Semigroup n t₁ u, u⟫_ℝ - ⟪u, u⟫_ℝ) / t₁) := by
      rw [inner_sub_left]; field_simp [ne_of_gt ht₁]; ring
    have h2 : t₂⁻¹ * ⟪u - ouL2Semigroup n t₂ u, u⟫_ℝ =
        -((⟪ouL2Semigroup n t₂ u, u⟫_ℝ - ⟪u, u⟫_ℝ) / t₂) := by
      rw [inner_sub_left]; field_simp [ne_of_gt ht₂]; ring
    dsimp only; rw [h1, h2]; linarith

private lemma ouDirichletApprox_shift_le {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (u : Lp ℝ 2 (ouMeasure n)) :
    h⁻¹ * ⟪u - ouL2Semigroup n h u, ouL2Semigroup n s u⟫_ℝ ≤
      h⁻¹ * ⟪u - ouL2Semigroup n h u, u⟫_ℝ := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [ouL2Semigroup_zero]
  · have hconv := ouSemigroup_inner_convexOn u
    have hsh_mem : s + h ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
    have h1 := hconv.secant_mono_aux2 (x := 0) (y := h) (z := s + h)
      Set.self_mem_Ici hsh_mem hh (by linarith)
    have h2 := hconv.secant_mono_aux3 (x := 0) (y := s) (z := s + h)
      Set.self_mem_Ici hsh_mem hs_pos (by linarith)
    have h12 : (⟪ouL2Semigroup n h u, u⟫_ℝ - ⟪u, u⟫_ℝ) / h ≤
        (⟪ouL2Semigroup n (s + h) u, u⟫_ℝ - ⟪ouL2Semigroup n s u, u⟫_ℝ) / h := by
      simpa [ouL2Semigroup_zero] using h1.trans h2
    have hL : h⁻¹ * ⟪u - ouL2Semigroup n h u, ouL2Semigroup n s u⟫_ℝ =
        -((⟪ouL2Semigroup n (s + h) u, u⟫_ℝ - ⟪ouL2Semigroup n s u, u⟫_ℝ) / h) := by
      rw [inner_sub_left, real_inner_comm (ouL2Semigroup n s u) u,
        ← ouL2Semigroup_symm hs, ← ContinuousLinearMap.comp_apply,
        ← ouL2Semigroup_add hs hh.le]
      field_simp [hh.ne']; ring
    have hR : h⁻¹ * ⟪u - ouL2Semigroup n h u, u⟫_ℝ =
        -((⟪ouL2Semigroup n h u, u⟫_ℝ - ⟪u, u⟫_ℝ) / h) := by
      rw [inner_sub_left]; field_simp [hh.ne']; ring
    rw [hL, hR]; linarith

private def hasOUDirichletLimit (u : Lp ℝ 2 (ouMeasure n)) : Prop :=
  ∃ L : ℝ, Tendsto (fun t : ℝ ↦ t⁻¹ * ⟪u - ouL2Semigroup n t u, u⟫_ℝ) (𝓝[>] 0) (𝓝 L)

private lemma hasOUDirichletLimit_of_inL2GeneratorDomain {u : Lp ℝ 2 (ouMeasure n)}
    (hu : inL2GeneratorDomain (ouL2Semigroup n) u) : hasOUDirichletLimit u := by
  have hinner : Tendsto (fun t : ℝ ↦ ⟪-(t⁻¹ • (ouL2Semigroup n t u - u)), u⟫_ℝ) (𝓝[>] 0)
      (𝓝 ⟪-(l2Generator (ouL2Semigroup n) u), u⟫_ℝ) :=
    ((tendsto_l2Generator hu).neg).inner tendsto_const_nhds
  refine ⟨-⟪l2Generator (ouL2Semigroup n) u, u⟫_ℝ, ?_⟩
  rw [inner_neg_left] at hinner
  refine hinner.congr fun t ↦ ?_
  rw [← smul_neg, neg_sub, real_inner_smul_left]

private lemma tendsto_nhdsGT_zero_of_antitoneOn {F : ℝ → ℝ} (hanti : AntitoneOn F (Ioi 0))
    {M : ℝ} (hbd : ∀ t > 0, F t ≤ M) :
    ∃ L : ℝ, Tendsto F (𝓝[>] 0) (𝓝 L) := by
  let L := sSup (F '' Ioi 0)
  have hne : (F '' Ioi 0).Nonempty := ⟨F 1, 1, one_pos, rfl⟩
  have hba : BddAbove (F '' Ioi 0) := ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact hbd t ht⟩
  refine ⟨L, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := (lt_csSup_iff hba hne).mp (show L - ε < L by linarith)
  filter_upwards [Ioo_mem_nhdsGT ht₀] with t ⟨ht_pos, ht_lt⟩
  have hle1 : F t₀ ≤ F t := hanti ht_pos ht₀ ht_lt.le
  have hle2 : F t ≤ L := le_csSup hba ⟨t, ht_pos, rfl⟩
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma ouDirichlet_approx_le_form {u : Lp ℝ 2 (ouMeasure n)}
    (hu : hasOUDirichletLimit u) {t : ℝ} (ht : 0 < t) :
    t⁻¹ * ⟪u - ouL2Semigroup n t u, u⟫_ℝ ≤ dirichletForm (ouL2Semigroup n) u u := by
  have hlim : Tendsto (fun s : ℝ ↦ s⁻¹ * ⟪u - ouL2Semigroup n s u, u⟫_ℝ) (𝓝[>] 0)
      (𝓝 (dirichletForm (ouL2Semigroup n) u u)) := by
    obtain ⟨L, hL⟩ := hu
    have hEq : dirichletForm (ouL2Semigroup n) u u = L := by
      rw [dirichletForm_def]; exact hL.limUnder_eq
    rwa [hEq]
  exact ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT ht] with s ⟨hs0, hst⟩
    exact ouDirichletApprox_antitoneOn u hs0 ht hst.le)

private lemma ouDirichlet_nonneg {u : Lp ℝ 2 (ouMeasure n)}
    (hu : hasOUDirichletLimit u) :
    0 ≤ dirichletForm (ouL2Semigroup n) u u :=
  (ouDirichletApprox_nonneg one_pos u).trans (ouDirichlet_approx_le_form hu one_pos)

private lemma ouDirichlet_inDomain_add {u v : Lp ℝ 2 (ouMeasure n)}
    (hu : hasOUDirichletLimit u) (hv : hasOUDirichletLimit v) :
    hasOUDirichletLimit (u + v) := by
  refine tendsto_nhdsGT_zero_of_antitoneOn (ouDirichletApprox_antitoneOn (u + v))
    (M := 2 * dirichletForm (ouL2Semigroup n) u u + 2 * dirichletForm (ouL2Semigroup n) v v)
    fun t ht ↦ ?_
  have hpar : t⁻¹ * ⟪(u + v) - ouL2Semigroup n t (u + v), u + v⟫_ℝ +
      t⁻¹ * ⟪(u - v) - ouL2Semigroup n t (u - v), u - v⟫_ℝ =
      2 * (t⁻¹ * ⟪u - ouL2Semigroup n t u, u⟫_ℝ) +
        2 * (t⁻¹ * ⟪v - ouL2Semigroup n t v, v⟫_ℝ) := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    ring
  have hnn := ouDirichletApprox_nonneg ht (u - v)
  have h1 := ouDirichlet_approx_le_form hu ht
  have h2 := ouDirichlet_approx_le_form hv ht
  linarith

private lemma ouDirichlet_inDomain_smul (c : ℝ) {u : Lp ℝ 2 (ouMeasure n)}
    (hu : hasOUDirichletLimit u) :
    hasOUDirichletLimit (c • u) := by
  obtain ⟨L, hL⟩ := hu
  refine ⟨c ^ 2 * L, ?_⟩
  have heq : (fun t : ℝ ↦ t⁻¹ * ⟪c • u - ouL2Semigroup n t (c • u), c • u⟫_ℝ) =
      fun t : ℝ ↦ c ^ 2 * (t⁻¹ * ⟪u - ouL2Semigroup n t u, u⟫_ℝ) := by
    ext t; simp only [map_smul, ← smul_sub, real_inner_smul_left, real_inner_smul_right]; ring
  rw [heq]; exact hL.const_mul (c ^ 2)

private lemma ouDirichlet_tendsto {u v : Lp ℝ 2 (ouMeasure n)}
    (hu : hasOUDirichletLimit u) (hv : hasOUDirichletLimit v) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ⟪u - ouL2Semigroup n t u, v⟫_ℝ) (𝓝[>] 0)
      (𝓝 (dirichletForm (ouL2Semigroup n) u v)) := by
  obtain ⟨L₁, hL₁⟩ := ouDirichlet_inDomain_add hu hv
  obtain ⟨L₂, hL₂⟩ := ouDirichlet_inDomain_add hu (ouDirichlet_inDomain_smul (-1) hv)
  have hpol : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * ⟪u - ouL2Semigroup n t u, v⟫_ℝ =
      (1 / 4 : ℝ) * (t⁻¹ * ⟪(u + v) - ouL2Semigroup n t (u + v), u + v⟫_ℝ -
        t⁻¹ * ⟪(u + (-1 : ℝ) • v) - ouL2Semigroup n t (u + (-1 : ℝ) • v), u + (-1 : ℝ) • v⟫_ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsym' : ⟪ouL2Semigroup n t v, u⟫_ℝ = ⟪ouL2Semigroup n t u, v⟫_ℝ := by
      rw [ouL2Semigroup_symm ht.le, real_inner_comm]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      real_inner_smul_left, real_inner_smul_right, hsym', real_inner_comm v u]
    ring
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * ⟪u - ouL2Semigroup n t u, v⟫_ℝ) (𝓝[>] 0)
      (𝓝 ((1 / 4 : ℝ) * (L₁ - L₂))) :=
    ((hL₁.sub hL₂).const_mul (1 / 4)).congr' (hpol.mono fun _ h ↦ h.symm)
  have hEq : dirichletForm (ouL2Semigroup n) u v = (1 / 4 : ℝ) * (L₁ - L₂) := by
    rw [dirichletForm_def]; exact hlim.limUnder_eq
  rwa [hEq]

private lemma ouDirichlet_symm {u v : Lp ℝ 2 (ouMeasure n)}
    (hu : hasOUDirichletLimit u) (hv : hasOUDirichletLimit v) :
    dirichletForm (ouL2Semigroup n) u v = dirichletForm (ouL2Semigroup n) v u := by
  have h1 := ouDirichlet_tendsto hu hv
  have h2 := ouDirichlet_tendsto hv hu
  have heq : (fun t : ℝ ↦ t⁻¹ * ⟪u - ouL2Semigroup n t u, v⟫_ℝ) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ t⁻¹ * ⟪v - ouL2Semigroup n t v, u⟫_ℝ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [inner_sub_left, inner_sub_left, real_inner_comm u v, ouL2Semigroup_symm ht.le,
      real_inner_comm u (ouL2Semigroup n t v)]
  exact tendsto_nhds_unique h1 (h2.congr' (heq.mono fun _ h ↦ h.symm))

private lemma ouDirichlet_add_left {u₁ u₂ v : Lp ℝ 2 (ouMeasure n)}
    (hu₁ : hasOUDirichletLimit u₁) (hu₂ : hasOUDirichletLimit u₂)
    (hv : hasOUDirichletLimit v) :
    dirichletForm (ouL2Semigroup n) (u₁ + u₂) v =
      dirichletForm (ouL2Semigroup n) u₁ v + dirichletForm (ouL2Semigroup n) u₂ v := by
  have hsum := (ouDirichlet_tendsto hu₁ hv).add (ouDirichlet_tendsto hu₂ hv)
  have hL := ouDirichlet_tendsto (ouDirichlet_inDomain_add hu₁ hu₂) hv
  have heq : ∀ t : ℝ, t⁻¹ * ⟪(u₁ + u₂) - ouL2Semigroup n t (u₁ + u₂), v⟫_ℝ =
      t⁻¹ * ⟪u₁ - ouL2Semigroup n t u₁, v⟫_ℝ + t⁻¹ * ⟪u₂ - ouL2Semigroup n t u₂, v⟫_ℝ := fun t ↦ by
    simp only [map_add, inner_add_left, inner_sub_left]; ring
  exact tendsto_nhds_unique hL (hsum.congr fun t ↦ (heq t).symm)

private lemma ouDirichlet_smul_left (c : ℝ) {u v : Lp ℝ 2 (ouMeasure n)}
    (hu : hasOUDirichletLimit u) (hv : hasOUDirichletLimit v) :
    dirichletForm (ouL2Semigroup n) (c • u) v = c * dirichletForm (ouL2Semigroup n) u v := by
  have h1 := ouDirichlet_tendsto (ouDirichlet_inDomain_smul c hu) hv
  have h2 := (ouDirichlet_tendsto hu hv).const_mul c
  have heq : ∀ t : ℝ, t⁻¹ * ⟪c • u - ouL2Semigroup n t (c • u), v⟫_ℝ =
      c * (t⁻¹ * ⟪u - ouL2Semigroup n t u, v⟫_ℝ) := fun t ↦ by
    simp only [map_smul, ← smul_sub, real_inner_smul_left]; ring
  exact tendsto_nhds_unique h1 (h2.congr fun t ↦ (heq t).symm)

private lemma ouDirichlet_sub_self {u v : Lp ℝ 2 (ouMeasure n)}
    (hu : hasOUDirichletLimit u) (hv : hasOUDirichletLimit v) :
    dirichletForm (ouL2Semigroup n) (u - v) (u - v) =
      dirichletForm (ouL2Semigroup n) u u - 2 * dirichletForm (ouL2Semigroup n) u v +
        dirichletForm (ouL2Semigroup n) v v := by
  have hnv : hasOUDirichletLimit ((-1 : ℝ) • v) := ouDirichlet_inDomain_smul (-1) hv
  have huv : u - v = u + (-1 : ℝ) • v := by rw [neg_one_smul, sub_eq_add_neg]
  rw [huv, ouDirichlet_add_left hu hnv (ouDirichlet_inDomain_add hu hnv),
    ouDirichlet_symm hu (ouDirichlet_inDomain_add hu hnv),
    ouDirichlet_add_left hu hnv hu, ouDirichlet_smul_left (-1) hv hu,
    ouDirichlet_symm hnv (ouDirichlet_inDomain_add hu hnv),
    ouDirichlet_add_left hu hnv hnv, ouDirichlet_symm hu hnv,
    ouDirichlet_smul_left (-1) hv hu, ouDirichlet_smul_left (-1) hv hnv,
    ouDirichlet_symm hv hnv, ouDirichlet_smul_left (-1) hv hv, ouDirichlet_symm hv hu]
  ring

private lemma ouDirichlet_sq_le {u v : Lp ℝ 2 (ouMeasure n)}
    (hu : hasOUDirichletLimit u) (hv : hasOUDirichletLimit v) :
    dirichletForm (ouL2Semigroup n) u v ^ 2 ≤
      dirichletForm (ouL2Semigroup n) u u * dirichletForm (ouL2Semigroup n) v v := by
  have hquad : ∀ s : ℝ, 0 ≤ dirichletForm (ouL2Semigroup n) u u +
      2 * s * dirichletForm (ouL2Semigroup n) u v +
        s ^ 2 * dirichletForm (ouL2Semigroup n) v v := by
    intro s
    have hsv := ouDirichlet_inDomain_smul s hv
    have hnn := ouDirichlet_nonneg (ouDirichlet_inDomain_add hu hsv)
    rw [ouDirichlet_add_left hu hsv (ouDirichlet_inDomain_add hu hsv),
      ouDirichlet_symm hu (ouDirichlet_inDomain_add hu hsv),
      ouDirichlet_add_left hu hsv hu, ouDirichlet_smul_left s hv hu,
      ouDirichlet_symm hsv (ouDirichlet_inDomain_add hu hsv),
      ouDirichlet_add_left hu hsv hsv, ouDirichlet_symm hu hsv,
      ouDirichlet_smul_left s hv hu, ouDirichlet_smul_left s hv hsv,
      ouDirichlet_symm hv hsv, ouDirichlet_smul_left s hv hv, ouDirichlet_symm hv hu] at hnn
    linarith
  by_cases hvv : dirichletForm (ouL2Semigroup n) v v = 0
  · have hlin : ∀ s : ℝ, 0 ≤ dirichletForm (ouL2Semigroup n) u u +
        2 * s * dirichletForm (ouL2Semigroup n) u v := fun s ↦ by
      simpa [hvv] using hquad s
    have h0 : dirichletForm (ouL2Semigroup n) u v = 0 := by
      by_contra hne
      have := hlin (-(dirichletForm (ouL2Semigroup n) u u + 1) /
        (2 * dirichletForm (ouL2Semigroup n) u v))
      have hmul : 2 * (-(dirichletForm (ouL2Semigroup n) u u + 1) /
          (2 * dirichletForm (ouL2Semigroup n) u v)) *
          dirichletForm (ouL2Semigroup n) u v = -(dirichletForm (ouL2Semigroup n) u u + 1) := by
        field_simp [hne]
      linarith
    rw [h0, hvv]; norm_num
  · have hvv_pos : 0 < dirichletForm (ouL2Semigroup n) v v :=
      lt_of_le_of_ne (ouDirichlet_nonneg hv) (Ne.symm hvv)
    have hspec := hquad (-dirichletForm (ouL2Semigroup n) u v /
      dirichletForm (ouL2Semigroup n) v v)
    have hmul : dirichletForm (ouL2Semigroup n) v v *
        (dirichletForm (ouL2Semigroup n) u u +
          2 * (-dirichletForm (ouL2Semigroup n) u v / dirichletForm (ouL2Semigroup n) v v) *
            dirichletForm (ouL2Semigroup n) u v +
          (-dirichletForm (ouL2Semigroup n) u v / dirichletForm (ouL2Semigroup n) v v) ^ 2 *
            dirichletForm (ouL2Semigroup n) v v) =
        dirichletForm (ouL2Semigroup n) u u * dirichletForm (ouL2Semigroup n) v v -
          dirichletForm (ouL2Semigroup n) u v ^ 2 := by
      field_simp [hvv]; ring
    nlinarith [mul_nonneg hvv_pos.le hspec]

private lemma ouL2Semigroup_hasDerivAt_of_inDomain {u : Lp ℝ 2 (ouMeasure n)}
    (hu : inL2GeneratorDomain (ouL2Semigroup n) u) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ ouL2Semigroup n t u)
      (ouL2Semigroup n s (l2Generator (ouL2Semigroup n) u)) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hgen := tendsto_l2Generator hu
  have hR : Tendsto (slope (fun t : ℝ ↦ ouL2Semigroup n t u) s) (𝓝[>] s)
      (𝓝 (ouL2Semigroup n s (l2Generator (ouL2Semigroup n) u))) := by
    have hcomp : Tendsto (fun t : ℝ ↦
        ouL2Semigroup n s ((t - s)⁻¹ • (ouL2Semigroup n (t - s) u - u)))
        (𝓝[>] s) (𝓝 (ouL2Semigroup n s (l2Generator (ouL2Semigroup n) u))) := by
      have hsub_tendsto : Tendsto (fun t : ℝ ↦ t - s) (𝓝[>] s) (𝓝 0) := by
        simpa [sub_self] using
          ((tendsto_id : Tendsto id (𝓝 s) (𝓝 s)).mono_left nhdsWithin_le_nhds).sub_const s
      have hshift : Tendsto (fun t : ℝ ↦ t - s) (𝓝[>] s) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℝ ↦ t - s)
          hsub_tendsto (eventually_nhdsWithin_of_forall fun t (ht : s < t) ↦ sub_pos.mpr ht)
      exact ((ouL2Semigroup n s).continuous.tendsto _).comp (hgen.comp hshift)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
    have hsub : 0 ≤ t - s := (sub_pos.mpr ht).le
    rw [slope_def_module]
    have hsem : ouL2Semigroup n t u = ouL2Semigroup n s (ouL2Semigroup n (t - s) u) := by
      calc ouL2Semigroup n t u
          = ouL2Semigroup n (s + (t - s)) u :=
            congrArg (fun r : ℝ ↦ ouL2Semigroup n r u) (by ring)
        _ = ouL2Semigroup n s (ouL2Semigroup n (t - s) u) :=
            DFunLike.congr_fun (ouL2Semigroup_add hs.le hsub) u
    rw [hsem, map_smul, map_sub]
  have hL : Tendsto (slope (fun t : ℝ ↦ ouL2Semigroup n t u) s) (𝓝[<] s)
      (𝓝 (ouL2Semigroup n s (l2Generator (ouL2Semigroup n) u))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ᶠ t in 𝓝[<] s,
        ‖slope (fun r : ℝ ↦ ouL2Semigroup n r u) s t -
            ouL2Semigroup n s (l2Generator (ouL2Semigroup n) u)‖ ≤
          ‖(s - t)⁻¹ • (ouL2Semigroup n (s - t) u - u) - l2Generator (ouL2Semigroup n) u‖ +
          ‖ouL2Semigroup n t (l2Generator (ouL2Semigroup n) u) -
            ouL2Semigroup n s (l2Generator (ouL2Semigroup n) u)‖ := by
      filter_upwards [Ioo_mem_nhdsLT hs] with t ⟨ht0, hts⟩
      have hsub : 0 < s - t := sub_pos.mpr hts
      have hsl : slope (fun r : ℝ ↦ ouL2Semigroup n r u) s t =
          ouL2Semigroup n t ((s - t)⁻¹ • (ouL2Semigroup n (s - t) u - u)) := by
        rw [slope_def_module, show t - s = -(s - t) by ring, inv_neg, neg_smul, ← smul_neg,
          neg_sub]
        have hsem : ouL2Semigroup n s u = ouL2Semigroup n t (ouL2Semigroup n (s - t) u) := by
          calc ouL2Semigroup n s u
              = ouL2Semigroup n (t + (s - t)) u :=
                congrArg (fun r : ℝ ↦ ouL2Semigroup n r u) (by ring)
            _ = ouL2Semigroup n t (ouL2Semigroup n (s - t) u) :=
                DFunLike.congr_fun (ouL2Semigroup_add ht0.le hsub.le) u
        rw [hsem, map_smul, map_sub]
      rw [hsl]
      have hcontr : ‖ouL2Semigroup n t ((s - t)⁻¹ • (ouL2Semigroup n (s - t) u - u) -
              l2Generator (ouL2Semigroup n) u)‖ ≤
          ‖(s - t)⁻¹ • (ouL2Semigroup n (s - t) u - u) - l2Generator (ouL2Semigroup n) u‖ :=
        ouL2Semigroup_norm_le ht0.le _
      have htri := norm_add_le
        (ouL2Semigroup n t ((s - t)⁻¹ • (ouL2Semigroup n (s - t) u - u) -
          l2Generator (ouL2Semigroup n) u))
        (ouL2Semigroup n t (l2Generator (ouL2Semigroup n) u) -
          ouL2Semigroup n s (l2Generator (ouL2Semigroup n) u))
      have heq : ‖ouL2Semigroup n t ((s - t)⁻¹ • (ouL2Semigroup n (s - t) u - u)) -
            ouL2Semigroup n s (l2Generator (ouL2Semigroup n) u)‖ =
          ‖ouL2Semigroup n t ((s - t)⁻¹ • (ouL2Semigroup n (s - t) u - u) -
              l2Generator (ouL2Semigroup n) u) +
            (ouL2Semigroup n t (l2Generator (ouL2Semigroup n) u) -
              ouL2Semigroup n s (l2Generator (ouL2Semigroup n) u))‖ := by
        congr 1; rw [map_sub]; abel
      linarith
    have hlim1 : Tendsto (fun t : ℝ ↦
        ‖(s - t)⁻¹ • (ouL2Semigroup n (s - t) u - u) - l2Generator (ouL2Semigroup n) u‖)
        (𝓝[<] s) (𝓝 0) := by
      have hsub_tendsto : Tendsto (fun t : ℝ ↦ s - t) (𝓝[<] s) (𝓝 0) := by
        simpa [sub_self] using
          (tendsto_const_nhds (x := s)).sub
            ((tendsto_id : Tendsto id (𝓝 s) (𝓝 s)).mono_left nhdsWithin_le_nhds)
      have hshift : Tendsto (fun t : ℝ ↦ s - t) (𝓝[<] s) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℝ ↦ s - t)
          hsub_tendsto (eventually_nhdsWithin_of_forall fun t (ht : t < s) ↦ sub_pos.mpr ht)
      exact (tendsto_iff_norm_sub_tendsto_zero.mp hgen).comp hshift
    have hlim2 : Tendsto (fun t : ℝ ↦
        ‖ouL2Semigroup n t (l2Generator (ouL2Semigroup n) u) -
          ouL2Semigroup n s (l2Generator (ouL2Semigroup n) u)‖)
        (𝓝[<] s) (𝓝 0) := by
      have hc := (ouL2Semigroup_continuousOn (l2Generator (ouL2Semigroup n) u) s hs.le).tendsto
      have hle : 𝓝[<] s ≤ 𝓝[Ici (0 : ℝ)] s :=
        nhdsWithin_le_iff.mpr (by
          filter_upwards [Ioo_mem_nhdsLT hs] with t ⟨ht0, _⟩; exact ht0.le)
      exact tendsto_iff_norm_sub_tendsto_zero.mp (hc.mono_left hle)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd ?_
    simpa using hlim1.add hlim2
  have hsup : 𝓝[≠] s = 𝓝[<] s ⊔ 𝓝[>] s := by
    rw [← nhdsWithin_union, Set.Iio_union_Ioi]
  rw [hsup]
  exact hL.sup hR

private lemma ouCore_one_sub_gen_dense (n : ℕ) (z : Lp ℝ 2 (ouMeasure n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : OUSpace n → ℝ) (hf : f ∈ ouCore n),
      ‖((ouCore_memLp hf).toLp f -
        l2Generator (ouL2Semigroup n) ((ouCore_memLp hf).toLp f)) - z‖ < ε := by
  let S : Set (Lp ℝ 2 (ouMeasure n)) :=
    {v | ∃ (f : OUSpace n → ℝ) (hf : f ∈ ouCore n),
      v = (ouCore_memLp hf).toLp f - l2Generator (ouL2Semigroup n) ((ouCore_memLp hf).toLp f)}
  let K : Submodule ℝ (Lp ℝ 2 (ouMeasure n)) := (Submodule.span ℝ S).topologicalClosure
  have hK_top : K = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro w hw
    have hw_orth : ∀ {f : OUSpace n → ℝ} (hf : f ∈ ouCore n),
        ⟪(ouCore_memLp hf).toLp f -
          l2Generator (ouL2Semigroup n) ((ouCore_memLp hf).toLp f), w⟫_ℝ = 0 := by
      intro f hf
      have hmem : (ouCore_memLp hf).toLp f -
          l2Generator (ouL2Semigroup n) ((ouCore_memLp hf).toLp f) ∈ K :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, hf, rfl⟩)
      exact hw _ hmem
    have hu_orth : ∀ {f : OUSpace n → ℝ} (hf : f ∈ ouCore n),
        ⟪w, (ouCore_memLp hf).toLp f⟫_ℝ = 0 := by
      intro f hf
      let u := (ouCore_memLp hf).toLp f
      let φ : ℝ → ℝ := fun s ↦ Real.exp (-s) * ⟪w, ouL2Semigroup n s u⟫_ℝ
      have hφ_cont : ContinuousOn φ (Ici 0) :=
        (Real.continuous_exp.comp continuous_neg).continuousOn.mul
          (continuousOn_const.inner (ouL2Semigroup_continuousOn u))
      have hφ_deriv : ∀ s > 0, HasDerivAt φ 0 s := by
        intro s hs
        have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
          simpa using (hasDerivAt_neg s).exp
        have hd2 : HasDerivAt (fun t : ℝ ↦ ⟪w, ouL2Semigroup n t u⟫_ℝ)
            ⟪w, ouL2Semigroup n s (l2Generator (ouL2Semigroup n) u)⟫_ℝ s :=
          (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt s
            (ouL2Semigroup_hasDerivAt_of_inDomain (ouCore_inDomain hf) hs)
        have hPsu_eq : ouL2Semigroup n s u =
            (ouCore_memLp (ouCore_semigroup hs.le hf)).toLp (ouSemigroup n s f) := by
          apply Lp.ext
          exact (ouL2Semigroup_ae_eq hs.le (ouCore_memLp hf)).trans
            (ouCore_memLp (ouCore_semigroup hs.le hf)).coeFn_toLp.symm
        have hLcomm : ouL2Semigroup n s (l2Generator (ouL2Semigroup n) u) =
            l2Generator (ouL2Semigroup n) (ouL2Semigroup n s u) := by
          refine (l2Generator_eq_of_tendsto ?_).symm
          have hcomp := ((ouL2Semigroup n s).continuous.tendsto _).comp
            (tendsto_l2Generator (ouCore_inDomain hf))
          refine hcomp.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          dsimp only [Function.comp_apply]
          rw [map_smul, map_sub]
          congr 2
          calc ouL2Semigroup n s (ouL2Semigroup n t ((ouCore_memLp hf).toLp f))
              = ouL2Semigroup n (s + t) u :=
                (DFunLike.congr_fun (ouL2Semigroup_add hs.le ht.le) u).symm
            _ = ouL2Semigroup n (t + s) u :=
                congrArg (fun r : ℝ ↦ ouL2Semigroup n r u) (add_comm s t)
            _ = ouL2Semigroup n t (ouL2Semigroup n s u) :=
                DFunLike.congr_fun (ouL2Semigroup_add ht.le hs.le) u
        have h0 : ⟪ouL2Semigroup n s u - l2Generator (ouL2Semigroup n) (ouL2Semigroup n s u),
            w⟫_ℝ = 0 := by
          rw [hPsu_eq]; exact hw_orth (ouCore_semigroup hs.le hf)
        have hval : -Real.exp (-s) * ⟪w, ouL2Semigroup n s u⟫_ℝ +
            Real.exp (-s) * ⟪w, ouL2Semigroup n s (l2Generator (ouL2Semigroup n) u)⟫_ℝ = 0 := by
          rw [hLcomm]
          rw [inner_sub_left] at h0
          rw [real_inner_comm w (ouL2Semigroup n s u),
            real_inner_comm w (l2Generator (ouL2Semigroup n) (ouL2Semigroup n s u))] at h0
          have hfac : -Real.exp (-s) * ⟪w, ouL2Semigroup n s u⟫_ℝ +
              Real.exp (-s) * ⟪w, l2Generator (ouL2Semigroup n) (ouL2Semigroup n s u)⟫_ℝ =
              -Real.exp (-s) * (⟪w, ouL2Semigroup n s u⟫_ℝ -
                ⟪w, l2Generator (ouL2Semigroup n) (ouL2Semigroup n s u)⟫_ℝ) := by ring
          rw [hfac, h0, mul_zero]
        have hmul := hd1.mul hd2
        rw [hval] at hmul
        exact hmul
      have hφ_const : ∀ s > 0, φ s = φ 1 := fun s hs ↦
        isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
          (fun t ht ↦ (hφ_deriv t ht).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ (hφ_deriv t ht).deriv) hs one_pos
      have hφ_zero : φ 0 = φ 1 := by
        have hlim0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) :=
          (hφ_cont 0 Set.self_mem_Ici).tendsto.mono_left
            (nhdsWithin_mono 0 (fun _ hx ↦ le_of_lt hx))
        have hlim1 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 1)) :=
          tendsto_const_nhds.congr'
            (eventually_nhdsWithin_of_forall fun s hs ↦ (hφ_const s hs).symm)
        exact tendsto_nhds_unique hlim0 hlim1
      have hφ_lim : Tendsto φ atTop (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (g := fun s : ℝ ↦ Real.exp (-s) * (‖w‖ * ‖u‖))
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
          rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (ouL2Semigroup_norm_le hs u) (norm_nonneg w)))
            (Real.exp_pos _).le
        · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).mul_const (‖w‖ * ‖u‖)
      have hφ1_zero : φ 1 = 0 := by
        have hlim1 : Tendsto φ atTop (𝓝 (φ 1)) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs; exact (hφ_const s hs).symm)
        exact tendsto_nhds_unique hlim1 hφ_lim
      have hφ0 : φ 0 = ⟪w, u⟫_ℝ := by simp [φ, ouL2Semigroup_zero]
      linarith
    have hw0 : ‖w‖ ^ 2 = 0 := by
      have hcl : IsClosed {v : Lp ℝ 2 (ouMeasure n) | ⟪w, v⟫_ℝ = 0} :=
        isClosed_eq ((innerSL ℝ w).continuous) continuous_const
      have hsub : Set.range (fun f : ouCore n ↦ (ouCore_memLp f.2).toLp f.1) ⊆
          {v : Lp ℝ 2 (ouMeasure n) | ⟪w, v⟫_ℝ = 0} := by
        rintro _ ⟨⟨f, hf⟩, rfl⟩; exact hu_orth hf
      have hww : ⟪w, w⟫_ℝ = 0 :=
        (hcl.closure_subset_iff.mpr hsub) (by rw [(ouCore_dense_l2 n).closure_eq]; trivial)
      rwa [real_inner_self_eq_norm_sq] at hww
    exact (Submodule.mem_bot ℝ).mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp hw0))
  have hz_mem : z ∈ closure (Submodule.span ℝ S : Set (Lp ℝ 2 (ouMeasure n))) := by
    change z ∈ (K : Set (Lp ℝ 2 (ouMeasure n))); rw [hK_top]; trivial
  obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hz_mem ε hε
  have hS_sub : ∀ y ∈ Submodule.span ℝ S, y ∈ S := by
    intro y hy
    refine Submodule.span_induction (p := fun v _ ↦ v ∈ S) (fun _ h ↦ h) ?_ ?_ ?_ hy
    · refine ⟨0, ouCore_const 0, ?_⟩
      have h0 : (ouCore_memLp (ouCore_const (n := n) 0)).toLp 0 = 0 := by
        apply Lp.ext; exact (ouCore_memLp (ouCore_const (n := n) 0)).coeFn_toLp.trans
          (Lp.coeFn_zero ℝ 2 (ouMeasure n)).symm
      have hL0 : l2Generator (ouL2Semigroup n) 0 = 0 :=
        l2Generator_eq_of_tendsto (by simp)
      rw [h0, hL0, sub_zero]
    · rintro _ _ _ _ ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
      refine ⟨f₁ + f₂, ouCore_add hf₁ hf₂, ?_⟩
      have hadd : (ouCore_memLp (ouCore_add hf₁ hf₂)).toLp (f₁ + f₂) =
          (ouCore_memLp hf₁).toLp f₁ + (ouCore_memLp hf₂).toLp f₂ := by
        apply Lp.ext
        filter_upwards [(ouCore_memLp (ouCore_add hf₁ hf₂)).coeFn_toLp,
          Lp.coeFn_add ((ouCore_memLp hf₁).toLp f₁) ((ouCore_memLp hf₂).toLp f₂),
          (ouCore_memLp hf₁).coeFn_toLp, (ouCore_memLp hf₂).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
      have hLadd : l2Generator (ouL2Semigroup n)
            ((ouCore_memLp hf₁).toLp f₁ + (ouCore_memLp hf₂).toLp f₂) =
          l2Generator (ouL2Semigroup n) ((ouCore_memLp hf₁).toLp f₁) +
          l2Generator (ouL2Semigroup n) ((ouCore_memLp hf₂).toLp f₂) := by
        refine l2Generator_eq_of_tendsto ?_
        have hlim := (tendsto_l2Generator (ouCore_inDomain hf₁)).add
          (tendsto_l2Generator (ouCore_inDomain hf₂))
        refine hlim.congr fun t ↦ ?_
        rw [map_add, add_sub_add_comm, smul_add]
      rw [hadd, hLadd]; abel
    · rintro c _ _ ⟨f, hf, rfl⟩
      refine ⟨c • f, ouCore_smul c hf, ?_⟩
      have hsm : (ouCore_memLp (ouCore_smul c hf)).toLp (c • f) =
          c • (ouCore_memLp hf).toLp f := by
        apply Lp.ext
        filter_upwards [(ouCore_memLp (ouCore_smul c hf)).coeFn_toLp,
          Lp.coeFn_smul c ((ouCore_memLp hf).toLp f),
          (ouCore_memLp hf).coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3]
      have hLsm : l2Generator (ouL2Semigroup n) (c • (ouCore_memLp hf).toLp f) =
          c • l2Generator (ouL2Semigroup n) ((ouCore_memLp hf).toLp f) := by
        refine l2Generator_eq_of_tendsto ?_
        have hlim := (tendsto_l2Generator (ouCore_inDomain hf)).const_smul c
        refine hlim.congr fun t ↦ ?_
        rw [map_smul, ← smul_sub, smul_comm]
      rw [hsm, hLsm, ← smul_sub]
  obtain ⟨f, hf, rfl⟩ := hS_sub y hy_span
  rw [dist_eq_norm, norm_sub_rev] at hy_dist
  exact ⟨f, hf, hy_dist⟩

private lemma exists_ouCore_approx_dirichlet {w : Lp ℝ 2 (ouMeasure n)}
    (hw : hasOUDirichletLimit w) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : OUSpace n → ℝ) (hf : f ∈ ouCore n),
      ‖(ouCore_memLp hf).toLp f - w‖ < ε ∧
        dirichletForm (ouL2Semigroup n) ((ouCore_memLp hf).toLp f - w)
          ((ouCore_memLp hf).toLp f - w) < ε := by
  have havg_tendsto : ∀ {g : ℝ → Lp ℝ 2 (ouMeasure n)} {a : ℝ}, 0 ≤ a →
      ContinuousOn g (Ici 0) →
      Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ s in a..(a + t), g s) (𝓝[>] 0) (𝓝 (g a)) := by
    intro g a ha hg
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro δ hδ
    have hca := Metric.tendsto_nhds.mp (hg a ha).tendsto (δ / 2) (by linarith)
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hca
    obtain ⟨r, hr, hball⟩ := hca
    filter_upwards [Ioo_mem_nhdsGT hr] with t ⟨ht0, htr⟩
    have hint : IntervalIntegrable g volume a (a + t) :=
      (hg.mono fun s hs ↦ by
        rw [Set.uIcc_of_le (by linarith : a ≤ a + t)] at hs
        exact le_trans ha hs.1).intervalIntegrable
    have heq : t⁻¹ • (∫ s in a..(a + t), g s) - g a =
        t⁻¹ • ∫ s in a..(a + t), (g s - g a) := by
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
        intervalIntegral.integral_const, smul_sub, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ ht0.ne', one_smul]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), heq, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    have hle : ‖∫ s in a..(a + t), (g s - g a)‖ ≤ (δ / 2) * |(a + t) - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [Set.uIoc_of_le (by linarith : a ≤ a + t)] at hs
      have hdist : s ∈ Metric.ball a r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hs.1])]; linarith [hs.2]
      have hlt : dist (g s) (g a) < δ / 2 := hball ⟨hdist, le_trans ha hs.1.le⟩
      exact le_of_lt (by rwa [dist_eq_norm] at hlt)
    rw [add_sub_cancel_left, abs_of_pos ht0] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht0.le)
    rw [show t⁻¹ * (δ / 2 * t) = δ / 2 by field_simp [ht0.ne']] at hmul
    linarith
  have hcesaro : ∀ {h : ℝ}, 0 < h →
      let wh : Lp ℝ 2 (ouMeasure n) := h⁻¹ • ∫ s in (0 : ℝ)..h, ouL2Semigroup n s w
      inL2GeneratorDomain (ouL2Semigroup n) wh ∧
        l2Generator (ouL2Semigroup n) wh = h⁻¹ • (ouL2Semigroup n h w - w) ∧
        dirichletForm (ouL2Semigroup n) (w - wh) (w - wh) ≤
          dirichletForm (ouL2Semigroup n) w w - h⁻¹ * ⟪w - ouL2Semigroup n h w, w⟫_ℝ := by
    intro h hh wh
    have hcont := ouL2Semigroup_continuousOn w
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • (ouL2Semigroup n t wh - wh)) (𝓝[>] 0)
        (𝓝 (h⁻¹ • (ouL2Semigroup n h w - w))) := by
      have h1 := havg_tendsto hh.le hcont
      have h2 := havg_tendsto le_rfl hcont
      have hcomb := (h1.sub h2).const_smul h⁻¹
      simp only [zero_add, ouL2Semigroup_zero, ContinuousLinearMap.id_apply] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hint : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
          IntervalIntegrable (fun s : ℝ ↦ ouL2Semigroup n s w) volume a b := fun ha hab ↦
        (hcont.mono fun s hs ↦ by
          rw [Set.uIcc_of_le hab] at hs; exact le_trans ha hs.1).intervalIntegrable
      have hP : ouL2Semigroup n t (∫ s in (0 : ℝ)..h, ouL2Semigroup n s w) =
          ∫ s in t..(t + h), ouL2Semigroup n s w := by
        rw [← (ouL2Semigroup n t).intervalIntegral_comp_comm (hint le_rfl hh.le)]
        have hcongr : ∫ s in (0 : ℝ)..h, ouL2Semigroup n t (ouL2Semigroup n s w) =
            ∫ s in (0 : ℝ)..h, ouL2Semigroup n (t + s) w := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le hh.le] at hs
          rw [ouL2Semigroup_add ht.le hs.1, ContinuousLinearMap.comp_apply]
        rw [hcongr]
        simpa [add_comm] using
          (intervalIntegral.integral_comp_add_left (fun s ↦ ouL2Semigroup n s w) t
            (a := 0) (b := h))
      have hdiff : (∫ s in t..(t + h), ouL2Semigroup n s w) -
            (∫ s in (0 : ℝ)..h, ouL2Semigroup n s w) =
          (∫ s in h..(h + t), ouL2Semigroup n s w) -
            (∫ s in (0 : ℝ)..t, ouL2Semigroup n s w) := by
        have hA := intervalIntegral.integral_add_adjacent_intervals
          (hint le_rfl ht.le) (hint ht.le (by linarith : t ≤ t + h))
        have hB := intervalIntegral.integral_add_adjacent_intervals
          (hint le_rfl hh.le) (hint hh.le (by linarith : h ≤ h + t))
        rw [show t + h = h + t by ring] at hA
        rw [← sub_eq_zero]
        have hAB : (∫ s in (0 : ℝ)..t, ouL2Semigroup n s w) +
              (∫ s in t..(h + t), ouL2Semigroup n s w) =
            (∫ s in (0 : ℝ)..h, ouL2Semigroup n s w) +
              (∫ s in h..(h + t), ouL2Semigroup n s w) := hA.trans hB.symm
        rw [show t + h = h + t by ring]
        calc (∫ s in t..(h + t), ouL2Semigroup n s w) -
              (∫ s in (0 : ℝ)..h, ouL2Semigroup n s w) -
              ((∫ s in h..(h + t), ouL2Semigroup n s w) -
                (∫ s in (0 : ℝ)..t, ouL2Semigroup n s w))
            = ((∫ s in (0 : ℝ)..t, ouL2Semigroup n s w) +
                (∫ s in t..(h + t), ouL2Semigroup n s w)) -
              ((∫ s in (0 : ℝ)..h, ouL2Semigroup n s w) +
                (∫ s in h..(h + t), ouL2Semigroup n s w)) := by abel
          _ = 0 := sub_eq_zero.mpr hAB
      dsimp only [wh]
      rw [map_smul, hP, ← smul_sub, ← smul_sub, hdiff, smul_comm]
    have hdom : inL2GeneratorDomain (ouL2Semigroup n) wh :=
      (inL2GeneratorDomain_def _ _).mpr ⟨_, hlim⟩
    have hgen : l2Generator (ouL2Semigroup n) wh = h⁻¹ • (ouL2Semigroup n h w - w) :=
      l2Generator_eq_of_tendsto hlim
    have hEw : dirichletForm (ouL2Semigroup n) wh w = h⁻¹ * ⟪w - ouL2Semigroup n h w, w⟫_ℝ := by
      rw [(dirichletForm_eq_neg_inner_l2Generator hdom w).2, hgen, real_inner_smul_left,
        ← mul_neg, ← inner_neg_left, neg_sub]
    have hEwh : dirichletForm (ouL2Semigroup n) wh wh ≤ h⁻¹ * ⟪w - ouL2Semigroup n h w, w⟫_ℝ := by
      rw [(dirichletForm_eq_neg_inner_l2Generator hdom wh).2, hgen, real_inner_smul_left,
        ← mul_neg, ← inner_neg_left, neg_sub]
      dsimp only [wh]
      have hint : IntervalIntegrable (fun s : ℝ ↦ ouL2Semigroup n s w) volume 0 h :=
        (hcont.mono fun s hs ↦ by rw [Set.uIcc_of_le hh.le] at hs; exact hs.1).intervalIntegrable
      have hcomm : ⟪w - ouL2Semigroup n h w, ∫ s in (0 : ℝ)..h, ouL2Semigroup n s w⟫_ℝ =
          ∫ s in (0 : ℝ)..h, ⟪w - ouL2Semigroup n h w, ouL2Semigroup n s w⟫_ℝ :=
        ((innerSL ℝ (w - ouL2Semigroup n h w)).intervalIntegral_comp_comm hint).symm
      rw [real_inner_smul_right, hcomm, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      have hle_int : ∫ s in (0 : ℝ)..h,
            h⁻¹ * (h⁻¹ * ⟪w - ouL2Semigroup n h w, ouL2Semigroup n s w⟫_ℝ) ≤
          ∫ _ in (0 : ℝ)..h, h⁻¹ * (h⁻¹ * ⟪w - ouL2Semigroup n h w, w⟫_ℝ) := by
        refine intervalIntegral.integral_mono_on hh.le ?_ intervalIntegrable_const fun s hs ↦ ?_
        · exact ((continuousOn_const.inner (hcont.mono fun r hr ↦ by
            rw [Set.uIcc_of_le hh.le] at hr; exact hr.1)).intervalIntegrable.const_mul
            h⁻¹).const_mul h⁻¹
        · exact mul_le_mul_of_nonneg_left (ouDirichletApprox_shift_le hs.1 hh w)
            (inv_nonneg.mpr hh.le)
      refine hle_int.trans_eq ?_
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [hh.ne']
    have hwh_lim := hasOUDirichletLimit_of_inL2GeneratorDomain hdom
    have hsub := ouDirichlet_sub_self hw hwh_lim
    rw [ouDirichlet_symm hw hwh_lim, hEw] at hsub
    exact ⟨hdom, hgen, by linarith⟩
  have h1_lim : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (∫ s in (0 : ℝ)..h, ouL2Semigroup n s w) - w‖)
      (𝓝[>] 0) (𝓝 0) := by
    have h0 := havg_tendsto le_rfl (ouL2Semigroup_continuousOn w)
    simp only [zero_add, ouL2Semigroup_zero, ContinuousLinearMap.id_apply] at h0
    exact tendsto_iff_norm_sub_tendsto_zero.mp h0
  have h2_lim : Tendsto (fun h : ℝ ↦
      dirichletForm (ouL2Semigroup n) w w - h⁻¹ * ⟪w - ouL2Semigroup n h w, w⟫_ℝ)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := dirichletForm (ouL2Semigroup n) w w)).sub
      (ouDirichlet_tendsto hw hw)
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0,
      0 < h ∧ ‖h⁻¹ • (∫ s in (0 : ℝ)..h, ouL2Semigroup n s w) - w‖ < ε / 2 ∧
        dirichletForm (ouL2Semigroup n) w w - h⁻¹ * ⟪w - ouL2Semigroup n h w, w⟫_ℝ < ε / 4 :=
    Filter.Eventually.and self_mem_nhdsWithin
      (Filter.Eventually.and (h1_lim.eventually (gt_mem_nhds (by linarith)))
        (h2_lim.eventually (gt_mem_nhds (by linarith))))
  obtain ⟨h, hh0, hwh_norm, hwh_E⟩ := hev.exists
  set wh := h⁻¹ • ∫ s in (0 : ℝ)..h, ouL2Semigroup n s w
  obtain ⟨hwh_dom, _, hwh_E_le⟩ := hcesaro hh0
  set δ := min (ε / 2) (Real.sqrt (ε / 4))
  have hδ : 0 < δ := lt_min (by linarith) (Real.sqrt_pos.mpr (by linarith))
  obtain ⟨f, hf, happrox⟩ := ouCore_one_sub_gen_dense n (wh - l2Generator (ouL2Semigroup n) wh) hδ
  set u := (ouCore_memLp hf).toLp f
  have hz_lim : Tendsto (fun t : ℝ ↦ t⁻¹ • (ouL2Semigroup n t (u - wh) - (u - wh))) (𝓝[>] 0)
      (𝓝 (l2Generator (ouL2Semigroup n) u - l2Generator (ouL2Semigroup n) wh)) := by
    have hlim := (tendsto_l2Generator (ouCore_inDomain hf)).sub (tendsto_l2Generator hwh_dom)
    refine hlim.congr fun t ↦ ?_
    dsimp only [u, wh]
    rw [map_sub, ← smul_sub]
    congr 1; abel
  have hz_dom : inL2GeneratorDomain (ouL2Semigroup n) (u - wh) :=
    (inL2GeneratorDomain_def _ _).mpr ⟨_, hz_lim⟩
  have hz_gen : l2Generator (ouL2Semigroup n) (u - wh) =
      l2Generator (ouL2Semigroup n) u - l2Generator (ouL2Semigroup n) wh :=
    l2Generator_eq_of_tendsto hz_lim
  have hz_id : ‖u - wh‖ ^ 2 + dirichletForm (ouL2Semigroup n) (u - wh) (u - wh) ≤
      ‖(u - l2Generator (ouL2Semigroup n) u) - (wh - l2Generator (ouL2Semigroup n) wh)‖ *
        ‖u - wh‖ := by
    have hE := (dirichletForm_eq_neg_inner_l2Generator hz_dom (u - wh)).2
    have hre : (u - wh) - l2Generator (ouL2Semigroup n) (u - wh) =
        (u - l2Generator (ouL2Semigroup n) u) - (wh - l2Generator (ouL2Semigroup n) wh) := by
      rw [hz_gen]; abel
    calc ‖u - wh‖ ^ 2 + dirichletForm (ouL2Semigroup n) (u - wh) (u - wh)
        = ⟪(u - wh) - l2Generator (ouL2Semigroup n) (u - wh), u - wh⟫_ℝ := by
          rw [inner_sub_left, real_inner_self_eq_norm_sq, hE]; ring
      _ = ⟪(u - l2Generator (ouL2Semigroup n) u) - (wh - l2Generator (ouL2Semigroup n) wh),
            u - wh⟫_ℝ := by rw [hre]
      _ ≤ ‖(u - l2Generator (ouL2Semigroup n) u) - (wh - l2Generator (ouL2Semigroup n) wh)‖ *
            ‖u - wh‖ := real_inner_le_norm _ _
  have hz_hl := hasOUDirichletLimit_of_inL2GeneratorDomain hz_dom
  have hEz_nn := ouDirichlet_nonneg hz_hl
  have hz_norm_le : ‖u - wh‖ ≤
      ‖(u - l2Generator (ouL2Semigroup n) u) - (wh - l2Generator (ouL2Semigroup n) wh)‖ := by
    by_cases h0 : ‖u - wh‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖u - wh‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hz_norm : ‖u - wh‖ < ε / 2 := hz_norm_le.trans_lt (happrox.trans_le (min_le_left _ _))
  have hz_E : dirichletForm (ouL2Semigroup n) (u - wh) (u - wh) < ε / 4 := by
    have hlt_sq : ‖(u - l2Generator (ouL2Semigroup n) u) -
        (wh - l2Generator (ouL2Semigroup n) wh)‖ < Real.sqrt (ε / 4) :=
      happrox.trans_le (min_le_right _ _)
    have hsq : ‖(u - l2Generator (ouL2Semigroup n) u) -
        (wh - l2Generator (ouL2Semigroup n) wh)‖ ^ 2 < ε / 4 := by
      calc _ < Real.sqrt (ε / 4) ^ 2 :=
            pow_lt_pow_left₀ hlt_sq (norm_nonneg _) (by norm_num)
        _ = ε / 4 := Real.sq_sqrt (by linarith)
    nlinarith [sq_nonneg ‖u - wh‖, mul_le_mul_of_nonneg_left hz_norm_le (norm_nonneg (u - wh))]
  refine ⟨f, hf, ?_, ?_⟩
  · calc ‖u - w‖ = ‖(u - wh) + (wh - w)‖ := by congr 1; abel
      _ ≤ ‖u - wh‖ + ‖wh - w‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hz_norm hwh_norm
      _ = ε := by ring
  · have hwh_hl := hasOUDirichletLimit_of_inL2GeneratorDomain hwh_dom
    have hwh_w_hl : hasOUDirichletLimit (wh - w) := by
      simpa [sub_eq_add_neg] using
        ouDirichlet_inDomain_add hwh_hl (ouDirichlet_inDomain_smul (-1) hw)
    have hwh_w_E : dirichletForm (ouL2Semigroup n) (wh - w) (wh - w) < ε / 4 := by
      have heq : wh - w = (-1 : ℝ) • (w - wh) := by rw [neg_one_smul, neg_sub]
      have hw_wh_hl : hasOUDirichletLimit (w - wh) := by
        simpa [sub_eq_add_neg] using
          ouDirichlet_inDomain_add hw (ouDirichlet_inDomain_smul (-1) hwh_hl)
      rw [heq, ouDirichlet_smul_left (-1) hw_wh_hl (ouDirichlet_inDomain_smul (-1) hw_wh_hl),
        ouDirichlet_symm hw_wh_hl (ouDirichlet_inDomain_smul (-1) hw_wh_hl),
        ouDirichlet_smul_left (-1) hw_wh_hl hw_wh_hl]
      linarith
    have htri : dirichletForm (ouL2Semigroup n) (u - w) (u - w) ≤
        2 * dirichletForm (ouL2Semigroup n) (u - wh) (u - wh) +
          2 * dirichletForm (ouL2Semigroup n) (wh - w) (wh - w) := by
      have hsplit : u - w = (u - wh) + (wh - w) := by abel
      have h1 := ouDirichlet_sub_self hz_hl hwh_w_hl
      have h2 := ouDirichlet_add_left hz_hl hwh_w_hl (ouDirichlet_inDomain_add hz_hl hwh_w_hl)
      rw [ouDirichlet_symm hz_hl (ouDirichlet_inDomain_add hz_hl hwh_w_hl),
        ouDirichlet_add_left hz_hl hwh_w_hl hz_hl,
        ouDirichlet_symm hwh_w_hl (ouDirichlet_inDomain_add hz_hl hwh_w_hl),
        ouDirichlet_add_left hz_hl hwh_w_hl hwh_w_hl,
        ouDirichlet_symm hwh_w_hl hz_hl] at h2
      have hsub_eq : u - wh - (wh - w) = (u - wh) + (-1 : ℝ) • (wh - w) := by
        rw [neg_one_smul, sub_eq_add_neg]
      have hnn' : 0 ≤ dirichletForm (ouL2Semigroup n) (u - wh - (wh - w)) (u - wh - (wh - w)) := by
        rw [hsub_eq]
        exact ouDirichlet_nonneg (ouDirichlet_inDomain_add hz_hl
          (ouDirichlet_inDomain_smul (-1) hwh_w_hl))
      rw [hsplit, h2]; linarith
    linarith

private lemma ouCore_gradient_memLp {f : OUSpace n → ℝ} (hf : f ∈ ouCore n) :
    MemLp (gradient f) 2 (ouMeasure n) := by
  have hcont : Continuous (gradient f) :=
    ((mem_ouCore_iff.mp hf).1.gradient_right (m := ∞) (by simp)).continuous
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  obtain ⟨C₁, N₁, hC₁, hbd₁⟩ := (mem_ouCore_iff.mp hf).2 1
  refine ((polyBound_integrable_ou n (2 * N₁)).const_mul (C₁ ^ 2)).mono'
    ((hcont.norm).pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have h1 := hbd₁ x; rw [norm_iteratedFDeriv_one, ← TauCeti.norm_gradient_eq_norm_fderiv] at h1
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc ‖gradient f x‖ ^ 2 ≤ (C₁ * (1 + ‖x‖) ^ N₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = C₁ ^ 2 * (1 + ‖x‖) ^ (2 * N₁) := by rw [mul_pow, ← pow_mul, mul_comm N₁ 2]

private lemma exists_ouWeakGrad {u : Lp ℝ 2 (ouMeasure n)} (hu : hasOUDirichletLimit u) :
    ∃ Du : Lp (OUSpace n) 2 (ouMeasure n),
      (∀ (f : OUSpace n → ℝ) (hf : f ∈ ouCore n),
        dirichletForm (ouL2Semigroup n) u ((ouCore_memLp hf).toLp f) =
          ⟪Du, (ouCore_gradient_memLp hf).toLp (gradient f)⟫_ℝ) ∧
      (∀ (v : Lp ℝ 2 (ouMeasure n)) (_hv : hasOUDirichletLimit v)
          (Dv : Lp (OUSpace n) 2 (ouMeasure n)),
        (∀ (g : OUSpace n → ℝ) (hg : g ∈ ouCore n),
          dirichletForm (ouL2Semigroup n) v ((ouCore_memLp hg).toLp g) =
            ⟪Dv, (ouCore_gradient_memLp hg).toLp (gradient g)⟫_ℝ) →
        dirichletForm (ouL2Semigroup n) u v = ⟪Du, Dv⟫_ℝ) ∧
      (∀ (φ : OUSpace n → ℝ) (_ : φ ∈ ouCore n) (i : Fin (n + 2)),
        ∫ x, ⟪(Du : OUSpace n → OUSpace n) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ * φ x
            ∂(ouMeasure n) =
          -∫ x, (u : OUSpace n → ℝ) x *
            (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) - x i * φ x) ∂(ouMeasure n)) := by
  have hseq : ∀ k : ℕ, ∃ (f : OUSpace n → ℝ) (hf : f ∈ ouCore n),
      ‖(ouCore_memLp hf).toLp f - u‖ < ((k : ℝ) + 1)⁻¹ ∧
        dirichletForm (ouL2Semigroup n) ((ouCore_memLp hf).toLp f - u)
          ((ouCore_memLp hf).toLp f - u) < ((k : ℝ) + 1)⁻¹ :=
    fun k ↦ exists_ouCore_approx_dirichlet hu (inv_pos.mpr (by positivity))
  choose f hf hnorm_k hE_k using hseq
  let uk : ℕ → Lp ℝ 2 (ouMeasure n) := fun k ↦ (ouCore_memLp (hf k)).toLp (f k)
  let Dk : ℕ → Lp (OUSpace n) 2 (ouMeasure n) :=
    fun k ↦ (ouCore_gradient_memLp (hf k)).toLp (gradient (f k))
  have huk_dom : ∀ k, hasOUDirichletLimit (uk k) :=
    fun k ↦ hasOUDirichletLimit_of_inL2GeneratorDomain (ouCore_inDomain (hf k))
  have hDk_inner : ∀ k m, ⟪Dk k, Dk m⟫_ℝ = dirichletForm (ouL2Semigroup n) (uk k) (uk m) := by
    intro k m
    rw [L2.inner_def, dirichletForm_ouCore (hf k) (hf m)]
    refine integral_congr_ae ?_
    filter_upwards [(ouCore_gradient_memLp (hf k)).coeFn_toLp,
      (ouCore_gradient_memLp (hf m)).coeFn_toLp] with x h1 h2
    rw [h1, h2, real_inner_comm]
  have hDk_sub_norm : ∀ k m,
      ‖Dk k - Dk m‖ ^ 2 = dirichletForm (ouL2Semigroup n) (uk k - uk m) (uk k - uk m) := by
    intro k m
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hDk_inner k k, hDk_inner k m, hDk_inner m m, ouDirichlet_sub_self (huk_dom k) (huk_dom m)]
  have hDk_cauchy : CauchySeq Dk := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2)
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    have htri : dirichletForm (ouL2Semigroup n) (uk k - uk m) (uk k - uk m) ≤
        2 * dirichletForm (ouL2Semigroup n) (uk k - u) (uk k - u) +
          2 * dirichletForm (ouL2Semigroup n) (uk m - u) (uk m - u) := by
      have ha : hasOUDirichletLimit (uk k - u) := by
        simpa [sub_eq_add_neg] using ouDirichlet_inDomain_add (huk_dom k)
          (ouDirichlet_inDomain_smul (-1) hu)
      have hb : hasOUDirichletLimit (uk m - u) := by
        simpa [sub_eq_add_neg] using ouDirichlet_inDomain_add (huk_dom m)
          (ouDirichlet_inDomain_smul (-1) hu)
      have hsub : uk k - uk m = (uk k - u) - (uk m - u) := by abel
      rw [hsub, ouDirichlet_sub_self ha hb]
      have hadd := ouDirichlet_nonneg (ouDirichlet_inDomain_add ha hb)
      rw [ouDirichlet_add_left ha hb (ouDirichlet_inDomain_add ha hb),
        ouDirichlet_symm ha (ouDirichlet_inDomain_add ha hb),
        ouDirichlet_add_left ha hb ha,
        ouDirichlet_symm hb (ouDirichlet_inDomain_add ha hb),
        ouDirichlet_add_left ha hb hb, ouDirichlet_symm hb ha] at hadd
      linarith
    have hk_le : ((k : ℝ) + 1)⁻¹ < ε ^ 2 / 4 := by
      have h1 : (4 / ε ^ 2) < (k : ℝ) + 1 :=
        hN.trans_le (le_trans (Nat.cast_le.mpr hk) (by linarith))
      rw [inv_lt_comm₀ (by positivity) (by positivity)]
      simpa [div_eq_mul_inv] using h1
    have hm_le : ((m : ℝ) + 1)⁻¹ < ε ^ 2 / 4 := by
      have h1 : (4 / ε ^ 2) < (m : ℝ) + 1 :=
        hN.trans_le (le_trans (Nat.cast_le.mpr hm) (by linarith))
      rw [inv_lt_comm₀ (by positivity) (by positivity)]
      simpa [div_eq_mul_inv] using h1
    have hsq : ‖Dk k - Dk m‖ ^ 2 < ε ^ 2 := by
      rw [hDk_sub_norm]; linarith [hE_k k, hE_k m]
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (Dk k - Dk m)]
  obtain ⟨Du, hDu_lim⟩ := cauchySeq_tendsto_of_complete hDk_cauchy
  have huk_lim : Tendsto uk atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hnorm_k k).le) ?_
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hE_lim : ∀ {v : Lp ℝ 2 (ouMeasure n)} (hv : hasOUDirichletLimit v),
      Tendsto (fun k ↦ dirichletForm (ouL2Semigroup n) (uk k) v) atTop
        (𝓝 (dirichletForm (ouL2Semigroup n) u v)) := by
    intro v hv
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun k : ℕ ↦ Real.sqrt (((k : ℝ) + 1)⁻¹ * dirichletForm (ouL2Semigroup n) v v))
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · have hsub_dom : hasOUDirichletLimit (uk k - u) := by
        simpa [sub_eq_add_neg] using ouDirichlet_inDomain_add (huk_dom k)
          (ouDirichlet_inDomain_smul (-1) hu)
      have hlin : dirichletForm (ouL2Semigroup n) (uk k) v - dirichletForm (ouL2Semigroup n) u v =
          dirichletForm (ouL2Semigroup n) (uk k - u) v := by
        have h1 := ouDirichlet_add_left (huk_dom k) (ouDirichlet_inDomain_smul (-1) hu) hv
        rw [ouDirichlet_smul_left (-1) hu hv] at h1
        simpa [sub_eq_add_neg] using h1.symm
      rw [Real.norm_eq_abs, hlin, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ((ouDirichlet_sq_le hsub_dom hv).trans
        (mul_le_mul_of_nonneg_right (hE_k k).le (ouDirichlet_nonneg hv)))
    · have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * dirichletForm (ouL2Semigroup n) v v)
          atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
            (tendsto_const_nhds (x := (1 : ℝ))))).mul_const _
      simpa using h0.sqrt
  refine ⟨Du, ?_, ?_, ?_⟩
  · intro g hg
    have h1 := hE_lim (hasOUDirichletLimit_of_inL2GeneratorDomain (ouCore_inDomain hg))
    have h2 : Tendsto (fun k ↦ ⟪Dk k, (ouCore_gradient_memLp hg).toLp (gradient g)⟫_ℝ) atTop
        (𝓝 ⟪Du, (ouCore_gradient_memLp hg).toLp (gradient g)⟫_ℝ) :=
      hDu_lim.inner tendsto_const_nhds
    have heq : ∀ k, dirichletForm (ouL2Semigroup n) (uk k) ((ouCore_memLp hg).toLp g) =
        ⟪Dk k, (ouCore_gradient_memLp hg).toLp (gradient g)⟫_ℝ := fun k ↦ by
      rw [dirichletForm_ouCore (hf k) hg, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(ouCore_gradient_memLp (hf k)).coeFn_toLp,
        (ouCore_gradient_memLp hg).coeFn_toLp] with x h1 h2
      rw [h1, h2, real_inner_comm]
    exact tendsto_nhds_unique (h1.congr heq) h2
  · intro v hv Dv hDv
    have h1 := hE_lim hv
    have h2 : Tendsto (fun k ↦ ⟪Dk k, Dv⟫_ℝ) atTop (𝓝 ⟪Du, Dv⟫_ℝ) :=
      hDu_lim.inner tendsto_const_nhds
    have heq : ∀ k, dirichletForm (ouL2Semigroup n) (uk k) v = ⟪Dk k, Dv⟫_ℝ := fun k ↦ by
      rw [ouDirichlet_symm (huk_dom k) hv, hDv (f k) (hf k), real_inner_comm]
    exact tendsto_nhds_unique (h1.congr heq) h2
  · intro φ hφ i
    let eᵢ : OUSpace n := EuclideanSpace.single i (1 : ℝ)
    let ψ : OUSpace n → ℝ := fun x ↦ fderiv ℝ φ x eᵢ - x i * φ x
    have hψ_core : ψ ∈ ouCore n := by
      have heq : ψ = (fun x ↦ fderiv ℝ φ x eᵢ) + (-1 : ℝ) • (fun x ↦ x i * φ x) := by
        ext x; simp [ψ, sub_eq_add_neg]
      rw [heq]; exact ouCore_add (fderiv_apply_mem_ouCore hφ eᵢ)
        (ouCore_smul (-1) (ouCore_mul (coord_mem_ouCore i) hφ))
    let Φ : OUSpace n → OUSpace n := fun x ↦ φ x • eᵢ
    have hΦ_cont : Continuous Φ := (mem_ouCore_iff.mp hφ).1.continuous.smul continuous_const
    have hΦ_mem : MemLp Φ 2 (ouMeasure n) := by
      rw [memLp_two_iff_integrable_sq_norm hΦ_cont.aestronglyMeasurable]
      have hsq : (fun x : OUSpace n ↦ ‖Φ x‖ ^ 2) = fun x ↦ φ x ^ 2 * ‖eᵢ‖ ^ 2 := by
        ext x; simp [Φ, norm_smul, mul_pow]
      rw [hsq]; exact (ouCore_memLp hφ).integrable_sq.mul_const _
    have hL_lim : Tendsto (fun k ↦ ⟪Dk k, hΦ_mem.toLp Φ⟫_ℝ) atTop (𝓝 ⟪Du, hΦ_mem.toLp Φ⟫_ℝ) :=
      hDu_lim.inner tendsto_const_nhds
    have hR_lim : Tendsto (fun k ↦ -⟪uk k, (ouCore_memLp hψ_core).toLp ψ⟫_ℝ) atTop
        (𝓝 (-⟪u, (ouCore_memLp hψ_core).toLp ψ⟫_ℝ)) :=
      (huk_lim.inner (tendsto_const_nhds (x := (ouCore_memLp hψ_core).toLp ψ))).neg
    have hEq_k : ∀ k, ⟪Dk k, hΦ_mem.toLp Φ⟫_ℝ = -⟪uk k, (ouCore_memLp hψ_core).toLp ψ⟫_ℝ := by
      intro k
      rw [L2.inner_def, L2.inner_def]
      have h1 : ∫ x, ⟪(Dk k : OUSpace n → OUSpace n) x, (hΦ_mem.toLp Φ) x⟫_ℝ ∂(ouMeasure n) =
          ∫ x, fderiv ℝ (f k) x eᵢ * φ x ∂(ouMeasure n) := by
        refine integral_congr_ae ?_
        filter_upwards [(ouCore_gradient_memLp (hf k)).coeFn_toLp, hΦ_mem.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, real_inner_smul_right, inner_gradient_apply]; ring
      have h2 : ∫ x, ⟪(uk k : OUSpace n → ℝ) x, ((ouCore_memLp hψ_core).toLp ψ) x⟫_ℝ
            ∂(ouMeasure n) =
          ∫ x, f k x * (fderiv ℝ φ x eᵢ - x i * φ x) ∂(ouMeasure n) := by
        refine integral_congr_ae ?_
        filter_upwards [(ouCore_memLp (hf k)).coeFn_toLp,
          (ouCore_memLp hψ_core).coeFn_toLp] with x hx1 hx2
        rw [RCLike.inner_apply, conj_trivial, hx1, hx2, mul_comm]
      rw [h1, h2]; exact ouCore_ibp_coord (hf k) hφ i
    have heq := tendsto_nhds_unique (hL_lim.congr hEq_k) hR_lim
    rw [L2.inner_def, L2.inner_def] at heq
    have hL_eq : ∫ x, ⟪(Du : OUSpace n → OUSpace n) x, (hΦ_mem.toLp Φ) x⟫_ℝ ∂(ouMeasure n) =
        ∫ x, ⟪(Du : OUSpace n → OUSpace n) x, eᵢ⟫_ℝ * φ x ∂(ouMeasure n) := by
      refine integral_congr_ae ?_
      filter_upwards [hΦ_mem.coeFn_toLp] with x hx
      rw [hx, real_inner_smul_right]; ring
    have hR_eq : ∫ x, ⟪(u : OUSpace n → ℝ) x, ((ouCore_memLp hψ_core).toLp ψ) x⟫_ℝ ∂(ouMeasure n) =
        ∫ x, (u : OUSpace n → ℝ) x * (fderiv ℝ φ x eᵢ - x i * φ x) ∂(ouMeasure n) := by
      refine integral_congr_ae ?_
      filter_upwards [(ouCore_memLp hψ_core).coeFn_toLp] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
    linarith

private lemma ouWeakGrad_ae_zero_of_const_on_open {f : OUSpace n → ℝ}
    (hf : MemLp f 2 (ouMeasure n)) {Du : Lp (OUSpace n) 2 (ouMeasure n)}
    (hibp : ∀ (φ : OUSpace n → ℝ) (_ : φ ∈ ouCore n) (i : Fin (n + 2)),
      ∫ x, ⟪(Du : OUSpace n → OUSpace n) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ * φ x
          ∂(ouMeasure n) =
        -∫ x, (hf.toLp f : OUSpace n → ℝ) x *
          (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) - x i * φ x) ∂(ouMeasure n))
    {c : ℝ} {U : Set (OUSpace n)} (hU : IsOpen U) (hfc : ∀ x ∈ U, f x = c) :
    ∀ᵐ x ∂(ouMeasure n), x ∈ U → (Du : OUSpace n → OUSpace n) x = 0 := by
  have hcoord : ∀ i : Fin (n + 2),
      ∀ᵐ x ∂(ouMeasure n), x ∈ U →
        ⟪(Du : OUSpace n → OUSpace n) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 0 := by
    intro i
    let eᵢ : OUSpace n := EuclideanSpace.single i (1 : ℝ)
    have hloc : LocallyIntegrableOn (fun x ↦ ⟪(Du : OUSpace n → OUSpace n) x, eᵢ⟫_ℝ)
        U (ouMeasure n) := by
      have hint : Integrable (fun x ↦ ⟪(Du : OUSpace n → OUSpace n) x, eᵢ⟫_ℝ) (ouMeasure n) :=
        ((innerSL ℝ eᵢ).integrable_comp ((Lp.memLp Du).integrable (by norm_num))).congr
          (ae_of_all _ fun x ↦ (innerSL_apply_apply ℝ eᵢ _).trans (real_inner_comm _ eᵢ))
      exact hint.locallyIntegrable.locallyIntegrableOn U
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ_cd hφ_supp hφ_U ↦ ?_
    have hφ_core : φ ∈ ouCore n := cc_mem_ouCore (contMDiff_iff_contDiff.mpr hφ_cd) hφ_supp
    have h1 : ∫ x, φ x • ⟪(Du : OUSpace n → OUSpace n) x, eᵢ⟫_ℝ ∂(ouMeasure n) =
        ∫ x, ⟪(Du : OUSpace n → OUSpace n) x, eᵢ⟫_ℝ * φ x ∂(ouMeasure n) := by
      congr 1; ext x; rw [smul_eq_mul, mul_comm]
    rw [h1, hibp φ hφ_core i]
    have hcongr : ∫ x, (hf.toLp f : OUSpace n → ℝ) x * (fderiv ℝ φ x eᵢ - x i * φ x)
          ∂(ouMeasure n) =
        ∫ x, c * (fderiv ℝ φ x eᵢ - x i * φ x) ∂(ouMeasure n) := by
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
      by_cases hxU : x ∈ U
      · rw [hfc x hxU]
      · have hxnot : x ∉ tsupport φ := fun hm ↦ hxU (hφ_U hm)
        have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxnot
        have hgr0 : gradient φ x = 0 := TauCeti.gradient_of_notMem_tsupport hxnot
        have hfd0 : fderiv ℝ φ x eᵢ = 0 := by rw [← inner_gradient_apply, hgr0, inner_zero_left]
        simp [hφ0, hfd0]
    have hi_a : Integrable (fun x : OUSpace n ↦ fderiv ℝ φ x eᵢ) (ouMeasure n) :=
      ouCore_integrable (fderiv_apply_mem_ouCore hφ_core eᵢ)
    have hi_b : Integrable (fun x : OUSpace n ↦ x i * φ x) (ouMeasure n) :=
      ouCore_integrable (ouCore_mul (coord_mem_ouCore i) hφ_core)
    rw [hcongr, integral_const_mul, integral_sub hi_a hi_b, ouCore_stein hφ_core i,
      sub_self, mul_zero, neg_zero]
  have hall : ∀ᵐ x ∂(ouMeasure n), ∀ i : Fin (n + 2),
      x ∈ U → ⟪(Du : OUSpace n → OUSpace n) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 0 :=
    ae_all_iff.mpr hcoord
  filter_upwards [hall] with x hx hxU
  ext i
  simpa [EuclideanSpace.inner_single_right] using hx i hxU

private lemma inDirichletDomain_to_hasOUDirichletLimit {u : Lp ℝ 2 (ouMeasure n)}
    (hu : inDirichletDomain (ouL2Semigroup n) u) : hasOUDirichletLimit u :=
  (hasDirichletLimit_def _ _ _).mp ((inDirichletDomain_iff _ _).mp hu)

/-- Strong locality of the Ornstein–Uhlenbeck Dirichlet form on its full Dirichlet domain
`inDirichletDomain (ouL2Semigroup n)`. -/
theorem ouStronglyLocal {f g : OUSpace n → ℝ}
    (hf : MemLp f 2 (ouMeasure n)) (hg : MemLp g 2 (ouMeasure n))
    (hDf : inDirichletDomain (ouL2Semigroup n) (hf.toLp f))
    (hDg : inDirichletDomain (ouL2Semigroup n) (hg.toLp g))
    (hloc : ∃ c : ℝ, ∃ U : Set (OUSpace n), IsOpen U ∧ tsupport g ⊆ U ∧ ∀ x ∈ U, f x = c) :
    dirichletForm (ouL2Semigroup n) (hf.toLp f) (hg.toLp g) = 0 := by
  obtain ⟨c, U, hU, hgU, hfc⟩ := hloc
  obtain ⟨Df, _, hEf, hibp_f⟩ := exists_ouWeakGrad (inDirichletDomain_to_hasOUDirichletLimit hDf)
  obtain ⟨Dg, hDg_core, _, hibp_g⟩ :=
    exists_ouWeakGrad (inDirichletDomain_to_hasOUDirichletLimit hDg)
  have hDf0 := ouWeakGrad_ae_zero_of_const_on_open hf hibp_f hU hfc
  have hDg0 := ouWeakGrad_ae_zero_of_const_on_open hg hibp_g (isClosed_tsupport g).isOpen_compl
    (c := 0) (fun x hx ↦ image_eq_zero_of_notMem_tsupport hx)
  rw [hEf (hg.toLp g) (inDirichletDomain_to_hasOUDirichletLimit hDg) Dg hDg_core, L2.inner_def]
  have hzero : (fun x ↦ ⟪(Df : OUSpace n → OUSpace n) x, (Dg : OUSpace n → OUSpace n) x⟫_ℝ)
      =ᵐ[ouMeasure n]
      fun _ ↦ 0 := by
    filter_upwards [hDf0, hDg0] with x hx1 hx2
    by_cases hxU : x ∈ U
    · rw [hx1 hxU, inner_zero_left]
    · rw [hx2 (fun hm ↦ hxU (hgU hm)), inner_zero_right]
  rw [integral_congr_ae hzero, integral_zero]

end StrongLocality

/-! ### 4. Full diffusion semigroup, first-order calculus, and Euclidean metric recovery -/

section OUInstances

/-- The multidimensional Ornstein–Uhlenbeck semigroup as a `DiffusionSemigroup` on
`OUSpace n := EuclideanSpace ℝ (Fin (n + 2))` with the standard Gaussian invariant measure. -/
def ouDiffusionSemigroup (n : ℕ) :
    DiffusionSemigroup 𝓘(ℝ, OUSpace n) (OUSpace n) (ouMeasure n) where
  l2Semigroup := ouL2Semigroup n
  semigroup := ouSemigroup n
  generator := ouGenerator n
  core := ouCore n
  l2Semigroup_zero := ouL2Semigroup_zero n
  l2Semigroup_add := fun _ _ hs ht ↦ ouL2Semigroup_add hs ht
  l2Semigroup_tendsto_zero := ouL2Semigroup_tendsto_zero
  semigroup_zero := ouSemigroup_zero
  l2Semigroup_ae_eq := fun _ ht _ hf ↦ ouL2Semigroup_ae_eq ht hf
  markov := fun t _ _ hf hfb x ↦ ouSemigroup_markov t hf hfb x
  conservative := fun t _ ↦ ouSemigroup_conservative t
  l2_symm := fun _ ht u v ↦ ouL2Semigroup_symm ht u v
  stronglyLocal := fun hf hg hDf hDg hloc ↦ ouStronglyLocal hf hg hDf hDg hloc
  dense_cc := fun hf hfc _ hε ↦ ouCore_dense_cc hf hfc hε
  core_memLp := fun hf ↦ ouCore_memLp hf
  core_dense_l2 := ouCore_dense_l2 n
  smoothMeasure := isSmoothPositiveMeasure_stdGaussian n
  cc_mem_core := fun hf hfc ↦ cc_mem_ouCore hf hfc
  core_smooth := fun hf ↦ ouCore_contMDiff hf
  core_add := fun hf hg ↦ ouCore_add hf hg
  core_smul := fun c _ hf ↦ ouCore_smul c hf
  core_mul := fun hf hg ↦ ouCore_mul hf hg
  core_semigroup := fun _ ht _ hf ↦ ouCore_semigroup ht hf
  core_generator := fun hf ↦ ouCore_generator hf
  core_inDomain := fun hf ↦ ouCore_inDomain hf
  core_l2Generator_ae := fun hf ↦ ouCore_l2Generator_ae hf
  generator_smooth := fun hf ↦ ouGenerator_smooth hf
  generator_local := fun hf hg hfg ↦ ouGenerator_local hf hg hfg

/-- The first-order diffusion calculus of the Ornstein–Uhlenbeck semigroup on `OUSpace n`,
with carré du champ `Γ(f, g)(x) = ⟪∇ f x, ∇ g x⟫_ℝ`. -/
def ouFirstOrderDiffusionCalculus (n : ℕ) :
    FirstOrderDiffusionCalculus (ouDiffusionSemigroup n) where
  gamma := ouGamma n
  tendsto_core := fun hf hg ↦ ouGamma_tendsto_core hf hg
  gamma_smooth := fun hf hg ↦ by
    rw [ouGamma_def]
    exact contMDiff_iff_contDiff.mpr <|
      ((contMDiff_iff_contDiff.mp hf).gradient_right (m := ∞) (by simp)).inner ℝ
        ((contMDiff_iff_contDiff.mp hg).gradient_right (m := ∞) (by simp))
  gamma_symm := fun _ _ ↦ by
    ext x
    simp only [ouGamma_apply, real_inner_comm]
  gamma_add_left := fun hf₁ hf₂ _ ↦ by
    ext x
    simp only [ouGamma_apply, Pi.add_apply,
      TauCeti.gradient_add ((contMDiff_iff_contDiff.mp hf₁).differentiable (by simp) x)
        ((contMDiff_iff_contDiff.mp hf₂).differentiable (by simp) x), inner_add_left]
  gamma_smul_left := by
    intros
    ext x
    rw [ouGamma_apply, Pi.smul_apply, smul_eq_mul, TauCeti.gradient_const_smul,
      real_inner_smul_left, RCLike.conj_to_real, ouGamma_apply]
  gamma_jet := fun {f₁ f₂ g₁ g₂ x} _ _ _ _ hdf hdg ↦ by
    have hfd_eq : ∀ {h₁ h₂ : OUSpace n → ℝ},
        mfderiv 𝓘(ℝ, OUSpace n) 𝓘(ℝ) h₁ x = mfderiv 𝓘(ℝ, OUSpace n) 𝓘(ℝ) h₂ x →
        fderiv ℝ h₁ x = fderiv ℝ h₂ x := by
      intro h₁ h₂ h
      ext v
      let vt : TangentSpace 𝓘(ℝ, OUSpace n) x := (NormedSpace.fromTangentSpace x).symm v
      have h1 := TauCeti.mvfderiv_eq_fderiv_apply h₁ x vt
      have h2 := TauCeti.mvfderiv_eq_fderiv_apply h₂ x vt
      have hm1 := mvfderiv_apply_eq_mfderiv_apply h₁ x vt
      have hm2 := mvfderiv_apply_eq_mfderiv_apply h₂ x vt
      have hh : mfderiv 𝓘(ℝ, OUSpace n) 𝓘(ℝ) h₁ x vt =
          mfderiv 𝓘(ℝ, OUSpace n) 𝓘(ℝ) h₂ x vt := DFunLike.congr_fun h vt
      have hfd_vt : fderiv ℝ h₁ x vt = fderiv ℝ h₂ x vt :=
        h1.symm.trans (hm1.trans (hh.trans (hm2.symm.trans h2)))
      exact (congrArg (fderiv ℝ h₁ x) (NormedSpace.fromTangentSpace_symm_apply x v)).symm.trans
        (hfd_vt.trans (congrArg (fderiv ℝ h₂ x) (NormedSpace.fromTangentSpace_symm_apply x v)))
    simp only [ouGamma_apply, gradient, hfd_eq hdf, hfd_eq hdg]
  gamma_local := fun {f g} _ _ ⟨c, U, hU, hfU, hgc⟩ ↦ by
    ext x
    simp only [ouGamma_apply, Pi.zero_apply]
    by_cases hxU : x ∈ U
    · have hgev : g =ᶠ[𝓝 x] (fun _ : OUSpace n ↦ c) :=
        Filter.eventually_of_mem (hU.mem_nhds hxU) hgc
      have hfd0 : fderiv ℝ g x = 0 := by rw [hgev.fderiv.eq_of_nhds, fderiv_const_apply]
      simp [gradient, hfd0]
    · have hxnot : x ∉ tsupport f := fun hm ↦ hxU (hfU hm)
      rw [TauCeti.gradient_of_notMem_tsupport hxnot, inner_zero_left]
  gamma_leibniz_left := fun hf hg _ ↦ by
    ext x
    simp only [ouGamma_apply, Pi.add_apply, Pi.mul_apply,
      gradient_mul_apply (contMDiff_iff_contDiff.mp hf) (contMDiff_iff_contDiff.mp hg) x,
      inner_add_left, real_inner_smul_left]
  gamma_chain_left := fun {φ f g} hφ hf _ ↦ by
    ext x
    have hgrad : gradient (φ ∘ f) x = deriv φ (f x) • gradient f x :=
      ((hφ.differentiable (by simp) (f x)).hasDerivAt.comp_hasGradientAt
        ((contMDiff_iff_contDiff.mp hf).differentiable (by simp) x).hasGradientAt).gradient
    simp only [ouGamma_apply, Pi.mul_apply, Function.comp_apply, hgrad, real_inner_smul_left]

/-- Unfolding the `semigroup` field of `ouDiffusionSemigroup n`. -/
@[simp]
theorem ouDiffusionSemigroup_semigroup (n : ℕ) :
    (ouDiffusionSemigroup n).semigroup = ouSemigroup n := by
  rfl

/-- Unfolding the `generator` field of `ouDiffusionSemigroup n`. -/
@[simp]
theorem ouDiffusionSemigroup_generator (n : ℕ) :
    (ouDiffusionSemigroup n).generator = ouGenerator n := by
  rfl

/-- Unfolding the `l2Semigroup` field of `ouDiffusionSemigroup n`. -/
@[simp]
theorem ouDiffusionSemigroup_l2Semigroup (n : ℕ) :
    (ouDiffusionSemigroup n).l2Semigroup = ouL2Semigroup n := by
  rfl

/-- Unfolding the `core` field of `ouDiffusionSemigroup n`. -/
@[simp]
theorem ouDiffusionSemigroup_core (n : ℕ) :
    (ouDiffusionSemigroup n).core = ouCore n := by
  rfl

/-- Unfolding the `gamma` field of `ouFirstOrderDiffusionCalculus n`. -/
@[simp]
theorem ouFirstOrderDiffusionCalculus_gamma (n : ℕ) :
    (ouFirstOrderDiffusionCalculus n).gamma = ouGamma n := by
  rfl

private lemma ouCometricAt_apply (n : ℕ) (x : OUSpace n)
    (α β : TangentSpace 𝓘(ℝ, OUSpace n) x →L[ℝ] ℝ) :
    cometricAt (ouFirstOrderDiffusionCalculus n) x α β =
      ⟪(InnerProductSpace.toDual ℝ (OUSpace n)).symm
          (α.comp (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap),
        (InnerProductSpace.toDual ℝ (OUSpace n)).symm
          (β.comp (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap)⟫_ℝ := by
  let αE : OUSpace n →L[ℝ] ℝ := α.comp (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap
  let βE : OUSpace n →L[ℝ] ℝ := β.comp (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap
  have hα_sm : ContMDiff 𝓘(ℝ, OUSpace n) 𝓘(ℝ) ∞ (fun y : OUSpace n ↦ αE y) :=
    contMDiff_iff_contDiff.mpr αE.contDiff
  have hβ_sm : ContMDiff 𝓘(ℝ, OUSpace n) 𝓘(ℝ) ∞ (fun y : OUSpace n ↦ βE y) :=
    contMDiff_iff_contDiff.mpr βE.contDiff
  have hdα : mvfderiv 𝓘(ℝ, OUSpace n) (fun y : OUSpace n ↦ αE y) x = α := by
    ext v
    rw [TauCeti.mvfderiv_eq_fderiv_apply, ContinuousLinearMap.fderiv]
    exact congrArg α (NormedSpace.fromTangentSpace_symm_apply x v)
  have hdβ : mvfderiv 𝓘(ℝ, OUSpace n) (fun y : OUSpace n ↦ βE y) x = β := by
    ext v
    rw [TauCeti.mvfderiv_eq_fderiv_apply, ContinuousLinearMap.fderiv]
    exact congrArg β (NormedSpace.fromTangentSpace_symm_apply x v)
  rw [cometricAt_apply_of_mvfderiv (C := ouFirstOrderDiffusionCalculus n) hα_sm hβ_sm hdα hdβ]
  change ouGamma n (fun y ↦ αE y) (fun y ↦ βE y) x = _
  simp only [ouGamma_apply, gradient, ContinuousLinearMap.fderiv]
  rfl

/-- The Ornstein–Uhlenbeck cometric on `OUSpace n` is strictly positive definite everywhere. -/
theorem ouHasPosDefCometric (n : ℕ) :
    HasPosDefCometric (ouFirstOrderDiffusionCalculus n) := by
  rw [hasPosDefCometric_def]
  intro x α hα
  rw [ouCometricAt_apply, real_inner_self_eq_norm_sq]
  let αE : OUSpace n →L[ℝ] ℝ := α.comp (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap
  have hne : (InnerProductSpace.toDual ℝ (OUSpace n)).symm αE ≠ 0 := by
    intro h0
    have hαE0 : αE = 0 := by
      have := congrArg (InnerProductSpace.toDual ℝ (OUSpace n)) h0
      simpa using this
    apply hα
    ext v
    have hv := congrArg (fun L : OUSpace n →L[ℝ] ℝ ↦ L (NormedSpace.fromTangentSpace x v)) hαE0
    simpa [αE] using hv
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- The Riemannian metric reconstructed from the Ornstein–Uhlenbeck diffusion calculus on
`OUSpace n` recovers the standard Euclidean inner product at every point. -/
theorem recoveredMetric_ou_inner (n : ℕ) (x : OUSpace n)
    (v w : TangentSpace 𝓘(ℝ, OUSpace n) x) :
    (recoveredMetric (ouFirstOrderDiffusionCalculus n) (ouHasPosDefCometric n)).inner x v w =
      ⟪NormedSpace.fromTangentSpace x v, NormedSpace.fromTangentSpace x w⟫_ℝ := by
  let C := ouFirstOrderDiffusionCalculus n
  let hpos := ouHasPosDefCometric n
  let vE : OUSpace n := NormedSpace.fromTangentSpace x v
  let αv : TangentSpace 𝓘(ℝ, OUSpace n) x →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (OUSpace n) vE).comp
      (NormedSpace.fromTangentSpace x).toContinuousLinearMap
  have hdual : cometricDualEquiv C hpos x αv = v := by
    apply (NormedSpace.fromTangentSpace x).injective
    apply ext_inner_left ℝ
    intro u
    let β : TangentSpace 𝓘(ℝ, OUSpace n) x →L[ℝ] ℝ :=
      (InnerProductSpace.toDual ℝ (OUSpace n) u).comp
        (NormedSpace.fromTangentSpace x).toContinuousLinearMap
    have h1 := apply_cometricDualEquiv C hpos x αv β
    rw [ouCometricAt_apply] at h1
    have hαv_eq : αv.comp (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap =
        InnerProductSpace.toDual ℝ (OUSpace n) vE := by
      ext z; simp [αv]
    have hβ_eq : β.comp (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap =
        InnerProductSpace.toDual ℝ (OUSpace n) u := by
      ext z; simp [β]
    rw [hαv_eq, hβ_eq] at h1
    simpa [β, vE, real_inner_comm] using h1
  have hsymm : (cometricDualEquiv C hpos x).symm v = αv :=
    (cometricDualEquiv C hpos x).symm_apply_eq.mpr hdual.symm
  rw [recoveredMetric_inner, recoveredInner_eq_symm_apply, hsymm]
  simp [αv, vE]

/-- Joint non-vacuity witness for all standing hypotheses (`DiffusionSemigroup`,
`FirstOrderDiffusionCalculus`, and `HasPosDefCometric`) on the nontrivial manifold
`OUSpace n := EuclideanSpace ℝ (Fin (n + 2))` (`dim ≥ 2`). -/
theorem ou_joint_standing_hypotheses_witness (n : ℕ) :
    ∃ (P : DiffusionSemigroup 𝓘(ℝ, OUSpace n) (OUSpace n) (ouMeasure n))
      (C : FirstOrderDiffusionCalculus P),
      HasPosDefCometric C ∧ Nontrivial (OUSpace n) :=
  ⟨ouDiffusionSemigroup n, ouFirstOrderDiffusionCalculus n, ouHasPosDefCometric n, inferInstance⟩

end OUInstances

end Papers.arxiv_2601_17166

end
