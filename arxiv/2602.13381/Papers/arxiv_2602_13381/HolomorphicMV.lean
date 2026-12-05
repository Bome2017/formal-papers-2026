/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Kostic, "Multidimensional
   vector-valued $Z$-transform and its applications", arXiv:2602.13381,
   https://arxiv.org/abs/2602.13381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13381.IteratedCircleIntegral

import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_3.Holomorphic
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Multivariable Vector-Valued Holomorphic Functions in SCLCS (`arXiv:2602.13381`)

This module formalizes the multivariable complex-analytic preliminaries from Section 1 of Kostic's
paper (`L244–L258`) in sequentially complete Hausdorff locally convex complex spaces (`SCLCS`):
Osgood's lemma, continuity of weakly holomorphic maps, multidimensional Cauchy integral formulas,
higher partial derivatives, equivalence of weak and local-polydisc holomorphicity, Taylor
coefficients, and Weierstrass's theorem on locally uniform limits inside
`namespace Papers.arxiv_2602_13381`.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section PrivateMVHelpers

private lemma exists_seminorm_bound_on_compact {Y X : Type*} [TopologicalSpace Y]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] {K : Set Y} (hK : IsCompact K)
    {f : Y → X} (hf : ContinuousOn f K) (p : Seminorm ℂ X) (hp : Continuous p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, p (f y) ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
  · obtain ⟨y₀, _, hy₀⟩ := hK.exists_isMaxOn hne (hp.comp_continuousOn hf)
    exact ⟨max (p (f y₀)) 0, le_max_right _ _, fun y hy ↦ (hy₀ hy).trans (le_max_left _ _)⟩

private lemma sphere_dist_eq {c : ℂ} {r : ℝ} (hr : 0 < r) {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere c |r|) : ‖ζ - c‖ = r := by
  simpa [abs_of_pos hr, Metric.mem_sphere, dist_eq_norm] using hζ

private lemma sub_ne_zero_of_sphere {ζ c z : ℂ} {r : ℝ} (hζ : ‖ζ - c‖ = r) (hz : ‖z - c‖ < r) :
    ζ - z ≠ 0 :=
  norm_pos_iff.1 (by have := norm_add_le (ζ - z) (z - c); rw [sub_add_sub_cancel] at this; linarith)

private lemma differentiableOn_const_smul_open {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] {f : ℂ → X} {U : Set ℂ}
    (hU : IsOpen U) (c : ℂ) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun z ↦ c • f z) U := fun _ hw ↦
  (LocallyConvex.hasDerivAt_const_smul_tvs c
    ((hf.differentiableAt (hU.mem_nhds hw)).hasFDerivAt.hasDerivAt)
    ).hasFDerivAt.differentiableAt.differentiableWithinAt

private lemma two_pi_I_pow_ne_zero (n : ℕ) : (2 * (Real.pi : ℂ) * Complex.I) ^ n ≠ 0 :=
  pow_ne_zero n (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero)

private lemma norm_two_pi_I_pow_inv (n : ℕ) :
    ‖((2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹‖ = (2 * Real.pi)⁻¹ ^ n := by
  rw [norm_inv, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, inv_pow]

private lemma prod_factorial_ne_zero {n : ℕ} (v : Fin n → ℕ) :
    (∏ i : Fin n, ((v i).factorial : ℂ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (v i))

private lemma continuousOn_sphere_sub_inv_pow (m : ℕ) (y : ℂ) (S : Set ℂ)
    (hne : ∀ z ∈ S, z - y ≠ 0) : ContinuousOn (fun z : ℂ ↦ ((z - y) ^ m)⁻¹) S :=
  (by fun_prop : Continuous fun z : ℂ ↦ (z - y) ^ m).continuousOn.fun_inv₀
    fun z hz ↦ pow_ne_zero m (hne z hz)

private lemma sphere_subset_closedPolydisc_sub {n : ℕ} {Ω : Set (Fin n → ℂ)}
    {lam : Fin n → ℂ} {r : Fin n → ℝ} (hcb : closedPolydisc lam r ⊆ Ω) (hr : ∀ i, 0 < r i) :
    (Set.pi Set.univ fun i ↦ Metric.sphere (lam i) |r i|) ⊆ Ω := fun _ hζ ↦
  hcb (mem_closedPolydisc.2 fun i ↦ (sphere_dist_eq (hr i) (hζ i (Set.mem_univ i))).le)

private lemma closedPolydisc_half_subset {n : ℕ} {Ω : Set (Fin n → ℂ)} {z : Fin n → ℂ}
    {ε : ℝ} (hε : 0 < ε) (hball : Metric.ball z ε ⊆ Ω) :
    closedPolydisc z (fun _ ↦ ε / 2) ⊆ Ω := fun _ hw ↦
  hball (Metric.mem_ball.2 ((dist_pi_le_iff (half_pos hε).le).2 (fun i ↦ by
    simpa [dist_eq_norm] using (mem_closedPolydisc.1 hw) i) |>.trans_lt (half_lt_self hε)))

private lemma polydisc_half_subset {n : ℕ} {Ω : Set (Fin n → ℂ)} {z : Fin n → ℂ}
    {ε : ℝ} (hε : 0 < ε) (hball : Metric.ball z ε ⊆ Ω) :
    polydisc z (ε / 2) ⊆ Ω := fun _ hw ↦
  closedPolydisc_half_subset hε hball (mem_closedPolydisc.2 fun i ↦ ((mem_polydisc.1 hw) i).le)

private lemma norm_sub_lt_of_mem_polydisc {n : ℕ} {z lam : Fin n → ℂ} {ε : ℝ}
    (hε : 0 < ε) (hz : z ∈ polydisc lam ε) : ‖z - lam‖ < ε := by
  rw [← dist_eq_norm, dist_pi_lt_iff hε]
  exact fun i ↦ by rw [dist_eq_norm]; exact (mem_polydisc.1 hz) i

private lemma norm_mvMonomial_le_of_forall_le {n : ℕ} {w : Fin n → ℂ} {r : ℝ}
    (hw : ∀ i, ‖w i‖ ≤ r) (k : Fin n → ℕ) : ‖mvMonomial w k‖ ≤ r ^ ∑ i, k i := by
  rw [mvMonomial_def, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hw i) _

private lemma continuousOn_prod_inv_pow {n : ℕ} (lam z : Fin n → ℂ) (r : Fin n → ℝ)
    (k : Fin n → ℕ) (hr : ∀ i, 0 < r i) (hz : ∀ i, ‖z i - lam i‖ < r i) :
    ContinuousOn (fun ζ ↦ ∏ i : Fin n, ((ζ i - z i) ^ (k i + 1))⁻¹)
      (Set.pi Set.univ fun i ↦ Metric.sphere (lam i) |r i|) :=
  continuousOn_finsetProd Finset.univ fun i _ ↦
    (((continuous_apply i).continuousOn.fun_sub continuousOn_const).fun_pow _).fun_inv₀
      fun _ hζ ↦ pow_ne_zero _
        (sub_ne_zero_of_sphere (sphere_dist_eq (hr i) (hζ i (Set.mem_univ i))) (hz i))

private lemma continuousOn_cauchyMVIntegrand {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [ContinuousSMul ℂ X] {n : ℕ} {G : (Fin n → ℂ) → X}
    {Ω : Set (Fin n → ℂ)} (hG : ContinuousOn G Ω) {lam z : Fin n → ℂ} {r : Fin n → ℝ}
    (v : Fin n → ℕ) (hcb : closedPolydisc lam r ⊆ Ω) (hr : ∀ i, 0 < r i)
    (hz : ∀ i, ‖z i - lam i‖ < r i) :
    ContinuousOn (fun ζ ↦ (∏ i : Fin n, ((ζ i - z i) ^ (v i + 1))⁻¹) • G ζ)
      (Set.pi Set.univ fun i ↦ Metric.sphere (lam i) |r i|) :=
  (continuousOn_prod_inv_pow lam z r v hr hz).fun_smul
    (hG.mono (sphere_subset_closedPolydisc_sub hcb hr))

private lemma norm_prod_inv_pow_le {n : ℕ} {ζ w : Fin n → ℂ} {v : Fin n → ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hge : ∀ i, δ ≤ ‖ζ i - w i‖) :
    (∏ i : Fin n, ‖((ζ i - w i) ^ (v i + 1))⁻¹‖) ≤ δ⁻¹ ^ (n + ∑ i, v i) := by
  refine (Finset.prod_le_prod₀ (g := fun i ↦ δ⁻¹ ^ (v i + 1)) (fun _ _ ↦ by positivity)
    fun i _ ↦ by rw [norm_inv, norm_pow, inv_pow]; gcongr; exact hge i).trans_eq ?_
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, add_comm]

private lemma seminorm_tsum_sub_sum_le {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [ContinuousSub X] {f : ι → X} (hf : Summable f) (p : Seminorm ℂ X)
    (hp : Continuous p) {M : ι → ℝ} (hbd : ∀ i, p (f i) ≤ M i) (s : Finset ι)
    {η : ℝ} (hs : ∀ t : Finset ι, Disjoint t s → ∑ i ∈ t, M i ≤ η) :
    p (∑' i, f i - ∑ i ∈ s, f i) ≤ η := by
  classical
  refine le_of_tendsto ((hp.continuousAt.comp
    (continuousAt_id.sub continuousAt_const)).tendsto.comp hf.hasSum)
    (Filter.eventually_atTop.2 ⟨s, fun t hst ↦ ?_⟩)
  change p (∑ i ∈ t, f i - ∑ i ∈ s, f i) ≤ η
  rw [← Finset.sum_sdiff hst, add_sub_cancel_right]
  exact (Finset.le_sum_of_subadditive p (map_zero _).le (map_add_le_add _) _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hbd i).trans (hs _ Finset.sdiff_disjoint))

private lemma circleIntegral_sub_pow_mul_inv_pow {c : ℂ} {r : ℝ} (hr : 0 < r) (m l : ℕ) :
    (∮ z in C(c, r), (z - c) ^ m * ((z - c) ^ (l + 1))⁻¹) =
      if m = l then 2 * Real.pi * Complex.I else 0 := by
  have hne : ∀ z ∈ Metric.sphere c r, z - c ≠ 0 := fun z hz ↦
    norm_pos_iff.1 (by rw [Metric.mem_sphere, dist_eq_norm] at hz; rw [hz]; exact hr)
  by_cases hml : m = l
  · subst hml; simp only [ite_true]
    have heq : EqOn (fun z ↦ (z - c) ^ m * ((z - c) ^ (m + 1))⁻¹) (fun z ↦ (z - c)⁻¹)
        (Metric.sphere c r) := fun z hz ↦ by
      dsimp only
      rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hne z hz)), one_mul]
    rw [circleIntegral.integral_congr hr.le heq,
      circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr)]
  · simp only [hml, ↓reduceIte]
    have heq : EqOn (fun z ↦ (z - c) ^ m * ((z - c) ^ (l + 1))⁻¹)
        (fun z ↦ (z - c) ^ ((m : ℤ) - (l + 1))) (Metric.sphere c r) := fun z hz ↦ by
      dsimp only
      rw [← zpow_natCast _ m, ← zpow_natCast _ (l + 1), ← zpow_neg, ← zpow_add₀ (hne z hz)]
      congr 1
    rw [circleIntegral.integral_congr hr.le heq, circleIntegral.integral_sub_zpow_of_ne (by omega)]

private lemma continuous_finCons {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (f : Y → ℂ) (g : Y → Fin n → ℂ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y ↦ (Fin.cons (f y) (g y) : Fin (n + 1) → ℂ)) :=
  continuous_pi fun i ↦ Fin.cases (by simpa using hf) (fun j ↦ (continuous_apply j).comp hg) i

private lemma image_circleMap_subset_sphere (c : ℂ) (r : ℝ) :
    circleMap c r '' uIcc 0 (2 * Real.pi) ⊆ Metric.sphere c |r| := by
  rintro _ ⟨θ, _, rfl⟩; exact circleMap_mem_sphere' c r θ

private lemma sphere_abs_subset_closedBall {c : ℂ} {R : ℝ} {Ω : Set ℂ} (hR : 0 < R)
    (hcb : Metric.closedBall c R ⊆ Ω) : Metric.sphere c |R| ⊆ Ω := by
  rw [abs_of_pos hR]; exact Metric.sphere_subset_closedBall.trans hcb

end PrivateMVHelpers


section HolomorphicMV

/-- Scalar Osgood lemma: a continuous function on an open set `Ω ⊆ ℂⁿ` that is separately
holomorphic in each coordinate is jointly complex differentiable on `Ω`. -/
theorem osgood_lemma_scalar {n : ℕ} {g : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hg_cont : ContinuousOn g Ω)
    (hg_sep : ∀ z ∈ Ω, ∀ i : Fin n,
      DifferentiableAt ℂ (fun w ↦ g (Function.update z i w)) (z i)) :
    DifferentiableOn ℂ g Ω :=
  (hg_cont.analyticOnNhd_of_differentiableAt_update hΩ hg_sep).differentiableOn

/-- Vector-valued Osgood lemma under weak continuity: separately weakly holomorphic functions
that are weakly continuous on `Ω` are weakly holomorphic on `Ω`. -/
theorem osgood_lemma {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] {n : ℕ}
    {F : (Fin n → ℂ) → X} {Ω : Set (Fin n → ℂ)}
    (hsep : IsSeparatelyWeaklyHolomorphicOnMV F Ω)
    (hcont : ∀ ℓ : StrongDual ℂ X, ContinuousOn (fun z ↦ ℓ (F z)) Ω) :
    IsWeaklyHolomorphicOnMV F Ω := by
  rw [isSeparatelyWeaklyHolomorphicOnMV_def] at hsep; rw [isWeaklyHolomorphicOnMV_def]
  exact ⟨hsep.1, fun ℓ ↦ osgood_lemma_scalar hsep.1 (hcont ℓ) fun z hz i ↦ hsep.2 ℓ i z hz⟩

/-- Vector-valued Osgood lemma under joint strong continuity. -/
theorem osgood_lemma_of_continuousOn {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {F : (Fin n → ℂ) → X} {Ω : Set (Fin n → ℂ)}
    (hsep : IsSeparatelyWeaklyHolomorphicOnMV F Ω) (hcont : ContinuousOn F Ω) :
    IsWeaklyHolomorphicOnMV F Ω :=
  osgood_lemma hsep fun ℓ ↦ ℓ.continuous.comp_continuousOn hcont

/-- Joint weak holomorphicity on open `Ω ⊆ ℂⁿ` implies joint continuity in the locally convex
topology of `X` (via Mackey's dual boundedness theorem). -/
theorem continuousOn_of_isWeaklyHolomorphicOnMV {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] {n : ℕ} {F : (Fin n → ℂ) → X}
    {Ω : Set (Fin n → ℂ)} (hf : IsWeaklyHolomorphicOnMV F Ω) : ContinuousOn F Ω := by
  rw [isWeaklyHolomorphicOnMV_def] at hf
  have _ : PolynormableSpace ℂ X := LocallyConvex.polynormableSpace_complex
  have hws := PolynormableSpace.withSeminorms ℂ X
  intro z₀ hz₀; rw [ContinuousWithinAt, hws.tendsto_nhds F (F z₀)]
  intro p ε hε; by_contra hnot
  have hseq : ∃ z : ℕ → Fin n → ℂ, ∀ k,
      z k ∈ Ω ∧ dist (z k) z₀ < (1 : ℝ) / (k + 1 : ℕ) ∧ ε ≤ p.1 (F (z k) - F z₀) := by
    refine Classical.axiomOfChoice (r := fun (k : ℕ) (z : Fin n → ℂ) ↦
      z ∈ Ω ∧ dist z z₀ < (1 : ℝ) / (k + 1 : ℕ) ∧ ε ≤ p.1 (F z - F z₀)) fun k ↦ ?_
    have hnhds : Ω ∩ Metric.ball z₀ ((1 : ℝ) / (k + 1 : ℕ)) ∈ 𝓝[Ω] z₀ :=
      inter_mem_nhdsWithin Ω (Metric.ball_mem_nhds z₀ (by positivity))
    by_contra hnone; push Not at hnone; apply hnot
    filter_upwards [hnhds] with z ⟨hzΩ, hzball⟩
    exact hnone z hzΩ (Metric.mem_ball.1 hzball)
  obtain ⟨z, hz⟩ := hseq
  have hztend : Tendsto z atTop (𝓝[Ω] z₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Metric.tendsto_nhds.2 fun δ hδ ↦ ?_, .of_forall fun k ↦ (hz k).1⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    exact eventually_atTop.2 ⟨N, fun k hk ↦ lt_of_lt_of_le (hz k).2.1
      ((one_div_le_one_div (by positivity) (by positivity)).2
        (by exact_mod_cast Nat.add_le_add_right hk 1) |>.trans hN.le)⟩
  let w : ℕ → X := fun k ↦ ((‖z k - z₀‖ : ℂ))⁻¹ • (F (z k) - F z₀)
  have hvb : Bornology.IsVonNBounded ℂ (Set.range w) := by
    rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]; intro ℓ
    obtain ⟨C, hC⟩ := ((hf.2 ℓ).differentiableAt (hf.1.mem_nhds hz₀)).isBigO_sub.bound
    have hev : ∀ᶠ k in atTop, ‖ℓ (w k)‖ ≤ max C 0 := by
      filter_upwards [(tendsto_nhdsWithin_iff.1 hztend).1.eventually hC] with k hk
      simp only [w, map_smul, map_sub]
      rcases eq_or_ne (z k) z₀ with heq | hne
      · simp [heq]
      · have hpos : 0 < ‖z k - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
        rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀ hpos, mul_comm]
        exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
    obtain ⟨B, hB⟩ := IsBoundedUnder.bddAbove_range (f := fun k ↦ ‖ℓ (w k)‖) ⟨max C 0, hev⟩
    rw [isBounded_iff_forall_norm_le]; refine ⟨B, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact hB ⟨k, rfl⟩
  obtain ⟨M, hM⟩ := hws.isVonNBounded_iff_seminorm_bddAbove.1 hvb p
  have hle : ∀ k, p.1 (F (z k) - F z₀) ≤ max M 0 * ‖z k - z₀‖ := fun k ↦ by
    rcases eq_or_ne (z k) z₀ with heq | hne
    · simp [heq]
    · have hpos : 0 < ‖z k - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have hwM : p.1 (w k) ≤ max M 0 := (hM ⟨w k, ⟨k, rfl⟩, rfl⟩).trans (le_max_left _ _)
      simp only [w, map_smul_eq_mul, norm_inv, Complex.norm_real, norm_norm] at hwM
      rwa [inv_mul_le_iff₀ hpos, mul_comm] at hwM
  have hlim : Tendsto (fun k ↦ max M 0 * ‖z k - z₀‖) atTop (𝓝 0) := by
    simpa using (((tendsto_nhdsWithin_iff.1 hztend).1.sub_const z₀).norm).const_mul (max M 0)
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
  linarith [(hz k).2.2, hle k]

private lemma isWeaklyHolomorphicOnMV_cons_slice {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {F : (Fin (n + 1) → ℂ) → X} {Ω : Set (Fin (n + 1) → ℂ)}
    (hf : IsWeaklyHolomorphicOnMV F Ω) (ζ₀ : ℂ) :
    IsWeaklyHolomorphicOnMV (fun ζ' ↦ F (Fin.cons ζ₀ ζ')) {ζ' | Fin.cons ζ₀ ζ' ∈ Ω} := by
  rw [isWeaklyHolomorphicOnMV_def] at hf ⊢
  refine ⟨hf.1.preimage (continuous_finCons _ _ continuous_const continuous_id), fun ℓ ↦ ?_⟩
  exact (hf.2 ℓ).comp (differentiable_pi.2 fun i ↦ Fin.cases (differentiable_const _)
    (fun j ↦ differentiable_apply j) i).differentiableOn fun _ h ↦ h

private lemma partialDeriv_zero_eq {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (F : (Fin n → ℂ) → X) (z : Fin n → ℂ) :
    partialDeriv (0 : Fin n → ℕ) F z = F z := by
  induction n with
  | zero => rw [partialDeriv_zero]; exact congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
    rw [partialDeriv_succ, Pi.zero_apply, LocallyConvex.iteratedComplexDeriv_zero]
    exact (ih _ _).trans (congrArg F (Fin.cons_self_tail z))

private lemma summable_norm_pi_prod {n : ℕ} {g : Fin n → ℕ → ℂ}
    (hg : ∀ i, Summable fun m ↦ ‖g i m‖) :
    Summable fun k : Fin n → ℕ ↦ ‖∏ i : Fin n, g i (k i)‖ := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)
    rw [← e.summable_iff]
    refine ((hg 0).mul_of_nonneg (ih fun j ↦ hg j.succ) (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).congr fun q ↦ ?_
    simp only [Function.comp_apply, e, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, norm_mul]

private lemma tsum_prod_fin {n : ℕ} {g : Fin n → ℕ → ℂ} (hg : ∀ i, Summable fun m ↦ ‖g i m‖) :
    (∏ i : Fin n, ∑' m : ℕ, g i m) = ∑' k : Fin n → ℕ, ∏ i : Fin n, g i (k i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)
    rw [Fin.prod_univ_succ, ih (fun j ↦ hg j.succ),
      tsum_mul_tsum_of_summable_norm (hg 0) (summable_norm_pi_prod fun j ↦ hg j.succ),
      ← e.tsum_eq]
    refine tsum_congr fun q ↦ ?_
    simp only [e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

private lemma summable_pi_pow_sum {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun k : Fin n → ℕ ↦ q ^ (∑ i : Fin n, k i) := by
  have hg : ∀ i : Fin n, Summable fun m : ℕ ↦ ‖(q : ℂ) ^ m‖ := fun _ ↦ by
    simpa [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0] using
      summable_geometric_of_lt_one hq0 hq1
  refine (summable_norm_pi_prod hg).congr fun k ↦ ?_
  rw [norm_prod]
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0,
    Finset.prod_pow_eq_pow_sum]

private lemma isWeaklyHolomorphicOnMV_polydisc_of_powerSeries {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] {n : ℕ} {F : (Fin n → ℂ) → X} {lam : Fin n → ℂ} {ε : ℝ}
    (hε : 0 < ε) {a : (Fin n → ℕ) → X}
    (hsumm : ∀ p : Seminorm ℂ X, Continuous p → ∀ r ∈ Set.Ico (0 : ℝ) ε,
      Summable fun k : Fin n → ℕ ↦ p (a k) * r ^ (∑ i, k i))
    (hsum : ∀ z ∈ polydisc lam ε,
      HasSum (fun k : Fin n → ℕ ↦ mvMonomial (z - lam) k • a k) (F z)) :
    IsWeaklyHolomorphicOnMV F (polydisc lam ε) := by
  rw [isWeaklyHolomorphicOnMV_def]; refine ⟨isOpen_polydisc lam ε, fun ℓ z₀ hz₀ ↦ ?_⟩
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hz₀_r₁⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < ε ∧ z₀ ∈ polydisc lam r₁ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨ε / 2, half_pos hε, half_lt_self hε, mem_polydisc.2 fun i ↦ Fin.elim0 i⟩
    · have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
      let m : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖z₀ i - lam i‖
      have hm0 : 0 ≤ m := (norm_nonneg _).trans
        (Finset.le_sup' (f := fun i ↦ ‖z₀ i - lam i‖) (Finset.mem_univ ⟨0, hn⟩))
      have hmε : m < ε := (Finset.sup'_lt_iff _).2 fun i _ ↦ (mem_polydisc.1 hz₀) i
      refine ⟨(m + ε) / 2, by linarith, by linarith, mem_polydisc.2 fun i ↦ ?_⟩
      exact (Finset.le_sup' (f := fun j ↦ ‖z₀ j - lam j‖) (Finset.mem_univ i)).trans_lt
        (by linarith)
  let M : (Fin n → ℕ) → ℝ := fun k ↦ ‖ℓ (a k)‖ * r₁ ^ (∑ i, k i)
  have hM : Summable M := hsumm ((normSeminorm ℂ ℂ).comp ℓ.toLinearMap)
    (continuous_norm.comp ℓ.continuous) r₁ ⟨hr₁_pos.le, hr₁_lt⟩
  let g : (Fin n → ℕ) → (Fin n → ℂ) → ℂ := fun k z ↦ mvMonomial (z - lam) k * ℓ (a k)
  have hbd : ∀ z ∈ polydisc lam r₁, ∀ k, ‖g k z‖ ≤ M k := fun z hz k ↦ by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_mvMonomial_le_of_forall_le (w := z - lam)
      (fun i ↦ ((mem_polydisc.1 hz) i).le) k) (norm_nonneg (ℓ (a k)))).trans_eq (mul_comm _ _)
  have hg_diff : ∀ k, DifferentiableOn ℂ (g k) (polydisc lam r₁) := fun k ↦ by
    simp only [g, mvMonomial_def, Pi.sub_apply]
    exact DifferentiableOn.fun_mul
      (fun z _ ↦ ((HasFDerivAt.finsetProd fun i _ ↦ ((by fun_prop :
        Differentiable ℂ fun w : Fin n → ℂ ↦ (w i - lam i) ^ k i) z).hasFDerivAt
        ).differentiableAt).differentiableWithinAt)
      (differentiableOn_const _)
  have hunif : TendstoUniformlyOn (fun s : Finset (Fin n → ℕ) ↦ fun z ↦ ∑ k ∈ s, g k z)
      (fun z ↦ ℓ (F z)) atTop (polydisc lam r₁) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
    obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.1 hM (δ / 2) (half_pos hδ)
    refine eventually_atTop.2 ⟨s₀, fun s hs z hz ↦ ?_⟩
    have hzε : z ∈ polydisc lam ε := mem_polydisc.2 fun i ↦ ((mem_polydisc.1 hz) i).trans hr₁_lt
    have hsum_ℓ := (hsum z hzε).map ℓ ℓ.continuous
    have hts_ℓ : Summable fun k ↦ g k z := by
      simpa only [Function.comp_def, map_smul, smul_eq_mul] using hsum_ℓ.summable
    have htail := seminorm_tsum_sub_sum_le hts_ℓ (normSeminorm ℂ ℂ) continuous_norm
      (fun k ↦ hbd z hz k) s fun t hdisj ↦
      (Real.le_norm_self _).trans (hs₀ t (Disjoint.mono_right hs hdisj)).le
    have heq : ℓ (F z) = ∑' k, g k z := by
      simpa only [Function.comp_def, map_smul, smul_eq_mul] using hsum_ℓ.tsum_eq.symm
    rw [dist_eq_norm, heq]
    exact htail.trans_lt (half_lt_self hδ)
  have hdiff := hunif.differentiableOn (Eventually.of_forall fun s ↦
    DifferentiableOn.fun_sum fun k _ ↦ hg_diff k) (isOpen_polydisc lam r₁)
  exact (hdiff.differentiableAt ((isOpen_polydisc lam r₁).mem_nhds hz₀_r₁)).differentiableWithinAt

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
  [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X]
  [T2Space X] [SeqCompleteSpace X]

private lemma differentiableOn_cons_fst_slice {n : ℕ} {F : (Fin (n + 1) → ℂ) → X}
    {Ω : Set (Fin (n + 1) → ℂ)} (hf : IsWeaklyHolomorphicOnMV F Ω) (ζ' : Fin n → ℂ) :
    DifferentiableOn ℂ (fun u ↦ F (Fin.cons u ζ')) {u | Fin.cons u ζ' ∈ Ω} := by
  rw [isWeaklyHolomorphicOnMV_def] at hf
  refine (differentiableOn_iff_forall_strongDual_of_seqComplete
    (hf.1.preimage (continuous_finCons _ _ continuous_id continuous_const))).2 fun ℓ ↦ ?_
  exact (hf.2 ℓ).comp (differentiable_pi.2 fun i ↦ Fin.cases differentiable_id
    (fun _ ↦ differentiable_const _) i).differentiableOn fun _ h ↦ h

private lemma isOpen_forall_mem_closedPolydisc_cons {n : ℕ} {Ω : Set (Fin (n + 1) → ℂ)}
    (hΩ : IsOpen Ω) (lam' : Fin n → ℂ) (r' : Fin n → ℝ) :
    IsOpen {u : ℂ | ∀ ζ' ∈ closedPolydisc lam' r', Fin.cons u ζ' ∈ Ω} := by
  rw [isOpen_iff_mem_nhds]; intro u₀ hu₀
  have hV : IsOpen {q : ℂ × (Fin n → ℂ) | Fin.cons q.1 q.2 ∈ Ω} :=
    hΩ.preimage (continuous_finCons _ _ continuous_fst continuous_snd)
  obtain ⟨U, V, hU, _, hu₀U, hKV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := u₀))
    (isCompact_closedPolydisc lam' r') hV fun ⟨u, ζ'⟩ ⟨hu, hζ'⟩ ↦ by
      cases Set.mem_singleton_iff.1 hu; exact hu₀ ζ' hζ'
  exact mem_nhds_iff.2 ⟨U, fun u hu ζ' hζ' ↦ hUV (Set.mk_mem_prod hu (hKV hζ')),
    hU, hu₀U (Set.mem_singleton u₀)⟩

private lemma iteratedCircleIntegralAt_smul_const {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ)
    {φ : (Fin n → ℂ) → ℂ} (hφ : ContinuousOn φ (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|))
    (x : X) :
    iteratedCircleIntegralAt c r (fun ζ ↦ φ ζ • x) = (iteratedCircleIntegralAt c r φ) • x := by
  rw [LocallyConvex.eq_iff_forall_strongDual]; intro ℓ
  rw [map_iteratedCircleIntegralAt c r (hφ.fun_smul continuousOn_const) ℓ, map_smul, smul_eq_mul]
  have hφ' : ContinuousOn (fun ζ ↦ ℓ (φ ζ • x))
      (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|) :=
    ℓ.continuous.comp_continuousOn (hφ.fun_smul continuousOn_const)
  rw [iteratedCircleIntegralAt_congr (X := ℂ) c r hφ' (fun ζ _ ↦ by
    rw [map_smul, smul_eq_mul, mul_comm])]
  simpa only [smul_eq_mul, mul_comm (ℓ x)] using
    iteratedCircleIntegralAt_const_smul (X := ℂ) (ℓ x) c r hφ

/-- Multidimensional Cauchy integral formula for all higher-order complex partial derivatives
`partialDeriv v F z` in a sequentially complete Hausdorff locally convex complex space. -/
theorem partialDeriv_eq_cauchy_mv {n : ℕ} (v : Fin n → ℕ) {F : (Fin n → ℂ) → X}
    {Ω : Set (Fin n → ℂ)} (hf : IsWeaklyHolomorphicOnMV F Ω) {lam : Fin n → ℂ}
    {r : Fin n → ℝ} (hcb : closedPolydisc lam r ⊆ Ω) (hr : ∀ i : Fin n, 0 < r i)
    {z : Fin n → ℂ} (hz : ∀ i : Fin n, ‖z i - lam i‖ < r i) :
    partialDeriv v F z =
      (∏ i : Fin n, ((v i).factorial : ℂ)) • ((2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹ •
        iteratedCircleIntegralAt lam r
          (fun ζ ↦ (∏ i : Fin n, ((ζ i - z i) ^ (v i + 1))⁻¹) • F ζ) := by
  induction n with
  | zero => simp [partialDeriv_zero, iteratedCircleIntegralAt_zero, Subsingleton.elim _ z]
  | succ n ih =>
    have hΩ : IsOpen Ω := (isWeaklyHolomorphicOnMV_def F Ω).1 hf |>.1
    let K' := closedPolydisc (Fin.tail lam) (Fin.tail r)
    let U₀ : Set ℂ := {u | ∀ ζ' ∈ K', Fin.cons u ζ' ∈ Ω}
    have hU₀ : IsOpen U₀ := isOpen_forall_mem_closedPolydisc_cons hΩ _ _
    have hcb₀ : Metric.closedBall (lam 0) (r 0) ⊆ U₀ := fun u hu ζ' hζ' ↦
      hcb (mem_closedPolydisc.2 fun i ↦ Fin.cases
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
        (fun j ↦ (mem_closedPolydisc.1 hζ') j) i)
    let S' := Set.pi Set.univ fun j ↦ Metric.sphere (Fin.tail lam j) |Fin.tail r j|
    let C' : ℂ := (∏ j : Fin n, ((Fin.tail v j).factorial : ℂ)) *
      ((2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹
    let G : ℂ × (Fin n → ℂ) → X := fun q ↦
      (∏ j : Fin n, ((q.2 j - Fin.tail z j) ^ (Fin.tail v j + 1))⁻¹) • F (Fin.cons q.1 q.2)
    have hS'_sub : S' ⊆ K' := sphere_subset_closedPolydisc_sub Subset.rfl fun j ↦ hr j.succ
    have hG_cont : ContinuousOn G (U₀ ×ˢ S') :=
      ((continuousOn_prod_inv_pow (Fin.tail lam) (Fin.tail z) (Fin.tail r) (Fin.tail v)
        (fun j ↦ hr j.succ) (fun j ↦ hz j.succ)).comp continuous_snd.continuousOn
        fun _ (hq : _ ∈ U₀ ×ˢ S') ↦ hq.2).fun_smul
        ((continuousOn_of_isWeaklyHolomorphicOnMV hf).comp
          (continuous_finCons _ _ continuous_fst continuous_snd).continuousOn
          fun _ hq ↦ hq.1 _ (hS'_sub hq.2))
    have hG_diff : ∀ ζ' ∈ S', DifferentiableOn ℂ (fun u ↦ G (u, ζ')) U₀ := fun ζ' hζ' ↦
      differentiableOn_const_smul_open hU₀
        (∏ j : Fin n, ((ζ' j - Fin.tail z j) ^ (Fin.tail v j + 1))⁻¹)
        ((differentiableOn_cons_fst_slice hf ζ').mono fun u hu ↦ hu _ (hS'_sub hζ'))
    let g : ℂ → X := fun u ↦ C' • iteratedCircleIntegralAt (Fin.tail lam) (Fin.tail r)
      (fun ζ' ↦ G (u, ζ'))
    have hg_diff : DifferentiableOn ℂ g U₀ := fun u hu ↦
      (LocallyConvex.hasDerivAt_const_smul_tvs C'
        (hasDerivAt_iteratedCircleIntegralAt_param hU₀ (Fin.tail lam) (Fin.tail r)
          hG_cont hG_diff hu)).hasFDerivAt.differentiableAt.differentiableWithinAt
    have heq : EqOn (fun u ↦ partialDeriv (Fin.tail v) (fun ζ' ↦ F (Fin.cons u ζ')) (Fin.tail z))
        g U₀ := fun u hu ↦ by
      have hsub : closedPolydisc (Fin.tail lam) (Fin.tail r) ⊆ {ζ' | Fin.cons u ζ' ∈ Ω} := hu
      dsimp only [g, G, C']; rw [mul_smul]
      exact ih (Fin.tail v) (isWeaklyHolomorphicOnMV_cons_slice hf u) hsub
        (fun j ↦ hr j.succ) (fun j ↦ hz j.succ)
    rw [partialDeriv_succ, LocallyConvex.iteratedComplexDeriv_congr_of_eventuallyEq (v 0)
        (Filter.eventuallyEq_of_mem (hU₀.mem_nhds (hcb₀ (Metric.ball_subset_closedBall
          (by simpa [Metric.mem_ball, dist_eq_norm] using hz 0)))) heq),
      iteratedComplexDeriv_eq_cauchy_1d_of_seqComplete hU₀ hg_diff (hr 0) hcb₀
        (by simpa [Metric.mem_ball, dist_eq_norm] using hz 0) (v 0)]
    have himg := image_circleMap_subset_sphere (lam 0) (r 0)
    have hcont_c : ContinuousOn (fun ζ₀ ↦ ((ζ₀ - z 0) ^ (v 0 + 1))⁻¹ •
        iteratedCircleIntegralAt (Fin.tail lam) (Fin.tail r) (fun ζ' ↦ G (ζ₀, ζ')))
        (Metric.sphere (lam 0) |r 0|) :=
      (continuousOn_sphere_sub_inv_pow (v 0 + 1) (z 0) _ fun ζ₀ hζ₀ ↦
        sub_ne_zero_of_sphere (sphere_dist_eq (hr 0) hζ₀) (hz 0)).fun_smul
        (continuousOn_iteratedCircleIntegralAt_param (Fin.tail lam) (Fin.tail r)
          (hG_cont.mono (Set.prod_mono (sphere_abs_subset_closedBall (hr 0) hcb₀) Subset.rfl)))
    rw [LocallyConvex.lcsContourIntegral_congr_of_seqComplete
        (LocallyConvex.isPiecewiseC1On_circleMap _ _)
        (((continuousOn_sphere_sub_inv_pow (v 0 + 1) (z 0) _ fun ζ₀ hζ₀ ↦
          sub_ne_zero_of_sphere (sphere_dist_eq (hr 0) hζ₀) (hz 0)).fun_smul
          (hg_diff.continuousOn.mono (sphere_abs_subset_closedBall (hr 0) hcb₀))).mono himg)
        (fun _ _ ↦ smul_comm _ _ _),
      LocallyConvex.lcsContourIntegral_const_smul_of_seqComplete C'
        (LocallyConvex.isPiecewiseC1On_circleMap _ _) (hcont_c.mono himg)]
    have hpull : ∀ ζ₀ ∈ Metric.sphere (lam 0) |r 0|,
        ((ζ₀ - z 0) ^ (v 0 + 1))⁻¹ •
          iteratedCircleIntegralAt (Fin.tail lam) (Fin.tail r) (fun ζ' ↦ G (ζ₀, ζ')) =
        iteratedCircleIntegralAt (Fin.tail lam) (Fin.tail r)
          (fun ζ' ↦ (∏ i : Fin (n + 1),
            (((Fin.cons ζ₀ ζ' : Fin (n + 1) → ℂ) i - z i) ^ (v i + 1))⁻¹) •
            F (Fin.cons ζ₀ ζ')) := fun ζ₀ hζ₀ ↦ by
      have hG_slice : ContinuousOn (fun ζ' ↦ G (ζ₀, ζ')) S' :=
        hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hζ' ↦ ⟨hcb₀ (Metric.sphere_subset_closedBall
            (by simpa [abs_of_pos (hr 0)] using hζ₀)), hζ'⟩
      rw [← iteratedCircleIntegralAt_const_smul ((ζ₀ - z 0) ^ (v 0 + 1))⁻¹ _ _ hG_slice]
      refine iteratedCircleIntegralAt_congr _ _ (continuousOn_const.fun_smul hG_slice)
        fun ζ' _ ↦ ?_
      simp only [G, smul_smul, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; rfl
    rw [LocallyConvex.lcsContourIntegral_congr_of_seqComplete
        (LocallyConvex.isPiecewiseC1On_circleMap _ _) (hcont_c.mono himg)
        (fun ζ₀ hζ₀ ↦ hpull ζ₀ (himg hζ₀)),
      ← iteratedCircleIntegralAt_succ lam r
        (fun ζ ↦ (∏ i : Fin (n + 1), ((ζ i - z i) ^ (v i + 1))⁻¹) • F ζ)]
    simp_rw [smul_smul]; congr 1
    simp only [C', Fin.prod_univ_succ, pow_succ', mul_inv]
    have htail : (∏ j : Fin n, ((Fin.tail v j).factorial : ℂ)) =
        ∏ j : Fin n, ((v j.succ).factorial : ℂ) := rfl
    rw [htail]; ring

/-- Multidimensional Cauchy integral formula in a sequentially complete Hausdorff locally convex
complex space. -/
theorem cauchyIntegralFormula_mv {n : ℕ} {F : (Fin n → ℂ) → X} {Ω : Set (Fin n → ℂ)}
    (hf : IsWeaklyHolomorphicOnMV F Ω) {lam : Fin n → ℂ} {r : Fin n → ℝ}
    (hcb : closedPolydisc lam r ⊆ Ω) (hr : ∀ i : Fin n, 0 < r i) {z : Fin n → ℂ}
    (hz : ∀ i : Fin n, ‖z i - lam i‖ < r i) :
    F z = ((2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹ •
      iteratedCircleIntegralAt lam r (fun ζ ↦ (∏ i : Fin n, (ζ i - z i)⁻¹) • F ζ) := by
  have hmv := partialDeriv_eq_cauchy_mv (0 : Fin n → ℕ) hf hcb hr hz
  simpa [partialDeriv_zero_eq] using hmv

/-- Every higher-order complex partial derivative `partialDeriv v F` of a weakly holomorphic
function on `Ω` is weakly holomorphic on `Ω`. -/
theorem isWeaklyHolomorphicOnMV_partialDeriv {n : ℕ} (v : Fin n → ℕ) {F : (Fin n → ℂ) → X}
    {Ω : Set (Fin n → ℂ)} (hf : IsWeaklyHolomorphicOnMV F Ω) :
    IsWeaklyHolomorphicOnMV (partialDeriv v F) Ω := by
  have hΩ : IsOpen Ω := (isWeaklyHolomorphicOnMV_def F Ω).1 hf |>.1
  rw [isWeaklyHolomorphicOnMV_def]; refine ⟨hΩ, fun ℓ z₀ hz₀ ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ z₀ hz₀
  let r : Fin n → ℝ := fun _ ↦ ε / 2
  have hr : ∀ i, 0 < r i := fun _ ↦ half_pos hε
  have hcb : closedPolydisc z₀ r ⊆ Ω := closedPolydisc_half_subset hε hball
  let S := Set.pi Set.univ fun i ↦ Metric.sphere (z₀ i) |r i|
  let C := (∏ i : Fin n, ((v i).factorial : ℂ)) * ((2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹
  let G : (Fin n → ℂ) × (Fin n → ℂ) → ℂ :=
    fun q ↦ (∏ i : Fin n, ((q.2 i - q.1 i) ^ (v i + 1))⁻¹) * ℓ (F q.2)
  have hG_cont : ContinuousOn G (polydisc z₀ (ε / 2) ×ˢ S) := by
    refine ContinuousOn.mul ?_ ((ℓ.continuous.comp_continuousOn
      ((continuousOn_of_isWeaklyHolomorphicOnMV hf).mono
        (sphere_subset_closedPolydisc_sub hcb hr))).comp continuousOn_snd fun _ hq ↦ hq.2)
    refine continuousOn_finsetProd Finset.univ fun i _ ↦ (((((continuous_apply i).comp
      continuous_snd).sub ((continuous_apply i).comp continuous_fst)).pow _).continuousOn).inv₀
      fun q hq ↦ pow_ne_zero _ (sub_ne_zero_of_sphere
        (sphere_dist_eq (hr i) (hq.2 i (Set.mem_univ i))) ((mem_polydisc.1 hq.1) i))
  let g : (Fin n → ℂ) → ℂ := fun z ↦ C * iteratedCircleIntegralAt z₀ r (fun ζ ↦ G (z, ζ))
  have hg_cont : ContinuousOn g (polydisc z₀ (ε / 2)) :=
    continuousOn_const.mul (continuousOn_iteratedCircleIntegralAt_param z₀ r hG_cont)
  have hg_sep : ∀ z ∈ polydisc z₀ (ε / 2), ∀ i : Fin n,
      DifferentiableAt ℂ (fun w ↦ g (Function.update z i w)) (z i) := fun z hz i ↦ by
    have hH_cont : ContinuousOn (fun q : ℂ × (Fin n → ℂ) ↦ G (Function.update z i q.1, q.2))
        (Metric.ball (z₀ i) (ε / 2) ×ˢ S) :=
      hG_cont.comp
        (((continuous_update i).comp ((continuous_const (y := z)).prodMk continuous_fst)).prodMk
          continuous_snd).continuousOn fun ⟨w, ζ⟩ ⟨hw, hζ⟩ ↦ ⟨mem_polydisc.2 fun j ↦ by
            by_cases hji : j = i
            · subst hji; simpa [Metric.mem_ball, dist_eq_norm] using hw
            · simp only [Function.update_of_ne hji]; exact (mem_polydisc.1 hz) j, hζ⟩
    have hH_diff : ∀ ζ ∈ S, DifferentiableOn ℂ (fun w ↦ G (Function.update z i w, ζ))
        (Metric.ball (z₀ i) (ε / 2)) := fun ζ hζ ↦ by
      dsimp only [G]
      refine (DifferentiableOn.fun_finsetProd fun j _ ↦ by
        have hdj : Differentiable ℂ (fun w ↦ ζ j - Function.update z i w j) := by
          by_cases hji : j = i
          · rw [hji]; simp only [Function.update_self]; fun_prop
          · simp only [Function.update_of_ne hji]; exact differentiable_const _
        exact (hdj.differentiableOn.fun_pow _).fun_inv fun w hw ↦ pow_ne_zero _
          (sub_ne_zero_of_sphere (sphere_dist_eq (hr j) (hζ j (Set.mem_univ j))) (by
            by_cases hji : j = i
            · rw [hji, Function.update_self]; simpa [Metric.mem_ball, dist_eq_norm] using hw
            · simp only [Function.update_of_ne hji]; exact (mem_polydisc.1 hz) j))).fun_mul
        (differentiableOn_const _)
    exact ((hasDerivAt_iteratedCircleIntegralAt_param Metric.isOpen_ball z₀ r hH_cont hH_diff
      (by simpa [Metric.mem_ball, dist_eq_norm] using (mem_polydisc.1 hz) i)).const_mul
      C).differentiableAt
  have heq : EqOn (fun z ↦ ℓ (partialDeriv v F z)) g (polydisc z₀ (ε / 2)) := fun z hz ↦ by
    have hI_cont := continuousOn_cauchyMVIntegrand (continuousOn_of_isWeaklyHolomorphicOnMV hf) v
      hcb hr (mem_polydisc.1 hz)
    dsimp only
    rw [partialDeriv_eq_cauchy_mv v hf hcb hr (mem_polydisc.1 hz), map_smul, map_smul,
      map_iteratedCircleIntegralAt z₀ r hI_cont ℓ]
    simp only [g, G, C, smul_eq_mul, map_smul, mul_assoc]
  exact (((osgood_lemma_scalar (isOpen_polydisc z₀ (ε / 2)) hg_cont hg_sep).congr
    heq).differentiableAt ((isOpen_polydisc z₀ (ε / 2)).mem_nhds
      (mem_polydisc.2 fun _ ↦ by simp [half_pos hε]))).differentiableWithinAt

/-- Continuous `ℂ`-linear functionals commute with `partialDeriv` on weakly holomorphic maps. -/
theorem apply_partialDeriv {n : ℕ} (v : Fin n → ℕ) {F : (Fin n → ℂ) → X} {Ω : Set (Fin n → ℂ)}
    (hf : IsWeaklyHolomorphicOnMV F Ω) (ℓ : StrongDual ℂ X) {z : Fin n → ℂ} (hz : z ∈ Ω) :
    ℓ (partialDeriv v F z) = partialDeriv v (fun w ↦ ℓ (F w)) z := by
  have hΩ : IsOpen Ω := (isWeaklyHolomorphicOnMV_def F Ω).1 hf |>.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ z hz
  let r : Fin n → ℝ := fun _ ↦ ε / 2
  have hr : ∀ i, 0 < r i := fun _ ↦ half_pos hε
  have hcb : closedPolydisc z r ⊆ Ω := closedPolydisc_half_subset hε hball
  have hz' : ∀ i : Fin n, ‖z i - z i‖ < r i := fun _ ↦ by simpa [r] using half_pos hε
  have hℓF : IsWeaklyHolomorphicOnMV (fun w ↦ ℓ (F w)) Ω := (isWeaklyHolomorphicOnMV_def _ _).2
    ⟨hΩ, fun φ ↦ ((isWeaklyHolomorphicOnMV_def F Ω).1 hf).2 (φ.comp ℓ)⟩
  have hI_cont := continuousOn_cauchyMVIntegrand (continuousOn_of_isWeaklyHolomorphicOnMV hf) v
    hcb hr hz'
  rw [partialDeriv_eq_cauchy_mv v hf hcb hr hz', partialDeriv_eq_cauchy_mv v hℓF hcb hr hz',
    map_smul, map_smul, map_iteratedCircleIntegralAt z r hI_cont ℓ]
  simp only [map_smul, smul_eq_mul]

private lemma continuousOn_monomial_cauchy_kernel {n : ℕ} (lam : Fin n → ℂ) {R : ℝ} (hR : 0 < R)
    (k v : Fin n → ℕ) :
    ContinuousOn
      (fun ζ : Fin n → ℂ ↦ ∏ i : Fin n, (ζ i - lam i) ^ k i * ((ζ i - lam i) ^ (v i + 1))⁻¹)
      (Set.pi Set.univ fun i ↦ Metric.sphere (lam i) |R|) :=
  continuousOn_finsetProd Finset.univ fun i _ ↦
    (((continuous_apply i).continuousOn.fun_sub continuousOn_const).fun_pow _).fun_mul
      (((continuous_apply i).continuousOn.fun_sub continuousOn_const).fun_pow _ |>.fun_inv₀
        fun ζ hζ ↦ pow_ne_zero _ (norm_pos_iff.1 (by
          rw [sphere_dist_eq hR (hζ i (Set.mem_univ i))]; exact hR)))

private lemma norm_monomial_cauchy_kernel_eq {n : ℕ} {lam : Fin n → ℂ} {R : ℝ} (hR : 0 < R)
    (k v : Fin n → ℕ) {ζ : Fin n → ℂ}
    (hζ : ζ ∈ Set.pi Set.univ fun i ↦ Metric.sphere (lam i) |R|) :
    ‖∏ i : Fin n, (ζ i - lam i) ^ k i * ((ζ i - lam i) ^ (v i + 1))⁻¹‖ =
      R⁻¹ ^ (n + ∑ i, v i) * R ^ (∑ i, k i) := by
  rw [norm_prod]
  calc ∏ i : Fin n, ‖(ζ i - lam i) ^ k i * ((ζ i - lam i) ^ (v i + 1))⁻¹‖
      = ∏ i : Fin n, R ^ k i * R⁻¹ ^ (v i + 1) := Finset.prod_congr rfl fun i _ ↦ by
        rw [norm_mul, norm_pow, norm_inv, norm_pow, sphere_dist_eq hR (hζ i (Set.mem_univ i)),
          inv_pow]
    _ = (∏ i : Fin n, R⁻¹ ^ (v i + 1)) * (∏ i : Fin n, R ^ k i) := by
        rw [Finset.prod_mul_distrib, mul_comm]
    _ = R⁻¹ ^ (n + ∑ i, v i) * R ^ (∑ i, k i) := by
        simp_rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_comm n]

/-- Equivalence between local polydisc power-series holomorphicity and joint weak holomorphicity
in sequentially complete Hausdorff locally convex complex spaces. -/
theorem isHolomorphicOnMV_iff_isWeaklyHolomorphicOnMV {n : ℕ} (F : (Fin n → ℂ) → X)
    (Ω : Set (Fin n → ℂ)) :
    IsHolomorphicOnMV F Ω ↔ IsWeaklyHolomorphicOnMV F Ω := by
  constructor
  · intro hF; rw [isHolomorphicOnMV_def] at hF; rw [isWeaklyHolomorphicOnMV_def]
    refine ⟨hF.1, fun ℓ z₀ hz₀ ↦ ?_⟩
    obtain ⟨ε, hε, _, a, hsumm, hsum⟩ := hF.2 z₀ hz₀
    have hwh := (isWeaklyHolomorphicOnMV_def F (polydisc z₀ ε)).1
      (isWeaklyHolomorphicOnMV_polydisc_of_powerSeries hε hsumm hsum)
    exact ((hwh.2 ℓ).differentiableAt ((isOpen_polydisc z₀ ε).mem_nhds
      (mem_polydisc.2 fun _ ↦ by simpa using hε))).differentiableWithinAt
  · intro hf; have hΩ := (isWeaklyHolomorphicOnMV_def F Ω).1 hf |>.1
    rw [isHolomorphicOnMV_def]; refine ⟨hΩ, fun lam hlam ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hΩ lam hlam
    let R : ℝ := δ / 2; have hR : 0 < R := half_pos hδ
    have hcb : closedPolydisc lam (fun _ ↦ R) ⊆ Ω := closedPolydisc_half_subset hδ hball
    let a : (Fin n → ℕ) → X := fun k ↦
      (∏ i : Fin n, ((k i).factorial : ℂ))⁻¹ • partialDeriv k F lam
    have hsumm : ∀ p : Seminorm ℂ X, Continuous p → ∀ r ∈ Set.Ico (0 : ℝ) (R / 2),
        Summable fun k : Fin n → ℕ ↦ p (a k) * r ^ (∑ i, k i) := by
      intro p hp r ⟨hr0, hrR2⟩
      have hcont : ContinuousOn F (Set.pi Set.univ fun i ↦ Metric.sphere (lam i) |R|) :=
        (continuousOn_of_isWeaklyHolomorphicOnMV hf).mono
          (sphere_subset_closedPolydisc_sub hcb fun _ ↦ hR)
      obtain ⟨M, _, hpM⟩ := exists_seminorm_bound_on_compact
        (isCompact_univ_pi fun i ↦ isCompact_sphere (lam i) |R|) hcont p hp
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (apply_nonneg p _) (pow_nonneg hr0 _))
        (fun k ↦ ?_) ((summable_pi_pow_sum (div_nonneg hr0 hR.le)
          ((div_lt_one hR).2 (hrR2.trans (half_lt_self hR)))).mul_left M)
      have hpd : p (a k) ≤ M * R⁻¹ ^ (∑ i, k i) := by
        have hz0 : ∀ i : Fin n, ‖lam i - lam i‖ < R := fun _ ↦ by simpa using hR
        rw [show a k = (∏ i : Fin n, ((k i).factorial : ℂ))⁻¹ • partialDeriv k F lam from rfl,
          partialDeriv_eq_cauchy_mv k hf hcb (fun _ ↦ hR) hz0, smul_smul,
          inv_mul_cancel₀ (prod_factorial_ne_zero k), one_smul, map_smul_eq_mul,
          norm_two_pi_I_pow_inv n]
        have hci := seminorm_iteratedCircleIntegralAt_le lam (fun _ ↦ R)
          (continuousOn_cauchyMVIntegrand (continuousOn_of_isWeaklyHolomorphicOnMV hf)
            k hcb (fun _ ↦ hR) hz0) p hp (M := R⁻¹ ^ (n + ∑ i, k i) * M) fun ζ hζ ↦ by
          rw [map_smul_eq_mul, norm_prod]
          exact mul_le_mul (norm_prod_inv_pow_le hR fun i ↦ by
            rw [sphere_dist_eq hR (hζ i (Set.mem_univ i))]) (hpM ζ hζ) (apply_nonneg p _)
            (by positivity)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_of_pos hR] at hci
        calc (2 * Real.pi)⁻¹ ^ n * p _ ≤ (2 * Real.pi)⁻¹ ^ n *
              ((2 * Real.pi * R) ^ n * (R⁻¹ ^ (n + ∑ i, k i) * M)) :=
            mul_le_mul_of_nonneg_left hci (by positivity)
          _ = M * R⁻¹ ^ (∑ i, k i) := by
            rw [mul_pow, pow_add, inv_pow, inv_pow]
            have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
            have hRn : R ^ n ≠ 0 := pow_ne_zero n hR.ne'; field_simp
      calc p (a k) * r ^ (∑ i, k i) ≤ (M * R⁻¹ ^ (∑ i, k i)) * r ^ (∑ i, k i) :=
            mul_le_mul_of_nonneg_right hpd (pow_nonneg hr0 _)
        _ = M * (r / R) ^ (∑ i, k i) := by rw [div_eq_mul_inv, mul_pow]; ring
    refine ⟨R / 2, half_pos hR,
      polydisc_half_subset (half_pos hδ)
        ((Metric.ball_subset_ball (half_le_self hδ.le)).trans hball),
      a, hsumm, fun z hz ↦ ?_⟩
    have hsumm_z : Summable fun k : Fin n → ℕ ↦ mvMonomial (z - lam) k • a k :=
      LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦
        Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg p _) (fun k ↦ by
          rw [map_smul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_mvMonomial_le_of_forall_le
            (fun i ↦ norm_le_pi_norm (z - lam) i) k) (apply_nonneg p _))
          (hsumm p hp ‖z - lam‖ ⟨norm_nonneg _, norm_sub_lt_of_mem_polydisc (half_pos hR) hz⟩)
    have hsum_eq : ∑' k : Fin n → ℕ, mvMonomial (z - lam) k • a k = F z := by
      rw [LocallyConvex.eq_iff_forall_strongDual]; intro ℓ
      rw [(hsumm_z.hasSum.map ℓ ℓ.continuous).tsum_eq.symm]
      let S := Set.pi Set.univ fun i ↦ Metric.sphere (lam i) |R|
      have hcontF : ContinuousOn F S := (continuousOn_of_isWeaklyHolomorphicOnMV hf).mono
        (sphere_subset_closedPolydisc_sub hcb fun _ ↦ hR)
      obtain ⟨M, _, hpM⟩ := exists_seminorm_bound_on_compact
        (isCompact_univ_pi fun i ↦ isCompact_sphere (lam i) |R|) hcontF
        ((normSeminorm ℂ ℂ).comp ℓ.toLinearMap) (continuous_norm.comp ℓ.continuous)
      let g : (Fin n → ℕ) → (Fin n → ℂ) → ℂ := fun k ζ ↦
        (∏ i : Fin n, (z i - lam i) ^ k i * ((ζ i - lam i) ^ (k i + 1))⁻¹) * ℓ (F ζ)
      have hg_cont : ∀ k, ContinuousOn (g k) S := fun k ↦
        ((continuousOn_finsetProd Finset.univ fun i _ ↦ continuousOn_const.mul
          (((continuous_apply i).continuousOn.fun_sub continuousOn_const).fun_pow _ |>.fun_inv₀
            fun ζ hζ ↦ pow_ne_zero _ (norm_pos_iff.1 (by
              rw [sphere_dist_eq hR (hζ i (Set.mem_univ i))]; exact hR))))).mul
          (ℓ.continuous.comp_continuousOn hcontF)
      have hM_sum : Summable fun k : Fin n → ℕ ↦
          R⁻¹ ^ n * (R / 2 * R⁻¹) ^ (∑ i, k i) * M := by
        refine ((summable_pi_pow_sum (q := (R / 2) * R⁻¹) (by positivity) ?_).mul_left _
          ).mul_right _
        rw [← div_eq_mul_inv, div_lt_one hR]; exact half_lt_self hR
      have hg_bd : ∀ k, ∀ ζ ∈ S, ‖g k ζ‖ ≤ R⁻¹ ^ n * (R / 2 * R⁻¹) ^ (∑ i, k i) * M := by
        intro k ζ hζ; rw [norm_mul, norm_prod]
        refine mul_le_mul ?_ (hpM ζ hζ) (norm_nonneg _) (by positivity)
        calc ∏ i : Fin n, ‖(z i - lam i) ^ k i * ((ζ i - lam i) ^ (k i + 1))⁻¹‖
            ≤ ∏ i : Fin n, (R / 2) ^ k i * R⁻¹ ^ (k i + 1) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
                rw [norm_mul, norm_pow, norm_inv, norm_pow,
                  sphere_dist_eq hR (hζ i (Set.mem_univ i)), inv_pow]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
                  ((mem_polydisc.1 hz) i).le _) (by positivity)
          _ = ∏ i : Fin n, R⁻¹ * (R / 2 * R⁻¹) ^ k i :=
              Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ', mul_pow]; ring
          _ = R⁻¹ ^ n * (R / 2 * R⁻¹) ^ (∑ i, k i) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                Finset.prod_pow_eq_pow_sum]
      have hterm : ∀ k : Fin n → ℕ, mvMonomial (z - lam) k * ℓ (a k) =
          ((2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹ *
            iteratedCircleIntegralAt lam (fun _ ↦ R) (g k) := fun k ↦ by
        have hz0 : ∀ i : Fin n, ‖lam i - lam i‖ < R := fun _ ↦ by simpa using hR
        have hI := continuousOn_cauchyMVIntegrand (continuousOn_of_isWeaklyHolomorphicOnMV hf)
          k hcb (fun _ ↦ hR) hz0
        rw [show a k = (∏ i : Fin n, ((k i).factorial : ℂ))⁻¹ • partialDeriv k F lam from rfl,
          partialDeriv_eq_cauchy_mv k hf hcb (fun _ ↦ hR) hz0, smul_smul,
          inv_mul_cancel₀ (prod_factorial_ne_zero k), one_smul, map_smul, smul_eq_mul,
          map_iteratedCircleIntegralAt lam (fun _ ↦ R) hI ℓ, mul_left_comm]
        congr 1
        have hℓI : ContinuousOn (fun ζ ↦ ℓ ((∏ i, ((ζ i - lam i) ^ (k i + 1))⁻¹) • F ζ)) S :=
          ℓ.continuous.comp_continuousOn hI
        rw [← smul_eq_mul, ← iteratedCircleIntegralAt_const_smul (X := ℂ) (mvMonomial (z - lam) k)
          lam (fun _ ↦ R) hℓI]
        refine iteratedCircleIntegralAt_congr (X := ℂ) lam (fun _ ↦ R)
          (continuousOn_const.fun_smul hℓI) fun ζ _ ↦ ?_
        simp only [smul_eq_mul, map_smul, mvMonomial_def, Pi.sub_apply]
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
      have hci_tsum := iteratedCircleIntegralAt_tsum_of_norm_bound (X := ℂ) lam (fun _ ↦ R)
        hg_cont fun p _ ↦ ⟨fun k ↦ p 1 * (R⁻¹ ^ n * (R / 2 * R⁻¹) ^ (∑ i, k i) * M),
          hM_sum.mul_left _, fun k ζ hζ ↦ by
            have hpeq : p (g k ζ) = ‖g k ζ‖ * p 1 := by
              conv_lhs => rw [← mul_one (g k ζ), ← smul_eq_mul, map_smul_eq_mul]
            rw [hpeq, mul_comm]; exact mul_le_mul_of_nonneg_left (hg_bd k ζ hζ) (apply_nonneg p _)⟩
      have heq_in : EqOn (fun ζ ↦ ∑' k, g k ζ)
          (fun ζ ↦ (∏ i : Fin n, (ζ i - z i)⁻¹) * ℓ (F ζ)) S := fun ζ hζ ↦ by
        simp only [g, tsum_mul_right]; congr 1
        have hgeom : ∀ i : Fin n, Summable fun m : ℕ ↦
            ‖(z i - lam i) ^ m * ((ζ i - lam i) ^ (m + 1))⁻¹‖ := fun i ↦ by
          refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
            ((summable_geometric_of_lt_one (by positivity)
              ((div_lt_one hR).2 (half_lt_self hR))).mul_left R⁻¹)
          rw [norm_mul, norm_pow, norm_inv, norm_pow, sphere_dist_eq hR (hζ i (Set.mem_univ i)),
            pow_succ', mul_inv, ← inv_pow, mul_left_comm, ← mul_pow, ← div_eq_mul_inv]
          gcongr; exact ((mem_polydisc.1 hz) i).le
        rw [← tsum_prod_fin hgeom]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hζi : ζ i - lam i ≠ 0 := norm_pos_iff.1 (by
          rw [sphere_dist_eq hR (hζ i (Set.mem_univ i))]; exact hR)
        have hlt1 : ‖(z i - lam i) / (ζ i - lam i)‖ < 1 := by
          rw [norm_div, sphere_dist_eq hR (hζ i (Set.mem_univ i)), div_lt_one hR]
          exact ((mem_polydisc.1 hz) i).trans (half_lt_self hR)
        have hsum_i : (∑' m : ℕ, (z i - lam i) ^ m * ((ζ i - lam i) ^ (m + 1))⁻¹) =
            (ζ i - lam i)⁻¹ * ∑' m : ℕ, ((z i - lam i) / (ζ i - lam i)) ^ m := by
          rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
          rw [pow_succ', mul_inv, div_pow, div_eq_mul_inv]; ring
        rw [hsum_i, tsum_geometric_of_norm_lt_one hlt1]
        have hsub_ne : ζ i - z i ≠ 0 := sub_ne_zero_of_sphere
          (sphere_dist_eq hR (hζ i (Set.mem_univ i)))
          (((mem_polydisc.1 hz) i).trans (half_lt_self hR))
        have hne1 : 1 - (z i - lam i) / (ζ i - lam i) ≠ 0 := fun h ↦ hsub_ne (by
          rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hζi] at h; linear_combination -h)
        field_simp [hζi, hsub_ne, hne1]; ring
      have hcif := cauchyIntegralFormula_mv hf hcb (fun _ ↦ hR) fun i ↦
        ((mem_polydisc.1 hz) i).trans (half_lt_self hR)
      have hI_z : ContinuousOn (fun ζ ↦ (∏ i : Fin n, (ζ i - z i)⁻¹) • F ζ) S := by
        simpa only [Pi.zero_apply, zero_add, pow_one] using continuousOn_cauchyMVIntegrand
          (continuousOn_of_isWeaklyHolomorphicOnMV hf) (0 : Fin n → ℕ) hcb (fun _ ↦ hR)
          fun i ↦ ((mem_polydisc.1 hz) i).trans (half_lt_self hR)
      have hℓ_int : ℓ (iteratedCircleIntegralAt lam (fun _ ↦ R)
            (fun ζ ↦ (∏ i : Fin n, (ζ i - z i)⁻¹) • F ζ)) =
          iteratedCircleIntegralAt lam (fun _ ↦ R)
            (fun ζ ↦ (∏ i : Fin n, (ζ i - z i)⁻¹) * ℓ (F ζ)) := by
        simpa only [map_smul, smul_eq_mul] using
          map_iteratedCircleIntegralAt lam (fun _ ↦ R) hI_z ℓ
      simp only [Function.comp_apply, map_smul, smul_eq_mul]
      rw [tsum_congr hterm, tsum_mul_left, ← hci_tsum,
        iteratedCircleIntegralAt_congr (X := ℂ) lam (fun _ ↦ R)
          (continuousOn_tsum hg_cont hM_sum fun k ζ hζ ↦ hg_bd k ζ hζ) heq_in,
        ← hℓ_int, ← smul_eq_mul, ← map_smul, ← hcif]
    exact hsum_eq ▸ hsumm_z.hasSum

/-- Uniqueness / Cauchy-Taylor formula for multivariable power-series coefficients:
`a v = (∏ i, (v i)!)⁻¹ • partialDeriv v F lam`. -/
theorem taylorCoeff_eq_partialDeriv {n : ℕ} {F : (Fin n → ℂ) → X} {lam : Fin n → ℂ} {ε : ℝ}
    (hε : 0 < ε) {a : (Fin n → ℕ) → X}
    (hsumm : ∀ p : Seminorm ℂ X, Continuous p → ∀ r ∈ Set.Ico (0 : ℝ) ε,
      Summable fun k : Fin n → ℕ ↦ p (a k) * r ^ (∑ i, k i))
    (hsum : ∀ z ∈ polydisc lam ε,
      HasSum (fun k : Fin n → ℕ ↦ mvMonomial (z - lam) k • a k) (F z))
    (v : Fin n → ℕ) :
    a v = (∏ i : Fin n, ((v i).factorial : ℂ))⁻¹ • partialDeriv v F lam := by
  let R : ℝ := ε / 2; have hR : 0 < R := half_pos hε
  have hwh := isWeaklyHolomorphicOnMV_polydisc_of_powerSeries hε hsumm hsum
  have hcb : closedPolydisc lam (fun _ ↦ R) ⊆ polydisc lam ε := fun w hw ↦ mem_polydisc.2 fun i ↦
    ((mem_closedPolydisc.1 hw) i).trans_lt (half_lt_self hε)
  have hz0 : ∀ i : Fin n, ‖lam i - lam i‖ < R := fun _ ↦ by simpa using hR
  rw [partialDeriv_eq_cauchy_mv v hwh hcb (fun _ ↦ hR) hz0, smul_smul,
    inv_mul_cancel₀ (prod_factorial_ne_zero v), one_smul]
  let S := Set.pi Set.univ fun i ↦ Metric.sphere (lam i) |R|
  have hci_tsum := iteratedCircleIntegralAt_tsum_of_norm_bound lam (fun _ ↦ R)
    (fun k ↦ (continuousOn_monomial_cauchy_kernel lam hR k v).fun_smul continuousOn_const)
    fun p hp ↦ ⟨fun k ↦ R⁻¹ ^ (n + ∑ i, v i) * (p (a k) * R ^ (∑ i, k i)),
      (hsumm p hp R ⟨hR.le, half_lt_self hε⟩).mul_left _, fun k ζ hζ ↦ by
        rw [map_smul_eq_mul, norm_monomial_cauchy_kernel_eq hR k v hζ]
        exact le_of_eq (by ring)⟩
  have heq_integrand : EqOn (fun ζ ↦ (∏ i : Fin n, ((ζ i - lam i) ^ (v i + 1))⁻¹) • F ζ)
      (fun ζ ↦ ∑' k : Fin n → ℕ,
        (∏ i : Fin n, (ζ i - lam i) ^ k i * ((ζ i - lam i) ^ (v i + 1))⁻¹) • a k) S :=
    fun ζ hζ ↦ by
      have hhs := ((hsum ζ (sphere_subset_closedPolydisc_sub hcb (fun _ ↦ hR) hζ)).const_smul
        (∏ i : Fin n, ((ζ i - lam i) ^ (v i + 1))⁻¹)).tsum_eq
      dsimp only; rw [← hhs]; refine tsum_congr fun k ↦ ?_
      simp only [mvMonomial_def, smul_smul, ← Finset.prod_mul_distrib, Pi.sub_apply]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ mul_comm _ _
  have hI_cont := continuousOn_cauchyMVIntegrand (continuousOn_of_isWeaklyHolomorphicOnMV hwh)
    v hcb (fun _ ↦ hR) hz0
  rw [iteratedCircleIntegralAt_congr lam (fun _ ↦ R) hI_cont heq_integrand, hci_tsum]
  have heval : ∀ k : Fin n → ℕ, iteratedCircleIntegralAt lam (fun _ ↦ R) (fun ζ ↦
      (∏ i : Fin n, (ζ i - lam i) ^ k i * ((ζ i - lam i) ^ (v i + 1))⁻¹) • a k) =
      (if k = v then (2 * (Real.pi : ℂ) * Complex.I) ^ n else 0) • a k := fun k ↦ by
    rw [iteratedCircleIntegralAt_smul_const lam (fun _ ↦ R)
        (continuousOn_monomial_cauchy_kernel lam hR k v) (a k),
      iteratedCircleIntegralAt_prod_scalar lam (fun _ ↦ R)
        (f := fun i z ↦ (z - lam i) ^ k i * ((z - lam i) ^ (v i + 1))⁻¹) fun i ↦
        (((continuousOn_id.fun_sub continuousOn_const).fun_pow _).fun_mul
          (((continuousOn_id.fun_sub continuousOn_const).fun_pow _).fun_inv₀ fun z hz ↦
            pow_ne_zero _ (norm_pos_iff.1 (by rw [id_eq, sphere_dist_eq hR hz]; exact hR))))]
    congr 1; simp_rw [circleIntegral_sub_pow_mul_inv_pow hR]
    by_cases hkv : k = v
    · subst hkv; simp
    · simp only [hkv, ↓reduceIte]
      have ⟨i, hi⟩ : ∃ i, k i ≠ v i := Function.ne_iff.1 hkv
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h ↦ absurd h hi)
  have htsum_ite : (∑' k : Fin n → ℕ,
      (if k = v then (2 * (Real.pi : ℂ) * Complex.I) ^ n else 0) • a k) =
      (2 * (Real.pi : ℂ) * Complex.I) ^ n • a v := by
    convert tsum_ite_eq v (fun k ↦ (2 * (Real.pi : ℂ) * Complex.I) ^ n • a k) using 2
    ext k; split_ifs <;> simp
  simp_rw [heval]; rw [htsum_ite, smul_smul, inv_mul_cancel₀ (two_pi_I_pow_ne_zero n), one_smul]

/-- Multivariable Weierstrass theorem in sequentially complete Hausdorff locally convex complex
spaces: locally uniformly convergent sequences of weakly holomorphic functions converge to a weakly
holomorphic limit, and all higher-order partial derivatives converge uniformly on compacta. -/
theorem weierstrass_mv {n : ℕ} {u : ℕ → (Fin n → ℂ) → X} {F : (Fin n → ℂ) → X}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    (hu : ∀ m, IsWeaklyHolomorphicOnMV (u m) Ω)
    (hunif : ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn u F atTop K) :
    IsWeaklyHolomorphicOnMV F Ω ∧
      ∀ (v : Fin n → ℕ) (K : Set (Fin n → ℂ)), K ⊆ Ω → IsCompact K →
        TendstoUniformlyOn (fun m ↦ partialDeriv v (u m)) (partialDeriv v F) atTop K := by
  have hF_wh : IsWeaklyHolomorphicOnMV F Ω := by
    rw [isWeaklyHolomorphicOnMV_def]; refine ⟨hΩ, fun ℓ z₀ hz₀ ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ z₀ hz₀
    have hcb : closedPolydisc z₀ (fun _ ↦ ε / 2) ⊆ Ω := closedPolydisc_half_subset hε hball
    have hpoly_sub : polydisc z₀ (ε / 2) ⊆ closedPolydisc z₀ (fun _ ↦ ε / 2) := fun _ hw ↦
      mem_closedPolydisc.2 fun i ↦ ((mem_polydisc.1 hw) i).le
    have hunif_ℓ := (ℓ.uniformContinuous.comp_tendstoUniformlyOn
      (hunif _ hcb (isCompact_closedPolydisc _ _))).mono hpoly_sub
    have hdiff_ℓ := hunif_ℓ.differentiableOn (Eventually.of_forall fun m ↦
      (((isWeaklyHolomorphicOnMV_def _ Ω).1 (hu m)).2 ℓ).mono (hpoly_sub.trans hcb))
      (isOpen_polydisc z₀ (ε / 2))
    exact (hdiff_ℓ.differentiableAt ((isOpen_polydisc z₀ (ε / 2)).mem_nhds
      (mem_polydisc.2 fun _ ↦ by simp [half_pos hε]))).differentiableWithinAt
  refine ⟨hF_wh, fun v K hKΩ hK ↦ ?_⟩
  have hpoly_unif : ∀ {c : Fin n → ℂ} {R : ℝ}, 0 < R → closedPolydisc c (fun _ ↦ R) ⊆ Ω →
      TendstoUniformlyOn (fun m ↦ partialDeriv v (u m)) (partialDeriv v F) atTop
        (polydisc c (R / 2)) := by
    intro c R hR hcb
    have _ : PolynormableSpace ℂ X := LocallyConvex.polynormableSpace_complex
    have hws := PolynormableSpace.withSeminorms ℂ X
    rw [IsTopologicalAddGroup.tendstoUniformlyOn_iff _ _ _ _
      (IsUniformAddGroup.rightUniformSpace_eq (G := X))]
    intro U hU
    obtain ⟨W, hW_basis, hWU⟩ := hws.hasBasis.mem_iff.1 hU
    rw [SeminormFamily.basisSets_iff] at hW_basis
    obtain ⟨s, ε, hε, rfl⟩ := hW_basis
    let P : Seminorm ℂ X := s.sup (fun p : {p : Seminorm ℂ X // Continuous p} ↦ p.1)
    have hP_cont : Continuous P := Seminorm.continuous_finsetSup fun p _ ↦ p.2
    let Cfac : ℝ := (∏ i : Fin n, ((v i).factorial : ℝ)) * (2 * Real.pi)⁻¹ ^ n *
      (2 * Real.pi * R) ^ n * (R / 2)⁻¹ ^ (n + ∑ i, v i)
    have hCfac : 0 ≤ Cfac := by positivity
    let η : ℝ := ε / (2 * (Cfac + 1)); have hη : 0 < η := by positivity
    have hKc_unif := (IsTopologicalAddGroup.tendstoUniformlyOn_iff _ _ _ _
      (IsUniformAddGroup.rightUniformSpace_eq (G := X))).1
      (hunif _ hcb (isCompact_closedPolydisc c fun _ ↦ R))
      {x : X | P x < η} ((isOpen_Iio.preimage hP_cont).mem_nhds (by simpa using hη))
    filter_upwards [hKc_unif] with m hm z hz
    apply hWU; rw [id_eq, Seminorm.mem_ball_zero]
    change P (partialDeriv v (u m) z - partialDeriv v F z) < ε
    let S := Set.pi Set.univ fun i ↦ Metric.sphere (c i) |R|
    have hzR : ∀ i : Fin n, ‖z i - c i‖ < R := fun i ↦
      ((mem_polydisc.1 hz) i).trans (half_lt_self hR)
    have hIu := continuousOn_cauchyMVIntegrand (continuousOn_of_isWeaklyHolomorphicOnMV (hu m))
      v hcb (fun _ ↦ hR) hzR
    have hIf := continuousOn_cauchyMVIntegrand (continuousOn_of_isWeaklyHolomorphicOnMV hF_wh)
      v hcb (fun _ ↦ hR) hzR
    have hIsub : ContinuousOn (fun ζ ↦
        (∏ i : Fin n, ((ζ i - z i) ^ (v i + 1))⁻¹) • (u m ζ - F ζ)) S :=
      (continuousOn_prod_inv_pow c z (fun _ ↦ R) v (fun _ ↦ hR) hzR).fun_smul
        (((continuousOn_of_isWeaklyHolomorphicOnMV (hu m)).fun_sub
          (continuousOn_of_isWeaklyHolomorphicOnMV hF_wh)).mono
          (sphere_subset_closedPolydisc_sub hcb fun _ ↦ hR))
    rw [partialDeriv_eq_cauchy_mv v (hu m) hcb (fun _ ↦ hR) hzR,
      partialDeriv_eq_cauchy_mv v hF_wh hcb (fun _ ↦ hR) hzR, ← smul_sub, ← smul_sub,
      ← iteratedCircleIntegralAt_sub c (fun _ ↦ R) hIu hIf,
      iteratedCircleIntegralAt_congr c (fun _ ↦ R) (hIu.fun_sub hIf)
        (fun _ _ ↦ by rw [← smul_sub]),
      map_smul_eq_mul, map_smul_eq_mul, norm_two_pi_I_pow_inv n, norm_prod, ← mul_assoc]
    simp only [Complex.norm_natCast]
    have hci := seminorm_iteratedCircleIntegralAt_le c (fun _ ↦ R) hIsub P hP_cont
      (M := (R / 2)⁻¹ ^ (n + ∑ i, v i) * η) fun ζ hζ ↦ by
        rw [map_smul_eq_mul, norm_prod]
        have hge : ∀ i, R / 2 ≤ ‖ζ i - z i‖ := fun i ↦ by
          have htri := norm_add_le (ζ i - z i) (z i - c i); rw [sub_add_sub_cancel] at htri
          have hζi := sphere_dist_eq hR (hζ i (Set.mem_univ i))
          have hzi := ((mem_polydisc.1 hz) i).le; linarith
        exact mul_le_mul (norm_prod_inv_pow_le (half_pos hR) hge)
          (hm ζ (sphere_subset_closedPolydisc_sub Subset.rfl (fun _ ↦ hR) hζ)).le
          (apply_nonneg P _) (by positivity)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_of_pos hR] at hci
    calc _ ≤ (∏ i : Fin n, ((v i).factorial : ℝ)) * (2 * Real.pi)⁻¹ ^ n *
          ((2 * Real.pi * R) ^ n * ((R / 2)⁻¹ ^ (n + ∑ i, v i) * η)) := by gcongr
      _ = Cfac * η := by dsimp [Cfac]; ring
      _ < (Cfac + 1) * (ε / (2 * (Cfac + 1))) := by dsimp [η]; nlinarith [hη]
      _ = ε / 2 := by
          have hpos : Cfac + 1 ≠ 0 := by positivity
          field_simp
      _ < ε := half_lt_self hε
  choose δ hδ_pos hδ_ball using fun z : K ↦ Metric.isOpen_iff.1 hΩ z.1 (hKΩ z.2)
  have hcov : K ⊆ ⋃ z : K, polydisc z.1 (δ z / 2 / 2) := fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, mem_polydisc.2 fun _ ↦ by
      simpa using half_pos (half_pos (hδ_pos ⟨x, hx⟩))⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K ↦ polydisc z.1 (δ z / 2 / 2))
    (fun z ↦ isOpen_polydisc _ _) hcov
  intro U hU
  have ht_ev : ∀ z ∈ t, ∀ᶠ m in atTop, ∀ x ∈ polydisc z.1 (δ z / 2 / 2),
      (partialDeriv v F x, partialDeriv v (u m) x) ∈ U := fun z _ ↦
    hpoly_unif (half_pos (hδ_pos z)) (closedPolydisc_half_subset (hδ_pos z) (hδ_ball z)) U hU
  filter_upwards [(Finset.eventually_all t).2 ht_ev] with m hm x hx
  obtain ⟨z, hz_mem, hxz⟩ := Set.mem_iUnion₂.1 (ht hx)
  exact hm z hz_mem x hxz

end HolomorphicMV

end Papers.arxiv_2602_13381
