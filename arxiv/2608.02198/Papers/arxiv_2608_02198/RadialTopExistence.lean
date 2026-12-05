/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Balance between degenerate elliptic operators and coercive Hamiltonians",
   arXiv:2608.02198, https://arxiv.org/abs/2608.02198. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02198.Defs
public import Papers.arxiv_2608_02198.RadialExistence

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Radial Top-Eigenvalue and Weighted Sub-Top Classical $C^2$ Existence (`arXiv:2608.02198`, §3)

Formalization of Remark 3.6 and Proposition 3.7 of
Birindelli, Galise, and Ishii (`arXiv:2608.02198`), establishing classical radial $C^2$ solutions
for weighted sub-top operators and the top eigenvalue operator $-\lambda_N(D^2 u) + |Du|^p =
f(|x|)$ on $B_R(0)$, together with the explicit constant-forcing Dirichlet ball corollary used for
uniform-convexity barriers.

## Formalization Notes

Remark 3.6 `(b')` has a typographical `a_1 = 0` for `a_1 > 0`; we state the corrected version.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_02198

open Filter MeasureTheory Metric Set Topology
open Viscosity (IsSolutionOn IsSubsolutionOn IsSupersolutionOn orderedEig orderedEig_mono
  orderedEig_smul_id orderedEig_smul_nonneg orderedEig_rankOne orderedEig_rankOne_le_of_lt
  orderedEig_conj_linearIsometryEquiv continuous_orderedEig norm_gradient_radial
  hessianOperator_radial contDiffAt_radial contDiffOn_radial_ball
  contDiffOn_comp_abs_of_contDiffOn_Ico gradient_even_radial_zero hessianOperator_even_radial_zero
  isSolutionOn_iff_classical isSupersolutionOn_iff_classical isSubsolutionOn_sSup_of_usc)
open TauCeti (hessianOperator fderiv_gradient hasFDerivAt_norm_of_ne)
open TauCeti.PDE (IsDegenerateElliptic TouchesFromAboveOn isDegenerateElliptic_iff
  touchesFromAboveOn_iff)
open scoped Gradient InnerProductSpace NNReal

private abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

private lemma norm_Icc {N : ℕ} {x : E N} {R : ℝ} (h : x ∈ closedBall 0 R) : ‖x‖ ∈ Icc 0 R :=
  ⟨norm_nonneg x, mem_closedBall_zero_iff.mp h⟩

private lemma norm_Ico {N : ℕ} {x : E N} {R : ℝ} (h : x ∈ ball 0 R) : ‖x‖ ∈ Ico 0 R :=
  ⟨norm_nonneg x, mem_ball_zero_iff.mp h⟩

private lemma Ico_mem_Ici0 {R : ℝ} (hR : 0 < R) : Ico (0 : ℝ) R ∈ 𝓝[Ici 0] 0 :=
  mem_nhdsWithin.mpr ⟨Iio R, isOpen_Iio, hR, fun _ ht ↦ ⟨ht.2, ht.1⟩⟩

private lemma hd_Ici_Icc {u : ℝ → ℝ} {d r ρ : ℝ} (hd : HasDerivWithinAt u d (Icc 0 ρ) r)
    (h0 : 0 ≤ r) (hr : r < ρ) : HasDerivWithinAt u d (Ici r) r := hd.mono_of_mem_nhdsWithin
  (mem_nhdsWithin.mpr ⟨Iio ρ, isOpen_Iio, hr, fun _ h ↦ ⟨h0.trans h.2, h.1.le⟩⟩)

private lemma hd_Ici_Ico {u : ℝ → ℝ} {d r ρ : ℝ} (hd : HasDerivWithinAt u d (Ico 0 ρ) r)
    (h0 : 0 ≤ r) (hr : r < ρ) : HasDerivWithinAt u d (Ici r) r := hd.mono_of_mem_nhdsWithin
  (mem_nhdsWithin.mpr ⟨Iio ρ, isOpen_Iio, hr, fun _ h ↦ ⟨h0.trans h.2, h.1⟩⟩)

private lemma monoOn_Ico_ex {R : ℝ} {h : ℝ → ℝ}
    (hd : ∀ t ∈ Ico 0 R, ∃ d : ℝ, HasDerivWithinAt h d (Ico 0 R) t ∧ (0 < t → 0 ≤ d)) :
    MonotoneOn h (Ico 0 R) :=
  monotoneOn_of_deriv_nonneg (convex_Ico 0 R) (fun t ht ↦
    (hd t ht).choose_spec.1.continuousWithinAt) (fun t ht ↦ by rw [interior_Ico] at ht; exact
      ((hd t ⟨ht.1.le, ht.2⟩).choose_spec.1.hasDerivAt
        (Ico_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt) fun t ht ↦ by
    rw [interior_Ico] at ht; rw [((hd t ⟨ht.1.le, ht.2⟩).choose_spec.1.hasDerivAt
      (Ico_mem_nhds ht.1 ht.2)).deriv]; exact (hd t ⟨ht.1.le, ht.2⟩).choose_spec.2 ht.1

private lemma cd1_of_hd {S : Set ℝ} (hS : UniqueDiffOn ℝ S) {u u' : ℝ → ℝ}
    (hd : ∀ r ∈ S, HasDerivWithinAt u (u' r) S r) (hc : ContinuousOn u' S) : ContDiffOn ℝ 1 u S :=
  (contDiffOn_succ_iff_derivWithin hS).mpr ⟨fun r hr ↦ (hd r hr).differentiableWithinAt, by simp,
    contDiffOn_zero.mpr (hc.congr fun r hr ↦ (hd r hr).derivWithin (hS r hr))⟩

private lemma hd_integral_Icc {s : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hs : ContinuousOn s (Icc 0 R)) :
    ∀ r ∈ Icc 0 R, HasDerivWithinAt (fun x ↦ ∫ t in (0 : ℝ)..x, s t) (s r) (Icc 0 R) r := by
  let sE : ℝ → ℝ := fun t ↦ s (max 0 (min R t))
  have hsE : Continuous sE := hs.comp_continuous (continuous_const.max (continuous_const.min
    continuous_id)) fun _ ↦ ⟨le_max_left _ _, max_le hR.le (min_le_left _ _)⟩
  have heq : EqOn sE s (Icc 0 R) := fun _ ht ↦ by simp [sE, min_eq_right ht.2, max_eq_right ht.1]
  have hU : EqOn (fun x ↦ ∫ t in (0 : ℝ)..x, sE t) (fun x ↦ ∫ t in (0 : ℝ)..x, s t) (Icc 0 R) :=
    fun _ hx ↦ intervalIntegral.integral_congr fun _ ht ↦
      heq (uIcc_subset_Icc (left_mem_Icc.mpr hR.le) hx ht)
  intro r hr; have hd := intervalIntegral.integral_hasDerivAt_right (hsE.intervalIntegrable 0 r)
    (hsE.stronglyMeasurableAtFilter _ _) hsE.continuousAt
  rw [heq hr] at hd; exact hd.hasDerivWithinAt.congr hU.symm (hU hr).symm

private lemma hd_integral_Ico {s : ℝ → ℝ} {R : ℝ} (hs : ContinuousOn s (Ico 0 R)) :
    ∀ r ∈ Ico 0 R, HasDerivWithinAt (fun x ↦ ∫ t in (0 : ℝ)..x, s t) (s r) (Ico 0 R) r := by
  intro r hr; set ρ := (r + R) / 2; have hrρ : r < ρ := by dsimp [ρ]; linarith [hr.2]
  have hd := hd_integral_Icc (by dsimp [ρ]; linarith [hr.1, hr.2])
    (hs.mono (Icc_subset_Ico_right (by dsimp [ρ]; linarith [hr.2] : ρ < R))) r ⟨hr.1, hrρ.le⟩
  exact (hd.mono Ico_subset_Icc_self).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio ρ, isOpen_Iio, hrρ, fun _ h ↦ ⟨h.2.1, h.1⟩⟩)

private lemma contDiff2_integral_Ico {N : ℕ} {s : ℝ → ℝ} {R s'0 : ℝ} (hR : 0 < R)
    (hs_cd1 : ContDiffOn ℝ 1 s (Ico 0 R)) (hs0 : s 0 = 0)
    (hs_d0 : HasDerivWithinAt s s'0 (Ici 0) 0) :
    let U : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, s t
    let u : E N → ℝ := fun x ↦ U ‖x‖
    ContDiffOn ℝ 2 U (Ico 0 R) ∧ ContDiffOn ℝ 2 u (ball 0 R) ∧
    (∀ r ∈ Ico 0 R, HasDerivWithinAt U (s r) (Ico 0 R) r) ∧
    (∀ r ∈ Ioo 0 R, HasDerivAt U (s r) r) ∧
    derivWithin U (Ici 0) 0 = 0 ∧ derivWithin (derivWithin U (Ici 0)) (Ici 0) 0 = s'0 := by
  intro U u; have hU_d := hd_integral_Ico hs_cd1.continuousOn
  have hU_dIoo : ∀ r ∈ Ioo 0 R, HasDerivAt U (s r) r := fun r hr ↦
    (hU_d r ⟨hr.1.le, hr.2⟩).hasDerivAt (Ico_mem_nhds hr.1 hr.2)
  have hU_cd2 : ContDiffOn ℝ 2 U (Ico 0 R) := (contDiffOn_succ_iff_derivWithin
    (uniqueDiffOn_Ico 0 R)).mpr ⟨fun r hr ↦ (hU_d r hr).differentiableWithinAt, by simp,
      hs_cd1.congr fun r hr ↦ (hU_d r hr).derivWithin (uniqueDiffOn_Ico 0 R r hr)⟩
  have hmem := Ico_mem_Ici0 hR
  have hU0_Ici : derivWithin U (Ici 0) 0 = 0 := by
    have h1 := (hU_d 0 ⟨le_rfl, hR⟩).mono_of_mem_nhdsWithin hmem
    rw [hs0] at h1; exact h1.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hU20 : derivWithin (derivWithin U (Ici 0)) (Ici 0) 0 = s'0 := by
    have hev : derivWithin U (Ici 0) =ᶠ[𝓝[Ici 0] 0] s := by
      filter_upwards [hmem] with t ht; rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · exact hU0_Ici.trans hs0.symm
      · exact (hU_dIoo t ⟨hpos, ht.2⟩).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.1)
    rw [hev.derivWithin_eq (hU0_Ici.trans hs0.symm)]
    exact hs_d0.derivWithin (uniqueDiffWithinAt_Ici 0)
  exact ⟨hU_cd2, by simpa [u] using contDiffOn_radial_ball (y₀ := (0 : E N)) hR hU_cd2 hU0_Ici,
    hU_d, hU_dIoo, hU0_Ici, hU20⟩

private lemma radial_dirichlet_shift {N : ℕ} {P : Fin N → Prop} {p R C : ℝ} (hR : 0 < R)
    {U : ℝ → ℝ} (hU_mono : MonotoneOn U (Icc 0 R))
    (hU_cd2 : ContDiffOn ℝ 2 (fun x : E N ↦ U ‖x‖) (ball 0 R))
    (hU_cont : ContinuousOn (fun x : E N ↦ U ‖x‖) (closedBall 0 R))
    (hlip : ∃ L : ℝ≥0, LipschitzOnWith L (fun x : E N ↦ U ‖x‖) (closedBall 0 R))
    (hcl : ∀ i, P i → ∀ x ∈ ball (0 : E N) R, eigOp i p 0 (fun _ ↦ -C) x (U ‖x‖)
      (∇ (fun z : E N ↦ U ‖z‖) x) (hessianOperator (fun z : E N ↦ U ‖z‖) x) = 0) :
    let u : E N → ℝ := fun x ↦ U ‖x‖ - U R
    IsRadialOn 0 (closedBall 0 R) u ∧ (∃ L : ℝ≥0, LipschitzOnWith L u (closedBall 0 R)) ∧
    (∀ x ∈ frontier (ball (0 : E N) R), u x = 0) ∧
    (∀ x ∈ closedBall (0 : E N) R, u x ≤ 0) ∧ ∀ i, P i →
    (∀ x ∈ ball (0 : E N) R, eigOp i p 0 (fun _ ↦ -C) x (u x) (∇ u x)
      (hessianOperator u x) = 0) ∧ IsDirichletSolution (ball 0 R) i p 0 (fun _ ↦ -C) u := by
  intro u; obtain ⟨L, hL⟩ := hlip
  have hfront : ∀ x ∈ frontier (ball (0 : E N) R), u x = 0 := fun x hx ↦ by
    simp [u, mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hx)]
  have hg : ∀ x, ∇ u x = ∇ (fun z : E N ↦ U ‖z‖) x := fun x ↦ by
    change ∇ (fun z ↦ U ‖z‖ + (-U R)) x = _; simp [gradient, fderiv_add_const]
  have hh : ∀ x, hessianOperator u x = hessianOperator (fun z ↦ U ‖z‖) x := fun x ↦ by
    rw [← fderiv_gradient, ← fderiv_gradient, show ∇ u = ∇ (fun z : E N ↦ U ‖z‖) from funext hg]
  refine ⟨isRadialOn_iff.mpr ⟨fun r ↦ U r - U R, fun x _ ↦ by simp [u]⟩,
    ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simpa [u, Real.dist_eq] using hL.dist_le_mul x hx y hy⟩, hfront,
    fun x hx ↦ sub_nonpos.mpr (hU_mono (norm_Icc hx) (right_mem_Icc.mpr hR.le) (norm_Icc hx).2),
    fun i hi ↦ ?_⟩
  have hcl' : ∀ x ∈ ball (0 : E N) R, eigOp i p 0 (fun _ ↦ -C) x (u x) (∇ u x)
      (hessianOperator u x) = 0 := fun x hx ↦ by
    have h1 := hcl i hi x hx; simp only [eigOp_apply, zero_mul, add_zero] at h1 ⊢
    rwa [hg, hh]
  exact ⟨hcl', isDirichletSolution_iff.mpr ⟨(hU_cont.sub continuousOn_const).mono
    (by rw [closure_ball (0 : E N) hR.ne']), (isSolutionOn_iff_classical isOpen_ball
      (hU_cd2.sub contDiffOn_const) (isDegenerateElliptic_eigOp i p 0 _)).mpr hcl', hfront⟩⟩

private lemma unit_smul_norm {N : ℕ} {x : E N} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma lipschitzOnWith_radial_closedBall {N : ℕ} {U s : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hs_cont : ContinuousOn s (Icc 0 R))
    (hU_d : ∀ r ∈ Icc 0 R, HasDerivWithinAt U (s r) (Icc 0 R) r) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x : E N ↦ U ‖x‖) (closedBall 0 R) := by
  obtain ⟨r₁, _, hr₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hR.le⟩
    (continuous_abs.comp_continuousOn hs_cont)
  set L : ℝ≥0 := ⟨|s r₁|, abs_nonneg _⟩
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hlipU : LipschitzOnWith L U (Icc 0 R) := Convex.lipschitzOnWith_of_nnNorm_derivWithin_le
    (convex_Icc 0 R) (fun r hr ↦ (hU_d r hr).differentiableWithinAt)
    fun r hr ↦ by rw [(hU_d r hr).derivWithin (uniqueDiffOn_Icc hR r hr)]; exact hr₁ hr
  exact (hlipU.dist_le_mul ‖x‖ (norm_Icc hx) ‖y‖ (norm_Icc hy)).trans (mul_le_mul_of_nonneg_left
    (by simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y) L.2)

private lemma convexOn_radial_of_convexOn_mono {N : ℕ} {U : ℝ → ℝ} {S : Set (E N)} {I : Set ℝ}
    (hS : Convex ℝ S) (hU : ConvexOn ℝ I U) (hmono : MonotoneOn U I)
    (hmap : ∀ x ∈ S, ‖x‖ ∈ I) : ConvexOn ℝ S (fun x ↦ U ‖x‖) :=
  ⟨hS, fun x hx y hy a b ha hb hab ↦ (hmono (hmap _ (hS hx hy ha hb hab))
    (hU.1 (hmap x hx) (hmap y hy) ha hb hab) (by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb])).trans
    (hU.2 (hmap x hx) (hmap y hy) ha hb hab)⟩

private lemma radial_eigOp_at_zero {N : ℕ} {U : ℝ → ℝ} {i : Fin N} {p R : ℝ} {f : ℝ → ℝ}
    (hp0 : 0 < p) (hR : 0 < R) (hU_cd2 : ContDiffOn ℝ 2 U (Ico 0 R))
    (hU0 : derivWithin U (Ici 0) 0 = 0)
    (hU20 : derivWithin (derivWithin U (Ici 0)) (Ici 0) 0 = -f 0) :
    eigOp i p 0 (fun z ↦ f ‖z‖) 0 (U ‖(0 : E N)‖) (∇ (fun z : E N ↦ U ‖z‖) 0)
      (hessianOperator (fun z : E N ↦ U ‖z‖) 0) = 0 := by
  obtain ⟨hV_cd, hV0, hV20⟩ := contDiffOn_comp_abs_of_contDiffOn_Ico hR hU_cd2 hU0
  have hV_at := hV_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hR⟩)
  rw [eigOp_apply, show (fun z : E N ↦ U ‖z‖) = fun z ↦ U |‖z - 0‖| from
      funext fun z ↦ by simp [abs_norm], gradient_even_radial_zero hV_at hV0,
    hessianOperator_even_radial_zero hV_at hV0, hV20, hU20, eigVal_def,
    orderedEig_smul_id, norm_zero, Real.zero_rpow hp0.ne']; simp

private lemma radial_hess_norm_grad_ne {N : ℕ} {U s : ℝ → ℝ} {R : ℝ} {x : E N} (hx0 : x ≠ 0)
    (hnx : ‖x‖ < R) (hU_cd2 : ContDiffOn ℝ 2 U (Ico 0 R))
    (hU_d : ∀ r ∈ Ioo 0 R, HasDerivAt U (s r) r) :
    ‖∇ (fun z : E N ↦ U ‖z‖) x‖ = |s ‖x‖| ∧
    ∀ i : Fin N, eigVal i (hessianOperator (fun z : E N ↦ U ‖z‖) x) =
      if deriv s ‖x‖ ≤ s ‖x‖ / ‖x‖ then (if i.1 = 0 then deriv s ‖x‖ else s ‖x‖ / ‖x‖)
      else (if i.1 + 1 = N then deriv s ‖x‖ else s ‖x‖ / ‖x‖) := by
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0; have hr_mem : ‖x‖ ∈ Ioo 0 R := ⟨hr_pos, hnx⟩
  have hEq0 : (fun z : E N ↦ U ‖z‖) = fun z ↦ U ‖z - 0‖ := funext fun z ↦ by simp
  have hdU : deriv U ‖x‖ = s ‖x‖ := (hU_d ‖x‖ hr_mem).deriv
  have hd2U : deriv (deriv U) ‖x‖ = deriv s ‖x‖ := EventuallyEq.deriv_eq
    (eventually_of_mem (isOpen_Ioo.mem_nhds hr_mem) fun t ht ↦ (hU_d t ht).deriv)
  refine ⟨by rw [hEq0, norm_gradient_radial (y₀ := (0 : E N)) hx0
    (by simpa using (hU_d ‖x‖ hr_mem).differentiableAt), sub_zero, hdU], fun i ↦ ?_⟩
  rw [hEq0, eigVal_def, hessianOperator_radial (y₀ := (0 : E N)) hx0
    (by simpa using hU_cd2.contDiffAt (Ico_mem_nhds hr_pos hnx))]
  simpa [hdU, hd2U] using orderedEig_rankOne _ (unit_smul_norm hx0)
    (s ‖x‖ / ‖x‖) (deriv s ‖x‖) i

/-! ### Section 4: Proposition 3.7 (Top Eigenvalue $\lambda_N$ Radial Existence) -/

section TopEigenvalueExistence

variable {N : ℕ}
private def invQuad (p τ : ℝ) : ℝ := ∫ t in (0 : ℝ)..τ, (1 + |t| ^ p)⁻¹
private lemma hasDerivAt_invQuad {p : ℝ} (hp : 1 < p) (τ : ℝ) :
    HasDerivAt (invQuad p) ((1 + |τ| ^ p)⁻¹) τ := by
  have hc : Continuous (fun t : ℝ ↦ (1 + |t| ^ p)⁻¹) :=
    (continuous_const.add (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))).inv₀
      fun t ↦ by simp only [Pi.add_apply]; linarith [Real.rpow_nonneg (abs_nonneg t) p]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 τ)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
private lemma strictMono_invQuad {p : ℝ} (hp : 1 < p) : StrictMono (invQuad p) :=
  strictMono_of_deriv_pos fun τ ↦ by rw [(hasDerivAt_invQuad hp τ).deriv]; positivity
private lemma existsUnique_invQuad_eq {p y : ℝ} (hp : 1 < p) (hy0 : 0 ≤ y)
    (hy : y < integralConst p) : ∃! τ : ℝ, 0 ≤ τ ∧ invQuad p τ = y := by
  have hlim : Tendsto (invQuad p) atTop (𝓝 (integralConst p)) := by
    rw [integralConst_def]; refine (intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
      (integrableOn_inv_one_add_rpow hp) tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    dsimp only [id] at ht; rw [uIcc_of_le hτ] at ht; simp [abs_of_nonneg ht.1]
  obtain ⟨B, hB⟩ := (hlim.eventually (Ioi_mem_nhds hy)).exists_forall_of_atTop
  obtain ⟨τ, hτ, hEq⟩ := intermediate_value_Icc (le_max_right B 0)
    (fun t _ ↦ (hasDerivAt_invQuad hp t).continuousAt.continuousWithinAt)
    ⟨by simpa [invQuad] using hy0, (hB (max B 0) (le_max_left _ _)).le⟩
  exact ⟨τ, ⟨hτ.1, hEq⟩, fun _ ⟨_, hEq'⟩ ↦ (strictMono_invQuad hp).injective (hEq'.trans hEq.symm)⟩
private def invQuadInv (p y : ℝ) : ℝ :=
  if h : 1 < p ∧ 0 ≤ y ∧ y < integralConst p then
    Classical.choose (existsUnique_invQuad_eq h.1 h.2.1 h.2.2) else 0
private lemma invQuadInv_spec {p y : ℝ} (hp : 1 < p) (hy0 : 0 ≤ y) (hy : y < integralConst p) :
    0 ≤ invQuadInv p y ∧ invQuad p (invQuadInv p y) = y := by
  have h : 1 < p ∧ 0 ≤ y ∧ y < integralConst p := ⟨hp, hy0, hy⟩
  simpa [invQuadInv, h] using (Classical.choose_spec (existsUnique_invQuad_eq hp hy0 hy)).1
private lemma invQuadInv_zero {p : ℝ} (hp : 1 < p) : invQuadInv p 0 = 0 :=
  (strictMono_invQuad hp).injective ((invQuadInv_spec hp le_rfl (integralConst_pos hp)).2.trans
    (by simp [invQuad]))
private lemma continuousOn_invQuadInv {p : ℝ} (hp : 1 < p) :
    ContinuousOn (invQuadInv p) (Ico 0 (integralConst p)) := fun y₀ hy₀ ↦ by
  rw [Metric.continuousWithinAt_iff]; intro ε hε; set τ₀ := invQuadInv p y₀
  have ⟨hτ₀_nn, hτ₀_eq⟩ := invQuadInv_spec hp hy₀.1 hy₀.2
  have hδ₁ : 0 < invQuad p (τ₀ + ε) - y₀ :=
    sub_pos.mpr (hτ₀_eq ▸ strictMono_invQuad hp (by linarith))
  rcases eq_or_lt_of_le hy₀.1 with rfl | hy₀_pos
  · have hτ₀0 : τ₀ = 0 := invQuadInv_zero hp
    refine ⟨invQuad p ε, by simpa [hτ₀0] using hδ₁, fun y hy hyd ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1] at hyd
    have hlt := (strictMono_invQuad hp).lt_iff_lt.mp
      (by rwa [(invQuadInv_spec hp hy.1 hy.2).2] : invQuad p (invQuadInv p y) < invQuad p ε)
    rwa [Real.dist_eq, hτ₀0, sub_zero, abs_of_nonneg (invQuadInv_spec hp hy.1 hy.2).1]
  · have hτ₀_pos : 0 < τ₀ := (strictMono_invQuad hp).lt_iff_lt.mp
      (by rw [show invQuad p 0 = 0 by simp [invQuad], hτ₀_eq]; exact hy₀_pos)
    set ε' := min ε τ₀; set u₁ := invQuad p (τ₀ + ε) - y₀; set u₂ := y₀ - invQuad p (τ₀ - ε')
    have hδ₂ : 0 < u₂ := sub_pos.mpr
      (hτ₀_eq ▸ strictMono_invQuad hp (by linarith [lt_min hε hτ₀_pos]))
    refine ⟨min u₁ u₂, lt_min hδ₁ hδ₂, fun y hy hyd ↦ ?_⟩; rw [Real.dist_eq, abs_lt] at hyd
    have h1 := (strictMono_invQuad hp).lt_iff_lt.mp (show invQuad p (invQuadInv p y) <
      invQuad p (τ₀ + ε) by rw [(invQuadInv_spec hp hy.1 hy.2).2]; linarith [min_le_left u₁ u₂])
    have h2 := (strictMono_invQuad hp).lt_iff_lt.mp (show invQuad p (τ₀ - ε') <
      invQuad p (invQuadInv p y) by
        rw [(invQuadInv_spec hp hy.1 hy.2).2]; linarith [min_le_right u₁ u₂])
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [min_le_left ε τ₀], by linarith⟩
private lemma hasDerivWithinAt_invQuadInv {p y : ℝ} (hp : 1 < p)
    (hy : y ∈ Ico 0 (integralConst p)) :
    HasDerivWithinAt (invQuadInv p) (1 + (invQuadInv p y) ^ p) (Ico 0 (integralConst p)) y := by
  have ⟨hτ_nn, hτ_eq⟩ := invQuadInv_spec hp hy.1 hy.2; set τ := invQuadInv p y
  have hdF : HasDerivAt (invQuad p) ((1 + τ ^ p)⁻¹) τ := by
    simpa [abs_of_nonneg hτ_nn] using hasDerivAt_invQuad hp τ
  have hpos : 0 < 1 + τ ^ p := by linarith [Real.rpow_nonneg hτ_nn p]
  have hcont_g : Tendsto (invQuadInv p) (𝓝[Ico 0 (integralConst p) \ {y}] y) (𝓝[≠] τ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousOn_invQuadInv hp y hy).tendsto.mono_left (nhdsWithin_mono y sdiff_subset)) ?_
    filter_upwards [self_mem_nhdsWithin] with z ⟨hzI, hzne⟩ hEq
    exact hzne (mem_singleton_iff.mpr (by
      rw [← (invQuadInv_spec hp hzI.1 hzI.2).2, mem_singleton_iff.mp hEq, hτ_eq]))
  have hcomp := (hasDerivAt_iff_tendsto_slope.mp hdF).comp hcont_g
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (by simpa [inv_inv] using hcomp.inv₀ (inv_ne_zero hpos.ne') :
      Tendsto (fun z ↦ (slope (invQuad p) τ (invQuadInv p z))⁻¹)
        (𝓝[Ico 0 (integralConst p) \ {y}] y) (𝓝 (1 + τ ^ p))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z ⟨hzI, _⟩
  rw [slope_def_field, slope_def_field, inv_div, (invQuadInv_spec hp hzI.1 hzI.2).2, hτ_eq]
private def lambdaNBarrier (p M r : ℝ) : ℝ := M ^ (1 / p) * invQuadInv p (M ^ ((p - 1) / p) * r)
private lemma lambdaNBarrier_spec {p M R : ℝ} (hp : 1 < p) (hM : 0 < M) (_hR : 0 < R)
    (hRM : R * M ^ ((p - 1) / p) ≤ integralConst p) :
    let w := lambdaNBarrier p M
    w 0 = 0 ∧ (∀ r ∈ Ico 0 R, 0 ≤ w r) ∧ MonotoneOn w (Ico 0 R) ∧
    (∀ r ∈ Ico 0 R, HasDerivWithinAt w (w r ^ p + M) (Ico 0 R) r) ∧
    ContDiffOn ℝ 1 w (Ico 0 R) := by
  intro w; have hp0 : 0 < p := zero_lt_one.trans hp
  have hmaps : MapsTo (fun r ↦ M ^ ((p - 1) / p) * r) (Ico 0 R) (Ico 0 (integralConst p)) :=
    fun _ hr ↦ ⟨mul_nonneg (Real.rpow_nonneg hM.le _) hr.1,
      (mul_lt_mul_of_pos_left hr.2 (Real.rpow_pos_of_pos hM _)).trans_le (by linarith)⟩
  have hw_nn : ∀ r ∈ Ico 0 R, 0 ≤ w r := fun r hr ↦
    mul_nonneg (Real.rpow_nonneg hM.le _) (invQuadInv_spec hp (hmaps hr).1 (hmaps hr).2).1
  have hw_d : ∀ r ∈ Ico 0 R, HasDerivWithinAt w (w r ^ p + M) (Ico 0 R) r := fun r hr ↦ by
    have hd := ((hasDerivWithinAt_invQuadInv hp (hmaps hr)).comp r
      (((hasDerivAt_id r).const_mul (M ^ ((p - 1) / p))).hasDerivWithinAt) hmaps).const_mul
      (M ^ (1 / p))
    refine hd.congr_deriv ?_
    have hM1 : M ^ (1 / p) * M ^ ((p - 1) / p) = M := by
      rw [← Real.rpow_add hM, show 1 / p + (p - 1) / p = 1 by field_simp [hp0.ne']; ring,
        Real.rpow_one]
    have hMp : (M ^ (1 / p)) ^ p = M := by
      rw [← Real.rpow_mul hM.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hτ := (invQuadInv_spec hp (hmaps hr).1 (hmaps hr).2).1
    have hwp : w r ^ p = M * invQuadInv p (M ^ ((p - 1) / p) * r) ^ p := by
      simp only [w, lambdaNBarrier, Real.mul_rpow (Real.rpow_nonneg hM.le _) hτ, hMp]
    calc M ^ (1 / p) * ((1 + invQuadInv p (M ^ ((p - 1) / p) * r) ^ p) *
          (M ^ ((p - 1) / p) * 1))
        = (M ^ (1 / p) * M ^ ((p - 1) / p)) * (1 + invQuadInv p (M ^ ((p - 1) / p) * r) ^ p) :=
          by ring
      _ = w r ^ p + M := by rw [hM1, hwp]; ring
  exact ⟨by simp [w, lambdaNBarrier, invQuadInv_zero hp], hw_nn,
    monoOn_Ico_ex fun s hs ↦ ⟨w s ^ p + M, hw_d s hs, fun _ ↦ by
      linarith [Real.rpow_nonneg (hw_nn s hs) p]⟩,
    hw_d, cd1_of_hd (uniqueDiffOn_Ico 0 R) hw_d
      ((ContinuousOn.rpow_const (fun r hr ↦ (hw_d r hr).continuousWithinAt)
        fun _ _ ↦ Or.inr hp0.le).add continuousOn_const)⟩
private lemma rpow_lipschitzOn_Icc {p B : ℝ} (hp : 1 < p) (hB : 0 < B) :
    LipschitzOnWith ⟨p * B ^ (p - 1), by positivity⟩ (fun z : ℝ ↦ z ^ p) (Icc 0 B) :=
  Convex.lipschitzOnWith_of_nnNorm_derivWithin_le (convex_Icc 0 B)
    (fun z _ ↦ (Real.hasDerivAt_rpow_const (p := p) (x := z)
      (Or.inr hp.le)).differentiableAt.differentiableWithinAt) fun z hz ↦ by
      rw [(Real.hasDerivAt_rpow_const (p := p) (x := z) (Or.inr hp.le)).hasDerivWithinAt
        |>.derivWithin (uniqueDiffOn_Icc hB z hz)]
      change |p * z ^ (p - 1)| ≤ p * B ^ (p - 1)
      rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hz.1 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.1 hz.2 (by linarith)) (by linarith)
private lemma slope_div_le_ode_rhs {p R : ℝ} {f v : ℝ → ℝ} (hp : 1 < p) (hR : 0 < R)
    (hv0 : v 0 = 0) (hv_nn : ∀ r ∈ Ico 0 R, 0 ≤ v r)
    (hv_d : ∀ r ∈ Ico 0 R, HasDerivWithinAt v (v r ^ p - f r) (Ico 0 R) r)
    (hf_le0 : ∀ r ∈ Ioo 0 R, f r ≤ 0)
    (hf_d : ∀ r ∈ Ico 0 R, ∃ d : ℝ, HasDerivWithinAt f d (Ico 0 R) r ∧ (0 < r → d ≤ 0)) :
    ∀ r ∈ Ioo 0 R, v r / r ≤ v r ^ p - f r := fun r hr ↦ by
  let h : ℝ → ℝ := fun t ↦ t * (v t ^ p - f t) - v t
  have hh_mono : MonotoneOn h (Ico 0 R) := monoOn_Ico_ex fun t ht ↦ by
    obtain ⟨fd, hfd, hfd_np⟩ := hf_d t ht
    have hvp : HasDerivWithinAt (fun s ↦ v s ^ p) (p * v t ^ (p - 1) * (v t ^ p - f t))
        (Ico 0 R) t := ((Real.hasDerivAt_rpow_const (p := p) (x := v t)
      (Or.inr hp.le)).comp_hasDerivWithinAt t (hv_d t ht)).congr_deriv (by ring)
    refine ⟨t * (p * v t ^ (p - 1) * (v t ^ p - f t) - fd),
      (((hasDerivWithinAt_id t (Ico 0 R)).mul (hvp.sub hfd)).sub (hv_d t ht)).congr_deriv
        (by dsimp [id]; ring), fun ht0 ↦ ?_⟩
    have hvp_nn : 0 ≤ v t ^ p - f t := by
      linarith [Real.rpow_nonneg (hv_nn t ht) p, hf_le0 t ⟨ht0, ht.2⟩]
    exact mul_nonneg ht0.le (by linarith [mul_nonneg (mul_nonneg (zero_lt_one.trans hp).le
      (Real.rpow_nonneg (hv_nn t ht) (p - 1))) hvp_nn, hfd_np ht0])
  have hge : 0 ≤ h r := by simpa [h, hv0] using hh_mono ⟨le_rfl, hR⟩ ⟨hr.1.le, hr.2⟩ hr.1.le
  rw [div_le_iff₀ hr.1]; dsimp [h] at hge; linarith
private lemma radial_lambdaN_from_slope (hN : 0 < N) {p R : ℝ} {f v : ℝ → ℝ} (hp : 1 < p)
    (hR : 0 < R) (hv_cd1 : ContDiffOn ℝ 1 v (Ico 0 R)) (hv0 : v 0 = 0)
    (hv_nn : ∀ r ∈ Ico 0 R, 0 ≤ v r)
    (hv_d : ∀ r ∈ Ico 0 R, HasDerivWithinAt v (v r ^ p - f r) (Ico 0 R) r)
    (hv_ord : ∀ r ∈ Ioo 0 R, v r / r ≤ v r ^ p - f r) :
    let U : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, v t
    let u : E N → ℝ := fun x ↦ U ‖x‖
    ContDiffOn ℝ 2 u (ball 0 R) ∧ IsRadialOn 0 (ball 0 R) u ∧
    MonotoneOn U (Ico 0 R) ∧ ConvexOn ℝ (ball (0 : E N) R) u ∧
    (∀ x ∈ ball (0 : E N) R, eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun z ↦ f ‖z‖)
      x (u x) (∇ u x) (hessianOperator u x) = 0) ∧
    IsSolutionOn (ball 0 R) (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun z ↦ f ‖z‖)) u := by
  intro U u; have hp0 : 0 < p := zero_lt_one.trans hp
  have hv_d0 : HasDerivWithinAt v (-f 0) (Ici 0) 0 := by
    simpa [hv0, Real.zero_rpow hp0.ne'] using
      (hv_d 0 ⟨le_rfl, hR⟩).mono_of_mem_nhdsWithin (Ico_mem_Ici0 hR)
  obtain ⟨hU_cd2, hu_cd2, hU_d, hU_dIoo, hU0_Ici, hU20⟩ :=
    contDiff2_integral_Ico (N := N) hR hv_cd1 hv0 hv_d0
  have hv_mono : MonotoneOn v (Ioo 0 R) := monotoneOn_of_deriv_nonneg (convex_Ioo 0 R)
    (hv_cd1.continuousOn.mono Ioo_subset_Ico_self)
    (fun r hr ↦ by rw [interior_Ioo] at hr; exact ((hv_d r ⟨hr.1.le, hr.2⟩).hasDerivAt
      (Ico_mem_nhds hr.1 hr.2)).differentiableAt.differentiableWithinAt)
    fun r hr ↦ by
      rw [interior_Ioo] at hr; rw [((hv_d r ⟨hr.1.le, hr.2⟩).hasDerivAt
        (Ico_mem_nhds hr.1 hr.2)).deriv]
      exact (div_nonneg (hv_nn r ⟨hr.1.le, hr.2⟩) hr.1.le).trans (hv_ord r hr)
  have hU_mono : MonotoneOn U (Ico 0 R) := monoOn_Ico_ex fun r hr ↦
    ⟨v r, hU_d r hr, fun _ ↦ hv_nn r hr⟩
  have hU_conv : ConvexOn ℝ (Ico 0 R) U := MonotoneOn.convexOn_of_deriv (convex_Ico 0 R)
    hU_cd2.continuousOn (fun r hr ↦ by
      rw [interior_Ico] at hr; exact (hU_dIoo r hr).differentiableAt.differentiableWithinAt)
    (by rw [interior_Ico]; exact hv_mono.congr fun r hr ↦ (hU_dIoo r hr).deriv.symm)
  have hcl : ∀ x ∈ ball (0 : E N) R, eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0
      (fun z ↦ f ‖z‖) x (u x) (∇ u x) (hessianOperator u x) = 0 := fun x hx ↦ by
    have hnx : ‖x‖ < R := mem_ball_zero_iff.mp hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact radial_eigOp_at_zero hp0 hR hU_cd2 hU0_Ici hU20
    · have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0; have hr_mem : ‖x‖ ∈ Ioo 0 R := ⟨hr_pos, hnx⟩
      have ⟨hg, he⟩ := radial_hess_norm_grad_ne hx0 hnx hU_cd2 hU_dIoo
      have hdv : deriv v ‖x‖ = v ‖x‖ ^ p - f ‖x‖ :=
        ((hv_d ‖x‖ ⟨hr_pos.le, hnx⟩).hasDerivAt (Ico_mem_nhds hr_pos hnx)).deriv
      have heig : eigVal ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (hessianOperator u x) =
          v ‖x‖ ^ p - f ‖x‖ := by
        rw [show u = fun z : E N ↦ U ‖z‖ from rfl, he _, hdv]
        by_cases hba : v ‖x‖ ^ p - f ‖x‖ ≤ v ‖x‖ / ‖x‖
        · simp only [hba, ↓reduceIte]
          split_ifs <;> [rfl; exact (le_antisymm hba (hv_ord ‖x‖ hr_mem)).symm]
        · simp only [hba, ↓reduceIte, show (N - 1 : ℕ) + 1 = N by omega]
      rw [eigOp_apply, heig, show u = fun z : E N ↦ U ‖z‖ from rfl, hg,
        abs_of_nonneg (hv_nn ‖x‖ ⟨hr_pos.le, hnx⟩)]; ring
  exact ⟨hu_cd2, isRadialOn_iff.mpr ⟨U, fun x _ ↦ by simp [u]⟩, hU_mono,
    convexOn_radial_of_convexOn_mono (convex_ball 0 R) hU_conv hU_mono fun _ hx ↦ norm_Ico hx,
    hcl, (isSolutionOn_iff_classical isOpen_ball hu_cd2
      (isDegenerateElliptic_eigOp _ p 0 _)).mpr hcl⟩

/-- **Constant-RHS Dirichlet Ball Corollary of Proposition 3.7** (used in Proposition 5.12):
For $C > 0$, $p > 1$, and $0 < R$ with $R \cdot C^{(p-1)/p} < \mathrm{integralConst}\ p$,
there exists a radial convex Lipschitz function $u \in C^2(\overline{B_R(0)})$ with $u = 0$ on
$\partial B_R(0)$ and $u \le 0$ on $\overline{B_R(0)}$ solving $-\lambda_N(D^2 u) + |Du|^p = -C$
classically and in the viscosity sense on $B_R(0)$. -/
theorem exists_radial_dirichlet_ball_lambdaN_const_neg (hN : 0 < N) {p C R : ℝ} (hp : 1 < p)
    (hC : 0 < C) (hR : 0 < R) (hRC : R * C ^ ((p - 1) / p) < integralConst p) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      IsRadialOn 0 (closedBall 0 R) u ∧ ContDiffOn ℝ 2 u (closedBall 0 R) ∧
      (∃ L : ℝ≥0, LipschitzOnWith L u (closedBall 0 R)) ∧
      (∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin N)) R), u x = 0) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R, u x ≤ 0) ∧
      ConvexOn ℝ (closedBall (0 : EuclideanSpace ℝ (Fin N)) R) u ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
        eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun _ ↦ -C) x (u x) (∇ u x)
          (TauCeti.hessianOperator u x) = 0) ∧
      IsDirichletSolution (ball 0 R) ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun _ ↦ -C) u := by
  have hCp : 0 < C ^ ((p - 1) / p) := Real.rpow_pos_of_pos hC _
  set R₁ := (R + integralConst p / C ^ ((p - 1) / p)) / 2
  have hR_lt : R < R₁ := by dsimp [R₁]; linarith [(lt_div_iff₀ hCp).mpr hRC]
  have hR₁_pos : 0 < R₁ := lt_trans hR hR_lt
  have hR₁C : R₁ * C ^ ((p - 1) / p) ≤ integralConst p :=
    (le_div_iff₀ hCp).mp (by dsimp [R₁]; linarith [(lt_div_iff₀ hCp).mpr hRC])
  obtain ⟨hw0, hw_nn, _, hw_d, hw_cd1⟩ := lambdaNBarrier_spec hp hC hR₁_pos hR₁C
  set w := lambdaNBarrier p C
  have hw_d' : ∀ r ∈ Ico 0 R₁, HasDerivWithinAt w (w r ^ p - (-C)) (Ico 0 R₁) r := fun r hr ↦ by
    simpa [sub_neg_eq_add] using hw_d r hr
  have hw_ord := slope_div_le_ode_rhs hp hR₁_pos hw0 hw_nn hw_d' (fun _ _ ↦ by linarith)
    (fun r _ ↦ ⟨0, hasDerivWithinAt_const r (Ico 0 R₁) (-C), fun _ ↦ le_rfl⟩)
  obtain ⟨hu_cd2, _, hU_mono, hu_conv, hcl, _⟩ :=
    radial_lambdaN_from_slope (N := N) hN hp hR₁_pos hw_cd1 hw0 hw_nn hw_d' hw_ord
  set U : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, w t
  have hsubC : closedBall (0 : E N) R ⊆ ball 0 R₁ := closedBall_subset_ball hR_lt
  have hsh := radial_dirichlet_shift (P := fun j : Fin N ↦ j = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)
    hR (hU_mono.mono (Icc_subset_Ico_right hR_lt)) (hu_cd2.mono (ball_subset_ball hR_lt.le))
    (hu_cd2.mono hsubC).continuousOn
    (lipschitzOnWith_radial_closedBall hR (hw_cd1.continuousOn.mono (Icc_subset_Ico_right hR_lt))
      (hd_integral_Icc hR (hw_cd1.continuousOn.mono (Icc_subset_Ico_right hR_lt))))
    fun _ h ↦ h ▸ fun x hx ↦ hcl x (ball_subset_ball hR_lt.le hx)
  exact ⟨_, hsh.1, (hu_cd2.mono hsubC).sub contDiffOn_const, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1,
    (hu_conv.subset hsubC (convex_closedBall 0 R)).add_const (-U R),
    (hsh.2.2.2.2 _ rfl).1, (hsh.2.2.2.2 _ rfl).2⟩
private lemma exists_local_ode_lambdaN {p M R ρ : ℝ} {f : ℝ → ℝ} (hp : 1 < p) (hM : 0 < M)
    (hR : 0 < R) (hρ : ρ ∈ Ioo 0 R) (hRM : R * M ^ ((p - 1) / p) ≤ integralConst p)
    (hf_cont : ContinuousOn f (Icc 0 R)) (hf_le0 : ∀ r ∈ Icc 0 R, f r ≤ 0)
    (hf_le_M : ∀ r ∈ Icc 0 R, -f r ≤ M) :
    ∃ v : ℝ → ℝ, v 0 = 0 ∧ (∀ r ∈ Icc 0 ρ, 0 ≤ v r ∧ v r ≤ lambdaNBarrier p M r) ∧
      (∀ r ∈ Icc 0 ρ, HasDerivWithinAt v (v r ^ p - f r) (Icc 0 ρ) r) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨_, hw_nn, hw_mono, _, _⟩ := lambdaNBarrier_spec hp hM hR hRM
  set w := lambdaNBarrier p M; set B := w ρ + 1
  have hB_pos : 0 < B := by linarith [hw_nn ρ ⟨hρ.1.le, hρ.2⟩]
  let g : ℝ → ℝ → ℝ := fun t y ↦ (min (max y 0) B) ^ p - f t
  have hmB : ∀ y : ℝ, min (max y 0) B ∈ Icc 0 B := fun _ ↦
    ⟨le_min (le_max_right _ _) hB_pos.le, min_le_right _ _⟩
  have hg_lip : ∀ t ∈ Icc 0 ρ, LipschitzWith ⟨p * B ^ (p - 1), by positivity⟩ (g t) := fun t _ ↦
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      have h1 := (rpow_lipschitzOn_Icc hp hB_pos).dist_le_mul _ (hmB y₁) _ (hmB y₂)
      have h2 : |min (max y₁ 0) B - min (max y₂ 0) B| ≤ |y₁ - y₂| := (abs_min_sub_min_le_max _ _ _
        _).trans (max_le ((abs_max_sub_max_le_max y₁ 0 y₂ 0).trans (max_le le_rfl (by simp)))
        (by simp))
      simp only [g, Real.dist_eq, sub_sub_sub_cancel_right] at h1 ⊢
      exact h1.trans (mul_le_mul_of_nonneg_left h2
        (mul_nonneg hp0.le (Real.rpow_nonneg hB_pos.le _)))
  let L : ℝ≥0 := ⟨B ^ p + M, by linarith [Real.rpow_nonneg hB_pos.le p, hM]⟩
  obtain ⟨v, hv0, hvd⟩ := ({
      lipschitzOnWith := fun t ht ↦ (hg_lip t ht).lipschitzOnWith
      continuousOn := fun _ _ ↦
        continuousOn_const.sub (hf_cont.mono (Icc_subset_Icc_right hρ.2.le))
      norm_le := fun t ht y _ ↦ by
        have h1 := Real.rpow_nonneg (hmB y).1 p
        have h2 := Real.rpow_le_rpow (hmB y).1 (hmB y).2 hp0.le
        have h3 := hf_le0 t ⟨ht.1, ht.2.trans hρ.2.le⟩
        have h4 := hf_le_M t ⟨ht.1, ht.2.trans hρ.2.le⟩
        change |(min (max y 0) B) ^ p - f t| ≤ B ^ p + M
        rw [abs_of_nonneg (by linarith)]; linarith
      mul_max_le := by
        change (L : ℝ) * max (ρ - 0) (0 - 0) ≤ (L : ℝ) * ρ - 0
        rw [sub_zero, sub_self, max_eq_left hρ.1.le, sub_zero] } :
    IsPicardLindelof g (tmin := 0) (tmax := ρ) ⟨0, left_mem_Icc.mpr hρ.1.le⟩ (0 : ℝ)
      (L * ⟨ρ, hρ.1.le⟩) 0 L ⟨p * B ^ (p - 1), by positivity⟩
    ).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hv_cont : ContinuousOn v (Icc 0 ρ) := fun t ht ↦ (hvd t ht).continuousWithinAt
  have hv_nn : ∀ t ∈ Icc 0 ρ, 0 ≤ v t := fun t ht ↦ by
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 ρ) hv_cont (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact ((hvd s (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [interior_Icc] at hs; rw [((hvd s (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)).deriv]; dsimp only [g]
      linarith [Real.rpow_nonneg (hmB (v s)).1 p, hf_le0 s ⟨hs.1.le, hs.2.le.trans hρ.2.le⟩]
    rw [← hv0]; exact hmono (left_mem_Icc.mpr hρ.1.le) ht ht.1
  have hv_le_w : ∀ t ∈ Icc 0 ρ, v t ≤ w t := fun t ht ↦ by
    have hstrict : ρ * M ^ ((p - 1) / p) < integralConst p :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hρ.2 (Real.rpow_pos_of_pos hM _)) hRM
    have hcont_eps : ContinuousAt (fun ε : ℝ ↦ ρ * (M + ε) ^ ((p - 1) / p)) 0 :=
      continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl (by change M + 0 ≠ 0; linarith)))
    obtain ⟨ε₀, hε₀, hε₀_lt⟩ := Metric.tendsto_nhds_nhds.mp hcont_eps.tendsto
      (integralConst p - ρ * M ^ ((p - 1) / p)) (sub_pos.mpr hstrict)
    have hlt_I : ∀ ε ∈ Ioo 0 (min ε₀ 1), ρ * (M + ε) ^ ((p - 1) / p) < integralConst p :=
      fun ε hε ↦ by
        have := hε₀_lt (show dist ε 0 < ε₀ by
          rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact lt_of_lt_of_le hε.2 (min_le_left _ _))
        simp only [Real.dist_eq, add_zero, abs_lt] at this; linarith
    have hle_eps : ∀ ε ∈ Ioo 0 (min ε₀ 1), v t ≤ lambdaNBarrier p (M + ε) t := fun ε hε ↦ by
      have hMe : 0 < M + ε := by linarith [hε.1]
      set ρ' := (ρ + integralConst p / (M + ε) ^ ((p - 1) / p)) / 2
      have hρ_lt : ρ < ρ' := by
        dsimp [ρ']; linarith [(lt_div_iff₀ (Real.rpow_pos_of_pos hMe _)).mpr (hlt_I ε hε)]
      have hρ'M : ρ' * (M + ε) ^ ((p - 1) / p) ≤ integralConst p := (le_div_iff₀
        (Real.rpow_pos_of_pos hMe _)).mp (by
          dsimp [ρ']; linarith [(lt_div_iff₀ (Real.rpow_pos_of_pos hMe _)).mpr (hlt_I ε hε)])
      obtain ⟨hwe0, hwe_nn, _, hwe_d, hwe_cd1⟩ :=
        lambdaNBarrier_spec hp hMe (lt_trans hρ.1 hρ_lt) hρ'M
      refine image_le_of_deriv_right_lt_deriv_boundary' hv_cont
        (fun s hs ↦ hd_Ici_Icc (hvd s ⟨hs.1, hs.2.le⟩) hs.1 hs.2)
        (by rw [hv0, hwe0]) (hwe_cd1.continuousOn.mono (Icc_subset_Ico_right hρ_lt))
        (fun s hs ↦ hd_Ici_Ico (hwe_d s ⟨hs.1, hs.2.trans hρ_lt⟩) hs.1
          (hs.2.trans hρ_lt)) (fun s hs hveq ↦ ?_) ht
      have hle_clamp : min (max (v s) 0) B ≤ lambdaNBarrier p (M + ε) s := by
        rw [max_eq_left (hv_nn s ⟨hs.1, hs.2.le⟩), hveq]; exact min_le_left _ _
      have hpow_le := Real.rpow_le_rpow (hmB (v s)).1 hle_clamp hp0.le
      change (min (max (v s) 0) B) ^ p - f s < lambdaNBarrier p (M + ε) s ^ p + (M + ε)
      linarith [hf_le_M s ⟨hs.1, hs.2.le.trans hρ.2.le⟩, hε.1, hwe_nn s ⟨hs.1, hs.2.trans hρ_lt⟩]
    have hbar_cont : ContinuousWithinAt (fun ε : ℝ ↦ lambdaNBarrier p (M + ε) t)
        (Ioo 0 (min ε₀ 1)) 0 := ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by change M + 0 ≠ 0; linarith))).continuousWithinAt.mul ((continuousOn_invQuadInv
      hp _ (by rw [add_zero]; exact ⟨mul_nonneg (Real.rpow_nonneg hM.le _) ht.1,
        (mul_le_mul_of_nonneg_left ht.2 (Real.rpow_nonneg hM.le _)).trans_lt
          (by linarith)⟩)).comp (((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by change M + 0 ≠ 0; linarith))).mul continuousAt_const).continuousWithinAt
      fun ε hε ↦ ⟨mul_nonneg (Real.rpow_nonneg (by linarith [hε.1]) _) ht.1,
        (mul_le_mul_of_nonneg_left ht.2 (Real.rpow_nonneg (by linarith [hε.1]) _)).trans_lt
          (by linarith [hlt_I ε hε])⟩)
    have hne : (𝓝[Ioo (0 : ℝ) (min ε₀ 1)] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo (lt_min hε₀ zero_lt_one).ne]
      exact left_mem_Icc.mpr (lt_min hε₀ zero_lt_one).le)
    simpa [w, lambdaNBarrier] using
      ge_of_tendsto hbar_cont (eventually_nhdsWithin_of_forall hle_eps)
  refine ⟨v, hv0, fun t ht ↦ ⟨hv_nn t ht, hv_le_w t ht⟩, fun t ht ↦ ?_⟩
  have hclamp : min (max (v t) 0) B = v t := by
    rw [max_eq_left (hv_nn t ht), min_eq_left]; exact (hv_le_w t ht).trans
      ((hw_mono ⟨ht.1, ht.2.trans_lt hρ.2⟩ ⟨hρ.1.le, hρ.2⟩ ht.2).trans (by dsimp [B]; linarith))
  simpa [g, hclamp] using hvd t ht
private lemma unique_ode_lambdaN {p M R ρ : ℝ} {f v₁ v₂ : ℝ → ℝ} (hp : 1 < p) (hM : 0 < M)
    (hR : 0 < R) (hρ : ρ ∈ Ioo 0 R) (hRM : R * M ^ ((p - 1) / p) ≤ integralConst p)
    (h10 : v₁ 0 = 0) (h20 : v₂ 0 = 0)
    (hb1 : ∀ t ∈ Icc 0 ρ, 0 ≤ v₁ t ∧ v₁ t ≤ lambdaNBarrier p M t)
    (hb2 : ∀ t ∈ Icc 0 ρ, 0 ≤ v₂ t ∧ v₂ t ≤ lambdaNBarrier p M t)
    (hd1 : ∀ t ∈ Icc 0 ρ, HasDerivWithinAt v₁ (v₁ t ^ p - f t) (Icc 0 ρ) t)
    (hd2 : ∀ t ∈ Icc 0 ρ, HasDerivWithinAt v₂ (v₂ t ^ p - f t) (Icc 0 ρ) t) :
    ∀ t ∈ Icc 0 ρ, v₁ t = v₂ t := by
  obtain ⟨_, hw_nn, hw_mono, _, _⟩ := lambdaNBarrier_spec hp hM hR hRM
  set B := lambdaNBarrier p M ρ + 1; have hB_pos : 0 < B := by linarith [hw_nn ρ ⟨hρ.1.le, hρ.2⟩]
  have hlip : ∀ s ∈ Ico 0 ρ, LipschitzOnWith ⟨p * B ^ (p - 1), by positivity⟩
      (fun y : ℝ ↦ y ^ p - f s) (Icc 0 B) := fun s _ ↦ LipschitzOnWith.of_dist_le_mul fun y₁ hy₁
    y₂ hy₂ ↦ by simpa [Real.dist_eq, sub_sub_sub_cancel_right] using
      (rpow_lipschitzOn_Icc hp hB_pos).dist_le_mul y₁ hy₁ y₂ hy₂
  have hmemB : ∀ {u : ℝ → ℝ}, (∀ s ∈ Icc 0 ρ, 0 ≤ u s ∧ u s ≤ lambdaNBarrier p M s) →
      ∀ s ∈ Ico 0 ρ, u s ∈ Icc 0 B := fun hbu s hs ↦ ⟨(hbu s ⟨hs.1, hs.2.le⟩).1,
    (hbu s ⟨hs.1, hs.2.le⟩).2.trans ((hw_mono ⟨hs.1, hs.2.trans hρ.2⟩ ⟨hρ.1.le, hρ.2⟩
      hs.2.le).trans (by dsimp [B]; linarith))⟩
  exact fun t ht ↦ ODE_solution_unique_of_mem_Icc_right hlip
    (fun s hs ↦ (hd1 s hs).continuousWithinAt)
    (fun s hs ↦ hd_Ici_Icc (hd1 s ⟨hs.1, hs.2.le⟩) hs.1 hs.2) (hmemB hb1)
    (fun s hs ↦ (hd2 s hs).continuousWithinAt)
    (fun s hs ↦ hd_Ici_Icc (hd2 s ⟨hs.1, hs.2.le⟩) hs.1 hs.2) (hmemB hb2)
    (by rw [h10, h20]) ht

/-- **Proposition 3.7**: Let $0 < N$, $p > 1$, $R > 0$, $f \in C^1([0, R])$
be nonincreasing with $-(\mathrm{integralConst}\ p / R)^{p/(p-1)} \le f(r) \le 0$ on $[0, R]$.
Then there exists a radial, radially nondecreasing, convex function $u \in C^2(B_R(0))$ solving
$-\lambda_N(D^2 u) + |Du|^p = f(|x|)$ classically and in the viscosity sense in $B_R(0)$. -/
theorem exists_radial_C2_solution_lambdaN (hN : 0 < N) {p R : ℝ} (hp : 1 < p) (hR : 0 < R)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 R)) (hf_anti : AntitoneOn f (Icc 0 R))
    (hf_bdd : ∀ r ∈ Icc 0 R, -((integralConst p / R) ^ (p / (p - 1))) ≤ f r ∧ f r ≤ 0) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 u (ball 0 R) ∧ IsRadialOn 0 (ball 0 R) u ∧
      ConvexOn ℝ (ball (0 : EuclideanSpace ℝ (Fin N)) R) u ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
        ‖x‖ ≤ ‖y‖ → u x ≤ u y) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
        eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun z ↦ f ‖z‖) x (u x) (∇ u x)
          (TauCeti.hessianOperator u x) = 0) ∧
      Viscosity.IsSolutionOn (ball 0 R)
        (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun z ↦ f ‖z‖)) u := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set M := -f R
  rcases eq_or_lt_of_le (neg_nonneg.mpr (hf_bdd R (right_mem_Icc.mpr hR.le)).2) with hM0 | hM_pos
  · have hf0 : ∀ r ∈ Icc 0 R, f r = 0 := fun r hr ↦ le_antisymm (hf_bdd r hr).2
      (by have := hf_anti hr (right_mem_Icc.mpr hR.le) hr.2; linarith)
    have hcl0 : ∀ x ∈ ball (0 : E N) R, eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0
        (fun z ↦ f ‖z‖) x 0 (∇ (fun _ : E N ↦ (0 : ℝ)) x)
        (hessianOperator (fun _ : E N ↦ (0 : ℝ)) x) = 0 := fun x hx ↦ by
      have hg0 : ∇ (fun _ : E N ↦ (0 : ℝ)) x = 0 := by simp [gradient]
      have hh0 : hessianOperator (fun _ : E N ↦ (0 : ℝ)) x = 0 := by
        rw [← fderiv_gradient, show ∇ (fun _ : E N ↦ (0 : ℝ)) = 0 from funext fun _ ↦ by
          simp [gradient]]; simp
      rw [eigOp_apply, hg0, hh0, eigVal_def,
        show (0 : E N →L[ℝ] E N) = (0 : ℝ) • ContinuousLinearMap.id ℝ _ by ext; simp,
        orderedEig_smul_id, norm_zero, Real.zero_rpow hp0.ne',
        hf0 ‖x‖ ⟨norm_nonneg x, (mem_ball_zero_iff.mp hx).le⟩]; simp
    exact ⟨fun _ ↦ 0, contDiffOn_const, isRadialOn_iff.mpr ⟨0, fun _ _ ↦ rfl⟩,
      convexOn_const 0 (convex_ball 0 R), fun _ _ _ _ _ ↦ le_rfl, hcl0,
      (isSolutionOn_iff_classical isOpen_ball contDiffOn_const
        (isDegenerateElliptic_eigOp _ p 0 _)).mpr hcl0⟩
  · have hRM : R * M ^ ((p - 1) / p) ≤ integralConst p := by
      have hpow := Real.rpow_le_rpow hM_pos.le (show M ≤ (integralConst p / R) ^ (p / (p - 1)) by
        have := (hf_bdd R (right_mem_Icc.mpr hR.le)).1; dsimp [M]; linarith)
        (by positivity : 0 ≤ (p - 1) / p)
      rw [← Real.rpow_mul (div_nonneg (integralConst_pos hp).le hR.le),
        show p / (p - 1) * ((p - 1) / p) = 1 by field_simp [hp0.ne', hp1.ne'],
        Real.rpow_one] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow hR.le; rwa [mul_div_cancel₀ _ hR.ne'] at hmul
    have hex_rho := fun ρ (hρ : ρ ∈ Ioo 0 R) ↦ exists_local_ode_lambdaN hp hM_pos hR hρ hRM
      hf.continuousOn (fun r hr ↦ (hf_bdd r hr).2) fun r hr ↦ by
        have := hf_anti hr (right_mem_Icc.mpr hR.le) hr.2; change -f r ≤ -f R; linarith
    let v : ℝ → ℝ := fun r ↦ if h : r ∈ Ico 0 R then
      Classical.choose (hex_rho ((r + R) / 2) ⟨by linarith [h.1], by linarith [h.2]⟩) r else 0
    have hv_eq : ∀ {ρ : ℝ} (hρ : ρ ∈ Ioo 0 R),
        ∀ r ∈ Icc 0 ρ, v r = Classical.choose (hex_rho ρ hρ) r := fun {ρ} hρ r hr ↦ by
      have hrI : r ∈ Ico 0 R := ⟨hr.1, lt_of_le_of_lt hr.2 hρ.2⟩; simp only [v, hrI, ↓reduceDIte]
      set ρ' := (r + R) / 2
      have hρ' : ρ' ∈ Ioo 0 R := ⟨by dsimp [ρ']; linarith [hr.1], by dsimp [ρ']; linarith [hrI.2]⟩
      have h1 := Classical.choose_spec (hex_rho ρ hρ)
      have h2 := Classical.choose_spec (hex_rho ρ' hρ')
      exact unique_ode_lambdaN hp hM_pos hR ⟨lt_min hρ.1 hρ'.1, lt_of_le_of_lt (min_le_left _ _)
        hρ.2⟩ hRM h2.1 h1.1 (fun s hs ↦ h2.2.1 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩)
        (fun s hs ↦ h1.2.1 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
        (fun s hs ↦ (h2.2.2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).mono
          (Icc_subset_Icc_right (min_le_right _ _)))
        (fun s hs ↦ (h1.2.2 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).mono
          (Icc_subset_Icc_right (min_le_left _ _)))
        r ⟨hr.1, le_min hr.2 (show r ≤ (r + R) / 2 by linarith [hrI.2])⟩
    have hv0 : v 0 = 0 := by
      have hρ : R / 2 ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
      rw [hv_eq hρ 0 (left_mem_Icc.mpr hρ.1.le)]; exact (Classical.choose_spec (hex_rho _ hρ)).1
    have hv_nn : ∀ r ∈ Ico 0 R, 0 ≤ v r := fun r hr ↦ by
      have hρ : (r + R) / 2 ∈ Ioo 0 R := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      rw [hv_eq hρ r ⟨hr.1, by linarith [hr.2]⟩]
      exact ((Classical.choose_spec (hex_rho _ hρ)).2.1 r ⟨hr.1, by linarith [hr.2]⟩).1
    have hv_d : ∀ r ∈ Ico 0 R, HasDerivWithinAt v (v r ^ p - f r) (Ico 0 R) r := fun r hr ↦ by
      set ρ := (r + R) / 2
      have hρ : ρ ∈ Ioo 0 R := ⟨by dsimp [ρ]; linarith [hr.1], by dsimp [ρ]; linarith [hr.2]⟩
      have hrρ : r < ρ := by dsimp [ρ]; linarith [hr.2]
      have hmem : Icc 0 ρ ∈ 𝓝[Ico 0 R] r :=
        mem_nhdsWithin.mpr ⟨Iio ρ, isOpen_Iio, hrρ, fun _ h ↦ ⟨h.2.1, h.1.le⟩⟩
      have hd := ((Classical.choose_spec (hex_rho ρ hρ)).2.2 r
        ⟨hr.1, hrρ.le⟩).mono_of_mem_nhdsWithin hmem
      have hvr := hv_eq hρ r ⟨hr.1, hrρ.le⟩; rw [hvr]
      exact hd.congr_of_eventuallyEq (by filter_upwards [hmem] with t ht; exact hv_eq hρ t ht) hvr
    have hv_cd1 : ContDiffOn ℝ 1 v (Ico 0 R) := cd1_of_hd (uniqueDiffOn_Ico 0 R)
      hv_d ((ContinuousOn.rpow_const (fun r hr ↦ (hv_d r hr).continuousWithinAt)
        fun _ _ ↦ Or.inr hp0.le).sub (hf.continuousOn.mono Ico_subset_Icc_self))
    have hv_ord := slope_div_le_ode_rhs hp hR hv0 hv_nn hv_d
      (fun r hr ↦ (hf_bdd r (Ioo_subset_Icc_self hr)).2) fun t ht ↦ by
        refine ⟨derivWithin f (Icc 0 R) t,
          ((hf.differentiableOn one_ne_zero t (Ico_subset_Icc_self ht)).hasDerivWithinAt).mono
            Ico_subset_Icc_self, fun ht0 ↦ ?_⟩
        have hlim := hasDerivAt_iff_tendsto_slope.mp (((hf.differentiableOn one_ne_zero t
          (Ico_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht0 ht.2))
        refine le_of_tendsto (hlim.mono_left (nhdsWithin_mono t fun s (hs : s ∈ Ioi t) ↦
          ne_of_gt hs)) ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht.2)] with s hs hsR
        rw [slope_def_field]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          (hf_anti (Ico_subset_Icc_self ht) ⟨ht0.le.trans hs.le, hsR.le⟩ hs.le))
          (sub_nonneg.mpr hs.le)
    obtain ⟨hu_cd2, hu_rad, hU_mono, hu_conv, hcl, hvisc⟩ :=
      radial_lambdaN_from_slope (N := N) hN hp hR hv_cd1 hv0 hv_nn hv_d hv_ord
    exact ⟨_, hu_cd2, hu_rad, hu_conv,
      fun _ hx _ hy hxy ↦ hU_mono (norm_Ico hx) (norm_Ico hy) hxy, hcl, hvisc⟩

/-- **Remark 3.6**: Extension of Proposition 3.4 to weighted sub-top
operators $-\sum_{j < N - 1} a_j \lambda_j(D^2 u) + |Du|^p = f(|x|)$ with $a_j \ge 0$ and
$A = \sum_{j < N - 1} a_j > 0$ under the strict bound $-(p - 1)(A / (p r))^{p/(p-1)} < f(r)$ on
`(0, R]` (both `(a')` when $a_0 = 0$, and corrected `(b')` for arbitrary nonnegative weights). -/
theorem exists_radial_C2_closed_weightedSubTop (hN : 0 < N) {a : Fin N → ℝ}
    (ha : ∀ j : Fin N, j.1 + 1 < N → 0 ≤ a j)
    (hA : 0 < ∑ j : Fin N with j.1 + 1 < N, a j)
    {p R : ℝ} (hp : 1 < p) (hR : 0 < R) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 R))
    (hmin : ∀ r ∈ Ioc 0 R,
      -(p - 1) * ((∑ j : Fin N with j.1 + 1 < N, a j) / (p * r)) ^ (p / (p - 1)) < f r) :
    ∃ U : ℝ → ℝ,
      let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ U ‖x‖
      U 0 = 0 ∧ ContDiffOn ℝ 2 u (closedBall 0 R) ∧
      ((a ⟨0, hN⟩ = 0) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
          weightedSubTopOp a p (fun z ↦ f ‖z‖) x (u x) (∇ u x)
            (TauCeti.hessianOperator u x) = 0) ∧
        Viscosity.IsSolutionOn (ball 0 R) (weightedSubTopOp a p (fun z ↦ f ‖z‖)) u) ∧
      (((∀ r ∈ Icc 0 R, f r ≤ 0 ∧ derivWithin f (Icc 0 R) r ≤ 0) ∨
        (∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc 0 R, f r = C)) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
          weightedSubTopOp a p (fun z ↦ f ‖z‖) x (u x) (∇ u x)
            (TauCeti.hessianOperator u x) = 0) ∧
        Viscosity.IsSolutionOn (ball 0 R) (weightedSubTopOp a p (fun z ↦ f ‖z‖)) u) := by
  set A := ∑ j : Fin N with j.1 + 1 < N, a j; have hp0 : 0 < p := zero_lt_one.trans hp
  have hR' : 0 < R / A := div_pos hR hA; let fA : ℝ → ℝ := fun t ↦ f (A * t)
  have hmaps : MapsTo (fun t : ℝ ↦ A * t) (Icc 0 (R / A)) (Icc 0 R) := fun _ ht ↦
    ⟨mul_nonneg hA.le ht.1, (le_div_iff₀' hA).mp ht.2⟩
  have hminA : ∀ t ∈ Ioc 0 (R / A), radialGammaMin p t < fA t := fun t ht ↦ by
    have h1 := hmin (A * t) ⟨mul_pos hA ht.1, (le_div_iff₀' hA).mp ht.2⟩
    have heq : -(p - 1) * (A / (p * (A * t))) ^ (p / (p - 1)) = radialGammaMin p t := by
      rw [radialGammaMin_def, show A / (p * (A * t)) = (p * t)⁻¹ by
        field_simp [hA.ne', hp0.ne', ht.1.ne'], Real.inv_rpow (mul_pos hp0 ht.1).le,
        ← div_eq_mul_inv]
    rwa [heq] at h1
  obtain ⟨V, hV0, hv_cd2, hVA, hVB, hVC⟩ := exists_radial_C2_closed_subtop (N := N) hN hp hR'
    (hf.comp (contDiff_const.mul contDiff_id).contDiffOn hmaps) hminA
  let U : ℝ → ℝ := fun r ↦ A * V (r / A)
  have hnorm_sc : ∀ x : E N, ‖A⁻¹ • x‖ = ‖x‖ / A := fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hA, inv_mul_eq_div]
  have hscale_maps : MapsTo (fun x : E N ↦ A⁻¹ • x) (closedBall 0 R) (closedBall 0 (R / A)) :=
    fun x hx ↦ by simp only [mem_closedBall, dist_zero_right, hnorm_sc] at hx ⊢
                  exact div_le_div_of_nonneg_right hx hA.le
  have hscale_ball : ∀ x ∈ ball (0 : E N) R, A⁻¹ • x ∈ ball (0 : E N) (R / A) := fun x hx ↦ by
    simp only [mem_ball, dist_zero_right, hnorm_sc] at hx ⊢; exact div_lt_div_of_pos_right hx hA
  have hu_cd2 : ContDiffOn ℝ 2 (fun x : E N ↦ U ‖x‖) (closedBall 0 R) := by
    rw [show (fun x : E N ↦ U ‖x‖) = fun x ↦ A * (fun z : E N ↦ V ‖z‖) (A⁻¹ • x) from
      funext fun x ↦ by simp [U, hnorm_sc]]
    exact contDiffOn_const.mul (hv_cd2.comp (contDiffOn_id.const_smul A⁻¹) hscale_maps)
  have hv_cd_at : ∀ x ∈ ball (0 : E N) R, ContDiffAt ℝ 2 (fun z : E N ↦ V ‖z‖) (A⁻¹ • x) :=
    fun x hx ↦ hv_cd2.contDiffAt (mem_of_superset (isOpen_ball.mem_nhds (hscale_ball x hx))
      ball_subset_closedBall)
  have hgrad_sc : ∀ x ∈ ball (0 : E N) R,
      ∇ (fun z : E N ↦ U ‖z‖) x = ∇ (fun z : E N ↦ V ‖z‖) (A⁻¹ • x) := fun x hx ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (((((hasGradientAt_iff_hasFDerivAt.mp
      ((hv_cd_at x hx).differentiableAt (by norm_num)).hasGradientAt).comp x
        ((hasFDerivAt_id x).const_smul A⁻¹)).const_smul A).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [U, hnorm_sc])).congr_fderiv
      (by ext w; simp [smul_eq_mul, mul_inv_cancel_left₀ hA.ne']))).gradient
  have hhess_sc : ∀ x ∈ ball (0 : E N) R, hessianOperator (fun z : E N ↦ U ‖z‖) x =
      A⁻¹ • hessianOperator (fun z : E N ↦ V ‖z‖) (A⁻¹ • x) := fun x hx ↦ by
    rw [← fderiv_gradient, ← fderiv_gradient]
    let dSymm := (InnerProductSpace.toDual ℝ (E N)).symm.toLinearIsometry.toContinuousLinearMap
    have hgv_d : DifferentiableAt ℝ (∇ (fun z : E N ↦ V ‖z‖)) (A⁻¹ • x) :=
      (dSymm.contDiff.contDiffAt.comp (A⁻¹ • x)
        ((hv_cd_at x hx).fderiv_right (by norm_num))).differentiableAt one_ne_zero
    exact (((hgv_d.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul A⁻¹)).congr_fderiv
      (by ext w; simp)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hx) hgrad_sc)).fderiv
  have hfinish : (∀ j : Fin N, j.1 + 1 < N → a j ≠ 0 → ∀ y ∈ ball (0 : E N) (R / A),
      eigOp j p 0 (fun z ↦ fA ‖z‖) y (V ‖y‖) (∇ (fun z ↦ V ‖z‖) y)
        (hessianOperator (fun z ↦ V ‖z‖) y) = 0) →
      (∀ x ∈ ball (0 : E N) R, weightedSubTopOp a p (fun z ↦ f ‖z‖) x (U ‖x‖)
        (∇ (fun z ↦ U ‖z‖) x) (hessianOperator (fun z ↦ U ‖z‖) x) = 0) ∧
      IsSolutionOn (ball 0 R) (weightedSubTopOp a p (fun z ↦ f ‖z‖)) (fun x ↦ U ‖x‖) := by
    intro hjeq
    have hcl : ∀ x ∈ ball (0 : E N) R, weightedSubTopOp a p (fun z ↦ f ‖z‖) x (U ‖x‖)
        (∇ (fun z ↦ U ‖z‖) x) (hessianOperator (fun z ↦ U ‖z‖) x) = 0 := fun x hx ↦ by
      have hfA_y : fA ‖A⁻¹ • x‖ = f ‖x‖ := by simp [fA, hnorm_sc, mul_div_cancel₀ _ hA.ne']
      rw [weightedSubTopOp_apply, hgrad_sc x hx, hhess_sc x hx]
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 + 1 < N),
          a j * eigVal j (A⁻¹ • hessianOperator (fun z ↦ V ‖z‖) (A⁻¹ • x)) =
          (a j / A) * (‖∇ (fun z ↦ V ‖z‖) (A⁻¹ • x)‖ ^ p - f ‖x‖) := fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        by_cases haj : a j = 0
        · simp [haj]
        · have hej := hjeq j hj haj (A⁻¹ • x) (hscale_ball x hx)
          simp only [eigOp_apply, zero_mul, add_zero, hfA_y] at hej
          rw [eigVal_def, orderedEig_smul_nonneg _ j (inv_nonneg.mpr hA.le), ← eigVal_def,
            show eigVal j (hessianOperator (fun z ↦ V ‖z‖) (A⁻¹ • x)) =
              ‖∇ (fun z ↦ V ‖z‖) (A⁻¹ • x)‖ ^ p - f ‖x‖ by linarith, div_eq_mul_inv]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div,
        show (∑ j : Fin N with j.1 + 1 < N, a j) = A from rfl, div_self hA.ne', one_mul]; ring
    exact ⟨hcl, (isSolutionOn_iff_classical isOpen_ball (hu_cd2.mono ball_subset_closedBall)
      (isDegenerateElliptic_weightedSubTopOp ha p _)).mpr hcl⟩
  refine ⟨U, by simp [U, hV0], hu_cd2, fun ha0 ↦ hfinish fun j hj haj y hy ↦ (hVA j
    (Nat.pos_of_ne_zero fun h0 ↦ haj (by rw [show j = ⟨0, hN⟩ from Fin.ext h0]; exact ha0))
    hj).1 y hy, ?_⟩
  rintro (hfb | ⟨C, hC, hfC⟩)
  · refine hfinish fun j hj _ y hy ↦ ((hVB fun t ht ↦ ?_).2.2 j hj).1 y hy
    change fA t ≤ 0 ∧ derivWithin fA (Icc 0 (R / A)) t ≤ 0
    have hd : HasDerivWithinAt fA (derivWithin f (Icc 0 R) (A * t) * A) (Icc 0 (R / A)) t := by
      simpa [fA, Function.comp_def, mul_one] using ((hf.differentiableOn one_ne_zero (A * t)
        (hmaps ht)).hasDerivWithinAt).comp t
        (((hasDerivAt_id t).const_mul A).hasDerivWithinAt) hmaps
    rw [hd.derivWithin (uniqueDiffOn_Icc hR' t ht)]
    exact ⟨(hfb _ (hmaps ht)).1, mul_nonpos_of_nonpos_of_nonneg (hfb _ (hmaps ht)).2 hA.le⟩
  · exact hfinish fun j hj _ y hy ↦
      ((hVC ⟨C, hC, fun t ht ↦ hfC (A * t) (hmaps ht)⟩).2 j hj).1 y hy
end TopEigenvalueExistence
end Papers.arxiv_2608_02198
