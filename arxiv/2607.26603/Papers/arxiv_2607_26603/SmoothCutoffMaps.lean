module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Papers.arxiv_2607_26603.FiberSpace
public import Papers.arxiv_2607_26603.SmoothManifoldBridge

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth Bundle Cutoff Maps, Manifold Lipschitz Bounds, and Fiberwise Homeomorphisms

This module defines the Section 4 bundle cutoff `ξ = ∑ η_i ρ_i`, nonlinear remainder `φ = F - A`,
and truncated perturbation `φtilde = ξ • φ` on restricted linear trivializations, proves Lipschitz
bounds for `C^1` maps on compact subsets of Riemannian manifolds, verifies joint bundle continuity
of `cutoffPerturbation`, and proves the Banach fiberwise homeomorphism criterion
`exists_fiberHomeomorph_of_lipschitz` (`arXiv:2607.26603`, Section 4).

All declarations live in `namespace Papers.arxiv_2607_26603`.

## Main declarations

- `unitFiberBump`, `localFiberCutoff`, `bundleSmoothCutoff`, `bundleNonlinearRemainder`,
  `cutoffPerturbation`, `cutoffGlobalExtension`
- `Trivialization.isLinear_restrOpen`, `restrOpen_baseSet_of_subset`,
  `exists_lipschitzOn_compact_of_contMDiffOn_one`, `isContinuousBundleMap_cutoffPerturbation`,
  `exists_fiberHomeomorph_of_lipschitz`

## Source correspondence

- Section 4 (`arXiv:2607.26603`, lines 890–930): finite cover trivializations, bump cutoff `ξ`,
  remainder decomposition `F = A + φ`, and global invertibility on fibers.
-/

public section

open Bundle Filter Function Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Papers.arxiv_2607_26603

/-! ### 1. Restricted Linear Trivializations and Bundle Cutoff Definitions -/

section CutoffDefs

section RestrOpen

variable {X F : Type*} {E : X → Type*}

/-- Restricting a fiberwise linear trivialization `e` to an open subset `W : Set X` preserves
fiberwise linearity (`Trivialization.IsLinear ℝ`). -/
theorem Trivialization.isLinear_restrOpen [TopologicalSpace X]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {W : Set X} (hW : IsOpen W) :
    (e.restrOpen W hW).IsLinear ℝ :=
  ⟨fun _ hb ↦ e.linear ℝ hb.1⟩

/-- Base set of a linear trivialization restricted to an open subset `W ⊆ e.baseSet`. -/
theorem restrOpen_baseSet_of_subset [TopologicalSpace X] [TopologicalSpace F]
    [TopologicalSpace (TotalSpace F E)] (e : Trivialization F (π F E)) {W : Set X}
    (hW : IsOpen W) (hW_sub : W ⊆ e.baseSet) : (e.restrOpen W hW).baseSet = W :=
  Set.inter_eq_right.mpr hW_sub

/-- Linear coordinate map of `e.restrOpen W hW` agrees with `e.continuousLinearMapAt` on `W`. -/
theorem continuousLinearMapAt_restrOpen_eq [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommMonoid (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] (e : Trivialization F (π F E)) [e.IsLinear ℝ] {W : Set X}
    (hW : IsOpen W) {x : X} (hxW : x ∈ W) (hx : x ∈ e.baseSet) :
    let _ : (e.restrOpen W hW).IsLinear ℝ := Trivialization.isLinear_restrOpen e hW
    (e.restrOpen W hW).continuousLinearMapAt ℝ x = e.continuousLinearMapAt ℝ x := by
  let _ : (e.restrOpen W hW).IsLinear ℝ := Trivialization.isLinear_restrOpen e hW
  ext v; rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (e.restrOpen W hW)
    ⟨hx, hxW⟩, Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx]; rfl

/-- Inverse linear coordinate map of `e.restrOpen W hW` agrees with `e.symmL` on `W`. -/
theorem symmL_restrOpen_eq [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] (e : Trivialization F (π F E))
    [e.IsLinear ℝ] {W : Set X} (hW : IsOpen W) {x : X} (hxW : x ∈ W) (hx : x ∈ e.baseSet) :
    let _ : (e.restrOpen W hW).IsLinear ℝ := Trivialization.isLinear_restrOpen e hW
    (e.restrOpen W hW).symmL ℝ x = e.symmL ℝ x := by
  let _ : (e.restrOpen W hW).IsLinear ℝ := Trivialization.isLinear_restrOpen e hW
  ext w
  have hw : e.continuousLinearMapAt ℝ x ((e.restrOpen W hW).symmL ℝ x w) = w := by
    rw [← continuousLinearMapAt_restrOpen_eq e hW hxW hx]
    exact (e.restrOpen W hW).continuousLinearMapAt_symmL (R := ℝ) ⟨hx, hxW⟩ w
  rw [← e.symmL_continuousLinearMapAt (R := ℝ) hx ((e.restrOpen W hW).symmL ℝ x w), hw]

end RestrOpen

/-- Canonical `C^∞` bump parameter package at `0 : F` with inner radius `1` and outer radius `2`. -/
@[expose] def unitFiberBump (F : Type*) [NormedAddCommGroup F] :
    ContDiffBump (0 : F) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

lemma unitFiberBump_def (F : Type*) [NormedAddCommGroup F] :
    unitFiberBump F = ⟨1, 2, zero_lt_one, one_lt_two⟩ := by rfl

@[simp, grind =]
lemma unitFiberBump_rIn (F : Type*) [NormedAddCommGroup F] :
    (unitFiberBump F).rIn = 1 := by rfl

@[simp, grind =]
lemma unitFiberBump_rOut (F : Type*) [NormedAddCommGroup F] :
    (unitFiberBump F).rOut = 2 := by rfl

/-- Nonnegativity of `unitFiberBump F`. -/
lemma unitFiberBump_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [HasContDiffBump F] (w : F) : 0 ≤ unitFiberBump F w := (unitFiberBump F).nonneg' w

/-- Unit upper bound `unitFiberBump F w ≤ 1`. -/
lemma unitFiberBump_le_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [HasContDiffBump F] (w : F) : unitFiberBump F w ≤ 1 := (unitFiberBump F).le_one

/-- Inner plateau value `unitFiberBump F w = 1` for `‖w‖ ≤ 1`. -/
lemma unitFiberBump_eq_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [HasContDiffBump F] {w : F} (hw : ‖w‖ ≤ 1) : unitFiberBump F w = 1 :=
  (unitFiberBump F).one_of_mem_closedBall (by
    rwa [unitFiberBump_rIn, Metric.mem_closedBall, dist_zero_right])

/-- Outer vanishing `unitFiberBump F w = 0` for `2 ≤ ‖w‖`. -/
lemma unitFiberBump_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [HasContDiffBump F] {w : F} (hw : 2 ≤ ‖w‖) : unitFiberBump F w = 0 :=
  (unitFiberBump F).zero_of_le_dist (by rwa [unitFiberBump_rOut, dist_zero_right])

section FiberCutoff

variable {X F : Type*} {E : X → Type*} [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [HasContDiffBump F]
  [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

/-- Local fiber bump function `ρ_i(v) = ρ(r⁻¹ • Φ_i|_x(v))` associated to a linear trivialization
`e` at scale `r : ℝ`. -/
noncomputable def localFiberCutoff (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (r : ℝ) (x : X) (v : E x) : ℝ :=
  unitFiberBump F (r⁻¹ • e.continuousLinearMapAt ℝ x v)

lemma localFiberCutoff_def (e : Trivialization F (π F E)) [e.IsLinear ℝ] (r : ℝ) :
    localFiberCutoff e r = fun x v ↦ unitFiberBump F (r⁻¹ • e.continuousLinearMapAt ℝ x v) := by rfl

@[simp, grind =]
lemma localFiberCutoff_apply (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (r : ℝ) (x : X) (v : E x) :
    localFiberCutoff e r x v = unitFiberBump F (r⁻¹ • e.continuousLinearMapAt ℝ x v) := by rfl

/-- Global partition-of-unity bundle cutoff `ξ(v) = ∑ i, η_i(x) * ρ_i(v)` (Eq. `(4.24)`). -/
noncomputable def bundleSmoothCutoff {κ : Type*} [Fintype κ]
    (e : κ → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (η : κ → X → ℝ) (r : ℝ) (x : X) (v : E x) : ℝ :=
  ∑ i : κ, η i x * localFiberCutoff (e i) r x v

lemma bundleSmoothCutoff_def {κ : Type*} [Fintype κ]
    (e : κ → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ] (η : κ → X → ℝ) (r : ℝ) :
    bundleSmoothCutoff e η r = fun x v ↦ ∑ i : κ, η i x * localFiberCutoff (e i) r x v := by rfl

@[simp, grind =]
lemma bundleSmoothCutoff_apply {κ : Type*} [Fintype κ]
    (e : κ → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (η : κ → X → ℝ) (r : ℝ) (x : X) (v : E x) :
    bundleSmoothCutoff e η r x v = ∑ i : κ, η i x * localFiberCutoff (e i) r x v := by rfl

/-- If `(η i)` is nonnegative and sums to `1`, then `0 ≤ bundleSmoothCutoff e η r x v ≤ 1`. -/
lemma bundleSmoothCutoff_bounds {κ : Type*} [Fintype κ]
    (e : κ → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    {η : κ → X → ℝ} (hη_nonneg : ∀ i x, 0 ≤ η i x) (hη_sum : ∀ x, ∑ i, η i x = 1)
    (r : ℝ) (x : X) (v : E x) :
    0 ≤ bundleSmoothCutoff e η r x v ∧ bundleSmoothCutoff e η r x v ≤ 1 := by
  rw [bundleSmoothCutoff_apply]
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hη_nonneg i x) (unitFiberBump_nonneg _), ?_⟩
  exact (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (unitFiberBump_le_one _) (hη_nonneg i x)).trans_eq
    (by simp [hη_sum x])

/-- Near the zero section, when `‖(e i).continuousLinearMapAt ℝ x v‖ ≤ r` on every active chart
`x ∈ tsupport (η i)`, the bundle cutoff `bundleSmoothCutoff` equals `1`. -/
lemma bundleSmoothCutoff_eq_one {κ : Type*} [Fintype κ]
    (e : κ → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    {η : κ → X → ℝ} (hη_sum : ∀ x, ∑ i, η i x = 1) {r : ℝ} (hr : 0 < r) {x : X} {v : E x}
    (hv : ∀ i : κ, x ∈ tsupport (η i) → ‖(e i).continuousLinearMapAt ℝ x v‖ ≤ r) :
    bundleSmoothCutoff e η r x v = 1 := by
  rw [bundleSmoothCutoff_apply]
  have hterm : ∀ i : κ, η i x * localFiberCutoff (e i) r x v = η i x := fun i ↦ by
    by_cases hxi : x ∈ tsupport (η i)
    · have hnorm : ‖r⁻¹ • (e i).continuousLinearMapAt ℝ x v‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr, mul_one]
        exact hv i hxi
      rw [localFiberCutoff_apply, unitFiberBump_eq_one hnorm, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hxi, zero_mul]
  simp_rw [hterm, hη_sum x]

/-- Outside radius `2 * r` in every active chart `x ∈ tsupport (η i)`, `bundleSmoothCutoff`
vanishes. -/
lemma bundleSmoothCutoff_eq_zero {κ : Type*} [Fintype κ]
    (e : κ → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    {η : κ → X → ℝ} {r : ℝ} (hr : 0 < r) {x : X} {v : E x}
    (hv : ∀ i : κ, x ∈ tsupport (η i) → 2 * r ≤ ‖(e i).continuousLinearMapAt ℝ x v‖) :
    bundleSmoothCutoff e η r x v = 0 := by
  rw [bundleSmoothCutoff_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hxi : x ∈ tsupport (η i)
  · have hnorm : 2 ≤ ‖r⁻¹ • (e i).continuousLinearMapAt ℝ x v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, le_inv_mul_iff₀ hr, mul_comm]
      exact hv i hxi
    rw [localFiberCutoff_apply, unitFiberBump_eq_zero hnorm, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hxi, zero_mul]

end FiberCutoff

section NonlinearRemainder

variable {EB H X F : Type*} {E : X → Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace H] {I : ModelWithCorners ℝ EB H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle 2 F E I]

/-- Fiberwise nonlinear remainder `φ_x(v) = F_x(v) - A_x(v)` of `Φ` relative to its zero-section
vertical derivative `A = bundleZeroSectionDeriv Φ f hf_cov hf_zero`. -/
noncomputable def bundleNonlinearRemainder
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) (x : X) (v : E x) : E (f x) :=
  bundleFiberMap Φ f hf_cov x v - bundleZeroSectionDeriv Φ f hf_cov hf_zero x v

lemma bundleNonlinearRemainder_def
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) :
    bundleNonlinearRemainder Φ f hf_cov hf_zero =
      fun x v ↦ bundleFiberMap Φ f hf_cov x v - bundleZeroSectionDeriv Φ f hf_cov hf_zero x v := by
  rfl

@[simp, grind =]
lemma bundleNonlinearRemainder_apply
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) (x : X) (v : E x) :
    bundleNonlinearRemainder Φ f hf_cov hf_zero x v =
      bundleFiberMap Φ f hf_cov x v - bundleZeroSectionDeriv Φ f hf_cov hf_zero x v := by rfl

lemma bundleNonlinearRemainder_zero
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) (x : X) :
    bundleNonlinearRemainder Φ f hf_cov hf_zero x 0 = 0 := by
  rw [bundleNonlinearRemainder_apply, bundleFiberMap_zero Φ f hf_cov hf_zero x, map_zero, sub_zero]

section CutoffMaps

variable [HasContDiffBump F] {κ : Type*} [Fintype κ]

/-- Truncated global nonlinear perturbation `φtilde_x(v) = ξ(v) • φ_x(v)` at cutoff scale `r`. -/
noncomputable def cutoffPerturbation (e : κ → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (η : κ → X → ℝ) (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x))
    (r : ℝ) (x : X) (v : E x) : E (f x) :=
  bundleSmoothCutoff e η r x v • bundleNonlinearRemainder Φ f hf_cov hf_zero x v

lemma cutoffPerturbation_def (e : κ → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (η : κ → X → ℝ) (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) (r : ℝ) :
    cutoffPerturbation e η Φ f hf_cov hf_zero r =
      fun x v ↦ bundleSmoothCutoff e η r x v •
        bundleNonlinearRemainder Φ f hf_cov hf_zero x v := by rfl

@[simp, grind =]
lemma cutoffPerturbation_apply (e : κ → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (η : κ → X → ℝ) (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) (r : ℝ) (x : X) (v : E x) :
    cutoffPerturbation e η Φ f hf_cov hf_zero r x v =
      bundleSmoothCutoff e η r x v • bundleNonlinearRemainder Φ f hf_cov hf_zero x v := by rfl

lemma cutoffPerturbation_zero (e : κ → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (η : κ → X → ℝ) (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) (r : ℝ) (x : X) :
    cutoffPerturbation e η Φ f hf_cov hf_zero r x 0 = 0 := by
  rw [cutoffPerturbation_apply, bundleNonlinearRemainder_zero, smul_zero]

/-- Truncated global bundle map `Ftilde_x(v) = A_x(v) + ξ(v) • φ_x(v)` at cutoff scale `r`. -/
noncomputable def cutoffGlobalExtension (e : κ → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (η : κ → X → ℝ) (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x))
    (r : ℝ) (x : X) (v : E x) : E (f x) :=
  bundleZeroSectionDeriv Φ f hf_cov hf_zero x v +
    cutoffPerturbation e η Φ f hf_cov hf_zero r x v

lemma cutoffGlobalExtension_def (e : κ → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (η : κ → X → ℝ) (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) (r : ℝ) :
    cutoffGlobalExtension e η Φ f hf_cov hf_zero r =
      fun x v ↦ bundleZeroSectionDeriv Φ f hf_cov hf_zero x v +
        cutoffPerturbation e η Φ f hf_cov hf_zero r x v := by rfl

@[simp, grind =]
lemma cutoffGlobalExtension_apply (e : κ → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (η : κ → X → ℝ) (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) (r : ℝ) (x : X) (v : E x) :
    cutoffGlobalExtension e η Φ f hf_cov hf_zero r x v =
      bundleZeroSectionDeriv Φ f hf_cov hf_zero x v +
        cutoffPerturbation e η Φ f hf_cov hf_zero r x v := by rfl

lemma cutoffGlobalExtension_eq_bundleFiberMap
    (e : κ → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ] {η : κ → X → ℝ}
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x))
    {r : ℝ} {x : X} {v : E x} (hξ : bundleSmoothCutoff e η r x v = 1) :
    cutoffGlobalExtension e η Φ f hf_cov hf_zero r x v = bundleFiberMap Φ f hf_cov x v := by
  rw [cutoffGlobalExtension_apply, cutoffPerturbation_apply, hξ, one_smul,
    bundleNonlinearRemainder_apply, add_sub_cancel]

end CutoffMaps

end NonlinearRemainder

end CutoffDefs

/-! ### 2. Bump Derivative Bounds, Compact Manifold Lipschitz Bounds, and Bundle Continuity -/

section BumpAndManifoldLipschitz

/-- Uniform Fréchet derivative bound and global Lipschitz constant for `unitFiberBump F`. -/
theorem exists_unitFiberBump_fderiv_bound {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ C_b > 0, (∀ w : F, ‖fderiv ℝ (unitFiberBump F) w‖ ≤ C_b) ∧
      (∀ u w : F, |unitFiberBump F u - unitFiberBump F w| ≤ C_b * ‖u - w‖) := by
  have hρ_c1 : ContDiff ℝ 1 (⇑(unitFiberBump F)) := (unitFiberBump F).contDiff (n := 1)
  obtain ⟨w_max, -, hw_max⟩ := (isCompact_closedBall (0 : F) 3).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
    (continuous_norm.comp (hρ_c1.continuous_fderiv one_ne_zero)).continuousOn
  let C_b : ℝ := max ‖fderiv ℝ (unitFiberBump F) w_max‖ 1
  have hCb_pos : 0 < C_b := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hfderiv_le : ∀ w : F, ‖fderiv ℝ (unitFiberBump F) w‖ ≤ C_b := fun w ↦ by
    by_cases hw : w ∈ Metric.closedBall (0 : F) 3
    · exact (hw_max hw).trans (le_max_left _ _)
    · have hw_gt : 2 < ‖w‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw; linarith
      have hev : (⇑(unitFiberBump F) : F → ℝ) =ᶠ[𝓝 w] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw_gt] with z hz
        exact unitFiberBump_eq_zero (le_of_lt hz)
      rw [((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) w).congr_of_eventuallyEq hev).fderiv, norm_zero]
      exact hCb_pos.le
  exact ⟨C_b, hCb_pos, hfderiv_le, fun u w ↦ by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hρ_c1.differentiable one_ne_zero).differentiableAt)
      (fun z _ ↦ hfderiv_le z) (Set.mem_univ w) (Set.mem_univ u)⟩

/-- Scaled bump derivative bound `‖Df(w)‖ ≤ C_b / r` for `z ↦ unitFiberBump F (r⁻¹ • z)`. -/
theorem norm_fderiv_scaled_unitFiberBump_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {C_b : ℝ} (hCb : ∀ w : F, ‖fderiv ℝ (unitFiberBump F) w‖ ≤ C_b)
    {r : ℝ} (hr : 0 < r) (w : F) :
    ‖fderiv ℝ (fun z : F ↦ unitFiberBump F (r⁻¹ • z)) w‖ ≤ C_b / r := by
  have hcomp : HasFDerivAt (fun z : F ↦ unitFiberBump F (r⁻¹ • z))
      ((fderiv ℝ (unitFiberBump F) (r⁻¹ • w)).comp (r⁻¹ • ContinuousLinearMap.id ℝ F)) w :=
    ((((unitFiberBump F).contDiff (n := 1)).differentiable
      one_ne_zero).differentiableAt.hasFDerivAt).comp w ((hasFDerivAt_id w).const_smul r⁻¹)
  have hclm : (fderiv ℝ (unitFiberBump F) (r⁻¹ • w)).comp
      (r⁻¹ • ContinuousLinearMap.id ℝ F) = r⁻¹ • fderiv ℝ (unitFiberBump F) (r⁻¹ • w) := by
    ext z; simp
  rw [hcomp.fderiv, hclm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hCb (r⁻¹ • w)) hr.le

section CompactManifoldLipschitz

variable {EB H X Y : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace H] {I : ModelWithCorners ℝ EB H} [I.Boundaryless]
  [MetricSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle EB (fun x : X ↦ TangentSpace I x)]
  [IsRiemannianManifold I X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Any `C^1` map `g : X → Y` on an open subset `U` of a boundaryless `C^1` Riemannian manifold `X`
into a normed space `Y` is Lipschitz on every compact subset `S ⊆ U`. -/
theorem exists_lipschitzOn_compact_of_contMDiffOn_one
    {U S : Set X} (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    {g : X → Y} (hg : ContMDiffOn I 𝓘(ℝ, Y) 1 g U) :
    ∃ L_g > 0, ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ L_g * dist x y := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact ⟨1, one_pos, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨x_max, -, hx_max⟩ := hS.exists_isMaxOn hS_ne
      (continuous_norm.comp_continuousOn (hg.continuousOn.mono hSU))
    let B_g : ℝ := ‖g x_max‖
    have hloc : ∀ x₀ : S, ∃ r > 0, ∃ K > 0,
        ∀ x ∈ Metric.ball (x₀ : X) r, ∀ y ∈ Metric.ball (x₀ : X) r,
          ‖g x - g y‖ ≤ K * dist x y := fun ⟨x₀, hx₀S⟩ ↦ by
      let u₀ : EB := extChartAt I x₀ x₀
      have hg_at : ContMDiffAt I 𝓘(ℝ, Y) 1 g ((extChartAt I x₀).symm u₀) := by
        rw [extChartAt_to_inv x₀]; exact (hg x₀ (hSU hx₀S)).contMDiffAt (hU.mem_nhds (hSU hx₀S))
      have hcomp_cd := contMDiffAt_iff_contDiffAt.mp (hg_at.comp u₀
        ((contMDiffWithinAt_extChartAt_symm_target_self x₀).contMDiffAt
          (extChartAt_target_mem_nhds x₀)))
      obtain ⟨V₀, hV₀_open, hu₀_V₀, hV₀_cd⟩ := hcomp_cd.contDiffOn' le_rfl (by simp)
      rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hV₀_cd
      obtain ⟨ρ₁, hρ₁, hball_ρ₁⟩ := Metric.isOpen_iff.mp hV₀_open u₀ hu₀_V₀
      let ρ₀ : ℝ := ρ₁ / 2; have hρ₀ : 0 < ρ₀ := half_pos hρ₁
      have hcb_sub : Metric.closedBall u₀ ρ₀ ⊆ V₀ :=
        (Metric.closedBall_subset_ball (half_lt_self hρ₁)).trans hball_ρ₁
      obtain ⟨u_m, -, hu_m⟩ := (isCompact_closedBall u₀ ρ₀).exists_isMaxOn
        ⟨u₀, Metric.mem_closedBall_self hρ₀.le⟩ (continuous_norm.comp_continuousOn
          ((hV₀_cd.continuousOn_fderiv_of_isOpen hV₀_open le_rfl).mono hcb_sub))
      let M₀ : ℝ := max ‖fderiv ℝ (g ∘ (extChartAt I x₀).symm) u_m‖ 1
      have hM₀_pos : 0 < M₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
      obtain ⟨r, hr, _, _, L_c, hLc_pos, hr_sub, -, -, -, -, -, hr_lip⟩ :=
        exists_ball_extChartAt_lipschitz (I := I) x₀ (Filter.inter_mem
          (chart_source_mem_nhds H x₀) ((continuousAt_extChartAt x₀).preimage_mem_nhds
            (Metric.ball_mem_nhds u₀ hρ₀)))
      refine ⟨r, hr, M₀ * L_c, mul_pos hM₀_pos hLc_pos, fun x hx y hy ↦ ?_⟩
      have hxW := (hr_sub hx).1; have hyW := (hr_sub hy).1
      rw [show g x = (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x) by
          rw [Function.comp_apply, (extChartAt I x₀).left_inv (by simpa using hxW.1)],
        show g y = (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y) by
          rw [Function.comp_apply, (extChartAt I x₀).left_inv (by simpa using hyW.1)]]
      have hC_bd : ∀ u ∈ Metric.ball u₀ ρ₀,
          ‖fderiv ℝ (g ∘ (extChartAt I x₀).symm) u‖ ≤ M₀ := fun u hu ↦
        (hu_m (Metric.ball_subset_closedBall hu)).trans (le_max_left _ (1 : ℝ))
      refine ((convex_ball u₀ ρ₀).norm_image_sub_le_of_norm_fderiv_le
        (fun u hu ↦ ((hV₀_cd u (hcb_sub (Metric.ball_subset_closedBall hu))).contDiffAt
          (hV₀_open.mem_nhds (hcb_sub (Metric.ball_subset_closedBall hu)))).differentiableAt
          one_ne_zero)
        hC_bd hyW.2 hxW.2).trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hr_lip x hx y hy) hM₀_pos.le
    choose r hr K hK_pos hK_lip using hloc
    obtain ⟨t, ht_cover⟩ := hS.elim_finite_subcover
      (fun z : S ↦ Metric.ball (z : X) (r z)) (fun _ ↦ Metric.isOpen_ball)
      (fun x hxS ↦ Set.mem_iUnion.mpr ⟨⟨x, hxS⟩, Metric.mem_ball_self (hr ⟨x, hxS⟩)⟩)
    have ht_ne : t.Nonempty := by
      rcases t.eq_empty_or_nonempty with rfl | hne
      · obtain ⟨x₀, hx₀S⟩ := hS_ne; exact False.elim (by simpa using ht_cover hx₀S)
      · exact hne
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hS
      (c := fun z : t ↦ Metric.ball (z.1 : X) (r z.1)) (fun _ ↦ Metric.isOpen_ball)
      fun x hxS ↦ by
        obtain ⟨z, hzt, hxz⟩ := by simpa only [Set.mem_iUnion, exists_prop] using ht_cover hxS
        exact Set.mem_iUnion.mpr ⟨⟨z, hzt⟩, hxz⟩
    let L_g : ℝ := max (t.sup' ht_ne K) (2 * B_g / δ + 1)
    have hK_max_pos : 0 < t.sup' ht_ne K := by
      obtain ⟨z₀, hz₀⟩ := ht_ne; exact (hK_pos z₀).trans_le (Finset.le_sup' K hz₀)
    refine ⟨L_g, lt_of_lt_of_le hK_max_pos (le_max_left _ _), fun x hxS y hyS ↦ ?_⟩
    by_cases hxy : dist x y < δ
    · obtain ⟨⟨z, hzt⟩, hsub⟩ := hleb x hxS
      exact (hK_lip z x (hsub (Metric.mem_ball_self hδ)) y
        (hsub (by rwa [Metric.mem_ball, dist_comm]))).trans
        ((mul_le_mul_of_nonneg_right (Finset.le_sup' K hzt) dist_nonneg).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
    · push Not at hxy
      have hbd : ‖g x - g y‖ ≤ 2 * B_g :=
        (norm_sub_le (g x) (g y)).trans ((add_le_add (hx_max hxS) (hx_max hyS)).trans_eq
          (two_mul B_g).symm)
      have hBg_nn : 0 ≤ B_g := norm_nonneg _
      calc ‖g x - g y‖ ≤ 2 * B_g := hbd
        _ = (2 * B_g / δ) * δ := (div_mul_cancel₀ (2 * B_g) hδ.ne').symm
        _ ≤ (2 * B_g / δ + 1) * dist x y := (by linarith : 2 * B_g / δ * δ ≤
            (2 * B_g / δ + 1) * δ).trans (mul_le_mul_of_nonneg_left hxy (by positivity))
        _ ≤ L_g * dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

end CompactManifoldLipschitz

/-- Positive separation margin `d_sep > 0` keeping `dist x x' < d_sep` inside `W k` whenever
`x ∈ tsupport (η k)`. -/
theorem exists_tsupport_separation {X κ : Type*} [MetricSpace X] [CompactSpace X]
    [Finite κ] {W : κ → Set X} (hW_open : ∀ k, IsOpen (W k))
    {η : κ → X → ℝ} (hη_supp : ∀ k, tsupport (η k) ⊆ W k) :
    ∃ d_sep > 0, ∀ (k : κ), ∀ x ∈ tsupport (η k), ∀ x' : X, dist x x' < d_sep → x' ∈ W k := by
  classical
  let _ := Fintype.ofFinite κ
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨1, one_pos, fun k ↦ IsEmpty.elim hκ k⟩
  · have hsingle : ∀ k : κ, ∃ d > 0,
        ∀ x ∈ tsupport (η k), ∀ x' : X, dist x x' < d → x' ∈ W k := fun k ↦ by
      rcases (tsupport (η k)).eq_empty_or_nonempty with hempty | hne
      · exact ⟨1, one_pos, fun x hx ↦ False.elim (by rw [hempty] at hx; exact hx)⟩
      · have hrad : ∀ z : tsupport (η k), ∃ δ > 0, Metric.ball (z : X) (2 * δ) ⊆ W k :=
          fun ⟨z, hz⟩ ↦ by
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hW_open k) z (hη_supp k hz)
          exact ⟨r / 2, half_pos hr, by rwa [mul_div_cancel₀ r two_ne_zero]⟩
        choose δ hδ hball using hrad
        obtain ⟨t, ht⟩ := (isClosed_tsupport (η k)).isCompact.elim_finite_subcover
          (fun z : tsupport (η k) ↦ Metric.ball (z : X) (δ z)) (fun _ ↦ Metric.isOpen_ball)
          (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ ⟨x, hx⟩)⟩)
        have ht_ne : t.Nonempty := by
          rcases t.eq_empty_or_nonempty with rfl | hne_t
          · obtain ⟨x₀, hx₀⟩ := hne; exact False.elim (by simpa using ht hx₀)
          · exact hne_t
        refine ⟨t.inf' ht_ne δ, (Finset.lt_inf'_iff ht_ne).mpr fun z _ ↦ hδ z,
          fun x hx x' hxx' ↦ ?_⟩
        obtain ⟨z, hzt, hxz⟩ := by simpa only [Set.mem_iUnion, exists_prop] using ht hx
        refine hball z ?_; rw [Metric.mem_ball] at hxz ⊢
        have hd_le := Finset.inf'_le δ hzt
        calc dist x' z ≤ dist x' x + dist x z := dist_triangle _ _ _
          _ < 2 * δ z := by rw [dist_comm x' x]; linarith
    choose d hd hsep using hsingle
    exact ⟨Finset.univ.inf' Finset.univ_nonempty d,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hd k,
      fun k x hx x' hxx' ↦ hsep k x hx x' (hxx'.trans_le (Finset.inf'_le d (Finset.mem_univ k)))⟩

section CutoffContinuity

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a : α ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (0 : ℝ))
  | insert i s hi ih =>
    rw [show (fun a ↦ ∑ j ∈ insert i s, g j a) = fun a ↦ g i a + ∑ j ∈ s, g j a by
      ext a; exact Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma continuous_bundleSmoothCutoff {X F κ : Type*} {E : X → Type*}
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [HasContDiffBump F]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [Fintype κ] (e : κ → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    {η : κ → X → ℝ} (hη_cont : ∀ i, Continuous (η i))
    (hη_supp : ∀ i, tsupport (η i) ⊆ (e i).baseSet) (r : ℝ) :
    Continuous (fun p : TotalSpace F E ↦ bundleSmoothCutoff e η r p.proj p.2) := by
  simp_rw [bundleSmoothCutoff_apply]
  refine continuous_finset_sum_real Finset.univ fun i _ ↦
    continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
  have hproj_at := (FiberBundle.continuous_proj F E).continuousAt (x := p₀)
  by_cases hp₀ : p₀.proj ∈ (e i).baseSet
  · refine (((hη_cont i).continuousAt.comp hproj_at).mul
      ((unitFiberBump F).continuous.continuousAt.comp ((continuousAt_const (y := r⁻¹)).smul
        ((e i).toOpenPartialHomeomorph.continuousAt
          ((e i).mem_source.mpr hp₀)).snd))).congr_of_eventuallyEq ?_
    filter_upwards [hproj_at.preimage_mem_nhds ((e i).open_baseSet.mem_nhds hp₀)] with p hp
    rw [localFiberCutoff_apply, Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (e i) hp]
    rfl
  · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hproj_at.preimage_mem_nhds ((isClosed_tsupport (η i)).isOpen_compl.mem_nhds
      (fun hmem ↦ hp₀ (hη_supp i hmem)))] with p hp
    rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]

private lemma isContinuousBundleMap_smul {X F : Type*} {E : X → Type*}
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    {g : X → X} (hg : Continuous g) {ξ : ∀ x : X, E x → ℝ}
    (hξ : Continuous (fun p : TotalSpace F E ↦ ξ p.proj p.2))
    {Ψ : ∀ x : X, E x → E (g x)} (hΨ : IsContinuousBundleMap F E g Ψ) :
    IsContinuousBundleMap F E g (fun x v ↦ ξ x v • Ψ x v) := by
  rw [isContinuousBundleMap_iff] at hΨ ⊢
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
  have hgp := hg.continuousAt.comp ((FiberBundle.continuous_proj F E).continuousAt (x := p₀))
  let e₂ := trivializationAt F E (g p₀.proj)
  have hp₀ : g p₀.proj ∈ e₂.baseSet := mem_baseSet_trivializationAt F E (g p₀.proj)
  have hΨ_at : ContinuousAt (fun p : TotalSpace F E ↦ (e₂ ⟨g p.proj, Ψ p.proj p.2⟩).2) p₀ :=
    ((e₂.toOpenPartialHomeomorph.continuousAt (e₂.mem_source.mpr hp₀ :
      TotalSpace.mk' F (g p₀.proj) (Ψ p₀.proj p₀.2) ∈ e₂.source)).comp_of_eq
        hΨ.continuousAt rfl).snd
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hgp, (hξ.continuousAt.smul hΨ_at).congr_of_eventuallyEq ?_⟩
  filter_upwards [hgp.preimage_mem_nhds (e₂.open_baseSet.mem_nhds hp₀)] with p hp
  exact (e₂.linearEquivAt ℝ (g p.proj) hp).map_smul (ξ p.proj p.2) (Ψ p.proj p.2)

/-- Joint continuity on `TotalSpace F E` of `cutoffPerturbation` whenever each `η i` is continuous
and compactly/closedly supported in `(e i).baseSet`. -/
theorem isContinuousBundleMap_cutoffPerturbation
    {EB H X F κ : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace H] {I : ModelWithCorners ℝ EB H} [I.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [HasContDiffBump F]
    {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle 2 F E I]
    [Fintype κ] (e : κ → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    {η : κ → X → ℝ} (hη_cont : ∀ i, Continuous (η i))
    (hη_supp : ∀ i, tsupport (η i) ⊆ (e i).baseSet)
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (f : X ≃ₘ^1⟮I, I⟯ X) (hf_cov : ∀ p, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)) (r : ℝ) :
    IsContinuousBundleMap F E f (cutoffPerturbation e η Φ f hf_cov hf_zero r) :=
  isContinuousBundleMap_smul f.continuous (continuous_bundleSmoothCutoff e hη_cont hη_supp r)
    (isContinuousBundleMap_sub_over f.continuous
      (isContinuousBundleMap_bundleFiberMap Φ.continuous f hf_cov)
      (isContinuousBundleMap_bundleZeroSectionDeriv Φ f hf_cov hf_zero))

end CutoffContinuity

end BumpAndManifoldLipschitz

/-! ### 3. Fiberwise Homeomorphism Criterion via Banach Contraction -/

section FiberwiseHomeomorph

/-- If a perturbation `ψ : E x → E (f x)` has sufficiently small Lipschitz constant relative to the
two-sided lower bound `ℓ` of `A` on a finite-rank vector bundle, then `v ↦ A x v + ψ v` is a
homeomorphism `E x ≃ₜ E (f x)`. -/
theorem exists_fiberHomeomorph_of_lipschitz
    {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    {f : X → X} {A : ∀ x : X, E x ≃L[ℝ] E (f x)} {nrm : ∀ x : X, E x → ℝ}
    {ℓ L r₁ r₂ L_ψ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hequiv : ∀ (y : X) (u : E y), r₁ * ‖u‖ ≤ nrm y u ∧ nrm y u ≤ r₂ * ‖u‖)
    (hbounds : HasTwoSidedBundleBounds f A nrm ℓ L) (hLψ_nonneg : 0 ≤ L_ψ)
    (hsmall : (r₂ / (r₁ * ℓ)) * L_ψ ≤ 1 / 2) (x : X) {ψ : E x → E (f x)}
    (hψ_lip : ∀ v₁ v₂ : E x, ‖ψ v₁ - ψ v₂‖ ≤ L_ψ * ‖v₁ - v₂‖) :
    ∃ g : E x ≃ₜ E (f x), ⇑g = fun v ↦ A x v + ψ v := by
  let e₀ := trivializationAt F E x
  let _ : FiniteDimensional ℝ (E x) := (e₀.continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt F E x)).symm.toLinearEquiv.finiteDimensional
  let _ : CompleteSpace (E x) := FiniteDimensional.completeSpace ℝ (E x)
  rcases hasTwoSidedBundleBounds_iff.mp hbounds with ⟨hℓ, _, hA_bd⟩
  let K_inv : ℝ := r₂ / (r₁ * ℓ)
  have hKinv_pos : 0 < K_inv := div_pos hr₂ (mul_pos hr₁ hℓ)
  have hAsymm_bd : ∀ w : E (f x), ‖(A x).symm w‖ ≤ K_inv * ‖w‖ := fun w ↦ by
    have h1 := (hequiv x ((A x).symm w)).1; have h3 := (hequiv (f x) w).2
    have h2 : ℓ * nrm x ((A x).symm w) ≤ nrm (f x) w := by
      simpa only [(A x).apply_symm_apply] using (hA_bd x ((A x).symm w)).1
    dsimp only [K_inv]; rw [div_mul_eq_mul_div, le_div_iff₀' (mul_pos hr₁ hℓ)]; nlinarith
  let step : E (f x) → E x → E x := fun w v ↦ (A x).symm (w - ψ v)
  have hcontr : ∀ w : E (f x), ContractingWith (1 / 2 : ℝ≥0) (step w) := fun w ↦ by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm,
      show step w v₁ - step w v₂ = (A x).symm (ψ v₂ - ψ v₁) by
        dsimp only [step]; rw [← map_sub, show (w - ψ v₁) - (w - ψ v₂) = ψ v₂ - ψ v₁ by abel]]
    calc ‖(A x).symm (ψ v₂ - ψ v₁)‖ ≤ K_inv * ‖ψ v₂ - ψ v₁‖ := hAsymm_bd _
      _ ≤ K_inv * (L_ψ * ‖v₂ - v₁‖) := mul_le_mul_of_nonneg_left (hψ_lip v₂ v₁) hKinv_pos.le
      _ ≤ (1 / 2) * ‖v₁ - v₂‖ := by
          rw [norm_sub_rev, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  let inv : E (f x) → E x := fun w ↦ (hcontr w).fixedPoint (step w)
  have hfix : ∀ w : E (f x), step w (inv w) = inv w := fun w ↦ (hcontr w).fixedPoint_isFixedPt
  have hψ_cont : Continuous ψ :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_ψ) fun v₁ v₂ ↦ by
      rw [Real.coe_toNNReal L_ψ hLψ_nonneg, dist_eq_norm, dist_eq_norm]
      exact hψ_lip v₁ v₂).continuous
  have hinv_cont : Continuous inv := (LipschitzWith.of_dist_le_mul
    (K := Real.toNNReal (2 * K_inv)) fun w₁ w₂ ↦ by
    rw [Real.coe_toNNReal (2 * K_inv) (by positivity), dist_eq_norm, dist_eq_norm]
    have hdiff_eq : inv w₁ - inv w₂ =
        (A x).symm (w₁ - w₂) - (A x).symm (ψ (inv w₁) - ψ (inv w₂)) := by
      conv_lhs => rw [← hfix w₁, ← hfix w₂]
      dsimp only [step]; rw [← map_sub, ← map_sub]; congr 1; abel
    have htri : ‖inv w₁ - inv w₂‖ ≤
        ‖(A x).symm (w₁ - w₂)‖ + ‖(A x).symm (ψ (inv w₁) - ψ (inv w₂))‖ := by
      rw [hdiff_eq]; exact norm_sub_le _ _
    have hb1 := hAsymm_bd (w₁ - w₂)
    have hb2 : ‖(A x).symm (ψ (inv w₁) - ψ (inv w₂))‖ ≤ (1 / 2) * ‖inv w₁ - inv w₂‖ :=
      (hAsymm_bd _).trans ((mul_le_mul_of_nonneg_left (hψ_lip _ _) hKinv_pos.le).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)))
    linarith).continuous
  exact ⟨⟨⟨fun v ↦ A x v + ψ v, inv,
    fun v ↦ by
      symm
      refine (hcontr (A x v + ψ v)).fixedPoint_unique ?_
      change (A x).symm ((A x v + ψ v) - ψ v) = v
      rw [add_sub_cancel_right, (A x).symm_apply_apply],
    fun w ↦ by
      have h := congrArg (A x) (hfix w)
      dsimp only [step] at h
      rw [(A x).apply_symm_apply] at h
      exact (sub_eq_iff_eq_add.mp h).symm⟩,
    (A x).continuous.add hψ_cont, hinv_cont⟩, rfl⟩

end FiberwiseHomeomorph

end Papers.arxiv_2607_26603
