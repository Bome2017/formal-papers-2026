/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.SemicontinuousCrandallIshii
public import Papers.arxiv_2604_05578.LimitPointwise

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Comparison Principle for the Limit Dirichlet Problem `(D_0)`

Formalizes `Lemma comparison` (`\label{comparison}`) from Section 7.1 of `arXiv:2604.05578` on
bounded domains `Ω`, together with its consequence for weak viscosity sub- and supersolutions via
`Lemma pointwise`:
1. Perturbed strict interior viscosity sub/supersolutions `v_δ = v + δ ψ` and `w_δ = w - δ ψ`
   satisfying `G ≤ -δ` and `δ ≤ G` in `Ω` via `\eqref{additive}` and `limitPerturbation_exists`.
2. Passage to closed second-order semijets `closedUpperSemijet` / `closedLowerSemijet` using joint
   continuity of `limitBellmanIsaacsOp`.
3. `limit_comparison` (`Lemma comparison`, `\label{comparison}`): via quadratic doubling on compact
   `closure Ω ×ˢ closure Ω`, `TauCeti.PDE.crandall_ishii_quadratic_of_isLocalMaxOn_usc_lsc`, and
   `\eqref{l.3}`.
4. `limit_weak_comparison`: comparison between weak viscosity sub- and supersolutions of `(D_0)`.

## Main declarations

* `Papers.«arxiv-2604.05578».isLimitInteriorViscositySubsolution_add_perturbation`,
  `Papers.«arxiv-2604.05578».isLimitInteriorViscositySupersolution_sub_perturbation`: shifted strict
  viscosity sub- and supersolutions.
* `Papers.«arxiv-2604.05578».limit_comparison`: `Lemma comparison` (`\label{comparison}`).
* `Papers.«arxiv-2604.05578».limit_weak_comparison`: weak-sense comparison principle for `(D_0)`.

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`
(`arXiv:2604.05578v1`), Section 7.1 (`\label{comparison}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

section PerturbedSubSupersolutions

private lemma hessianOperator_add {N : ℕ} {f g : SpatialVec N → ℝ} {x : SpatialVec N}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    TauCeti.hessianOperator (fun y ↦ f y + g y) x =
      TauCeti.hessianOperator f x + TauCeti.hessianOperator g x := by
  have hev : ∇ (fun y ↦ f y + g y) =ᶠ[𝓝 x] ∇ f + ∇ g := by
    filter_upwards [(hf.eventually (by simp)).and (hg.eventually (by simp))] with y ⟨hyf, hyg⟩
    exact TauCeti.gradient_add (hyf.differentiableAt (by norm_num))
      (hyg.differentiableAt (by norm_num))
  have hdf : HasFDerivAt (∇ f) (TauCeti.hessianOperator f x) x := by
    rw [← TauCeti.fderiv_gradient]
    exact ((hf.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hdg : HasFDerivAt (∇ g) (TauCeti.hessianOperator g x) x := by
    rw [← TauCeti.fderiv_gradient]
    exact ((hg.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [← TauCeti.fderiv_gradient, hev.fderiv_eq, (hdf.add hdg).fderiv]

private lemma hessianOperator_sub {N : ℕ} {f g : SpatialVec N → ℝ} {x : SpatialVec N}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    TauCeti.hessianOperator (fun y ↦ f y - g y) x =
      TauCeti.hessianOperator f x - TauCeti.hessianOperator g x := by
  have hev : ∇ (fun y ↦ f y - g y) =ᶠ[𝓝 x] ∇ f - ∇ g := by
    filter_upwards [(hf.eventually (by simp)).and (hg.eventually (by simp))] with y ⟨hyf, hyg⟩
    exact TauCeti.gradient_sub (hyf.differentiableAt (by norm_num))
      (hyg.differentiableAt (by norm_num))
  have hdf : HasFDerivAt (∇ f) (TauCeti.hessianOperator f x) x := by
    rw [← TauCeti.fderiv_gradient]
    exact ((hf.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hdg : HasFDerivAt (∇ g) (TauCeti.hessianOperator g x) x := by
    rw [← TauCeti.fderiv_gradient]
    exact ((hg.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [← TauCeti.fderiv_gradient, hev.fderiv_eq, (hdf.sub hdg).fderiv]

private lemma hessianOperator_const_mul {N : ℕ} (c : ℝ) {f : SpatialVec N → ℝ} {x : SpatialVec N}
    (hf : ContDiffAt ℝ 2 f x) :
    TauCeti.hessianOperator (fun y ↦ c * f y) x = c • TauCeti.hessianOperator f x := by
  have hev : ∇ (fun y ↦ c * f y) =ᶠ[𝓝 x] c • ∇ f :=
    Filter.Eventually.of_forall fun y ↦ TauCeti.gradient_const_smul (f := f) (x := y) c
  have hdf : HasFDerivAt (∇ f) (TauCeti.hessianOperator f x) x := by
    rw [← TauCeti.fderiv_gradient]
    exact ((hf.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [← TauCeti.fderiv_gradient, hev.fderiv_eq, (hdf.const_smul c).fderiv]

private lemma limitBellmanIsaacsOpHom_smul_zero {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ kPlus kMinus : SpatialVec N → SpatialVec N)
    (lam : L) (mu : M) (x : SpatialVec N) (δ r : ℝ) (p : SpatialVec N)
    (X : SpatialVec N →L[ℝ] SpatialVec N) :
    limitBellmanIsaacsOpHom σ b c gMinus gPlus γ₀ kPlus kMinus lam mu
        x (δ * r) (δ • p) (δ • X) =
      δ * limitBellmanIsaacsOpHom σ b c gMinus gPlus γ₀ kPlus kMinus lam mu x r p X := by
  rw [limitBellmanIsaacsOpHom_def, limitBellmanIsaacsOpHom_def, limitBellmanIsaacsOpHomTerm_def,
    limitBellmanIsaacsOpHomTerm_def, matrixTraceSpatialOp_transpose_mul,
    matrixTraceSpatialOp_transpose_mul, real_inner_smul_right]
  have hsum : ∑ i : Fin k, ⟪(δ • X) (WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i)),
        WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i)⟫_ℝ =
      ∑ i : Fin k, δ * ⟪X (WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i)),
        WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i)⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [smul_apply, real_inner_smul_left]
  rw [hsum, ← Finset.mul_sum]; ring

private lemma limitBellmanIsaacsOpSupZero_perturbation_le {N k : ℕ} {L M : Type*}
    [Nonempty L] [Nonempty M] {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c : L → M → ThinVec N → ℝ}
    {gMinus gPlus : SpatialVec N → ℝ} {γ₀ kPlus kMinus : SpatialVec N → SpatialVec N}
    (hc_nonneg : IsCoeffNonneg Ω c) {ψ : SpatialVec N → ℝ} {x : SpatialVec N} (hx : x ∈ closure Ω)
    (hψ_nonpos : ψ x ≤ 0)
    (hψ_neg : ∀ (lam : L) (mu : M),
      limitBellmanIsaacsOpHom σ b c gMinus gPlus γ₀ kPlus kMinus lam mu
        x 0 (∇ ψ x) (TauCeti.hessianOperator ψ x) ≤ -1)
    {δ : ℝ} (hδ : 0 < δ) :
    limitBellmanIsaacsOpSupZero σ b c gMinus gPlus γ₀ kPlus kMinus
      x (δ * ψ x) (δ • ∇ ψ x) (δ • TauCeti.hessianOperator ψ x) ≤ -δ := by
  rw [limitBellmanIsaacsOpSupZero_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨lam, mu⟩, rfl⟩
  dsimp only
  rw [limitBellmanIsaacsOpHom_smul_zero]
  have hc0 := isCoeffNonneg_limitCoeffC hc_nonneg x hx lam mu
  have hmul : limitCoeffC c lam mu x * ψ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0 hψ_nonpos
  have h0 := hψ_neg lam mu
  rw [limitBellmanIsaacsOpHom_def, limitBellmanIsaacsOpHomTerm_def] at h0
  have hhom_le : limitBellmanIsaacsOpHom σ b c gMinus gPlus γ₀ kPlus kMinus lam mu
      x (ψ x) (∇ ψ x) (TauCeti.hessianOperator ψ x) ≤ -1 := by
    rw [limitBellmanIsaacsOpHom_def, limitBellmanIsaacsOpHomTerm_def]; linarith
  linarith [mul_le_mul_of_nonneg_left hhom_le hδ.le]

/-- Perturbed strict interior viscosity subsolution `v_δ = v + δ ψ` satisfies
`G(x, v_δ x, ∇ φ x, hessianOperator φ x) ≤ -δ` on `Ω`. -/
theorem isLimitInteriorViscositySubsolution_add_perturbation {N k : ℕ} {L M : Type*}
    [Nonempty L] [Nonempty M] {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {gMinus gPlus : SpatialVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ} {C_tilde : ℝ} {ω_tilde : ℝ → ℝ}
    (hlim_reg : IsLimitBellmanIsaacsRegular Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
      C_tilde ω_tilde)
    (hc_nonneg : IsCoeffNonneg Ω c)
    {v : SpatialVec N → ℝ}
    (hv_sub : IsLimitInteriorViscositySubsolution Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus
      lMinus v)
    {ψ : SpatialVec N → ℝ} (hψ_cd : IsContDiffOnClosure 2 ψ (closure Ω))
    (hψ_nonpos : ∀ x ∈ closure Ω, ψ x ≤ 0)
    (hψ_neg : ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M),
      limitBellmanIsaacsOpHom σ b c gMinus gPlus γ₀ kPlus kMinus lam mu
        x 0 (∇ ψ x) (TauCeti.hessianOperator ψ x) ≤ -1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ x ∈ Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ x →
      TauCeti.PDE.TouchesFromAboveOn Ω (fun y ↦ v y + δ * ψ y) φ x →
        limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
          x (v x + δ * ψ x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ -δ := by
  obtain ⟨_, _, _, hbddL, _⟩ := isLimitBellmanIsaacsRegular_iff.mp hlim_reg
  obtain ⟨U, hU, hKU, hψU⟩ := isContDiffOnClosure_iff.mp hψ_cd
  intro x hx φ hφ htouch
  have hx_cl : x ∈ closure Ω := subset_closure hx
  have hψ_at : ContDiffAt ℝ 2 ψ x := hψU.contDiffAt (hU.mem_nhds (hKU hx_cl))
  have hδψ_at : ContDiffAt ℝ 2 (fun y ↦ δ * ψ y) x := contDiffAt_const.mul hψ_at
  have hφ_sub : ContDiffAt ℝ 2 (fun y ↦ φ y - δ * ψ y) x := hφ.sub hδψ_at
  have htouch_v : TauCeti.PDE.TouchesFromAboveOn Ω v (fun y ↦ φ y - δ * ψ y) x := by
    rw [TauCeti.PDE.touchesFromAboveOn_iff] at htouch ⊢
    refine ⟨hx, by linarith [htouch.2.1], htouch.2.2.mono fun y hy ↦ by linarith⟩
  have hv_x := isLimitInteriorViscositySubsolution_iff.mp hv_sub x hx _ hφ_sub htouch_v
  have hgrad_sub : ∇ (fun y ↦ φ y - δ * ψ y) x = ∇ φ x - δ • ∇ ψ x := by
    change ∇ (φ - δ • ψ) x = ∇ φ x - δ • ∇ ψ x
    rw [TauCeti.gradient_sub (hφ.differentiableAt (by norm_num))
        ((hψ_at.differentiableAt (by norm_num)).const_smul δ),
      TauCeti.gradient_const_smul (f := ψ) (x := x) δ, starRingEnd_apply, star_trivial]
  have hhess_sub : TauCeti.hessianOperator (fun y ↦ φ y - δ * ψ y) x =
      TauCeti.hessianOperator φ x - δ • TauCeti.hessianOperator ψ x := by
    rw [hessianOperator_sub hφ hδψ_at, hessianOperator_const_mul δ hψ_at]
  rw [hgrad_sub, hhess_sub] at hv_x
  have hadd := limitBellmanIsaacsOp_sub_le (hbddL x hx_cl)
    (v x + δ * ψ x) (v x) (∇ φ x) (∇ (fun y ↦ φ y - δ * ψ y) x)
    (TauCeti.hessianOperator φ x) (TauCeti.hessianOperator (fun y ↦ φ y - δ * ψ y) x)
  rw [hgrad_sub, hhess_sub, add_sub_cancel_left, sub_sub_cancel, sub_sub_cancel] at hadd
  have hsup := limitBellmanIsaacsOpSupZero_perturbation_le hc_nonneg hx_cl
    (hψ_nonpos x hx_cl) (hψ_neg x hx_cl) hδ
  linarith only [hv_x, hadd, hsup]

/-- Perturbed strict interior viscosity supersolution `w_δ = w - δ ψ` satisfies
`δ ≤ G(x, w_δ x, ∇ φ x, hessianOperator φ x)` on `Ω`. -/
theorem isLimitInteriorViscositySupersolution_sub_perturbation {N k : ℕ} {L M : Type*}
    [Nonempty L] [Nonempty M] {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {gMinus gPlus : SpatialVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ} {C_tilde : ℝ} {ω_tilde : ℝ → ℝ}
    (hlim_reg : IsLimitBellmanIsaacsRegular Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
      C_tilde ω_tilde)
    (hc_nonneg : IsCoeffNonneg Ω c)
    {w : SpatialVec N → ℝ}
    (hw_sup : IsLimitInteriorViscositySupersolution Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus
      lMinus w)
    {ψ : SpatialVec N → ℝ} (hψ_cd : IsContDiffOnClosure 2 ψ (closure Ω))
    (hψ_nonpos : ∀ x ∈ closure Ω, ψ x ≤ 0)
    (hψ_neg : ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M),
      limitBellmanIsaacsOpHom σ b c gMinus gPlus γ₀ kPlus kMinus lam mu
        x 0 (∇ ψ x) (TauCeti.hessianOperator ψ x) ≤ -1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ x ∈ Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ x →
      TauCeti.PDE.TouchesFromBelowOn Ω (fun y ↦ w y - δ * ψ y) φ x →
        δ ≤ limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
          x (w x - δ * ψ x) (∇ φ x) (TauCeti.hessianOperator φ x) := by
  obtain ⟨_, _, _, hbddL, _⟩ := isLimitBellmanIsaacsRegular_iff.mp hlim_reg
  obtain ⟨U, hU, hKU, hψU⟩ := isContDiffOnClosure_iff.mp hψ_cd
  intro x hx φ hφ htouch
  have hx_cl : x ∈ closure Ω := subset_closure hx
  have hψ_at : ContDiffAt ℝ 2 ψ x := hψU.contDiffAt (hU.mem_nhds (hKU hx_cl))
  have hδψ_at : ContDiffAt ℝ 2 (fun y ↦ δ * ψ y) x := contDiffAt_const.mul hψ_at
  have hφ_add : ContDiffAt ℝ 2 (fun y ↦ φ y + δ * ψ y) x := hφ.add hδψ_at
  have htouch_w : TauCeti.PDE.TouchesFromBelowOn Ω w (fun y ↦ φ y + δ * ψ y) x := by
    rw [TauCeti.PDE.touchesFromBelowOn_iff] at htouch ⊢
    refine ⟨hx, by linarith [htouch.2.1], htouch.2.2.mono fun y hy ↦ by linarith⟩
  have hw_x := isLimitInteriorViscositySupersolution_iff.mp hw_sup x hx _ hφ_add htouch_w
  have hgrad_add : ∇ (fun y ↦ φ y + δ * ψ y) x = ∇ φ x + δ • ∇ ψ x := by
    change ∇ (φ + δ • ψ) x = ∇ φ x + δ • ∇ ψ x
    rw [TauCeti.gradient_add (hφ.differentiableAt (by norm_num))
        ((hψ_at.differentiableAt (by norm_num)).const_smul δ),
      TauCeti.gradient_const_smul (f := ψ) (x := x) δ, starRingEnd_apply, star_trivial]
  have hhess_add : TauCeti.hessianOperator (fun y ↦ φ y + δ * ψ y) x =
      TauCeti.hessianOperator φ x + δ • TauCeti.hessianOperator ψ x := by
    rw [hessianOperator_add hφ hδψ_at, hessianOperator_const_mul δ hψ_at]
  rw [hgrad_add, hhess_add] at hw_x
  have hadd := limitBellmanIsaacsOp_sub_le (hbddL x hx_cl)
    (w x) (w x - δ * ψ x) (∇ (fun y ↦ φ y + δ * ψ y) x) (∇ φ x)
    (TauCeti.hessianOperator (fun y ↦ φ y + δ * ψ y) x) (TauCeti.hessianOperator φ x)
  rw [hgrad_add, hhess_add, sub_sub_cancel, add_sub_cancel_left, add_sub_cancel_left] at hadd
  have hsup := limitBellmanIsaacsOpSupZero_perturbation_le hc_nonneg hx_cl
    (hψ_nonpos x hx_cl) (hψ_neg x hx_cl) hδ
  linarith only [hw_x, hadd, hsup]

end PerturbedSubSupersolutions

section ComparisonPrinciple

private lemma limitBellmanIsaacsOp_le_of_mem_closedUpperSemijet {N k : ℕ} {L M : Type*}
    [Nonempty L] [Nonempty M] {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {gMinus gPlus : SpatialVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ} {C_tilde : ℝ} {ω_tilde : ℝ → ℝ}
    (hlim_reg : IsLimitBellmanIsaacsRegular Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
      C_tilde ω_tilde)
    {v : SpatialVec N → ℝ} {C_rhs : ℝ}
    (hv : ∀ x ∈ Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ x →
      TauCeti.PDE.TouchesFromAboveOn Ω v φ x →
        limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
          x (v x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ C_rhs)
    {x p : SpatialVec N} {X : SpatialVec N →L[ℝ] SpatialVec N}
    (hx : x ∈ Ω) (hq : (p, X) ∈ TauCeti.PDE.closedUpperSemijet Ω v x) :
    limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x (v x) p X ≤
      C_rhs := by
  have hcont := continuousOn_limitBellmanIsaacsOp hlim_reg
  have hjet : ∀ y ∈ Ω, ∀ (q : SpatialVec N) (Y : SpatialVec N →L[ℝ] SpatialVec N),
      (q, Y) ∈ TauCeti.PDE.upperSemijet Ω v y →
        limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus y (v y) q Y ≤
          C_rhs := fun y hy q Y hqY ↦ by
    have hseq : ∀ n : ℕ, limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
        y (v y) q (Y + ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (SpatialVec N)) ≤
        C_rhs := fun n ↦ by
      obtain ⟨hcd, hst, hgrad, hhess⟩ :=
        TauCeti.PDE.strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet hqY
          (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
      have hres := hv y hy _ (hcd.contDiffAt.of_le (by simp)) hst.touchesFromAboveOn
      rwa [hgrad, hhess] at hres
    have hlim_δ : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim_Y : Tendsto (fun n : ℕ ↦ Y + ((n : ℝ) + 1)⁻¹ •
        ContinuousLinearMap.id ℝ (SpatialVec N)) atTop (𝓝 Y) := by
      simpa using (tendsto_const_nhds (x := Y)).add
        (hlim_δ.smul_const (ContinuousLinearMap.id ℝ (SpatialVec N)))
    have hlim_q : Tendsto (fun n : ℕ ↦ (y, v y, q, Y + ((n : ℝ) + 1)⁻¹ •
        ContinuousLinearMap.id ℝ (SpatialVec N))) atTop (𝓝[closure Ω ×ˢ univ] (y, v y, q, Y)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim_Y)))
        (.of_forall fun _ ↦ ⟨subset_closure hy, mem_univ _⟩)
    exact le_of_tendsto ((hcont (y, v y, q, Y) ⟨subset_closure hy, mem_univ _⟩).tendsto.comp hlim_q)
      (.of_forall hseq)
  rw [TauCeti.PDE.mem_closedUpperSemijet_iff] at hq
  rcases hq with ⟨_, _, xs, ps, Xs, hmem, hxs, hvs, hps, hXs⟩
  have hlim_q : Tendsto (fun k : ℕ ↦ (xs k, v (xs k), ps k, Xs k))
      atTop (𝓝[closure Ω ×ˢ univ] (x, v x, p, X)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hxs.prodMk_nhds (hvs.prodMk_nhds (hps.prodMk_nhds hXs)))
      (.of_forall fun k ↦ ⟨subset_closure (TauCeti.PDE.mem_upperSemijet_iff.mp (hmem k)).1,
        mem_univ _⟩)
  exact le_of_tendsto ((hcont (x, v x, p, X) ⟨subset_closure hx, mem_univ _⟩).tendsto.comp hlim_q)
    (.of_forall fun k ↦ hjet _ (TauCeti.PDE.mem_upperSemijet_iff.mp (hmem k)).1 _ _ (hmem k))

private lemma le_limitBellmanIsaacsOp_of_mem_closedLowerSemijet {N k : ℕ} {L M : Type*}
    [Nonempty L] [Nonempty M] {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {gMinus gPlus : SpatialVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ} {C_tilde : ℝ} {ω_tilde : ℝ → ℝ}
    (hlim_reg : IsLimitBellmanIsaacsRegular Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
      C_tilde ω_tilde)
    {w : SpatialVec N → ℝ} {C_lhs : ℝ}
    (hw : ∀ x ∈ Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ x →
      TauCeti.PDE.TouchesFromBelowOn Ω w φ x →
        C_lhs ≤ limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
          x (w x) (∇ φ x) (TauCeti.hessianOperator φ x))
    {x p : SpatialVec N} {X : SpatialVec N →L[ℝ] SpatialVec N}
    (hx : x ∈ Ω) (hq : (p, X) ∈ TauCeti.PDE.closedLowerSemijet Ω w x) :
    C_lhs ≤ limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
      x (w x) p X := by
  have hcont := continuousOn_limitBellmanIsaacsOp hlim_reg
  have hjet : ∀ y ∈ Ω, ∀ (q : SpatialVec N) (Y : SpatialVec N →L[ℝ] SpatialVec N),
      (q, Y) ∈ TauCeti.PDE.lowerSemijet Ω w y →
        C_lhs ≤ limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
          y (w y) q Y := fun y hy q Y hqY ↦ by
    have hseq : ∀ n : ℕ, C_lhs ≤ limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus
        lMinus y (w y) q (Y - ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (SpatialVec N)) :=
      fun n ↦ by
        obtain ⟨hcd, hst, hgrad, hhess⟩ :=
          TauCeti.PDE.strictTouchesFromBelowOn_quadratic_of_mem_lowerSemijet hqY
            (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
        have hres := hw y hy _ (hcd.contDiffAt.of_le (by simp)) hst.touchesFromBelowOn
        rwa [hgrad, hhess] at hres
    have hlim_δ : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim_Y : Tendsto (fun n : ℕ ↦ Y - ((n : ℝ) + 1)⁻¹ •
        ContinuousLinearMap.id ℝ (SpatialVec N)) atTop (𝓝 Y) := by
      simpa using (tendsto_const_nhds (x := Y)).sub
        (hlim_δ.smul_const (ContinuousLinearMap.id ℝ (SpatialVec N)))
    have hlim_q : Tendsto (fun n : ℕ ↦ (y, w y, q, Y - ((n : ℝ) + 1)⁻¹ •
        ContinuousLinearMap.id ℝ (SpatialVec N))) atTop (𝓝[closure Ω ×ˢ univ] (y, w y, q, Y)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim_Y)))
        (.of_forall fun _ ↦ ⟨subset_closure hy, mem_univ _⟩)
    exact ge_of_tendsto ((hcont (y, w y, q, Y) ⟨subset_closure hy, mem_univ _⟩).tendsto.comp hlim_q)
      (.of_forall hseq)
  rw [TauCeti.PDE.mem_closedLowerSemijet_iff] at hq
  rcases hq with ⟨_, _, xs, ps, Xs, hmem, hxs, hws, hps, hXs⟩
  have hlim_q : Tendsto (fun k : ℕ ↦ (xs k, w (xs k), ps k, Xs k))
      atTop (𝓝[closure Ω ×ˢ univ] (x, w x, p, X)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hxs.prodMk_nhds (hws.prodMk_nhds (hps.prodMk_nhds hXs)))
      (.of_forall fun k ↦ ⟨subset_closure (TauCeti.PDE.mem_lowerSemijet_iff.mp (hmem k)).1,
        mem_univ _⟩)
  exact ge_of_tendsto ((hcont (x, w x, p, X) ⟨subset_closure hx, mem_univ _⟩).tendsto.comp hlim_q)
    (.of_forall fun k ↦ hjet _ (TauCeti.PDE.mem_lowerSemijet_iff.mp (hmem k)).1 _ _ (hmem k))

private lemma limitBellmanIsaacsOp_sub_of_ishii_quad {N k : ℕ} {L M : Type*}
    [Nonempty L] [Nonempty M] {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {gMinus gPlus : SpatialVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ} {C_tilde : ℝ} {ω_tilde : ℝ → ℝ}
    (hlim_reg : IsLimitBellmanIsaacsRegular Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
      C_tilde ω_tilde)
    {x y : SpatialVec N} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω)
    {r : ℝ} {ε : ℝ} (hε : 0 < ε) {X Y : SpatialVec N →L[ℝ] SpatialVec N}
    (hquad : ∀ v w : SpatialVec N, ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ≤ (3 / ε) * ‖v - w‖ ^ 2) :
    let p : SpatialVec N := (1 / ε) • (x - y)
    limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus y r p Y -
      limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x r p X ≤
        3 * C_tilde ^ 2 * (‖x - y‖ ^ 2 / ε) + C_tilde * (‖x - y‖ ^ 2 / ε) +
          (|r| + 1) * ω_tilde ‖x - y‖ := by
  intro p
  obtain ⟨_, _, _, hbddL, hlipL⟩ := isLimitBellmanIsaacsRegular_iff.mp hlim_reg
  let B : ℝ := 3 * C_tilde ^ 2 * (‖x - y‖ ^ 2 / ε) + C_tilde * (‖x - y‖ ^ 2 / ε) +
    (|r| + 1) * ω_tilde ‖x - y‖
  rw [limitBellmanIsaacsOp_def, limitBellmanIsaacsOp_def, sub_le_comm]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨lam, rfl⟩
  have hbu := bddBelow_limitBellmanIsaacsOp_outer_range (hbddL y hy) r p Y
  have h1 := csInf_le hbu ⟨lam, rfl⟩
  have hbv := bddAbove_limitBellmanIsaacsOpTerm_range (hbddL x hx) lam r p X
  have h2 : sSup (Set.range fun mu : M ↦ limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu y)
        (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu y) (limitCoeffC c lam mu y)
        (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu y) r p Y) ≤
      sSup (Set.range fun mu : M ↦ limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x)
        (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x) (limitCoeffC c lam mu x)
        (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x) r p X) + B := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨mu, rfl⟩
    have htr : matrixTraceSpatialOp
          ((limitSigma σ γ₀ lam mu x)ᵀ * limitSigma σ γ₀ lam mu x) X -
        matrixTraceSpatialOp
          ((limitSigma σ γ₀ lam mu y)ᵀ * limitSigma σ γ₀ lam mu y) Y ≤
        3 * C_tilde ^ 2 * (‖x - y‖ ^ 2 / ε) := by
      rw [matrixTraceSpatialOp_transpose_mul, matrixTraceSpatialOp_transpose_mul,
        ← Finset.sum_sub_distrib]
      have hsum_le : ∑ i : Fin k,
          (⟪X (WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i)),
              WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i)⟫_ℝ -
            ⟪Y (WithLp.toLp 2 (limitSigma σ γ₀ lam mu y i)),
              WithLp.toLp 2 (limitSigma σ γ₀ lam mu y i)⟫_ℝ) ≤
          ∑ i : Fin k, (3 / ε) *
            ‖WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i) -
              WithLp.toLp 2 (limitSigma σ γ₀ lam mu y i)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hquad _ _
      have hsum_eq : ∑ i : Fin k, (3 / ε) *
            ‖WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i) -
              WithLp.toLp 2 (limitSigma σ γ₀ lam mu y i)‖ ^ 2 =
          (3 / ε) * ‖limitSigma σ γ₀ lam mu x - limitSigma σ γ₀ lam mu y‖ ^ 2 := by
        rw [← Finset.mul_sum]; congr 1
        rw [frobenius_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdiff_row : WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i) -
            WithLp.toLp 2 (limitSigma σ γ₀ lam mu y i) =
            WithLp.toLp 2 ((limitSigma σ γ₀ lam mu x - limitSigma σ γ₀ lam mu y) i) := by
          apply WithLp.ofLp_injective 2; ext j; simp
        rw [hdiff_row, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
      have hlip_sig : ‖limitSigma σ γ₀ lam mu x - limitSigma σ γ₀ lam mu y‖ ^ 2 ≤
          (C_tilde * ‖x - y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hlipL x hx y hy lam mu).1 2
      have hmul : (3 / ε) * ‖limitSigma σ γ₀ lam mu x - limitSigma σ γ₀ lam mu y‖ ^ 2 ≤
          3 * C_tilde ^ 2 * (‖x - y‖ ^ 2 / ε) := by
        have h3 := mul_le_mul_of_nonneg_left hlip_sig (by positivity : 0 ≤ 3 / ε)
        have heq_rhs : (3 / ε) * (C_tilde * ‖x - y‖) ^ 2 = 3 * C_tilde ^ 2 * (‖x - y‖ ^ 2 / ε) := by
          ring
        linarith
      linarith
    have hbp : ⟪limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x -
          limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu y, p⟫_ℝ ≤
        C_tilde * (‖x - y‖ ^ 2 / ε) := by
      have hp_norm : ‖p‖ = ‖x - y‖ / ε := by
        dsimp [p]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
      calc ⟪limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x -
              limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu y, p⟫_ℝ
          ≤ ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x -
              limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu y‖ * ‖p‖ :=
            (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ (C_tilde * ‖x - y‖) * (‖x - y‖ / ε) :=
            mul_le_mul (hlipL x hx y hy lam mu).2.1 hp_norm.le (norm_nonneg _) (by positivity)
        _ = C_tilde * (‖x - y‖ ^ 2 / ε) := by ring
    have hcr : (limitCoeffC c lam mu y - limitCoeffC c lam mu x) * r ≤ |r| * ω_tilde ‖x - y‖ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm, mul_comm]
      exact mul_le_mul_of_nonneg_left (hlipL x hx y hy lam mu).2.2.1 (abs_nonneg r)
    have hf_diff : limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x -
        limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu y ≤ ω_tilde ‖x - y‖ :=
      (le_abs_self _).trans (hlipL x hx y hy lam mu).2.2.2
    have hterm_le : limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu y)
          (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu y) (limitCoeffC c lam mu y)
          (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu y) r p Y ≤
        limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x)
          (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x) (limitCoeffC c lam mu x)
          (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x) r p X + B := by
      rw [limitBellmanIsaacsOpTerm_def, limitBellmanIsaacsOpTerm_def]
      rw [inner_sub_left] at hbp
      dsimp [B]; linarith
    exact hterm_le.trans (add_le_add_left (le_csSup hbv ⟨mu, rfl⟩) B)
  dsimp only at h1; linarith only [h1, h2]

private lemma doubling_tendsto_interior_point {N : ℕ} {Ω : Set (SpatialVec N)}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {v_δ w_δ : SpatialVec N → ℝ}
    (hvδ_usc : UpperSemicontinuousOn v_δ (closure Ω))
    (hwδ_lsc : LowerSemicontinuousOn w_δ (closure Ω))
    {z₀ : SpatialVec N} (hz₀_cl : z₀ ∈ closure Ω) (hgap : w_δ z₀ < v_δ z₀)
    (hbδ_le : ∀ x ∈ frontier Ω, v_δ x ≤ w_δ x) :
    ∃ (ε : ℕ → ℝ) (x_seq y_seq : ℕ → SpatialVec N) (φ_sub : ℕ → ℕ) (M_r : ℝ),
      (∀ n, 0 < ε n) ∧ (∀ n, x_seq n ∈ closure Ω) ∧ (∀ n, y_seq n ∈ closure Ω) ∧
      (∀ n, IsMaxOn (fun q : SpatialVec N × SpatialVec N ↦
          v_δ q.1 - w_δ q.2 - ‖q.1 - q.2‖ ^ 2 / (2 * ε n))
        (closure Ω ×ˢ closure Ω) (x_seq n, y_seq n)) ∧
      Tendsto (fun j ↦ ‖x_seq (φ_sub j) - y_seq (φ_sub j)‖) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ ‖x_seq (φ_sub j) - y_seq (φ_sub j)‖ ^ 2 / (2 * ε (φ_sub j)))
        atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, x_seq (φ_sub j) ∈ Ω ∧ y_seq (φ_sub j) ∈ Ω) ∧
      (∀ j, w_δ (y_seq (φ_sub j)) ≤ v_δ (x_seq (φ_sub j))) ∧
      (∀ j, |v_δ (x_seq (φ_sub j))| ≤ M_r) := by
  have hK_cpt : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hK_ne : (closure Ω).Nonempty := ⟨z₀, hz₀_cl⟩
  have hKK_cpt : IsCompact (closure Ω ×ˢ closure Ω) := hK_cpt.prod hK_cpt
  have hKK_ne : (closure Ω ×ˢ closure Ω).Nonempty := ⟨(z₀, z₀), hz₀_cl, hz₀_cl⟩
  obtain ⟨m_v, _, hm_v⟩ := hvδ_usc.exists_isMaxOn hK_ne hK_cpt
  obtain ⟨m_w, _, hm_w⟩ := hwδ_lsc.exists_isMinOn hK_ne hK_cpt
  let M_v := v_δ m_v; let m_w0 := w_δ m_w
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hmax_seq : ∀ n : ℕ, ∃ p : SpatialVec N × SpatialVec N,
      p ∈ closure Ω ×ˢ closure Ω ∧
        IsMaxOn (fun q : SpatialVec N × SpatialVec N ↦
            v_δ q.1 - w_δ q.2 - ‖q.1 - q.2‖ ^ 2 / (2 * ε n))
          (closure Ω ×ˢ closure Ω) p := fun n ↦ by
    have husc_prod : UpperSemicontinuousOn
        (fun q : SpatialVec N × SpatialVec N ↦ v_δ q.1 - w_δ q.2 - ‖q.1 - q.2‖ ^ 2 / (2 * ε n))
        (closure Ω ×ˢ closure Ω) := by
      have h1 : UpperSemicontinuousOn (fun q : SpatialVec N × SpatialVec N ↦ v_δ q.1)
          (closure Ω ×ˢ closure Ω) := hvδ_usc.comp continuous_fst.continuousOn fun _ hq ↦ hq.1
      have h2 : UpperSemicontinuousOn (fun q : SpatialVec N × SpatialVec N ↦ -w_δ q.2)
          (closure Ω ×ˢ closure Ω) :=
        (upperSemicontinuousOn_neg_iff.mpr hwδ_lsc).comp continuous_snd.continuousOn fun _ hq ↦ hq.2
      have h3 : ContinuousOn
          (fun q : SpatialVec N × SpatialVec N ↦ -(‖q.1 - q.2‖ ^ 2 / (2 * ε n)))
          (closure Ω ×ˢ closure Ω) :=
        ((((continuous_fst.sub continuous_snd).norm.pow 2).div_const (2 * ε n)).neg).continuousOn
      simpa only [sub_eq_add_neg] using (h1.add h2).add h3.upperSemicontinuousOn
    exact husc_prod.exists_isMaxOn hKK_ne hKK_cpt
  choose pts hpts_mem hpts_max using hmax_seq
  let x_seq : ℕ → SpatialVec N := fun n ↦ (pts n).1
  let y_seq : ℕ → SpatialVec N := fun n ↦ (pts n).2
  have hx_mem : ∀ n, x_seq n ∈ closure Ω := fun n ↦ (hpts_mem n).1
  have hy_mem : ∀ n, y_seq n ∈ closure Ω := fun n ↦ (hpts_mem n).2
  have hpen_bdd : ∀ n, ‖x_seq n - y_seq n‖ ^ 2 / (2 * ε n) ≤ (M_v - m_w0) - (v_δ z₀ - w_δ z₀) :=
    fun n ↦ by
      have h := hpts_max n (a := (z₀, z₀)) ⟨hz₀_cl, hz₀_cl⟩
      have hv1 : v_δ (x_seq n) ≤ M_v := hm_v (hx_mem n)
      have hw1 : m_w0 ≤ w_δ (y_seq n) := hm_w (hy_mem n)
      change v_δ z₀ - w_δ z₀ - ‖z₀ - z₀‖ ^ 2 / (2 * ε n) ≤
        v_δ (x_seq n) - w_δ (y_seq n) - ‖x_seq n - y_seq n‖ ^ 2 / (2 * ε n) at h
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, sub_zero] at h
      linarith only [h, hv1, hw1]
  have hdist_lim : Tendsto (fun n ↦ ‖x_seq n - y_seq n‖) atTop (𝓝 0) := by
    let C_b : ℝ := max 1 ((M_v - m_w0) - (v_δ z₀ - w_δ z₀))
    have hCb : 0 < C_b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C_b / η ^ 2)
    rw [eventually_atTop]; refine ⟨N₀, fun n hn ↦ ?_⟩
    have hn_gt : 2 * C_b / η ^ 2 < (n : ℝ) + 1 :=
      hN₀.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
    have hsq_lt : ‖x_seq n - y_seq n‖ ^ 2 < η ^ 2 := by
      have hmul : ‖x_seq n - y_seq n‖ ^ 2 ≤ 2 * C_b * ε n := by
        have h1 := mul_le_mul_of_nonneg_right ((hpen_bdd n).trans (le_max_right (1 : ℝ) _))
          (by positivity : 0 ≤ 2 * ε n)
        have hne : 2 * ε n ≠ 0 := by positivity
        rw [div_mul_cancel₀ _ hne] at h1; linarith only [h1]
      have hε_lt : 2 * C_b * ε n < η ^ 2 := by
        dsimp [ε]
        rw [mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have h1 := (div_lt_iff₀ (sq_pos_of_pos hη)).mp hn_gt
        linarith only [h1]
      exact hmul.trans_lt hε_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact lt_of_pow_lt_pow_left₀ 2 hη.le hsq_lt
  obtain ⟨x_inf, hx_inf_cl, φ_sub, hφ_mono, hx_sub_lim⟩ := hK_cpt.tendsto_subseq hx_mem
  have hy_sub_lim : Tendsto (fun j ↦ y_seq (φ_sub j)) atTop (𝓝 x_inf) := by
    have hdiff : Tendsto (fun j ↦ x_seq (φ_sub j) - y_seq (φ_sub j)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hdist_lim.comp hφ_mono.tendsto_atTop)
    simpa using hx_sub_lim.sub hdiff
  obtain ⟨M_max, hM_max_cl, hM_max⟩ :=
    (hvδ_usc.add (upperSemicontinuousOn_neg_iff.mpr hwδ_lsc)).exists_isMaxOn hK_ne hK_cpt
  have hM_max_pos : 0 < v_δ M_max - w_δ M_max := by
    have h0 := hM_max hz₀_cl; dsimp at h0; linarith only [hgap, h0]
  have hpen_sub_lim :
      Tendsto (fun j ↦ ‖x_seq (φ_sub j) - y_seq (φ_sub j)‖ ^ 2 / (2 * ε (φ_sub j)))
        atTop (𝓝 0) := by
    by_contra hnot_zero
    rw [Metric.tendsto_atTop] at hnot_zero; push Not at hnot_zero
    obtain ⟨η, hη, hfreq⟩ := hnot_zero
    have h1 := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_sub_lim
      (.of_forall fun j ↦ hx_mem (φ_sub j))).eventually
        (hvδ_usc x_inf hx_inf_cl (v_δ x_inf + η / 3) (by linarith))
    have h2 := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_sub_lim
      (.of_forall fun j ↦ hy_mem (φ_sub j))).eventually
        (hwδ_lsc x_inf hx_inf_cl (w_δ x_inf - η / 3) (by linarith))
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (h1.and h2)
    obtain ⟨j, hj, hdist⟩ := hfreq J
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    obtain ⟨hv_j, hw_j⟩ := hJ j hj
    have hM_le := hpts_max (φ_sub j) (a := (M_max, M_max)) ⟨hM_max_cl, hM_max_cl⟩
    change v_δ M_max - w_δ M_max - ‖M_max - M_max‖ ^ 2 / (2 * ε (φ_sub j)) ≤
      v_δ (x_seq (φ_sub j)) - w_δ (y_seq (φ_sub j)) -
        ‖x_seq (φ_sub j) - y_seq (φ_sub j)‖ ^ 2 / (2 * ε (φ_sub j)) at hM_le
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, sub_zero] at hM_le
    have hM_inf := hM_max hx_inf_cl; dsimp at hM_inf
    have hv_j' : v_δ (x_seq (φ_sub j)) < v_δ x_inf + η / 3 := hv_j
    have hw_j' : w_δ x_inf - η / 3 < w_δ (y_seq (φ_sub j)) := hw_j
    linarith only [hη, hM_le, hM_inf, hv_j', hw_j', hdist]
  have hx_inf_int : x_inf ∈ Ω := by
    have hM_le_inf : v_δ M_max - w_δ M_max ≤ v_δ x_inf - w_δ x_inf := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have h1 := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_sub_lim
        (.of_forall fun j ↦ hx_mem (φ_sub j))).eventually
          (hvδ_usc x_inf hx_inf_cl (v_δ x_inf + η / 3) (by linarith))
      have h2 := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_sub_lim
        (.of_forall fun j ↦ hy_mem (φ_sub j))).eventually
          (hwδ_lsc x_inf hx_inf_cl (w_δ x_inf - η / 3) (by linarith))
      obtain ⟨J, hJ⟩ := eventually_atTop.mp (h1.and h2)
      have hv_j : v_δ (x_seq (φ_sub J)) < v_δ x_inf + η / 3 := (hJ J le_rfl).1
      have hw_j : w_δ x_inf - η / 3 < w_δ (y_seq (φ_sub J)) := (hJ J le_rfl).2
      have hM_le := hpts_max (φ_sub J) (a := (M_max, M_max)) ⟨hM_max_cl, hM_max_cl⟩
      change v_δ M_max - w_δ M_max - ‖M_max - M_max‖ ^ 2 / (2 * ε (φ_sub J)) ≤
        v_δ (x_seq (φ_sub J)) - w_δ (y_seq (φ_sub J)) -
          ‖x_seq (φ_sub J) - y_seq (φ_sub J)‖ ^ 2 / (2 * ε (φ_sub J)) at hM_le
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, sub_zero] at hM_le
      have hnn : 0 ≤ ‖x_seq (φ_sub J) - y_seq (φ_sub J)‖ ^ 2 / (2 * ε (φ_sub J)) := by positivity
      linarith only [hη, hM_le, hv_j, hw_j, hnn]
    have hx_not_fr : x_inf ∉ frontier Ω := fun hfr ↦ by
      linarith [hbδ_le x_inf hfr, hM_max_pos, hM_le_inf]
    rw [frontier, Set.mem_sdiff, hΩ.interior_eq] at hx_not_fr
    by_contra hx_not_Ω; exact hx_not_fr ⟨hx_inf_cl, hx_not_Ω⟩
  have hv_le_w_pts : ∀ j, w_δ (y_seq (φ_sub j)) ≤ v_δ (x_seq (φ_sub j)) := fun j ↦ by
    have hM := hpts_max (φ_sub j) (a := (z₀, z₀)) ⟨hz₀_cl, hz₀_cl⟩
    change v_δ z₀ - w_δ z₀ - ‖z₀ - z₀‖ ^ 2 / (2 * ε (φ_sub j)) ≤
      v_δ (x_seq (φ_sub j)) - w_δ (y_seq (φ_sub j)) -
        ‖x_seq (φ_sub j) - y_seq (φ_sub j)‖ ^ 2 / (2 * ε (φ_sub j)) at hM
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, sub_zero] at hM
    have hnn : 0 ≤ ‖x_seq (φ_sub j) - y_seq (φ_sub j)‖ ^ 2 / (2 * ε (φ_sub j)) := by positivity
    linarith only [hM, hgap, hnn]
  refine ⟨ε, x_seq, y_seq, φ_sub, max |M_v| |m_w0|, hε_pos, hx_mem, hy_mem, hpts_max,
    hdist_lim.comp hφ_mono.tendsto_atTop, hpen_sub_lim,
    (hx_sub_lim.eventually (hΩ.mem_nhds hx_inf_int)).and
      (hy_sub_lim.eventually (hΩ.mem_nhds hx_inf_int)),
    hv_le_w_pts, fun j ↦ ?_⟩
  have h1 : v_δ (x_seq (φ_sub j)) ≤ M_v := hm_v (hx_mem (φ_sub j))
  have h2 : m_w0 ≤ w_δ (y_seq (φ_sub j)) := hm_w (hy_mem (φ_sub j))
  exact abs_le.mpr
    ⟨by linarith only [hv_le_w_pts j, h2, neg_abs_le m_w0, le_max_right |M_v| |m_w0|],
      by linarith only [h1, le_abs_self M_v, le_max_left |M_v| |m_w0|]⟩

/-- **Lemma comparison** (`\label{comparison}`, TeX L1589–1605): under the standing hypotheses on a
bounded open domain `Ω`, if `v` is upper semicontinuous on `closure Ω` and a viscosity subsolution
of `G = 0` in `Ω`, `w` is lower semicontinuous on `closure Ω` and a viscosity supersolution of
`G = 0` in `Ω`, and `v ≤ w` on `frontier Ω`, then `v ≤ w` on `closure Ω` (and in particular on
`Ω`). -/
theorem limit_comparison {N k : ℕ} {L M : Type*} [Nonempty L] [Nonempty M]
    {Ω : Set (SpatialVec N)} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    (hc_nonneg : IsCoeffNonneg Ω c)
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus)
    (hglob : IsGlobalElliptic Ω σ γ₀)
    {gMinus gPlus : SpatialVec N → ℝ} (hh : IsHeightRegularity Ω gMinus gPlus)
    {v w : SpatialVec N → ℝ}
    (hv_usc : UpperSemicontinuousOn v (closure Ω))
    (hw_lsc : LowerSemicontinuousOn w (closure Ω))
    (hv_sub : IsLimitInteriorViscositySubsolution Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus
      lMinus v)
    (hw_sup : IsLimitInteriorViscositySupersolution Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus
      lMinus w)
    (hb_le : ∀ x ∈ frontier Ω, v x ≤ w x) :
    ∀ x ∈ closure Ω, v x ≤ w x := by
  obtain ⟨C_tilde, hCt_pos, ω_tilde, hlim_reg⟩ :=
    exists_isLimitBellmanIsaacsRegular hbdd hreg hbdy hh
  obtain ⟨_, hmod, _, hbddL, _⟩ := isLimitBellmanIsaacsRegular_iff.mp hlim_reg
  obtain ⟨_, hmod_nn, _, hmod_lim⟩ := isUniformModulus_iff.mp hmod
  have hγ₀_cont : ContinuousOn γ₀ (closure Ω) :=
    (isBoundaryRegularity_iff.mp hbdy).2.2.2.2.2.2.1.continuousOn
  obtain ⟨ψ, hψ_cd, hψ_nonpos, hψ_neg⟩ := limitPerturbation_exists hbdd hreg hγ₀_cont hglob
    ⟨C_tilde, hCt_pos.le, fun x hx lam mu ↦ (hbddL x hx lam mu).1⟩
    ⟨C_tilde, hCt_pos.le, fun x hx lam mu ↦ (hbddL x hx lam mu).2.1⟩
  have hψ_cont : ContinuousOn ψ (closure Ω) := hψ_cd.continuousOn
  suffices hdelta : ∀ δ : ℝ, 0 < δ → ∀ x ∈ closure Ω, v x + δ * ψ x ≤ w x - δ * ψ x by
    intro x hx
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hL : Tendsto (fun n : ℕ ↦ v x + ((n : ℝ) + 1)⁻¹ * ψ x) atTop (𝓝 (v x)) := by
      simpa using tendsto_const_nhds.add (hlim.mul_const (ψ x))
    have hR : Tendsto (fun n : ℕ ↦ w x - ((n : ℝ) + 1)⁻¹ * ψ x) atTop (𝓝 (w x)) := by
      simpa using tendsto_const_nhds.sub (hlim.mul_const (ψ x))
    exact le_of_tendsto_of_tendsto hL hR
      (.of_forall fun n ↦ hdelta ((n : ℝ) + 1)⁻¹ (by positivity) x hx)
  intro δ hδ
  let v_δ : SpatialVec N → ℝ := fun x ↦ v x + δ * ψ x
  let w_δ : SpatialVec N → ℝ := fun x ↦ w x - δ * ψ x
  change ∀ x ∈ closure Ω, v_δ x ≤ w_δ x
  by_contra! hnot
  obtain ⟨z₀, hz₀_cl, hgap⟩ := hnot
  have hvδ_usc : UpperSemicontinuousOn v_δ (closure Ω) :=
    hv_usc.add (continuousOn_const.mul hψ_cont).upperSemicontinuousOn
  have hwδ_lsc : LowerSemicontinuousOn w_δ (closure Ω) := by
    refine upperSemicontinuousOn_neg_iff.mp ?_
    convert (upperSemicontinuousOn_neg_iff.mpr hw_lsc).add
      ((continuousOn_const (c := δ)).mul hψ_cont).upperSemicontinuousOn using 1
    ext x; dsimp [w_δ]; ring
  have hvδ_sub := isLimitInteriorViscositySubsolution_add_perturbation hlim_reg hc_nonneg hv_sub
    hψ_cd hψ_nonpos hψ_neg hδ
  have hwδ_sup := isLimitInteriorViscositySupersolution_sub_perturbation hlim_reg hc_nonneg hw_sup
    hψ_cd hψ_nonpos hψ_neg hδ
  have hbδ_le : ∀ x ∈ frontier Ω, v_δ x ≤ w_δ x := fun x hx ↦ by
    have h1 := hb_le x hx
    have h2 := mul_nonpos_of_nonneg_of_nonpos hδ.le (hψ_nonpos x (frontier_subset_closure hx))
    dsimp [v_δ, w_δ]; linarith
  obtain ⟨ε, x_seq, y_seq, φ_sub, M_r, hε_pos, hx_mem, hy_mem, hpts_max, hdiff_sub_lim,
      hpen_sub_lim, hxy_int, hv_le_w_pts, hM_r⟩ :=
    doubling_tendsto_interior_point hΩ hbdd hvδ_usc hwδ_lsc hz₀_cl hgap hbδ_le
  have homega_lim : Tendsto (fun j ↦ ω_tilde ‖x_seq (φ_sub j) - y_seq (φ_sub j)‖) atTop (𝓝 0) :=
    hmod_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiff_sub_lim
      (.of_forall fun _ ↦ norm_nonneg _))
  have hcontr_lim : ∀ᶠ j in atTop,
      2 * δ ≤ (6 * C_tilde ^ 2 + 2 * C_tilde) *
          (‖x_seq (φ_sub j) - y_seq (φ_sub j)‖ ^ 2 / (2 * ε (φ_sub j))) +
        (M_r + 1) * ω_tilde ‖x_seq (φ_sub j) - y_seq (φ_sub j)‖ := by
    filter_upwards [hxy_int] with j ⟨hxj, hyj⟩
    have hloc : IsLocalMaxOn
        (fun q : SpatialVec N × SpatialVec N ↦
          v_δ q.1 - w_δ q.2 - ‖q.1 - q.2‖ ^ 2 / (2 * ε (φ_sub j)))
        (Ω ×ˢ Ω) (x_seq (φ_sub j), y_seq (φ_sub j)) := by
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
      exact .of_forall fun q hqΩ ↦ hpts_max (φ_sub j) ⟨subset_closure hqΩ.1, subset_closure hqΩ.2⟩
    obtain ⟨X, Y, hX, hY, hquad⟩ := TauCeti.PDE.crandall_ishii_quadratic_of_isLocalMaxOn_usc_lsc
      hΩ (hvδ_usc.mono subset_closure) (hwδ_lsc.mono subset_closure)
      (hε_pos (φ_sub j)) hxj hyj hloc
    set p_j : SpatialVec N := (1 / ε (φ_sub j)) • (x_seq (φ_sub j) - y_seq (φ_sub j))
    have hG_sub : limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
        (x_seq (φ_sub j)) (v_δ (x_seq (φ_sub j))) p_j X ≤ -δ :=
      limitBellmanIsaacsOp_le_of_mem_closedUpperSemijet hlim_reg hvδ_sub hxj hX
    have hG_sup : δ ≤ limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
        (y_seq (φ_sub j)) (w_δ (y_seq (φ_sub j))) p_j Y :=
      le_limitBellmanIsaacsOp_of_mem_closedLowerSemijet hlim_reg hwδ_sup hyj hY
    have hG_mono_r : limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
        (y_seq (φ_sub j)) (w_δ (y_seq (φ_sub j))) p_j Y ≤
      limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
        (y_seq (φ_sub j)) (v_δ (x_seq (φ_sub j))) p_j Y :=
      limitBellmanIsaacsOp_mono_r (hbddL (y_seq (φ_sub j)) (hy_mem (φ_sub j)))
        (fun lam mu ↦ isCoeffNonneg_limitCoeffC hc_nonneg (y_seq (φ_sub j)) (hy_mem (φ_sub j))
          lam mu) (hv_le_w_pts j) p_j Y
    have hG_ishii := limitBellmanIsaacsOp_sub_of_ishii_quad hlim_reg
      (hx_mem (φ_sub j)) (hy_mem (φ_sub j)) (r := v_δ (x_seq (φ_sub j))) (hε_pos (φ_sub j))
      fun v' w' ↦ (hquad v' w').2
    dsimp only at hG_ishii
    have hpen_eq : ‖x_seq (φ_sub j) - y_seq (φ_sub j)‖ ^ 2 / ε (φ_sub j) =
        2 * (‖x_seq (φ_sub j) - y_seq (φ_sub j)‖ ^ 2 / (2 * ε (φ_sub j))) := by ring
    have hω_mul : (|v_δ (x_seq (φ_sub j))| + 1) * ω_tilde ‖x_seq (φ_sub j) - y_seq (φ_sub j)‖ ≤
        (M_r + 1) * ω_tilde ‖x_seq (φ_sub j) - y_seq (φ_sub j)‖ :=
      mul_le_mul_of_nonneg_right (by linarith [hM_r j]) (hmod_nn _ (norm_nonneg _))
    change _ ≤ _ at hG_ishii
    rw [hpen_eq] at hG_ishii
    linarith only [hG_sub, hG_sup, hG_mono_r, hG_ishii, hω_mul]
  have hlim_rhs : Tendsto (fun j ↦ (6 * C_tilde ^ 2 + 2 * C_tilde) *
        (‖x_seq (φ_sub j) - y_seq (φ_sub j)‖ ^ 2 / (2 * ε (φ_sub j))) +
      (M_r + 1) * ω_tilde ‖x_seq (φ_sub j) - y_seq (φ_sub j)‖) atTop (𝓝 0) := by
    simpa using (hpen_sub_lim.const_mul (6 * C_tilde ^ 2 + 2 * C_tilde)).add
      (homega_lim.const_mul (M_r + 1))
  have h2δ_le_0 : 2 * δ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs hcontr_lim
  linarith

/-- **Weak-sense comparison principle for `(D_0)`** (combining `Lemma pointwise` and
`Lemma comparison`): if `u` is a weak viscosity subsolution and `w` is a weak viscosity
supersolution of `(D_0)` under the standing hypotheses, then `u^* ≤ w_*` on `closure Ω`. -/
theorem limit_weak_comparison {N k : ℕ} {L M : Type*} [Nonempty L] [Nonempty M]
    {hN : 0 < N} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    (hc_nonneg : IsCoeffNonneg Ω c) (hext : IsExteriorSphereDomain hN Ω)
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus)
    (hglob : IsGlobalElliptic Ω σ γ₀) (hbell : IsBoundaryElliptic hN Ω σ γ₀)
    {gMinus gPlus : SpatialVec N → ℝ} (hh : IsHeightRegularity Ω gMinus gPlus)
    {u w : SpatialVec N → ℝ}
    (hu_sub : IsLimitWeakViscositySubsolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
      lMinus u)
    (hw_sup : IsLimitWeakViscositySupersolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
      lMinus w) :
    ∀ x ∈ closure Ω, uscEnvelope (closure Ω) u x ≤ lscEnvelope (closure Ω) w x := by
  have hC1 := (isExteriorSphereDomain_iff.mp hext).1
  obtain ⟨hu_bel, hu_abv, hu_int, hu_bdy⟩ := isLimitClassicalViscositySubsolution_iff.mp
    (isLimitWeakViscositySubsolution_implies_classical hreg hc_nonneg hext hbdy hbell hh hu_sub)
  obtain ⟨hw_bel, hw_abv, hw_int, hw_bdy⟩ := isLimitClassicalViscositySupersolution_iff.mp
    (isLimitWeakViscositySupersolution_implies_classical hreg hc_nonneg hext hbdy hbell hh hw_sup)
  exact limit_comparison hC1.isOpen hC1.isBounded hreg hc_nonneg hbdy hglob hh
    (upperSemicontinuousOn_uscEnvelope (isLocallyBoundedOn_of_bddBelow_of_bddAbove hu_bel hu_abv))
    (lowerSemicontinuousOn_lscEnvelope (isLocallyBoundedOn_of_bddBelow_of_bddAbove hw_bel hw_abv))
    hu_int hw_int fun x hx ↦ (hu_bdy x hx).trans (hw_bdy x hx)

end ComparisonPrinciple

end Papers.arxiv_2604_05578
