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

public import Papers.arxiv_2604_05578.GraphThinDomains

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Step 1 Exponential-Quadratic Barriers and Quantitative Bounds

Formalizes the explicit exponential-quadratic barrier functions `\overline{\psi_\varepsilon}` and
`\underline{\psi_\varepsilon}` of Section 6, Step 1 (`\label{eq9}`, `\label{psi_x}`,
`\label{psi_y}`, `\label{O^+}`, `\label{strict-top}`, `\label{alpah-zero}`) of
`arXiv:2604.05578`, their `C^2` regularity, exact first and second derivatives, and the
quantitative oblique boundary and Bellman–Isaacs operator inequalities for
`\overline{\psi_\varepsilon}` on general graph-bounded thin domains.

## Main declarations

* `Papers.«arxiv-2604.05578».step1Chi`, `Papers.«arxiv-2604.05578».step1Rho`,
  `Papers.«arxiv-2604.05578».step1UpperBarrier`,
  `Papers.«arxiv-2604.05578».step1LowerBarrier`: explicit exponential-quadratic barrier functions
  and symmetry `\underline{\psi_\varepsilon}(\beta_0) = -\overline{\psi_\varepsilon}(-\beta_0)`.
* `Papers.«arxiv-2604.05578».isContDiffOnClosure_step1UpperBarrier`,
  `Papers.«arxiv-2604.05578».isContDiffOnClosure_step1LowerBarrier`: `C^2` regularity of the Step 1
  barriers on `K × ℝ`.
* `Papers.«arxiv-2604.05578».step1UpperBarrier_valid`: quantitative boundary and interior PDE
  strict inequalities for `step1UpperBarrier` under explicit parameter inequalities.

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`:
* Section 6, Step 1 (`\label{eq9}`, `\label{psi_x}`, `\label{psi_y}`, `\label{O^+}`,
  `\label{strict-top}`, `\label{alpah-zero}`): barrier definitions, gradient/Hessian formulas, and
  boundary/PDE estimates.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Section 1: Explicit Step 1 Barriers, Symmetry, Regularity, and Derivatives -/

section BarrierDefinitionsAndCalculus

/-- Exponential weight `χ(x) = exp(α s₁(x))` used in Step 1 barriers. -/
def step1Chi {N : ℕ} (s₁ : SpatialVec N → ℝ) (α : ℝ) (x : SpatialVec N) : ℝ :=
  Real.exp (α * s₁ x)

/-- Spatial baseline `ρ(x) = C_D + C_α - χ(x)` used in Step 1 barriers. -/
def step1Rho {N : ℕ} (s₁ : SpatialVec N → ℝ) (α C_D C_α : ℝ) (x : SpatialVec N) : ℝ :=
  C_D + C_α - step1Chi s₁ α x

/-- Explicit Step 1 strict supersolution candidate `\overline{\psi_\varepsilon}(x, y)`. -/
def step1UpperBarrier {N : ℕ} (s₁ β₀ h : SpatialVec N → ℝ)
    (α Λ C_D C_α ε : ℝ) (z : ThinVec N) : ℝ :=
  step1Rho s₁ α C_D C_α z.fst + β₀ z.fst * z.snd +
    α * Λ * step1Chi s₁ α z.fst * (z.snd - ε * h z.fst) ^ 2

/-- Explicit Step 1 strict subsolution candidate `\underline{\psi_\varepsilon}(x, y)`. -/
def step1LowerBarrier {N : ℕ} (s₁ β₀ h : SpatialVec N → ℝ)
    (α Λ C_D C_α ε : ℝ) (z : ThinVec N) : ℝ :=
  -(step1Rho s₁ α C_D C_α z.fst) + β₀ z.fst * z.snd -
    α * Λ * step1Chi s₁ α z.fst * (z.snd - ε * h z.fst) ^ 2

/-- Unfolding equality for `step1Chi`. -/
theorem step1Chi_def {N : ℕ} (s₁ : SpatialVec N → ℝ) (α : ℝ) (x : SpatialVec N) :
    step1Chi s₁ α x = Real.exp (α * s₁ x) := by rw [step1Chi]

/-- Unfolding equality for `step1Rho`. -/
theorem step1Rho_def {N : ℕ} (s₁ : SpatialVec N → ℝ) (α C_D C_α : ℝ) (x : SpatialVec N) :
    step1Rho s₁ α C_D C_α x = C_D + C_α - step1Chi s₁ α x := by rw [step1Rho]

/-- Unfolding equality for `step1UpperBarrier`. -/
theorem step1UpperBarrier_def {N : ℕ} (s₁ β₀ h : SpatialVec N → ℝ)
    (α Λ C_D C_α ε : ℝ) (z : ThinVec N) :
    step1UpperBarrier s₁ β₀ h α Λ C_D C_α ε z =
      step1Rho s₁ α C_D C_α z.fst + β₀ z.fst * z.snd +
        α * Λ * step1Chi s₁ α z.fst * (z.snd - ε * h z.fst) ^ 2 := by
  rw [step1UpperBarrier]

/-- Unfolding equality for `step1LowerBarrier`. -/
theorem step1LowerBarrier_def {N : ℕ} (s₁ β₀ h : SpatialVec N → ℝ)
    (α Λ C_D C_α ε : ℝ) (z : ThinVec N) :
    step1LowerBarrier s₁ β₀ h α Λ C_D C_α ε z =
      -(step1Rho s₁ α C_D C_α z.fst) + β₀ z.fst * z.snd -
        α * Λ * step1Chi s₁ α z.fst * (z.snd - ε * h z.fst) ^ 2 := by
  rw [step1LowerBarrier]

@[simp, grind =]
theorem step1Chi_apply {N : ℕ} (s₁ : SpatialVec N → ℝ) (α : ℝ) (x : SpatialVec N) :
    step1Chi s₁ α x = Real.exp (α * s₁ x) := by rw [step1Chi]

@[simp, grind =]
theorem step1Rho_apply {N : ℕ} (s₁ : SpatialVec N → ℝ) (α C_D C_α : ℝ) (x : SpatialVec N) :
    step1Rho s₁ α C_D C_α x = C_D + C_α - step1Chi s₁ α x := by rw [step1Rho]

@[simp, grind =]
theorem step1UpperBarrier_apply {N : ℕ} (s₁ β₀ h : SpatialVec N → ℝ)
    (α Λ C_D C_α ε : ℝ) (z : ThinVec N) :
    step1UpperBarrier s₁ β₀ h α Λ C_D C_α ε z =
      step1Rho s₁ α C_D C_α z.fst + β₀ z.fst * z.snd +
        α * Λ * step1Chi s₁ α z.fst * (z.snd - ε * h z.fst) ^ 2 := by
  rw [step1UpperBarrier]

@[simp, grind =]
theorem step1LowerBarrier_apply {N : ℕ} (s₁ β₀ h : SpatialVec N → ℝ)
    (α Λ C_D C_α ε : ℝ) (z : ThinVec N) :
    step1LowerBarrier s₁ β₀ h α Λ C_D C_α ε z =
      -(step1Rho s₁ α C_D C_α z.fst) + β₀ z.fst * z.snd -
        α * Λ * step1Chi s₁ α z.fst * (z.snd - ε * h z.fst) ^ 2 := by
  rw [step1LowerBarrier]

/-- Symmetry relation
`\underline{\psi_\varepsilon}(\beta_0) = -\overline{\psi_\varepsilon}(-\beta_0)`. -/
theorem step1LowerBarrier_eq_neg_upperBarrier {N : ℕ} (s₁ β₀ h : SpatialVec N → ℝ)
    (α Λ C_D C_α ε : ℝ) (z : ThinVec N) :
    step1LowerBarrier s₁ β₀ h α Λ C_D C_α ε z =
      -(step1UpperBarrier s₁ (-β₀) h α Λ C_D C_α ε z) := by
  simp only [step1LowerBarrier_apply, step1UpperBarrier_apply, Pi.neg_apply]; ring

/-- `C^2` regularity of `step1UpperBarrier` on any subset of `K × ℝ`. -/
theorem isContDiffOnClosure_step1UpperBarrier {N : ℕ} {K : Set (SpatialVec N)}
    {s₁ β₀ h : SpatialVec N → ℝ} (hs₁ : IsContDiffOnClosure 2 s₁ K)
    (hβ₀ : IsContDiffOnClosure 2 β₀ K) (hh : IsContDiffOnClosure 2 h K)
    (α Λ C_D C_α ε : ℝ) {S : Set (ThinVec N)} (hSK : ∀ z ∈ S, z.fst ∈ K) :
    IsContDiffOnClosure 2 (step1UpperBarrier s₁ β₀ h α Λ C_D C_α ε) S := by
  obtain ⟨U₁, hU₁, hKU₁, hs₁U⟩ := isContDiffOnClosure_iff.mp hs₁
  obtain ⟨U₂, hU₂, hKU₂, hβ₀U⟩ := isContDiffOnClosure_iff.mp hβ₀
  obtain ⟨U₃, hU₃, hKU₃, hhU⟩ := isContDiffOnClosure_iff.mp hh
  let U : Set (SpatialVec N) := U₁ ∩ (U₂ ∩ U₃)
  let V : Set (ThinVec N) := (WithLp.fstL 2 ℝ (SpatialVec N) ℝ) ⁻¹' U
  refine isContDiffOnClosure_iff.mpr ⟨V,
    (hU₁.inter (hU₂.inter hU₃)).preimage (WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous,
    fun z hz ↦ ⟨hKU₁ (hSK z hz), hKU₂ (hSK z hz), hKU₃ (hSK z hz)⟩, ?_⟩
  have hfst : ContDiffOn ℝ 2 (fun z : ThinVec N ↦ z.fst) V :=
    (WithLp.fstL 2 ℝ (SpatialVec N) ℝ).contDiff.contDiffOn
  have hsnd : ContDiffOn ℝ 2 (fun z : ThinVec N ↦ z.snd) V :=
    (WithLp.sndL 2 ℝ (SpatialVec N) ℝ).contDiff.contDiffOn
  have hs₁V : ContDiffOn ℝ 2 (fun z : ThinVec N ↦ s₁ z.fst) V :=
    (hs₁U.mono inter_subset_left).comp hfst (fun _ (hz : _ ∈ V) ↦ hz)
  have hβ₀V : ContDiffOn ℝ 2 (fun z : ThinVec N ↦ β₀ z.fst) V :=
    (hβ₀U.mono (inter_subset_right.trans inter_subset_left)).comp hfst (fun _ (hz : _ ∈ V) ↦ hz)
  have hhV : ContDiffOn ℝ 2 (fun z : ThinVec N ↦ h z.fst) V :=
    (hhU.mono (inter_subset_right.trans inter_subset_right)).comp hfst (fun _ (hz : _ ∈ V) ↦ hz)
  have hchiV : ContDiffOn ℝ 2 (fun z : ThinVec N ↦ step1Chi s₁ α z.fst) V :=
    Real.contDiff_exp.comp_contDiffOn (hs₁V.const_smul α)
  have hrhoV : ContDiffOn ℝ 2 (fun z : ThinVec N ↦ step1Rho s₁ α C_D C_α z.fst) V :=
    (contDiffOn_const.add contDiffOn_const).sub hchiV
  have hquadV : ContDiffOn ℝ 2 (fun z : ThinVec N ↦ (z.snd - ε * h z.fst) ^ 2) V :=
    (hsnd.sub (hhV.const_smul ε)).pow 2
  have hbar : step1UpperBarrier s₁ β₀ h α Λ C_D C_α ε = fun z : ThinVec N ↦
      step1Rho s₁ α C_D C_α z.fst + β₀ z.fst * z.snd +
        (α * Λ) * (step1Chi s₁ α z.fst * (z.snd - ε * h z.fst) ^ 2) := by
    ext z; simp only [step1UpperBarrier_apply]; ring
  rw [hbar]
  exact (hrhoV.add (hβ₀V.mul hsnd)).add ((hchiV.mul hquadV).const_smul (α * Λ))

/-- `C^2` regularity of `step1LowerBarrier` on any subset of `K × ℝ`. -/
theorem isContDiffOnClosure_step1LowerBarrier {N : ℕ} {K : Set (SpatialVec N)}
    {s₁ β₀ h : SpatialVec N → ℝ} (hs₁ : IsContDiffOnClosure 2 s₁ K)
    (hβ₀ : IsContDiffOnClosure 2 β₀ K) (hh : IsContDiffOnClosure 2 h K)
    (α Λ C_D C_α ε : ℝ) {S : Set (ThinVec N)} (hSK : ∀ z ∈ S, z.fst ∈ K) :
    IsContDiffOnClosure 2 (step1LowerBarrier s₁ β₀ h α Λ C_D C_α ε) S := by
  have hnegβ₀ : IsContDiffOnClosure 2 (-β₀) K := by
    obtain ⟨U, hU, hKU, hcd⟩ := isContDiffOnClosure_iff.mp hβ₀
    exact isContDiffOnClosure_iff.mpr ⟨U, hU, hKU, hcd.neg⟩
  obtain ⟨V, hV, hSV, hcd⟩ := isContDiffOnClosure_iff.mp
    (isContDiffOnClosure_step1UpperBarrier hs₁ hnegβ₀ hh α Λ C_D C_α ε hSK)
  have heq : step1LowerBarrier s₁ β₀ h α Λ C_D C_α ε =
      -(step1UpperBarrier s₁ (-β₀) h α Λ C_D C_α ε) :=
    funext (step1LowerBarrier_eq_neg_upperBarrier s₁ β₀ h α Λ C_D C_α ε)
  rw [heq]; exact isContDiffOnClosure_iff.mpr ⟨V, hV, hSV, hcd.neg⟩

private def step1UpperGrad {N : ℕ} (s₁ β₀ h : SpatialVec N → ℝ)
    (α Λ ε : ℝ) (z : ThinVec N) : ThinVec N :=
  let x := z.fst
  let y := z.snd
  let χ := step1Chi s₁ α x
  let w := y - ε * h x
  rowVecToThin
    (-(α * χ) • ∇ s₁ x + y • ∇ β₀ x +
      (α ^ 2 * Λ * χ * w ^ 2) • ∇ s₁ x -
      (2 * ε * α * Λ * χ * w) • ∇ h x)
    (β₀ x + 2 * α * Λ * χ * w)

private lemma hasFDerivAt_fst_comp {N : ℕ} {φ : SpatialVec N → ℝ} {g : SpatialVec N}
    {z : ThinVec N} (hφ : HasGradientAt φ g z.fst) :
    HasFDerivAt (fun w : ThinVec N ↦ φ w.fst)
      ((InnerProductSpace.toDual ℝ (SpatialVec N) g).comp (WithLp.fstL 2 ℝ (SpatialVec N) ℝ)) z :=
  (hasGradientAt_iff_hasFDerivAt.mp hφ).comp z (WithLp.fstL 2 ℝ (SpatialVec N) ℝ).hasFDerivAt

private lemma gradient_step1UpperBarrier {N : ℕ} {s₁ β₀ h : SpatialVec N → ℝ} {z : ThinVec N}
    (hs₁ : ContDiffAt ℝ 2 s₁ z.fst) (hβ₀ : ContDiffAt ℝ 2 β₀ z.fst)
    (hh : ContDiffAt ℝ 2 h z.fst) (α Λ C_D C_α ε : ℝ) :
    ∇ (step1UpperBarrier s₁ β₀ h α Λ C_D C_α ε) z = step1UpperGrad s₁ β₀ h α Λ ε z := by
  let Lfst : ThinVec N →L[ℝ] SpatialVec N := WithLp.fstL 2 ℝ (SpatialVec N) ℝ
  let Lsnd : ThinVec N →L[ℝ] ℝ := WithLp.sndL 2 ℝ (SpatialVec N) ℝ
  have hs₁_d := hasFDerivAt_fst_comp (hs₁.differentiableAt (by norm_num)).hasGradientAt
  have hβ₀_d := hasFDerivAt_fst_comp (hβ₀.differentiableAt (by norm_num)).hasGradientAt
  have hh_d := hasFDerivAt_fst_comp (hh.differentiableAt (by norm_num)).hasGradientAt
  have hchi_d : HasFDerivAt (fun w : ThinVec N ↦ step1Chi s₁ α w.fst)
      ((Real.exp (α * s₁ z.fst)) • (α • ((InnerProductSpace.toDual ℝ (SpatialVec N)
        (∇ s₁ z.fst)).comp Lfst))) z := by
    simpa only [Function.comp_def, step1Chi_apply] using
      (Real.hasDerivAt_exp (α * s₁ z.fst)).comp_hasFDerivAt z (hs₁_d.const_mul α)
  have hrho_d : HasFDerivAt (fun w : ThinVec N ↦ step1Rho s₁ α C_D C_α w.fst)
      (0 - (Real.exp (α * s₁ z.fst)) • (α • ((InnerProductSpace.toDual ℝ (SpatialVec N)
        (∇ s₁ z.fst)).comp Lfst))) z := by
    convert (hasFDerivAt_const (C_D + C_α) z).sub hchi_d using 1
    ext w; simp [step1Rho_apply]
  have hw_d := Lsnd.hasFDerivAt.sub (hh_d.const_mul ε)
  have htot := (hrho_d.add (hβ₀_d.mul Lsnd.hasFDerivAt)).add
    ((hchi_d.mul (hw_d.pow 2)).const_mul (α * Λ))
  have htot_eq :
      ((fun w : ThinVec N ↦ step1Rho s₁ α C_D C_α w.fst) +
        (fun w : ThinVec N ↦ β₀ w.fst) * ⇑Lsnd + fun y : ThinVec N ↦
        α * Λ * ((fun w : ThinVec N ↦ step1Chi s₁ α w.fst) *
          fun x : ThinVec N ↦ (⇑Lsnd - fun u : ThinVec N ↦ ε * h u.fst) x ^ 2) y) =
      step1UpperBarrier s₁ β₀ h α Λ C_D C_α ε := by
    ext w; simp [step1UpperBarrier_apply, Lsnd]; ring
  rw [← htot_eq, htot.hasGradientAt.gradient]
  have hfst_dual : ∀ (L : ThinVec N →L[ℝ] ℝ) (i : Fin N),
      (WithLp.fst ((InnerProductSpace.toDual ℝ (ThinVec N)).symm L)).ofLp i =
        L (rowVecToThin (EuclideanSpace.single i 1) 0) := by
    intro L i
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (x := rowVecToThin (EuclideanSpace.single i 1) 0) (y := L)
    rw [WithLp.prod_inner_apply] at h
    simpa [rowVecToThin_apply, EuclideanSpace.inner_single_right] using h
  have hfderiv_single : ∀ (φ : SpatialVec N → ℝ) (x : SpatialVec N) (i : Fin N),
      fderiv ℝ φ x (EuclideanSpace.single i 1) = (∇ φ x).ofLp i := by
    intro φ x i
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := EuclideanSpace.single i 1),
      EuclideanSpace.inner_single_right]
    simp [gradient]
  have hsnd_dual : ∀ L : ThinVec N →L[ℝ] ℝ,
      WithLp.snd ((InnerProductSpace.toDual ℝ (ThinVec N)).symm L) = L (rowVecToThin 0 1) := by
    intro L
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := rowVecToThin 0 1) (y := L)
    rw [WithLp.prod_inner_apply] at h
    simpa [rowVecToThin_apply] using h
  apply WithLp.ofLp_injective 2; ext1
  · apply WithLp.ofLp_injective 2; ext i
    simp [step1UpperGrad, rowVecToThin_apply, Lfst, Lsnd, step1Chi_apply, hfst_dual,
      hfderiv_single, pow_one, nsmul_eq_mul, smul_eq_mul]; ring
  · simp [step1UpperGrad, rowVecToThin_apply, Lfst, Lsnd, step1Chi_apply, hsnd_dual,
      pow_one, nsmul_eq_mul, smul_eq_mul]; ring

private noncomputable def rowVecToThinCLM (N : ℕ) :
    (SpatialVec N × ℝ) →L[ℝ] ThinVec N :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialVec N) ℝ).symm.toContinuousLinearMap

private lemma inner_hessianOperator_step1UpperBarrier {N : ℕ} {U : Set (SpatialVec N)}
    (hU : IsOpen U) {s₁ β₀ h : SpatialVec N → ℝ}
    (hs₁U : ContDiffOn ℝ 2 s₁ U) (hβ₀U : ContDiffOn ℝ 2 β₀ U) (hhU : ContDiffOn ℝ 2 h U)
    {z : ThinVec N} (hzU : z.fst ∈ U) (α Λ C_D C_α ε : ℝ) (v : ThinVec N) :
    let x := z.fst
    let y := z.snd
    let χ := step1Chi s₁ α x
    let w := y - ε * h x
    let vx := v.fst
    let vy := v.snd
    let dw := vy - ε * ⟪∇ h x, vx⟫_ℝ
    ⟪TauCeti.hessianOperator (step1UpperBarrier s₁ β₀ h α Λ C_D C_α ε) z v, v⟫_ℝ =
      -α ^ 2 * χ * ⟪∇ s₁ x, vx⟫_ℝ ^ 2 -
      α * χ * ⟪TauCeti.hessianOperator s₁ x vx, vx⟫_ℝ +
      y * ⟪TauCeti.hessianOperator β₀ x vx, vx⟫_ℝ +
      2 * ⟪∇ β₀ x, vx⟫_ℝ * vy +
      α ^ 3 * Λ * χ * w ^ 2 * ⟪∇ s₁ x, vx⟫_ℝ ^ 2 +
      α ^ 2 * Λ * χ * w ^ 2 * ⟪TauCeti.hessianOperator s₁ x vx, vx⟫_ℝ +
      4 * α ^ 2 * Λ * χ * w * ⟪∇ s₁ x, vx⟫_ℝ * dw -
      2 * ε * α * Λ * χ * w * ⟪TauCeti.hessianOperator h x vx, vx⟫_ℝ +
      2 * α * Λ * χ * dw ^ 2 := by
  let Lfst : ThinVec N →L[ℝ] SpatialVec N := WithLp.fstL 2 ℝ (SpatialVec N) ℝ
  let Lsnd : ThinVec N →L[ℝ] ℝ := WithLp.sndL 2 ℝ (SpatialVec N) ℝ
  have hev : ∇ (step1UpperBarrier s₁ β₀ h α Λ C_D C_α ε) =ᶠ[𝓝 z]
      step1UpperGrad s₁ β₀ h α Λ ε := by
    filter_upwards [Lfst.continuous.continuousAt (hU.mem_nhds hzU)] with w hw
    exact gradient_step1UpperBarrier (hs₁U.contDiffAt (hU.mem_nhds hw))
      (hβ₀U.contDiffAt (hU.mem_nhds hw)) (hhU.contDiffAt (hU.mem_nhds hw)) α Λ C_D C_α ε
  rw [← TauCeti.fderiv_gradient, hev.fderiv_eq]
  have hs₁_at := hs₁U.contDiffAt (hU.mem_nhds hzU)
  have hβ₀_at := hβ₀U.contDiffAt (hU.mem_nhds hzU)
  have hh_at := hhU.contDiffAt (hU.mem_nhds hzU)
  have hds₁ := hasFDerivAt_fst_comp (hs₁_at.differentiableAt (by norm_num)).hasGradientAt
  have dh_at := hasFDerivAt_fst_comp (hh_at.differentiableAt (by norm_num)).hasGradientAt
  have hβ₀_fd := hasFDerivAt_fst_comp (hβ₀_at.differentiableAt (by norm_num)).hasGradientAt
  have hgs₁ : HasFDerivAt (fun w : ThinVec N ↦ ∇ s₁ w.fst)
      ((TauCeti.hessianOperator s₁ z.fst).comp Lfst) z := by
    rw [← TauCeti.fderiv_gradient]
    exact (((hs₁_at.gradient_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt).comp z Lfst.hasFDerivAt
  have hgβ₀ : HasFDerivAt (fun w : ThinVec N ↦ ∇ β₀ w.fst)
      ((TauCeti.hessianOperator β₀ z.fst).comp Lfst) z := by
    rw [← TauCeti.fderiv_gradient]
    exact (((hβ₀_at.gradient_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt).comp z Lfst.hasFDerivAt
  have hgh : HasFDerivAt (fun w : ThinVec N ↦ ∇ h w.fst)
      ((TauCeti.hessianOperator h z.fst).comp Lfst) z := by
    rw [← TauCeti.fderiv_gradient]
    exact (((hh_at.gradient_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt).comp z Lfst.hasFDerivAt
  have hchi : HasFDerivAt (fun w : ThinVec N ↦ step1Chi s₁ α w.fst)
      ((Real.exp (α * s₁ z.fst)) • (α • ((InnerProductSpace.toDual ℝ (SpatialVec N)
        (∇ s₁ z.fst)).comp Lfst))) z := by
    simpa only [Function.comp_def, step1Chi_apply] using
      (Real.hasDerivAt_exp (α * s₁ z.fst)).comp_hasFDerivAt z (hds₁.const_mul α)
  have hw := Lsnd.hasFDerivAt.sub (dh_at.const_mul ε)
  have ht1 := (hchi.const_mul α).neg.smul hgs₁
  have ht2 := Lsnd.hasFDerivAt.smul hgβ₀
  have ht3 := ((hchi.const_mul (α ^ 2 * Λ)).mul (hw.pow 2)).smul hgs₁
  have ht4 := ((hchi.const_mul (2 * ε * α * Λ)).mul hw).smul hgh
  have hsnd_comp := hβ₀_fd.add ((hchi.const_mul (2 * α * Λ)).mul hw)
  have hG_raw := (rowVecToThinCLM N).hasFDerivAt.comp z
    ((((ht1.add ht2).add ht3).sub ht4).prodMk hsnd_comp)
  have hG_eq :
      (⇑(rowVecToThinCLM N) ∘ fun x : ThinVec N ↦
        ((((((-fun y : ThinVec N ↦ α * step1Chi s₁ α y.fst) •
                    fun w : ThinVec N ↦ ∇ s₁ w.fst) +
                  ⇑Lsnd • fun w : ThinVec N ↦ ∇ β₀ w.fst) +
                ((fun y : ThinVec N ↦ α ^ 2 * Λ * step1Chi s₁ α y.fst) *
                  fun u : ThinVec N ↦ (⇑Lsnd - fun v : ThinVec N ↦ ε * h v.fst) u ^ 2) •
                  fun w : ThinVec N ↦ ∇ s₁ w.fst) -
              ((fun y : ThinVec N ↦ 2 * ε * α * Λ * step1Chi s₁ α y.fst) *
                (⇑Lsnd - fun u : ThinVec N ↦ ε * h u.fst)) •
                fun w : ThinVec N ↦ ∇ h w.fst) x,
          ((fun w : ThinVec N ↦ β₀ w.fst) +
              (fun y : ThinVec N ↦ 2 * α * Λ * step1Chi s₁ α y.fst) *
                (⇑Lsnd - fun u : ThinVec N ↦ ε * h u.fst)) x)) =
      step1UpperGrad s₁ β₀ h α Λ ε := by
    ext w
    simp only [Function.comp_apply, rowVecToThinCLM, ContinuousLinearEquiv.coe_coe,
      WithLp.prodContinuousLinearEquiv_symm_apply, step1UpperGrad, rowVecToThin_apply,
      Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Lsnd]
    rfl
  have hG := hG_eq ▸ hG_raw
  rw [hG.fderiv, WithLp.prod_inner_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, rowVecToThinCLM,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
    add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    InnerProductSpace.toDual_apply_apply, RCLike.inner_apply, conj_trivial,
    WithLp.fstL_apply, WithLp.sndL_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply,
    nsmul_eq_mul, WithLp.fst, WithLp.snd, Lfst, Lsnd, inner_add_left, inner_sub_left,
    real_inner_smul_left, step1Chi_apply, Nat.reduceSub, pow_one]
  ring

end BarrierDefinitionsAndCalculus

/-! ### Section 2: Quantitative Barrier Estimates on Graph Thin Domains -/

section Step1BarrierEstimates

private lemma quad_trace_grad_sq_eq {N k : ℕ} (S : Matrix (Fin k) (Fin (N + 1)) ℝ)
    (g : SpatialVec N) :
    let v := (thinSplitEquiv N).symm (rowVecToThin g 0)
    ∑ i : Fin k, ⟪g, (thinSplitEquiv N (WithLp.toLp 2 (S i))).fst⟫_ℝ ^ 2 =
      ⟪Matrix.toEuclideanLin (Sᵀ * S) v, v⟫_ℝ := by
  intro v
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint S
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  have hcomp : Matrix.toEuclideanLin (Sᵀ * S) v =
      Matrix.toEuclideanLin Sᵀ (Matrix.toEuclideanLin S v) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hcomp, hadj, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ⟪g, (thinSplitEquiv N (WithLp.toLp 2 (S i))).fst⟫_ℝ =
      (Matrix.toEuclideanLin S v) i := by
    have h0 := thinSplitEquiv_symm_inner (rowVecToThin g 0) (thinSplitEquiv N (WithLp.toLp 2 (S i)))
    rw [LinearIsometryEquiv.symm_apply_apply, WithLp.prod_inner_apply] at h0
    simp only [rowVecToThin_apply, inner_zero_left, add_zero] at h0
    change ⟪g, ((thinSplitEquiv N) (WithLp.toLp 2 (S i))).ofLp.1⟫_ℝ = _
    rw [← h0]
    simp only [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [rowVecToThin_apply]
  rw [hinner, Real.norm_eq_abs, sq_abs]

private lemma fst_norm_le {N : ℕ} (v : ThinVec N) : ‖v.fst‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
  linarith [sq_nonneg |v.snd|]

private lemma snd_abs_le {N : ℕ} (v : ThinVec N) : |v.snd| ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
  linarith [sq_nonneg ‖v.fst‖]

private lemma abs_inner_hess_spatial_le {N : ℕ} (φ : SpatialVec N → ℝ) (x : SpatialVec N)
    (v : ThinVec N) {M : ℝ} (hM : 0 ≤ M) (hH : ‖TauCeti.hessianOperator φ x‖ ≤ M) :
    |⟪TauCeti.hessianOperator φ x v.fst, v.fst⟫_ℝ| ≤ M * ‖v‖ ^ 2 := by
  have hvx := fst_norm_le v
  calc |⟪TauCeti.hessianOperator φ x v.fst, v.fst⟫_ℝ|
      ≤ ‖TauCeti.hessianOperator φ x v.fst‖ * ‖v.fst‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖TauCeti.hessianOperator φ x‖ * ‖v.fst‖) * ‖v.fst‖ :=
        mul_le_mul_of_nonneg_right ((TauCeti.hessianOperator φ x).le_opNorm _) (norm_nonneg _)
    _ ≤ (M * ‖v‖) * ‖v‖ := by gcongr
    _ = M * ‖v‖ ^ 2 := by ring

private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_add_le (a + b + c) d; have h2 := abs_add_le (a + b) c; have h3 := abs_add_le a b
  linarith

private lemma norm_add3_sub_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 := norm_sub_le (a + b + c) d; have h2 := norm_add_le (a + b) c; have h3 := norm_add_le a b
  linarith

private lemma abs_inner_hessian_step1UpperBarrier_le {N : ℕ} {U : Set (SpatialVec N)}
    (hU : IsOpen U) {s₁ β₀ h : SpatialVec N → ℝ}
    (hs₁U : ContDiffOn ℝ 2 s₁ U) (hβ₀U : ContDiffOn ℝ 2 β₀ U) (hhU : ContDiffOn ℝ 2 h U)
    {z : ThinVec N} (hzU : z.fst ∈ U)
    {M_s1 M_b0 M_h C_y : ℝ} (hMs1 : 1 ≤ M_s1) (hMb0 : 1 ≤ M_b0) (hMh : 1 ≤ M_h) (hCy : 1 ≤ C_y)
    (hDs1 : ‖∇ s₁ z.fst‖ ≤ M_s1) (hHs1 : ‖TauCeti.hessianOperator s₁ z.fst‖ ≤ M_s1)
    (hDb0 : ‖∇ β₀ z.fst‖ ≤ M_b0) (hHb0 : ‖TauCeti.hessianOperator β₀ z.fst‖ ≤ M_b0)
    (hh_b : |h z.fst| ≤ M_h) (hDh : ‖∇ h z.fst‖ ≤ M_h)
    (hHh : ‖TauCeti.hessianOperator h z.fst‖ ≤ M_h)
    {α Λ C_D C_α ε : ℝ} (hα : 1 ≤ α) (hΛ : 1 ≤ Λ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hεαΛ : ε * α ^ 2 * Λ ≤ 1)
    (hχ_ge : 1 ≤ step1Chi s₁ α z.fst) (hy_b : |z.snd| ≤ C_y * ε) (hCyε : C_y * ε ≤ 1)
    (v : ThinVec N) :
    |⟪TauCeti.hessianOperator (step1UpperBarrier s₁ β₀ h α Λ C_D C_α ε) z v, v⟫_ℝ +
        α ^ 2 * step1Chi s₁ α z.fst * ⟪∇ s₁ z.fst, v.fst⟫_ℝ ^ 2| ≤
      (M_s1 + 3 * M_b0 + (C_y + M_h) ^ 2 * M_s1 ^ 2 + (C_y + M_h) ^ 2 * M_s1 +
        4 * (C_y + M_h) * M_s1 * (1 + M_h) + 2 * (C_y + M_h) * M_h +
        2 * Λ * (1 + M_h) ^ 2) * α * step1Chi s₁ α z.fst * ‖v‖ ^ 2 := by
  have hεα : ε * α ≤ 1 := by
    have h1 : 1 ≤ α * Λ := one_le_mul_of_one_le_of_one_le hα hΛ
    have h2 : ε * α ≤ ε * α ^ 2 * Λ := by
      calc ε * α = (ε * α) * 1 := (mul_one _).symm
        _ ≤ (ε * α) * (α * Λ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε * α ^ 2 * Λ := by ring
    exact h2.trans hεαΛ
  have hεΛ : ε * Λ ≤ 1 := by
    have h1 : 1 ≤ α ^ 2 := one_le_pow₀ hα
    have h2 : ε * Λ ≤ ε * α ^ 2 * Λ := by
      calc ε * Λ = (ε * Λ) * 1 := (mul_one _).symm
        _ ≤ (ε * Λ) * (α ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε * α ^ 2 * Λ := by ring
    exact h2.trans hεαΛ
  have hform := inner_hessianOperator_step1UpperBarrier hU hs₁U hβ₀U hhU hzU α Λ C_D C_α ε v
  dsimp only at hform
  generalize hχ_def : step1Chi s₁ α z.fst = χ at hχ_ge hform ⊢
  generalize hw_def : z.snd - ε * h z.fst = w at hform
  generalize hdw_def : v.snd - ε * ⟪∇ h z.fst, v.fst⟫_ℝ = dw at hform
  have hχ_pos : 0 < χ := lt_of_lt_of_le zero_lt_one hχ_ge
  have hαχ : 1 ≤ α * χ := one_le_mul_of_one_le_of_one_le hα hχ_ge
  have hvx_le := fst_norm_le v
  have hvy_le := snd_abs_le v
  have hw_le : |w| ≤ (C_y + M_h) * ε := by
    rw [← hw_def]; have h1 := abs_sub z.snd (ε * h z.fst); rw [abs_mul, abs_of_pos hε] at h1
    nlinarith [mul_le_mul_of_nonneg_left hh_b hε.le]
  have hdw_le : |dw| ≤ (1 + M_h) * ‖v‖ := by
    rw [← hdw_def]; have h1 := abs_sub v.snd (ε * ⟪∇ h z.fst, v.fst⟫_ℝ)
    rw [abs_mul, abs_of_pos hε] at h1
    have h2 : |⟪∇ h z.fst, v.fst⟫_ℝ| ≤ M_h * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hDh hvx_le (norm_nonneg _) (by positivity))
    nlinarith [mul_le_mul hε1 h2 (abs_nonneg _) zero_le_one]
  have hgs1_v : |⟪∇ s₁ z.fst, v.fst⟫_ℝ| ≤ M_s1 * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hDs1 hvx_le (norm_nonneg _) (by positivity))
  have hgb0_v : |⟪∇ β₀ z.fst, v.fst⟫_ℝ| ≤ M_b0 * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hDb0 hvx_le (norm_nonneg _) (by positivity))
  have hHs1_v := abs_inner_hess_spatial_le s₁ z.fst v (by positivity) hHs1
  have hHb0_v := abs_inner_hess_spatial_le β₀ z.fst v (by positivity) hHb0
  have hHh_v := abs_inner_hess_spatial_le h z.fst v (by positivity) hHh
  have hwsq : |w| ^ 2 ≤ ((C_y + M_h) * ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw_le 2
  have hc_w2 : α ^ 2 * Λ * |w| ^ 2 ≤ (C_y + M_h) ^ 2 * α := by
    calc α ^ 2 * Λ * |w| ^ 2 ≤ α ^ 2 * Λ * ((C_y + M_h) * ε) ^ 2 := by gcongr
      _ = (C_y + M_h) ^ 2 * (ε * α) * (ε * Λ) * α := by ring
      _ ≤ (C_y + M_h) ^ 2 * 1 * 1 * α := by gcongr
      _ = (C_y + M_h) ^ 2 * α := by ring
  have hc_w3 : α ^ 3 * Λ * |w| ^ 2 ≤ (C_y + M_h) ^ 2 * α := by
    calc α ^ 3 * Λ * |w| ^ 2 ≤ α ^ 3 * Λ * ((C_y + M_h) * ε) ^ 2 := by gcongr
      _ = (C_y + M_h) ^ 2 * α * (ε * α ^ 2 * Λ) * ε := by ring
      _ ≤ (C_y + M_h) ^ 2 * α * 1 * 1 := by gcongr
      _ = (C_y + M_h) ^ 2 * α := by ring
  have hb1 : |-(α * χ * ⟪TauCeti.hessianOperator s₁ z.fst v.fst, v.fst⟫_ℝ)| ≤
      M_s1 * α * χ * ‖v‖ ^ 2 := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < α), abs_of_pos hχ_pos]
    calc α * χ * |⟪TauCeti.hessianOperator s₁ z.fst v.fst, v.fst⟫_ℝ|
        ≤ α * χ * (M_s1 * ‖v‖ ^ 2) := by gcongr
      _ = M_s1 * α * χ * ‖v‖ ^ 2 := by ring
  have hb2 : |z.snd * ⟪TauCeti.hessianOperator β₀ z.fst v.fst, v.fst⟫_ℝ| ≤
      M_b0 * α * χ * ‖v‖ ^ 2 := by
    rw [abs_mul]
    calc |z.snd| * |⟪TauCeti.hessianOperator β₀ z.fst v.fst, v.fst⟫_ℝ|
        ≤ 1 * (M_b0 * ‖v‖ ^ 2) := mul_le_mul (hy_b.trans hCyε) hHb0_v (abs_nonneg _) zero_le_one
      _ ≤ (α * χ) * (M_b0 * ‖v‖ ^ 2) := by gcongr
      _ = M_b0 * α * χ * ‖v‖ ^ 2 := by ring
  have hb3 : |2 * ⟪∇ β₀ z.fst, v.fst⟫_ℝ * v.snd| ≤ 2 * M_b0 * α * χ * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    calc 2 * |⟪∇ β₀ z.fst, v.fst⟫_ℝ| * |v.snd| ≤ 2 * (M_b0 * ‖v‖) * ‖v‖ := by gcongr
      _ = 1 * (2 * M_b0 * ‖v‖ ^ 2) := by ring
      _ ≤ (α * χ) * (2 * M_b0 * ‖v‖ ^ 2) := by gcongr
      _ = 2 * M_b0 * α * χ * ‖v‖ ^ 2 := by ring
  have hb4 : |α ^ 3 * Λ * χ * w ^ 2 * ⟪∇ s₁ z.fst, v.fst⟫_ℝ ^ 2| ≤
      (C_y + M_h) ^ 2 * M_s1 ^ 2 * α * χ * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < α ^ 3),
      abs_of_pos (by positivity : 0 < Λ), abs_of_pos hχ_pos, abs_pow, abs_pow]
    have hgsq := pow_le_pow_left₀ (abs_nonneg _) hgs1_v 2
    calc α ^ 3 * Λ * χ * |w| ^ 2 * |⟪∇ s₁ z.fst, v.fst⟫_ℝ| ^ 2
        = (α ^ 3 * Λ * |w| ^ 2) * χ * |⟪∇ s₁ z.fst, v.fst⟫_ℝ| ^ 2 := by ring
      _ ≤ ((C_y + M_h) ^ 2 * α) * χ * (M_s1 * ‖v‖) ^ 2 := by gcongr
      _ = (C_y + M_h) ^ 2 * M_s1 ^ 2 * α * χ * ‖v‖ ^ 2 := by ring
  have hb5 : |α ^ 2 * Λ * χ * w ^ 2 * ⟪TauCeti.hessianOperator s₁ z.fst v.fst, v.fst⟫_ℝ| ≤
      (C_y + M_h) ^ 2 * M_s1 * α * χ * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < α ^ 2),
      abs_of_pos (by positivity : 0 < Λ), abs_of_pos hχ_pos, abs_pow]
    calc α ^ 2 * Λ * χ * |w| ^ 2 * |⟪TauCeti.hessianOperator s₁ z.fst v.fst, v.fst⟫_ℝ|
        = (α ^ 2 * Λ * |w| ^ 2) * χ * |⟪TauCeti.hessianOperator s₁ z.fst v.fst, v.fst⟫_ℝ| := by ring
      _ ≤ ((C_y + M_h) ^ 2 * α) * χ * (M_s1 * ‖v‖ ^ 2) := by gcongr
      _ = (C_y + M_h) ^ 2 * M_s1 * α * χ * ‖v‖ ^ 2 := by ring
  have hb6 : |4 * α ^ 2 * Λ * χ * w * ⟪∇ s₁ z.fst, v.fst⟫_ℝ * dw| ≤
      4 * (C_y + M_h) * M_s1 * (1 + M_h) * α * χ * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < (4 : ℝ)), abs_of_pos (by positivity : 0 < α ^ 2),
      abs_of_pos (by positivity : 0 < Λ), abs_of_pos hχ_pos]
    have hcoeff : 4 * α ^ 2 * Λ * ((C_y + M_h) * ε) ≤ 4 * (C_y + M_h) * α := by
      calc 4 * α ^ 2 * Λ * ((C_y + M_h) * ε) = 4 * (C_y + M_h) * (ε * α ^ 2 * Λ) * 1 := by ring
        _ ≤ 4 * (C_y + M_h) * 1 * α := by gcongr
        _ = 4 * (C_y + M_h) * α := by ring
    calc 4 * α ^ 2 * Λ * χ * |w| * |⟪∇ s₁ z.fst, v.fst⟫_ℝ| * |dw|
        = (4 * α ^ 2 * Λ * |w|) * χ * |⟪∇ s₁ z.fst, v.fst⟫_ℝ| * |dw| := by ring
      _ ≤ (4 * α ^ 2 * Λ * ((C_y + M_h) * ε)) * χ * (M_s1 * ‖v‖) * ((1 + M_h) * ‖v‖) := by gcongr
      _ ≤ (4 * (C_y + M_h) * α) * χ * (M_s1 * ‖v‖) * ((1 + M_h) * ‖v‖) := by gcongr
      _ = 4 * (C_y + M_h) * M_s1 * (1 + M_h) * α * χ * ‖v‖ ^ 2 := by ring
  have hb7 : |-(2 * ε * α * Λ * χ * w * ⟪TauCeti.hessianOperator h z.fst v.fst, v.fst⟫_ℝ)| ≤
      2 * (C_y + M_h) * M_h * α * χ * ‖v‖ ^ 2 := by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < (2 : ℝ)), abs_of_pos hε,
      abs_of_pos (by positivity : 0 < α), abs_of_pos (by positivity : 0 < Λ), abs_of_pos hχ_pos]
    have hcoeff : 2 * ε * α * Λ * ((C_y + M_h) * ε) ≤ 2 * (C_y + M_h) * α := by
      calc 2 * ε * α * Λ * ((C_y + M_h) * ε) = 2 * (C_y + M_h) * α * (ε * (ε * Λ)) := by ring
        _ ≤ 2 * (C_y + M_h) * α * (1 * 1) := by gcongr
        _ = 2 * (C_y + M_h) * α := by ring
    calc 2 * ε * α * Λ * χ * |w| * |⟪TauCeti.hessianOperator h z.fst v.fst, v.fst⟫_ℝ|
        = (2 * ε * α * Λ * |w|) * χ * |⟪TauCeti.hessianOperator h z.fst v.fst, v.fst⟫_ℝ| := by ring
      _ ≤ (2 * ε * α * Λ * ((C_y + M_h) * ε)) * χ * (M_h * ‖v‖ ^ 2) := by gcongr
      _ ≤ (2 * (C_y + M_h) * α) * χ * (M_h * ‖v‖ ^ 2) := by gcongr
      _ = 2 * (C_y + M_h) * M_h * α * χ * ‖v‖ ^ 2 := by ring
  have hb8 : |2 * α * Λ * χ * dw ^ 2| ≤ 2 * Λ * (1 + M_h) ^ 2 * α * χ * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * α),
      abs_of_pos (by positivity : 0 < Λ), abs_of_pos hχ_pos, abs_pow]
    have hdwsq := pow_le_pow_left₀ (abs_nonneg _) hdw_le 2
    calc 2 * α * Λ * χ * |dw| ^ 2 ≤ 2 * α * Λ * χ * ((1 + M_h) * ‖v‖) ^ 2 := by gcongr
      _ = 2 * Λ * (1 + M_h) ^ 2 * α * χ * ‖v‖ ^ 2 := by ring
  have hdiff_eq : ⟪TauCeti.hessianOperator (step1UpperBarrier s₁ β₀ h α Λ C_D C_α ε) z v, v⟫_ℝ +
      α ^ 2 * χ * ⟪∇ s₁ z.fst, v.fst⟫_ℝ ^ 2 =
      (-(α * χ * ⟪TauCeti.hessianOperator s₁ z.fst v.fst, v.fst⟫_ℝ) +
        z.snd * ⟪TauCeti.hessianOperator β₀ z.fst v.fst, v.fst⟫_ℝ +
        2 * ⟪∇ β₀ z.fst, v.fst⟫_ℝ * v.snd +
        α ^ 3 * Λ * χ * w ^ 2 * ⟪∇ s₁ z.fst, v.fst⟫_ℝ ^ 2) +
      (α ^ 2 * Λ * χ * w ^ 2 * ⟪TauCeti.hessianOperator s₁ z.fst v.fst, v.fst⟫_ℝ +
        4 * α ^ 2 * Λ * χ * w * ⟪∇ s₁ z.fst, v.fst⟫_ℝ * dw +
        -(2 * ε * α * Λ * χ * w * ⟪TauCeti.hessianOperator h z.fst v.fst, v.fst⟫_ℝ) +
        2 * α * Λ * χ * dw ^ 2) := by
    rw [hform]; ring
  rw [hdiff_eq]
  have hp1 := abs_add4_le (-(α * χ * ⟪TauCeti.hessianOperator s₁ z.fst v.fst, v.fst⟫_ℝ))
    (z.snd * ⟪TauCeti.hessianOperator β₀ z.fst v.fst, v.fst⟫_ℝ)
    (2 * ⟪∇ β₀ z.fst, v.fst⟫_ℝ * v.snd) (α ^ 3 * Λ * χ * w ^ 2 * ⟪∇ s₁ z.fst, v.fst⟫_ℝ ^ 2)
  have hp2 := abs_add4_le
    (α ^ 2 * Λ * χ * w ^ 2 * ⟪TauCeti.hessianOperator s₁ z.fst v.fst, v.fst⟫_ℝ)
    (4 * α ^ 2 * Λ * χ * w * ⟪∇ s₁ z.fst, v.fst⟫_ℝ * dw)
    (-(2 * ε * α * Λ * χ * w * ⟪TauCeti.hessianOperator h z.fst v.fst, v.fst⟫_ℝ))
    (2 * α * Λ * χ * dw ^ 2)
  have htot := abs_add_le
    (-(α * χ * ⟪TauCeti.hessianOperator s₁ z.fst v.fst, v.fst⟫_ℝ) +
      z.snd * ⟪TauCeti.hessianOperator β₀ z.fst v.fst, v.fst⟫_ℝ +
      2 * ⟪∇ β₀ z.fst, v.fst⟫_ℝ * v.snd + α ^ 3 * Λ * χ * w ^ 2 * ⟪∇ s₁ z.fst, v.fst⟫_ℝ ^ 2)
    (α ^ 2 * Λ * χ * w ^ 2 * ⟪TauCeti.hessianOperator s₁ z.fst v.fst, v.fst⟫_ℝ +
      4 * α ^ 2 * Λ * χ * w * ⟪∇ s₁ z.fst, v.fst⟫_ℝ * dw +
      -(2 * ε * α * Λ * χ * w * ⟪TauCeti.hessianOperator h z.fst v.fst, v.fst⟫_ℝ) +
      2 * α * Λ * χ * dw ^ 2)
  have hrhs : (M_s1 + 3 * M_b0 + (C_y + M_h) ^ 2 * M_s1 ^ 2 + (C_y + M_h) ^ 2 * M_s1 +
      4 * (C_y + M_h) * M_s1 * (1 + M_h) + 2 * (C_y + M_h) * M_h +
      2 * Λ * (1 + M_h) ^ 2) * α * χ * ‖v‖ ^ 2 =
      (M_s1 * α * χ * ‖v‖ ^ 2 + M_b0 * α * χ * ‖v‖ ^ 2 + 2 * M_b0 * α * χ * ‖v‖ ^ 2 +
        (C_y + M_h) ^ 2 * M_s1 ^ 2 * α * χ * ‖v‖ ^ 2) +
      ((C_y + M_h) ^ 2 * M_s1 * α * χ * ‖v‖ ^ 2 +
        4 * (C_y + M_h) * M_s1 * (1 + M_h) * α * χ * ‖v‖ ^ 2 +
        2 * (C_y + M_h) * M_h * α * χ * ‖v‖ ^ 2 + 2 * Λ * (1 + M_h) ^ 2 * α * χ * ‖v‖ ^ 2) := by
    ring
  linarith

private lemma grad_step1UpperBarrier_bounds {N : ℕ} {U : Set (SpatialVec N)}
    (hU : IsOpen U) {s₁ β₀ h : SpatialVec N → ℝ}
    (hs₁U : ContDiffOn ℝ 2 s₁ U) (hβ₀U : ContDiffOn ℝ 2 β₀ U) (hhU : ContDiffOn ℝ 2 h U)
    {z : ThinVec N} (hzU : z.fst ∈ U)
    {M_s1 M_b0 M_h C_y : ℝ} (hMs1 : 1 ≤ M_s1) (hMb0 : 1 ≤ M_b0) (hMh : 1 ≤ M_h) (hCy : 1 ≤ C_y)
    (hDs1 : ‖∇ s₁ z.fst‖ ≤ M_s1) (hb0 : |β₀ z.fst| ≤ M_b0) (hDb0 : ‖∇ β₀ z.fst‖ ≤ M_b0)
    (hh_b : |h z.fst| ≤ M_h) (hDh : ‖∇ h z.fst‖ ≤ M_h)
    {α Λ C_D C_α ε : ℝ} (hα : 1 ≤ α) (hΛ : 1 ≤ Λ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hεα : ε * α ≤ 1) (hεΛ : ε * Λ ≤ 1)
    (hχ_ge : 1 ≤ step1Chi s₁ α z.fst) (hy_b : |z.snd| ≤ C_y * ε) (hCyε : C_y * ε ≤ 1) :
    ‖(∇ (step1UpperBarrier s₁ β₀ h α Λ C_D C_α ε) z).fst‖ ≤
      (M_s1 + M_b0 + 2 * (C_y + M_h) * M_h +
        (C_y + M_h) ^ 2 * M_s1 * (ε * Λ)) * α * step1Chi s₁ α z.fst ∧
    ‖∇ (step1UpperBarrier s₁ β₀ h α Λ C_D C_α ε) z‖ ≤
      (M_s1 + 2 * M_b0 + (C_y + M_h) ^ 2 * M_s1 + 2 * (C_y + M_h) * M_h +
        2 * (C_y + M_h)) * α * step1Chi s₁ α z.fst := by
  rw [gradient_step1UpperBarrier (hs₁U.contDiffAt (hU.mem_nhds hzU))
    (hβ₀U.contDiffAt (hU.mem_nhds hzU)) (hhU.contDiffAt (hU.mem_nhds hzU)) α Λ C_D C_α ε]
  dsimp only [step1UpperGrad]
  generalize hχ_def : step1Chi s₁ α z.fst = χ at hχ_ge ⊢
  generalize hw_def : z.snd - ε * h z.fst = w
  have hχ_pos : 0 < χ := lt_of_lt_of_le zero_lt_one hχ_ge
  have hαχ : 1 ≤ α * χ := one_le_mul_of_one_le_of_one_le hα hχ_ge
  have hw_le : |w| ≤ (C_y + M_h) * ε := by
    rw [← hw_def]; have h1 := abs_sub z.snd (ε * h z.fst); rw [abs_mul, abs_of_pos hε] at h1
    nlinarith [mul_le_mul_of_nonneg_left hh_b hε.le]
  have hn1 : ‖-(α * χ) • ∇ s₁ z.fst‖ ≤ M_s1 * α * χ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < α * χ)]; nlinarith
  have hn2 : ‖z.snd • ∇ β₀ z.fst‖ ≤ M_b0 * α * χ := by
    rw [norm_smul, Real.norm_eq_abs]; have h1 : |z.snd| ≤ 1 := hy_b.trans hCyε
    nlinarith [abs_nonneg z.snd]
  have hn3 : ‖(α ^ 2 * Λ * χ * w ^ 2) • ∇ s₁ z.fst‖ ≤
      (C_y + M_h) ^ 2 * M_s1 * (ε * Λ) * α * χ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ α ^ 2 * Λ * χ * w ^ 2), ← sq_abs w]
    have hwsq := pow_le_pow_left₀ (abs_nonneg _) hw_le 2
    have hcoeff : α ^ 2 * Λ * ((C_y + M_h) * ε) ^ 2 ≤ (C_y + M_h) ^ 2 * (ε * Λ) * α := by
      calc α ^ 2 * Λ * ((C_y + M_h) * ε) ^ 2 = (C_y + M_h) ^ 2 * (ε * Λ) * α * (ε * α) := by ring
        _ ≤ (C_y + M_h) ^ 2 * (ε * Λ) * α * 1 := by gcongr
        _ = (C_y + M_h) ^ 2 * (ε * Λ) * α := by ring
    calc α ^ 2 * Λ * χ * |w| ^ 2 * ‖∇ s₁ z.fst‖
        = (α ^ 2 * Λ * |w| ^ 2) * χ * ‖∇ s₁ z.fst‖ := by ring
      _ ≤ (α ^ 2 * Λ * ((C_y + M_h) * ε) ^ 2) * χ * M_s1 := by gcongr
      _ ≤ ((C_y + M_h) ^ 2 * (ε * Λ) * α) * χ * M_s1 := by gcongr
      _ = (C_y + M_h) ^ 2 * M_s1 * (ε * Λ) * α * χ := by ring
  have hn4 : ‖(2 * ε * α * Λ * χ * w) • ∇ h z.fst‖ ≤ 2 * (C_y + M_h) * M_h * α * χ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < (2 : ℝ)), abs_of_pos hε,
      abs_of_pos (by positivity : 0 < α), abs_of_pos (by positivity : 0 < Λ), abs_of_pos hχ_pos]
    have hcoeff : 2 * ε * α * Λ * ((C_y + M_h) * ε) ≤ 2 * (C_y + M_h) * α := by
      calc 2 * ε * α * Λ * ((C_y + M_h) * ε) = 2 * (C_y + M_h) * α * (ε * (ε * Λ)) := by ring
        _ ≤ 2 * (C_y + M_h) * α * (1 * 1) := by gcongr
        _ = 2 * (C_y + M_h) * α := by ring
    calc 2 * ε * α * Λ * χ * |w| * ‖∇ h z.fst‖ = (2 * ε * α * Λ * |w|) * χ * ‖∇ h z.fst‖ := by ring
      _ ≤ (2 * ε * α * Λ * ((C_y + M_h) * ε)) * χ * M_h := by gcongr
      _ ≤ (2 * (C_y + M_h) * α) * χ * M_h := by gcongr
      _ = 2 * (C_y + M_h) * M_h * α * χ := by ring
  have htri := norm_add3_sub_le (-(α * χ) • ∇ s₁ z.fst) (z.snd • ∇ β₀ z.fst)
    ((α ^ 2 * Λ * χ * w ^ 2) • ∇ s₁ z.fst) ((2 * ε * α * Λ * χ * w) • ∇ h z.fst)
  have hfst_b : ‖(rowVecToThin
      (-(α * χ) • ∇ s₁ z.fst + z.snd • ∇ β₀ z.fst +
        (α ^ 2 * Λ * χ * w ^ 2) • ∇ s₁ z.fst -
        (2 * ε * α * Λ * χ * w) • ∇ h z.fst)
      (β₀ z.fst + 2 * α * Λ * χ * w)).fst‖ ≤
      (M_s1 + M_b0 + 2 * (C_y + M_h) * M_h + (C_y + M_h) ^ 2 * M_s1 * (ε * Λ)) * α * χ := by
    rw [rowVecToThin_apply]
    exact htri.trans (by linarith)
  refine ⟨hfst_b, ?_⟩
  have hsnd_b : |β₀ z.fst + 2 * α * Λ * χ * w| ≤ (M_b0 + 2 * (C_y + M_h)) * α * χ := by
    have ha := abs_add_le (β₀ z.fst) (2 * α * Λ * χ * w)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)),
      abs_of_pos (by positivity : 0 < α), abs_of_pos (by positivity : 0 < Λ), abs_of_pos hχ_pos]
      at ha
    have hcoeff : 2 * α * Λ * ((C_y + M_h) * ε) ≤ 2 * (C_y + M_h) * α := by
      calc 2 * α * Λ * ((C_y + M_h) * ε) = 2 * (C_y + M_h) * α * (ε * Λ) := by ring
        _ ≤ 2 * (C_y + M_h) * α * 1 := by gcongr
        _ = 2 * (C_y + M_h) * α := by ring
    calc |β₀ z.fst + 2 * α * Λ * χ * w| ≤ |β₀ z.fst| + 2 * α * Λ * χ * |w| := ha
      _ ≤ M_b0 * (α * χ) + 2 * α * Λ * χ * ((C_y + M_h) * ε) := by
          gcongr; nlinarith [show 0 ≤ M_b0 by positivity]
      _ = M_b0 * (α * χ) + (2 * α * Λ * ((C_y + M_h) * ε)) * χ := by ring
      _ ≤ M_b0 * (α * χ) + (2 * (C_y + M_h) * α) * χ := by gcongr
      _ = (M_b0 + 2 * (C_y + M_h)) * α * χ := by ring
  have htot_le : ‖rowVecToThin
      (-(α * χ) • ∇ s₁ z.fst + z.snd • ∇ β₀ z.fst +
        (α ^ 2 * Λ * χ * w ^ 2) • ∇ s₁ z.fst -
        (2 * ε * α * Λ * χ * w) • ∇ h z.fst)
      (β₀ z.fst + 2 * α * Λ * χ * w)‖ ≤
      ‖(rowVecToThin
        (-(α * χ) • ∇ s₁ z.fst + z.snd • ∇ β₀ z.fst +
          (α ^ 2 * Λ * χ * w ^ 2) • ∇ s₁ z.fst -
          (2 * ε * α * Λ * χ * w) • ∇ h z.fst)
        (β₀ z.fst + 2 * α * Λ * χ * w)).fst‖ +
      |β₀ z.fst + 2 * α * Λ * χ * w| := by
    set vec := rowVecToThin
      (-(α * χ) • ∇ s₁ z.fst + z.snd • ∇ β₀ z.fst +
        (α ^ 2 * Λ * χ * w ^ 2) • ∇ s₁ z.fst -
        (2 * ε * α * Λ * χ * w) • ∇ h z.fst)
      (β₀ z.fst + 2 * α * Λ * χ * w)
    have hsq : ‖vec‖ ^ 2 = ‖vec.fst‖ ^ 2 + |vec.snd| ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
    have hsnd_eq : vec.snd = β₀ z.fst + 2 * α * Λ * χ * w := by
      dsimp only [vec]; rw [rowVecToThin_apply]; rfl
    rw [← hsnd_eq]
    have hsq2 : ‖vec‖ ^ 2 ≤ (‖vec.fst‖ + |vec.snd|) ^ 2 := by
      nlinarith [norm_nonneg vec.fst, abs_nonneg vec.snd]
    exact (sq_le_sq₀ (norm_nonneg vec) (by positivity)).mp hsq2
  have h1 : (C_y + M_h) ^ 2 * M_s1 * (ε * Λ) * α * χ ≤ (C_y + M_h) ^ 2 * M_s1 * α * χ := by
    calc (C_y + M_h) ^ 2 * M_s1 * (ε * Λ) * α * χ
        = (C_y + M_h) ^ 2 * M_s1 * α * χ * (ε * Λ) := by ring
      _ ≤ (C_y + M_h) ^ 2 * M_s1 * α * χ * 1 := by gcongr
      _ = (C_y + M_h) ^ 2 * M_s1 * α * χ := by ring
  linarith

private lemma step1_bdy_algebra {δ_g Λ₀ B₁ B_β B₂ ε α₀ χ lead err_g err_b : ℝ}
    (hεαχ : 0 < ε * α₀ * χ) (hΛ_bdy : 2 ≤ 2 * δ_g * Λ₀ - (B₁ + B_β))
    (hα_bdy : B₂ * (ε * α₀) * Λ₀ ≤ 1)
    (hlead : 2 * δ_g * Λ₀ * ε * α₀ * χ ≤ lead)
    (herr_g : |err_g| ≤ (B₁ + B₂ * (ε * α₀) * Λ₀) * ε * α₀ * χ)
    (herr_b : |err_b| ≤ B_β * ε * α₀ * χ) :
    0 < lead + err_g + err_b := by
  have h1 := (abs_le.mp herr_g).1; have h2 := (abs_le.mp herr_b).1; nlinarith

/-- Quantitative oblique boundary and interior PDE strict inequalities for `step1UpperBarrier` on
`graphThinDomain Ω gEpsMinus gEpsPlus` under explicit parameter bounds. -/
theorem step1UpperBarrier_valid {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} {U : Set (SpatialVec N)} (hU : IsOpen U) (hKU : closure Ω ⊆ U)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} (hCF : 0 < C_F)
    (hbdd_coeff : ∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), ∀ (lam : L) (mu : M),
      ‖σ lam mu z‖ ≤ C_F ∧ ‖b lam mu z‖ ≤ C_F ∧ |c lam mu z| ≤ C_F ∧ |f lam mu z| ≤ C_F)
    (hc_nonneg : IsCoeffNonneg Ω c)
    {s₁ β₀ h : SpatialVec N → ℝ}
    (hs₁U : ContDiffOn ℝ 2 s₁ U) (hβ₀U : ContDiffOn ℝ 2 β₀ U) (hhU : ContDiffOn ℝ 2 h U)
    (hs₁_nn : ∀ x ∈ closure Ω, 0 ≤ s₁ x)
    {r₁ : ℝ} (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1)
    (hs₁_ell : ∀ x ∈ closure Ω, ∀ y ∈ Icc (-r₁) r₁, ∀ (lam : L) (mu : M),
      let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s₁ x) 0)
      1 ≤ ⟪Matrix.toEuclideanLin
        ((σ lam mu (rowVecToThin x y))ᵀ * σ lam mu (rowVecToThin x y)) v, v⟫_ℝ)
    {M_s1 M_b0 M_h K_γ K_β K_g δ_g C_D C_α α₀ Λ₀ ε : ℝ}
    (hMs1 : 1 ≤ M_s1) (hMb0 : 1 ≤ M_b0) (hMh : 1 ≤ M_h)
    (hKγ : 0 ≤ K_γ) (hKβ : 0 ≤ K_β) (hKg : 1 ≤ K_g) (hδ_g : 0 < δ_g)
    (hDs1 : ∀ x ∈ closure Ω, ‖∇ s₁ x‖ ≤ M_s1)
    (hHs1 : ∀ x ∈ closure Ω, ‖TauCeti.hessianOperator s₁ x‖ ≤ M_s1)
    (hb0 : ∀ x ∈ closure Ω, |β₀ x| ≤ M_b0)
    (hDb0 : ∀ x ∈ closure Ω, ‖∇ β₀ x‖ ≤ M_b0)
    (hHb0 : ∀ x ∈ closure Ω, ‖TauCeti.hessianOperator β₀ x‖ ≤ M_b0)
    (hh_b : ∀ x ∈ closure Ω, |h x| ≤ M_h)
    (hDh : ∀ x ∈ closure Ω, ‖∇ h x‖ ≤ M_h)
    (hHh : ∀ x ∈ closure Ω, ‖TauCeti.hessianOperator h x‖ ≤ M_h)
    {γPlus γMinus : ThinVec N → ThinVec N} {βPlus βMinus : ThinVec N → ℝ}
    (hγ_snd : ∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), (γPlus z).snd = 1 ∧ (γMinus z).snd = -1)
    (hasymp : ∀ x ∈ closure Ω, ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖(γPlus (rowVecToThin x y)).fst‖ ≤ K_γ * |y| ∧
      ‖(γMinus (rowVecToThin x y)).fst‖ ≤ K_γ * |y| ∧
      |βPlus (rowVecToThin x y) - β₀ x| ≤ K_β * |y| ∧
      |βMinus (rowVecToThin x y) + β₀ x| ≤ K_β * |y|)
    {gEpsMinus gEpsPlus : SpatialVec N → ℝ}
    (hg_cont : ContinuousOn gEpsMinus (closure Ω) ∧ ContinuousOn gEpsPlus (closure Ω))
    (hg_sep : ∀ x ∈ closure Ω, gEpsMinus x + δ_g * ε ≤ ε * h x ∧ ε * h x ≤ gEpsPlus x - δ_g * ε)
    (hg_bdd : ∀ x ∈ closure Ω, |gEpsMinus x| ≤ K_g * ε ∧ |gEpsPlus x| ≤ K_g * ε)
    (hχ_le : ∀ x ∈ closure Ω, step1Chi s₁ α₀ x ≤ C_α)
    (hΛ₀_ge : 1 ≤ Λ₀)
    (hΛ₀_bdy : 2 ≤ 2 * δ_g * Λ₀ -
      (K_γ * K_g * (M_s1 + M_b0 + 2 * (K_g + M_h) * M_h) + K_β * K_g))
    (hα₀_ge : 1 ≤ α₀)
    (hα₀_bdy : K_γ * K_g * (K_g + M_h) ^ 2 * M_s1 * (ε * α₀) * Λ₀ ≤ 1)
    (hα₀_pde : C_F ^ 2 * (M_s1 + 3 * M_b0 + (K_g + M_h) ^ 2 * M_s1 ^ 2 +
        (K_g + M_h) ^ 2 * M_s1 + 4 * (K_g + M_h) * M_s1 * (1 + M_h) +
        2 * (K_g + M_h) * M_h + 2 * Λ₀ * (1 + M_h) ^ 2) +
      C_F * (M_s1 + 2 * M_b0 + (K_g + M_h) ^ 2 * M_s1 + 2 * (K_g + M_h) * M_h +
        2 * (K_g + M_h)) + C_F + 1 ≤ α₀)
    (hCD_ge : M_b0 + 1 ≤ C_D)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hεαΛ : ε * α₀ ^ 2 * Λ₀ ≤ 1) (hKgε : K_g * ε ≤ r₁) :
    let ψ := step1UpperBarrier s₁ β₀ h α₀ Λ₀ C_D C_α ε
    (∀ z ∈ graphTopBoundary Ω gEpsPlus, 0 < ⟪γPlus z, ∇ ψ z⟫_ℝ - βPlus z) ∧
    (∀ z ∈ graphBottomBoundary Ω gEpsMinus, 0 < ⟪γMinus z, ∇ ψ z⟫_ℝ - βMinus z) ∧
    (∀ z ∈ closure (graphThinDomain Ω gEpsMinus gEpsPlus), ∀ (lam : L) (mu : M),
      1 ≤ bellmanIsaacsOpTerm (σ lam mu z) (b lam mu z) (c lam mu z) (f lam mu z)
        (ψ z) (∇ ψ z) (TauCeti.hessianOperator ψ z)) := by
  intro ψ
  have hεα : ε * α₀ ≤ 1 := by
    have h1 : 1 ≤ α₀ * Λ₀ := one_le_mul_of_one_le_of_one_le hα₀_ge hΛ₀_ge
    have h2 : ε * α₀ ≤ ε * α₀ ^ 2 * Λ₀ := by
      calc ε * α₀ = (ε * α₀) * 1 := (mul_one _).symm
        _ ≤ (ε * α₀) * (α₀ * Λ₀) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε * α₀ ^ 2 * Λ₀ := by ring
    exact h2.trans hεαΛ
  have hεΛ : ε * Λ₀ ≤ 1 := by
    have h1 : 1 ≤ α₀ ^ 2 := one_le_pow₀ hα₀_ge
    have h2 : ε * Λ₀ ≤ ε * α₀ ^ 2 * Λ₀ := by
      calc ε * Λ₀ = (ε * Λ₀) * 1 := (mul_one _).symm
        _ ≤ (ε * Λ₀) * (α₀ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε * α₀ ^ 2 * Λ₀ := by ring
    exact h2.trans hεαΛ
  have hg_lt : ∀ x ∈ closure Ω, gEpsMinus x < gEpsPlus x := fun x hx ↦ by
    have hs := hg_sep x hx; linarith [mul_pos hδ_g hε]
  have hcl_eq := closure_graphThinDomain_eq hg_cont.1 hg_cont.2 hg_lt
  have hχ_ge : ∀ x ∈ closure Ω, 1 ≤ step1Chi s₁ α₀ x := fun x hx ↦ by
    rw [step1Chi_apply]; exact Real.one_le_exp (mul_nonneg (by positivity) (hs₁_nn x hx))
  have hKgε_one : K_g * ε ≤ 1 := hKgε.trans hr₁.2.le
  have hz_prod : ∀ z : ThinVec N, z.fst ∈ closure Ω → |z.snd| ≤ K_g * ε →
      z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1) := fun z hx hy ↦ by
    rw [mem_thinProd_iff]; exact ⟨hx, abs_le.mp (hy.trans hKgε_one)⟩
  have hbdy_sign : ∀ (γ : ThinVec N → ThinVec N) (βb : ThinVec N → ℝ) (sgn : ℝ),
      (sgn = 1 ∨ sgn = -1) →
      ∀ z : ThinVec N, z.fst ∈ closure Ω → |z.snd| ≤ K_g * ε →
        γ z = rowVecToThin (γ z).fst sgn → ‖(γ z).fst‖ ≤ K_γ * |z.snd| →
        |βb z - sgn * β₀ z.fst| ≤ K_β * |z.snd| → δ_g * ε ≤ sgn * (z.snd - ε * h z.fst) →
        0 < ⟪γ z, ∇ ψ z⟫_ℝ - βb z := by
    intro γ βb sgn hsgn z hx hy hγ_eq hγ_b hβ_b hgap
    have hgrad := gradient_step1UpperBarrier (hs₁U.contDiffAt (hU.mem_nhds (hKU hx)))
      (hβ₀U.contDiffAt (hU.mem_nhds (hKU hx))) (hhU.contDiffAt (hU.mem_nhds (hKU hx)))
      α₀ Λ₀ C_D C_α ε
    have hsnd_grad : (∇ ψ z).snd = β₀ z.fst + 2 * α₀ * Λ₀ * step1Chi s₁ α₀ z.fst *
        (z.snd - ε * h z.fst) := by
      dsimp only [ψ]; rw [hgrad]; simp [step1UpperGrad, rowVecToThin_apply]
    have hgrad_eq : (∇ ψ z) = rowVecToThin (∇ ψ z).fst (∇ ψ z).snd := by
      apply WithLp.ofLp_injective 2; rw [rowVecToThin_apply, WithLp.ofLp_toLp]; rfl
    have hinner : ⟪γ z, ∇ ψ z⟫_ℝ - βb z =
        2 * α₀ * Λ₀ * step1Chi s₁ α₀ z.fst * (sgn * (z.snd - ε * h z.fst)) +
        ⟪(γ z).fst, (∇ ψ z).fst⟫_ℝ + (sgn * β₀ z.fst - βb z) := by
      conv_lhs => rw [hγ_eq, hgrad_eq, inner_rowVecToThin, hsnd_grad]
      rcases hsgn with rfl | rfl <;> ring
    have hfst_b := (grad_step1UpperBarrier_bounds (C_D := C_D) (C_α := C_α) hU hs₁U hβ₀U hhU
      (hKU hx) hMs1 hMb0 hMh hKg (hDs1 z.fst hx) (hb0 z.fst hx) (hDb0 z.fst hx)
      (hh_b z.fst hx) (hDh z.fst hx) hα₀_ge hΛ₀_ge hε hε1 hεα hεΛ
      (hχ_ge z.fst hx) hy hKgε_one).1
    generalize hχ_def : step1Chi s₁ α₀ z.fst = χ at hinner hfst_b ⊢
    have hχ1 : 1 ≤ χ := hχ_def ▸ hχ_ge z.fst hx
    have hχp : 0 < χ := lt_of_lt_of_le zero_lt_one hχ1
    have hαχ : 1 ≤ α₀ * χ := one_le_mul_of_one_le_of_one_le hα₀_ge hχ1
    have herr_g : |⟪(γ z).fst, (∇ ψ z).fst⟫_ℝ| ≤
        (K_γ * K_g * (M_s1 + M_b0 + 2 * (K_g + M_h) * M_h) +
          K_γ * K_g * (K_g + M_h) ^ 2 * M_s1 * (ε * α₀) * Λ₀) * ε * α₀ * χ := by
      have h2 : ε ≤ ε * α₀ := le_mul_of_one_le_right hε.le hα₀_ge
      calc |⟪(γ z).fst, (∇ ψ z).fst⟫_ℝ|
          ≤ ‖(γ z).fst‖ * ‖(∇ ψ z).fst‖ := abs_real_inner_le_norm _ _
        _ ≤ (K_γ * (K_g * ε)) * ((M_s1 + M_b0 + 2 * (K_g + M_h) * M_h +
              (K_g + M_h) ^ 2 * M_s1 * (ε * Λ₀)) * α₀ * χ) :=
            mul_le_mul (hγ_b.trans (mul_le_mul_of_nonneg_left hy hKγ)) hfst_b
              (norm_nonneg _) (by positivity)
        _ = (K_γ * K_g * (M_s1 + M_b0 + 2 * (K_g + M_h) * M_h) +
              K_γ * K_g * (K_g + M_h) ^ 2 * M_s1 * ε * Λ₀) * ε * α₀ * χ := by ring
        _ ≤ (K_γ * K_g * (M_s1 + M_b0 + 2 * (K_g + M_h) * M_h) +
              K_γ * K_g * (K_g + M_h) ^ 2 * M_s1 * (ε * α₀) * Λ₀) * ε * α₀ * χ := by gcongr
    have herr_b : |sgn * β₀ z.fst - βb z| ≤ K_β * K_g * ε * α₀ * χ := by
      rw [abs_sub_comm]
      calc |βb z - sgn * β₀ z.fst|
          ≤ K_β * |z.snd| := hβ_b
        _ ≤ (K_β * K_g * ε) * 1 := by
            have := mul_le_mul_of_nonneg_left hy hKβ
            linarith [show K_β * (K_g * ε) = (K_β * K_g * ε) * 1 by ring]
        _ ≤ (K_β * K_g * ε) * (α₀ * χ) := mul_le_mul_of_nonneg_left hαχ (by positivity)
        _ = K_β * K_g * ε * α₀ * χ := by ring
    have hlead : 2 * δ_g * Λ₀ * ε * α₀ * χ ≤
        2 * α₀ * Λ₀ * χ * (sgn * (z.snd - ε * h z.fst)) := by
      have h1 := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2 * α₀ * Λ₀ * χ)
      linarith [show 2 * α₀ * Λ₀ * χ * (δ_g * ε) = 2 * δ_g * Λ₀ * ε * α₀ * χ by ring]
    rw [hinner]
    exact step1_bdy_algebra (by positivity) hΛ₀_bdy hα₀_bdy hlead herr_g herr_b
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz lam mu ↦ ?_⟩
  · obtain ⟨hx, hy_eq⟩ := mem_graphTopBoundary_iff.mp hz
    have hy_b : |z.snd| ≤ K_g * ε := hy_eq ▸ (hg_bdd z.fst hx).2
    have hzp := hz_prod z hx hy_b
    have hz_pair : rowVecToThin z.fst z.snd = z := by
      apply WithLp.ofLp_injective 2; rw [rowVecToThin_apply, WithLp.ofLp_toLp]; rfl
    have has := hasymp z.fst hx z.snd (mem_thinProd_iff.mp hzp).2; rw [hz_pair] at has
    exact hbdy_sign γPlus βPlus 1 (Or.inl rfl) z hx hy_b
      (by apply WithLp.ofLp_injective 2; ext1 <;> simp [rowVecToThin_apply, (hγ_snd z hzp).1])
      has.1 (by simpa only [one_mul] using has.2.2.1) (by have := (hg_sep z.fst hx).2; linarith)
  · obtain ⟨hx, hy_eq⟩ := mem_graphBottomBoundary_iff.mp hz
    have hy_b : |z.snd| ≤ K_g * ε := hy_eq ▸ (hg_bdd z.fst hx).1
    have hzp := hz_prod z hx hy_b
    have hz_pair : rowVecToThin z.fst z.snd = z := by
      apply WithLp.ofLp_injective 2; rw [rowVecToThin_apply, WithLp.ofLp_toLp]; rfl
    have has := hasymp z.fst hx z.snd (mem_thinProd_iff.mp hzp).2; rw [hz_pair] at has
    exact hbdy_sign γMinus βMinus (-1) (Or.inr rfl) z hx hy_b
      (by apply WithLp.ofLp_injective 2; ext1 <;> simp [rowVecToThin_apply, (hγ_snd z hzp).2])
      has.2.1 (by simpa only [neg_one_mul, sub_neg_eq_add] using has.2.2.2)
      (by have := (hg_sep z.fst hx).1; linarith)
  · rw [hcl_eq] at hz; rcases hz with ⟨hx, hlow, hhigh⟩
    have hy_b : |z.snd| ≤ K_g * ε := by
      rw [abs_le]; constructor
      · linarith [(abs_le.mp (hg_bdd z.fst hx).1).1]
      · linarith [(abs_le.mp (hg_bdd z.fst hx).2).2]
    have hzp := hz_prod z hx hy_b
    have hy_r1 : z.snd ∈ Icc (-r₁) r₁ := abs_le.mp (hy_b.trans hKgε)
    have hχ1 := hχ_ge z.fst hx
    have hχp : 0 < step1Chi s₁ α₀ z.fst := lt_of_lt_of_le zero_lt_one hχ1
    have hαχ : 1 ≤ α₀ * step1Chi s₁ α₀ z.fst := one_le_mul_of_one_le_of_one_le hα₀_ge hχ1
    obtain ⟨hσ_b, hb_b, _, hf_b⟩ := hbdd_coeff z hzp lam mu
    have hc_nn : 0 ≤ c lam mu z := (isCoeffNonneg_iff.mp hc_nonneg) z hzp lam mu
    have hψ_pos : 0 ≤ ψ z := by
      dsimp only [ψ]; rw [step1UpperBarrier_apply, step1Rho_apply]
      have h0 : |β₀ z.fst * z.snd| ≤ M_b0 := by
        rw [abs_mul]; exact (mul_le_mul (hb0 z.fst hx) (hy_b.trans hKgε_one)
          (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have h1 := (abs_le.mp h0).1; have h2 := hχ_le z.fst hx
      have h3 : 0 ≤ α₀ * Λ₀ * step1Chi s₁ α₀ z.fst * (z.snd - ε * h z.fst) ^ 2 := by positivity
      linarith
    set K_hess := M_s1 + 3 * M_b0 + (K_g + M_h) ^ 2 * M_s1 ^ 2 +
      (K_g + M_h) ^ 2 * M_s1 + 4 * (K_g + M_h) * M_s1 * (1 + M_h) +
      2 * (K_g + M_h) * M_h + 2 * Λ₀ * (1 + M_h) ^ 2
    have hterm_i : ∀ i : Fin k,
        ⟪TauCeti.hessianOperator ψ z (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu z i))),
          thinSplitEquiv N (WithLp.toLp 2 (σ lam mu z i))⟫_ℝ ≤
        -α₀ ^ 2 * step1Chi s₁ α₀ z.fst *
            ⟪∇ s₁ z.fst, (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu z i))).fst⟫_ℝ ^ 2 +
          K_hess * α₀ * step1Chi s₁ α₀ z.fst *
            ‖thinSplitEquiv N (WithLp.toLp 2 (σ lam mu z i))‖ ^ 2 := fun i ↦ by
      have hbi := abs_inner_hessian_step1UpperBarrier_le (C_D := C_D) (C_α := C_α) hU hs₁U hβ₀U hhU
        (hKU hx) hMs1 hMb0 hMh hKg (hDs1 z.fst hx) (hHs1 z.fst hx) (hDb0 z.fst hx) (hHb0 z.fst hx)
        (hh_b z.fst hx) (hDh z.fst hx) (hHh z.fst hx) hα₀_ge hΛ₀_ge hε hε1 hεαΛ hχ1 hy_b
        hKgε_one (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu z i)))
      have hbi2 := (abs_le.mp hbi).2
      dsimp only [ψ, K_hess] at hbi2 ⊢
      linarith
    have hsum_le : matrixTraceThinOp ((σ lam mu z)ᵀ * σ lam mu z) (TauCeti.hessianOperator ψ z) ≤
        -α₀ ^ 2 * step1Chi s₁ α₀ z.fst * (∑ i : Fin k,
          ⟪∇ s₁ z.fst, (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu z i))).fst⟫_ℝ ^ 2) +
        K_hess * α₀ * step1Chi s₁ α₀ z.fst * ‖σ lam mu z‖ ^ 2 := by
      rw [matrixTraceThinOp_transpose_mul, ← sum_norm_sq_row_eq_frobenius]
      calc ∑ i : Fin k, ⟪TauCeti.hessianOperator ψ z
              (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu z i))),
              thinSplitEquiv N (WithLp.toLp 2 (σ lam mu z i))⟫_ℝ
          ≤ ∑ i : Fin k, (-α₀ ^ 2 * step1Chi s₁ α₀ z.fst *
              ⟪∇ s₁ z.fst, (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu z i))).fst⟫_ℝ ^ 2 +
              K_hess * α₀ * step1Chi s₁ α₀ z.fst *
                ‖thinSplitEquiv N (WithLp.toLp 2 (σ lam mu z i))‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hterm_i i
        _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hell_ge : 1 ≤ ∑ i : Fin k,
        ⟪∇ s₁ z.fst, (thinSplitEquiv N (WithLp.toLp 2 (σ lam mu z i))).fst⟫_ℝ ^ 2 := by
      rw [quad_trace_grad_sq_eq]
      have hz_pair : rowVecToThin z.fst z.snd = z := by
        apply WithLp.ofLp_injective 2; rw [rowVecToThin_apply, WithLp.ofLp_toLp]; rfl
      simpa only [hz_pair] using hs₁_ell z.fst hx z.snd hy_r1 lam mu
    have htr_bound : -matrixTraceThinOp ((σ lam mu z)ᵀ * σ lam mu z)
        (TauCeti.hessianOperator ψ z) ≥
        α₀ ^ 2 * step1Chi s₁ α₀ z.fst - C_F ^ 2 * K_hess * α₀ * step1Chi s₁ α₀ z.fst := by
      have h1 := mul_le_mul_of_nonneg_left hell_ge
        (by positivity : 0 ≤ α₀ ^ 2 * step1Chi s₁ α₀ z.fst)
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hσ_b 2)
        (by positivity : 0 ≤ K_hess * α₀ * step1Chi s₁ α₀ z.fst)
      linarith [show K_hess * α₀ * step1Chi s₁ α₀ z.fst * C_F ^ 2 =
        C_F ^ 2 * K_hess * α₀ * step1Chi s₁ α₀ z.fst by ring]
    set K_grad := M_s1 + 2 * M_b0 + (K_g + M_h) ^ 2 * M_s1 + 2 * (K_g + M_h) * M_h +
      2 * (K_g + M_h)
    have hgrad_bound : |⟪b lam mu z, ∇ ψ z⟫_ℝ| ≤ C_F * K_grad * α₀ * step1Chi s₁ α₀ z.fst := by
      have hg1 := (grad_step1UpperBarrier_bounds (C_D := C_D) (C_α := C_α) hU hs₁U hβ₀U hhU
        (hKU hx) hMs1 hMb0 hMh hKg (hDs1 z.fst hx) (hb0 z.fst hx) (hDb0 z.fst hx)
        (hh_b z.fst hx) (hDh z.fst hx) hα₀_ge hΛ₀_ge hε hε1 hεα hεΛ hχ1 hy_b hKgε_one).2
      calc |⟪b lam mu z, ∇ ψ z⟫_ℝ|
          ≤ ‖b lam mu z‖ * ‖∇ ψ z‖ := abs_real_inner_le_norm _ _
        _ ≤ C_F * (K_grad * α₀ * step1Chi s₁ α₀ z.fst) :=
            mul_le_mul hb_b hg1 (norm_nonneg _) hCF.le
        _ = C_F * K_grad * α₀ * step1Chi s₁ α₀ z.fst := by ring
    have hf_bound : |f lam mu z| ≤ C_F * α₀ * step1Chi s₁ α₀ z.fst := by
      calc |f lam mu z| ≤ C_F * 1 := by linarith
        _ ≤ C_F * (α₀ * step1Chi s₁ α₀ z.fst) := mul_le_mul_of_nonneg_left hαχ hCF.le
        _ = C_F * α₀ * step1Chi s₁ α₀ z.fst := by ring
    rw [bellmanIsaacsOpTerm_def]
    have hgb := (abs_le.mp hgrad_bound).2
    have hfb := (abs_le.mp hf_bound).2
    have hcψ : 0 ≤ c lam mu z * ψ z := mul_nonneg hc_nn hψ_pos
    have hα_quad : (C_F ^ 2 * K_hess + C_F * K_grad + C_F + 1) * α₀ ≤ α₀ ^ 2 := by
      calc (C_F ^ 2 * K_hess + C_F * K_grad + C_F + 1) * α₀
          ≤ α₀ * α₀ := mul_le_mul_of_nonneg_right hα₀_pde (by positivity)
        _ = α₀ ^ 2 := (sq α₀).symm
    have hα_quad_χ : (C_F ^ 2 * K_hess + C_F * K_grad + C_F + 1) * α₀ * step1Chi s₁ α₀ z.fst ≤
        α₀ ^ 2 * step1Chi s₁ α₀ z.fst := by
      calc (C_F ^ 2 * K_hess + C_F * K_grad + C_F + 1) * α₀ * step1Chi s₁ α₀ z.fst
          = ((C_F ^ 2 * K_hess + C_F * K_grad + C_F + 1) * α₀) * step1Chi s₁ α₀ z.fst := by ring
        _ ≤ α₀ ^ 2 * step1Chi s₁ α₀ z.fst := mul_le_mul_of_nonneg_right hα_quad hχp.le
    clear_value K_hess K_grad ψ
    linarith

end Step1BarrierEstimates

end Papers.arxiv_2604_05578
