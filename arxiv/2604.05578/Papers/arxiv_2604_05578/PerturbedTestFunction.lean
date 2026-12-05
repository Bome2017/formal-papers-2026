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
public import Papers.arxiv_2604_05578.HalfRelaxedLimits
public import Papers.arxiv_2604_05578.LimitPerturbation

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Perturbed Test Functions and `[BBI2, Theorem 4.1]`

Constructs `perturbedTestFn`, proves its exact calculus and joint derivative convergence,
establishes `[BBI2]` boundary cancellations on `topBoundary` and `bottomBoundary`, and proves
`[BBI2, Theorem 4.1]` for `barlesUpperHalfLimit` and `barlesLowerHalfLimit`.

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`
(`arXiv:2604.05578v1`), Section 7.2 (`Proof of Theorem \ref{main.thm}`) and `[BBI2, Theorem 4.1]`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Section 1: Perturbed Test Functions, Exact Calculus, and Joint Convergence -/

section PerturbedTestCalculus

/-- Full `[BBI2]` perturbed test function
`W(x, y) = W₀(x, y) + ε m₀ y + sgn (δ / 2) (y - ε h(x))²`. -/
def perturbedTestFn {N : ℕ} (φ : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ h : SpatialVec N → ℝ) (q₀ m₀ ε δ sgn : ℝ) (z : ThinVec N) : ℝ :=
  perturbedCore φ γ₀ β₀ q₀ z + ε * m₀ * z.snd + sgn * (δ / 2) * (z.snd - ε * h z.fst) ^ 2
theorem perturbedTestFn_def {N : ℕ} (φ : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ h : SpatialVec N → ℝ) (q₀ m₀ ε δ sgn : ℝ) : perturbedTestFn φ γ₀ β₀ h q₀ m₀ ε δ sgn =
      fun z : ThinVec N ↦ perturbedCore φ γ₀ β₀ q₀ z + ε * m₀ * z.snd +
        sgn * (δ / 2) * (z.snd - ε * h z.fst) ^ 2 := by ext z; rw [perturbedTestFn]
@[simp, grind =] theorem perturbedTestFn_apply {N : ℕ} (φ : SpatialVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ h : SpatialVec N → ℝ) (q₀ m₀ ε δ sgn : ℝ)
    (z : ThinVec N) : perturbedTestFn φ γ₀ β₀ h q₀ m₀ ε δ sgn z = perturbedCore φ γ₀ β₀ q₀ z +
      ε * m₀ * z.snd + sgn * (δ / 2) * (z.snd - ε * h z.fst) ^ 2 := by rw [perturbedTestFn]

private def pertTail {N : ℕ} (h : SpatialVec N → ℝ) (m₀ ε δ sgn : ℝ) (z : ThinVec N) : ℝ :=
  ε * m₀ * z.snd + sgn * (δ / 2) * (z.snd - ε * h z.fst) ^ 2
private lemma perturbedTestFn_eq_add_pertTail {N : ℕ} (φ : SpatialVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ h : SpatialVec N → ℝ) (q₀ m₀ ε δ sgn : ℝ) :
    perturbedTestFn φ γ₀ β₀ h q₀ m₀ ε δ sgn = perturbedCore φ γ₀ β₀ q₀ + pertTail h m₀ ε δ sgn := by
  ext z; simp [perturbedTestFn_apply, pertTail]; ring

private def thinFstL (N : ℕ) : ThinVec N →L[ℝ] SpatialVec N := WithLp.fstL 2 ℝ (SpatialVec N) ℝ
private def thinSndL (N : ℕ) : ThinVec N →L[ℝ] ℝ := WithLp.sndL 2 ℝ (SpatialVec N) ℝ
private def thinPairCLM (N : ℕ) : SpatialVec N × ℝ →L[ℝ] ThinVec N :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialVec N) ℝ).symm.toContinuousLinearMap
private lemma fst_rwt {N : ℕ} (r : SpatialVec N) (s : ℝ) : (rowVecToThin r s).fst = r := by
  rw [rowVecToThin_apply]; rfl
private lemma snd_rwt {N : ℕ} (r : SpatialVec N) (s : ℝ) : (rowVecToThin r s).snd = s := by
  rw [rowVecToThin_apply]; rfl
private lemma thinPairCLM_apply {N : ℕ} (p : SpatialVec N × ℝ) :
    thinPairCLM N p = rowVecToThin p.1 p.2 := by rw [thinPairCLM, rowVecToThin_apply]; rfl
private lemma inner_rowVecToThin_left {N : ℕ} (a : SpatialVec N) (b : ℝ) (v : ThinVec N) :
    ⟪rowVecToThin a b, v⟫_ℝ = ⟪a, v.fst⟫_ℝ + b * v.snd := by
  rw [rowVecToThin_apply, WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm b v.snd]; rfl
private lemma obliquePullback_at_zero {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N)
    (x₀ : SpatialVec N) : (rowVecToThin x₀ 0).fst - (rowVecToThin x₀ 0).snd •
      γ₀ (rowVecToThin x₀ 0).fst = x₀ := by rw [fst_rwt, snd_rwt, zero_smul, sub_zero]

private lemma contDiff_pertTail {N : ℕ} {h : SpatialVec N → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (m₀ ε δ sgn : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (pertTail h m₀ ε δ sgn) :=
  (contDiff_const.mul (thinSndL N).contDiff).add (contDiff_const.mul
    (((thinSndL N).contDiff.sub (contDiff_const.mul (hh.comp (thinFstL N).contDiff))).pow 2))

private lemma gradient_pertTail {N : ℕ} {h : SpatialVec N → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (m₀ ε δ sgn : ℝ) (z : ThinVec N) : ∇ (pertTail h m₀ ε δ sgn) z =
      rowVecToThin ((-(sgn * δ * (z.snd - ε * h z.fst) * ε)) • ∇ h z.fst)
        (ε * m₀ + sgn * δ * (z.snd - ε * h z.fst)) := by
  have hdh := (hh.differentiable (by simp)) z.fst
  have hξ_fd : HasFDerivAt (fun w : ThinVec N ↦ w.snd - ε * h w.fst) _ z :=
    (thinSndL N).hasFDerivAt.sub (((hasGradientAt_iff_hasFDerivAt.mp hdh.hasGradientAt).comp z
      (thinFstL N).hasFDerivAt).const_mul ε)
  have htail_fd : HasFDerivAt (pertTail h m₀ ε δ sgn) (InnerProductSpace.toDual ℝ (ThinVec N)
      (rowVecToThin ((-(sgn * δ * (z.snd - ε * h z.fst) * ε)) • ∇ h z.fst)
        (ε * m₀ + sgn * δ * (z.snd - ε * h z.fst)))) z := by
    refine (((thinSndL N).hasFDerivAt (x := z)).const_mul (ε * m₀) |>.add
      ((HasFDerivAt.pow hξ_fd 2).const_mul (sgn * (δ / 2)))).congr_fderiv ?_
    ext v; rw [InnerProductSpace.toDual_apply_apply, inner_rowVecToThin_left]
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, thinFstL, thinSndL, WithLp.fstL_apply,
      WithLp.sndL_apply, smul_eq_mul, real_inner_smul_left]; ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr htail_fd).gradient

private lemma gradient_perturbedTestFn_of_diff {N : ℕ} {φ : SpatialVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ h : SpatialVec N → ℝ} (q₀ m₀ ε δ sgn : ℝ)
    {z : ThinVec N} (hφz : DifferentiableAt ℝ φ (z.fst - z.snd • γ₀ z.fst))
    (hγz : DifferentiableAt ℝ γ₀ z.fst) (hβz : DifferentiableAt ℝ β₀ z.fst)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) : ∇ (perturbedTestFn φ γ₀ β₀ h q₀ m₀ ε δ sgn) z =
      let p := ∇ φ (z.fst - z.snd • γ₀ z.fst)
      rowVecToThin (p - z.snd • (fderiv ℝ γ₀ z.fst).adjoint p + z.snd • ∇ β₀ z.fst -
        (sgn * δ * (z.snd - ε * h z.fst) * ε) • ∇ h z.fst) (β₀ z.fst - ⟪γ₀ z.fst, p⟫_ℝ +
        z.snd * q₀ + ε * m₀ + sgn * δ * (z.snd - ε * h z.fst)) := by
  have hcore := hasGradientAt_perturbedCore q₀ hφz hγz hβz
  rw [perturbedTestFn_eq_add_pertTail, TauCeti.gradient_add hcore.differentiableAt
    (((contDiff_pertTail hh m₀ ε δ sgn).differentiable (by simp)) z), hcore.gradient,
    gradient_pertTail hh m₀ ε δ sgn z]
  apply WithLp.ofLp_injective 2; ext1
  · rw [rowVecToThin_apply, rowVecToThin_apply, rowVecToThin_apply]; ext i; simp; ring
  · rw [rowVecToThin_apply, rowVecToThin_apply, rowVecToThin_apply]; simp; ring

private lemma hessianOperator_pertTail_eq {N : ℕ} {h : SpatialVec N → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (m₀ ε δ sgn : ℝ) (z : ThinVec N) :
    TauCeti.hessianOperator (pertTail h m₀ ε δ sgn) z = (sgn * δ * (z.snd - ε * h z.fst)) •
      ((thinPairCLM N).comp ((-ε) • ((ContinuousLinearMap.inl ℝ (SpatialVec N) ℝ).comp
        ((TauCeti.hessianOperator h z.fst).comp (thinFstL N))))) + ((sgn * δ) • (thinSndL N -
      ε • ((InnerProductSpace.toDual ℝ (SpatialVec N) (∇ h z.fst)).comp
        (thinFstL N)))).smulRight (rowVecToThin (-ε • ∇ h z.fst) 1) := by
  have heq : ∇ (pertTail h m₀ ε δ sgn) = fun w ↦ rowVecToThin 0 (ε * m₀) +
      (sgn * δ * (w.snd - ε * h w.fst)) • rowVecToThin (-ε • ∇ h w.fst) 1 := by
    ext w; rw [gradient_pertTail hh]; apply WithLp.ofLp_injective 2; ext1
    · rw [rowVecToThin_apply, rowVecToThin_apply]; ext i; simp; ring
    · simp [rowVecToThin_apply]
  have hdh := (hh.differentiable (by simp)) z.fst
  have hξ_fd := ((thinSndL N).hasFDerivAt.sub (((hasGradientAt_iff_hasFDerivAt.mp
    hdh.hasGradientAt).comp z (thinFstL N).hasFDerivAt).const_mul ε)).const_mul (sgn * δ)
  have hgrad_h_fd : HasFDerivAt (fun w : ThinVec N ↦ ∇ h w.fst)
      ((TauCeti.hessianOperator h z.fst).comp (thinFstL N)) z :=
    ((hh.of_le (by simp)).contDiffAt.hasFDerivAt_gradient).comp z (thinFstL N).hasFDerivAt
  have hdir_fd : HasFDerivAt (fun w : ThinVec N ↦ rowVecToThin (-ε • ∇ h w.fst) 1)
      ((thinPairCLM N).comp ((-ε) • ((ContinuousLinearMap.inl ℝ (SpatialVec N) ℝ).comp
        ((TauCeti.hessianOperator h z.fst).comp (thinFstL N))))) z := by
    refine ((thinPairCLM N).hasFDerivAt.comp z ((hgrad_h_fd.const_smul (-ε)).prodMk
      (hasFDerivAt_const (1 : ℝ) z))).congr_of_eventuallyEq (.of_forall fun w ↦ by
      simp [thinPairCLM_apply]) |>.congr_fderiv ?_
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      thinPairCLM_apply]
    apply WithLp.ofLp_injective 2; ext1 <;> simp [rowVecToThin_apply]
  have hprod := (hasFDerivAt_const (rowVecToThin (0 : SpatialVec N) (ε * m₀)) z).add
    (hξ_fd.smul hdir_fd)
  change HasFDerivAt (fun w : ThinVec N ↦ rowVecToThin 0 (ε * m₀) + (sgn * δ * (w.snd - ε * h
    w.fst)) • rowVecToThin (-ε • ∇ h w.fst) 1) _ z at hprod
  rw [← TauCeti.fderiv_gradient, heq, hprod.fderiv, zero_add]
  rfl

/-- Eventually in `(ε, z)` near `(0, rowVecToThin x₀ 0)`, `perturbedTestFn` is `C²` at `z`. -/
theorem eventually_contDiffAt_perturbedTestFn {N : ℕ} {φ : SpatialVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ h : SpatialVec N → ℝ} (q₀ m₀ δ sgn : ℝ)
    {x₀ : SpatialVec N} (hφ : ContDiffAt ℝ 2 φ x₀) (hγ₀ : ContDiffAt ℝ 2 γ₀ x₀)
    (hβ₀ : ContDiffAt ℝ 2 β₀ x₀) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ∀ᶠ q : ℝ × ThinVec N in 𝓝 (0, rowVecToThin x₀ 0),
      ContDiffAt ℝ 2 (perturbedTestFn φ γ₀ β₀ h q₀ m₀ q.1 δ sgn) q.2 := by
  have hcore : ∀ᶠ z in 𝓝 (rowVecToThin x₀ 0), ContDiffAt ℝ 2 (perturbedCore φ γ₀ β₀ q₀) z :=
    (contDiffAt_perturbedCore q₀ hφ hγ₀ hβ₀).eventually (by simp)
  filter_upwards [continuousAt_snd.tendsto.eventually hcore] with q hq
  rw [perturbedTestFn_eq_add_pertTail]
  exact hq.add (((contDiff_pertTail hh m₀ q.1 δ sgn).of_le (by simp)).contDiffAt)

/-- Joint convergence of `∇ (perturbedTestFn ... ε δ sgn) z` as
`(ε, z) → (0, rowVecToThin x₀ 0)`. -/
theorem tendsto_gradient_perturbedTestFn {N : ℕ} {φ : SpatialVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ h : SpatialVec N → ℝ} (q₀ m₀ δ sgn : ℝ)
    {x₀ : SpatialVec N} (hφ : ContDiffAt ℝ 2 φ x₀) (hγ₀ : ContDiffAt ℝ 2 γ₀ x₀)
    (hβ₀ : ContDiffAt ℝ 2 β₀ x₀) (hh : ContDiff ℝ (⊤ : ℕ∞) h) : Tendsto
      (fun q : ℝ × ThinVec N ↦ ∇ (perturbedTestFn φ γ₀ β₀ h q₀ m₀ q.1 δ sgn) q.2)
      (𝓝 (0, rowVecToThin x₀ 0)) (𝓝 (limitLiftVec γ₀ β₀ x₀ (∇ φ x₀))) := by
  have hcore_at := contDiffAt_perturbedCore q₀ hφ hγ₀ hβ₀
  have hgrad_core : Tendsto (fun q : ℝ × ThinVec N ↦ ∇ (perturbedCore φ γ₀ β₀ q₀) q.2)
      (𝓝 (0, rowVecToThin x₀ 0)) (𝓝 (limitLiftVec γ₀ β₀ x₀ (∇ φ x₀))) := by
    rw [← gradient_perturbedCore_at q₀ hφ hγ₀ hβ₀]
    exact ((hcore_at.gradient_right (m := 0) (by norm_num)).continuousAt.comp_of_eq
      continuousAt_snd rfl).tendsto
  have hfst : Continuous fun q : ℝ × ThinVec N ↦ q.2.fst := (thinFstL N).continuous.comp
    continuous_snd
  have hsnd : Continuous fun q : ℝ × ThinVec N ↦ q.2.snd := (thinSndL N).continuous.comp
    continuous_snd
  have hdiff : Continuous fun q : ℝ × ThinVec N ↦ q.2.snd - q.1 * h q.2.fst :=
    hsnd.sub (continuous_fst.mul (hh.continuous.comp hfst))
  have hcont_tail : Continuous fun q : ℝ × ThinVec N ↦ rowVecToThin ((-(sgn * δ * (q.2.snd -
      q.1 * h q.2.fst) * q.1)) • ∇ h q.2.fst) (q.1 * m₀ + sgn * δ * (q.2.snd - q.1 * h q.2.fst)) :=
    continuous_rowVecToThin.comp ((((continuous_const.mul hdiff).mul continuous_fst).neg.smul
      ((hh.continuous_gradient (by simp)).comp hfst)).prodMk ((continuous_fst.mul
      continuous_const).add (continuous_const.mul hdiff)))
  have hgrad_tail : Tendsto (fun q : ℝ × ThinVec N ↦ ∇ (pertTail h m₀ q.1 δ sgn) q.2)
      (𝓝 (0, rowVecToThin x₀ 0)) (𝓝 0) := by
    have hlim := (hcont_tail.continuousAt (x := (0, rowVecToThin x₀ 0))).tendsto
    simp only [fst_rwt, snd_rwt, zero_mul, sub_zero, mul_zero, neg_zero, zero_smul,
      add_zero] at hlim
    rw [show rowVecToThin (0 : SpatialVec N) 0 = 0 from
      WithLp.ofLp_injective 2 (by simp [rowVecToThin_apply])] at hlim
    exact hlim.congr fun q ↦ (gradient_pertTail hh m₀ q.1 δ sgn q.2).symm
  have hev_eq : (fun q : ℝ × ThinVec N ↦ ∇ (perturbedTestFn φ γ₀ β₀ h q₀ m₀ q.1 δ sgn) q.2) =ᶠ[
      𝓝 (0, rowVecToThin x₀ 0)] fun q ↦ ∇ (perturbedCore φ γ₀ β₀ q₀) q.2 +
      ∇ (pertTail h m₀ q.1 δ sgn) q.2 := by
    filter_upwards [continuousAt_snd.tendsto.eventually ((hcore_at.eventually (by simp)).mono
      fun _ hz ↦ hz.differentiableAt (by norm_num))] with q hq
    rw [perturbedTestFn_eq_add_pertTail, TauCeti.gradient_add hq
      (((contDiff_pertTail hh m₀ q.1 δ sgn).differentiable (by simp)) q.2)]
  simpa only [add_zero] using (hgrad_core.add hgrad_tail).congr' hev_eq.symm

/-- Joint convergence of `TauCeti.hessianOperator (perturbedTestFn ... ε δ sgn) z` as
`(ε, z) → (0, rowVecToThin x₀ 0)`. -/
theorem tendsto_hessianOperator_perturbedTestFn {N : ℕ} (gMinus gPlus : SpatialVec N → ℝ)
    {φ : SpatialVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ h : SpatialVec N → ℝ}
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ)
    (q₀ m₀ δ sgn : ℝ) {x₀ : SpatialVec N} (hq₀ : q₀ = limitAuxScalar gMinus gPlus γ₀ β₀ lPlus
      lMinus x₀ + ⟪limitAuxVec gMinus gPlus γ₀ kPlus kMinus x₀, ∇ φ x₀⟫_ℝ)
    (hφ : ContDiffAt ℝ 2 φ x₀) (hγ₀ : ContDiffAt ℝ 2 γ₀ x₀) (hβ₀ : ContDiffAt ℝ 2 β₀ x₀)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) : Tendsto (fun q : ℝ × ThinVec N ↦
        TauCeti.hessianOperator (perturbedTestFn φ γ₀ β₀ h q₀ m₀ q.1 δ sgn) q.2)
      (𝓝 (0, rowVecToThin x₀ 0)) (𝓝 (thinMatrixToCLM (limitLiftMat gMinus gPlus γ₀ β₀ kPlus
        kMinus lPlus lMinus x₀ (∇ φ x₀) (spatialOpToMatrix (TauCeti.hessianOperator φ x₀))) +
        (sgn * δ) • eLastProj)) := by
  have hcore_at := contDiffAt_perturbedCore q₀ hφ hγ₀ hβ₀
  have hhess_core : Tendsto (fun q : ℝ × ThinVec N ↦ TauCeti.hessianOperator
      (perturbedCore φ γ₀ β₀ q₀) q.2) (𝓝 (0, rowVecToThin x₀ 0))
      (𝓝 (thinMatrixToCLM (limitLiftMat gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x₀ (∇ φ x₀)
        (spatialOpToMatrix (TauCeti.hessianOperator φ x₀))))) := by
    rw [← hessianOperator_perturbedCore_at gMinus gPlus kPlus kMinus lPlus lMinus q₀ hq₀ hφ hγ₀ hβ₀]
    exact ((hcore_at.contDiffAt_hessianOperator (m := 0) le_rfl).continuousAt.comp_of_eq
      continuousAt_snd rfl).tendsto
  have hfst : Continuous fun q : ℝ × ThinVec N ↦ q.2.fst := (thinFstL N).continuous.comp
    continuous_snd
  have hsnd : Continuous fun q : ℝ × ThinVec N ↦ q.2.snd := (thinSndL N).continuous.comp
    continuous_snd
  let sc : ℝ × ThinVec N → ℝ := fun q ↦ sgn * δ * (q.2.snd - q.1 * h q.2.fst)
  let H : ℝ × ThinVec N → ThinVec N →L[ℝ] ThinVec N := fun q ↦ (thinPairCLM N).comp ((-q.1) •
      ((ContinuousLinearMap.inl ℝ (SpatialVec N) ℝ).comp
        ((TauCeti.hessianOperator h q.2.fst).comp (thinFstL N))))
  let L : ℝ × ThinVec N → ThinVec N →L[ℝ] ℝ := fun q ↦ (sgn * δ) • (thinSndL N - q.1 •
      ((InnerProductSpace.toDual ℝ (SpatialVec N) (∇ h q.2.fst) : SpatialVec N →L[ℝ] ℝ).comp
        (thinFstL N)))
  let vf : ℝ × ThinVec N → ThinVec N := fun q ↦ rowVecToThin (-q.1 • ∇ h q.2.fst) (1 : ℝ)
  have hsc : Continuous sc :=
    continuous_const.mul (hsnd.sub (continuous_fst.mul (hh.continuous.comp hfst)))
  have hH : Continuous H := (continuous_const : Continuous fun _ : ℝ × ThinVec N ↦
    thinPairCLM N).clm_comp (continuous_fst.neg.smul ((continuous_const : Continuous
      fun _ : ℝ × ThinVec N ↦ ContinuousLinearMap.inl ℝ (SpatialVec N) ℝ).clm_comp
      (((hh.contDiff_hessianOperator (m := 0) (by simp)).continuous.comp hfst).clm_comp
        (continuous_const : Continuous fun _ : ℝ × ThinVec N ↦ thinFstL N))))
  have hL : Continuous L := (continuous_const : Continuous fun _ : ℝ × ThinVec N ↦ sgn * δ).smul
    ((continuous_const : Continuous fun _ : ℝ × ThinVec N ↦ thinSndL N).sub
      (continuous_fst.smul
        (((InnerProductSpace.toDual ℝ (SpatialVec N)).continuous.comp
          ((hh.continuous_gradient (by simp)).comp hfst) : Continuous fun q : ℝ × ThinVec N ↦
            (InnerProductSpace.toDual ℝ (SpatialVec N) (∇ h q.2.fst) :
              SpatialVec N →L[ℝ] ℝ)).clm_comp
          (continuous_const : Continuous fun _ : ℝ × ThinVec N ↦ thinFstL N))))
  have hv : Continuous vf := continuous_rowVecToThin.comp ((continuous_fst.neg.smul
    ((hh.continuous_gradient (by simp)).comp hfst)).prodMk
    (continuous_const : Continuous fun _ : ℝ × ThinVec N ↦ (1 : ℝ)))
  have hcont_tail : Continuous fun q : ℝ × ThinVec N ↦
      sc q • H q + ContinuousLinearMap.smulRightL ℝ (ThinVec N) (ThinVec N) (L q) (vf q) :=
    (hsc.smul hH).add ((ContinuousLinearMap.smulRightL ℝ (ThinVec N)
      (ThinVec N)).continuous₂.comp (hL.prodMk hv))
  have hhess_tail : Tendsto (fun q : ℝ × ThinVec N ↦ TauCeti.hessianOperator
      (pertTail h m₀ q.1 δ sgn) q.2) (𝓝 (0, rowVecToThin x₀ 0)) (𝓝 ((sgn * δ) • eLastProj)) := by
    have hlim := (hcont_tail.continuousAt (x := (0, rowVecToThin x₀ 0))).tendsto
    have hlim_eq : sc (0, rowVecToThin x₀ 0) • H (0, rowVecToThin x₀ 0) +
        ContinuousLinearMap.smulRightL ℝ (ThinVec N) (ThinVec N) (L (0, rowVecToThin x₀ 0))
          (vf (0, rowVecToThin x₀ 0)) = (sgn * δ) • eLastProj := by
      ext; simp [sc, H, L, vf, thinSndL, smul_smul]
    rw [hlim_eq] at hlim
    exact hlim.congr fun q ↦ by rw [hessianOperator_pertTail_eq hh m₀ q.1 δ sgn q.2]; rfl
  have hev_eq : (fun q : ℝ × ThinVec N ↦ TauCeti.hessianOperator
      (perturbedTestFn φ γ₀ β₀ h q₀ m₀ q.1 δ sgn) q.2) =ᶠ[𝓝 (0, rowVecToThin x₀ 0)]
      fun q ↦ TauCeti.hessianOperator (perturbedCore φ γ₀ β₀ q₀) q.2 +
        TauCeti.hessianOperator (pertTail h m₀ q.1 δ sgn) q.2 := by
    filter_upwards [continuousAt_snd.tendsto.eventually (hcore_at.eventually (by simp))] with q hq
    have hdt : ContDiffAt ℝ 2 (pertTail h m₀ q.1 δ sgn) q.2 :=
      ((contDiff_pertTail hh m₀ q.1 δ sgn).of_le (by simp)).contDiffAt
    have hgrad_ev : ∇ (perturbedTestFn φ γ₀ β₀ h q₀ m₀ q.1 δ sgn) =ᶠ[𝓝 q.2]
        fun z ↦ ∇ (perturbedCore φ γ₀ β₀ q₀) z + ∇ (pertTail h m₀ q.1 δ sgn) z := by
      filter_upwards [hq.eventually (by simp)] with z hz
      rw [perturbedTestFn_eq_add_pertTail, TauCeti.gradient_add (hz.differentiableAt (by norm_num))
        (((contDiff_pertTail hh m₀ q.1 δ sgn).differentiable (by simp)) z)]
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
      hgrad_ev.fderiv_eq]
    exact fderiv_add ((hq.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((hdt.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  exact (hhess_core.add hhess_tail).congr' hev_eq.symm

end PerturbedTestCalculus

/-! ### Section 2: Boundary Cancellations on `topBoundary` and `bottomBoundary` -/

section BoundaryCancellations

private lemma unified_boundary_identity {N : ℕ} (s_g : ℝ) (g : SpatialVec N → ℝ)
    (γ₀ k : SpatialVec N → SpatialVec N) (β₀ l h : SpatialVec N → ℝ)
    (q₀ m₀ ε δ sgn : ℝ) {z : ThinVec N} {γz p Wgrad : SpatialVec N} {βz Wsnd : ℝ}
    (hW : Wgrad = p - (ε * g z.fst) • (fderiv ℝ γ₀ z.fst).adjoint p + (ε * g z.fst) •
      ∇ β₀ z.fst - (sgn * δ * (ε * g z.fst - ε * h z.fst) * ε) • ∇ h z.fst)
    (hWs : Wsnd = β₀ z.fst - ⟪γ₀ z.fst, p⟫_ℝ + (ε * g z.fst) * q₀ + ε * m₀ +
      sgn * δ * (ε * g z.fst - ε * h z.fst)) :
    ⟪γz, Wgrad⟫_ℝ + s_g * Wsnd - βz = ε * (sgn * δ * (s_g * (g z.fst - h z.fst)) +
        (g z.fst * (-(s_g * ⟪fderiv ℝ γ₀ z.fst (γ₀ z.fst), p⟫_ℝ) + s_g * ⟪γ₀ z.fst, ∇ β₀ z.fst⟫_ℝ
          + ⟪k z.fst, p⟫_ℝ - l z.fst + s_g * q₀) + s_g * m₀) +
        ε * (g z.fst ^ 2 * (-⟪k z.fst, (fderiv ℝ γ₀ z.fst).adjoint p⟫_ℝ + ⟪k z.fst, ∇ β₀ z.fst⟫_ℝ) -
          sgn * δ * (g z.fst - h z.fst) * ⟪s_g • γ₀ z.fst + (ε * g z.fst) • k z.fst,
            ∇ h z.fst⟫_ℝ)) + (⟪γz - (s_g • γ₀ z.fst + (ε * g z.fst) • k z.fst), Wgrad⟫_ℝ -
        (βz - (s_g * β₀ z.fst + (ε * g z.fst) * l z.fst))) := by
  have hmain : ⟪s_g • γ₀ z.fst + (ε * g z.fst) • k z.fst, Wgrad⟫_ℝ + s_g * Wsnd -
      (s_g * β₀ z.fst + (ε * g z.fst) * l z.fst) = ε * (sgn * δ * (s_g * (g z.fst - h z.fst)) +
        (g z.fst * (-(s_g * ⟪fderiv ℝ γ₀ z.fst (γ₀ z.fst), p⟫_ℝ) + s_g * ⟪γ₀ z.fst, ∇ β₀ z.fst⟫_ℝ
          + ⟪k z.fst, p⟫_ℝ - l z.fst + s_g * q₀) + s_g * m₀) +
        ε * (g z.fst ^ 2 * (-⟪k z.fst, (fderiv ℝ γ₀ z.fst).adjoint p⟫_ℝ + ⟪k z.fst, ∇ β₀ z.fst⟫_ℝ) -
          sgn * δ * (g z.fst - h z.fst) *
            ⟪s_g • γ₀ z.fst + (ε * g z.fst) • k z.fst, ∇ h z.fst⟫_ℝ)) := by
    rw [hW, hWs]; simp only [inner_sub_right, inner_add_right, inner_add_left,
      real_inner_smul_right, real_inner_smul_left, map_smul,
      ContinuousLinearMap.adjoint_inner_right]
    ring
  have hsplit : ⟪γz, Wgrad⟫_ℝ = ⟪s_g • γ₀ z.fst + (ε * g z.fst) • k z.fst, Wgrad⟫_ℝ +
      ⟪γz - (s_g • γ₀ z.fst + (ε * g z.fst) • k z.fst), Wgrad⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel]
  linarith

private lemma boundary_pos_of_decomp {ε δ c_gap sgn gap F Qterm err Q : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hsgn : sgn = 1 ∨ sgn = -1) (hgap : c_gap ≤ gap)
    (hF : |F| < δ * c_gap / 4) (hQ : |ε * Qterm| ≤ ε * Q) (herr : |err| ≤ ε * (δ * c_gap / 4))
    (hεQ : ε * Q < δ * c_gap / 4) : 0 < sgn * (ε * (sgn * δ * gap + F + ε * Qterm) + err) := by
  obtain ⟨_, _⟩ := abs_le.mp hF.le; obtain ⟨_, _⟩ := abs_le.mp hQ; obtain ⟨_, _⟩ := abs_le.mp herr
  have hg : δ * c_gap ≤ δ * gap := mul_le_mul_of_nonneg_left hgap hδ.le
  rcases hsgn with rfl | rfl
  · nlinarith [mul_le_mul_of_nonneg_left (show δ * c_gap / 4 ≤ δ * gap + F + ε * Qterm by linarith)
      hε.le]
  · nlinarith [mul_le_mul_of_nonneg_left (show δ * c_gap / 4 ≤ δ * gap - F - ε * Qterm by linarith)
      hε.le]

private def bdyCancelF {N : ℕ} (s_g : ℝ) (g : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (k : SpatialVec N → SpatialVec N) (l : SpatialVec N → ℝ)
    (q₀ m₀ : ℝ) (x p : SpatialVec N) : ℝ :=
  g x * (-(s_g * ⟪fderiv ℝ γ₀ x (γ₀ x), p⟫_ℝ) + s_g * ⟪γ₀ x, ∇ β₀ x⟫_ℝ + ⟪k x, p⟫_ℝ -
    l x + s_g * q₀) + s_g * m₀

private lemma continuousWithinAt_bdyCancel_comb {N : ℕ} {Ω : Set (SpatialVec N)} (s_g q₀ m₀ : ℝ)
    {x₀ p₀ : SpatialVec N} {g l : SpatialVec N → ℝ} {A B C : SpatialVec N × SpatialVec N → ℝ}
    (hg : ContinuousWithinAt (fun q : SpatialVec N × SpatialVec N ↦ g q.1)
      (closure Ω ×ˢ univ) (x₀, p₀))
    (hl : ContinuousWithinAt (fun q : SpatialVec N × SpatialVec N ↦ l q.1)
      (closure Ω ×ˢ univ) (x₀, p₀))
    (hA : ContinuousWithinAt A (closure Ω ×ˢ univ) (x₀, p₀))
    (hB : ContinuousWithinAt B (closure Ω ×ˢ univ) (x₀, p₀))
    (hC : ContinuousWithinAt C (closure Ω ×ˢ univ) (x₀, p₀)) :
    ContinuousWithinAt (fun q : SpatialVec N × SpatialVec N ↦
      g q.1 * (-(s_g * A q) + s_g * B q + C q - l q.1 + s_g * q₀) + s_g * m₀)
      (closure Ω ×ˢ univ) (x₀, p₀) :=
  (hg.mul (((((hA.const_mul s_g).neg.add (hB.const_mul s_g)).add hC).sub hl).add
    continuousWithinAt_const)).add continuousWithinAt_const

private lemma continuousWithinAt_bdyCancelF {N : ℕ} {Ω : Set (SpatialVec N)} (s_g : ℝ)
    {g : SpatialVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {k : SpatialVec N → SpatialVec N} {l : SpatialVec N → ℝ} (q₀ m₀ : ℝ) {x₀ : SpatialVec N}
    (p₀ : SpatialVec N) (hx₀ : x₀ ∈ closure Ω) (hg : ContinuousOn g (closure Ω))
    (hγ₀ : ContinuousAt γ₀ x₀) (hDγ : ContinuousAt (fderiv ℝ γ₀) x₀)
    (hgradβ : ContinuousAt (∇ β₀) x₀) (hk : ContinuousOn k (closure Ω))
    (hl : ContinuousOn l (closure Ω)) : ContinuousWithinAt (fun q : SpatialVec N × SpatialVec N ↦
      bdyCancelF s_g g γ₀ β₀ k l q₀ m₀ q.1 q.2) (closure Ω ×ˢ univ) (x₀, p₀) := by
  have hfst : ContinuousWithinAt (Prod.fst : SpatialVec N × SpatialVec N → SpatialVec N)
      (closure Ω ×ˢ univ) (x₀, p₀) := continuousWithinAt_fst
  have hγ₀_w : ContinuousWithinAt (fun q : SpatialVec N × SpatialVec N ↦ γ₀ q.1)
      (closure Ω ×ˢ univ) (x₀, p₀) :=
    hγ₀.continuousWithinAt.comp hfst fun _ h ↦ h.1
  have hDγ_w : ContinuousWithinAt (fun q : SpatialVec N × SpatialVec N ↦ fderiv ℝ γ₀ q.1)
      (closure Ω ×ˢ univ) (x₀, p₀) :=
    hDγ.continuousWithinAt.comp hfst fun _ h ↦ h.1
  have hgradβ_w : ContinuousWithinAt (fun q : SpatialVec N × SpatialVec N ↦ ∇ β₀ q.1)
      (closure Ω ×ˢ univ) (x₀, p₀) :=
    ContinuousWithinAt.comp (g := ∇ β₀) hgradβ.continuousWithinAt hfst fun _ h ↦ h.1
  have hc1 : ContinuousWithinAt (fun q : SpatialVec N × SpatialVec N ↦
      ⟪fderiv ℝ γ₀ q.1 (γ₀ q.1), q.2⟫_ℝ) (closure Ω ×ˢ univ) (x₀, p₀) :=
    (hDγ_w.clm_apply hγ₀_w).inner continuousWithinAt_snd
  have hc2 : ContinuousWithinAt (fun q : SpatialVec N × SpatialVec N ↦
      ⟪γ₀ q.1, ∇ β₀ q.1⟫_ℝ) (closure Ω ×ˢ univ) (x₀, p₀) :=
    hγ₀_w.inner hgradβ_w
  have hc3 : ContinuousWithinAt (fun q : SpatialVec N × SpatialVec N ↦
      ⟪k q.1, q.2⟫_ℝ) (closure Ω ×ˢ univ) (x₀, p₀) :=
    ((hk x₀ hx₀).comp hfst fun _ h ↦ h.1).inner continuousWithinAt_snd
  exact continuousWithinAt_bdyCancel_comb s_g q₀ m₀
    ((hg x₀ hx₀).comp hfst fun _ h ↦ h.1)
    ((hl x₀ hx₀).comp hfst fun _ h ↦ h.1) hc1 hc2 hc3

private lemma exists_compact_data_bounds {N : ℕ} {Ω : Set (SpatialVec N)}
    (hbdd : Bornology.IsBounded Ω) {gMinus gPlus : SpatialVec N → ℝ} {β : ThinVec N → ℝ}
    {γPlus γMinus : ThinVec N → ThinVec N} {βPlus βMinus : ThinVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus)
    (hh : IsHeightRegularity Ω gMinus gPlus) {h : SpatialVec N → ℝ} (hh_cd : ContDiff ℝ (⊤ : ℕ∞) h)
    (p₀ : SpatialVec N) : ∃ M_g M_b : ℝ, 1 ≤ M_g ∧ M_g ≤ M_b ∧ ‖p₀‖ + 1 ≤ M_b ∧ ∀ x ∈ closure Ω,
      |gPlus x| ≤ M_g ∧ |gMinus x| ≤ M_g ∧ ‖γ₀ x‖ ≤ M_b ∧ ‖fderiv ℝ γ₀ x‖ ≤ M_b ∧
      ‖∇ β₀ x‖ ≤ M_b ∧ ‖kPlus x‖ ≤ M_b ∧ ‖kMinus x‖ ≤ M_b ∧ ‖∇ h x‖ ≤ M_b ∧ |h x| ≤ M_b := by
  rcases isBoundaryRegularity_iff.mp hbdy with ⟨_, _, _, _, _, _, hγ₀_cd, hβ₀_cd, hkP_cd, hkM_cd,
    _, _, _⟩
  rcases isHeightRegularity_iff.mp hh with ⟨hgM_cd, hgP_cd, _⟩
  obtain ⟨Uγ, hUγ_o, hK_Uγ, hγ₀_on⟩ := isContDiffOnClosure_iff.mp hγ₀_cd
  obtain ⟨Uβ, hUβ_o, hK_Uβ, hβ₀_on⟩ := isContDiffOnClosure_iff.mp hβ₀_cd
  obtain ⟨m1, hm1⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hgP_cd.continuousOn
  obtain ⟨m2, hm2⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hgM_cd.continuousOn
  obtain ⟨m3, hm3⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hγ₀_cd.continuousOn
  obtain ⟨m4, hm4⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn fun x hx ↦
    ((hγ₀_on.contDiffAt (hUγ_o.mem_nhds (hK_Uγ hx))).fderiv_right (m := 1)
      (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨m5, hm5⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn fun x hx ↦
    ((hβ₀_on.contDiffAt (hUβ_o.mem_nhds (hK_Uβ hx))).gradient_right (m := 1)
      (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨m6, hm6⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hkP_cd.continuousOn
  obtain ⟨m7, hm7⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hkM_cd.continuousOn
  obtain ⟨m8, hm8⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn
    (hh_cd.continuous_gradient (by simp)).continuousOn
  obtain ⟨m9, hm9⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn
    hh_cd.continuous.continuousOn
  let M_g : ℝ := max m1 (max m2 1)
  let M_b : ℝ := max m3 (max m4 (max m5 (max m6 (max m7 (max m8 (max m9 (max M_g (‖p₀‖ + 1))))))))
  simp only [Real.norm_eq_abs] at hm1 hm2 hm9
  refine ⟨M_g, M_b, by simp [M_g], by simp [M_b], by simp [M_b], fun x hx ↦ ⟨?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩⟩
  all_goals first
    | exact (hm1 x hx).trans (by simp [M_g]) | exact (hm2 x hx).trans (by simp [M_g])
    | exact (hm3 x hx).trans (by simp [M_b]) | exact (hm4 x hx).trans (by simp [M_b])
    | exact (hm5 x hx).trans (by simp [M_b]) | exact (hm6 x hx).trans (by simp [M_b])
    | exact (hm7 x hx).trans (by simp [M_b]) | exact (hm8 x hx).trans (by simp [M_b])
    | exact (hm9 x hx).trans (by simp [M_b])

private lemma boundary_grad_fst_norm_le {N : ℕ} {Dγ : SpatialVec N →L[ℝ] SpatialVec N}
    {p gradβ gradh : SpatialVec N} {y_snd h_val ε δ sgn M_g M_b : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hsgn : |sgn| = 1) (hMg : 0 < M_g) (hMb : M_g ≤ M_b)
    (hy : |y_snd| ≤ M_g * ε) (hh : |h_val| ≤ M_b) (hD : ‖Dγ‖ ≤ M_b) (hβ : ‖gradβ‖ ≤ M_b)
    (hgh : ‖gradh‖ ≤ M_b) (hp : ‖p‖ ≤ M_b) :
    ‖p - y_snd • Dγ.adjoint p + y_snd • gradβ - (sgn * δ * (y_snd - ε * h_val) * ε) • gradh‖ ≤
      M_b + M_g * M_b ^ 2 + M_g * M_b + δ * (M_g + M_b) * M_b := by
  have hMb0 : 0 < M_b := lt_of_lt_of_le hMg hMb
  have hy1 : |y_snd| ≤ M_g := hy.trans (mul_le_of_le_one_right hMg.le hε1)
  have hadj : ‖Dγ.adjoint p‖ ≤ M_b * M_b := (ContinuousLinearMap.le_opNorm _ _).trans
    (by rw [LinearIsometryEquiv.norm_map]; exact mul_le_mul hD hp (norm_nonneg _) (by positivity))
  have ht1 : ‖y_snd • Dγ.adjoint p‖ ≤ M_g * M_b ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul hy1 hadj (norm_nonneg _) hMg.le).trans_eq
      (by ring)
  have ht2 : ‖y_snd • gradβ‖ ≤ M_g * M_b := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hy1 hβ (norm_nonneg _) hMg.le
  have ht3 : ‖(sgn * δ * (y_snd - ε * h_val) * ε) • gradh‖ ≤ δ * (M_g + M_b) * M_b := by
    have hd : |y_snd - ε * h_val| ≤ M_g + M_b := (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_pos hε]
      exact add_le_add hy1 ((mul_le_of_le_one_left (abs_nonneg _) hε1).trans hh))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδ,
      abs_of_pos hε]
    calc δ * |y_snd - ε * h_val| * ε * ‖gradh‖ ≤ δ * (M_g + M_b) * 1 * M_b := by gcongr
      _ = δ * (M_g + M_b) * M_b := by ring
  linarith [norm_sub_le (p - y_snd • Dγ.adjoint p + y_snd • gradβ)
    ((sgn * δ * (y_snd - ε * h_val) * ε) • gradh),
    norm_add_le (p - y_snd • Dγ.adjoint p) (y_snd • gradβ), norm_sub_le p (y_snd • Dγ.adjoint p)]

private lemma boundary_Q_term_le {N : ℕ} {Dγ : SpatialVec N →L[ℝ] SpatialVec N}
    {p k γ₀ gradβ gradh : SpatialVec N} {g_val h_val ε δ sgn s_g M_g M_b : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hsgn : |sgn| = 1) (hsg : |s_g| = 1)
    (hMg : 0 < M_g) (hMb : M_g ≤ M_b) (hg : |g_val| ≤ M_g) (hh : |h_val| ≤ M_b)
    (hk : ‖k‖ ≤ M_b) (hγ : ‖γ₀‖ ≤ M_b) (hD : ‖Dγ‖ ≤ M_b) (hβ : ‖gradβ‖ ≤ M_b)
    (hgh : ‖gradh‖ ≤ M_b) (hp : ‖p‖ ≤ M_b) :
    |ε * (g_val ^ 2 * (-⟪k, Dγ.adjoint p⟫_ℝ + ⟪k, gradβ⟫_ℝ) - sgn * δ * (g_val - h_val) *
      ⟪s_g • γ₀ + (ε * g_val) • k, gradh⟫_ℝ)| ≤ ε * (M_g ^ 2 * (M_b ^ 3 + M_b ^ 2) +
      δ * (2 * M_b) * ((M_b + M_g * M_b) * M_b)) := by
  have hMb0 : 0 < M_b := lt_of_lt_of_le hMg hMb
  have hadj : ‖Dγ.adjoint p‖ ≤ M_b * M_b := (ContinuousLinearMap.le_opNorm _ _).trans
    (by rw [LinearIsometryEquiv.norm_map]; exact mul_le_mul hD hp (norm_nonneg _) (by positivity))
  have ht1 : |g_val ^ 2 * (-⟪k, Dγ.adjoint p⟫_ℝ + ⟪k, gradβ⟫_ℝ)| ≤
      M_g ^ 2 * (M_b ^ 3 + M_b ^ 2) := by
    have ha : |⟪k, Dγ.adjoint p⟫_ℝ| ≤ M_b ^ 3 := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hk hadj (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hb : |⟪k, gradβ⟫_ℝ| ≤ M_b ^ 2 := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hk hβ (norm_nonneg _) (by positivity)).trans_eq (by ring))
    rw [abs_mul, abs_pow]; exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hg 2)
      ((abs_add_le _ _).trans (by rw [abs_neg]; linarith)) (abs_nonneg _) (by positivity)
  have ht2 : |sgn * δ * (g_val - h_val) * ⟪s_g • γ₀ + (ε * g_val) • k, gradh⟫_ℝ| ≤
      δ * (2 * M_b) * ((M_b + M_g * M_b) * M_b) := by
    have hgh_b : |g_val - h_val| ≤ 2 * M_b := (abs_sub _ _).trans (by linarith [hg.trans hMb])
    have hin2 : ‖s_g • γ₀ + (ε * g_val) • k‖ ≤ M_b + M_g * M_b := (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hsg, abs_mul, abs_of_pos hε]
      nlinarith [mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hMg.le hε1).trans'
        (mul_le_mul_of_nonneg_left hg hε.le)) (norm_nonneg k)])
    rw [abs_mul, abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hgh_b hδ.le) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hin2 hgh (norm_nonneg _) (by positivity))) (abs_nonneg _) (by positivity)
  rw [abs_mul, abs_of_pos hε]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ht1 ht2)) hε.le

private lemma exists_pos_lt6 (a b c d e f : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    ∃ r > 0, r < a ∧ r < b ∧ r < c ∧ r < d ∧ r < e ∧ r < f := by
  let r := min a (min b (min c (min d (min e f)))) / 2
  have hr : r < min a (min b (min c (min d (min e f)))) := half_lt_self (by positivity)
  simp only [lt_min_iff] at hr
  exact ⟨r, by positivity, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩

private lemma abs_snd_le_of_mem_closure_thinDomain {N : ℕ} {Ω : Set (SpatialVec N)}
    {gMinus gPlus : SpatialVec N → ℝ} (hgM : ContinuousOn gMinus (closure Ω))
    (hgP : ContinuousOn gPlus (closure Ω)) (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x)
    {ε M_g : ℝ} (hε : 0 < ε) {z : ThinVec N} (hz : z ∈ closure (thinDomain Ω gMinus gPlus ε))
    (hm : |gMinus z.fst| ≤ M_g) (hp : |gPlus z.fst| ≤ M_g) : |z.snd| ≤ M_g * ε := by
  rw [closure_thinDomain_eq hgM hgP hlt hε] at hz
  obtain ⟨hm1, _⟩ := abs_le.mp hm; obtain ⟨_, hp2⟩ := abs_le.mp hp
  exact abs_le.mpr ⟨by nlinarith [hz.2.1, hε], by nlinarith [hz.2.2, hε]⟩

/-- Strict oblique boundary sign cancellations on `topBoundary` and `bottomBoundary` near `x₀`
for `sgn ∈ {1, -1}` and `δ > 0`. -/
theorem exists_perturbedTestFn_boundary_sign {N : ℕ} {Ω : Set (SpatialVec N)}
    (hbdd : Bornology.IsBounded Ω) {gMinus gPlus : SpatialVec N → ℝ} {β : ThinVec N → ℝ}
    {γPlus γMinus : ThinVec N → ThinVec N} {βPlus βMinus : ThinVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus)
    (hh : IsHeightRegularity Ω gMinus gPlus) {h : SpatialVec N → ℝ} (hh_cd : ContDiff ℝ (⊤ : ℕ∞) h)
    (hh_sep : ∀ x ∈ closure Ω, gMinus x < h x ∧ h x < gPlus x) {φ : SpatialVec N → ℝ}
    {x₀ : SpatialVec N} (hx₀ : x₀ ∈ closure Ω) (hφ : ContDiffAt ℝ 2 φ x₀) {δ sgn : ℝ}
    (hδ : 0 < δ) (hsgn : sgn = 1 ∨ sgn = -1) (q₀ m₀ : ℝ)
    (hq₀ : q₀ = limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x₀ +
      ⟪limitAuxVec gMinus gPlus γ₀ kPlus kMinus x₀, ∇ φ x₀⟫_ℝ)
    (hm₀ : m₀ = -((gPlus x₀ * gMinus x₀) / (gPlus x₀ - gMinus x₀)) *
      ((lPlus x₀ + lMinus x₀) - ⟪kPlus x₀ + kMinus x₀, ∇ φ x₀⟫_ℝ)) :
    ∃ r > 0, ∃ ε_b > 0, ∀ ε ∈ Ioo 0 ε_b, ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε),
      z.fst ∈ Metric.closedBall x₀ r →
        (z ∈ topBoundary Ω gPlus ε →
          0 < sgn * (⟪γPlus z, ∇ (perturbedTestFn φ γ₀ β₀ h q₀ m₀ ε δ sgn) z⟫_ℝ - βPlus z)) ∧
        (z ∈ bottomBoundary Ω gMinus ε →
          0 < sgn * (⟪γMinus z, ∇ (perturbedTestFn φ γ₀ β₀ h q₀ m₀ ε δ sgn) z⟫_ℝ - βMinus z)) := by
  let p₀ := ∇ φ x₀
  rcases isBoundaryRegularity_iff.mp hbdy with
    ⟨_, _, _, _, _, hγ_snd, hγ₀_cd, hβ₀_cd, hkP_cd, hkM_cd, hlP_c, hlM_c, hexp⟩
  rcases isHeightRegularity_iff.mp hh with ⟨hgM_cd, hgP_cd, hlt⟩
  obtain ⟨Uγ, hUγ_o, hK_Uγ, hγ₀_on⟩ := isContDiffOnClosure_iff.mp hγ₀_cd
  obtain ⟨Uβ, hUβ_o, hK_Uβ, hβ₀_on⟩ := isContDiffOnClosure_iff.mp hβ₀_cd
  obtain ⟨ε_prod, hε_prod, hsub_prod⟩ := exists_pos_closure_thinDomain_subset_prod hbdd
    hgM_cd.continuousOn hgP_cd.continuousOn hlt
  obtain ⟨M_g, M_b, _, hMg_Mb, hp₀_Mb, hcb⟩ := exists_compact_data_bounds hbdd hbdy hh hh_cd p₀
  have hMg : 0 < M_g := by linarith
  have hMb : 0 < M_b := lt_of_lt_of_le hMg hMg_Mb
  let c_gap : ℝ := min (gPlus x₀ - h x₀) (h x₀ - gMinus x₀) / 2
  have hc_gap : 0 < c_gap :=
    half_pos (lt_min (sub_pos.mpr (hh_sep x₀ hx₀).2) (sub_pos.mpr (hh_sep x₀ hx₀).1))
  have hc_gap_lt : c_gap < gPlus x₀ - h x₀ ∧ c_gap < h x₀ - gMinus x₀ := by
    have h1 := min_le_left (gPlus x₀ - h x₀) (h x₀ - gMinus x₀)
    have h2 := min_le_right (gPlus x₀ - h x₀) (h x₀ - gMinus x₀)
    exact ⟨by dsimp [c_gap]; linarith [sub_pos.mpr (hh_sep x₀ hx₀).2],
      by dsimp [c_gap]; linarith [sub_pos.mpr (hh_sep x₀ hx₀).1]⟩
  have hD_ne : gPlus x₀ - gMinus x₀ ≠ 0 := sub_ne_zero.mpr (hlt x₀ hx₀).ne'
  have hFtop0 : bdyCancelF 1 gPlus γ₀ β₀ kPlus lPlus q₀ m₀ x₀ p₀ = 0 := by
    dsimp [bdyCancelF]; rw [hq₀, hm₀, limitAuxScalar_apply, limitAuxVec_apply]
    simp only [one_mul, inner_sub_left, real_inner_smul_left, inner_add_left]
    field_simp [hD_ne]; ring
  have hFbot0 : bdyCancelF (-1) gMinus γ₀ β₀ kMinus lMinus q₀ m₀ x₀ p₀ = 0 := by
    dsimp [bdyCancelF]; rw [hq₀, hm₀, limitAuxScalar_apply, limitAuxVec_apply]
    simp only [inner_sub_left, real_inner_smul_left, inner_add_left]; field_simp [hD_ne]; ring
  have hDγ_at := ((hγ₀_on.contDiffAt (hUγ_o.mem_nhds (hK_Uγ hx₀))).fderiv_right (m := 1)
    (by norm_num)).continuousAt
  have hgradβ_at := ((hβ₀_on.contDiffAt (hUβ_o.mem_nhds (hK_Uβ hx₀))).gradient_right (m := 1)
    (by norm_num)).continuousAt
  have hγ₀_at := (hγ₀_on.contDiffAt (hUγ_o.mem_nhds (hK_Uγ hx₀))).continuousAt
  obtain ⟨r_t, hr_t, hFt_ball⟩ := Metric.continuousWithinAt_iff.mp
    (continuousWithinAt_bdyCancelF 1 q₀ m₀ p₀ hx₀ hgP_cd.continuousOn hγ₀_at hDγ_at hgradβ_at
      hkP_cd.continuousOn hlP_c) (δ * c_gap / 4) (by positivity)
  obtain ⟨r_b, hr_b, hFb_ball⟩ := Metric.continuousWithinAt_iff.mp
    (continuousWithinAt_bdyCancelF (-1) q₀ m₀ p₀ hx₀ hgM_cd.continuousOn hγ₀_at hDγ_at hgradβ_at
      hkM_cd.continuousOn hlM_c) (δ * c_gap / 4) (by positivity)
  obtain ⟨r_gap, hr_gap, hgap_ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((((hgP_cd.continuousOn x₀ hx₀).sub hh_cd.continuous.continuousWithinAt).eventually
        (Ici_mem_nhds hc_gap_lt.1)).and ((hh_cd.continuous.continuousWithinAt.sub
      (hgM_cd.continuousOn x₀ hx₀)).eventually (Ici_mem_nhds hc_gap_lt.2))))
  obtain ⟨r_φ, hr_φ, hφ_ball⟩ := Metric.continuousAt_iff.mp
    (hφ.gradient_right (m := 1) (by norm_num)).continuousAt (min (min r_t r_b) 1) (by positivity)
  obtain ⟨r_dφ, hr_dφ, hdφ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((hφ.eventually (by simp)).mono fun _ hx ↦ hx.differentiableAt (by norm_num))
  obtain ⟨r_open, hr_open, hopen_sub⟩ := Metric.isOpen_iff.mp
    (hUγ_o.inter hUβ_o) x₀ ⟨hK_Uγ hx₀, hK_Uβ hx₀⟩
  obtain ⟨r, hr, hr_g, hr_t, hr_b, hr_φ, hr_dφ, hr_o⟩ := exists_pos_lt6 r_gap r_t r_b (r_φ / 2)
    (r_dφ / 2) r_open hr_gap hr_t hr_b (by positivity) (by positivity) hr_open
  obtain ⟨C_W, hCW_eq⟩ : ∃ x, x = M_b + M_g * M_b ^ 2 + M_g * M_b + δ * (M_g + M_b) * M_b :=
    ⟨_, rfl⟩
  have hCW_nn : 0 ≤ C_W := by
    rw [hCW_eq]
    linarith [hMb, hMg, hδ, mul_nonneg hMg.le (sq_nonneg M_b), mul_nonneg hMg.le hMb.le,
      mul_nonneg (mul_nonneg hδ.le (add_nonneg hMg.le hMb.le)) hMb.le]
  let η : ℝ := (δ * c_gap) / (4 * M_g * (C_W + 1))
  have hη : 0 < η := by positivity
  have hη_eq : η * M_g * (C_W + 1) = δ * c_gap / 4 := by
    dsimp [η]; field_simp [hMg.ne', (show C_W + 1 ≠ 0 by positivity)]
  obtain ⟨δ_η, hδη, hexp_η⟩ := hexp η hη
  obtain ⟨Q, hQ_eq⟩ : ∃ x, x = M_g ^ 2 * (M_b ^ 3 + M_b ^ 2) +
      δ * (2 * M_b) * ((M_b + M_g * M_b) * M_b) := ⟨_, rfl⟩
  have hQ_nn : 0 ≤ Q := by rw [hQ_eq]; positivity
  obtain ⟨ε_b, hε_b, hε_pr, hε_δη, hε_φ, hε_dφ, hε_Q, hε_one⟩ := exists_pos_lt6 ε_prod (δ_η / M_g)
    (r_φ / (2 * M_g * M_b)) (r_dφ / (2 * M_g * M_b)) ((δ * c_gap) / (4 * (Q + 1))) 1
    hε_prod (by positivity) (by positivity) (by positivity) (by positivity) zero_lt_one
  refine ⟨r, hr, ε_b, hε_b, fun ε hε z hz hzx ↦ ?_⟩
  have hz_prod := hsub_prod ε ⟨hε.1, hε.2.trans hε_pr⟩ hz
  obtain ⟨hx_cl, hy_Icc⟩ := mem_thinProd_iff.mp hz_prod
  obtain ⟨hgP_b, hgM_b, hγ_b, hD_b, hβ_b, hkP_b, hkM_b, hgradh_b, hh_b⟩ := hcb z.fst hx_cl
  obtain ⟨hgap1, hgap2⟩ := hgap_ball ((Metric.mem_closedBall.mp hzx).trans_lt hr_g) hx_cl
  have hx_open := hopen_sub ((Metric.mem_closedBall.mp hzx).trans_lt hr_o)
  have hγ_d := (hγ₀_on.contDiffAt (hUγ_o.mem_nhds hx_open.1)).differentiableAt (by norm_num)
  have hβ_d := (hβ₀_on.contDiffAt (hUβ_o.mem_nhds hx_open.2)).differentiableAt (by norm_num)
  have hy_le := abs_snd_le_of_mem_closure_thinDomain hgM_cd.continuousOn hgP_cd.continuousOn hlt
    hε.1 hz hgM_b hgP_b
  have hpull_dist : dist (z.fst - z.snd • γ₀ z.fst) x₀ ≤ dist z.fst x₀ + |z.snd| * ‖γ₀ z.fst‖ := by
    rw [dist_eq_norm, dist_eq_norm, show z.fst - z.snd • γ₀ z.fst - x₀ =
      (z.fst - x₀) - z.snd • γ₀ z.fst from sub_right_comm _ _ _, ← Real.norm_eq_abs, ← norm_smul]
    exact norm_sub_le _ _
  have hpull_φ : dist (z.fst - z.snd • γ₀ z.fst) x₀ < r_φ ∧
      dist (z.fst - z.snd • γ₀ z.fst) x₀ < r_dφ := by
    have hsm : |z.snd| * ‖γ₀ z.fst‖ ≤ M_g * M_b * ε := by
      have hm := mul_le_mul hy_le hγ_b (norm_nonneg _) (mul_nonneg hMg.le hε.1.le); linarith
    have h1 : M_g * M_b * ε < r_φ / 2 := (mul_lt_mul_of_pos_left (hε.2.trans hε_φ)
      (by positivity)).trans_eq (by field_simp [hMg.ne', hMb.ne'])
    have h2 : M_g * M_b * ε < r_dφ / 2 := (mul_lt_mul_of_pos_left (hε.2.trans hε_dφ)
      (by positivity)).trans_eq (by field_simp [hMg.ne', hMb.ne'])
    have hdz := Metric.mem_closedBall.mp hzx; exact ⟨by linarith, by linarith⟩
  have hφ_d : DifferentiableAt ℝ φ (z.fst - z.snd • γ₀ z.fst) := hdφ_ball hpull_φ.2
  have hp_close := hφ_ball hpull_φ.1
  have hp_b : ‖∇ φ (z.fst - z.snd • γ₀ z.fst)‖ ≤ M_b := by
    have := norm_le_norm_add_norm_sub' (∇ φ (z.fst - z.snd • γ₀ z.fst)) (∇ φ x₀)
    rw [← dist_eq_norm] at this; linarith [hp₀_Mb, hp_close.trans_le (min_le_right (min r_t r_b) 1)]
  have hq_dist : dist (z.fst, ∇ φ (z.fst - z.snd • γ₀ z.fst)) (x₀, p₀) < r_t ∧
      dist (z.fst, ∇ φ (z.fst - z.snd • γ₀ z.fst)) (x₀, p₀) < r_b := by
    have hdz := Metric.mem_closedBall.mp hzx; simp only [Prod.dist_eq, max_lt_iff]
    exact ⟨⟨hdz.trans_lt hr_t, hp_close.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩,
      ⟨hdz.trans_lt hr_b, hp_close.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩⟩
  have hgrad_W := gradient_perturbedTestFn_of_diff q₀ m₀ ε δ sgn hφ_d hγ_d hβ_d hh_cd
  have hε_le1 : ε ≤ 1 := (hε.2.trans hε_one).le
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hW_norm : ‖(∇ (perturbedTestFn φ γ₀ β₀ h q₀ m₀ ε δ sgn) z).fst‖ ≤ C_W := by
    rw [hgrad_W, fst_rwt, hCW_eq]
    exact boundary_grad_fst_norm_le hε.1 hε_le1 hδ hsgn_abs hMg hMg_Mb
      hy_le hh_b hD_b hβ_b hgradh_b hp_b
  have hη_z := hexp_η z.fst hx_cl z.snd hy_Icc ((hy_le.trans_lt (mul_lt_mul_of_pos_left
    (hε.2.trans hε_δη) hMg)).trans_eq (mul_div_cancel₀ _ hMg.ne'))
  rw [show rowVecToThin z.fst z.snd = z from
    WithLp.ofLp_injective 2 (by simp [rowVecToThin_apply]; rfl)] at hη_z
  have hQ_nn : 0 ≤ Q := by rw [hQ_eq]; positivity
  have hεQ_lt : ε * Q < δ * c_gap / 4 := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one : Q ≤ Q + 1) hε.1.le).trans_lt
    ((mul_lt_mul_of_pos_right (hε.2.trans hε_Q) (by positivity)).trans_eq
      (by field_simp [(show Q + 1 ≠ 0 by positivity)]))
  have hbranch : ∀ (s_g : ℝ) (g : SpatialVec N → ℝ) (k : SpatialVec N → SpatialVec N)
      (l : SpatialVec N → ℝ) (γbd : ThinVec N → ThinVec N) (βbd : ThinVec N → ℝ),
      |s_g| = 1 → z.snd = ε * g z.fst → (γbd z).snd = s_g → c_gap ≤ s_g * (g z.fst - h z.fst) →
      |g z.fst| ≤ M_g → ‖k z.fst‖ ≤ M_b → |bdyCancelF s_g g γ₀ β₀ k l q₀ m₀ z.fst
        (∇ φ (z.fst - z.snd • γ₀ z.fst))| < δ * c_gap / 4 →
      ‖(γbd z).fst - (s_g • γ₀ z.fst + (ε * g z.fst) • k z.fst)‖ ≤ η * |ε * g z.fst| →
      |βbd z - (s_g * β₀ z.fst + (ε * g z.fst) * l z.fst)| ≤ η * |ε * g z.fst| →
      0 < sgn * (⟪γbd z, ∇ (perturbedTestFn φ γ₀ β₀ h q₀ m₀ ε δ sgn) z⟫_ℝ - βbd z) := by
    intro s_g g k l γbd βbd hsg hy_eq hγs hgap hg_b hk_b hF1 hηγ hηβ
    have hp_bg : ‖∇ φ (z.fst - (ε * g z.fst) • γ₀ z.fst)‖ ≤ M_b := by rwa [← hy_eq]
    have hF1g : |bdyCancelF s_g g γ₀ β₀ k l q₀ m₀ z.fst
        (∇ φ (z.fst - (ε * g z.fst) • γ₀ z.fst))| < δ * c_gap / 4 := by rwa [← hy_eq]
    have hWf : (∇ (perturbedTestFn φ γ₀ β₀ h q₀ m₀ ε δ sgn) z).fst =
        ∇ φ (z.fst - (ε * g z.fst) • γ₀ z.fst) -
          (ε * g z.fst) • (fderiv ℝ γ₀ z.fst).adjoint (∇ φ (z.fst - (ε * g z.fst) • γ₀ z.fst)) +
          (ε * g z.fst) • ∇ β₀ z.fst -
          (sgn * δ * (ε * g z.fst - ε * h z.fst) * ε) • ∇ h z.fst := by
      rw [hgrad_W, fst_rwt, hy_eq]
    have hWs : (∇ (perturbedTestFn φ γ₀ β₀ h q₀ m₀ ε δ sgn) z).snd =
        β₀ z.fst - ⟪γ₀ z.fst, ∇ φ (z.fst - (ε * g z.fst) • γ₀ z.fst)⟫_ℝ +
          (ε * g z.fst) * q₀ + ε * m₀ + sgn * δ * (ε * g z.fst - ε * h z.fst) := by
      rw [hgrad_W, snd_rwt, hy_eq]
    have hin : ⟪γbd z, ∇ (perturbedTestFn φ γ₀ β₀ h q₀ m₀ ε δ sgn) z⟫_ℝ - βbd z =
        ⟪(γbd z).fst, (∇ (perturbedTestFn φ γ₀ β₀ h q₀ m₀ ε δ sgn) z).fst⟫_ℝ +
          s_g * (∇ (perturbedTestFn φ γ₀ β₀ h q₀ m₀ ε δ sgn) z).snd - βbd z := by
      simp only [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
      change ⟪(γbd z).fst, (∇ (perturbedTestFn φ γ₀ β₀ h q₀ m₀ ε δ sgn) z).fst⟫_ℝ +
        (∇ (perturbedTestFn φ γ₀ β₀ h q₀ m₀ ε δ sgn) z).snd * (γbd z).snd - βbd z = _
      rw [hγs]; ring
    rw [hin, unified_boundary_identity s_g g γ₀ k β₀ l h q₀ m₀ ε δ sgn hWf hWs]
    have herr1 : |⟪(γbd z).fst - (s_g • γ₀ z.fst + (ε * g z.fst) • k z.fst),
        (∇ (perturbedTestFn φ γ₀ β₀ h q₀ m₀ ε δ sgn) z).fst⟫_ℝ -
        (βbd z - (s_g * β₀ z.fst + (ε * g z.fst) * l z.fst))| ≤ ε * (δ * c_gap / 4) := by
      have h1 := (abs_real_inner_le_norm _ _).trans (mul_le_mul hηγ hW_norm (norm_nonneg _)
        (by positivity))
      rw [abs_mul, abs_of_pos hε.1] at h1 hηβ
      have hmg : η * (ε * |g z.fst|) * (C_W + 1) ≤ ε * (η * M_g * (C_W + 1)) := by
        calc η * (ε * |g z.fst|) * (C_W + 1)
            ≤ η * (ε * M_g) * (C_W + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hg_b hε.1.le) hη.le) (by positivity)
          _ = ε * (η * M_g * (C_W + 1)) := by ring
      calc _ ≤ η * (ε * |g z.fst|) * C_W + η * (ε * |g z.fst|) :=
            (abs_sub _ _).trans (add_le_add h1 hηβ)
        _ = η * (ε * |g z.fst|) * (C_W + 1) := by ring
        _ ≤ ε * (η * M_g * (C_W + 1)) := hmg
        _ = ε * (δ * c_gap / 4) := by rw [hη_eq]
    have hQterm : |ε * (g z.fst ^ 2 * (-⟪k z.fst, (fderiv ℝ γ₀ z.fst).adjoint
        (∇ φ (z.fst - (ε * g z.fst) • γ₀ z.fst))⟫_ℝ + ⟪k z.fst, ∇ β₀ z.fst⟫_ℝ) -
        sgn * δ * (g z.fst - h z.fst) * ⟪s_g • γ₀ z.fst + (ε * g z.fst) • k z.fst,
          ∇ h z.fst⟫_ℝ)| ≤ ε * Q := by
      rw [hQ_eq]
      exact boundary_Q_term_le hε.1 hε_le1 hδ hsgn_abs hsg hMg hMg_Mb hg_b hh_b hk_b hγ_b
        hD_b hβ_b hgradh_b hp_bg
    exact boundary_pos_of_decomp hε.1 hδ hsgn hgap hF1g hQterm herr1 hεQ_lt
  refine ⟨fun hzT ↦ ?_, fun hzB ↦ ?_⟩
  · have hy_eq := (mem_topBoundary_iff.mp hzT).2
    refine hbranch 1 gPlus kPlus lPlus γPlus βPlus abs_one hy_eq (hγ_snd z hz_prod).1
      (by dsimp [Pi.sub_apply] at hgap1; linarith) hgP_b hkP_b (by
        simpa only [Real.dist_eq, hFtop0, sub_zero] using hFt_ball (x := (z.fst,
          ∇ φ (z.fst - z.snd • γ₀ z.fst))) ⟨hx_cl, mem_univ _⟩ hq_dist.1)
      (by simpa only [one_smul, hy_eq] using hη_z.1)
      (by simpa only [one_mul, hy_eq] using hη_z.2.2.1)
  · have hy_eq := (mem_bottomBoundary_iff.mp hzB).2
    refine hbranch (-1) gMinus kMinus lMinus γMinus βMinus (by norm_num) hy_eq (hγ_snd z hz_prod).2
      (by dsimp [Pi.sub_apply] at hgap2; linarith) hgM_b hkM_b (by
        simpa only [Real.dist_eq, hFbot0, sub_zero] using hFb_ball (x := (z.fst,
          ∇ φ (z.fst - z.snd • γ₀ z.fst))) ⟨hx_cl, mem_univ _⟩ hq_dist.2)
      (by simpa only [neg_one_smul, hy_eq] using hη_z.2.1)
      (by simpa only [neg_one_mul, hy_eq] using hη_z.2.2.2)

end BoundaryCancellations

/-! ### Section 3: Main Theorem `[BBI2, Theorem 4.1]` -/

section HalfRelaxedViscosityTheorem

private lemma quartic_shift_props {N : ℕ} (φ : SpatialVec N → ℝ) (x₀ : SpatialVec N) (s : ℝ)
    (hφ : ContDiffAt ℝ 2 φ x₀) : ContDiffAt ℝ 2 (fun x ↦ φ x + s * ‖x - x₀‖ ^ 4) x₀ ∧
      ∇ (fun x ↦ φ x + s * ‖x - x₀‖ ^ 4) x₀ = ∇ φ x₀ ∧
      TauCeti.hessianOperator (fun x ↦ φ x + s * ‖x - x₀‖ ^ 4) x₀ =
        TauCeti.hessianOperator φ x₀ := by
  let q : SpatialVec N → ℝ := fun x ↦ ‖x - x₀‖ ^ 4
  let φt : SpatialVec N → ℝ := fun x ↦ φ x + s * q x
  have hq_eq : q = fun x : SpatialVec N ↦ ⟪x - x₀, x - x₀⟫_ℝ ^ 2 :=
    funext fun x ↦ by dsimp [q]; rw [real_inner_self_eq_norm_sq]; ring
  have hid : ContDiff ℝ (⊤ : ℕ∞) (fun x : SpatialVec N ↦ x - x₀) :=
    (contDiff_id (𝕜 := ℝ) (E := SpatialVec N) (n := (⊤ : ℕ∞))).sub contDiff_const
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q := by rw [hq_eq]; exact (hid.inner ℝ hid).pow 2
  have hgrad_q : ∀ x : SpatialVec N, ∇ q x = (4 * ⟪x - x₀, x - x₀⟫_ℝ) • (x - x₀) := fun x ↦ by
    have hd : HasFDerivAt (fun y : SpatialVec N ↦ y - x₀) (ContinuousLinearMap.id ℝ _) x :=
      ((hasFDerivAt_id x).sub (hasFDerivAt_const x₀ x)).congr_fderiv (by simp)
    have hfd : HasFDerivAt q (InnerProductSpace.toDual ℝ (SpatialVec N)
        ((4 * ⟪x - x₀, x - x₀⟫_ℝ) • (x - x₀))) x := by
      rw [hq_eq]; refine (HasFDerivAt.pow (HasFDerivAt.inner ℝ hd hd) 2).congr_fderiv ?_
      ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul, real_inner_smul_left]
      rw [real_inner_comm v (x - x₀)]; ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hq0_grad : ∇ q x₀ = 0 := by rw [hgrad_q, sub_self, smul_zero]
  have hq0_hess : TauCeti.hessianOperator q x₀ = 0 := by
    have hd : HasFDerivAt (fun y : SpatialVec N ↦ y - x₀)
        (ContinuousLinearMap.id ℝ (SpatialVec N)) x₀ :=
      ((hasFDerivAt_id x₀).sub (hasFDerivAt_const x₀ x₀)).congr_fderiv (by simp)
    have h4 : HasFDerivAt (fun y : SpatialVec N ↦ (4 : ℝ) * ⟪y - x₀, y - x₀⟫_ℝ) _ x₀ :=
      (HasFDerivAt.inner ℝ hd hd).const_mul (4 : ℝ)
    have hsm : HasFDerivAt (fun y : SpatialVec N ↦ ((4 : ℝ) * ⟪y - x₀, y - x₀⟫_ℝ) • (y - x₀)) 0
        x₀ := (h4.smul (𝕜' := ℝ) hd).congr_fderiv (by ext v; simp [sub_self])
    rw [← TauCeti.fderiv_gradient, show ∇ q = fun y ↦ (4 * ⟪y - x₀, y - x₀⟫_ℝ) • (y - x₀) from
      funext hgrad_q, hsm.fderiv]
  have hq_le : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by decide
  have hsq_cd : ContDiff ℝ 2 (fun x ↦ s * q x) := contDiff_const.mul (hq_cd.of_le hq_le)
  have hgrad_ev : ∇ φt =ᶠ[𝓝 x₀] (∇ φ + s • ∇ q) := by
    filter_upwards [hφ.eventually (by simp)] with y hy
    change ∇ (φ + fun x ↦ s * q x) y = ∇ φ y + s • ∇ q y
    rw [TauCeti.gradient_add (hy.differentiableAt (by norm_num))
      ((hsq_cd.differentiable (by simp)) y), show (fun x ↦ s * q x) = s • q from rfl,
      TauCeti.gradient_const_smul, conj_trivial]
  refine ⟨hφ.add hsq_cd.contDiffAt, by simpa [hq0_grad] using hgrad_ev.eq_of_nhds, ?_⟩
  have hdq := ((hq_cd.of_le hq_le).contDiffAt (x := x₀) |>.gradient_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero
  have hdφ := (hφ.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad_ev.fderiv_eq,
    fderiv_add hdφ (hdq.const_smul s), fderiv_const_smul hdq s, TauCeti.fderiv_gradient q x₀,
    hq0_hess, smul_zero, add_zero]

private lemma continuousAt_perturbedTestFn_prod {N : ℕ} {φ₁ : SpatialVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ h : SpatialVec N → ℝ} (q₀ m₀ δ sgn : ℝ)
    {ε : ℝ} {z : ThinVec N} (hφ : ContinuousAt φ₁ (z.fst - z.snd • γ₀ z.fst))
    (hγ : ContinuousAt γ₀ z.fst) (hβ : ContinuousAt β₀ z.fst) (hh : Continuous h) :
    ContinuousAt (fun q : ℝ × ThinVec N ↦ perturbedTestFn φ₁ γ₀ β₀ h q₀ m₀ q.1 δ sgn q.2)
      (ε, z) := by
  have hfst_c : ContinuousAt (fun q : ℝ × ThinVec N ↦ q.2.fst) (ε, z) :=
    (thinFstL N).continuous.continuousAt.comp continuousAt_snd
  have hsnd_c : ContinuousAt (fun q : ℝ × ThinVec N ↦ q.2.snd) (ε, z) :=
    (thinSndL N).continuous.continuousAt.comp continuousAt_snd
  have htail_sq : ContinuousAt (fun q : ℝ × ThinVec N ↦ (q.2.snd - q.1 * h q.2.fst) ^ 2) (ε, z) :=
    (hsnd_c.sub (continuousAt_fst.mul (hh.continuousAt.comp_of_eq hfst_c rfl))).pow 2
  simp only [perturbedTestFn_def, perturbedCore_def]
  exact ((((hφ.comp_of_eq (hfst_c.sub (hsnd_c.smul (hγ.comp_of_eq hfst_c rfl))) rfl).add
    (hsnd_c.mul (hβ.comp_of_eq hfst_c rfl))).add (((hsnd_c.pow 2).div_const 2).mul
    continuousAt_const)).add ((continuousAt_fst.mul continuousAt_const).mul hsnd_c)).add
    (continuousAt_const.mul htail_sq)

private lemma perturbedTestFn_continuous_and_lim {N : ℕ} {Ω : Set (SpatialVec N)}
    (hbdd : Bornology.IsBounded Ω) {gMinus gPlus : SpatialVec N → ℝ} {β : ThinVec N → ℝ}
    {γPlus γMinus : ThinVec N → ThinVec N} {βPlus βMinus : ThinVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus)
    (hh : IsHeightRegularity Ω gMinus gPlus) {h : SpatialVec N → ℝ} (hh_cd : ContDiff ℝ (⊤ : ℕ∞) h)
    {φ₁ : SpatialVec N → ℝ} {x₀ : SpatialVec N} {r_φ : ℝ} (hr_φ : 0 < r_φ)
    (hφ_ball : ∀ x ∈ ball x₀ r_φ, ContDiffAt ℝ 2 φ₁ x) (q₀ m₀ δ sgn : ℝ) : ∃ r > 0, ∃ ε_loc > 0,
      (∀ ε ∈ Ioo 0 ε_loc, ContinuousOn (perturbedTestFn φ₁ γ₀ β₀ h q₀ m₀ ε δ sgn)
        (closure (thinDomain Ω gMinus gPlus ε) ∩ {z : ThinVec N | z.fst ∈ closedBall x₀ r})) ∧
      (∀ x ∈ closure Ω ∩ closedBall x₀ r, Tendsto (fun q : ℝ × ThinVec N ↦
        perturbedTestFn φ₁ γ₀ β₀ h q₀ m₀ q.1 δ sgn q.2) (𝓝 (0, rowVecToThin x 0)) (𝓝 (φ₁ x))) := by
  rcases isBoundaryRegularity_iff.mp hbdy with ⟨_, _, _, _, _, _, hγ₀_cd, hβ₀_cd, _, _, _, _, _⟩
  rcases isHeightRegularity_iff.mp hh with ⟨hgM_cd, hgP_cd, hlt⟩
  obtain ⟨Uγ, hUγ_o, hK_Uγ, hγ₀_on⟩ := isContDiffOnClosure_iff.mp hγ₀_cd
  obtain ⟨Uβ, hUβ_o, hK_Uβ, hβ₀_on⟩ := isContDiffOnClosure_iff.mp hβ₀_cd
  obtain ⟨M_g, M_b, _, hMg_Mb, _, hcb⟩ := exists_compact_data_bounds hbdd hbdy hh hh_cd
    (0 : SpatialVec N)
  have hMg : 0 < M_g := by linarith
  have hMb : 0 < M_b := lt_of_lt_of_le hMg hMg_Mb
  refine ⟨r_φ / 4, by positivity, r_φ / (2 * M_g * M_b), by positivity,
    fun ε hε z ⟨hz_cl, hz_b⟩ ↦ ?_, fun x ⟨hx_cl, hx_b⟩ ↦ ?_⟩
  · have hz_xcl := (closure_thinDomain_eq hgM_cd.continuousOn hgP_cd.continuousOn hlt hε.1 ▸
      hz_cl).1
    have hy_le := abs_snd_le_of_mem_closure_thinDomain hgM_cd.continuousOn hgP_cd.continuousOn hlt
      hε.1 hz_cl (hcb z.fst hz_xcl).2.1 (hcb z.fst hz_xcl).1
    have hpull_mem : z.fst - z.snd • γ₀ z.fst ∈ ball x₀ r_φ := by
      rw [mem_ball, dist_eq_norm, show z.fst - z.snd • γ₀ z.fst - x₀ =
        (z.fst - x₀) - z.snd • γ₀ z.fst from sub_right_comm _ _ _]
      have h1 : ‖z.fst - x₀‖ ≤ r_φ / 4 := by simpa [dist_eq_norm] using hz_b
      have h2 : ‖z.snd • γ₀ z.fst‖ < r_φ / 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        have hm := mul_le_mul hy_le (hcb z.fst hz_xcl).2.2.1 (norm_nonneg _)
          (mul_nonneg hMg.le hε.1.le)
        exact (hm.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hε.2 hMg) hMb)).trans_eq
          (by field_simp [hMg.ne', hMb.ne'])
      exact (norm_sub_le _ _).trans_lt (by linarith)
    exact ((continuousAt_perturbedTestFn_prod q₀ m₀ δ sgn (ε := ε)
      (hφ_ball _ hpull_mem).continuousAt
      (hγ₀_on.contDiffAt (hUγ_o.mem_nhds (hK_Uγ hz_xcl))).continuousAt
      (hβ₀_on.contDiffAt (hUβ_o.mem_nhds (hK_Uβ hz_xcl))).continuousAt
      hh_cd.continuous).comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  · have hφ_c := (hφ_ball x (mem_ball.mpr ((mem_closedBall.mp hx_b).trans_lt
      (by linarith)))).continuousAt
    have hγ_c := (hγ₀_on.contDiffAt (hUγ_o.mem_nhds (hK_Uγ hx_cl))).continuousAt
    have hβ_c := (hβ₀_on.contDiffAt (hUβ_o.mem_nhds (hK_Uβ hx_cl))).continuousAt
    rw [← obliquePullback_at_zero γ₀ x] at hφ_c; rw [← fst_rwt x 0] at hγ_c hβ_c
    simpa [perturbedTestFn_apply, perturbedCore_apply, obliquePullback_at_zero, snd_rwt] using
      (continuousAt_perturbedTestFn_prod q₀ m₀ δ sgn (ε := 0) hφ_c hγ_c hβ_c
        hh_cd.continuous).tendsto

private lemma grad_hess_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z) (c : ℝ) :
    ContDiffAt ℝ 2 (fun w ↦ f w + c) z ∧ ∇ (fun w ↦ f w + c) z = ∇ f z ∧
      TauCeti.hessianOperator (fun w ↦ f w + c) z = TauCeti.hessianOperator f z := by
  have hev : ∇ (fun w ↦ f w + c) =ᶠ[𝓝 z] ∇ f := by
    filter_upwards [hf.eventually (by simp)] with w hw
    rw [show (fun x ↦ f x + c) = f + fun _ ↦ c from rfl, TauCeti.gradient_add
      (hw.differentiableAt (by norm_num)) (differentiableAt_const _),
      (hasGradientAt_const w c).gradient, add_zero]
  refine ⟨hf.add contDiffAt_const, hev.eq_of_nhds, ?_⟩
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hev.fderiv_eq]

private lemma barlesHalfLimit_visc_step {N k : ℕ} {L M : Type*} [Nonempty L] [Nonempty M]
    {Ω : Set (SpatialVec N)} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {gMinus gPlus : SpatialVec N → ℝ} {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ} {C_F : ℝ} {ω_F : ℝ → ℝ}
    (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F) {β : ThinVec N → ℝ}
    {γPlus γMinus : ThinVec N → ThinVec N} {βPlus βMinus : ThinVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus)
    (hh : IsHeightRegularity Ω gMinus gPlus) {ε₁ : ℝ} (_hε₁ : 0 < ε₁)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (u_lim : SpatialVec N → ℝ)
    {x₀ : SpatialVec N} (hx₀ : x₀ ∈ closure Ω) {φ φ₁ : SpatialVec N → ℝ}
    (hφ₁_cd : ContDiffAt ℝ 2 φ₁ x₀) (hgrad_eq : ∇ φ₁ x₀ = ∇ φ x₀)
    (hhess_eq : TauCeti.hessianOperator φ₁ x₀ = TauCeti.hessianOperator φ x₀)
    (hcond : ¬ (x₀ ∈ frontier Ω ∧ sgn * (u_lim x₀ - β (rowVecToThin x₀ 0)) ≤ 0))
    (hloc : ∀ (h_sep : SpatialVec N → ℝ) (q₀ m₀ δ r ε_loc : ℝ), 0 < r → 0 < ε_loc →
      (∀ ε ∈ Ioo 0 ε_loc, ContinuousOn (perturbedTestFn φ₁ γ₀ β₀ h_sep q₀ m₀ ε δ sgn)
        (closure (thinDomain Ω gMinus gPlus ε) ∩ {z : ThinVec N | z.fst ∈ closedBall x₀ r})) →
      (∀ x ∈ closure Ω ∩ closedBall x₀ r, Tendsto (fun q : ℝ × ThinVec N ↦
        perturbedTestFn φ₁ γ₀ β₀ h_sep q₀ m₀ q.1 δ sgn q.2) (𝓝 (0, rowVecToThin x 0)) (𝓝 (φ₁ x))) →
      ∃ (δ_seq : ℕ → ℝ) (uval_seq : ℕ → ℝ) (ζ_seq : ℕ → ThinVec N),
        (∀ j, δ_seq j ∈ Ioo 0 (min ε₁ ε_loc)) ∧ Tendsto δ_seq atTop (𝓝[>] 0) ∧
        (∀ j, ζ_seq j ∈ closure (thinDomain Ω gMinus gPlus (δ_seq j))) ∧
        (∀ j, (ζ_seq j).fst ∈ ball x₀ r) ∧ Tendsto ζ_seq atTop (𝓝 (rowVecToThin x₀ 0)) ∧
        Tendsto uval_seq atTop (𝓝 (u_lim x₀)) ∧
        ∀ j, ContDiffAt ℝ 2 (perturbedTestFn φ₁ γ₀ β₀ h_sep q₀ m₀ (δ_seq j) δ sgn) (ζ_seq j) →
          let W := perturbedTestFn φ₁ γ₀ β₀ h_sep q₀ m₀ (δ_seq j) δ sgn
          sgn * bellmanIsaacsOp σ b c f (ζ_seq j) (uval_seq j) (∇ W (ζ_seq j))
            (TauCeti.hessianOperator W (ζ_seq j)) ≤ 0 ∨
          (ζ_seq j ∈ topBoundary Ω gPlus (δ_seq j) ∧
            sgn * (⟪γPlus (ζ_seq j), ∇ W (ζ_seq j)⟫_ℝ - βPlus (ζ_seq j)) ≤ 0) ∨
          (ζ_seq j ∈ bottomBoundary Ω gMinus (δ_seq j) ∧
            sgn * (⟪γMinus (ζ_seq j), ∇ W (ζ_seq j)⟫_ℝ - βMinus (ζ_seq j)) ≤ 0) ∨
          (ζ_seq j ∈ lateralBoundary Ω gMinus gPlus (δ_seq j) ∧
            sgn * (uval_seq j - β (ζ_seq j)) ≤ 0)) :
    sgn * limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
      x₀ (u_lim x₀) (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ 0 := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_; rw [zero_add]
  rcases isHeightRegularity_iff.mp hh with ⟨hgM_cd, hgP_cd, hlt⟩
  rcases isBoundaryRegularity_iff.mp hbdy with ⟨hβ_c, _, _, _, _, _, hγ₀_cd, hβ₀_cd, _, _, _, _, _⟩
  obtain ⟨h_sep, hh_cd, hh_sep⟩ := exists_contDiff_between_of_isHeightRegularity hbdd hh
  obtain ⟨ε_prod, hε_prod, hsub_prod⟩ := exists_pos_closure_thinDomain_subset_prod hbdd
    hgM_cd.continuousOn hgP_cd.continuousOn hlt
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hmem₀ : (rowVecToThin x₀ 0, u_lim x₀, limitLiftVec γ₀ β₀ x₀ (∇ φ x₀),
      thinMatrixToCLM (limitLiftMat gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x₀ (∇ φ x₀)
        (spatialOpToMatrix (TauCeti.hessianOperator φ x₀)))) ∈
      thinProd (closure Ω) (Icc (-1 : ℝ) 1) ×ˢ univ :=
    ⟨mem_thinProd_iff.mpr ⟨by simpa [fst_rwt] using hx₀, by simp⟩, mem_univ _⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_bellmanIsaacsOp hreg _ hmem₀) η hη
  obtain ⟨δ, hδ, hδ_norm⟩ : ∃ δ > 0,
      ‖(sgn * δ) • (eLastProj : ThinVec N →L[ℝ] ThinVec N)‖ < ρ := by
    refine ⟨min 1 (ρ / (2 * (‖(eLastProj : ThinVec N →L[ℝ] ThinVec N)‖ + 1))), by positivity, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul, abs_of_pos (by positivity)]
    calc min 1 (ρ / (2 * (‖(eLastProj : ThinVec N →L[ℝ] ThinVec N)‖ + 1))) *
          ‖(eLastProj : ThinVec N →L[ℝ] ThinVec N)‖
        ≤ (ρ / (2 * (‖(eLastProj : ThinVec N →L[ℝ] ThinVec N)‖ + 1))) *
            (‖(eLastProj : ThinVec N →L[ℝ] ThinVec N)‖ + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (by positivity)
      _ = ρ / 2 := by
          field_simp [(show ‖(eLastProj : ThinVec N →L[ℝ] ThinVec N)‖ + 1 ≠ 0 by positivity)]
      _ < ρ := half_lt_self hρ
  obtain ⟨r_φ, hr_φ, hφt_ball⟩ := Metric.eventually_nhds_iff.mp (hφ₁_cd.eventually (by simp))
  obtain ⟨q₀, hq₀_eq⟩ : ∃ q, q = limitAuxScalar gMinus gPlus γ₀ β₀ lPlus lMinus x₀ +
      ⟪limitAuxVec gMinus gPlus γ₀ kPlus kMinus x₀, ∇ φ₁ x₀⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨m₀, hm₀_eq⟩ : ∃ m, m = -((gPlus x₀ * gMinus x₀) / (gPlus x₀ - gMinus x₀)) *
      ((lPlus x₀ + lMinus x₀) - ⟪kPlus x₀ + kMinus x₀, ∇ φ₁ x₀⟫_ℝ) := ⟨_, rfl⟩
  obtain ⟨r_b, hr_b, ε_b, hε_b, hbdy_sign⟩ := exists_perturbedTestFn_boundary_sign hbdd hbdy hh
    hh_cd hh_sep hx₀ hφ₁_cd hδ hsgn q₀ m₀ hq₀_eq hm₀_eq
  obtain ⟨r_c, hr_c, ε_loc, hε_loc, hW_cont, hW_lim⟩ := perturbedTestFn_continuous_and_lim hbdd
    hbdy hh hh_cd hr_φ (fun x hx ↦ hφt_ball (mem_ball.mp hx)) q₀ m₀ δ sgn
  obtain ⟨r, hr, hrb, hrc⟩ : ∃ r > 0, r ≤ r_b ∧ r ≤ r_c :=
    ⟨min r_b r_c, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ε_m, hε_m, hεb, hεloc⟩ : ∃ ε_m > 0, ε_m ≤ ε_b ∧ ε_m ≤ ε_loc :=
    ⟨min ε_b ε_loc, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ_seq, uval_seq, ζ_seq, hδ_j, hδ_lim, hζ_j, hζ_b, hζ_lim, hu_lim, hvisc⟩ :=
    hloc h_sep q₀ m₀ δ r ε_m hr hε_m (fun ε hε ↦ (hW_cont ε ⟨hε.1, hε.2.trans_le hεloc⟩).mono
      (inter_subset_inter_right _ fun _ hz ↦ Metric.closedBall_subset_closedBall hrc hz))
      (fun x ⟨hx_cl, hx_b⟩ ↦ hW_lim x ⟨hx_cl, Metric.closedBall_subset_closedBall hrc hx_b⟩)
  have hδ_nhds := hδ_lim.mono_right nhdsWithin_le_nhds
  obtain ⟨Uγ, hUγ, hKγ, hUγ_cd⟩ := isContDiffOnClosure_iff.mp hγ₀_cd
  obtain ⟨Uβ, hUβ, hKβ, hUβ_cd⟩ := isContDiffOnClosure_iff.mp hβ₀_cd
  have hγ₀_at := hUγ_cd.contDiffAt (hUγ.mem_nhds (hKγ hx₀))
  have hβ₀_at := hUβ_cd.contDiffAt (hUβ.mem_nhds (hKβ hx₀))
  have hcd_ev : ∀ᶠ j in atTop, ContDiffAt ℝ 2
      (perturbedTestFn φ₁ γ₀ β₀ h_sep q₀ m₀ (δ_seq j) δ sgn) (ζ_seq j) :=
    ((hδ_nhds.prodMk_nhds hζ_lim).eventually
      (eventually_contDiffAt_perturbedTestFn q₀ m₀ δ sgn hφ₁_cd hγ₀_at hβ₀_at hh_cd)).mono
      fun _ h ↦ h
  have hgrad_lim : Tendsto (fun j ↦ ∇ (perturbedTestFn φ₁ γ₀ β₀ h_sep q₀ m₀ (δ_seq j) δ sgn)
      (ζ_seq j)) atTop (𝓝 (limitLiftVec γ₀ β₀ x₀ (∇ φ x₀))) := by
    have h1 := ((tendsto_gradient_perturbedTestFn q₀ m₀ δ sgn hφ₁_cd hγ₀_at hβ₀_at hh_cd).comp
      (hδ_nhds.prodMk_nhds hζ_lim)).congr fun _ ↦ rfl
    rwa [hgrad_eq] at h1
  have hhess_lim : Tendsto (fun j ↦ TauCeti.hessianOperator
      (perturbedTestFn φ₁ γ₀ β₀ h_sep q₀ m₀ (δ_seq j) δ sgn) (ζ_seq j)) atTop
      (𝓝 (thinMatrixToCLM (limitLiftMat gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x₀
        (∇ φ x₀) (spatialOpToMatrix (TauCeti.hessianOperator φ x₀))) + (sgn * δ) • eLastProj)) := by
    have h1 :=
      ((tendsto_hessianOperator_perturbedTestFn gMinus gPlus kPlus kMinus lPlus lMinus q₀ m₀
        δ sgn hq₀_eq hφ₁_cd hγ₀_at hβ₀_at hh_cd).comp (hδ_nhds.prodMk_nhds hζ_lim)).congr
        fun _ ↦ rfl
    rwa [hgrad_eq, hhess_eq] at h1
  have hno_lat : ∀ᶠ j in atTop, ¬ (ζ_seq j ∈ lateralBoundary Ω gMinus gPlus (δ_seq j) ∧
      sgn * (uval_seq j - β (ζ_seq j)) ≤ 0) := by
    by_cases hx₀Ω : x₀ ∈ Ω
    · have hζ_fst : Tendsto (fun j ↦ (ζ_seq j).fst) atTop (𝓝 x₀) := by
        have ht := (thinFstL N).continuous.continuousAt.tendsto.comp hζ_lim
        rw [show (thinFstL N) (rowVecToThin x₀ 0) = x₀ by simp [thinFstL]] at ht
        exact ht
      filter_upwards [hζ_fst.eventually (hΩ.mem_nhds hx₀Ω)] with j hj ⟨hjL, _⟩
      rw [mem_lateralBoundary_iff, hΩ.frontier_eq] at hjL; exact hjL.1.2 hj
    · have hpos_bdy : 0 < sgn * (u_lim x₀ - β (rowVecToThin x₀ 0)) :=
        lt_of_not_ge fun hle ↦ hcond ⟨by rw [hΩ.frontier_eq]; exact ⟨hx₀, hx₀Ω⟩, hle⟩
      have hβ_lim : Tendsto (fun j ↦ β (ζ_seq j)) atTop (𝓝 (β (rowVecToThin x₀ 0))) :=
        (hβ_c _ hmem₀.1).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hζ_lim ((hδ_nhds.eventually (Iio_mem_nhds hε_prod)).mono fun j hj ↦
            hsub_prod _ ⟨(hδ_j j).1, hj⟩ (hζ_j j)))
      filter_upwards [((tendsto_const_nhds.mul (hu_lim.sub hβ_lim)).eventually
        (Ioi_mem_nhds hpos_bdy))] with j hj ⟨_, hle⟩; linarith
  have hF_ev : ∀ᶠ j in atTop, sgn * bellmanIsaacsOp σ b c f (ζ_seq j) (uval_seq j)
      (∇ (perturbedTestFn φ₁ γ₀ β₀ h_sep q₀ m₀ (δ_seq j) δ sgn) (ζ_seq j))
      (TauCeti.hessianOperator
        (perturbedTestFn φ₁ γ₀ β₀ h_sep q₀ m₀ (δ_seq j) δ sgn) (ζ_seq j)) ≤ 0 := by
    filter_upwards [hcd_ev, hno_lat] with j hcdj hnolat
    have hbd := hbdy_sign (δ_seq j) ⟨(hδ_j j).1, (hδ_j j).2.trans_le ((min_le_right _ _).trans
      hεb)⟩ (ζ_seq j) (hζ_j j) (Metric.ball_subset_closedBall ((hζ_b j).trans_le hrb))
    rcases hvisc j hcdj with h0 | ⟨hzT, h1⟩ | ⟨hzB, h2⟩ | hlat
    · exact h0
    · linarith [hbd.1 hzT]
    · linarith [hbd.2 hzB]
    · exact (hnolat hlat).elim
  obtain ⟨q_lim, hqlim_eq⟩ : ∃ q, q = (rowVecToThin x₀ 0, u_lim x₀, limitLiftVec γ₀ β₀ x₀ (∇ φ x₀),
      thinMatrixToCLM (limitLiftMat gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x₀ (∇ φ x₀)
        (spatialOpToMatrix (TauCeti.hessianOperator φ x₀))) + (sgn * δ) • eLastProj) := ⟨_, rfl⟩
  have hmem₁ : q_lim ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1) ×ˢ univ := by
    rw [hqlim_eq]; exact ⟨hmem₀.1, mem_univ _⟩
  have hseq_lim : Tendsto (fun j ↦ (ζ_seq j, uval_seq j,
      ∇ (perturbedTestFn φ₁ γ₀ β₀ h_sep q₀ m₀ (δ_seq j) δ sgn) (ζ_seq j),
      TauCeti.hessianOperator (perturbedTestFn φ₁ γ₀ β₀ h_sep q₀ m₀ (δ_seq j) δ sgn) (ζ_seq j)))
      atTop (𝓝 q_lim) := by
    rw [hqlim_eq]
    exact hζ_lim.prodMk_nhds (hu_lim.prodMk_nhds (hgrad_lim.prodMk_nhds hhess_lim))
  have hF_lim : Tendsto (fun j ↦ sgn * bellmanIsaacsOp σ b c f (ζ_seq j) (uval_seq j)
      (∇ (perturbedTestFn φ₁ γ₀ β₀ h_sep q₀ m₀ (δ_seq j) δ sgn) (ζ_seq j))
      (TauCeti.hessianOperator (perturbedTestFn φ₁ γ₀ β₀ h_sep q₀ m₀ (δ_seq j) δ sgn) (ζ_seq j)))
      atTop (𝓝 (sgn * bellmanIsaacsOp σ b c f q_lim.1 q_lim.2.1 q_lim.2.2.1 q_lim.2.2.2)) :=
    tendsto_const_nhds.mul ((continuousOn_bellmanIsaacsOp hreg _ hmem₁).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        ((hδ_nhds.eventually (Iio_mem_nhds hε_prod)).mono fun j hj ↦
          ⟨hsub_prod _ ⟨(hδ_j j).1, hj⟩ (hζ_j j), mem_univ _⟩)))
  have hle_lim : sgn * bellmanIsaacsOp σ b c f q_lim.1 q_lim.2.1 q_lim.2.2.1 q_lim.2.2.2 ≤ 0 :=
    le_of_tendsto hF_lim hF_ev
  have hclose := hball hmem₁ (by
    rw [hqlim_eq]
    simpa [Prod.dist_eq, dist_eq_norm, max_eq_right (norm_nonneg _)] using hδ_norm)
  dsimp only at hclose
  rw [Real.dist_eq, ← limitBellmanIsaacsOp_eq_bellmanIsaacsOp] at hclose
  rw [hqlim_eq] at hclose hle_lim; dsimp only at hclose hle_lim
  rcases hsgn with rfl | rfl <;> linarith [(abs_lt.mp hclose).1, (abs_lt.mp hclose).2]

/-- `[BBI2, Theorem 4.1]` (subsolution part): the Barles–Perthame upper half-relaxed limit
`barlesUpperHalfLimit` is a weak viscosity subsolution of `(D_0)`. -/
theorem barlesUpperHalfLimit_isLimitWeakViscositySubsolution {N k : ℕ} {L M : Type*}
    [Nonempty L] [Nonempty M] {Ω : Set (SpatialVec N)} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {gMinus gPlus : SpatialVec N → ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus)
    (hh : IsHeightRegularity Ω gMinus gPlus) {S : ℝ → Set (ThinVec N → ℝ)} {ε₁ C₀ : ℝ}
    (hε₁ : 0 < ε₁) (hS : ∀ δ ∈ Ioo 0 ε₁, (S δ).Nonempty ∧ ∀ v ∈ S δ,
      IsThinViscositySubsolution Ω gMinus gPlus δ σ b c f β γPlus γMinus βPlus βMinus v ∧
        ∀ z ∈ closure (thinDomain Ω gMinus gPlus δ), |v z| ≤ C₀) :
    IsLimitWeakViscositySubsolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus
      (barlesUpperHalfLimit Ω gMinus gPlus S ε₁) := by
  rcases isHeightRegularity_iff.mp hh with ⟨hgM_cd, hgP_cd, hlt⟩
  have hS_bdd : ∀ δ ∈ Ioo 0 ε₁, (S δ).Nonempty ∧ ∀ v ∈ S δ,
      ∀ z ∈ closure (thinDomain Ω gMinus gPlus δ), |v z| ≤ C₀ :=
    fun δ hδ ↦ ⟨(hS δ hδ).1, fun v hv ↦ ((hS δ hδ).2 v hv).2⟩
  have hbdd_lo := bddBelow_barlesUpperHalfLimit_image hε₁ hlt hS_bdd
  have hbdd_hi := bddAbove_barlesUpperHalfLimit_image hε₁ hlt hS_bdd
  have h_eqOn : EqOn (uscEnvelope (closure Ω) (barlesUpperHalfLimit Ω gMinus gPlus S ε₁))
      (barlesUpperHalfLimit Ω gMinus gPlus S ε₁) (closure Ω) :=
    (uscEnvelope_eqOn_iff_upperSemicontinuousOn
      (isLocallyBoundedOn_of_bddBelow_of_bddAbove hbdd_lo hbdd_hi)).mpr
      (upperSemicontinuousOn_barlesUpperHalfLimit hε₁ hlt hS_bdd)
  rw [isLimitWeakViscositySubsolution_iff]
  refine ⟨hbdd_lo, hbdd_hi, fun x₀ hx₀ φ hφ htouch ↦ ?_⟩
  by_cases hcond : x₀ ∈ frontier Ω ∧
      uscEnvelope (closure Ω) (barlesUpperHalfLimit Ω gMinus gPlus S ε₁) x₀ -
        β (rowVecToThin x₀ 0) ≤ 0
  · exact Or.inr hcond
  refine Or.inl ?_; rw [h_eqOn hx₀]
  obtain ⟨_, htouch_eq, htouch_ev⟩ := TauCeti.PDE.touchesFromAboveOn_iff.mp htouch
  obtain ⟨r_tch, hr_tch, htch_ball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp htouch_ev)
  obtain ⟨hφ₁_cd, hgrad_eq, hhess_eq⟩ := quartic_shift_props φ x₀ 1 hφ
  have hstep := barlesHalfLimit_visc_step hΩ hbdd hreg hbdy hh hε₁ (Or.inl rfl)
    (barlesUpperHalfLimit Ω gMinus gPlus S ε₁) hx₀ hφ₁_cd hgrad_eq hhess_eq
    (fun h ↦ hcond ⟨h.1, by rw [h_eqOn hx₀]; linarith⟩) fun h_sep q₀ m₀ δ r ε_loc hr hε_loc
      hW_cont hW_lim ↦ by
    obtain ⟨δ_seq, v_seq, ζ_seq, hδ_j, hδ_lim, hv_j, hζ_j, hζ_b, hζ_touch, hζ_lim, hval_lim⟩ :=
      exists_isLocalMax_tendsto_barlesUpperHalfLimit hε₁ hlt hS_bdd hbdd hgM_cd.continuousOn
        hgP_cd.continuousOn hx₀ (lt_min hr (half_pos hr_tch)) hε_loc
        (φ₁ := fun x ↦ φ x + 1 * ‖x - x₀‖ ^ 4)
        (W := fun ε ↦ perturbedTestFn (fun x ↦ φ x + 1 * ‖x - x₀‖ ^ 4) γ₀ β₀ h_sep q₀ m₀ ε δ 1)
        (by rw [sub_self, norm_zero]; ring_nf; rw [← htouch_eq, h_eqOn hx₀])
        (fun x ⟨hx_cl, hx_b⟩ hne ↦ by
          have hx_d := (Metric.mem_closedBall.mp hx_b).trans_lt
            ((min_le_right _ _).trans_lt (half_lt_self hr_tch))
          have hle := h_eqOn hx_cl ▸ htch_ball hx_d hx_cl
          have hpos : (0 : ℝ) < ‖x - x₀‖ ^ 4 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 4
          linarith)
        (fun ε hε ↦ (hW_cont ε hε).mono (inter_subset_inter_right _ fun _ hz ↦
          Metric.closedBall_subset_closedBall (min_le_left _ _) hz))
        (fun x ⟨hx_cl, hx_b⟩ ↦ hW_lim x ⟨hx_cl, Metric.closedBall_subset_closedBall
          (min_le_left _ _) hx_b⟩)
    refine ⟨δ_seq, fun j ↦ uscEnvelope (closure (thinDomain Ω gMinus gPlus (δ_seq j))) (v_seq j)
        (ζ_seq j), ζ_seq, hδ_j, hδ_lim, hζ_j, fun j ↦ mem_ball.mpr ((mem_ball.mp (hζ_b j)).trans_le
        (min_le_left _ _)), hζ_lim, hval_lim, fun j hcdj ↦ ?_⟩
    obtain ⟨hcdW, hgradW, hhessW⟩ := grad_hess_add_const hcdj
      (uscEnvelope (closure (thinDomain Ω gMinus gPlus (δ_seq j))) (v_seq j) (ζ_seq j) -
        perturbedTestFn (fun x ↦ φ x + 1 * ‖x - x₀‖ ^ 4) γ₀ β₀ h_sep q₀ m₀ (δ_seq j) δ 1
          (ζ_seq j))
    have hsub := (isThinViscositySubsolution_iff.mp ((hS (δ_seq j) ⟨(hδ_j j).1,
      (hδ_j j).2.trans_le (min_le_left _ _)⟩).2 _ (hv_j j)).1).2.2 (ζ_seq j) (hζ_j j) _ hcdW
      (hζ_touch j)
    rw [hgradW, hhessW] at hsub; simpa only [one_mul] using hsub
  simpa only [one_mul] using hstep

/-- `[BBI2, Theorem 4.1]` (supersolution part): the Barles–Perthame lower half-relaxed limit
`barlesLowerHalfLimit` is a weak viscosity supersolution of `(D_0)`. -/
theorem barlesLowerHalfLimit_isLimitWeakViscositySupersolution {N k : ℕ} {L M : Type*}
    [Nonempty L] [Nonempty M] {Ω : Set (SpatialVec N)} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {gMinus gPlus : SpatialVec N → ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus)
    (hh : IsHeightRegularity Ω gMinus gPlus) {S : ℝ → Set (ThinVec N → ℝ)} {ε₁ C₀ : ℝ}
    (hε₁ : 0 < ε₁) (hS : ∀ δ ∈ Ioo 0 ε₁, (S δ).Nonempty ∧ ∀ v ∈ S δ,
      IsThinViscositySupersolution Ω gMinus gPlus δ σ b c f β γPlus γMinus βPlus βMinus v ∧
        ∀ z ∈ closure (thinDomain Ω gMinus gPlus δ), |v z| ≤ C₀) :
    IsLimitWeakViscositySupersolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus
      (barlesLowerHalfLimit Ω gMinus gPlus S ε₁) := by
  rcases isHeightRegularity_iff.mp hh with ⟨hgM_cd, hgP_cd, hlt⟩
  have hS_bdd : ∀ δ ∈ Ioo 0 ε₁, (S δ).Nonempty ∧ ∀ v ∈ S δ,
      ∀ z ∈ closure (thinDomain Ω gMinus gPlus δ), |v z| ≤ C₀ :=
    fun δ hδ ↦ ⟨(hS δ hδ).1, fun v hv ↦ ((hS δ hδ).2 v hv).2⟩
  have hbdd_lo := bddBelow_barlesLowerHalfLimit_image hε₁ hlt hS_bdd
  have hbdd_hi := bddAbove_barlesLowerHalfLimit_image hε₁ hlt hS_bdd
  have h_eqOn : EqOn (lscEnvelope (closure Ω) (barlesLowerHalfLimit Ω gMinus gPlus S ε₁))
      (barlesLowerHalfLimit Ω gMinus gPlus S ε₁) (closure Ω) :=
    (lscEnvelope_eqOn_iff_lowerSemicontinuousOn
      (isLocallyBoundedOn_of_bddBelow_of_bddAbove hbdd_lo hbdd_hi)).mpr
      (lowerSemicontinuousOn_barlesLowerHalfLimit hε₁ hlt hS_bdd)
  rw [isLimitWeakViscositySupersolution_iff]
  refine ⟨hbdd_lo, hbdd_hi, fun x₀ hx₀ φ hφ htouch ↦ ?_⟩
  by_cases hcond : x₀ ∈ frontier Ω ∧
      0 ≤ lscEnvelope (closure Ω) (barlesLowerHalfLimit Ω gMinus gPlus S ε₁) x₀ -
        β (rowVecToThin x₀ 0)
  · exact Or.inr hcond
  refine Or.inl ?_; rw [h_eqOn hx₀]
  obtain ⟨_, htouch_eq, htouch_ev⟩ := TauCeti.PDE.touchesFromBelowOn_iff.mp htouch
  obtain ⟨r_tch, hr_tch, htch_ball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp htouch_ev)
  obtain ⟨hφ₁_cd, hgrad_eq, hhess_eq⟩ := quartic_shift_props φ x₀ (-1) hφ
  have hstep := barlesHalfLimit_visc_step hΩ hbdd hreg hbdy hh hε₁ (Or.inr rfl)
    (barlesLowerHalfLimit Ω gMinus gPlus S ε₁) hx₀ hφ₁_cd hgrad_eq hhess_eq
    (fun h ↦ hcond ⟨h.1, by rw [h_eqOn hx₀]; linarith⟩) fun h_sep q₀ m₀ δ r ε_loc hr hε_loc
      hW_cont hW_lim ↦ by
    obtain ⟨δ_seq, v_seq, ζ_seq, hδ_j, hδ_lim, hv_j, hζ_j, hζ_b, hζ_touch, hζ_lim, hval_lim⟩ :=
      exists_isLocalMin_tendsto_barlesLowerHalfLimit hε₁ hlt hS_bdd hbdd hgM_cd.continuousOn
        hgP_cd.continuousOn hx₀ (lt_min hr (half_pos hr_tch)) hε_loc
        (φ₁ := fun x ↦ φ x + (-1) * ‖x - x₀‖ ^ 4)
        (W := fun ε ↦
          perturbedTestFn (fun x ↦ φ x + (-1) * ‖x - x₀‖ ^ 4) γ₀ β₀ h_sep q₀ m₀ ε δ (-1))
        (by rw [sub_self, norm_zero]; ring_nf; rw [← htouch_eq, h_eqOn hx₀])
        (fun x ⟨hx_cl, hx_b⟩ hne ↦ by
          have hx_d := (Metric.mem_closedBall.mp hx_b).trans_lt
            ((min_le_right _ _).trans_lt (half_lt_self hr_tch))
          have hle := h_eqOn hx_cl ▸ htch_ball hx_d hx_cl
          have hpos : (0 : ℝ) < ‖x - x₀‖ ^ 4 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 4
          linarith)
        (fun ε hε ↦ (hW_cont ε hε).mono (inter_subset_inter_right _ fun _ hz ↦
          Metric.closedBall_subset_closedBall (min_le_left _ _) hz))
        (fun x ⟨hx_cl, hx_b⟩ ↦ hW_lim x ⟨hx_cl, Metric.closedBall_subset_closedBall
          (min_le_left _ _) hx_b⟩)
    refine ⟨δ_seq, fun j ↦ lscEnvelope (closure (thinDomain Ω gMinus gPlus (δ_seq j))) (v_seq j)
        (ζ_seq j), ζ_seq, hδ_j, hδ_lim, hζ_j, fun j ↦ mem_ball.mpr ((mem_ball.mp (hζ_b j)).trans_le
        (min_le_left _ _)), hζ_lim, hval_lim, fun j hcdj ↦ ?_⟩
    obtain ⟨hcdW, hgradW, hhessW⟩ := grad_hess_add_const hcdj
      (lscEnvelope (closure (thinDomain Ω gMinus gPlus (δ_seq j))) (v_seq j) (ζ_seq j) -
        perturbedTestFn (fun x ↦ φ x + (-1) * ‖x - x₀‖ ^ 4) γ₀ β₀ h_sep q₀ m₀ (δ_seq j) δ (-1)
          (ζ_seq j))
    have hsup := (isThinViscositySupersolution_iff.mp ((hS (δ_seq j) ⟨(hδ_j j).1,
      (hδ_j j).2.trans_le (min_le_left _ _)⟩).2 _ (hv_j j)).1).2.2 (ζ_seq j) (hζ_j j) _ hcdW
      (hζ_touch j)
    rw [hgradW, hhessW] at hsup; simpa only [neg_one_mul, neg_nonpos] using hsup
  linarith

/-- `[BBI2, Theorem 4.1]` under bundled standing hypotheses `IsStandingHypotheses`. -/
theorem barlesHalfLimits_weakViscosity_of_isStandingHypotheses {N k : ℕ} {L M : Type*}
    {hN : 0 < N} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hstand : IsStandingHypotheses hN Ω gMinus gPlus σ b c f C_F ω_F β γPlus γMinus βPlus βMinus
      γ₀ β₀ kPlus kMinus lPlus lMinus)
    {S : ℝ → Set (ThinVec N → ℝ)} {ε₁ C₀ : ℝ} (hε₁ : 0 < ε₁)
    (hS : ∀ δ ∈ Ioo 0 ε₁, (S δ).Nonempty ∧ ∀ v ∈ S δ,
      IsThinViscositySolution Ω gMinus gPlus δ σ b c f β γPlus γMinus βPlus βMinus v ∧
        ∀ z ∈ closure (thinDomain Ω gMinus gPlus δ), |v z| ≤ C₀) :
    IsLimitWeakViscositySubsolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus
        (barlesUpperHalfLimit Ω gMinus gPlus S ε₁) ∧
      IsLimitWeakViscositySupersolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus
        (barlesLowerHalfLimit Ω gMinus gPlus S ε₁) := by
  rcases isStandingHypotheses_iff.mp hstand with ⟨hL, hM, hreg, _, hext, hbdy, _, _, hh⟩
  have hC1 := (isExteriorSphereDomain_iff.mp hext).1
  exact ⟨barlesUpperHalfLimit_isLimitWeakViscositySubsolution hC1.isOpen hC1.isBounded hreg hbdy
      hh hε₁ (fun δ hδ ↦ ⟨(hS δ hδ).1, fun v hv ↦ ⟨(isThinViscositySolution_iff.mp
        ((hS δ hδ).2 v hv).1).1, ((hS δ hδ).2 v hv).2⟩⟩),
    barlesLowerHalfLimit_isLimitWeakViscositySupersolution hC1.isOpen hC1.isBounded hreg hbdy
      hh hε₁ (fun δ hδ ↦ ⟨(hS δ hδ).1, fun v hv ↦ ⟨(isThinViscositySolution_iff.mp
        ((hS δ hδ).2 v hv).1).2, ((hS δ hδ).2 v hv).2⟩⟩)⟩

end HalfRelaxedViscosityTheorem

end Papers.arxiv_2604_05578
