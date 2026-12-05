module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Lakshmi Lavanya, "Differentiation and
   Shift Property Characterisations of the Group Fourier Transform on the Heisenberg Group",
   arXiv:2610.40508, https://arxiv.org/abs/2610.40508. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2610_40508.PrelimsDeriv

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Distributional Differentiation and Kernel Smoothing on $\mathbb{H}^n$

Formalizes Subsection 4.1 and the kernel smoothing part of Subsection 4.2 (`\label{lemdist}` and
`\label{lem:smooth}`) of Section 4 of R. Lakshmi Lavanya, *Differentiation and Shift Property
Characterisations of the Group Fourier Transform on the Heisenberg Group* (`arXiv:2610.40508`):
distributional derivatives along $X_j, Y_j$, kernel mollification by the Heisenberg approximate
identity $\eta_\varepsilon$, and smoothness and classical differential identities for
$K_\varepsilon$.

## Main declarations

- `IsWeakVecX`, `IsWeakVecY`, `isWeakVecX_of_diffProp`, `isWeakVecY_of_diffProp`: distributional
  form (`\label{eq:ibp-ext}`) of the differentiation property (`\label{lemdist}`).
- `mollifierBumpZ`, `mollifierBumpT`, `mollifierBase`, `mollifierFun`, `contDiff_mollifierFun`,
  `hasCompactSupport_mollifierFun`, `tsupport_mollifierFun_subset`, `mollifierFun_nonneg`,
  `integral_mollifierFun_eq_one`: the Heisenberg approximate identity $\eta_\varepsilon$.
- `smoothKernelPairing`, `smoothKernelOp`, `l2Pairing_smoothKernelOp`, `norm_smoothKernelOp_le`,
  `contDiff_smoothKernelOp`, `rawVecX_smoothKernelOp`, `rawVecY_smoothKernelOp`: the smoothed
  kernel operator $K_\varepsilon$ and preservation of the differential equations
  (`\label{lem:smooth}`).

## Source correspondence

- `Diiferentiation_and_Shift_Characterisations.tex`, Section 4, Subsections 4.1--4.2
  (lines 504--608).

-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LineDeriv RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2610_40508

/-! ### Distributional Derivatives (`\label{eq:ibp-ext}`) and Lemma `\label{lemdist}` -/

section WeakDeriv

variable {n : ℕ}

/-- Distributional derivative $X_j u = v$ on $\mathbb{H}^n$ in the sense of integration by parts
against compactly supported Schwartz test functions. -/
def IsWeakVecX {n : ℕ} (u : HeisenbergHn n → ℂ) (j : Fin n) (v : HeisenbergHn n → ℂ) : Prop :=
  ∀ (χ : SchwartzHn n), HasCompactSupport (⇑χ) →
    ∫ g, u g * vecX j χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) =
      -∫ g, v g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n)

/-- Distributional derivative $Y_j u = v$ on $\mathbb{H}^n$ in the sense of integration by parts
against compactly supported Schwartz test functions. -/
def IsWeakVecY {n : ℕ} (u : HeisenbergHn n → ℂ) (j : Fin n) (v : HeisenbergHn n → ℂ) : Prop :=
  ∀ (χ : SchwartzHn n), HasCompactSupport (⇑χ) →
    ∫ g, u g * vecY j χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) =
      -∫ g, v g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n)

theorem isWeakVecX_def (u : HeisenbergHn n → ℂ) (j : Fin n) (v : HeisenbergHn n → ℂ) :
    IsWeakVecX u j v ↔ ∀ (χ : SchwartzHn n), HasCompactSupport (⇑χ) →
      ∫ g, u g * vecX j χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) =
        -∫ g, v g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) := Iff.rfl

theorem isWeakVecY_def (u : HeisenbergHn n → ℂ) (j : Fin n) (v : HeisenbergHn n → ℂ) :
    IsWeakVecY u j v ↔ ∀ (χ : SchwartzHn n), HasCompactSupport (⇑χ) →
      ∫ g, u g * vecY j χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) =
        -∫ g, v g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) := Iff.rfl

/-- Distributional $X_j$ identity from the differentiation property at $\lambda$. -/
theorem isWeakVecX_of_diffProp (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)) (lam : ℝ)
    (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n))
    (hk_rep : ∀ (f : L1Hn n) (φ ψ : L2Rn n), l2Pairing (B_lam f φ) ψ =
      ∫ g, (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ ∂(haarMeasure n))
    (hdiff : ∀ (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n),
      B_lam (schwartzToL1 n (Complex.I • vecX j f)) (schwartzToL2 n φ) =
        (lam : ℂ) • B_lam (schwartzToL1 n f) (schwartzToL2 n (opQ j φ)) ∧
      B_lam (schwartzToL1 n (-vecY j f)) (schwartzToL2 n φ) =
        B_lam (schwartzToL1 n f) (schwartzToL2 n (opP j φ)))
    (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n) :
    IsWeakVecX (fun g ↦ l2Pairing (k g (schwartzToL2 n φ)) ψ) j
      (fun g ↦ (Complex.I * lam) * l2Pairing (k g (schwartzToL2 n (opQ j φ))) ψ) := by
  intro χ _
  have hid := congrArg (fun u ↦ l2Pairing u ψ) (hdiff j χ φ).1
  rw [hk_rep, l2Pairing_smul_left, hk_rep] at hid
  have hlhs : ∫ g, (schwartzToL1 n (Complex.I • vecX j χ) : HeisenbergHn n → ℂ) g *
        l2Pairing (k g (schwartzToL2 n φ)) ψ ∂(haarMeasure n) =
      Complex.I * ∫ g, l2Pairing (k g (schwartzToL2 n φ)) ψ *
        vecX j χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [coeFn_schwartzToL1 (Complex.I • vecX j χ)] with g hg
    rw [hg, smul_apply, smul_eq_mul]; ring
  have hrhs : ∫ g, (schwartzToL1 n χ : HeisenbergHn n → ℂ) g *
        l2Pairing (k g (schwartzToL2 n (opQ j φ))) ψ ∂(haarMeasure n) =
      ∫ g, l2Pairing (k g (schwartzToL2 n (opQ j φ))) ψ *
        χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_schwartzToL1 χ] with g hg; rw [hg, mul_comm]
  rw [hlhs, hrhs] at hid
  have hmul := congrArg (-Complex.I * ·) hid
  have hL : -Complex.I * (Complex.I * ∫ g, l2Pairing (k g (schwartzToL2 n φ)) ψ *
      vecX j χ (HeisenbergHn.toProd n g) ∂(haarMeasure n)) =
      ∫ g, l2Pairing (k g (schwartzToL2 n φ)) ψ *
        vecX j χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hR : -Complex.I * ((lam : ℂ) * ∫ g, l2Pairing (k g (schwartzToL2 n (opQ j φ))) ψ *
      χ (HeisenbergHn.toProd n g) ∂(haarMeasure n)) =
      -∫ g, (Complex.I * (lam : ℂ)) * l2Pairing (k g (schwartzToL2 n (opQ j φ))) ψ *
        χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) := by
    rw [← mul_assoc, show -Complex.I * (lam : ℂ) = -(Complex.I * (lam : ℂ)) by ring,
      neg_mul, ← integral_const_mul]
    congr 1; exact integral_congr_ae (.of_forall fun g ↦ by ring)
  exact hL.symm.trans (hmul.trans hR)

/-- Distributional $Y_j$ identity from the differentiation property at $\lambda$. -/
theorem isWeakVecY_of_diffProp (B_lam : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n)) (lam : ℝ)
    (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n))
    (hk_rep : ∀ (f : L1Hn n) (φ ψ : L2Rn n), l2Pairing (B_lam f φ) ψ =
      ∫ g, (f : HeisenbergHn n → ℂ) g * l2Pairing (k g φ) ψ ∂(haarMeasure n))
    (hdiff : ∀ (j : Fin n) (f : SchwartzHn n) (φ : SchwartzRn n),
      B_lam (schwartzToL1 n (Complex.I • vecX j f)) (schwartzToL2 n φ) =
        (lam : ℂ) • B_lam (schwartzToL1 n f) (schwartzToL2 n (opQ j φ)) ∧
      B_lam (schwartzToL1 n (-vecY j f)) (schwartzToL2 n φ) =
        B_lam (schwartzToL1 n f) (schwartzToL2 n (opP j φ)))
    (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n) :
    IsWeakVecY (fun g ↦ l2Pairing (k g (schwartzToL2 n φ)) ψ) j
      (fun g ↦ l2Pairing (k g (schwartzToL2 n (opP j φ))) ψ) := by
  intro χ _
  have hid := congrArg (fun u ↦ l2Pairing u ψ) (hdiff j χ φ).2
  rw [hk_rep, hk_rep] at hid
  have hlhs : ∫ g, (schwartzToL1 n (-vecY j χ) : HeisenbergHn n → ℂ) g *
        l2Pairing (k g (schwartzToL2 n φ)) ψ ∂(haarMeasure n) =
      -∫ g, l2Pairing (k g (schwartzToL2 n φ)) ψ *
        vecY j χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) := by
    rw [← integral_neg]; refine integral_congr_ae ?_
    filter_upwards [coeFn_schwartzToL1 (-vecY j χ)] with g hg
    rw [hg, neg_apply]; ring
  have hrhs : ∫ g, (schwartzToL1 n χ : HeisenbergHn n → ℂ) g *
        l2Pairing (k g (schwartzToL2 n (opP j φ))) ψ ∂(haarMeasure n) =
      ∫ g, l2Pairing (k g (schwartzToL2 n (opP j φ))) ψ *
        χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_schwartzToL1 χ] with g hg; rw [hg, mul_comm]
  rw [hlhs, hrhs] at hid
  exact neg_eq_iff_eq_neg.mp hid

end WeakDeriv

/-! ### Heisenberg Approximate Identity and Smoothed Kernel (`\label{lem:smooth}`) -/

section SmoothKernel

variable {n : ℕ}

/-- Smooth radial bump at the origin of $\mathbb{C}^n$. -/
def mollifierBumpZ (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℂ (Fin n)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Smooth radial bump at the origin of $\mathbb{R}$. -/
def mollifierBumpT : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Fixed smooth, compactly supported, nonnegative bump on $\mathbb{C}^n \times \mathbb{R}$
normalized to unit integral. -/
def mollifierBase (n : ℕ) (zt : EuclideanSpace ℂ (Fin n) × ℝ) : ℝ :=
  (mollifierBumpZ n).normed volume zt.1 * mollifierBumpT.normed volume zt.2

/-- Heisenberg approximate identity
$\eta_\varepsilon(z, t) = \varepsilon^{-(2n + 2)} \eta(z / \varepsilon, t / \varepsilon^2)$. -/
def mollifierFun (n : ℕ) (ε : ℝ) (g : HeisenbergHn n) : ℝ :=
  ε ^ (-(2 * (n : ℝ) + 2)) * mollifierBase n (ε⁻¹ • g.horiz, ε⁻¹ ^ 2 * g.vert)

private def scaleProdCLM (n : ℕ) (ε : ℝ) :
    (EuclideanSpace ℂ (Fin n) × ℝ) →L[ℝ] (EuclideanSpace ℂ (Fin n) × ℝ) :=
  (ε⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n))).prodMap
    ((ε⁻¹ ^ 2) • ContinuousLinearMap.id ℝ ℝ)

private lemma contDiff_mollifierBase (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (mollifierBase n) :=
  (((mollifierBumpZ n).contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).comp contDiff_fst).mul
    (((mollifierBumpT.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).comp contDiff_snd))

private lemma mollifierBase_nonneg (n : ℕ) (zt : EuclideanSpace ℂ (Fin n) × ℝ) :
    0 ≤ mollifierBase n zt :=
  mul_nonneg ((mollifierBumpZ n).nonneg_normed _) (mollifierBumpT.nonneg_normed _)

theorem contDiff_mollifierFun (n : ℕ) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun zt ↦ mollifierFun n ε ((HeisenbergHn.toProd n).symm zt)) := by
  have hcomp : (fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦
      mollifierFun n ε ((HeisenbergHn.toProd n).symm zt)) =
      fun zt ↦ ε ^ (-(2 * (n : ℝ) + 2)) * mollifierBase n (scaleProdCLM n ε zt) :=
    funext fun _ ↦ rfl
  rw [hcomp]
  exact contDiff_const.mul ((contDiff_mollifierBase n).comp (scaleProdCLM n ε).contDiff)

theorem mollifierFun_nonneg (n : ℕ) {ε : ℝ} (hε : 0 < ε) (g : HeisenbergHn n) :
    0 ≤ mollifierFun n ε g :=
  mul_nonneg (Real.rpow_nonneg hε.le _) (mollifierBase_nonneg n _)

theorem tsupport_mollifierFun_subset (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    tsupport (mollifierFun n ε) ⊆ {g : HeisenbergHn n | ‖g.horiz‖ ≤ ε ∧ |g.vert| ≤ ε ^ 2} := by
  let S : HeisenbergHn n → EuclideanSpace ℂ (Fin n) × ℝ :=
    fun g ↦ scaleProdCLM n ε (HeisenbergHn.toProd n g)
  have hS_cont : Continuous S :=
    (scaleProdCLM n ε).continuous.comp (HeisenbergHn.toProd n).continuous
  have hsub : support (mollifierFun n ε) ⊆ S ⁻¹' (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) :=
    fun g hg ↦ by
      have hne : mollifierBase n (S g) ≠ 0 := fun hz ↦ hg (by
        change ε ^ (-(2 * (n : ℝ) + 2)) * mollifierBase n (S g) = 0; rw [hz, mul_zero])
      dsimp only [mollifierBase] at hne
      have hne1 : (mollifierBumpZ n).normed volume (S g).1 ≠ 0 := left_ne_zero_of_mul hne
      have hne2 : mollifierBumpT.normed volume (S g).2 ≠ 0 := right_ne_zero_of_mul hne
      have hm1 : (S g).1 ∈ tsupport ((mollifierBumpZ n).normed volume) := subset_closure hne1
      have hm2 : (S g).2 ∈ tsupport (mollifierBumpT.normed volume) := subset_closure hne2
      rw [(mollifierBumpZ n).tsupport_normed_eq] at hm1
      rw [mollifierBumpT.tsupport_normed_eq] at hm2
      exact ⟨hm1, hm2⟩
  refine (closure_minimal hsub
    ((Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).preimage hS_cont)).trans
    fun g hg ↦ ?_
  rw [Set.mem_preimage, Set.mem_prod, Metric.mem_closedBall, Metric.mem_closedBall,
    dist_zero_right, dist_zero_right] at hg
  have h1 : ‖ε⁻¹ • g.horiz‖ ≤ 1 := hg.1
  have h2 : ‖ε⁻¹ ^ 2 * g.vert‖ ≤ 1 := hg.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), ← div_eq_inv_mul,
    div_le_one hε] at h1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hε) 2), inv_pow,
    ← div_eq_inv_mul, div_le_one (pow_pos hε 2)] at h2
  exact ⟨h1, h2⟩

theorem hasCompactSupport_mollifierFun (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (mollifierFun n ε) := by
  let K : Set (HeisenbergHn n) :=
    (HeisenbergHn.toProd n).symm '' (Metric.closedBall 0 ε ×ˢ Metric.closedBall 0 (ε ^ 2))
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
    (HeisenbergHn.toProd n).symm.continuous
  refine HasCompactSupport.of_support_subset_isCompact hK ?_
  refine (subset_tsupport (mollifierFun n ε)).trans ((tsupport_mollifierFun_subset n hε).trans ?_)
  intro g ⟨hg1, hg2⟩
  refine ⟨HeisenbergHn.toProd n g, ⟨?_, ?_⟩, (HeisenbergHn.toProd n).symm_apply_apply g⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hg1
  · simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hg2

private lemma finrank_euclideanSpace_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  have h1 := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n))
  rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at h1
  exact h1.symm

theorem integral_mollifierFun_eq_one (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ g, mollifierFun n ε g ∂(haarMeasure n) = 1 := by
  have htoProd := (measurePreserving_toProd n).integral_comp'
    (f := (HeisenbergHn.toProd n).toMeasurableEquiv)
    (fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦
      ε ^ (-(2 * (n : ℝ) + 2)) * mollifierBase n (ε⁻¹ • zt.1, ε⁻¹ ^ 2 * zt.2))
  change ∫ g, mollifierFun n ε g ∂(haarMeasure n) = _ at htoProd
  rw [htoProd, integral_const_mul]
  have hint_prod : Integrable (fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦
      mollifierBase n (ε⁻¹ • zt.1, ε⁻¹ ^ 2 * zt.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    let e : (EuclideanSpace ℂ (Fin n) × ℝ) ≃ₜ (EuclideanSpace ℂ (Fin n) × ℝ) :=
      (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε.ne')).prodCongr
        (Homeomorph.smulOfNeZero (ε⁻¹ ^ 2) (pow_ne_zero 2 (inv_ne_zero hε.ne')))
    let K₀ : Set (EuclideanSpace ℂ (Fin n) × ℝ) :=
      e.symm '' (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)
    have hK₀ : IsCompact K₀ :=
      (isCompact_closedBall 0 1 |>.prod (isCompact_closedBall 0 1)).image e.symm.continuous
    have hcs : HasCompactSupport (fun zt ↦ mollifierBase n (e zt)) :=
      HasCompactSupport.of_support_subset_isCompact hK₀ fun zt hzt ↦ by
        simp only [Function.mem_support, ne_eq, mollifierBase] at hzt
        have hm1 : (e zt).1 ∈ tsupport ((mollifierBumpZ n).normed volume) :=
          subset_closure (left_ne_zero_of_mul hzt)
        have hm2 : (e zt).2 ∈ tsupport (mollifierBumpT.normed volume) :=
          subset_closure (right_ne_zero_of_mul hzt)
        rw [(mollifierBumpZ n).tsupport_normed_eq] at hm1
        rw [mollifierBumpT.tsupport_normed_eq] at hm2
        exact ⟨e zt, ⟨hm1, hm2⟩, e.symm_apply_apply zt⟩
    exact ((contDiff_mollifierBase n).continuous.comp e.continuous).integrable_of_hasCompactSupport
      hcs
  rw [Measure.volume_eq_prod, integral_prod _ hint_prod]
  have hinner : ∀ z : EuclideanSpace ℂ (Fin n),
      ∫ t : ℝ, mollifierBase n (ε⁻¹ • z, ε⁻¹ ^ 2 * t) =
        ε ^ 2 * ∫ t : ℝ, mollifierBase n (ε⁻¹ • z, t) := fun z ↦ by
    have h := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℝ))
      (fun t ↦ mollifierBase n (ε⁻¹ • z, t)) (ε⁻¹ ^ 2) (hR := by positivity)
    rw [Module.finrank_self, pow_one, inv_pow, inv_inv, smul_eq_mul] at h
    simpa only [inv_pow, smul_eq_mul] using h
  simp_rw [hinner, integral_const_mul]
  have houter := Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℂ (Fin n))))
    (fun z ↦ ∫ t : ℝ, mollifierBase n (z, t)) ε⁻¹ (hR := by positivity)
  rw [finrank_euclideanSpace_complex, inv_pow, inv_inv, smul_eq_mul] at houter
  rw [houter]
  have hbase_int : ∫ z : EuclideanSpace ℂ (Fin n), ∫ t : ℝ, mollifierBase n (z, t) = 1 := by
    simp_rw [mollifierBase, integral_const_mul, mollifierBumpT.integral_normed (μ := volume),
      mul_one]
    exact (mollifierBumpZ n).integral_normed (μ := volume)
  rw [hbase_int, mul_one]
  calc ε ^ (-(2 * (n : ℝ) + 2)) * (ε ^ 2 * ε ^ (2 * n))
      = ε ^ (-(2 * (n : ℝ) + 2)) * (ε ^ (2 : ℝ) * ε ^ ((2 * n : ℕ) : ℝ)) := by norm_cast
    _ = ε ^ (-(2 * (n : ℝ) + 2)) * ε ^ ((2 : ℝ) + ((2 * n : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hε]
    _ = ε ^ (-(2 * (n : ℝ) + 2) + (2 * (n : ℝ) + 2)) := by
          rw [← Real.rpow_add hε]; congr 1; push_cast; ring
    _ = 1 := by simp

private lemma integrable_mollifierFun (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (mollifierFun n ε) (haarMeasure n) :=
  ((contDiff_mollifierFun n ε).continuous.comp
    (HeisenbergHn.toProd n).continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_mollifierFun n hε)

/-- Smoothed kernel pairing
$k_\lambda^\varepsilon(g; \varphi, \psi) =
\int_{\mathbb{H}^n} \eta_\varepsilon(h)\,(k_\lambda(h^{-1}g)\varphi, \psi)\,dh$. -/
def smoothKernelPairing (n : ℕ) (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)) (ε : ℝ)
    (g : HeisenbergHn n) (φ ψ : L2Rn n) : ℂ :=
  ∫ h, (mollifierFun n ε h : ℂ) * l2Pairing (k (h⁻¹ * g) φ) ψ ∂(haarMeasure n)

theorem smoothKernelPairing_def (n : ℕ) (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)) (ε : ℝ)
    (g : HeisenbergHn n) (φ ψ : L2Rn n) :
    smoothKernelPairing n k ε g φ ψ =
      ∫ h, (mollifierFun n ε h : ℂ) * l2Pairing (k (h⁻¹ * g) φ) ψ ∂(haarMeasure n) := rfl

lemma smoothKernelPairing_integrable (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n))
    {C : ℝ} (hk_bd : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    {ε : ℝ} (hε : 0 < ε) (g : HeisenbergHn n) (φ ψ : L2Rn n) :
    Integrable (fun h ↦ (mollifierFun n ε h : ℂ) * l2Pairing (k (h⁻¹ * g) φ) ψ)
      (haarMeasure n) := by
  have hmp : MeasurePreserving (fun h : HeisenbergHn n ↦ h⁻¹ * g)
      (haarMeasure n) (haarMeasure n) :=
    (measurePreserving_mul_right n g).comp (measurePreserving_inv n)
  have hm : AEStronglyMeasurable (fun h ↦ l2Pairing (k (h⁻¹ * g) φ) ψ) (haarMeasure n) :=
    (hk_meas φ ψ).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  refine ((integrable_mollifierFun n hε).norm.mul_const (C * ‖φ‖ * ‖ψ‖)).mono'
    ((Complex.ofRealCLM.continuous.comp ((contDiff_mollifierFun n ε).continuous.comp
      (HeisenbergHn.toProd n).continuous)).aestronglyMeasurable.mul hm) (.of_forall fun h ↦ ?_)
  rw [norm_mul, Complex.norm_real, l2Pairing_def]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (((k (h⁻¹ * g)).le_opNorm φ).trans
      (mul_le_mul_of_nonneg_right (hk_bd _) (norm_nonneg _))) (norm_nonneg _)).trans_eq
        (by ring))) (norm_nonneg _)

lemma norm_smoothKernelPairing_le (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n))
    {C : ℝ} (hk_bd : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    {ε : ℝ} (hε : 0 < ε) (g : HeisenbergHn n) (φ ψ : L2Rn n) :
    ‖smoothKernelPairing n k ε g φ ψ‖ ≤ C * ‖φ‖ * ‖ψ‖ := by
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (smoothKernelPairing_integrable k hk_bd hk_meas hε g φ ψ).norm
    ((integrable_mollifierFun n hε).mul_const (C * ‖φ‖ * ‖ψ‖)) fun h ↦ ?_).trans_eq ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mollifierFun_nonneg n hε h),
      l2Pairing_def]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (((k (h⁻¹ * g)).le_opNorm φ).trans
        (mul_le_mul_of_nonneg_right (hk_bd _) (norm_nonneg _))) (norm_nonneg _)).trans_eq
          (by ring))) (mollifierFun_nonneg n hε h)
  · rw [integral_mul_const, integral_mollifierFun_eq_one n hε, one_mul]

/-- Smoothed kernel operator $K_\varepsilon(g) \in \mathcal{B}(L^2(\mathbb{R}^n))$ realizing
`smoothKernelPairing n k ε g`. -/
def smoothKernelOp (n : ℕ) (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n))
    {C : ℝ} (hC : 0 ≤ C) (hk_bd : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (ε : ℝ) (hε : 0 < ε) (g : HeisenbergHn n) : L2Rn n →L[ℂ] L2Rn n :=
  let S₁ : L2Rn n → (L2Rn n →L[ℂ] ℂ) := fun ψ ↦
    LinearMap.mkContinuous
      ({ toFun := fun φ ↦ smoothKernelPairing n k ε g φ ψ
         map_add' := fun φ₁ φ₂ ↦ by
           simp only [smoothKernelPairing, map_add, l2Pairing_add_left, mul_add]
           exact integral_add (smoothKernelPairing_integrable k hk_bd hk_meas hε g φ₁ ψ)
             (smoothKernelPairing_integrable k hk_bd hk_meas hε g φ₂ ψ)
         map_smul' := fun c φ ↦ by
           simp only [smoothKernelPairing, map_smul, l2Pairing_smul_left, RingHom.id_apply,
             smul_eq_mul]
           rw [← integral_const_mul]
           exact integral_congr_ae (.of_forall fun h ↦ by ring) } : L2Rn n →ₗ[ℂ] ℂ)
      (C * ‖ψ‖) fun φ ↦ (norm_smoothKernelPairing_le k hk_bd hk_meas hε g φ ψ).trans_eq (by ring)
  let S₂ : L2Rn n →L⋆[ℂ] (L2Rn n →L[ℂ] ℂ) :=
    LinearMap.mkContinuous
      ({ toFun := S₁
         map_add' := fun ψ₁ ψ₂ ↦ by
           ext1 φ; dsimp only [S₁]; simp only [add_apply, LinearMap.mkContinuous_apply,
             LinearMap.coe_mk, AddHom.coe_mk, smoothKernelPairing, l2Pairing_add_right, mul_add]
           exact integral_add (smoothKernelPairing_integrable k hk_bd hk_meas hε g φ ψ₁)
             (smoothKernelPairing_integrable k hk_bd hk_meas hε g φ ψ₂)
         map_smul' := fun c ψ ↦ by
           ext1 φ; dsimp only [S₁]; simp only [smul_apply, LinearMap.mkContinuous_apply,
             LinearMap.coe_mk, AddHom.coe_mk, smoothKernelPairing, l2Pairing_smul_right,
             smul_eq_mul]
           rw [← integral_const_mul]
           exact integral_congr_ae (.of_forall fun h ↦ by ring) } :
        L2Rn n →ₛₗ[starRingEnd ℂ] (L2Rn n →L[ℂ] ℂ))
      C fun ψ ↦ LinearMap.mkContinuous_norm_le _ (mul_nonneg hC (norm_nonneg ψ))
        fun φ ↦ (norm_smoothKernelPairing_le k hk_bd hk_meas hε g φ ψ).trans_eq (by ring)
  ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin S₂)

theorem l2Pairing_smoothKernelOp (n : ℕ) (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n))
    {C : ℝ} (hC : 0 ≤ C) (hk_bd : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (ε : ℝ) (hε : 0 < ε) (g : HeisenbergHn n) (φ ψ : L2Rn n) :
    l2Pairing (smoothKernelOp n k hC hk_bd hk_meas ε hε g φ) ψ =
      smoothKernelPairing n k ε g φ ψ := by
  dsimp only [smoothKernelOp]
  rw [l2Pairing_def, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

theorem norm_smoothKernelOp_le (n : ℕ) (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n))
    {C : ℝ} (hC : 0 ≤ C) (hk_bd : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (ε : ℝ) (hε : 0 < ε) (g : HeisenbergHn n) :
    ‖smoothKernelOp n k hC hk_bd hk_meas ε hε g‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun φ ↦ ?_
  set v := smoothKernelOp n k hC hk_bd hk_meas ε hε g φ
  by_cases hv : ‖v‖ = 0
  · rw [hv]; positivity
  have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  refine le_of_mul_le_mul_right ?_ hpos
  calc ‖v‖ * ‖v‖ = ‖l2Pairing v v‖ := by
        simp [l2Pairing_def, inner_self_eq_norm_sq_to_K, sq]
    _ = ‖smoothKernelPairing n k ε g φ v‖ := by rw [l2Pairing_smoothKernelOp]
    _ ≤ C * ‖φ‖ * ‖v‖ := norm_smoothKernelPairing_le k hk_bd hk_meas hε g φ v

private lemma smoothKernelPairing_subst (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n))
    (ε : ℝ) (g : HeisenbergHn n) (φ ψ : L2Rn n) :
    smoothKernelPairing n k ε g φ ψ =
      ∫ u, (mollifierFun n ε (g * u⁻¹) : ℂ) * l2Pairing (k u φ) ψ ∂(haarMeasure n) := by
  let Φ : HeisenbergHn n → HeisenbergHn n := fun u ↦ g * u⁻¹
  have hmp : MeasurePreserving Φ (haarMeasure n) (haarMeasure n) :=
    (measurePreserving_mul_left n g).comp (measurePreserving_inv n)
  have heq : (fun u : HeisenbergHn n ↦
      (mollifierFun n ε (Φ u) : ℂ) * l2Pairing (k ((Φ u)⁻¹ * g) φ) ψ) =
      fun u ↦ (mollifierFun n ε (g * u⁻¹) : ℂ) * l2Pairing (k u φ) ψ := funext fun u ↦ by
    simp [Φ, mul_inv_rev, mul_assoc]
  rw [← heq]
  exact (hmp.integral_comp' (f := ((Homeomorph.inv (HeisenbergHn n)).trans
    (Homeomorph.mulLeft g)).toMeasurableEquiv)
    (fun h ↦ (mollifierFun n ε h : ℂ) * l2Pairing (k (h⁻¹ * g) φ) ψ)).symm

/-- Smoothness of the mollified kernel matrix entries. -/
theorem contDiff_smoothKernelOp (n : ℕ) (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n))
    {C : ℝ} (hC : 0 ≤ C) (hk_bd : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (ε : ℝ) (hε : 0 < ε) (φ ψ : L2Rn n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦
      l2Pairing (smoothKernelOp n k hC hk_bd hk_meas ε hε
        ((HeisenbergHn.toProd n).symm zt) φ) ψ) := by
  simp_rw [l2Pairing_smoothKernelOp, smoothKernelPairing_subst]
  rw [contDiff_iff_contDiffAt]
  intro zt₀
  let B₀ : Set (EuclideanSpace ℂ (Fin n) × ℝ) := Metric.closedBall zt₀ 1
  let Bε : Set (EuclideanSpace ℂ (Fin n) × ℝ) :=
    Metric.closedBall 0 ε ×ˢ Metric.closedBall 0 (ε ^ 2)
  let K : Set (HeisenbergHn n) :=
    (fun p : (EuclideanSpace ℂ (Fin n) × ℝ) × (EuclideanSpace ℂ (Fin n) × ℝ) ↦
      ((HeisenbergHn.toProd n).symm p.2)⁻¹ * (HeisenbergHn.toProd n).symm p.1) '' (B₀ ×ˢ Bε)
  have hK_cpt : IsCompact K :=
    ((isCompact_closedBall zt₀ 1).prod ((isCompact_closedBall 0 ε).prod
      (isCompact_closedBall 0 (ε ^ 2)))).image
      (((HeisenbergHn.toProd n).symm.continuous.comp continuous_snd).inv.mul
        ((HeisenbergHn.toProd n).symm.continuous.comp continuous_fst))
  have hK_meas : MeasurableSet K := hK_cpt.measurableSet
  have hK_sub : ∀ zt ∈ Metric.ball zt₀ 1, ∀ u, u ∉ K →
      (mollifierFun n ε ((HeisenbergHn.toProd n).symm zt * u⁻¹) : ℂ) *
        l2Pairing (k u φ) ψ = 0 := fun zt hzt u huK ↦ by
    by_cases hmem : (HeisenbergHn.toProd n).symm zt * u⁻¹ ∈ tsupport (mollifierFun n ε)
    · have hsub := tsupport_mollifierFun_subset n hε hmem
      exfalso; apply huK
      refine ⟨(zt, HeisenbergHn.toProd n ((HeisenbergHn.toProd n).symm zt * u⁻¹)),
        ⟨Metric.mem_closedBall.mpr (Metric.mem_ball.mp hzt).le, ⟨?_, ?_⟩⟩, ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right] using hsub.1
      · simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hsub.2
      · change ((HeisenbergHn.toProd n).symm zt * u⁻¹)⁻¹ * (HeisenbergHn.toProd n).symm zt = u
        rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    · exact mul_eq_zero.mpr (Or.inl (by
        rw [image_eq_zero_of_notMem_tsupport hmem, Complex.ofReal_zero]))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  let μK : Measure K := (haarMeasure n).comap Subtype.val
  have : IsFiniteMeasure ((haarMeasure n).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_cpt.measure_lt_top⟩
  have hg_int : Integrable (fun u ↦ l2Pairing (k u φ) ψ) ((haarMeasure n).restrict K) := by
    refine Integrable.of_bound ((hk_meas φ ψ).restrict) (C * ‖φ‖ * ‖ψ‖) (.of_forall fun u ↦ ?_)
    rw [l2Pairing_def]
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (((k u).le_opNorm φ).trans (mul_le_mul_of_nonneg_right (hk_bd u) (norm_nonneg _)))
      (norm_nonneg _)).trans_eq (by ring))
  have hg_re_int : Integrable (fun u : K ↦ (l2Pairing (k u.1 φ) ψ).re) μK :=
    (integrableOn_iff_comap_subtypeVal hK_meas).mp hg_int.re
  have hg_im_int : Integrable (fun u : K ↦ (l2Pairing (k u.1 φ) ψ).im) μK :=
    (integrableOn_iff_comap_subtypeVal hK_meas).mp hg_int.im
  have hinnerC_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦ inner ℂ q.1 q.2) :=
    (IsBoundedBilinearMap.contDiff
      { add_left := fun x₁ x₂ y ↦ inner_add_left x₁ x₂ y
        smul_left := fun r x y ↦ by
          dsimp only
          change inner ℂ ((r : ℂ) • x) y = r • inner ℂ x y
          rw [inner_smul_left]; simp
        add_right := fun x y₁ y₂ ↦ inner_add_right x y₁ y₂
        smul_right := fun r x y ↦ by
          dsimp only
          change inner ℂ x ((r : ℂ) • y) = r • inner ℂ x y
          rw [inner_smul_right]; simp
        bound := ⟨1, zero_lt_one, fun x y ↦ by simpa using norm_inner_le_norm x y⟩ }).of_le
      le_top
  let Φ : (EuclideanSpace ℂ (Fin n) × ℝ) × (EuclideanSpace ℂ (Fin n) × ℝ) → ℝ :=
    fun p ↦ mollifierFun n ε ((HeisenbergHn.toProd n).symm p.1 *
      ((HeisenbergHn.toProd n).symm p.2)⁻¹)
  have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    let mulInv : (EuclideanSpace ℂ (Fin n) × ℝ) × (EuclideanSpace ℂ (Fin n) × ℝ) →
        EuclideanSpace ℂ (Fin n) × ℝ := fun p ↦
      (p.1.1 - p.2.1, p.1.2 - p.2.2 + (1 / 2 : ℝ) * (inner ℂ (-p.2.1) p.1.1).im)
    have hmulInv_eq : ∀ p, HeisenbergHn.toProd n
        ((HeisenbergHn.toProd n).symm p.1 * ((HeisenbergHn.toProd n).symm p.2)⁻¹) = mulInv p :=
      fun p ↦ by ext <;> simp [mulInv, sub_eq_add_neg]
    have hmulInv_smooth : ContDiff ℝ (⊤ : ℕ∞) mulInv := by
      refine (contDiff_fst.fst.sub contDiff_snd.fst).prodMk
        ((contDiff_fst.snd.sub contDiff_snd.snd).add (contDiff_const.mul ?_))
      exact Complex.imCLM.contDiff.comp
        (hinnerC_smooth.comp (contDiff_snd.fst.neg.prodMk contDiff_fst.fst))
    have hΦ_eq : Φ = fun p ↦ mollifierFun n ε ((HeisenbergHn.toProd n).symm (mulInv p)) :=
      funext fun p ↦ by
        dsimp only [Φ]
        rw [← hmulInv_eq p, (HeisenbergHn.toProd n).symm_apply_apply]
    rw [hΦ_eq]
    exact (contDiff_mollifierFun n ε).comp hmulInv_smooth
  let ι : K → EuclideanSpace ℂ (Fin n) × ℝ := fun u ↦ HeisenbergHn.toProd n u.1
  have hι : Continuous ι := (HeisenbergHn.toProd n).continuous.comp continuous_subtype_val
  have hint_re := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μK) (n := (⊤ : ℕ∞))
    (g := fun u : K ↦ (l2Pairing (k u.1 φ) ψ).re) (ι := ι)
    (W := Set.univ) (U := Metric.ball zt₀ 1)
    hg_re_int hι isOpen_univ hΦ_smooth.contDiffOn (fun _ _ _ ↦ Set.mem_univ _)
  have hint_im := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μK) (n := (⊤ : ℕ∞))
    (g := fun u : K ↦ (l2Pairing (k u.1 φ) ψ).im) (ι := ι)
    (W := Set.univ) (U := Metric.ball zt₀ 1)
    hg_im_int hι isOpen_univ hΦ_smooth.contDiffOn (fun _ _ _ ↦ Set.mem_univ _)
  have hint_sum : ContDiffOn ℝ (⊤ : ℕ∞) (fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦
      ((∫ u : K, (l2Pairing (k u.1 φ) ψ).re * Φ (zt, ι u) ∂μK : ℝ) : ℂ) +
        Complex.I * ((∫ u : K, (l2Pairing (k u.1 φ) ψ).im * Φ (zt, ι u) ∂μK : ℝ) : ℂ))
      (Metric.ball zt₀ 1) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hint_re).add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hint_im))
  have hint_eq : ∀ zt ∈ Metric.ball zt₀ 1,
      (∫ u, (mollifierFun n ε ((HeisenbergHn.toProd n).symm zt * u⁻¹) : ℂ) *
        l2Pairing (k u φ) ψ ∂(haarMeasure n)) =
      ((∫ u : K, (l2Pairing (k u.1 φ) ψ).re * Φ (zt, ι u) ∂μK : ℝ) : ℂ) +
        Complex.I * ((∫ u : K, (l2Pairing (k u.1 φ) ψ).im * Φ (zt, ι u) ∂μK : ℝ) : ℂ) :=
    fun zt hzt ↦ by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
        (fun u hu ↦ hK_sub zt hzt u hu)]
      have hre_sub := MeasureTheory.integral_subtype_comap (μ := haarMeasure n) hK_meas
        (fun u ↦ (l2Pairing (k u φ) ψ).re * Φ (zt, HeisenbergHn.toProd n u))
      have him_sub := MeasureTheory.integral_subtype_comap (μ := haarMeasure n) hK_meas
        (fun u ↦ (l2Pairing (k u φ) ψ).im * Φ (zt, HeisenbergHn.toProd n u))
      change ∫ u : K, (l2Pairing (k u.1 φ) ψ).re * Φ (zt, ι u) ∂μK = _ at hre_sub
      change ∫ u : K, (l2Pairing (k u.1 φ) ψ).im * Φ (zt, ι u) ∂μK = _ at him_sub
      rw [hre_sub, him_sub]
      have hΦ_bd : ∃ B : ℝ, ∀ u, |Φ (zt, HeisenbergHn.toProd n u)| ≤ B := by
        obtain ⟨B, hB⟩ := ((isCompact_closedBall 0 1).prod
          (isCompact_closedBall 0 1)).exists_bound_of_continuousOn
            (contDiff_mollifierBase n).continuous.continuousOn
        refine ⟨ε ^ (-(2 * (n : ℝ) + 2)) * max B 0, fun u ↦ ?_⟩
        by_cases hu : ((HeisenbergHn.toProd n).symm zt * u⁻¹) ∈ tsupport (mollifierFun n ε)
        · have hsub := tsupport_mollifierFun_subset n hε hu
          have hsc : scaleProdCLM n ε
              (HeisenbergHn.toProd n ((HeisenbergHn.toProd n).symm zt * u⁻¹)) ∈
              Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1 := by
            rw [Set.mem_prod, Metric.mem_closedBall, Metric.mem_closedBall,
              dist_zero_right, dist_zero_right]
            change ‖ε⁻¹ • ((HeisenbergHn.toProd n).symm zt * u⁻¹).horiz‖ ≤ 1 ∧
              ‖ε⁻¹ ^ 2 * ((HeisenbergHn.toProd n).symm zt * u⁻¹).vert‖ ≤ 1
            refine ⟨?_, ?_⟩
            · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), ← div_eq_inv_mul]
              exact (div_le_one hε).mpr hsub.1
            · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hε) 2), inv_pow,
                ← div_eq_inv_mul]
              exact (div_le_one (pow_pos hε 2)).mpr hsub.2
          have hm := hB _ hsc
          have hnn := Real.rpow_nonneg hε.le (-(2 * (n : ℝ) + 2))
          dsimp only [Φ, mollifierFun]
          rw [(HeisenbergHn.toProd n).symm_apply_apply,
            abs_of_nonneg (mul_nonneg hnn (mollifierBase_nonneg n _))]
          exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ le_abs_self _).trans
            (hm.trans (le_max_left _ _))) hnn
        · have hz : Φ (zt, HeisenbergHn.toProd n u) = 0 := by
            dsimp only [Φ]
            rw [(HeisenbergHn.toProd n).symm_apply_apply, image_eq_zero_of_notMem_tsupport hu]
          rw [hz, abs_zero]
          exact mul_nonneg (Real.rpow_nonneg hε.le _) (le_max_right _ _)
      obtain ⟨B, hB⟩ := hΦ_bd
      have hre_i : Integrable (fun u ↦ (l2Pairing (k u φ) ψ).re * Φ (zt, HeisenbergHn.toProd n u))
          ((haarMeasure n).restrict K) := by
        refine (hg_int.re.norm.mul_const B).mono' ?_ (.of_forall fun u ↦ ?_)
        · exact ((hg_int.re.aestronglyMeasurable).mul
            ((hΦ_smooth.continuous.comp (continuous_const.prodMk
              (HeisenbergHn.toProd n).continuous)).aestronglyMeasurable))
        · rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hB u) (norm_nonneg _)
      have him_i : Integrable (fun u ↦ (l2Pairing (k u φ) ψ).im * Φ (zt, HeisenbergHn.toProd n u))
          ((haarMeasure n).restrict K) := by
        refine (hg_int.im.norm.mul_const B).mono' ?_ (.of_forall fun u ↦ ?_)
        · exact ((hg_int.im.aestronglyMeasurable).mul
            ((hΦ_smooth.continuous.comp (continuous_const.prodMk
              (HeisenbergHn.toProd n).continuous)).aestronglyMeasurable))
        · rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hB u) (norm_nonneg _)
      simp only [← Complex.ofRealCLM_apply]
      rw [← Complex.ofRealCLM.integral_comp_comm hre_i,
        ← Complex.ofRealCLM.integral_comp_comm him_i, ← integral_const_mul,
        ← integral_add (Complex.ofRealCLM.integrable_comp hre_i)
          ((Complex.ofRealCLM.integrable_comp him_i).const_mul Complex.I)]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      simp only [Φ, Complex.ofRealCLM_apply, (HeisenbergHn.toProd n).symm_apply_apply,
        mul_comm (mollifierFun n ε _ : ℂ)]
      calc (l2Pairing (k u φ) ψ) * (mollifierFun n ε _ : ℂ)
          = (((l2Pairing (k u φ) ψ).re : ℂ) + ((l2Pairing (k u φ) ψ).im : ℂ) * Complex.I) *
              (mollifierFun n ε _ : ℂ) := by rw [Complex.re_add_im]
        _ = _ := by push_cast; ring
  exact (hint_sum.congr hint_eq).contDiffAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self zero_lt_one))

private lemma smooth_ibp_dir_plus {F : HeisenbergHn n → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (F ∘ (HeisenbergHn.toProd n).symm))
    (v : EuclideanSpace ℂ (Fin n) × ℝ)
    {c : EuclideanSpace ℂ (Fin n) × ℝ → ℂ} (hc : c.HasTemperateGrowth)
    (hcT : ∀ zt, fderiv ℝ c zt (dirT n) = 0) (hc_cont : Continuous c)
    (χ : SchwartzHn n) (hχ : HasCompactSupport (⇑χ)) :
    ∫ zt, (fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) zt v +
        c zt * fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) zt (dirT n)) * χ zt =
      -∫ zt, F ((HeisenbergHn.toProd n).symm zt) *
        ((∂_{v} χ : SchwartzHn n) zt + c zt * (∂_{dirT n} χ : SchwartzHn n) zt) := by
  have : (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let G : EuclideanSpace ℂ (Fin n) × ℝ → ℂ := F ∘ (HeisenbergHn.toProd n).symm
  have hG_diff : ∀ zt, DifferentiableAt ℝ G zt := fun zt ↦
    (hF.differentiable (by norm_num)).differentiableAt
  have hG_fd : Continuous (fderiv ℝ G) := (hF.fderiv_right (m := 0) (by norm_num)).continuous
  have hcs_dv : HasCompactSupport (⇑(∂_{v} χ : SchwartzHn n)) :=
    HasCompactSupport.of_support_subset_isCompact hχ
      ((subset_tsupport _).trans (SchwartzMap.tsupport_lineDerivOp_subset v χ))
  have h1 : ∫ zt, fderiv ℝ G zt v * χ zt = -∫ zt, G zt * (∂_{v} χ : SchwartzHn n) zt := by
    have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℂ)
      ((((∂_{v} χ : SchwartzHn n)).continuous.mul hF.continuous).integrable_of_hasCompactSupport
        (μ := volume) hcs_dv.mul_right)
      ((χ.continuous.mul (hG_fd.clm_apply continuous_const)).integrable_of_hasCompactSupport
        (μ := volume) hχ.mul_right)
      ((χ.continuous.mul hF.continuous).integrable_of_hasCompactSupport (μ := volume) hχ.mul_right)
      (fun zt _ ↦ (χ.hasFDerivAt zt).hasLineDerivAt v)
      (fun zt _ ↦ (hG_diff zt).hasFDerivAt.hasLineDerivAt v)
    simp only [ContinuousLinearMap.mul_apply', SchwartzMap.lineDerivOp_apply_eq_fderiv] at hibp
    dsimp only [G] at hibp ⊢
    rw [show (fun zt ↦ fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) zt v * χ zt) =
      fun zt ↦ χ zt * fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) zt v from
      funext fun _ ↦ mul_comm _ _, hibp]
    simp_rw [mul_comm ((F ∘ (HeisenbergHn.toProd n).symm) _) _,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
  let χ₁ : SchwartzHn n := SchwartzMap.smulLeftCLM ℂ c χ
  have hχ₁_cs : HasCompactSupport (⇑χ₁) :=
    HasCompactSupport.of_support_subset_isCompact hχ fun zt hzt ↦ subset_tsupport _ (by
      simp only [Function.mem_support, ne_eq, χ₁, SchwartzMap.smulLeftCLM_apply_apply hc] at hzt ⊢
      exact right_ne_zero_of_mul hzt)
  have hχ₁_deriv : ∂_{dirT n} χ₁ = SchwartzMap.smulLeftCLM ℂ c (∂_{dirT n} χ) := by
    rw [SchwartzMap.lineDerivOp_smulLeftCLM hc]
    have hz : SchwartzMap.smulLeftCLM ℂ (fun w ↦ fderiv ℝ c w (dirT n)) χ = 0 := by
      ext w; simp [hcT]
    rw [hz, zero_add]
  have hcs_dT : HasCompactSupport (⇑(∂_{dirT n} χ : SchwartzHn n)) :=
    HasCompactSupport.of_support_subset_isCompact hχ
      ((subset_tsupport _).trans (SchwartzMap.tsupport_lineDerivOp_subset (dirT n) χ))
  have hcs_dT1 : HasCompactSupport (⇑(∂_{dirT n} χ₁ : SchwartzHn n)) :=
    HasCompactSupport.of_support_subset_isCompact hχ₁_cs
      ((subset_tsupport _).trans (SchwartzMap.tsupport_lineDerivOp_subset (dirT n) χ₁))
  have h2 : ∫ zt, (c zt * fderiv ℝ G zt (dirT n)) * χ zt =
      -∫ zt, G zt * (c zt * (∂_{dirT n} χ : SchwartzHn n) zt) := by
    have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℂ)
      ((((∂_{dirT n} χ₁ : SchwartzHn n)).continuous.mul
        hF.continuous).integrable_of_hasCompactSupport (μ := volume) hcs_dT1.mul_right)
      ((χ₁.continuous.mul (hG_fd.clm_apply continuous_const)).integrable_of_hasCompactSupport
        (μ := volume) hχ₁_cs.mul_right)
      ((χ₁.continuous.mul hF.continuous).integrable_of_hasCompactSupport
        (μ := volume) hχ₁_cs.mul_right)
      (fun zt _ ↦ (χ₁.hasFDerivAt zt).hasLineDerivAt (dirT n))
      (fun zt _ ↦ (hG_diff zt).hasFDerivAt.hasLineDerivAt (dirT n))
    simp only [ContinuousLinearMap.mul_apply', SchwartzMap.lineDerivOp_apply_eq_fderiv] at hibp
    dsimp only [G] at hibp ⊢
    have hL : (fun zt ↦ (c zt * fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) zt (dirT n)) * χ zt) =
        fun zt ↦ χ₁ zt * fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) zt (dirT n) :=
      funext fun zt ↦ by simp [χ₁, SchwartzMap.smulLeftCLM_apply_apply hc]; ring
    have hR : (fun zt ↦ (F ∘ (HeisenbergHn.toProd n).symm) zt *
        (c zt * (∂_{dirT n} χ : SchwartzHn n) zt)) =
        fun zt ↦ fderiv ℝ (⇑χ₁) zt (dirT n) * (F ∘ (HeisenbergHn.toProd n).symm) zt :=
      funext fun zt ↦ by
        have h' : fderiv ℝ (⇑χ₁) zt (dirT n) = (∂_{dirT n} χ₁ : SchwartzHn n) zt :=
          (SchwartzMap.lineDerivOp_apply_eq_fderiv (dirT n) χ₁ zt).symm
        rw [h', hχ₁_deriv, SchwartzMap.smulLeftCLM_apply_apply hc, smul_eq_mul]; ring
    rw [hL, hibp]; simp_rw [hR]
  have hint1 : Integrable (fun zt ↦ fderiv ℝ G zt v * χ zt) volume :=
    ((hG_fd.clm_apply continuous_const).mul χ.continuous).integrable_of_hasCompactSupport
      hχ.mul_left
  have hint2 : Integrable (fun zt ↦ (c zt * fderiv ℝ G zt (dirT n)) * χ zt) volume :=
    ((hc_cont.mul (hG_fd.clm_apply continuous_const)).mul
      χ.continuous).integrable_of_hasCompactSupport hχ.mul_left
  have hint3 : Integrable (fun zt ↦ G zt * (∂_{v} χ : SchwartzHn n) zt) volume :=
    (hF.continuous.mul (∂_{v} χ : SchwartzHn n).continuous).integrable_of_hasCompactSupport
      hcs_dv.mul_left
  have hint4 : Integrable (fun zt ↦ G zt * (c zt * (∂_{dirT n} χ : SchwartzHn n) zt)) volume :=
    (hF.continuous.mul (hc_cont.mul
      (∂_{dirT n} χ : SchwartzHn n).continuous)).integrable_of_hasCompactSupport
      (hcs_dT.mul_left).mul_left
  simp_rw [add_mul, mul_add]
  rw [integral_add hint1 hint2]
  change _ = -(∫ zt, G zt * (∂_{v} χ : SchwartzHn n) zt +
    G zt * (c zt * (∂_{dirT n} χ : SchwartzHn n) zt))
  rw [integral_add hint3 hint4, h1, h2]
  simp only [neg_add_rev]; ring

private lemma smooth_ibp_vecX (j : Fin n) {F : HeisenbergHn n → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (F ∘ (HeisenbergHn.toProd n).symm))
    (χ : SchwartzHn n) (hχ : HasCompactSupport (⇑χ)) :
    ∫ g, rawVecX j F g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) =
      -∫ g, F g * vecX j χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) := by
  let L : (EuclideanSpace ℂ (Fin n) × ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.smulRight Complex.imCLM (1 / 2 : ℂ)).comp
      (((EuclideanSpace.proj j).restrictScalars ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin n)) ℝ))
  have hL_eq : (⇑L : _ → ℂ) = fun w ↦ (1 / 2 : ℂ) * ((w.1 j).im : ℂ) := funext fun w ↦ by
    simp [L, Complex.real_smul, mul_comm]
  have hc_tg : (fun w : EuclideanSpace ℂ (Fin n) × ℝ ↦
      (1 / 2 : ℂ) * ((w.1 j).im : ℂ)).HasTemperateGrowth := hL_eq ▸ L.hasTemperateGrowth
  have hcT : ∀ zt, fderiv ℝ (fun w : EuclideanSpace ℂ (Fin n) × ℝ ↦
      (1 / 2 : ℂ) * ((w.1 j).im : ℂ)) zt (dirT n) = 0 := fun zt ↦ by
    rw [← hL_eq, L.fderiv, dirT_def]; simp [L]
  have hibp := smooth_ibp_dir_plus hF (dirX j) hc_tg hcT (hL_eq ▸ L.continuous) χ hχ
  have hL : ∫ g, rawVecX j F g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) =
      ∫ zt, (fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) zt (dirX j) +
        (1 / 2 : ℂ) * ((zt.1 j).im : ℂ) *
          fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) zt (dirT n)) * χ zt := by
    rw [← (measurePreserving_toProd n).integral_comp'
      (f := (HeisenbergHn.toProd n).toMeasurableEquiv) (fun zt ↦ (fderiv ℝ (F ∘
        (HeisenbergHn.toProd n).symm) zt (dirX j) + (1 / 2 : ℂ) * ((zt.1 j).im : ℂ) *
          fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) zt (dirT n)) * χ zt)]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only
    rw [rawVecX_eq_fderiv j ((hF.differentiable (by norm_num)).differentiableAt)]
    simp [HeisenbergHn.toProd_apply]
  have hR : ∫ g, F g * vecX j χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) =
      ∫ zt, F ((HeisenbergHn.toProd n).symm zt) *
        (∂_{dirX j} χ zt + (1 / 2 : ℂ) * ((zt.1 j).im : ℂ) * ∂_{dirT n} χ zt) := by
    rw [← (measurePreserving_toProd n).integral_comp'
      (f := (HeisenbergHn.toProd n).toMeasurableEquiv) (fun zt ↦ F ((HeisenbergHn.toProd n).symm
        zt) * (∂_{dirX j} χ zt + (1 / 2 : ℂ) * ((zt.1 j).im : ℂ) * ∂_{dirT n} χ zt))]
    refine integral_congr_ae (.of_forall fun g ↦ ?_); simp [vecX_apply]
  rw [hL, hR]; exact hibp

private lemma smooth_ibp_vecY (j : Fin n) {F : HeisenbergHn n → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (F ∘ (HeisenbergHn.toProd n).symm))
    (χ : SchwartzHn n) (hχ : HasCompactSupport (⇑χ)) :
    ∫ g, rawVecY j F g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) =
      -∫ g, F g * vecY j χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) := by
  let L : (EuclideanSpace ℂ (Fin n) × ℝ) →L[ℝ] ℂ :=
    -((ContinuousLinearMap.smulRight Complex.reCLM (1 / 2 : ℂ)).comp
      (((EuclideanSpace.proj j).restrictScalars ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℂ (Fin n)) ℝ)))
  have hL_eq : (⇑L : _ → ℂ) = fun w ↦ -((1 / 2 : ℂ) * ((w.1 j).re : ℂ)) := funext fun w ↦ by
    simp [L, Complex.real_smul, mul_comm]
  have hc_tg : (fun w : EuclideanSpace ℂ (Fin n) × ℝ ↦
      -((1 / 2 : ℂ) * ((w.1 j).re : ℂ))).HasTemperateGrowth := hL_eq ▸ L.hasTemperateGrowth
  have hcT : ∀ zt, fderiv ℝ (fun w : EuclideanSpace ℂ (Fin n) × ℝ ↦
      -((1 / 2 : ℂ) * ((w.1 j).re : ℂ))) zt (dirT n) = 0 := fun zt ↦ by
    rw [← hL_eq, L.fderiv, dirT_def]; simp [L]
  have hibp := smooth_ibp_dir_plus hF (dirY j) hc_tg hcT (hL_eq ▸ L.continuous) χ hχ
  have hL : ∫ g, rawVecY j F g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) =
      ∫ zt, (fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) zt (dirY j) +
        -((1 / 2 : ℂ) * ((zt.1 j).re : ℂ)) *
          fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) zt (dirT n)) * χ zt := by
    rw [← (measurePreserving_toProd n).integral_comp'
      (f := (HeisenbergHn.toProd n).toMeasurableEquiv) (fun zt ↦ (fderiv ℝ (F ∘
        (HeisenbergHn.toProd n).symm) zt (dirY j) + -((1 / 2 : ℂ) * ((zt.1 j).re : ℂ)) *
          fderiv ℝ (F ∘ (HeisenbergHn.toProd n).symm) zt (dirT n)) * χ zt)]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only
    rw [rawVecY_eq_fderiv j ((hF.differentiable (by norm_num)).differentiableAt)]
    simp [HeisenbergHn.toProd_apply, sub_eq_add_neg, neg_mul]
  have hR : ∫ g, F g * vecY j χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) =
      ∫ zt, F ((HeisenbergHn.toProd n).symm zt) *
        (∂_{dirY j} χ zt + -((1 / 2 : ℂ) * ((zt.1 j).re : ℂ)) * ∂_{dirT n} χ zt) := by
    rw [← (measurePreserving_toProd n).integral_comp'
      (f := (HeisenbergHn.toProd n).toMeasurableEquiv) (fun zt ↦ F ((HeisenbergHn.toProd n).symm
        zt) * (∂_{dirY j} χ zt + -((1 / 2 : ℂ) * ((zt.1 j).re : ℂ)) * ∂_{dirT n} χ zt))]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    simp [vecY_apply, sub_eq_add_neg, neg_mul]
  rw [hL, hR]; exact hibp

private lemma shiftTestSchwartz (χ : SchwartzHn n) (hχ : HasCompactSupport (⇑χ))
    (h : HeisenbergHn n) :
    ∃ χ_h : SchwartzHn n, HasCompactSupport (⇑χ_h) ∧
      ∀ zt, χ_h zt = χ (HeisenbergHn.toProd n (h * (HeisenbergHn.toProd n).symm zt)) := by
  have hinnerC_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦ inner ℂ q.1 q.2) :=
    (IsBoundedBilinearMap.contDiff
      { add_left := fun x₁ x₂ y ↦ inner_add_left x₁ x₂ y
        smul_left := fun r x y ↦ by
          dsimp only
          change inner ℂ ((r : ℂ) • x) y = r • inner ℂ x y
          rw [inner_smul_left]; simp
        add_right := fun x y₁ y₂ ↦ inner_add_right x y₁ y₂
        smul_right := fun r x y ↦ by
          dsimp only
          change inner ℂ x ((r : ℂ) • y) = r • inner ℂ x y
          rw [inner_smul_right]; simp
        bound := ⟨1, zero_lt_one, fun x y ↦ by simpa using norm_inner_le_norm x y⟩ }).of_le
      le_top
  let L : (EuclideanSpace ℂ (Fin n) × ℝ) → EuclideanSpace ℂ (Fin n) × ℝ :=
    fun zt ↦ (h.horiz + zt.1, h.vert + zt.2 + (1 / 2 : ℝ) * (inner ℂ zt.1 h.horiz).im)
  have hL_smooth : ContDiff ℝ (⊤ : ℕ∞) L :=
    (contDiff_const.add contDiff_fst).prodMk ((contDiff_const.add contDiff_snd).add
      (contDiff_const.mul (Complex.imCLM.contDiff.comp
        (hinnerC_smooth.comp (contDiff_fst.prodMk contDiff_const)))))
  let homeo : (EuclideanSpace ℂ (Fin n) × ℝ) ≃ₜ (EuclideanSpace ℂ (Fin n) × ℝ) :=
    (HeisenbergHn.toProd n).symm.trans ((Homeomorph.mulLeft h).trans (HeisenbergHn.toProd n))
  have hcs : HasCompactSupport (fun zt ↦ χ (L zt)) := hχ.comp_homeomorph homeo
  exact ⟨hcs.toSchwartzMap ((χ.smooth ⊤).comp hL_smooth), hcs, fun zt ↦ rfl⟩

private lemma mollified_pairing_integrable_prod {ε : ℝ} (hε : 0 < ε)
    {w : HeisenbergHn n → ℂ} {Cw : ℝ} (hw_meas : AEStronglyMeasurable w (haarMeasure n))
    (hw_bd : ∀ g, ‖w g‖ ≤ Cw) {ψ : HeisenbergHn n → ℂ} (hψ_int : Integrable ψ (haarMeasure n)) :
    Integrable (fun p : HeisenbergHn n × HeisenbergHn n ↦
      (mollifierFun n ε p.1 : ℂ) * w (p.1⁻¹ * p.2) * ψ p.2)
      ((haarMeasure n).prod (haarMeasure n)) := by
  let w₀ := hw_meas.mk w
  have hw₀_sm : StronglyMeasurable w₀ := hw_meas.stronglyMeasurable_mk
  let Sm := toMeasurable (haarMeasure n) {g | w g ≠ w₀ g}
  have hSm_m : MeasurableSet Sm := measurableSet_toMeasurable (haarMeasure n) _
  have hSm_null : haarMeasure n Sm = 0 :=
    (measure_toMeasurable _).trans (ae_iff.mp hw_meas.ae_eq_mk)
  have hm : MeasurableSet {p : HeisenbergHn n × HeisenbergHn n | p.1⁻¹ * p.2 ∈ Sm} :=
    hSm_m.preimage (continuous_fst.inv.mul continuous_snd).measurable
  have hprod_null : (haarMeasure n).prod (haarMeasure n)
      {p : HeisenbergHn n × HeisenbergHn n | p.1⁻¹ * p.2 ∈ Sm} = 0 :=
    (Measure.measure_prod_null hm).mpr (.of_forall fun h ↦ by
      change haarMeasure n ((fun g : HeisenbergHn n ↦ h⁻¹ * g) ⁻¹' Sm) = 0
      rw [(measurePreserving_mul_left n h⁻¹).measure_preimage hSm_m.nullMeasurableSet, hSm_null])
  have hae_prod : (fun p : HeisenbergHn n × HeisenbergHn n ↦ w (p.1⁻¹ * p.2)) =ᵐ[
      (haarMeasure n).prod (haarMeasure n)] fun p ↦ w₀ (p.1⁻¹ * p.2) :=
    measure_mono_null (fun _ hp ↦ subset_toMeasurable (haarMeasure n) _ hp) hprod_null
  have hm_w : AEStronglyMeasurable (fun p : HeisenbergHn n × HeisenbergHn n ↦ w (p.1⁻¹ * p.2))
      ((haarMeasure n).prod (haarMeasure n)) :=
    ⟨fun p ↦ w₀ (p.1⁻¹ * p.2),
      hw₀_sm.comp_measurable (continuous_fst.inv.mul continuous_snd).measurable, hae_prod⟩
  have hm_all : AEStronglyMeasurable (fun p : HeisenbergHn n × HeisenbergHn n ↦
      (mollifierFun n ε p.1 : ℂ) * w (p.1⁻¹ * p.2) * ψ p.2)
      ((haarMeasure n).prod (haarMeasure n)) :=
    ((Complex.ofRealCLM.continuous.comp ((contDiff_mollifierFun n ε).continuous.comp
      (HeisenbergHn.toProd n).continuous)).comp continuous_fst).aestronglyMeasurable.mul
      hm_w |>.mul (hψ_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  have hint_bd : Integrable (fun p : HeisenbergHn n × HeisenbergHn n ↦
      Cw * (mollifierFun n ε p.1 * ‖ψ p.2‖)) ((haarMeasure n).prod (haarMeasure n)) :=
    ((integrable_mollifierFun n hε).mul_prod hψ_int.norm).const_mul Cw
  refine hint_bd.mono' hm_all (.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mollifierFun_nonneg n hε p.1)]
  calc mollifierFun n ε p.1 * ‖w (p.1⁻¹ * p.2)‖ * ‖ψ p.2‖
      ≤ mollifierFun n ε p.1 * Cw * ‖ψ p.2‖ := by
        gcongr
        · exact mollifierFun_nonneg n hε p.1
        · exact hw_bd _
    _ = Cw * (mollifierFun n ε p.1 * ‖ψ p.2‖) := by ring

private lemma mollified_vec_fubini {u v : HeisenbergHn n → ℂ} {Cu Cv : ℝ}
    (hu_meas : AEStronglyMeasurable u (haarMeasure n)) (hu_bd : ∀ g, ‖u g‖ ≤ Cu)
    (hv_meas : AEStronglyMeasurable v (haarMeasure n)) (hv_bd : ∀ g, ‖v g‖ ≤ Cv)
    (D_op : SchwartzHn n →L[ℂ] SchwartzHn n)
    (rawD : (HeisenbergHn n → ℂ) → HeisenbergHn n → ℂ)
    (hraw_left : ∀ h (F : HeisenbergHn n → ℂ) g, rawD (leftTransFun h F) g = rawD F (h⁻¹ * g))
    (hraw_sch : ∀ (χ : SchwartzHn n) g,
      rawD (χ ∘ HeisenbergHn.toProd n) g = D_op χ (HeisenbergHn.toProd n g))
    (hweak : ∀ (χ : SchwartzHn n), HasCompactSupport (⇑χ) →
      ∫ g, u g * D_op χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) =
        -∫ g, v g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n))
    {ε : ℝ} (hε : 0 < ε) (u_ε v_ε : HeisenbergHn n → ℂ)
    (huε : ∀ g, u_ε g = ∫ h, (mollifierFun n ε h : ℂ) * u (h⁻¹ * g) ∂(haarMeasure n))
    (hvε : ∀ g, v_ε g = ∫ h, (mollifierFun n ε h : ℂ) * v (h⁻¹ * g) ∂(haarMeasure n))
    (hibp : ∀ (χ : SchwartzHn n), HasCompactSupport (⇑χ) →
      ∫ g, rawD u_ε g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) =
        -∫ g, u_ε g * D_op χ (HeisenbergHn.toProd n g) ∂(haarMeasure n))
    (χ : SchwartzHn n) (hχ : HasCompactSupport (⇑χ)) :
    ∫ g, rawD u_ε g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) =
      ∫ g, v_ε g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) := by
  have : (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hint_χ : Integrable (fun g ↦ χ (HeisenbergHn.toProd n g)) (haarMeasure n) :=
    ((measurePreserving_toProd n).integrable_comp_emb
      (HeisenbergHn.toProd n).measurableEmbedding).mpr χ.integrable
  have hint_Dχ : Integrable (fun g ↦ D_op χ (HeisenbergHn.toProd n g)) (haarMeasure n) :=
    ((measurePreserving_toProd n).integrable_comp_emb
      (HeisenbergHn.toProd n).measurableEmbedding).mpr (D_op χ).integrable
  have hint_u : Integrable (fun p : HeisenbergHn n × HeisenbergHn n ↦
      (mollifierFun n ε p.1 : ℂ) * u (p.1⁻¹ * p.2) * D_op χ (HeisenbergHn.toProd n p.2))
      ((haarMeasure n).prod (haarMeasure n)) :=
    mollified_pairing_integrable_prod hε hu_meas hu_bd hint_Dχ
  have hint_v : Integrable (fun p : HeisenbergHn n × HeisenbergHn n ↦
      (mollifierFun n ε p.1 : ℂ) * v (p.1⁻¹ * p.2) * χ (HeisenbergHn.toProd n p.2))
      ((haarMeasure n).prod (haarMeasure n)) :=
    mollified_pairing_integrable_prod hε hv_meas hv_bd hint_χ
  rw [hibp χ hχ]
  calc -∫ g, u_ε g * D_op χ (HeisenbergHn.toProd n g) ∂(haarMeasure n)
      = -∫ g, (∫ h, (mollifierFun n ε h : ℂ) * u (h⁻¹ * g) *
          D_op χ (HeisenbergHn.toProd n g) ∂(haarMeasure n)) ∂(haarMeasure n) := by
        congr 1; refine integral_congr_ae (.of_forall fun g ↦ ?_)
        dsimp only; rw [huε g, ← integral_mul_const]
    _ = -∫ h, (∫ g, (mollifierFun n ε h : ℂ) * u (h⁻¹ * g) *
          D_op χ (HeisenbergHn.toProd n g) ∂(haarMeasure n)) ∂(haarMeasure n) := by
        congr 1
        exact integral_integral_swap (f := fun g h ↦ (mollifierFun n ε h : ℂ) * u (h⁻¹ * g) *
          D_op χ (HeisenbergHn.toProd n g)) hint_u.swap
    _ = ∫ h, (mollifierFun n ε h : ℂ) * (∫ g, v (h⁻¹ * g) *
          χ (HeisenbergHn.toProd n g) ∂(haarMeasure n)) ∂(haarMeasure n) := by
        rw [← integral_neg]; refine integral_congr_ae (.of_forall fun h ↦ ?_)
        have hpull : -(∫ g, (mollifierFun n ε h : ℂ) * u (h⁻¹ * g) *
            D_op χ (HeisenbergHn.toProd n g) ∂(haarMeasure n)) =
            (mollifierFun n ε h : ℂ) * (-(∫ g, u (h⁻¹ * g) *
              D_op χ (HeisenbergHn.toProd n g) ∂(haarMeasure n))) := by
          simp_rw [mul_assoc, integral_const_mul, ← mul_neg]
        dsimp only; rw [hpull]; congr 1
        obtain ⟨χ_h, hχ_h, hχ_h_eq⟩ := shiftTestSchwartz χ hχ h
        have hsubst_u : ∫ g, u (h⁻¹ * g) * D_op χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) =
            ∫ g', u g' * D_op χ_h (HeisenbergHn.toProd n g') ∂(haarMeasure n) := by
          have hmp := measurePreserving_mul_left n h
          rw [← hmp.integral_comp' (f := (Homeomorph.mulLeft h).toMeasurableEquiv)
            (fun g ↦ u (h⁻¹ * g) * D_op χ (HeisenbergHn.toProd n g))]
          refine integral_congr_ae (.of_forall fun g' ↦ ?_)
          simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_mulLeft,
            inv_mul_cancel_left]
          have hvec : D_op χ_h (HeisenbergHn.toProd n g') =
              D_op χ (HeisenbergHn.toProd n (h * g')) := by
            rw [← hraw_sch, ← hraw_sch]
            have heq : (χ_h ∘ HeisenbergHn.toProd n) =
                leftTransFun h⁻¹ (χ ∘ HeisenbergHn.toProd n) := funext fun w ↦ by
              simp [leftTransFun_apply, hχ_h_eq]
            rw [heq, hraw_left, inv_inv]
          rw [hvec]
        have hsubst_v : ∫ g, v (h⁻¹ * g) * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) =
            ∫ g', v g' * χ_h (HeisenbergHn.toProd n g') ∂(haarMeasure n) := by
          have hmp := measurePreserving_mul_left n h
          rw [← hmp.integral_comp' (f := (Homeomorph.mulLeft h).toMeasurableEquiv)
            (fun g ↦ v (h⁻¹ * g) * χ (HeisenbergHn.toProd n g))]
          refine integral_congr_ae (.of_forall fun g' ↦ ?_); simp [hχ_h_eq]
        rw [hsubst_u, hsubst_v, hweak χ_h hχ_h, neg_neg]
    _ = ∫ g, v_ε g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) := by
        have heq_in : (fun h ↦ (mollifierFun n ε h : ℂ) * (∫ g, v (h⁻¹ * g) *
            χ (HeisenbergHn.toProd n g) ∂(haarMeasure n))) =
            fun h ↦ ∫ g, (mollifierFun n ε h : ℂ) * v (h⁻¹ * g) *
              χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) := funext fun h ↦ by
          rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun g ↦ by ring)
        rw [heq_in, integral_integral_swap (f := fun h g ↦ (mollifierFun n ε h : ℂ) *
          v (h⁻¹ * g) * χ (HeisenbergHn.toProd n g)) hint_v]
        refine integral_congr_ae (.of_forall fun g ↦ ?_)
        dsimp only
        rw [hvε g, ← integral_mul_const]

private lemma continuous_eq_of_integral_schwartz_eq
    {A B : HeisenbergHn n → ℂ} (hA : Continuous (A ∘ (HeisenbergHn.toProd n).symm))
    (hB : Continuous (B ∘ (HeisenbergHn.toProd n).symm))
    (hint : ∀ (χ : SchwartzHn n), HasCompactSupport (⇑χ) →
      ∫ g, A g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) =
        ∫ g, B g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n)) :
    ∀ g, A g = B g := by
  have : (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let F : EuclideanSpace ℂ (Fin n) × ℝ → ℂ := fun zt ↦
    A ((HeisenbergHn.toProd n).symm zt) - B ((HeisenbergHn.toProd n).symm zt)
  have hF_cont : Continuous F := hA.sub hB
  have hae : ∀ᵐ zt ∂(volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ)), F zt = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hF_cont.locallyIntegrable fun θ hθ hθc ↦ ?_
    let χ : SchwartzHn n := (hθc.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hθ)
    have hχ_cs : HasCompactSupport (⇑χ) := hθc.comp_left Complex.ofReal_zero
    have h1 := hint χ hχ_cs
    have hA_eq := (measurePreserving_toProd n).integral_comp'
      (f := (HeisenbergHn.toProd n).toMeasurableEquiv)
      (fun zt ↦ A ((HeisenbergHn.toProd n).symm zt) * (θ zt : ℂ))
    have hB_eq := (measurePreserving_toProd n).integral_comp'
      (f := (HeisenbergHn.toProd n).toMeasurableEquiv)
      (fun zt ↦ B ((HeisenbergHn.toProd n).symm zt) * (θ zt : ℂ))
    change ∫ g, A g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) = _ at hA_eq
    change ∫ g, B g * χ (HeisenbergHn.toProd n g) ∂(haarMeasure n) = _ at hB_eq
    rw [hA_eq, hB_eq] at h1
    have hintA : Integrable (fun zt ↦ A ((HeisenbergHn.toProd n).symm zt) * (θ zt : ℂ)) volume :=
      (hA.mul (Complex.continuous_ofReal.comp hθ.continuous)).integrable_of_hasCompactSupport
        hχ_cs.mul_left
    have hintB : Integrable (fun zt ↦ B ((HeisenbergHn.toProd n).symm zt) * (θ zt : ℂ)) volume :=
      (hB.mul (Complex.continuous_ofReal.comp hθ.continuous)).integrable_of_hasCompactSupport
        hχ_cs.mul_left
    have hsub : ∫ zt, θ zt • F zt =
        (∫ zt, A ((HeisenbergHn.toProd n).symm zt) * (θ zt : ℂ)) -
          ∫ zt, B ((HeisenbergHn.toProd n).symm zt) * (θ zt : ℂ) := by
      rw [← integral_sub hintA hintB]
      refine integral_congr_ae (.of_forall fun zt ↦ ?_)
      simp [F, Complex.real_smul]; ring
    rw [hsub, h1, sub_self]
  have heq_zt : ∀ zt, F zt = 0 := fun zt ↦
    congrFun ((hF_cont.ae_eq_iff_eq (μ := volume) continuous_const).mp hae) zt
  intro g
  simpa [F, sub_eq_zero] using heq_zt (HeisenbergHn.toProd n g)

/-- Classical $X_j$ differential equation for the smoothed kernel. -/
theorem rawVecX_smoothKernelOp (n : ℕ) (lam : ℝ)
    (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)) {C : ℝ} (hC : 0 ≤ C)
    (hk_bd : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n)
    (hweak : IsWeakVecX (fun g ↦ l2Pairing (k g (schwartzToL2 n φ)) ψ) j
      (fun g ↦ (Complex.I * lam) * l2Pairing (k g (schwartzToL2 n (opQ j φ))) ψ))
    (ε : ℝ) (hε : 0 < ε) (g : HeisenbergHn n) :
    rawVecX j
        (fun h ↦ l2Pairing (smoothKernelOp n k hC hk_bd hk_meas ε hε h (schwartzToL2 n φ)) ψ) g =
      (Complex.I * lam) *
        l2Pairing (smoothKernelOp n k hC hk_bd hk_meas ε hε g (schwartzToL2 n (opQ j φ))) ψ := by
  let u_ε : HeisenbergHn n → ℂ := fun h ↦
    l2Pairing (smoothKernelOp n k hC hk_bd hk_meas ε hε h (schwartzToL2 n φ)) ψ
  let v_ε : HeisenbergHn n → ℂ := fun h ↦
    (Complex.I * lam) *
      l2Pairing (smoothKernelOp n k hC hk_bd hk_meas ε hε h (schwartzToL2 n (opQ j φ))) ψ
  have hu_sm : ContDiff ℝ (⊤ : ℕ∞) (u_ε ∘ (HeisenbergHn.toProd n).symm) :=
    contDiff_smoothKernelOp n k hC hk_bd hk_meas ε hε (schwartzToL2 n φ) ψ
  have hv_sm : ContDiff ℝ (⊤ : ℕ∞) (v_ε ∘ (HeisenbergHn.toProd n).symm) :=
    contDiff_const.mul (contDiff_smoothKernelOp n k hC hk_bd hk_meas ε hε
      (schwartzToL2 n (opQ j φ)) ψ)
  have hraw_cont : Continuous (rawVecX j u_ε ∘ (HeisenbergHn.toProd n).symm) := by
    have heq : (rawVecX j u_ε ∘ (HeisenbergHn.toProd n).symm) = fun zt ↦
        fderiv ℝ (u_ε ∘ (HeisenbergHn.toProd n).symm) zt (dirX j) +
          (1 / 2 : ℂ) * ((zt.1 j).im : ℂ) *
            fderiv ℝ (u_ε ∘ (HeisenbergHn.toProd n).symm) zt (dirT n) := funext fun zt ↦ by
      dsimp only [Function.comp_apply]
      rw [rawVecX_eq_fderiv j ((hu_sm.differentiable (by norm_num)).differentiableAt)]; simp
    rw [heq]
    have hfd : Continuous (fderiv ℝ (u_ε ∘ (HeisenbergHn.toProd n).symm)) :=
      (hu_sm.fderiv_right (m := 0) (by norm_num)).continuous
    exact (hfd.clm_apply continuous_const).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.comp
        ((EuclideanSpace.proj j).continuous.comp continuous_fst)))).mul
        (hfd.clm_apply continuous_const))
  refine continuous_eq_of_integral_schwartz_eq hraw_cont hv_sm.continuous (fun χ hχ ↦ ?_) g
  refine mollified_vec_fubini (Cu := C * ‖schwartzToL2 n φ‖ * ‖ψ‖)
    (Cv := |lam| * (C * ‖schwartzToL2 n (opQ j φ)‖ * ‖ψ‖))
    (hk_meas (schwartzToL2 n φ) ψ) (fun h ↦ ?_)
    ((continuous_const.aestronglyMeasurable).mul (hk_meas (schwartzToL2 n (opQ j φ)) ψ))
    (fun h ↦ ?_) (vecX j) (rawVecX j) (rawVecX_leftTrans j) (rawVecX_schwartz j)
    hweak hε u_ε v_ε
    (fun h ↦ l2Pairing_smoothKernelOp n k hC hk_bd hk_meas ε hε h _ _)
    (fun h ↦ by
      dsimp only [v_ε]; rw [l2Pairing_smoothKernelOp, smoothKernelPairing, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun r ↦ ?_); dsimp only [Pi.mul_apply]; ring)
    (smooth_ibp_vecX j hu_sm) χ hχ
  · rw [l2Pairing_def]
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (((k h).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hk_bd h) (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring))
  · simp only [Pi.mul_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    rw [l2Pairing_def]
    have h1 := norm_inner_le_norm (𝕜 := ℂ) ψ ((k h) (schwartzToL2 n (opQ j φ)))
    have h2 : ‖ψ‖ * ‖(k h) (schwartzToL2 n (opQ j φ))‖ ≤
        C * ‖schwartzToL2 n (opQ j φ)‖ * ‖ψ‖ := by
      refine (mul_le_mul_of_nonneg_left (((k h).le_opNorm (schwartzToL2 n (opQ j φ))).trans
        (mul_le_mul_of_nonneg_right (hk_bd h) (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_
      ring
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)

/-- Classical $Y_j$ differential equation for the smoothed kernel. -/
theorem rawVecY_smoothKernelOp (n : ℕ)
    (k : HeisenbergHn n → (L2Rn n →L[ℂ] L2Rn n)) {C : ℝ} (hC : 0 ≤ C)
    (hk_bd : ∀ g, ‖k g‖ ≤ C)
    (hk_meas : ∀ φ ψ : L2Rn n, AEStronglyMeasurable (fun g ↦ l2Pairing (k g φ) ψ) (haarMeasure n))
    (j : Fin n) (φ : SchwartzRn n) (ψ : L2Rn n)
    (hweak : IsWeakVecY (fun g ↦ l2Pairing (k g (schwartzToL2 n φ)) ψ) j
      (fun g ↦ l2Pairing (k g (schwartzToL2 n (opP j φ))) ψ))
    (ε : ℝ) (hε : 0 < ε) (g : HeisenbergHn n) :
    rawVecY j
        (fun h ↦ l2Pairing (smoothKernelOp n k hC hk_bd hk_meas ε hε h (schwartzToL2 n φ)) ψ) g =
      l2Pairing (smoothKernelOp n k hC hk_bd hk_meas ε hε g (schwartzToL2 n (opP j φ))) ψ := by
  let u_ε : HeisenbergHn n → ℂ := fun h ↦
    l2Pairing (smoothKernelOp n k hC hk_bd hk_meas ε hε h (schwartzToL2 n φ)) ψ
  let v_ε : HeisenbergHn n → ℂ := fun h ↦
    l2Pairing (smoothKernelOp n k hC hk_bd hk_meas ε hε h (schwartzToL2 n (opP j φ))) ψ
  have hu_sm : ContDiff ℝ (⊤ : ℕ∞) (u_ε ∘ (HeisenbergHn.toProd n).symm) :=
    contDiff_smoothKernelOp n k hC hk_bd hk_meas ε hε (schwartzToL2 n φ) ψ
  have hv_sm : ContDiff ℝ (⊤ : ℕ∞) (v_ε ∘ (HeisenbergHn.toProd n).symm) :=
    contDiff_smoothKernelOp n k hC hk_bd hk_meas ε hε (schwartzToL2 n (opP j φ)) ψ
  have hraw_cont : Continuous (rawVecY j u_ε ∘ (HeisenbergHn.toProd n).symm) := by
    have heq : (rawVecY j u_ε ∘ (HeisenbergHn.toProd n).symm) = fun zt ↦
        fderiv ℝ (u_ε ∘ (HeisenbergHn.toProd n).symm) zt (dirY j) -
          (1 / 2 : ℂ) * ((zt.1 j).re : ℂ) *
            fderiv ℝ (u_ε ∘ (HeisenbergHn.toProd n).symm) zt (dirT n) := funext fun zt ↦ by
      dsimp only [Function.comp_apply]
      rw [rawVecY_eq_fderiv j ((hu_sm.differentiable (by norm_num)).differentiableAt)]; simp
    rw [heq]
    have hfd : Continuous (fderiv ℝ (u_ε ∘ (HeisenbergHn.toProd n).symm)) :=
      (hu_sm.fderiv_right (m := 0) (by norm_num)).continuous
    exact (hfd.clm_apply continuous_const).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
        ((EuclideanSpace.proj j).continuous.comp continuous_fst)))).mul
        (hfd.clm_apply continuous_const))
  refine continuous_eq_of_integral_schwartz_eq hraw_cont hv_sm.continuous (fun χ hχ ↦ ?_) g
  refine mollified_vec_fubini (Cu := C * ‖schwartzToL2 n φ‖ * ‖ψ‖)
    (Cv := C * ‖schwartzToL2 n (opP j φ)‖ * ‖ψ‖)
    (hk_meas (schwartzToL2 n φ) ψ) (fun h ↦ ?_)
    (hk_meas (schwartzToL2 n (opP j φ)) ψ) (fun h ↦ ?_)
    (vecY j) (rawVecY j) (rawVecY_leftTrans j) (rawVecY_schwartz j)
    hweak hε u_ε v_ε
    (fun h ↦ l2Pairing_smoothKernelOp n k hC hk_bd hk_meas ε hε h _ _)
    (fun h ↦ l2Pairing_smoothKernelOp n k hC hk_bd hk_meas ε hε h _ _)
    (smooth_ibp_vecY j hu_sm) χ hχ <;>
  · rw [l2Pairing_def]
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (((k _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hk_bd _) (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring))

end SmoothKernel

end Papers.arxiv_2610_40508
