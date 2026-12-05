/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian M. Escobar Ruiz, Miguel E. Gómez
   Quintanar, Lidia Jiménez-Lara, Jaume Llibre, "Singular barriers and quartic integrability
   breaking in the TTW system", arXiv:2606.22322 (v2), https://arxiv.org/abs/2606.22322v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Papers.arxiv_2606_22322.PolarAveraging
public import TauCeti.Analysis.Calculus.ContinuousMap.Local
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Energy-Surface Parametrization $s = S_\varepsilon(\theta, r, \alpha)$

This module establishes the Hadamard division helper on smooth parameter families and proves
the local Implicit Function Theorem parametrization $s = S_\varepsilon(\theta, r, \alpha)$ of the
energy surface $\mathcal{H}_{\gamma, \varepsilon a}(r, \theta, s, \alpha) = h$ near
$\varepsilon = 0$, $s = h - r$ (`arXiv:2606.22322v2`, Section 4,
`\label{eq:avg-energy}`–`\label{eq:avg-s-first-order}`):
$$S_\varepsilon(\theta, r, \alpha) = h - r - \varepsilon a
  \Bigl(\frac{r}{2} + R(r)\cos\theta\Bigr)
  \Bigl(\frac{h-r}{2} + R(h-r)\cos(\theta+\alpha)\Bigr) + O(\varepsilon^2).$$

## Main declarations

* `Papers.arxiv_2606_22322.hadamardQuot`: smooth Hadamard division quotient for parameter
  families vanishing at $\varepsilon = 0$.
* `Papers.arxiv_2606_22322.exists_energySurface_param`: local $C^\infty$ Implicit Function
  Theorem parameterization $s = S_\varepsilon(\theta, r, \alpha)$ of $\mathcal{H} = h$ with
  $2\pi$-periodicity in $\theta$ and $O(\varepsilon^2)$ Taylor expansion.

## Source correspondence

* Energy-surface Implicit Function Theorem and $O(\varepsilon)$ expansion:
  `main_JBC_.tex`, Section 4 (`\label{eq:avg-energy}` at line
  521, `\label{eq:avg-s-first-order}` at line 546; lines 516–548).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

universe u v

namespace Papers.arxiv_2606_22322

open TauCeti ContinuousLinearMap Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff

/-! ### 1. Hadamard division lemma for smooth parameter families -/

/-- Hadamard's lemma on `ℝ × X`: if `g : ℝ × X → F` is $C^\infty$ and `g (0, x) = 0` for
all `x`, then `g (ε, x) = ε • hadamardQuot g ε x` for a $C^\infty$ function
`hadamardQuot g : ℝ → X → F` satisfying `hadamardQuot g 0 x = fderiv ℝ (fun e ↦ g (e, x)) 0 1`. -/
def hadamardQuot {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ × X → F) (ε : ℝ) (x : X) : F :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ (fun e ↦ g (e, x)) (s * ε) (1 : ℝ)

lemma hadamardQuot_apply {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ × X → F) (ε : ℝ) (x : X) :
    hadamardQuot g ε x =
      ∫ s in (0 : ℝ)..1, fderiv ℝ (fun e ↦ g (e, x)) (s * ε) (1 : ℝ) :=
  rfl

lemma hadamardQuot_zero {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : ℝ × X → F) (x : X) :
    hadamardQuot g 0 x = fderiv ℝ (fun e ↦ g (e, x)) 0 (1 : ℝ) := by
  rw [hadamardQuot_apply]
  have h0 : (fun s : ℝ ↦ fderiv ℝ (fun e ↦ g (e, x)) (s * 0) (1 : ℝ)) =
      fun _ ↦ fderiv ℝ (fun e ↦ g (e, x)) 0 (1 : ℝ) := by
    ext s; rw [mul_zero]
  rw [h0, intervalIntegral.integral_const, sub_zero, one_smul]

lemma smul_hadamardQuot {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : ℝ × X → F} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (h0 : ∀ x, g (0, x) = 0)
    (ε : ℝ) (x : X) :
    ε • hadamardQuot g ε x = g (ε, x) := by
  rw [hadamardQuot_apply, ← intervalIntegral.integral_smul]
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ g (τ * ε, x))
        (ε • fderiv ℝ (fun e ↦ g (e, x)) (s * ε) (1 : ℝ)) s := by
    intro s _
    have hge : DifferentiableAt ℝ (fun e ↦ g (e, x)) (s * ε) :=
      (hg.differentiable (by simp) (s * ε, x)).comp (s * ε)
        (differentiableAt_id.prodMk (differentiableAt_const x))
    have hmul : HasDerivAt (fun τ : ℝ ↦ τ * ε) ε s := by
      simpa using (hasDerivAt_id s).mul_const ε
    refine (hge.hasFDerivAt.comp_hasDerivAt s hmul).congr_deriv ?_
    simp [mul_comm]
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ ε • fderiv ℝ (fun e ↦ g (e, x)) (s * ε) (1 : ℝ)) volume 0 1 := by
    have hcont : Continuous
        (fun s : ℝ ↦ ε • fderiv ℝ (fun e ↦ g (e, x)) (s * ε) (1 : ℝ)) := by
      have hfd : Continuous (fun p : ℝ × X ↦ fderiv ℝ g p ((1 : ℝ), (0 : X))) :=
        ((hg.fderiv_right (m := (0 : ℕ∞))
          (WithTop.coe_le_coe.mpr le_top)).continuous).clm_apply continuous_const
      have hlin : Continuous (fun s : ℝ ↦ (s * ε, x)) :=
        (continuous_id.mul continuous_const).prodMk continuous_const
      refine continuous_const.smul ((hfd.comp hlin).congr fun s ↦ ?_)
      have h1 : HasDerivAt (fun e ↦ g (e, x))
          (fderiv ℝ g (s * ε, x) ((1 : ℝ), (0 : X))) (s * ε) :=
        (hg.differentiable (by simp) (s * ε, x)).hasFDerivAt.comp_hasDerivAt (s * ε)
          ((hasDerivAt_id (s * ε)).prodMk (hasDerivAt_const (s * ε) x))
      have hge : DifferentiableAt ℝ (fun e ↦ g (e, x)) (s * ε) :=
        (hg.differentiable (by simp) (s * ε, x)).comp (s * ε)
          (differentiableAt_id.prodMk (differentiableAt_const x))
      have h2 : HasDerivAt (fun e ↦ g (e, x))
          (fderiv ℝ (fun e ↦ g (e, x)) (s * ε) (1 : ℝ)) (s * ε) := by
        simpa using hge.hasFDerivAt.comp_hasDerivAt (s * ε) (hasDerivAt_id (s * ε))
      exact h1.unique h2
    exact hcont.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp [h0 x]

lemma contDiff_hadamardQuot {X : Type u} {F : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : ℝ × X → F} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × X ↦ hadamardQuot g q.1 q.2) := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × X ↦ fderiv ℝ (fun e ↦ g (e, p.2)) p.1 (1 : ℝ)) := by
    have heq : (fun p : ℝ × X ↦ fderiv ℝ (fun e ↦ g (e, p.2)) p.1 (1 : ℝ)) =
        fun p : ℝ × X ↦ fderiv ℝ g p ((1 : ℝ), (0 : X)) := by
      ext p
      have hd1 : HasDerivAt (fun e ↦ g (e, p.2)) (fderiv ℝ g p ((1 : ℝ), (0 : X))) p.1 :=
        (hg.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      have hge : DifferentiableAt ℝ (fun e ↦ g (e, p.2)) p.1 :=
        (hg.differentiable (by simp) p).comp p.1
          (differentiableAt_id.prodMk (differentiableAt_const p.2))
      have hd2 : HasDerivAt (fun e ↦ g (e, p.2))
          (fderiv ℝ (fun e ↦ g (e, p.2)) p.1 (1 : ℝ)) p.1 := by
        simpa using hge.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_id p.1)
      exact hd2.unique hd1
    rw [heq]
    exact (hg.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const
  let upL : F →L[ℝ] ULift.{u} F :=
    { toLinearMap := ULift.moduleEquiv.symm.toLinearMap, cont := continuous_uliftUp }
  let downL : ULift.{u} F →L[ℝ] F :=
    { toLinearMap := ULift.moduleEquiv.toLinearMap, cont := continuous_uliftDown }
  have hfd_up : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × X ↦ ULift.up.{u} (fderiv ℝ (fun e ↦ g (e, p.2)) p.1 (1 : ℝ))) :=
    upL.contDiff.comp hfd
  let Φ : C(ℝ × X, ULift.{u} F) := ⟨_, hfd_up.continuous⟩
  let L1 : (ℝ × X) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ × X) :=
    ((ContinuousLinearMap.inl ℝ ℝ X).compLeftContinuous ℝ (Set.Icc (0 : ℝ) 1)).comp
      ((ContinuousLinearMap.fst ℝ ℝ X).smulRight
        ⟨fun s : Set.Icc (0 : ℝ) 1 ↦ (s : ℝ), continuous_subtype_val⟩)
  let L2 : (ℝ × X) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ × X) :=
    { toFun := fun q ↦ ⟨fun _ : Set.Icc (0 : ℝ) 1 ↦ ((0 : ℝ), q.2), continuous_const⟩
      map_add' := fun q₁ q₂ ↦ by ext s <;> simp
      map_smul' := fun c q ↦ by ext s <;> simp
      cont := by
        refine AddMonoidHomClass.continuous_of_bound
          ({ toFun := fun q : ℝ × X ↦
              (⟨fun _ : Set.Icc (0 : ℝ) 1 ↦ ((0 : ℝ), q.2), continuous_const⟩ :
                C(Set.Icc (0 : ℝ) 1, ℝ × X))
             map_add' := fun q₁ q₂ ↦ by ext s <;> simp
             map_zero' := by ext s <;> simp } : (ℝ × X) →+ C(Set.Icc (0 : ℝ) 1, ℝ × X))
          1 fun q ↦ ?_
        rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg q)]
        intro s
        simp [Prod.norm_def] }
  let emb : ℝ × X → C(Set.Icc (0 : ℝ) 1, ℝ × X) := fun q ↦
    ⟨fun s : Set.Icc (0 : ℝ) 1 ↦ ((s : ℝ) * q.1, q.2), by fun_prop⟩
  have hemb : ContDiff ℝ (⊤ : ℕ∞) emb := by
    have haff : emb = (L1 + L2) := by
      ext q s
      · simp [emb, L1, L2, mul_comm]
      · simp [emb, L1, L2]
    rw [haff]
    exact (L1 + L2).contDiff
  have hpost : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × X ↦ Φ.comp (emb q)) :=
    (ContinuousMap.contDiff_postcomp (⊤ : ℕ∞) Φ hfd_up).comp hemb
  have hsmooth := downL.contDiff.comp
    ((ContinuousMap.evalCLM (R := ℝ) (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)).contDiff.comp
      ((ContinuousMap.unitIntervalIntegral :
        C(Set.Icc (0 : ℝ) 1, ULift.{u} F) →L[ℝ]
          C(Set.Icc (0 : ℝ) 1, ULift.{u} F)).contDiff.comp hpost))
  have heq : (fun q : ℝ × X ↦ hadamardQuot g q.1 q.2) =
      downL ∘ ContinuousMap.evalCLM (R := ℝ) (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∘
        ContinuousMap.unitIntervalIntegral ∘ fun q : ℝ × X ↦ Φ.comp (emb q) := by
    ext q
    have hev : ContinuousMap.evalCLM (R := ℝ) (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)
        (ContinuousMap.unitIntervalIntegral (Φ.comp (emb q))) =
        ∫ s in (0 : ℝ)..1, Φ (emb q (Set.projIcc 0 1 zero_le_one s)) := by
      simp [ContinuousMap.evalCLM_apply, ContinuousMap.unitIntervalIntegral_apply]
    have hint_eq : (∫ s in (0 : ℝ)..1, Φ (emb q (Set.projIcc 0 1 zero_le_one s))) =
        ∫ s in (0 : ℝ)..1, ULift.up.{u} (fderiv ℝ (fun e ↦ g (e, q.2)) (s * q.1) (1 : ℝ)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      simp [Φ, emb, Set.projIcc_of_mem zero_le_one hs]
    have hint_up : IntervalIntegrable
        (fun s : ℝ ↦ ULift.up.{u} (fderiv ℝ (fun e ↦ g (e, q.2)) (s * q.1) (1 : ℝ))) volume 0 1 :=
      (hfd_up.continuous.comp
        ((continuous_id.mul continuous_const).prodMk continuous_const)).intervalIntegrable 0 1
    have hcomm : downL (∫ s in (0 : ℝ)..1,
        ULift.up.{u} (fderiv ℝ (fun e ↦ g (e, q.2)) (s * q.1) (1 : ℝ))) =
        ∫ s in (0 : ℝ)..1, downL (ULift.up.{u} (fderiv ℝ (fun e ↦ g (e, q.2)) (s * q.1) (1 : ℝ))) :=
      (downL.intervalIntegral_comp_comm hint_up).symm
    dsimp only [Function.comp_apply]
    rw [hev, hint_eq, hcomm, hadamardQuot_apply]
    rfl
  rw [heq]
  exact hsmooth

/-! ### 2. Local energy-surface parametrization $s = S_\varepsilon(\theta, r, \alpha)$ -/

lemma polarRadialFactor_le {γ q : ℝ} (hγ : 0 < γ) (hq : barrierScale γ < q) (θ : ℝ) :
    q / 2 + polarRadius γ q * Real.cos θ ≤ q := by
  have hR := polarRadius_pos hγ hq
  have hlt := polarRadius_lt_half hγ hq
  have hcos := Real.cos_le_one θ
  nlinarith

lemma polarRadius_ge_of_shift {γ δ s : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hs : barrierScale γ + 2 * δ ≤ s) :
    Real.sqrt (barrierScale γ * δ) ≤ polarRadius γ s := by
  have hc := barrierScale_pos hγ
  have hsc : barrierScale γ < s := by linarith
  have hsub : 4 * (barrierScale γ * δ) ≤ s ^ 2 - barrierScale γ ^ 2 := by nlinarith
  rw [polarRadius_def]
  have hrt : 2 * Real.sqrt (barrierScale γ * δ) ≤ Real.sqrt (s ^ 2 - barrierScale γ ^ 2) := by
    calc 2 * Real.sqrt (barrierScale γ * δ)
        = Real.sqrt (4 * (barrierScale γ * δ)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt (4 : ℝ) = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ ≤ Real.sqrt (s ^ 2 - barrierScale γ ^ 2) := Real.sqrt_le_sqrt hsub
  linarith

private lemma hasDerivAt_polarRadialFactor {γ s φ : ℝ} (hγ : 0 < γ) (hs : barrierScale γ < s) :
    HasDerivAt (fun s' ↦ s' / 2 + polarRadius γ s' * Real.cos φ)
      (1 / 2 + s / (4 * polarRadius γ s) * Real.cos φ) s := by
  have h1 : HasDerivAt (fun s' : ℝ ↦ s' / 2) (1 / 2) s := by
    simpa using (hasDerivAt_id s).div_const (2 : ℝ)
  have h2 := (hasDerivAt_polarRadius hγ hs).mul_const (Real.cos φ)
  exact h1.add h2

private lemma hasDerivAt_polarHamiltonian_s {γ ε a r θ s α : ℝ}
    (hγ : 0 < γ) (hs : barrierScale γ < s) :
    HasDerivAt (fun s' ↦ polarHamiltonian γ ε a r θ s' α)
      (1 + ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
        (1 / 2 + s / (4 * polarRadius γ s) * Real.cos (θ + α))) s := by
  have h1 : HasDerivAt (fun s' : ℝ ↦ r + s') 1 s := by
    simpa using (hasDerivAt_id s).const_add r
  have h2 := (hasDerivAt_polarRadialFactor (φ := θ + α) hγ hs).const_mul
    (ε * a * (r / 2 + polarRadius γ r * Real.cos θ))
  refine (h1.add h2).congr_deriv ?_
  ring

private lemma energySurface_rem_bound {γ a h δ₁ Rmin Md : ℝ}
    (hγ : 0 < γ) (hh : 4 * Real.sqrt γ < h) (hδ₁ : δ₁ = (h / 2 - barrierScale γ) / 4)
    (hRmin : Rmin = Real.sqrt (barrierScale γ * δ₁)) (hMd : Md = 1 / 2 + h / (4 * Rmin))
    {ε θ r α s : ℝ} (hr : |r - h / 2| < δ₁)
    (hs : s ∈ Set.Icc (h - r - δ₁) (h - r + δ₁))
    (hS_H : polarHamiltonian γ ε a r θ s α = h) :
    |s - (h - r - ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
      ((h - r) / 2 + polarRadius γ (h - r) * Real.cos (θ + α)))| ≤
      ((|a| + 1) ^ 2 * h ^ 3 * Md + 1) * ε ^ 2 := by
  set c := barrierScale γ
  have hc : 0 < c := barrierScale_pos hγ
  have hc_lt : c < h / 2 := by dsimp [c]; rw [barrierScale_def]; linarith
  have hδ₁_pos : 0 < δ₁ := by rw [hδ₁]; linarith
  have hRmin_pos : 0 < Rmin := by rw [hRmin]; exact Real.sqrt_pos.2 (mul_pos hc hδ₁_pos)
  have hh0 : 0 < h := by linarith
  have hMd_pos : 0 < Md := by
    rw [hMd]; have : 0 < h / (4 * Rmin) := div_pos hh0 (mul_pos (by norm_num) hRmin_pos); linarith
  have hr_abs := abs_sub_lt_iff.mp hr
  have hrc : c < r := by linarith
  have hrh : r < h := by linarith
  have hsc2 : c + 2 * δ₁ ≤ s := by have := hs.1; linarith
  have hsh : s ≤ h := by have := hs.2; linarith
  have hsc : c < s := by linarith
  have hs0_mem : h - r ∈ Set.Icc (h - r - δ₁) (h - r + δ₁) := ⟨by linarith, by linarith⟩
  have hAr0 : 0 ≤ r / 2 + polarRadius γ r * Real.cos θ := (polarRadialFactor_pos hγ hrc θ).le
  have hArh : r / 2 + polarRadius γ r * Real.cos θ ≤ h :=
    (polarRadialFactor_le hγ hrc θ).trans hrh.le
  have hAS0 : 0 ≤ s / 2 + polarRadius γ s * Real.cos (θ + α) :=
    (polarRadialFactor_pos hγ hsc (θ + α)).le
  have hASh : s / 2 + polarRadius γ s * Real.cos (θ + α) ≤ h :=
    (polarRadialFactor_le hγ hsc (θ + α)).trans hsh
  have hdiff1 : s - (h - r) = -ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
      (s / 2 + polarRadius γ s * Real.cos (θ + α)) := by
    rw [polarHamiltonian_def] at hS_H; linarith
  have hbound1 : |s - (h - r)| ≤ |ε| * (|a| + 1) * h ^ 2 := by
    rw [hdiff1]
    calc |-ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
            (s / 2 + polarRadius γ s * Real.cos (θ + α))|
        = |ε| * |a| * |r / 2 + polarRadius γ r * Real.cos θ| *
            |s / 2 + polarRadius γ s * Real.cos (θ + α)| := by simp only [abs_mul, abs_neg]
      _ ≤ |ε| * ((|a| + 1) * h ^ 2) := by
          rw [abs_of_nonneg hAr0, abs_of_nonneg hAS0, sq, ← mul_assoc, ← mul_assoc]
          have : |a| ≤ |a| + 1 := by linarith
          gcongr
      _ = |ε| * (|a| + 1) * h ^ 2 := by ring
  have hLip : |(s / 2 + polarRadius γ s * Real.cos (θ + α)) -
      ((h - r) / 2 + polarRadius γ (h - r) * Real.cos (θ + α))| ≤ Md * |s - (h - r)| := by
    have hbound_d : ∀ s' ∈ Set.Icc (h - r - δ₁) (h - r + δ₁),
        ‖1 / 2 + s' / (4 * polarRadius γ s') * Real.cos (θ + α)‖ ≤ Md := by
      intro s' hs'
      have hsc' : c + 2 * δ₁ ≤ s' := by have := hs'.1; linarith
      have hsh' : s' ≤ h := by have := hs'.2; linarith
      have hRge : Rmin ≤ polarRadius γ s' := hRmin ▸ polarRadius_ge_of_shift hγ hδ₁_pos hsc'
      have hs0 : 0 ≤ s' := hc.le.trans (by linarith)
      have hRpos : 0 < polarRadius γ s' := polarRadius_pos hγ (by linarith)
      have hdiv : s' / (4 * polarRadius γ s') ≤ h / (4 * Rmin) := by gcongr
      have hcos : |Real.cos (θ + α)| ≤ 1 := Real.abs_cos_le_one _
      rw [Real.norm_eq_abs]
      calc |1 / 2 + s' / (4 * polarRadius γ s') * Real.cos (θ + α)|
          ≤ |1 / 2| + |s' / (4 * polarRadius γ s') * Real.cos (θ + α)| := abs_add_le _ _
        _ = 1 / 2 + (s' / (4 * polarRadius γ s')) * |Real.cos (θ + α)| := by
            rw [abs_of_pos (by norm_num), abs_mul, abs_of_nonneg (div_nonneg hs0 (by positivity))]
        _ ≤ 1 / 2 + (h / (4 * Rmin)) * 1 := by gcongr
        _ = Md := by rw [hMd]; ring
    simpa only [Real.norm_eq_abs] using
      (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s' hs' ↦ (hasDerivAt_polarRadialFactor (φ := θ + α) hγ
          (by have := hs'.1; linarith)).hasDerivWithinAt) hbound_d hs0_mem hs
  have hrem_eq : s - (h - r - ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
        ((h - r) / 2 + polarRadius γ (h - r) * Real.cos (θ + α))) =
      (-ε * a * (r / 2 + polarRadius γ r * Real.cos θ)) *
        ((s / 2 + polarRadius γ s * Real.cos (θ + α)) -
          ((h - r) / 2 + polarRadius γ (h - r) * Real.cos (θ + α))) := by
    calc _ = (s - (h - r)) + ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
              ((h - r) / 2 + polarRadius γ (h - r) * Real.cos (θ + α)) := by ring
      _ = _ := by rw [hdiff1]; ring
  rw [hrem_eq, abs_mul]
  have h1 : |-ε * a * (r / 2 + polarRadius γ r * Real.cos θ)| ≤ |ε| * (|a| + 1) * h := by
    simp only [abs_mul, abs_neg]; rw [abs_of_nonneg hAr0]
    have : |a| ≤ |a| + 1 := by linarith
    gcongr
  have h2 : |(s / 2 + polarRadius γ s * Real.cos (θ + α)) -
      ((h - r) / 2 + polarRadius γ (h - r) * Real.cos (θ + α))| ≤
      Md * (|ε| * (|a| + 1) * h ^ 2) :=
    hLip.trans (mul_le_mul_of_nonneg_left hbound1 hMd_pos.le)
  calc |-ε * a * (r / 2 + polarRadius γ r * Real.cos θ)| *
          |(s / 2 + polarRadius γ s * Real.cos (θ + α)) -
            ((h - r) / 2 + polarRadius γ (h - r) * Real.cos (θ + α))|
      ≤ (|ε| * (|a| + 1) * h) * (Md * (|ε| * (|a| + 1) * h ^ 2)) := by gcongr
    _ = ((|a| + 1) ^ 2 * h ^ 3 * Md) * ε ^ 2 := by
        linear_combination ((|a| + 1) ^ 2 * h ^ 3 * Md) * sq_abs ε
    _ ≤ ((|a| + 1) ^ 2 * h ^ 3 * Md + 1) * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε)

/-- Exact energy-surface parametrization $s = S_\varepsilon(\theta, r, \alpha)$ solving
$\mathcal{H}_{\gamma, \varepsilon a}(r, \theta, s, \alpha) = h$ near $\varepsilon = 0$, $s = h - r$,
periodic of period $2\pi$ in $\theta$ and smooth in $(\varepsilon, \theta, r, \alpha)$. -/
theorem exists_energySurface_param {γ a h : ℝ} (hγ : 0 < γ) (hh : 4 * Real.sqrt γ < h) :
    ∃ (ε₁ δ₁ : ℝ) (S : ℝ → ℝ → ℝ → ℝ → ℝ),
      0 < ε₁ ∧ 0 < δ₁ ∧
      (∀ ε θ r α, |ε| < ε₁ → |r - h / 2| < δ₁ → |α| < δ₁ →
        S ε (θ + 2 * Real.pi) r α = S ε θ r α ∧
        barrierScale γ < r ∧ barrierScale γ < S ε θ r α ∧
        polarHamiltonian γ ε a r θ (S ε θ r α) α = h) ∧
      (∀ θ r α, |r - h / 2| < δ₁ → |α| < δ₁ → S 0 θ r α = h - r) ∧
      ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ × ℝ × ℝ ↦ S q.1 q.2.1 q.2.2.1 q.2.2.2)
        ({ε | |ε| < ε₁} ×ˢ (Set.univ ×ˢ ({r | |r - h / 2| < δ₁} ×ˢ {α | |α| < δ₁}))) ∧
      (∃ C > 0, ∀ ε θ r α, |ε| < ε₁ → |r - h / 2| < δ₁ → |α| < δ₁ →
        |S ε θ r α - (h - r - ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
          ((h - r) / 2 + polarRadius γ (h - r) * Real.cos (θ + α)))| ≤ C * ε ^ 2) := by
  set c := barrierScale γ
  have hc : 0 < c := barrierScale_pos hγ
  have hc_lt : c < h / 2 := by dsimp [c]; rw [barrierScale_def]; linarith
  set δ₁ := (h / 2 - c) / 4
  have hδ₁ : 0 < δ₁ := by positivity
  set Rmin := Real.sqrt (c * δ₁)
  have hRmin : 0 < Rmin := Real.sqrt_pos.2 (mul_pos hc hδ₁)
  set Md := 1 / 2 + h / (4 * Rmin)
  have hh0 : 0 < h := by linarith
  have hMd : 0 < Md := by
    dsimp [Md]
    have : 0 < h / (4 * Rmin) := div_pos hh0 (mul_pos (by norm_num) hRmin)
    linarith
  set ε₁ := min (δ₁ / (2 * (|a| + 1) * h ^ 2 + 1)) (1 / (2 * (|a| + 1) * h * Md + 1))
  have hε₁ : 0 < ε₁ := by positivity
  have hr_bounds : ∀ r, |r - h / 2| < δ₁ → c < r ∧ r < h := fun r hr ↦ by
    rw [abs_sub_lt_iff] at hr; dsimp [δ₁] at hr; constructor <;> linarith
  have hs_bounds : ∀ r s, |r - h / 2| < δ₁ → s ∈ Set.Icc (h - r - δ₁) (h - r + δ₁) →
      c + 2 * δ₁ ≤ s ∧ s ≤ h := fun r s hr hs ↦ by
    rw [abs_sub_lt_iff] at hr; have h1 := hs.1; have h2 := hs.2
    dsimp [δ₁] at hr h1 h2 ⊢; constructor <;> linarith
  have hderiv_ge : ∀ ε θ r α s, |ε| < ε₁ → |r - h / 2| < δ₁ →
      s ∈ Set.Icc (h - r - δ₁) (h - r + δ₁) →
      (1 / 2 : ℝ) ≤ 1 + ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
        (1 / 2 + s / (4 * polarRadius γ s) * Real.cos (θ + α)) := by
    intro ε θ r α s hε hr hs
    obtain ⟨hrc, hrh⟩ := hr_bounds r hr
    obtain ⟨hsc2, hsh⟩ := hs_bounds r s hr hs
    have hsc : c < s := by linarith
    have hAr0 : 0 ≤ r / 2 + polarRadius γ r * Real.cos θ :=
      (polarRadialFactor_pos hγ hrc θ).le
    have hArh : r / 2 + polarRadius γ r * Real.cos θ ≤ h :=
      (polarRadialFactor_le hγ hrc θ).trans hrh.le
    have hRge : Rmin ≤ polarRadius γ s := polarRadius_ge_of_shift hγ hδ₁ hsc2
    have hRpos : 0 < polarRadius γ s := polarRadius_pos hγ hsc
    have hcos : |Real.cos (θ + α)| ≤ 1 := Real.abs_cos_le_one _
    have hfrac : |1 / 2 + s / (4 * polarRadius γ s) * Real.cos (θ + α)| ≤ Md := by
      have hs0 : 0 ≤ s := hc.le.trans hsc.le
      have hdiv : s / (4 * polarRadius γ s) ≤ h / (4 * Rmin) := by gcongr
      calc |1 / 2 + s / (4 * polarRadius γ s) * Real.cos (θ + α)|
          ≤ |1 / 2| + |s / (4 * polarRadius γ s) * Real.cos (θ + α)| := abs_add_le _ _
        _ = 1 / 2 + (s / (4 * polarRadius γ s)) * |Real.cos (θ + α)| := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul,
              abs_of_nonneg (div_nonneg hs0 (by positivity))]
        _ ≤ 1 / 2 + (h / (4 * Rmin)) * 1 := by gcongr
        _ = Md := by ring
    have hprod : |ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
        (1 / 2 + s / (4 * polarRadius γ s) * Real.cos (θ + α))| ≤ 1 / 2 := by
      have hε_bound : |ε| * ((|a| + 1) * h * Md) ≤ 1 / 2 := by
        have h1 : |ε| ≤ 1 / (2 * (|a| + 1) * h * Md + 1) :=
          hε.le.trans (min_le_right _ _)
        have hden : 0 < 2 * (|a| + 1) * h * Md + 1 := by
          have : 0 ≤ 2 * (|a| + 1) * h * Md := mul_nonneg (by positivity) hMd.le
          linarith
        rw [le_div_iff₀ hden] at h1
        have hMd0 : 0 ≤ Md := hMd.le
        nlinarith [abs_nonneg ε]
      calc |ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
              (1 / 2 + s / (4 * polarRadius γ s) * Real.cos (θ + α))|
          = |ε| * |a| * |r / 2 + polarRadius γ r * Real.cos θ| *
              |1 / 2 + s / (4 * polarRadius γ s) * Real.cos (θ + α)| := by
            simp only [abs_mul]
        _ ≤ |ε| * (|a| + 1) * h * Md := by
            rw [abs_of_nonneg hAr0]
            have : |a| ≤ |a| + 1 := by linarith
            gcongr
        _ = |ε| * ((|a| + 1) * h * Md) := by ring
        _ ≤ 1 / 2 := hε_bound
    linarith [(abs_le.mp hprod).1]
  have hmono : ∀ ε θ r α, |ε| < ε₁ → |r - h / 2| < δ₁ →
      StrictMonoOn (fun s ↦ polarHamiltonian γ ε a r θ s α)
        (Set.Icc (h - r - δ₁) (h - r + δ₁)) := by
    intro ε θ r α hε hr
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · intro s hs
      have hsc : c < s := by linarith [(hs_bounds r s hr hs).1]
      exact (hasDerivAt_polarHamiltonian_s hγ hsc).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Set.Icc (h - r - δ₁) (h - r + δ₁) := Set.Ioo_subset_Icc_self hs
      have hsc : c < s := by linarith [(hs_bounds r s hr hs').1]
      rw [(hasDerivAt_polarHamiltonian_s hγ hsc).deriv]
      linarith [hderiv_ge ε θ r α s hε hr hs']
  have hexist : ∀ {ε θ r α}, |ε| < ε₁ → |r - h / 2| < δ₁ →
      ∃ s ∈ Set.Icc (h - r - δ₁) (h - r + δ₁), polarHamiltonian γ ε a r θ s α = h := by
    intro ε θ r α hε hr
    obtain ⟨hrc, hrh⟩ := hr_bounds r hr
    have hpert : ∀ s ∈ Set.Icc (h - r - δ₁) (h - r + δ₁),
        |ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
          (s / 2 + polarRadius γ s * Real.cos (θ + α))| ≤ δ₁ / 2 := by
      intro s hs
      obtain ⟨hsc2, hsh⟩ := hs_bounds r s hr hs
      have hsc : c < s := by linarith
      have hAr0 : 0 ≤ r / 2 + polarRadius γ r * Real.cos θ :=
        (polarRadialFactor_pos hγ hrc θ).le
      have hArh : r / 2 + polarRadius γ r * Real.cos θ ≤ h :=
        (polarRadialFactor_le hγ hrc θ).trans hrh.le
      have hAs0 : 0 ≤ s / 2 + polarRadius γ s * Real.cos (θ + α) :=
        (polarRadialFactor_pos hγ hsc (θ + α)).le
      have hAsh : s / 2 + polarRadius γ s * Real.cos (θ + α) ≤ h :=
        (polarRadialFactor_le hγ hsc (θ + α)).trans hsh
      have hε_bound : |ε| * ((|a| + 1) * h ^ 2) ≤ δ₁ / 2 := by
        have h1 : |ε| ≤ δ₁ / (2 * (|a| + 1) * h ^ 2 + 1) :=
          hε.le.trans (min_le_left _ _)
        have hden : 0 < 2 * (|a| + 1) * h ^ 2 + 1 := by positivity
        rw [le_div_iff₀ hden] at h1
        have hδ₁0 : 0 ≤ δ₁ := hδ₁.le
        nlinarith [abs_nonneg ε]
      calc |ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
              (s / 2 + polarRadius γ s * Real.cos (θ + α))|
          = |ε| * |a| * |r / 2 + polarRadius γ r * Real.cos θ| *
              |s / 2 + polarRadius γ s * Real.cos (θ + α)| := by simp only [abs_mul]
        _ ≤ |ε| * (|a| + 1) * h * h := by
            rw [abs_of_nonneg hAr0, abs_of_nonneg hAs0]
            have : |a| ≤ |a| + 1 := by linarith
            gcongr
        _ = |ε| * ((|a| + 1) * h ^ 2) := by ring
        _ ≤ δ₁ / 2 := hε_bound
    have hle_left : polarHamiltonian γ ε a r θ (h - r - δ₁) α ≤ h := by
      have hp := (abs_le.mp (hpert (h - r - δ₁) (Set.left_mem_Icc.mpr (by linarith)))).2
      rw [polarHamiltonian_def]; linarith
    have hge_right : h ≤ polarHamiltonian γ ε a r θ (h - r + δ₁) α := by
      have hp := (abs_le.mp (hpert (h - r + δ₁) (Set.right_mem_Icc.mpr (by linarith)))).1
      rw [polarHamiltonian_def]; linarith
    have hcont : ContinuousOn (fun s ↦ polarHamiltonian γ ε a r θ s α)
        (Set.Icc (h - r - δ₁) (h - r + δ₁)) := by
      intro s hs
      have hsc : c < s := by linarith [(hs_bounds r s hr hs).1]
      exact (hasDerivAt_polarHamiltonian_s hγ hsc).continuousAt.continuousWithinAt
    exact intermediate_value_Icc (by linarith) hcont ⟨hle_left, hge_right⟩
  let S : ℝ → ℝ → ℝ → ℝ → ℝ := fun ε θ r α ↦
    if hP : |ε| < ε₁ ∧ |r - h / 2| < δ₁ then
      Classical.choose (hexist (θ := θ) (α := α) hP.1 hP.2)
    else h - r
  have hS_spec : ∀ {ε θ r α}, |ε| < ε₁ → |r - h / 2| < δ₁ →
      S ε θ r α ∈ Set.Icc (h - r - δ₁) (h - r + δ₁) ∧
      polarHamiltonian γ ε a r θ (S ε θ r α) α = h := by
    intro ε θ r α hε hr
    dsimp only [S]
    split_ifs with hP
    · exact Classical.choose_spec (hexist hε hr)
    · exact False.elim (hP ⟨hε, hr⟩)
  have hS_uniq : ∀ {ε θ r α s}, |ε| < ε₁ → |r - h / 2| < δ₁ →
      s ∈ Set.Icc (h - r - δ₁) (h - r + δ₁) → polarHamiltonian γ ε a r θ s α = h →
      S ε θ r α = s := by
    intro ε θ r α s hε hr hs hH
    obtain ⟨hS_mem, hS_H⟩ := hS_spec (θ := θ) (α := α) hε hr
    exact (hmono ε θ r α hε hr).injOn hS_mem hs (hS_H.trans hH.symm)
  refine ⟨ε₁, δ₁, S, hε₁, hδ₁, ?_, ?_, ?_, ?_⟩
  · intro ε θ r α hε hr _
    obtain ⟨hS_mem, hS_H⟩ := hS_spec (θ := θ) (α := α) hε hr
    refine ⟨?_, (hr_bounds r hr).1, ?_, hS_H⟩
    · apply hS_uniq hε hr hS_mem
      rw [polarHamiltonian_def, Real.cos_add_two_pi,
        show θ + 2 * Real.pi + α = (θ + α) + 2 * Real.pi by ring, Real.cos_add_two_pi]
      exact hS_H
    · linarith [(hs_bounds r (S ε θ r α) hr hS_mem).1]
  · intro θ r α hr _
    apply hS_uniq (by simpa using hε₁) hr
    · exact ⟨by linarith, by linarith⟩
    · simp [polarHamiltonian_def]
  · rw [IsOpen.contDiffOn_iff ((isOpen_lt continuous_abs continuous_const).prod
      (isOpen_univ.prod ((isOpen_lt continuous_abs continuous_const).preimage
        (continuous_id.sub continuous_const) |>.prod
        (isOpen_lt continuous_abs continuous_const))))]
    · rintro ⟨ε₀, θ₀, r₀, α₀⟩ ⟨hε₀, _, hr₀, _⟩
      set s₀ := S ε₀ θ₀ r₀ α₀
      obtain ⟨hS₀_mem, hS₀_H⟩ := hS_spec (θ := θ₀) (α := α₀) hε₀ hr₀
      have hpert0 : |ε₀ * a * (r₀ / 2 + polarRadius γ r₀ * Real.cos θ₀) *
          ((h - r₀) / 2 + polarRadius γ (h - r₀) * Real.cos (θ₀ + α₀))| < δ₁ / 2 := by
        obtain ⟨hrc, hrh⟩ := hr_bounds r₀ hr₀
        have hsc : c < h - r₀ := by
          linarith [(hs_bounds r₀ (h - r₀) hr₀ ⟨by linarith, by linarith⟩).1]
        have hAr0 : 0 ≤ r₀ / 2 + polarRadius γ r₀ * Real.cos θ₀ :=
          (polarRadialFactor_pos hγ hrc θ₀).le
        have hArh : r₀ / 2 + polarRadius γ r₀ * Real.cos θ₀ ≤ h :=
          (polarRadialFactor_le hγ hrc θ₀).trans hrh.le
        have hAs0 : 0 ≤ (h - r₀) / 2 + polarRadius γ (h - r₀) * Real.cos (θ₀ + α₀) :=
          (polarRadialFactor_pos hγ hsc (θ₀ + α₀)).le
        have hAsh : (h - r₀) / 2 + polarRadius γ (h - r₀) * Real.cos (θ₀ + α₀) ≤ h :=
          (polarRadialFactor_le hγ hsc (θ₀ + α₀)).trans (by linarith [hr_bounds r₀ hr₀])
        have hεb : |ε₀| * ((|a| + 1) * h ^ 2) < δ₁ / 2 := by
          have h1' : |ε₀| < δ₁ / (2 * (|a| + 1) * h ^ 2 + 1) :=
            hε₀.trans_le (min_le_left _ _)
          have hden : 0 < 2 * (|a| + 1) * h ^ 2 + 1 := by positivity
          rw [lt_div_iff₀ hden] at h1'; nlinarith [abs_nonneg ε₀]
        calc _ = |ε₀| * |a| * |r₀ / 2 + polarRadius γ r₀ * Real.cos θ₀| *
                |(h - r₀) / 2 + polarRadius γ (h - r₀) * Real.cos (θ₀ + α₀)| := by
              simp only [abs_mul]
          _ ≤ |ε₀| * (|a| + 1) * h * h := by
              rw [abs_of_nonneg hAr0, abs_of_nonneg hAs0]
              have : |a| ≤ |a| + 1 := by linarith
              gcongr
          _ = |ε₀| * ((|a| + 1) * h ^ 2) := by ring
          _ < δ₁ / 2 := hεb
      have hs₀_gt : h - r₀ - δ₁ < s₀ := by
        refine lt_of_le_of_ne hS₀_mem.1 ?_
        intro heq
        have h2 : polarHamiltonian γ ε₀ a r₀ θ₀ (h - r₀) α₀ < h + δ₁ / 2 := by
          rw [polarHamiltonian_def]; linarith [(abs_lt.mp hpert0).2]
        have hslope : (1 / 2 : ℝ) * (h - r₀ - (h - r₀ - δ₁)) ≤
            polarHamiltonian γ ε₀ a r₀ θ₀ (h - r₀) α₀ -
              polarHamiltonian γ ε₀ a r₀ θ₀ (h - r₀ - δ₁) α₀ := by
          obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope
            (a := h - r₀ - δ₁) (b := h - r₀)
            (fun s ↦ polarHamiltonian γ ε₀ a r₀ θ₀ s α₀)
            (fun s ↦ 1 + ε₀ * a * (r₀ / 2 + polarRadius γ r₀ * Real.cos θ₀) *
              (1 / 2 + s / (4 * polarRadius γ s) * Real.cos (θ₀ + α₀)))
            (by linarith)
            (fun s hs ↦ (hasDerivAt_polarHamiltonian_s hγ
              (by linarith [(hs_bounds r₀ s hr₀
                ⟨hs.1, hs.2.trans (by linarith)⟩).1])).continuousAt.continuousWithinAt)
            (fun s hs ↦ hasDerivAt_polarHamiltonian_s hγ
              (by linarith [(hs_bounds r₀ s hr₀
                ⟨hs.1.le, hs.2.le.trans (by linarith)⟩).1]))
          have hd := hderiv_ge ε₀ θ₀ r₀ α₀ ξ hε₀ hr₀ ⟨hξ.1.le, hξ.2.le.trans (by linarith)⟩
          have hdiv :
              polarHamiltonian γ ε₀ a r₀ θ₀ (h - r₀) α₀ -
                polarHamiltonian γ ε₀ a r₀ θ₀ (h - r₀ - δ₁) α₀ =
              (1 + ε₀ * a * (r₀ / 2 + polarRadius γ r₀ * Real.cos θ₀) *
                (1 / 2 + ξ / (4 * polarRadius γ ξ) * Real.cos (θ₀ + α₀))) *
                (h - r₀ - (h - r₀ - δ₁)) := by
            rw [hξ_eq, div_mul_cancel₀ _ (by linarith)]
          nlinarith
        have hdelta : (1 / 2 : ℝ) * (h - r₀ - (h - r₀ - δ₁)) = δ₁ / 2 := by ring
        rw [hdelta] at hslope
        have hlt : polarHamiltonian γ ε₀ a r₀ θ₀ (h - r₀ - δ₁) α₀ < h := by linarith
        rw [heq] at hlt
        exact hlt.ne hS₀_H
      have hs₀_lt : s₀ < h - r₀ + δ₁ := by
        refine lt_of_le_of_ne hS₀_mem.2 ?_
        intro heq
        have h2 : h - δ₁ / 2 < polarHamiltonian γ ε₀ a r₀ θ₀ (h - r₀) α₀ := by
          rw [polarHamiltonian_def]; linarith [(abs_lt.mp hpert0).1]
        have hslope : (1 / 2 : ℝ) * ((h - r₀ + δ₁) - (h - r₀)) ≤
            polarHamiltonian γ ε₀ a r₀ θ₀ (h - r₀ + δ₁) α₀ -
              polarHamiltonian γ ε₀ a r₀ θ₀ (h - r₀) α₀ := by
          obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope
            (a := h - r₀) (b := h - r₀ + δ₁)
            (fun s ↦ polarHamiltonian γ ε₀ a r₀ θ₀ s α₀)
            (fun s ↦ 1 + ε₀ * a * (r₀ / 2 + polarRadius γ r₀ * Real.cos θ₀) *
              (1 / 2 + s / (4 * polarRadius γ s) * Real.cos (θ₀ + α₀)))
            (by linarith)
            (fun s hs ↦ (hasDerivAt_polarHamiltonian_s hγ
              (by linarith [(hs_bounds r₀ s hr₀
                ⟨(by linarith : h - r₀ - δ₁ ≤ h - r₀).trans hs.1,
                  hs.2⟩).1])).continuousAt.continuousWithinAt)
            (fun s hs ↦ hasDerivAt_polarHamiltonian_s hγ
              (by linarith [(hs_bounds r₀ s hr₀
                ⟨(by linarith : h - r₀ - δ₁ ≤ h - r₀).trans hs.1.le, hs.2.le⟩).1]))
          have hd := hderiv_ge ε₀ θ₀ r₀ α₀ ξ hε₀ hr₀
            ⟨(by linarith : h - r₀ - δ₁ ≤ h - r₀).trans hξ.1.le, hξ.2.le⟩
          have hdiv :
              polarHamiltonian γ ε₀ a r₀ θ₀ (h - r₀ + δ₁) α₀ -
                polarHamiltonian γ ε₀ a r₀ θ₀ (h - r₀) α₀ =
              (1 + ε₀ * a * (r₀ / 2 + polarRadius γ r₀ * Real.cos θ₀) *
                (1 / 2 + ξ / (4 * polarRadius γ ξ) * Real.cos (θ₀ + α₀))) *
                (h - r₀ + δ₁ - (h - r₀)) := by
            rw [hξ_eq, div_mul_cancel₀ _ (by linarith)]
          nlinarith
        have hdelta : (1 / 2 : ℝ) * ((h - r₀ + δ₁) - (h - r₀)) = δ₁ / 2 := by ring
        rw [hdelta] at hslope
        have hgt : h < polarHamiltonian γ ε₀ a r₀ θ₀ (h - r₀ + δ₁) α₀ := by linarith
        rw [← heq] at hgt
        exact hgt.ne' hS₀_H
      let F : (ℝ × ℝ × ℝ × ℝ) × ℝ → ℝ := fun p ↦
        polarHamiltonian γ p.1.1 a p.1.2.2.1 p.1.2.1 p.2 p.1.2.2.2 - h
      have hF_smooth : ContDiffAt ℝ ⊤ F ((ε₀, θ₀, r₀, α₀), s₀) := by
        have hrc₀ : c < r₀ := (hr_bounds r₀ hr₀).1
        have hsc₀ : c < s₀ := by linarith [(hs_bounds r₀ s₀ hr₀ hS₀_mem).1]
        have hr_fn : ContDiff ℝ ⊤ (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦ p.1.2.2.1) :=
          contDiff_fst.snd.snd.fst
        have hs_fn : ContDiff ℝ ⊤ (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦ p.2) := contDiff_snd
        have hθ_fn : ContDiff ℝ ⊤ (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦ p.1.2.1) :=
          contDiff_fst.snd.fst
        have hα_fn : ContDiff ℝ ⊤ (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦ p.1.2.2.2) :=
          contDiff_fst.snd.snd.snd
        have hε_fn : ContDiff ℝ ⊤ (fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦ p.1.1) := contDiff_fst.fst
        have hRr := (contDiffAt_polarRadius hγ hrc₀).comp ((ε₀, θ₀, r₀, α₀), s₀) hr_fn.contDiffAt
        have hRs := (contDiffAt_polarRadius hγ hsc₀).comp ((ε₀, θ₀, r₀, α₀), s₀) hs_fn.contDiffAt
        have hAr := (hr_fn.contDiffAt.div_const 2).add
          (hRr.mul (ContDiff.comp Real.contDiff_cos hθ_fn).contDiffAt)
        have hAs := (hs_fn.contDiffAt.div_const 2).add
          (hRs.mul (ContDiff.comp Real.contDiff_cos (hθ_fn.add hα_fn)).contDiffAt)
        exact ((hr_fn.contDiffAt.add hs_fn.contDiffAt).add
          (((hε_fn.contDiffAt.mul contDiffAt_const).mul hAr).mul hAs)).sub contDiffAt_const
      set dFs := 1 + ε₀ * a * (r₀ / 2 + polarRadius γ r₀ * Real.cos θ₀) *
        (1 / 2 + s₀ / (4 * polarRadius γ s₀) * Real.cos (θ₀ + α₀))
      have hdFs_ne : dFs ≠ 0 := by
        dsimp [dFs]
        linarith [hderiv_ge ε₀ θ₀ r₀ α₀ s₀ hε₀ hr₀ hS₀_mem]
      have hinv : (fderiv ℝ F ((ε₀, θ₀, r₀, α₀), s₀) ∘L
          ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ × ℝ) ℝ).IsInvertible := by
        have hFs : HasFDerivAt (fun s ↦ F ((ε₀, θ₀, r₀, α₀), s))
            (ContinuousLinearMap.toSpanSingleton ℝ dFs) s₀ := by
          have hsc₀ : c < s₀ := by linarith [(hs_bounds r₀ s₀ hr₀ hS₀_mem).1]
          simpa [F, dFs] using ((hasDerivAt_polarHamiltonian_s hγ hsc₀).sub_const h).hasFDerivAt
        have hF1 := (hF_smooth.differentiableAt (by simp)).hasFDerivAt
        have hFs' : HasFDerivAt (fun s ↦ F ((ε₀, θ₀, r₀, α₀), s))
            (fderiv ℝ F ((ε₀, θ₀, r₀, α₀), s₀) ∘L
              ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ × ℝ) ℝ) s₀ := by
          rw [← hF1.fderiv]
          exact hF1.comp s₀ (hasFDerivAt_prodMk_right _ _)
        let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 dFs hdFs_ne)
        have he_eq : (e : ℝ →L[ℝ] ℝ) =
            fderiv ℝ F ((ε₀, θ₀, r₀, α₀), s₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ × ℝ) ℝ := by
          rw [hFs'.unique hFs]
          ext
          simp [e]
        exact ⟨e, he_eq⟩
      let φ := hF_smooth.implicitFunction (by simp) hinv
      have hφ_at : ContDiffAt ℝ ⊤ φ (ε₀, θ₀, r₀, α₀) :=
        hF_smooth.contDiffAt_implicitFunction (by simp) hinv
      have hφ₀ : φ (ε₀, θ₀, r₀, α₀) = s₀ :=
        hF_smooth.implicitFunction_apply_self (by simp) hinv
      have hev_F : ∀ᶠ q in nhds (ε₀, θ₀, r₀, α₀), F (q, φ q) = 0 := by
        filter_upwards [hF_smooth.eventually_apply_implicitFunction (by simp) hinv] with q hq
        rw [hq]
        dsimp [F]
        exact sub_eq_zero.mpr hS₀_H
      have hopen_dom : IsOpen {q : ℝ × ℝ × ℝ × ℝ | |q.1| < ε₁ ∧ |q.2.2.1 - h / 2| < δ₁} :=
        (isOpen_lt continuous_abs continuous_const).preimage continuous_fst |>.inter
          ((isOpen_lt continuous_abs continuous_const).preimage
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const))
      have hopen_box : IsOpen {p : (ℝ × ℝ × ℝ × ℝ) × ℝ |
          h - p.1.2.2.1 - δ₁ < p.2 ∧ p.2 < h - p.1.2.2.1 + δ₁} :=
        (isOpen_lt (by fun_prop) continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop))
      have hev_box : ∀ᶠ q in nhds (ε₀, θ₀, r₀, α₀),
          h - q.2.2.1 - δ₁ < φ q ∧ φ q < h - q.2.2.1 + δ₁ := by
        have hcont : ContinuousAt (fun q ↦ (q, φ q)) (ε₀, θ₀, r₀, α₀) :=
          continuousAt_id.prodMk hφ_at.continuousAt
        exact hcont.eventually (hopen_box.mem_nhds (by simpa [hφ₀] using ⟨hs₀_gt, hs₀_lt⟩))
      refine hφ_at.congr_of_eventuallyEq ?_
      filter_upwards [hev_F, hev_box,
        hopen_dom.mem_nhds ⟨hε₀, hr₀⟩] with q hFq hbox hdom
      dsimp only [F] at hFq
      exact hS_uniq hdom.1 hdom.2 ⟨hbox.1.le, hbox.2.le⟩ (sub_eq_zero.mp hFq)
  · refine ⟨(|a| + 1) ^ 2 * h ^ 3 * Md + 1, by positivity, ?_⟩
    intro ε θ r α hε hr _
    obtain ⟨hS_mem, hS_H⟩ := hS_spec (θ := θ) (α := α) hε hr
    exact energySurface_rem_bound hγ hh rfl rfl rfl hr hS_mem hS_H

end Papers.arxiv_2606_22322
