/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Jarosław Mederski,
   "Explicit counterexamples to Frank-Loss optimizer conjectures for critical Dirac and vector
   Sobolev inequalities", arXiv:2610.15787, https://arxiv.org/abs/2610.15787. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.DiPernaLions
public import PaperLib.Analysis.Sobolev.HomogeneousGradient
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.LinearAlgebra.Matrix.Pauli

import PaperLib.Analysis.FunctionalSpaces.GagliardoNirenberg
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Core Definitions for Critical Dirac and Vector Sobolev Inequalities

This module defines the canonical function spaces, distributional differential operators,
nonlinear gauge seminorms, Rayleigh-type quotients, sharp constants, symmetry classes, and
Loss--Yau candidate families used in the formalization of `arXiv:2610.15787`.

All declarations live strictly inside `namespace Papers.«arxiv-2610.15787»` and operate on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_15787

open Filter MeasureTheory Module Set TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

/-! ### 1. Euclidean $L^q$ norms and basic vector operations -/

section LpNormAndVec

/-- The real-valued $L^q$ seminorm `(eLpNorm f (ENNReal.ofReal q) volume).toReal`. -/
def lpNorm {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    (q : ℝ) (f : E → F) : ℝ :=
  (eLpNorm f (ENNReal.ofReal q) volume).toReal

/-- Definitional unfolding of `lpNorm`. -/
theorem lpNorm_def {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    (q : ℝ) (f : E → F) :
    lpNorm q f = (eLpNorm f (ENNReal.ofReal q) volume).toReal := by
  rw [lpNorm]

/-- Every `lpNorm` is nonnegative. -/
theorem lpNorm_nonneg {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F]
    (q : ℝ) (f : E → F) : 0 ≤ lpNorm q f :=
  ENNReal.toReal_nonneg

/-- `lpNorm q 0 = 0`. -/
@[simp] theorem lpNorm_zero {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] (q : ℝ) : lpNorm q (0 : E → F) = 0 := by
  simp [lpNorm_def]

/-- Almost-everywhere equal functions have equal `lpNorm`. -/
theorem lpNorm_congr_ae {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] {q : ℝ} {f g : E → F} (h : f =ᵐ[volume] g) :
    lpNorm q f = lpNorm q g := by
  simp only [lpNorm_def, MeasureTheory.eLpNorm_congr_ae h]

/-- `lpNorm q (-f) = lpNorm q f`. -/
@[simp] theorem lpNorm_neg {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] (q : ℝ) (f : E → F) :
    lpNorm q (-f) = lpNorm q f := by
  simp [lpNorm_def, eLpNorm_neg]

/-- Scaling homogeneity of `lpNorm` under scalar multiplication. -/
theorem lpNorm_smul {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (q c : ℝ) (f : E → F) :
    lpNorm q (c • f) = |c| * lpNorm q f := by
  rw [lpNorm_def, lpNorm_def]
  have hsm : eLpNorm (c • f) (ENNReal.ofReal q) volume =
      ‖c‖ₑ • eLpNorm f (ENNReal.ofReal q) volume :=
    eLpNorm_const_smul c f (ENNReal.ofReal q) volume
  rw [hsm, smul_eq_mul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Triangle inequality for `lpNorm` when `1 ≤ q`. -/
theorem lpNorm_add_le {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] {q : ℝ} (hq : 1 ≤ q) {f g : E → F}
    (hf : MemLp f (ENNReal.ofReal q) volume) (hg : MemLp g (ENNReal.ofReal q) volume) :
    lpNorm q (f + g) ≤ lpNorm q f + lpNorm q g := by
  have hq' : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  calc
    lpNorm q (f + g)
      = (eLpNorm (f + g) (ENNReal.ofReal q) volume).toReal := lpNorm_def q _
    _ ≤ (eLpNorm f (ENNReal.ofReal q) volume + eLpNorm g (ENNReal.ofReal q) volume).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
          (eLpNorm_add_le hq')
    _ = lpNorm q f + lpNorm q g := by
        rw [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top, lpNorm_def, lpNorm_def]

/-- Reverse triangle inequality for `lpNorm` when `1 ≤ q`. -/
theorem abs_lpNorm_sub_le {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] {q : ℝ} (hq : 1 ≤ q) {f g : E → F}
    (hf : MemLp f (ENNReal.ofReal q) volume) (hg : MemLp g (ENNReal.ofReal q) volume) :
    |lpNorm q f - lpNorm q g| ≤ lpNorm q (f - g) := by
  have hfg : MemLp (f - g) (ENNReal.ofReal q) volume := hf.sub hg
  have hgf : MemLp (g - f) (ENNReal.ofReal q) volume := hg.sub hf
  have h1 : lpNorm q f ≤ lpNorm q g + lpNorm q (f - g) := by
    have heq : f = g + (f - g) := funext fun x ↦ (add_sub_cancel (g x) (f x)).symm
    conv_lhs => rw [heq]
    exact lpNorm_add_le hq hg hfg
  have h2 : lpNorm q g ≤ lpNorm q f + lpNorm q (f - g) := by
    have heq : g = f + (g - f) := funext fun x ↦ (add_sub_cancel (f x) (g x)).symm
    have hnorm : lpNorm q (g - f) = lpNorm q (f - g) := by
      rw [show g - f = -(f - g) from (neg_sub f g).symm, lpNorm_neg]
    conv_lhs => rw [heq]
    rw [← hnorm]
    exact lpNorm_add_le hq hf hgf
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- For `0 < q`, `(lpNorm q f) ^ q = ∫ x, ‖f x‖ ^ q` when `f` is a.e. strongly measurable. -/
theorem lpNorm_rpow_eq_integral {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] {q : ℝ} (hq : 0 < q) {f : E → F}
    (hf : AEStronglyMeasurable f volume) :
    lpNorm q f ^ q = ∫ x, ‖f x‖ ^ q := by
  let s : ℝ≥0 := ⟨q, hq.le⟩
  have hs : s ≠ 0 := by
    intro h
    apply hq.ne'
    exact congrArg NNReal.toReal h
  have hcoe : (s : ℝ≥0∞) = ENNReal.ofReal q := (ENNReal.ofReal_eq_coe_nnreal hq.le).symm
  change lpNorm q f ^ (s : ℝ) = ∫ x, ‖f x‖ ^ (s : ℝ)
  rw [lpNorm_def, ← hcoe]
  exact (MeasureTheory.integral_norm_rpow_eq_toReal_eLpNorm volume hs hf).symm

/-- A nonzero `MemLp` function has strictly positive `lpNorm q` when `0 < q`. -/
theorem lpNorm_pos_of_not_ae_zero {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] {q : ℝ} (hq : 0 < q) {f : E → F}
    (hf : MemLp f (ENNReal.ofReal q) volume) (hne : ¬ (f =ᵐ[volume] 0)) :
    0 < lpNorm q f := by
  refine lt_of_le_of_ne (lpNorm_nonneg q f) fun h0 ↦ hne ?_
  have hq0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  have he : eLpNorm f (ENNReal.ofReal q) volume = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp h0.symm |>.resolve_right hf.eLpNorm_ne_top
  exact (eLpNorm_eq_zero_iff hq0).mp he

/-- Euclidean 3-vector cross product lifted to `EuclideanSpace ℝ (Fin 3)`. -/
def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

/-- Component evaluation for `cross3`. -/
@[simp] theorem cross3_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := by
  rw [cross3]

end LpNormAndVec

/-! ### 2. Dimension-three Dirac operator and spinor Sobolev space -/

section Dirac3D

/-- Action of a 3D real vector on a 2-component spinor via the Pauli matrices:
`v ↦ (σ · v) η`. -/
def pauliVec (v : EuclideanSpace ℝ (Fin 3)) (η : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (TauCeti.pauli v.ofLp *ᵥ η.ofLp)

/-- Evaluation lemma for `pauliVec`. -/
@[simp] theorem pauliVec_apply (v : EuclideanSpace ℝ (Fin 3)) (η : EuclideanSpace ℂ (Fin 2)) :
    pauliVec v η = WithLp.toLp 2 (TauCeti.pauli v.ofLp *ᵥ η.ofLp) := by
  rw [pauliVec]

/-- Linearity of `pauliVec` in the vector argument. -/
theorem pauliVec_add_left (u v : EuclideanSpace ℝ (Fin 3)) (η : EuclideanSpace ℂ (Fin 2)) :
    pauliVec (u + v) η = pauliVec u η + pauliVec v η := by
  ext i
  simp [pauliVec, map_add, Matrix.add_mulVec]

/-- Real homogeneity of `pauliVec` in the vector argument. -/
theorem pauliVec_smul_left (c : ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (η : EuclideanSpace ℂ (Fin 2)) :
    pauliVec (c • v) η = c • pauliVec v η := by
  ext i
  simp [pauliVec, map_smul, Matrix.smul_mulVec]

/-- Complex homogeneity of `pauliVec` in the spinor argument. -/
theorem pauliVec_smul_right (v : EuclideanSpace ℝ (Fin 3)) (c : ℂ)
    (η : EuclideanSpace ℂ (Fin 2)) :
    pauliVec v (c • η) = c • pauliVec v η := by
  ext i
  simp [pauliVec, Matrix.mulVec_smul]

/-- Linearity of `pauliVec` in the spinor argument. -/
theorem pauliVec_add_right (v : EuclideanSpace ℝ (Fin 3)) (η₁ η₂ : EuclideanSpace ℂ (Fin 2)) :
    pauliVec v (η₁ + η₂) = pauliVec v η₁ + pauliVec v η₂ := by
  ext i
  simp [pauliVec, Matrix.mulVec_add]

/-- Distributional Dirac derivative relation `σ · (-i ∇) ψ = Dψ` on `ℝ^3`:
both `ψ` and `Dψ` are locally integrable and for every test function `φ ∈ C_c^∞(ℝ^3)`,
`∫ φ Dψ = i ∫ (σ · ∇φ) ψ`. -/
def HasWeakDiracDeriv3D (ψ Dψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2)) : Prop :=
  LocallyIntegrable ψ volume ∧ LocallyIntegrable Dψ volume ∧
    ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
      ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x • Dψ x =
        Complex.I • ∫ x, pauliVec (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) (ψ x)

/-- Definitional unfolding of `HasWeakDiracDeriv3D`. -/
theorem hasWeakDiracDeriv3D_def
    (ψ Dψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2)) :
    HasWeakDiracDeriv3D ψ Dψ =
      (LocallyIntegrable ψ volume ∧ LocallyIntegrable Dψ volume ∧
        ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
          ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x • Dψ x =
            Complex.I • ∫ x, pauliVec (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) (ψ x)) := by
  rw [HasWeakDiracDeriv3D]

/-- Characterization of `HasWeakDiracDeriv3D`. -/
theorem hasWeakDiracDeriv3D_iff
    {ψ Dψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2)} :
    HasWeakDiracDeriv3D ψ Dψ ↔
      LocallyIntegrable ψ volume ∧ LocallyIntegrable Dψ volume ∧
        ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
          ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x • Dψ x =
            Complex.I • ∫ x, pauliVec (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) (ψ x) := by
  rw [hasWeakDiracDeriv3D_def]

/-- Almost-everywhere uniqueness of the weak Dirac derivative in dimension three. -/
theorem HasWeakDiracDeriv3D.ae_eq
    {ψ D₁ D₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2)}
    (h₁ : HasWeakDiracDeriv3D ψ D₁) (h₂ : HasWeakDiracDeriv3D ψ D₂) :
    D₁ =ᵐ[volume] D₂ := by
  have hsub : LocallyIntegrable (D₁ - D₂) volume :=
    (hasWeakDiracDeriv3D_iff.1 h₁).2.1.sub (hasWeakDiracDeriv3D_iff.1 h₂).2.1
  have hzero : D₁ - D₂ =ᵐ[volume] 0 := by
    refine _root_.ae_eq_zero_of_integral_contDiff_smul_eq_zero hsub fun g hg hgs ↦ ?_
    let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
      ⟨g, hg, hgs, fun _ _ ↦ trivial⟩
    have h1 : ∫ x, g x • D₁ x =
        Complex.I • ∫ x, pauliVec (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) (ψ x) :=
      (hasWeakDiracDeriv3D_iff.1 h₁).2.2 φ
    have h2 : ∫ x, g x • D₂ x =
        Complex.I • ∫ x, pauliVec (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) (ψ x) :=
      (hasWeakDiracDeriv3D_iff.1 h₂).2.2 φ
    have hi₁ : Integrable (fun x ↦ g x • D₁ x) volume :=
      (hasWeakDiracDeriv3D_iff.1 h₁).2.1.integrable_smul_left_of_hasCompactSupport
        hg.continuous hgs
    have hi₂ : Integrable (fun x ↦ g x • D₂ x) volume :=
      (hasWeakDiracDeriv3D_iff.1 h₂).2.1.integrable_smul_left_of_hasCompactSupport
        hg.continuous hgs
    calc
      ∫ x, g x • (D₁ - D₂) x
        = ∫ x, (g x • D₁ x - g x • D₂ x) :=
          integral_congr_ae (ae_of_all _ fun x ↦ by simp [smul_sub])
      _ = (∫ x, g x • D₁ x) - ∫ x, g x • D₂ x := integral_sub hi₁ hi₂
      _ = 0 := by rw [h1, h2, sub_self]
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

/-- Membership in the natural 3D Dirac domain `X_s = {ψ ∈ L^3 : σ·(-i∇)ψ ∈ L^{3/2}}`. -/
def MemDiracDomain3D (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2)) : Prop :=
  MemLp ψ 3 volume ∧
    ∃ Dψ, HasWeakDiracDeriv3D ψ Dψ ∧ MemLp Dψ (ENNReal.ofReal (3 / 2 : ℝ)) volume

/-- Definitional unfolding of `MemDiracDomain3D`. -/
theorem memDiracDomain3D_def (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2)) :
    MemDiracDomain3D ψ =
      (MemLp ψ 3 volume ∧
        ∃ Dψ, HasWeakDiracDeriv3D ψ Dψ ∧ MemLp Dψ (ENNReal.ofReal (3 / 2 : ℝ)) volume) := by
  rw [MemDiracDomain3D]

/-- The 3D spinorial Rayleigh quotient `‖Dψ‖_{3/2} / ‖ψ‖_3`. -/
def diracQuotient3D (ψ Dψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  lpNorm (3 / 2) Dψ / lpNorm 3 ψ

/-- Definitional unfolding of `diracQuotient3D`. -/
theorem diracQuotient3D_def (ψ Dψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2)) :
    diracQuotient3D ψ Dψ = lpNorm (3 / 2) Dψ / lpNorm 3 ψ := by
  rw [diracQuotient3D]

/-- The sharp 3D spinorial Sobolev constant `C_s`. -/
def sharpDiracConst3D : ℝ :=
  sInf {r : ℝ | ∃ ψ Dψ, HasWeakDiracDeriv3D ψ Dψ ∧
    MemLp ψ 3 volume ∧ MemLp Dψ (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
    ¬ (ψ =ᵐ[volume] 0) ∧ r = diracQuotient3D ψ Dψ}

/-- Definitional unfolding of `sharpDiracConst3D`. -/
theorem sharpDiracConst3D_def :
    sharpDiracConst3D = sInf {r : ℝ | ∃ ψ Dψ, HasWeakDiracDeriv3D ψ Dψ ∧
      MemLp ψ 3 volume ∧ MemLp Dψ (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
      ¬ (ψ =ᵐ[volume] 0) ∧ r = diracQuotient3D ψ Dψ} := by
  rw [sharpDiracConst3D]

/-- Every admissible 3D spinor gives an upper bound on `C_s`. -/
theorem sharpDiracConst3D_le {ψ Dψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2)}
    (hD : HasWeakDiracDeriv3D ψ Dψ) (hψ : MemLp ψ 3 volume)
    (hDψ : MemLp Dψ (ENNReal.ofReal (3 / 2 : ℝ)) volume) (hne : ¬ (ψ =ᵐ[volume] 0)) :
    sharpDiracConst3D ≤ diracQuotient3D ψ Dψ := by
  rw [sharpDiracConst3D_def]
  refine csInf_le ⟨0, fun r ⟨_, _, _, _, _, _, hr⟩ ↦ ?_⟩ ⟨ψ, Dψ, hD, hψ, hDψ, hne, rfl⟩
  rw [hr, diracQuotient3D_def]
  exact div_nonneg (lpNorm_nonneg _ _) (lpNorm_nonneg _ _)

/-- The spin-density vector `w = ⟨η, σ η⟩` associated to a 2-component spinor `η`. -/
def spinorVector (η : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j : Fin 3 ↦
    (⟪η, pauliVec (EuclideanSpace.single j 1) η⟫_ℂ).re)

/-- Evaluation of `spinorVector`. -/
@[simp] theorem spinorVector_apply (η : EuclideanSpace ℂ (Fin 2)) (j : Fin 3) :
    spinorVector η j = (⟪η, pauliVec (EuclideanSpace.single j 1) η⟫_ℂ).re := by
  rw [spinorVector]

/-- The Loss--Yau zero-mode spinor `ψ_LY(x) = (1 + |x|^2)^{-3/2} (1 + i σ·x) η`. -/
def psiLY (η : EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℂ (Fin 2) :=
  (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) • (η + Complex.I • pauliVec x η)

/-- Evaluation of `psiLY`. -/
@[simp] theorem psiLY_apply (η : EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 3)) :
    psiLY η x = (1 + ‖x‖ ^ 2) ^ (-(3 : ℝ) / 2) • (η + Complex.I • pauliVec x η) := by
  rw [psiLY]

/-- The Loss--Yau vector potential `A_LY` associated to direction `w ∈ ℝ^3`. -/
def lossYauPot3D (w : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (3 / (1 + ‖x‖ ^ 2) ^ 2) •
    ((1 - ‖x‖ ^ 2) • w + (2 * ⟪x, w⟫_ℝ) • x + (2 : ℝ) • cross3 w x)

/-- Evaluation of `lossYauPot3D`. -/
@[simp] theorem lossYauPot3D_apply (w x : EuclideanSpace ℝ (Fin 3)) :
    lossYauPot3D w x = (3 / (1 + ‖x‖ ^ 2) ^ 2) •
      ((1 - ‖x‖ ^ 2) • w + (2 * ⟪x, w⟫_ℝ) • x + (2 : ℝ) • cross3 w x) := by
  rw [lossYauPot3D]

/-- The candidate spinorial value `C_s^LY = (3/2) |S^3|^{1/3}`. -/
def sharpDiracConstLY : ℝ := (3 / 2 : ℝ) * TauCeti.roundSphereVolume 3 ^ (1 / 3 : ℝ)

/-- Definitional unfolding of `sharpDiracConstLY`. -/
theorem sharpDiracConstLY_def :
    sharpDiracConstLY = (3 / 2 : ℝ) * TauCeti.roundSphereVolume 3 ^ (1 / 3 : ℝ) := by
  rw [sharpDiracConstLY]

/-- The candidate vector Sobolev value `C_v^LY = 2 |S^3|^{1/3}`. -/
def sharpCurlConstLY : ℝ := 2 * TauCeti.roundSphereVolume 3 ^ (1 / 3 : ℝ)

/-- Definitional unfolding of `sharpCurlConstLY`. -/
theorem sharpCurlConstLY_def :
    sharpCurlConstLY = 2 * TauCeti.roundSphereVolume 3 ^ (1 / 3 : ℝ) := by
  rw [sharpCurlConstLY]

end Dirac3D

/-! ### 3. Exterior derivatives, 3D curl, nonlinear divergence, and gauge seminorms -/

section VectorCurlAndGauge

/-- Index type `{(i, j) | i < j}` of independent antisymmetric two-form components in `ℝ^d`. -/
abbrev AntisymPair (d : ℕ) : Type := {p : Fin d × Fin d // p.1 < p.2}

/-- Distributional antisymmetric derivative `(∇ ∧ A)_{ij} = ∂_i A_j - ∂_j A_i` for `i < j`. -/
def HasWeakExtDeriv {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)) : Prop :=
  LocallyIntegrable A volume ∧ LocallyIntegrable B volume ∧
    ∀ (p : AntisymPair d) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)),
      ∫ x, (A x p.1.2 *
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.1 1) -
        A x p.1.1 *
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.2 1)) =
        -∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * B x p

/-- Definitional unfolding of `HasWeakExtDeriv`. -/
theorem hasWeakExtDeriv_def {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)) :
    HasWeakExtDeriv A B =
      (LocallyIntegrable A volume ∧ LocallyIntegrable B volume ∧
        ∀ (p : AntisymPair d) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)),
          ∫ x, (A x p.1.2 *
              lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.1 1) -
            A x p.1.1 *
              lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.2 1)) =
            -∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * B x p) := by
  rw [HasWeakExtDeriv]

/-- Characterization of `HasWeakExtDeriv`. -/
theorem hasWeakExtDeriv_iff {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)} :
    HasWeakExtDeriv A B ↔
      LocallyIntegrable A volume ∧ LocallyIntegrable B volume ∧
        ∀ (p : AntisymPair d) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)),
          ∫ x, (A x p.1.2 *
              lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.1 1) -
            A x p.1.1 *
              lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.2 1)) =
            -∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * B x p := by
  rw [hasWeakExtDeriv_def]

/-- Almost-everywhere uniqueness of `HasWeakExtDeriv`. -/
theorem HasWeakExtDeriv.ae_eq {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B₁ B₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (h₁ : HasWeakExtDeriv A B₁) (h₂ : HasWeakExtDeriv A B₂) :
    B₁ =ᵐ[volume] B₂ := by
  have hsub : LocallyIntegrable (B₁ - B₂) volume :=
    (hasWeakExtDeriv_iff.1 h₁).2.1.sub (hasWeakExtDeriv_iff.1 h₂).2.1
  have hzero : B₁ - B₂ =ᵐ[volume] 0 := by
    refine _root_.ae_eq_zero_of_integral_contDiff_smul_eq_zero hsub fun g hg hgs ↦ ?_
    let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
      ⟨g, hg, hgs, fun _ _ ↦ trivial⟩
    ext p
    have hcomp : ∀ (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)),
        LocallyIntegrable B volume →
        (∫ x, g x • B x) p = ∫ x, g x * B x p := by
      intro B hB
      have hi : Integrable (fun x ↦ g x • B x) volume :=
        hB.integrable_smul_left_of_hasCompactSupport hg.continuous hgs
      simpa [PiLp.proj_apply] using
        ((EuclideanSpace.proj p : EuclideanSpace ℝ (AntisymPair d) →L[ℝ] ℝ).integral_comp_comm
          hi).symm
    have hi₁ := (hasWeakExtDeriv_iff.1 h₁).2.1
    have hi₂ := (hasWeakExtDeriv_iff.1 h₂).2.1
    have h1 := (hasWeakExtDeriv_iff.1 h₁).2.2 p φ
    have h2 := (hasWeakExtDeriv_iff.1 h₂).2.2 p φ
    have hind : ∫ x, g x • (B₁ - B₂) x = (∫ x, g x • B₁ x) - ∫ x, g x • B₂ x := by
      have hiA : Integrable (fun x ↦ g x • B₁ x) volume :=
        hi₁.integrable_smul_left_of_hasCompactSupport hg.continuous hgs
      have hiB : Integrable (fun x ↦ g x • B₂ x) volume :=
        hi₂.integrable_smul_left_of_hasCompactSupport hg.continuous hgs
      rw [← integral_sub hiA hiB]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [smul_sub]
    rw [hind, PiLp.sub_apply, hcomp B₁ hi₁, hcomp B₂ hi₂]
    have hneg : ∫ x, g x * B₁ x p = ∫ x, g x * B₂ x p := by
      have hc1 : ∫ x, (A x p.1.2 *
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.1 1) -
        A x p.1.1 *
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.2 1)) =
        -∫ x, g x * B₁ x p := h1
      have hc2 : ∫ x, (A x p.1.2 *
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.1 1) -
        A x p.1.1 *
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.2 1)) =
        -∫ x, g x * B₂ x p := h2
      linarith
    simp [hneg]
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

/-- Zero antisymmetric derivative holds precisely when `A` is distributionally curl-free. -/
theorem hasWeakExtDeriv_zero_iff_isDistributionalCurlFree {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    HasWeakExtDeriv A 0 ↔ MeasureTheory.IsDistributionalCurlFree volume A := by
  have hint : LocallyIntegrable A volume →
      ∀ (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
        (k : Fin d) (v : EuclideanSpace ℝ (Fin d)),
      Integrable (fun x ↦ A x k * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v)
        volume := by
    intro hloc φ k v
    have hi := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      (E := EuclideanSpace ℝ (Fin d)) (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d))))
      (hloc.locallyIntegrableOn Set.univ) φ v
    have hcomp := (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hi
    refine hcomp.congr (ae_of_all _ fun x ↦ ?_)
    simp [mul_comm]
  constructor
  · intro hA
    rcases hasWeakExtDeriv_iff.1 hA with ⟨hloc, _, hpair⟩
    let b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      EuclideanSpace.basisFun (Fin d) ℝ
    refine isDistributionalCurlFree_of_orthonormalBasis b hloc fun i j φ ↦ ?_
    have hbi : b i = EuclideanSpace.single i 1 := by
      ext k; simp [b, EuclideanSpace.basisFun_apply]
    have hbj : b j = EuclideanSpace.single j 1 := by
      ext k; simp [b, EuclideanSpace.basisFun_apply]
    rw [hbi, hbj]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hp := hpair ⟨(i, j), hij⟩ φ
      simp only [Pi.zero_apply, PiLp.zero_apply, mul_zero, integral_zero, neg_zero] at hp
      have h1 : ∀ x, ⟪A x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = A x i := fun x ↦ by
        rw [EuclideanSpace.inner_single_right]; simp
      have h2 : ∀ x, ⟪A x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = A x j := fun x ↦ by
        rw [EuclideanSpace.inner_single_right]; simp
      simp_rw [h1, h2]
      rw [integral_sub (hint hloc φ j (EuclideanSpace.single i 1))
        (hint hloc φ i (EuclideanSpace.single j 1))] at hp
      linarith
    · rfl
    · have hp := hpair ⟨(j, i), hji⟩ φ
      simp only [Pi.zero_apply, PiLp.zero_apply, mul_zero, integral_zero, neg_zero] at hp
      have h1 : ∀ x, ⟪A x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = A x i := fun x ↦ by
        rw [EuclideanSpace.inner_single_right]; simp
      have h2 : ∀ x, ⟪A x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = A x j := fun x ↦ by
        rw [EuclideanSpace.inner_single_right]; simp
      simp_rw [h1, h2]
      rw [integral_sub (hint hloc φ i (EuclideanSpace.single j 1))
        (hint hloc φ j (EuclideanSpace.single i 1))] at hp
      linarith
  · intro hcf
    refine hasWeakExtDeriv_iff.2 ⟨hcf.locallyIntegrable, locallyIntegrable_zero, fun p φ ↦ ?_⟩
    simp only [Pi.zero_apply, PiLp.zero_apply, mul_zero, integral_zero, neg_zero]
    have hcf' := hcf.integral_inner_lineDeriv_eq (EuclideanSpace.single p.1.2 1)
      (EuclideanSpace.single p.1.1 1) φ
    have h1 : ∀ x, ⟪A x, EuclideanSpace.single p.1.2 (1 : ℝ)⟫_ℝ = A x p.1.2 := fun x ↦ by
      rw [EuclideanSpace.inner_single_right]; simp
    have h2 : ∀ x, ⟪A x, EuclideanSpace.single p.1.1 (1 : ℝ)⟫_ℝ = A x p.1.1 := fun x ↦ by
      rw [EuclideanSpace.inner_single_right]; simp
    simp_rw [h1, h2] at hcf'
    rw [integral_sub (hint hcf.locallyIntegrable φ p.1.2 (EuclideanSpace.single p.1.1 1))
      (hint hcf.locallyIntegrable φ p.1.1 (EuclideanSpace.single p.1.2 1)), hcf', sub_self]

/-- The isometric identification between 3D antisymmetric pairs `{(0,1), (0,2), (1,2)}`
and `EuclideanSpace ℝ (Fin 3)` via the Hodge star (`curl = (B_{12}, -B_{02}, B_{01})`). -/
def curl3DEquiv :
    EuclideanSpace ℝ (AntisymPair 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toFun := fun B ↦ WithLp.toLp 2
        ![B ⟨(1, 2), by decide⟩, -B ⟨(0, 2), by decide⟩, B ⟨(0, 1), by decide⟩]
      invFun := fun C ↦ WithLp.toLp 2 fun p ↦
        if p.1 = (1, 2) then C 0 else if p.1 = (0, 2) then -C 1 else C 2
      left_inv := fun B ↦ by
        ext p
        rcases p with ⟨⟨i, j⟩, hij⟩
        fin_cases i <;> fin_cases j <;> try contradiction
        · simp
        · simp
        · simp
      right_inv := fun C ↦ by
        ext i
        fin_cases i <;> simp
      map_add' := fun B₁ B₂ ↦ by
        ext i
        fin_cases i <;> simp; ring
      map_smul' := fun c B ↦ by
        ext i
        fin_cases i <;> simp }
  norm_map' := fun B ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have hsum : ∑ p : AntisymPair 3, ‖B p‖ ^ 2 =
        B ⟨(0, 1), by decide⟩ ^ 2 + B ⟨(0, 2), by decide⟩ ^ 2 + B ⟨(1, 2), by decide⟩ ^ 2 := by
      have huniv : (Finset.univ : Finset (AntisymPair 3)) =
          {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by
        decide
      rw [huniv]
      simp [Real.norm_eq_abs, sq_abs, add_assoc]
    rw [hsum, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
    ring

/-- Evaluation of `curl3DEquiv`. -/
@[simp] theorem curl3DEquiv_apply (B : EuclideanSpace ℝ (AntisymPair 3)) :
    curl3DEquiv B = WithLp.toLp 2
      ![B ⟨(1, 2), by decide⟩, -B ⟨(0, 2), by decide⟩, B ⟨(0, 1), by decide⟩] := by
  rw [curl3DEquiv]; rfl

/-- `curl3DEquiv` preserves the `lpNorm`. -/
theorem lpNorm_curl3DEquiv_symm (q : ℝ)
    {C : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hC : AEStronglyMeasurable C volume) :
    lpNorm q (fun x ↦ curl3DEquiv.symm (C x)) = lpNorm q C := by
  simp only [lpNorm_def]
  congr 1
  exact eLpNorm_congr_norm_ae
    (curl3DEquiv.symm.continuous.comp_aestronglyMeasurable hC) hC
    (ae_of_all _ fun x ↦ curl3DEquiv.symm.norm_map (C x))

/-- Distributional 3D curl relation `∇ × A = C` on `ℝ^3`, identified isometrically with
`HasWeakExtDeriv A (curl3DEquiv.symm ∘ C)`. -/
def HasWeakCurl3D (A C : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  HasWeakExtDeriv A (fun x ↦ curl3DEquiv.symm (C x))

/-- Definitional unfolding of `HasWeakCurl3D`. -/
theorem hasWeakCurl3D_def (A C : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    HasWeakCurl3D A C = HasWeakExtDeriv A (fun x ↦ curl3DEquiv.symm (C x)) := by
  rw [HasWeakCurl3D]

/-- Almost-everywhere uniqueness of the weak 3D curl. -/
theorem HasWeakCurl3D.ae_eq {A C₁ C₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h₁ : HasWeakCurl3D A C₁) (h₂ : HasWeakCurl3D A C₂) :
    C₁ =ᵐ[volume] C₂ := by
  filter_upwards [(hasWeakCurl3D_def A C₁ ▸ h₁).ae_eq (hasWeakCurl3D_def A C₂ ▸ h₂)] with x hx
  exact curl3DEquiv.symm.injective hx

/-- Nonlinear divergence condition `∇ · (|A|^{q-2} A) = 0` in the sense of distributions. -/
def HasWeakDivZero {d : ℕ} (q : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  MeasureTheory.HasWeakDivergence volume (fun x ↦ ‖A x‖ ^ (q - 2) • A x) 0

/-- Definitional unfolding of `HasWeakDivZero`. -/
theorem hasWeakDivZero_def {d : ℕ} (q : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    HasWeakDivZero q A =
      MeasureTheory.HasWeakDivergence volume (fun x ↦ ‖A x‖ ^ (q - 2) • A x) 0 := by
  rw [HasWeakDivZero]

/-- Characterization of `HasWeakDivZero` in terms of test function pairings. -/
theorem hasWeakDivZero_iff {d : ℕ} {q : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    HasWeakDivZero q A ↔
      LocallyIntegrable (fun x ↦ ‖A x‖ ^ (q - 2) • A x) volume ∧
        ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
          ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, ‖A x‖ ^ (q - 2) • A x⟫_ℝ = 0 := by
  rw [hasWeakDivZero_def, MeasureTheory.hasWeakDivergence_iff]
  constructor
  · rintro ⟨hloc, _, hpair⟩
    refine ⟨hloc, fun φ ↦ ?_⟩
    simpa using hpair φ
  · rintro ⟨hloc, hpair⟩
    refine ⟨hloc, locallyIntegrable_zero, fun φ ↦ ?_⟩
    simpa using hpair φ

/-- The nonlinear gauge seminorm `‖|A‖|_q = inf_{φ ∈ Ẇ^{1,q}(ℝ^d)} ‖A - ∇φ‖_{L^q}`. -/
def gaugeSeminorm (d : ℕ) (q : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | ∃ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
      (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    HasWeakFDerivOn volume ⊤ φ (fun x ↦ innerSL ℝ (G x)) ∧
      MemLp G (ENNReal.ofReal q) volume ∧ r = lpNorm q (A - G)}

/-- Definitional unfolding of `gaugeSeminorm`. -/
theorem gaugeSeminorm_def (d : ℕ) (q : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    gaugeSeminorm d q A =
      sInf {r : ℝ | ∃ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
          (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        HasWeakFDerivOn volume ⊤ φ (fun x ↦ innerSL ℝ (G x)) ∧
          MemLp G (ENNReal.ofReal q) volume ∧ r = lpNorm q (A - G)} := by
  rw [gaugeSeminorm]

/-- Every `gaugeSeminorm` is nonnegative. -/
theorem gaugeSeminorm_nonneg (d : ℕ) (q : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaugeSeminorm d q A := by
  rw [gaugeSeminorm_def]
  refine Real.sInf_nonneg fun r ⟨_, _, _, _, hr⟩ ↦ ?_
  rw [hr]
  exact lpNorm_nonneg _ _

/-- `gaugeSeminorm d q A ≤ lpNorm q A` (taking `φ = 0`). -/
theorem gaugeSeminorm_le_lpNorm (d : ℕ) (q : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    gaugeSeminorm d q A ≤ lpNorm q A := by
  have h0 : HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
      (0 : EuclideanSpace ℝ (Fin d) → ℝ)
      (fun x ↦ innerSL ℝ ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) := by
    have hz : (fun x : EuclideanSpace ℝ (Fin d) ↦
        innerSL ℝ ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) = 0 := by
      funext x; simp
    rw [hz]
    exact hasWeakFDerivOn_zero
  rw [gaugeSeminorm_def]
  refine csInf_le ⟨0, fun r ⟨_, _, _, _, hr⟩ ↦ hr ▸ lpNorm_nonneg _ _⟩ ?_
  exact ⟨0, 0, h0, MemLp.zero, by simp⟩

/-- The `L^q` gauge seminorm is `1`-Lipschitz when `1 ≤ q`. -/
theorem abs_gaugeSeminorm_sub_le_lpNorm {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {A₁ A₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA₁ : MemLp A₁ (ENNReal.ofReal q) volume)
    (hA₂ : MemLp A₂ (ENNReal.ofReal q) volume) :
    |gaugeSeminorm d q A₁ - gaugeSeminorm d q A₂| ≤ lpNorm q (A₁ - A₂) := by
  have h0 : HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
      (0 : EuclideanSpace ℝ (Fin d) → ℝ)
      (fun x ↦ innerSL ℝ ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) := by
    have hz : (fun x : EuclideanSpace ℝ (Fin d) ↦
        innerSL ℝ ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) = 0 := by
      funext x; simp
    rw [hz]
    exact hasWeakFDerivOn_zero
  have hle : ∀ {B₁ B₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      MemLp B₁ (ENNReal.ofReal q) volume → MemLp B₂ (ENNReal.ofReal q) volume →
      gaugeSeminorm d q B₁ ≤ gaugeSeminorm d q B₂ + lpNorm q (B₁ - B₂) := by
    intro B₁ B₂ hB₁ hB₂
    have hne : {r : ℝ | ∃ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
        (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        HasWeakFDerivOn volume ⊤ φ (fun x ↦ innerSL ℝ (G x)) ∧
          MemLp G (ENNReal.ofReal q) volume ∧ r = lpNorm q (B₂ - G)}.Nonempty :=
      ⟨lpNorm q B₂, 0, 0, h0, MemLp.zero, by simp⟩
    conv_rhs => rw [gaugeSeminorm_def]
    rw [← sub_le_iff_le_add]
    refine le_csInf hne fun r ⟨φ, G, hφ, hG, hr⟩ ↦ ?_
    rw [sub_le_iff_le_add, hr]
    have hc : lpNorm q (B₁ - G) ≤ lpNorm q (B₂ - G) + lpNorm q (B₁ - B₂) := by
      have heq : B₁ - G = (B₂ - G) + (B₁ - B₂) := by ext x; simp
      rw [heq]
      exact lpNorm_add_le hq (hB₂.sub hG) (hB₁.sub hB₂)
    have hbdd : BddBelow {s : ℝ | ∃ (φ' : EuclideanSpace ℝ (Fin d) → ℝ)
        (G' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        HasWeakFDerivOn volume ⊤ φ' (fun x ↦ innerSL ℝ (G' x)) ∧
          MemLp G' (ENNReal.ofReal q) volume ∧ s = lpNorm q (B₁ - G')} :=
      ⟨0, fun s ⟨_, _, _, _, hs⟩ ↦ hs ▸ lpNorm_nonneg _ _⟩
    rw [gaugeSeminorm_def]
    exact (csInf_le hbdd ⟨φ, G, hφ, hG, rfl⟩).trans hc
  have h1 := hle hA₁ hA₂
  have h2 := hle hA₂ hA₁
  have hsym : lpNorm q (A₂ - A₁) = lpNorm q (A₁ - A₂) := by
    rw [show A₂ - A₁ = -(A₁ - A₂) from (neg_sub A₁ A₂).symm, lpNorm_neg]
  rw [hsym] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- The 3D curl space `Y = {A ∈ L^3(ℝ^3; ℝ^3) : ∇ × A ∈ L^{3/2}(ℝ^3; ℝ^3)}`. -/
def MemCurlSpace3D (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  MemLp A 3 volume ∧
    ∃ C, HasWeakCurl3D A C ∧ MemLp C (ENNReal.ofReal (3 / 2 : ℝ)) volume

/-- Definitional unfolding of `MemCurlSpace3D`. -/
theorem memCurlSpace3D_def (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    MemCurlSpace3D A =
      (MemLp A 3 volume ∧
        ∃ C, HasWeakCurl3D A C ∧ MemLp C (ENNReal.ofReal (3 / 2 : ℝ)) volume) := by
  rw [MemCurlSpace3D]

/-- The 3D Sobolev--curl Rayleigh quotient `Q(A) = ‖∇ × A‖_{3/2}^{3/2} / ‖|A‖|_3^{3/2}`. -/
def sobolevCurlQuotient3D (A C : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  lpNorm (3 / 2) C ^ (3 / 2 : ℝ) / gaugeSeminorm 3 3 A ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `sobolevCurlQuotient3D`. -/
theorem sobolevCurlQuotient3D_def
    (A C : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    sobolevCurlQuotient3D A C =
      lpNorm (3 / 2) C ^ (3 / 2 : ℝ) / gaugeSeminorm 3 3 A ^ (3 / 2 : ℝ) := by
  rw [sobolevCurlQuotient3D]

/-- The sharp constant `S = S_{3/2,curl}` in 3D. -/
def sharpCurlS3D : ℝ :=
  sInf {r : ℝ | ∃ A C, HasWeakCurl3D A C ∧
    MemLp A 3 volume ∧ MemLp C (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
    ¬ (C =ᵐ[volume] 0) ∧ r = sobolevCurlQuotient3D A C}

/-- Definitional unfolding of `sharpCurlS3D`. -/
theorem sharpCurlS3D_def :
    sharpCurlS3D = sInf {r : ℝ | ∃ A C, HasWeakCurl3D A C ∧
      MemLp A 3 volume ∧ MemLp C (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
      ¬ (C =ᵐ[volume] 0) ∧ r = sobolevCurlQuotient3D A C} := by
  rw [sharpCurlS3D]

/-- Upper bound for `S` from any nonzero curl field `A ∈ Y`. -/
theorem sharpCurlS3D_le {A C : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hC : HasWeakCurl3D A C) (hA : MemLp A 3 volume)
    (hCm : MemLp C (ENNReal.ofReal (3 / 2 : ℝ)) volume) (hne : ¬ (C =ᵐ[volume] 0)) :
    sharpCurlS3D ≤ sobolevCurlQuotient3D A C := by
  rw [sharpCurlS3D_def]
  refine csInf_le ⟨0, fun r ⟨_, _, _, _, _, _, hr⟩ ↦ ?_⟩ ⟨A, C, hC, hA, hCm, hne, rfl⟩
  rw [hr, sobolevCurlQuotient3D_def]
  exact div_nonneg (Real.rpow_nonneg (lpNorm_nonneg _ _) _)
    (Real.rpow_nonneg (gaugeSeminorm_nonneg _ _ _) _)

/-- The optimal 3D vector Sobolev constant `C_v = S^{2/3}`. -/
def sharpCurlConst3D : ℝ := sharpCurlS3D ^ (2 / 3 : ℝ)

/-- Definitional unfolding of `sharpCurlConst3D`. -/
theorem sharpCurlConst3D_def :
    sharpCurlConst3D = sharpCurlS3D ^ (2 / 3 : ℝ) := by
  rw [sharpCurlConst3D]

end VectorCurlAndGauge

/-! ### 4. Axisymmetric azimuthal class `T`, `SO(2)` symmetry `Y^G`, and `J_2` -/

section SymmetryClasses

/-- The planar azimuthal tangent vector `(-x_2, x_1, 0)` at `x = (x_1, x_2, x_3)`. -/
def azimVec (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-x 1, x 0, 0]

/-- Component evaluation of `azimVec`. -/
@[simp] theorem azimVec_apply (x : EuclideanSpace ℝ (Fin 3)) :
    azimVec x = WithLp.toLp 2 ![-x 1, x 0, 0] := by
  rw [azimVec]

/-- The axisymmetric azimuthal class `T` of fields `a(ρ, z) e_θ`. -/
def IsAzimuthal3D (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ a : ℝ × ℝ → ℝ, ∀ᵐ x : EuclideanSpace ℝ (Fin 3),
    let ρ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    ρ ≠ 0 → A x = (a (ρ, x 2) / ρ) • azimVec x

/-- Definitional unfolding of `IsAzimuthal3D`. -/
theorem isAzimuthal3D_def (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsAzimuthal3D A = (∃ a : ℝ × ℝ → ℝ, ∀ᵐ x : EuclideanSpace ℝ (Fin 3),
      let ρ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
      ρ ≠ 0 → A x = (a (ρ, x 2) / ρ) • azimVec x) := by
  rw [IsAzimuthal3D]

/-- The restricted infimum `S_{3/2,curl}^T` over the azimuthal class `Y ∩ T`. -/
def sharpCurlAzimS3D : ℝ :=
  sInf {r : ℝ | ∃ A C, HasWeakCurl3D A C ∧
    MemLp A 3 volume ∧ MemLp C (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
    IsAzimuthal3D A ∧ ¬ (C =ᵐ[volume] 0) ∧ r = sobolevCurlQuotient3D A C}

/-- Definitional unfolding of `sharpCurlAzimS3D`. -/
theorem sharpCurlAzimS3D_def :
    sharpCurlAzimS3D = sInf {r : ℝ | ∃ A C, HasWeakCurl3D A C ∧
      MemLp A 3 volume ∧ MemLp C (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
      IsAzimuthal3D A ∧ ¬ (C =ᵐ[volume] 0) ∧ r = sobolevCurlQuotient3D A C} := by
  rw [sharpCurlAzimS3D]

/-- The restricted sharp constant `C_v^T = (S_{3/2,curl}^T)^{2/3}`. -/
def sharpCurlAzimConst3D : ℝ := sharpCurlAzimS3D ^ (2 / 3 : ℝ)

/-- Definitional unfolding of `sharpCurlAzimConst3D`. -/
theorem sharpCurlAzimConst3D_def :
    sharpCurlAzimConst3D = sharpCurlAzimS3D ^ (2 / 3 : ℝ) := by
  rw [sharpCurlAzimConst3D]

/-- `S ≤ S^T` whenever `Y ∩ T` is nonempty (proved unconditionally once `A_T` is exhibited). -/
theorem sharpCurlS3D_le_sharpCurlAzimS3D
    (hne : {r : ℝ | ∃ A C, HasWeakCurl3D A C ∧
      MemLp A 3 volume ∧ MemLp C (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
      IsAzimuthal3D A ∧ ¬ (C =ᵐ[volume] 0) ∧ r = sobolevCurlQuotient3D A C}.Nonempty) :
    sharpCurlS3D ≤ sharpCurlAzimS3D := by
  rw [sharpCurlS3D_def, sharpCurlAzimS3D_def]
  refine csInf_le_csInf
    ⟨0, fun r ⟨_, _, _, _, _, _, hr⟩ ↦ by
      rw [hr, sobolevCurlQuotient3D_def]
      exact div_nonneg (Real.rpow_nonneg (lpNorm_nonneg _ _) _)
        (Real.rpow_nonneg (gaugeSeminorm_nonneg _ _ _) _)⟩
    hne fun r ⟨A, C, hC, hA, hCm, _, hc, hr⟩ ↦ ⟨A, C, hC, hA, hCm, hc, hr⟩

/-- Wang--Zhang gauge quotient `J_2(A) = ‖∇ ∧ A‖_{3/2}^2 / ‖|A‖|_3^2 = Q(A)^{4/3}`. -/
def wangZhangJ2 (A C : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  lpNorm (3 / 2) C ^ 2 / gaugeSeminorm 3 3 A ^ 2

/-- Definitional unfolding of `wangZhangJ2`. -/
theorem wangZhangJ2_def (A C : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    wangZhangJ2 A C = lpNorm (3 / 2) C ^ 2 / gaugeSeminorm 3 3 A ^ 2 := by
  rw [wangZhangJ2]

/-- The stabilizer subgroup `G = {R ∈ SO(3) : R e_3 = e_3} ≃ SO(2)`. -/
def axisRotGroup : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) where
  carrier := {R | (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1 = Pi.single 2 1}
  mul_mem' {R₁ R₂} h₁ h₂ := by
    change ((R₁ * R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        Pi.single 2 1 = Pi.single 2 1
    have hmul : ((R₁ * R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
        (R₁ : Matrix (Fin 3) (Fin 3) ℝ) * (R₂ : Matrix (Fin 3) (Fin 3) ℝ) := rfl
    rw [hmul, ← Matrix.mulVec_mulVec, h₂, h₁]
  one_mem' := by
    change ((1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        Pi.single 2 1 = Pi.single 2 1
    have hone : ((1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
        1 := rfl
    rw [hone, Matrix.one_mulVec]
  inv_mem' {R} h := by
    have hR : ((R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
      congrArg Subtype.val (inv_mul_cancel R)
    change ((R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        Pi.single 2 1 = Pi.single 2 1
    calc
      ((R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          Pi.single 2 1
        = ((R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1) := by rw [h]
      _ = (((R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
            (R : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ Pi.single 2 1 := Matrix.mulVec_mulVec _ _ _
      _ = Pi.single 2 1 := by rw [hR, Matrix.one_mulVec]

/-- Membership criterion for `axisRotGroup`. -/
@[simp] theorem mem_axisRotGroup_iff (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R ∈ axisRotGroup ↔ (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
  rw [← SetLike.mem_coe, axisRotGroup]; rfl

/-- Orthogonal action of `R ∈ SO(3)` on `x ∈ ℝ^3`. -/
def rotAct (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp)

/-- Component evaluation for `rotAct`. -/
@[simp] theorem rotAct_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    rotAct R x = WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp) := by
  rw [rotAct]

/-- Induced action `(R · A)(x) = R A(R⁻¹ x)` on 3D vector fields. -/
def rotActField (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  rotAct R (A (rotAct R⁻¹ x))

/-- Evaluation of `rotActField`. -/
@[simp] theorem rotActField_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    rotActField R A x = rotAct R (A (rotAct R⁻¹ x)) := by
  rw [rotActField]

/-- Axisymmetric `G`-invariance `R · A = A` for all `R ∈ G`. -/
def IsAxisInvariant3D (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ R ∈ axisRotGroup, ∀ᵐ x : EuclideanSpace ℝ (Fin 3), rotActField R A x = A x

/-- Definitional unfolding of `IsAxisInvariant3D`. -/
theorem isAxisInvariant3D_def (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsAxisInvariant3D A =
      (∀ R ∈ axisRotGroup, ∀ᵐ x : EuclideanSpace ℝ (Fin 3), rotActField R A x = A x) := by
  rw [IsAxisInvariant3D]

/-- The Wang--Zhang symmetric class `Y^G = {A ∈ Y : ∇ × A ≠ 0, R · A = A for all R ∈ G}`. -/
def InSymmCurlClass3D (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  MemLp A 3 volume ∧
    (∃ C, HasWeakCurl3D A C ∧ MemLp C (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
      ¬ (C =ᵐ[volume] 0)) ∧
    IsAxisInvariant3D A

/-- Definitional unfolding of `InSymmCurlClass3D`. -/
theorem inSymmCurlClass3D_def (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    InSymmCurlClass3D A =
      (MemLp A 3 volume ∧
        (∃ C, HasWeakCurl3D A C ∧ MemLp C (ENNReal.ofReal (3 / 2 : ℝ)) volume ∧
          ¬ (C =ᵐ[volume] 0)) ∧
        IsAxisInvariant3D A) := by
  rw [InSymmCurlClass3D]

/-- The scalar critical Sobolev constant `S_3 = (3/4) |S^3|^{2/3}` in `ℝ^3`. -/
def sharpScalarSobolev3D : ℝ := (3 / 4 : ℝ) * TauCeti.roundSphereVolume 3 ^ (2 / 3 : ℝ)

/-- Definitional unfolding of `sharpScalarSobolev3D`. -/
theorem sharpScalarSobolev3D_def :
    sharpScalarSobolev3D = (3 / 4 : ℝ) * TauCeti.roundSphereVolume 3 ^ (2 / 3 : ℝ) := by
  rw [sharpScalarSobolev3D]

end SymmetryClasses

/-! ### 5. Arbitrary-dimension Dirac and vector Sobolev definitions (`d ≥ 2` and `d ≥ 3`) -/

section ArbitraryDimension

/-- Hermitian Clifford relations: `γ_jᴴ = γ_j` and `γ_j γ_k + γ_k γ_j = 2 δ_{jk} I`. -/
def IsHermitianClifford {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ j, (γ j).IsHermitian) ∧
    (∀ j k, γ j * γ k + γ k * γ j =
      (if j = k then (2 : ℂ) else 0) • (1 : Matrix (Fin N) (Fin N) ℂ))

/-- Definitional unfolding of `IsHermitianClifford`. -/
theorem isHermitianClifford_def {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ) :
    IsHermitianClifford γ =
      ((∀ j, (γ j).IsHermitian) ∧
        (∀ j k, γ j * γ k + γ k * γ j =
          (if j = k then (2 : ℂ) else 0) • (1 : Matrix (Fin N) (Fin N) ℂ))) := by
  rw [IsHermitianClifford]

/-- Clifford multiplication `(γ · x) η = ∑_j x_j γ_j η` on `ℝ^d × ℂ^N`. -/
def cliffordVec {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (η : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 ((∑ j : Fin d, (x j : ℂ) • γ j) *ᵥ η.ofLp)

/-- Evaluation lemma for `cliffordVec`. -/
@[simp] theorem cliffordVec_apply {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (η : EuclideanSpace ℂ (Fin N)) :
    cliffordVec γ x η = WithLp.toLp 2 ((∑ j : Fin d, (x j : ℂ) • γ j) *ᵥ η.ofLp) := by
  rw [cliffordVec]

/-- Distributional Clifford--Dirac derivative `γ · (-i ∇) ψ = Dψ` on `ℝ^d`. -/
def HasWeakCliffordDirac {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (ψ Dψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)) : Prop :=
  LocallyIntegrable ψ volume ∧ LocallyIntegrable Dψ volume ∧
    ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • Dψ x =
        Complex.I • ∫ x, cliffordVec γ (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) (ψ x)

/-- Definitional unfolding of `HasWeakCliffordDirac`. -/
theorem hasWeakCliffordDirac_def {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (ψ Dψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)) :
    HasWeakCliffordDirac γ ψ Dψ =
      (LocallyIntegrable ψ volume ∧ LocallyIntegrable Dψ volume ∧
        ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
          ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • Dψ x =
            Complex.I • ∫ x, cliffordVec γ (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) (ψ x)) := by
  rw [HasWeakCliffordDirac]

/-- Almost-everywhere uniqueness of `HasWeakCliffordDirac`. -/
theorem HasWeakCliffordDirac.ae_eq {d N : ℕ} {γ : Fin d → Matrix (Fin N) (Fin N) ℂ}
    {ψ D₁ D₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)}
    (h₁ : HasWeakCliffordDirac γ ψ D₁) (h₂ : HasWeakCliffordDirac γ ψ D₂) :
    D₁ =ᵐ[volume] D₂ := by
  have hsub : LocallyIntegrable (D₁ - D₂) volume :=
    (hasWeakCliffordDirac_def γ ψ D₁ ▸ h₁).2.1.sub
      (hasWeakCliffordDirac_def γ ψ D₂ ▸ h₂).2.1
  have hzero : D₁ - D₂ =ᵐ[volume] 0 := by
    refine _root_.ae_eq_zero_of_integral_contDiff_smul_eq_zero hsub fun g hg hgs ↦ ?_
    let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
      ⟨g, hg, hgs, fun _ _ ↦ trivial⟩
    have h1 : ∫ x, g x • D₁ x =
        Complex.I • ∫ x, cliffordVec γ (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) (ψ x) :=
      (hasWeakCliffordDirac_def γ ψ D₁ ▸ h₁).2.2 φ
    have h2 : ∫ x, g x • D₂ x =
        Complex.I • ∫ x, cliffordVec γ (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) (ψ x) :=
      (hasWeakCliffordDirac_def γ ψ D₂ ▸ h₂).2.2 φ
    have hi₁ : Integrable (fun x ↦ g x • D₁ x) volume :=
      (hasWeakCliffordDirac_def γ ψ D₁ ▸ h₁).2.1.integrable_smul_left_of_hasCompactSupport
        hg.continuous hgs
    have hi₂ : Integrable (fun x ↦ g x • D₂ x) volume :=
      (hasWeakCliffordDirac_def γ ψ D₂ ▸ h₂).2.1.integrable_smul_left_of_hasCompactSupport
        hg.continuous hgs
    calc
      ∫ x, g x • (D₁ - D₂) x
        = ∫ x, (g x • D₁ x - g x • D₂ x) :=
          integral_congr_ae (ae_of_all _ fun x ↦ by simp [smul_sub])
      _ = (∫ x, g x • D₁ x) - ∫ x, g x • D₂ x := integral_sub hi₁ hi₂
      _ = 0 := by rw [h1, h2, sub_self]
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

/-- Critical lower Dirac exponent `p_d = 2d / (d + 1)`. -/
def spinorLowerExp (d : ℕ) : ℝ := (2 * (d : ℝ)) / ((d : ℝ) + 1)

/-- Definitional unfolding of `spinorLowerExp`. -/
theorem spinorLowerExp_def (d : ℕ) :
    spinorLowerExp d = (2 * (d : ℝ)) / ((d : ℝ) + 1) := by
  rw [spinorLowerExp]

/-- Critical Sobolev target Dirac exponent `q_d = 2d / (d - 1)`. -/
def spinorUpperExp (d : ℕ) : ℝ := (2 * (d : ℝ)) / ((d : ℝ) - 1)

/-- Definitional unfolding of `spinorUpperExp`. -/
theorem spinorUpperExp_def (d : ℕ) :
    spinorUpperExp d = (2 * (d : ℝ)) / ((d : ℝ) - 1) := by
  rw [spinorUpperExp]

/-- The $d$-dimensional powered Dirac quotient `Q_d(ψ) = ‖D_d ψ‖_{p_d}^{p_d} / ‖ψ‖_{q_d}^{p_d}`. -/
def diracQuotientD (d : ℕ) {N : ℕ}
    (ψ Dψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)) : ℝ :=
  lpNorm (spinorLowerExp d) Dψ ^ spinorLowerExp d /
    lpNorm (spinorUpperExp d) ψ ^ spinorLowerExp d

/-- Definitional unfolding of `diracQuotientD`. -/
theorem diracQuotientD_def (d : ℕ) {N : ℕ}
    (ψ Dψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)) :
    diracQuotientD d ψ Dψ = lpNorm (spinorLowerExp d) Dψ ^ spinorLowerExp d /
      lpNorm (spinorUpperExp d) ψ ^ spinorLowerExp d := by
  rw [diracQuotientD]

/-- The sharp $d$-dimensional spinorial Sobolev constant `S_d^s`. -/
def sharpSpinorSD (d : ℕ) {N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  sInf {r : ℝ | ∃ ψ Dψ, HasWeakCliffordDirac γ ψ Dψ ∧
    MemLp ψ (ENNReal.ofReal (spinorUpperExp d)) volume ∧
    MemLp Dψ (ENNReal.ofReal (spinorLowerExp d)) volume ∧
    ¬ (ψ =ᵐ[volume] 0) ∧ r = diracQuotientD d ψ Dψ}

/-- Definitional unfolding of `sharpSpinorSD`. -/
theorem sharpSpinorSD_def (d : ℕ) {N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ) :
    sharpSpinorSD d γ = sInf {r : ℝ | ∃ ψ Dψ, HasWeakCliffordDirac γ ψ Dψ ∧
      MemLp ψ (ENNReal.ofReal (spinorUpperExp d)) volume ∧
      MemLp Dψ (ENNReal.ofReal (spinorLowerExp d)) volume ∧
      ¬ (ψ =ᵐ[volume] 0) ∧ r = diracQuotientD d ψ Dψ} := by
  rw [sharpSpinorSD]

/-- Upper bound for `S_d^s` from any nonzero admissible spinor. -/
theorem sharpSpinorSD_le {d N : ℕ} {γ : Fin d → Matrix (Fin N) (Fin N) ℂ}
    {ψ Dψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)}
    (hD : HasWeakCliffordDirac γ ψ Dψ)
    (hψ : MemLp ψ (ENNReal.ofReal (spinorUpperExp d)) volume)
    (hDψ : MemLp Dψ (ENNReal.ofReal (spinorLowerExp d)) volume)
    (hne : ¬ (ψ =ᵐ[volume] 0)) :
    sharpSpinorSD d γ ≤ diracQuotientD d ψ Dψ := by
  rw [sharpSpinorSD_def]
  refine csInf_le ⟨0, fun r ⟨_, _, _, _, _, _, hr⟩ ↦ ?_⟩ ⟨ψ, Dψ, hD, hψ, hDψ, hne, rfl⟩
  rw [hr, diracQuotientD_def]
  exact div_nonneg (Real.rpow_nonneg (lpNorm_nonneg _ _) _)
    (Real.rpow_nonneg (lpNorm_nonneg _ _) _)

/-- The Frank--Loss algebraic spinor condition:
`‖φ₀‖ = ‖φ₁‖ > 0` and `Re ⟨φ₀, γ_j φ₁⟩ = 0` for all `j`. -/
def flFamilyCondition {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (φ₀ φ₁ : EuclideanSpace ℂ (Fin N)) : Prop :=
  0 < ‖φ₀‖ ∧ ‖φ₀‖ = ‖φ₁‖ ∧
    ∀ j : Fin d, (⟪φ₀, WithLp.toLp 2 (γ j *ᵥ φ₁.ofLp)⟫_ℂ).re = 0

/-- Definitional unfolding of `flFamilyCondition`. -/
theorem flFamilyCondition_def {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (φ₀ φ₁ : EuclideanSpace ℂ (Fin N)) :
    flFamilyCondition γ φ₀ φ₁ = (0 < ‖φ₀‖ ∧ ‖φ₀‖ = ‖φ₁‖ ∧
      ∀ j : Fin d, (⟪φ₀, WithLp.toLp 2 (γ j *ᵥ φ₁.ofLp)⟫_ℂ).re = 0) := by
  rw [flFamilyCondition]

/-- The Frank--Loss conformal spinor `Ψ_{φ₀, φ₁}(x) = (1 + |x|^2)^{-d/2} (φ₀ + γ·x φ₁)`. -/
def flSpinorFamily {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (φ₀ φ₁ : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin N) :=
  (1 + ‖x‖ ^ 2) ^ (-(d : ℝ) / 2) • (φ₀ + cliffordVec γ x φ₁)

/-- Evaluation of `flSpinorFamily`. -/
@[simp] theorem flSpinorFamily_apply {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (φ₀ φ₁ : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin d)) :
    flSpinorFamily γ φ₀ φ₁ x = (1 + ‖x‖ ^ 2) ^ (-(d : ℝ) / 2) • (φ₀ + cliffordVec γ x φ₁) := by
  rw [flSpinorFamily]

/-- The $d$-dimensional vector curl space `Y_d`. -/
def MemCurlSpaceD (d : ℕ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemLp A (ENNReal.ofReal d) volume ∧
    ∃ B, HasWeakExtDeriv A B ∧ MemLp B (ENNReal.ofReal ((d : ℝ) / 2)) volume

/-- Definitional unfolding of `MemCurlSpaceD`. -/
theorem memCurlSpaceD_def (d : ℕ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    MemCurlSpaceD d A = (MemLp A (ENNReal.ofReal d) volume ∧
      ∃ B, HasWeakExtDeriv A B ∧ MemLp B (ENNReal.ofReal ((d : ℝ) / 2)) volume) := by
  rw [MemCurlSpaceD]

/-- The $L^{d/2}$ norm `‖∇ ∧ A‖_{L^{d/2}}`. -/
def curlNormD (d : ℕ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)) : ℝ :=
  lpNorm ((d : ℝ) / 2) B

/-- Definitional unfolding of `curlNormD`. -/
theorem curlNormD_def (d : ℕ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)) :
    curlNormD d B = lpNorm ((d : ℝ) / 2) B := by
  rw [curlNormD]

/-- The $L^d$ gauge seminorm `‖|A‖|_d` on `ℝ^d`. -/
def gaugeSeminormD (d : ℕ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaugeSeminorm d d A

/-- Definitional unfolding of `gaugeSeminormD`. -/
theorem gaugeSeminormD_def (d : ℕ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    gaugeSeminormD d A = gaugeSeminorm d d A := by
  rw [gaugeSeminormD]

/-- The unpowered quotient `R_d^v(A) = ‖∇ ∧ A‖_{L^{d/2}} / ‖|A‖|_d`. -/
def R_d_v (d : ℕ) (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)) : ℝ :=
  curlNormD d B / gaugeSeminormD d A

/-- Definitional unfolding of `R_d_v`. -/
theorem R_d_v_def (d : ℕ) (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)) :
    R_d_v d A B = curlNormD d B / gaugeSeminormD d A := by
  rw [R_d_v]

/-- The powered vector Sobolev quotient `Q_d^v(A) = R_d^v(A)^{d/2}`. -/
def Q_d_v (d : ℕ) (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)) : ℝ :=
  R_d_v d A B ^ ((d : ℝ) / 2)

/-- Definitional unfolding of `Q_d_v`. -/
theorem Q_d_v_def (d : ℕ) (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)) :
    Q_d_v d A B = R_d_v d A B ^ ((d : ℝ) / 2) := by
  rw [Q_d_v]

/-- The sharp $d$-dimensional vector Sobolev constant `S_d^v`. -/
def sharpCurlSD (d : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ A B, HasWeakExtDeriv A B ∧
    MemLp A (ENNReal.ofReal d) volume ∧
    MemLp B (ENNReal.ofReal ((d : ℝ) / 2)) volume ∧
    ¬ (B =ᵐ[volume] 0) ∧ r = Q_d_v d A B}

/-- Definitional unfolding of `sharpCurlSD`. -/
theorem sharpCurlSD_def (d : ℕ) :
    sharpCurlSD d = sInf {r : ℝ | ∃ A B, HasWeakExtDeriv A B ∧
      MemLp A (ENNReal.ofReal d) volume ∧
      MemLp B (ENNReal.ofReal ((d : ℝ) / 2)) volume ∧
      ¬ (B =ᵐ[volume] 0) ∧ r = Q_d_v d A B} := by
  rw [sharpCurlSD]

/-- Upper bound for `S_d^v` from any nonzero exterior-derivative field `A ∈ Y_d`. -/
theorem sharpCurlSD_le {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (hB : HasWeakExtDeriv A B) (hA : MemLp A (ENNReal.ofReal d) volume)
    (hBm : MemLp B (ENNReal.ofReal ((d : ℝ) / 2)) volume) (hne : ¬ (B =ᵐ[volume] 0)) :
    sharpCurlSD d ≤ Q_d_v d A B := by
  rw [sharpCurlSD_def]
  refine csInf_le ⟨0, fun r ⟨_, _, _, _, _, _, hr⟩ ↦ ?_⟩ ⟨A, B, hB, hA, hBm, hne, rfl⟩
  rw [hr, Q_d_v_def, R_d_v_def, curlNormD_def, gaugeSeminormD_def]
  exact Real.rpow_nonneg (div_nonneg (lpNorm_nonneg _ _) (gaugeSeminorm_nonneg _ _ _)) _

/-- Identification `S_3^v = S_{3/2,curl}` in dimension three. -/
theorem sharpCurlSD_three_eq : sharpCurlSD 3 = sharpCurlS3D := by
  rw [sharpCurlSD_def, sharpCurlS3D_def]
  congr 1
  ext r
  constructor
  · rintro ⟨A, B, hB, hA, hBm, hne, rfl⟩
    refine ⟨A, fun x ↦ curl3DEquiv (B x), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hasWeakCurl3D_def]
      simpa only [LinearIsometryEquiv.symm_apply_apply] using hB
    · simpa using hA
    · exact (curl3DEquiv.toContinuousLinearEquiv.toContinuousLinearMap).comp_memLp' hBm
    · intro hzero
      apply hne
      filter_upwards [hzero] with x hx
      exact curl3DEquiv.injective (by simpa using hx)
    · simp only [Q_d_v_def, R_d_v_def, curlNormD_def, gaugeSeminormD_def,
        sobolevCurlQuotient3D_def, Nat.cast_ofNat]
      have hnorm : lpNorm (3 / 2 : ℝ) (fun x ↦ curl3DEquiv (B x)) = lpNorm (3 / 2 : ℝ) B := by
        simp only [lpNorm_def]
        congr 1
        exact eLpNorm_congr_norm_ae
          (curl3DEquiv.continuous.comp_aestronglyMeasurable hBm.aestronglyMeasurable)
          hBm.aestronglyMeasurable (ae_of_all _ fun x ↦ curl3DEquiv.norm_map (B x))
      rw [hnorm, Real.div_rpow (lpNorm_nonneg _ _) (gaugeSeminorm_nonneg _ _ _)]
  · rintro ⟨A, C, hC, hA, hCm, hne, rfl⟩
    refine ⟨A, fun x ↦ curl3DEquiv.symm (C x), hasWeakCurl3D_def A C ▸ hC, ?_, ?_, ?_, ?_⟩
    · simpa using hA
    · have hCm' : MemLp C (ENNReal.ofReal ((3 : ℕ) / 2 : ℝ)) volume := by
        norm_num
        exact hCm
      exact (curl3DEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp_memLp' hCm'
    · intro hzero
      apply hne
      filter_upwards [hzero] with x hx
      exact curl3DEquiv.symm.injective (by simpa using hx)
    · simp only [Q_d_v_def, R_d_v_def, curlNormD_def, gaugeSeminormD_def,
        sobolevCurlQuotient3D_def, Nat.cast_ofNat,
        lpNorm_curl3DEquiv_symm (3 / 2 : ℝ) hCm.aestronglyMeasurable]
      rw [Real.div_rpow (lpNorm_nonneg _ _) (gaugeSeminorm_nonneg _ _ _)]

end ArbitraryDimension

end Papers.arxiv_2610_15787
