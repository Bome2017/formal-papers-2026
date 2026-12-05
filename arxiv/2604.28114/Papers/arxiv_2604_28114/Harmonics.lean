module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djordje Bogdanović, Marija Dimitrijević
   Ćirić, Stefan Djordjević, Richard J. Szabo, "BV quantization of $ϕ^3$-theory on $λ$-Minkowski
   space: Tree-level correlation functions", arXiv:2604.28114 (v1),
   https://arxiv.org/abs/2604.28114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Papers.arxiv_2604_28114.Kinematics

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Minkowski Coordinate Operators, Plane Waves, and Cylindrical Harmonics

Formalization of the coordinate derivatives, axial generator `∂_φ = x ∂_y - y ∂_x`, Minkowski
d'Alembertian `□`, plane-wave and cylindrical harmonic bases, Jacobi--Anger expansion, eigenvalue
relations, and Erratum 1 (`\label{BasisCyl}`) for $\phi^3$-theory on $\lambda$-Minkowski space
(`arXiv:2604.28114v1`), using standard Lean axioms.

## Main declarations

* `derivMink`, `derivZ`, `derivPhi`, `boxOp`, `derivZ_derivPhi_comm`: coordinate derivatives,
  axial rotation generator, Minkowski d'Alembertian, and `[∂_z, ∂_φ] = 0`.
* `derivMinkCLM`, `derivPhiCLM`, `derivZCLM_derivPhiCLM_comm`: continuous linear differential
  operators on `𝓢(Minkowski4, ℂ)`.
* `planeWave`, `planeWaveDual`, `cylHarmonic`, `cylHarmonicDual`: Cartesian and polar bases,
  Jacobi--Anger expansion (`hasSum_planeWave_toCart_eq_cylHarmonic`), and eigenvalue relations.
* `cylHarmonic_negFlip_eq_neg_one_pow`, `erratum_basisCyl_negFlip_ne`: Erratum 1 showing the
  missing `(-1)^l` factor in `c_{(-E, α, -l, -k_z)}` at `\label{BasisCyl}` (L338).
-/

public section

noncomputable section

open MeasureTheory Complex Real Filter Set
open scoped Real InnerProductSpace SchwartzMap LineDeriv ContDiff Nat

namespace Papers.arxiv_2604_28114

/-! ### 1. Coordinate derivatives, angular generator, and d'Alembertian -/

/-- Directional derivative along the `μ`-th standard Minkowski coordinate axis. -/
def derivMink (μ : Fin 4) (f : Minkowski4 → ℂ) (x : Minkowski4) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single μ (1 : ℝ))

theorem derivMink_def (μ : Fin 4) (f : Minkowski4 → ℂ) (x : Minkowski4) :
    derivMink μ f x = fderiv ℝ f x (EuclideanSpace.single μ (1 : ℝ)) := by rfl

/-- Longitudinal derivative `∂_z` in the `3`-direction on `Minkowski4`. -/
def derivZ (f : Minkowski4 → ℂ) (x : Minkowski4) : ℂ := derivMink 3 f x

theorem derivZ_def (f : Minkowski4 → ℂ) (x : Minkowski4) : derivZ f x = derivMink 3 f x := by rfl

theorem derivZ_eq (f : Minkowski4 → ℂ) (x : Minkowski4) :
    derivZ f x = fderiv ℝ f x (EuclideanSpace.single 3 (1 : ℝ)) := by rfl

/-- Angular rotation generator `∂_φ = x ∂_y - y ∂_x` around the `z`-axis. -/
def derivPhi (f : Minkowski4 → ℂ) (x : Minkowski4) : ℂ :=
  (x 1 : ℂ) * derivMink 2 f x - (x 2 : ℂ) * derivMink 1 f x

theorem derivPhi_def (f : Minkowski4 → ℂ) (x : Minkowski4) :
    derivPhi f x = (x 1 : ℂ) * derivMink 2 f x - (x 2 : ℂ) * derivMink 1 f x := by rfl

/-- Minkowski d'Alembertian `□ = ∂_t² - ∂_x² - ∂_y² - ∂_z²`. -/
def boxOp (f : Minkowski4 → ℂ) (x : Minkowski4) : ℂ :=
  derivMink 0 (derivMink 0 f) x - ∑ i : Fin 3, derivMink i.succ (derivMink i.succ f) x

theorem boxOp_def (f : Minkowski4 → ℂ) (x : Minkowski4) : boxOp f x =
    derivMink 0 (derivMink 0 f) x - ∑ i : Fin 3, derivMink i.succ (derivMink i.succ f) x := by rfl

/-- Explicit four-term form of `boxOp`. -/
theorem boxOp_eq_sub (f : Minkowski4 → ℂ) (x : Minkowski4) :
    boxOp f x = derivMink 0 (derivMink 0 f) x - derivMink 1 (derivMink 1 f) x -
      derivMink 2 (derivMink 2 f) x - derivMink 3 (derivMink 3 f) x := by
  simp only [boxOp_def, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl]; ring

private def coordComplexCLM (μ : Fin 4) : Minkowski4 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj μ)

@[simp] private lemma coordComplexCLM_apply (μ : Fin 4) (x : Minkowski4) :
    coordComplexCLM μ x = (x μ : ℂ) := by rfl

private lemma coordComplexCLM_single_ne {μ ν : Fin 4} (h : μ ≠ ν) :
    coordComplexCLM μ (EuclideanSpace.single ν (1 : ℝ)) = 0 := by
  simp [coordComplexCLM_apply, EuclideanSpace.single, PiLp.single_apply,
    ite_eq_right_iff.mpr fun heq ↦ absurd heq h]

private lemma hasFDerivAt_derivMink {f : Minkowski4 → ℂ} {x : Minkowski4}
    (hf : ContDiffAt ℝ 2 f x) (μ : Fin 4) : HasFDerivAt (derivMink μ f)
      ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single μ (1 : ℝ) : Minkowski4)).comp
        (fderiv ℝ (fderiv ℝ f) x)) x :=
  (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single μ (1 : ℝ) : Minkowski4)).hasFDerivAt.comp
    x ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

/-- Scalar multiplication linearity for `derivMink`. -/
theorem derivMink_const_mul {f : Minkowski4 → ℂ} {x : Minkowski4}
    (hf : DifferentiableAt ℝ f x) (c : ℂ) (μ : Fin 4) :
    derivMink μ (fun y ↦ c * f y) x = c * derivMink μ f x := by
  rw [derivMink_def, fderiv_const_mul hf]; rfl

/-- Scalar multiplication linearity for `derivPhi`. -/
theorem derivPhi_const_mul {f : Minkowski4 → ℂ} {x : Minkowski4}
    (hf : DifferentiableAt ℝ f x) (c : ℂ) :
    derivPhi (fun y ↦ c * f y) x = c * derivPhi f x := by
  rw [derivPhi_def, derivMink_const_mul hf, derivMink_const_mul hf, derivPhi_def]; ring

/-- Scalar multiplication linearity for `boxOp`. -/
theorem boxOp_const_mul {f : Minkowski4 → ℂ} (hf : ContDiff ℝ 2 f) (c : ℂ)
    (x : Minkowski4) : boxOp (fun y ↦ c * f y) x = c * boxOp f x := by
  have hd : ∀ μ, derivMink μ (fun y ↦ c * f y) = fun y ↦ c * derivMink μ f y := fun μ ↦ funext
    fun y ↦ derivMink_const_mul ((hf.differentiable (by norm_num)) y) c μ
  have hd2 : ∀ μ, derivMink μ (derivMink μ (fun y ↦ c * f y)) x =
      c * derivMink μ (derivMink μ f) x := fun μ ↦ by
    rw [hd μ, derivMink_const_mul (hasFDerivAt_derivMink hf.contDiffAt μ).differentiableAt]
  rw [boxOp_eq_sub, hd2 0, hd2 1, hd2 2, hd2 3, boxOp_eq_sub]; ring

/-- Commutativity `[∂_z, ∂_φ] = 0` on twice continuously differentiable functions. -/
theorem derivZ_derivPhi_comm {f : Minkowski4 → ℂ} {x : Minkowski4} (hf : ContDiffAt ℝ 2 f x) :
    derivZ (derivPhi f) x = derivPhi (derivZ f) x := by
  have h1 := hasFDerivAt_derivMink hf 1; have h2 := hasFDerivAt_derivMink hf 2
  have h3 := hasFDerivAt_derivMink hf 3; have hsymm := hf.isSymmSndFDerivAt (by norm_num)
  have hphi : HasFDerivAt (derivPhi f) _ x :=
    ((coordComplexCLM 1).hasFDerivAt.mul h2).sub ((coordComplexCLM 2).hasFDerivAt.mul h1)
  rw [derivZ_eq, hphi.fderiv, derivPhi_def,
    show derivZ f = derivMink 3 f from funext (derivZ_def f)]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, coordComplexCLM_apply,
    coordComplexCLM_single_ne (by decide : (1 : Fin 4) ≠ 3),
    coordComplexCLM_single_ne (by decide : (2 : Fin 4) ≠ 3), mul_zero, add_zero, h3.fderiv,
    derivMink_def]
  rw [hsymm.eq (EuclideanSpace.single 3 (1 : ℝ) : Minkowski4) (EuclideanSpace.single 2 (1 : ℝ)),
    hsymm.eq (EuclideanSpace.single 3 (1 : ℝ) : Minkowski4) (EuclideanSpace.single 1 (1 : ℝ))]

/-- Schwartz-space continuous linear derivative operator `∂_μ` in the `μ`-th coordinate. -/
def derivMinkCLM (μ : Fin 4) : 𝓢(Minkowski4, ℂ) →L[ℂ] 𝓢(Minkowski4, ℂ) :=
  LineDeriv.lineDerivOpCLM ℂ 𝓢(Minkowski4, ℂ) (EuclideanSpace.single μ (1 : ℝ))

theorem derivMinkCLM_def (μ : Fin 4) : derivMinkCLM μ =
    LineDeriv.lineDerivOpCLM ℂ 𝓢(Minkowski4, ℂ) (EuclideanSpace.single μ (1 : ℝ)) := by rfl

@[simp] theorem derivMinkCLM_apply_apply (μ : Fin 4) (f : 𝓢(Minkowski4, ℂ)) (x : Minkowski4) :
    derivMinkCLM μ f x = derivMink μ f x :=
  (SchwartzMap.lineDerivOp_apply_eq_fderiv (EuclideanSpace.single μ (1 : ℝ)) f x).trans
    (derivMink_def μ f x).symm

/-- Schwartz-space angular generator `∂_φ = x ∂_y - y ∂_x` as a continuous linear map. -/
def derivPhiCLM : 𝓢(Minkowski4, ℂ) →L[ℂ] 𝓢(Minkowski4, ℂ) :=
  (SchwartzMap.smulLeftCLM ℂ (fun x : Minkowski4 ↦ (x 1 : ℂ))) ∘L derivMinkCLM 2 -
    (SchwartzMap.smulLeftCLM ℂ (fun x : Minkowski4 ↦ (x 2 : ℂ))) ∘L derivMinkCLM 1

theorem derivPhiCLM_def : derivPhiCLM =
    (SchwartzMap.smulLeftCLM ℂ (fun x : Minkowski4 ↦ (x 1 : ℂ))) ∘L derivMinkCLM 2 -
      (SchwartzMap.smulLeftCLM ℂ (fun x : Minkowski4 ↦ (x 2 : ℂ))) ∘L derivMinkCLM 1 := by rfl

@[simp] theorem derivPhiCLM_apply_apply (f : 𝓢(Minkowski4, ℂ)) (x : Minkowski4) :
    derivPhiCLM f x = derivPhi f x := by
  have hg1 : Function.HasTemperateGrowth (fun y : Minkowski4 ↦ (y 1 : ℂ)) :=
    (coordComplexCLM 1).hasTemperateGrowth
  have hg2 : Function.HasTemperateGrowth (fun y : Minkowski4 ↦ (y 2 : ℂ)) :=
    (coordComplexCLM 2).hasTemperateGrowth
  simp only [derivPhiCLM_def, sub_apply, ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg1, SchwartzMap.smulLeftCLM_apply_apply hg2,
    derivMinkCLM_apply_apply, smul_eq_mul, derivPhi_def]

/-- Commutativity `[∂_z, ∂_φ] = 0` on `𝓢(Minkowski4, ℂ)`. -/
theorem derivZCLM_derivPhiCLM_comm (f : 𝓢(Minkowski4, ℂ)) :
    derivMinkCLM 3 (derivPhiCLM f) = derivPhiCLM (derivMinkCLM 3 f) := by
  ext x
  have h1 : (fun y ↦ derivPhiCLM f y) = derivPhi f := funext (derivPhiCLM_apply_apply f)
  have h2 : (fun y ↦ derivMinkCLM 3 f y) = derivZ f :=
    funext fun y ↦ (derivMinkCLM_apply_apply 3 f y).trans (derivZ_def f y).symm
  rw [derivMinkCLM_apply_apply, ← derivZ_def, derivPhiCLM_apply_apply,
    show derivZ (derivPhiCLM f) x = derivZ (derivPhi f) x by simp only [derivZ_eq, h1],
    show derivPhi (derivMinkCLM 3 f) x = derivPhi (derivZ f) x by
      simp only [derivPhi_def, derivMink_def, h2]]
  exact derivZ_derivPhi_comm ((f.smooth 2).contDiffAt)

/-! ### 2. Plane waves, cylindrical harmonics, Erratum 1, and Jacobi--Anger -/

/-- Minkowski plane wave `e_k(x) = exp (-i k · x)`. -/
def planeWave (k x : Minkowski4) : ℂ := Complex.exp (-Complex.I * (minkInner k x : ℂ))

theorem planeWave_def (k x : Minkowski4) :
    planeWave k x = Complex.exp (-Complex.I * (minkInner k x : ℂ)) := by rfl

/-- Dual Minkowski plane wave `e^k(x) = e_{-k}(x) = exp (i k · x)`. -/
def planeWaveDual (k x : Minkowski4) : ℂ := Complex.exp (Complex.I * (minkInner k x : ℂ))

theorem planeWaveDual_def (k x : Minkowski4) :
    planeWaveDual k x = Complex.exp (Complex.I * (minkInner k x : ℂ)) := by rfl

@[simp] theorem planeWaveDual_eq_planeWave_neg (k x : Minkowski4) :
    planeWaveDual k x = planeWave (-k) x := by
  simp only [planeWaveDual_def, planeWave_def, minkInner_neg_left, Complex.ofReal_neg,
    mul_neg, neg_mul, neg_neg]

@[simp] theorem planeWave_zero_left (x : Minkowski4) : planeWave 0 x = 1 := by simp [planeWave_def]

theorem planeWave_add_left (k₁ k₂ x : Minkowski4) :
    planeWave (k₁ + k₂) x = planeWave k₁ x * planeWave k₂ x := by
  simp only [planeWave_def, minkInner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma hasFDerivAt_planeWave (k x : Minkowski4) : HasFDerivAt (planeWave k)
    ((-Complex.I * planeWave k x) • (Complex.ofRealCLM.comp (minkInnerBL k))) x := by
  let L : Minkowski4 →L[ℝ] ℂ := Complex.ofRealCLM.comp (minkInnerBL k)
  refine ((Complex.hasDerivAt_exp (-Complex.I * (minkInner k x : ℂ))).comp_hasFDerivAt x
    ((L.hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [L])).const_mul (-Complex.I))).congr_fderiv ?_
  ext v; simp [L, planeWave_def]; ring

@[simp] theorem derivMink_zero_planeWave (k x : Minkowski4) :
    derivMink 0 (planeWave k) x = -Complex.I * (k 0 : ℂ) * planeWave k x := by
  rw [derivMink_def, (hasFDerivAt_planeWave k x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    minkInnerBL_apply, show minkInner k (EuclideanSpace.single 0 1) = k 0 by simp [minkInner_def],
    smul_eq_mul]; ring

@[simp] theorem derivMink_succ_planeWave (k x : Minkowski4) (i : Fin 3) :
    derivMink i.succ (planeWave k) x = Complex.I * (k i.succ : ℂ) * planeWave k x := by
  rw [derivMink_def, (hasFDerivAt_planeWave k x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    minkInnerBL_apply, show minkInner k (EuclideanSpace.single i.succ 1) = -k i.succ by
      fin_cases i <;> simp [minkInner_def], smul_eq_mul, Complex.ofReal_neg]; ring

@[simp] theorem derivZ_planeWave (k x : Minkowski4) :
    derivZ (planeWave k) x = Complex.I * (k 3 : ℂ) * planeWave k x :=
  derivMink_succ_planeWave k x 2

@[simp] theorem derivPhi_planeWave (k x : Minkowski4) :
    derivPhi (planeWave k) x = Complex.I * ((x 1 * k 2 - x 2 * k 1 : ℝ) : ℂ) * planeWave k x := by
  rw [derivPhi_def, show (2 : Fin 4) = Fin.succ 1 from rfl,
    show (1 : Fin 4) = Fin.succ 0 from rfl, derivMink_succ_planeWave, derivMink_succ_planeWave]
  push_cast; ring

@[simp] theorem boxOp_planeWave (k x : Minkowski4) :
    boxOp (planeWave k) x = -(minkSq k : ℂ) * planeWave k x := by
  have hd2 : ∀ (μ : Fin 4) (c : ℂ), (∀ y, derivMink μ (planeWave k) y = c * planeWave k y) →
      derivMink μ (derivMink μ (planeWave k)) x = c * (c * planeWave k x) := fun μ c hc ↦ by
    rw [show derivMink μ (planeWave k) = fun y ↦ c * planeWave k y from funext hc, derivMink_def,
      fderiv_const_mul (hasFDerivAt_planeWave k x).differentiableAt, smul_apply, smul_eq_mul,
      ← derivMink_def, hc]
  rw [boxOp_eq_sub, hd2 0 _ (derivMink_zero_planeWave k),
    hd2 1 _ (fun y ↦ derivMink_succ_planeWave k y 0),
    hd2 2 _ (fun y ↦ derivMink_succ_planeWave k y 1),
    hd2 3 _ (fun y ↦ derivMink_succ_planeWave k y 2), minkSq_def]
  push_cast; linear_combination ((k 0 : ℂ) ^ 2 - (k 1 : ℂ) ^ 2 - (k 2 : ℂ) ^ 2 -
    (k 3 : ℂ) ^ 2) * planeWave k x * Complex.I_sq

/-- Cylindrical harmonic `c_k(x) = J_l(α r) ((x + i y)/r)^l exp(-i E t + i k_z z)` defined
globally without branch cuts on `Minkowski4`. -/
def cylHarmonic (k : CylMomentum) (x : Minkowski4) : ℂ :=
  (Real.besselJ k.l (k.α * Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) : ℂ) *
    (((x 1 : ℂ) + Complex.I * (x 2 : ℂ)) / (Real.sqrt (x 1 ^ 2 + x 2 ^ 2) : ℂ)) ^ k.l *
    Complex.exp (-Complex.I * (k.E : ℂ) * (x 0 : ℂ) + Complex.I * (k.kz : ℂ) * (x 3 : ℂ))

theorem cylHarmonic_def (k : CylMomentum) (x : Minkowski4) : cylHarmonic k x =
    (Real.besselJ k.l (k.α * Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) : ℂ) *
      (((x 1 : ℂ) + Complex.I * (x 2 : ℂ)) / (Real.sqrt (x 1 ^ 2 + x 2 ^ 2) : ℂ)) ^ k.l *
      Complex.exp (-Complex.I * (k.E : ℂ) * (x 0 : ℂ) +
        Complex.I * (k.kz : ℂ) * (x 3 : ℂ)) := by rfl

/-- Polar evaluation of `cylHarmonic` valid for all `0 ≤ r` and `phi : ℝ` without branch cuts. -/
theorem cylHarmonic_polar (k : CylMomentum) {r : ℝ} (hr : 0 ≤ r) (phi t z : ℝ) :
    cylHarmonic k (WithLp.toLp 2 ![t, r * Real.cos phi, r * Real.sin phi, z]) =
      (Real.besselJ k.l (k.α * r) : ℂ) * Complex.exp (Complex.I * (k.l : ℂ) * (phi : ℂ)) *
        Complex.exp (-Complex.I * (k.E : ℂ) * (t : ℂ) + Complex.I * (k.kz : ℂ) * (z : ℂ)) := by
  let x : Minkowski4 := WithLp.toLp 2 ![t, r * Real.cos phi, r * Real.sin phi, z]
  have hsq : Real.sqrt ((r * Real.cos phi) ^ 2 + (r * Real.sin phi) ^ 2) = r := by
    rw [show (r * Real.cos phi) ^ 2 + (r * Real.sin phi) ^ 2 =
        r ^ 2 * (Real.cos phi ^ 2 + Real.sin phi ^ 2) by ring,
      Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr]
  change cylHarmonic k x = _
  rw [cylHarmonic_def, show x 0 = t from rfl, show x 1 = r * Real.cos phi from rfl,
    show x 2 = r * Real.sin phi from rfl, show x 3 = z from rfl, hsq]
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp only [mul_zero, Complex.ofReal_zero, zero_mul]
    rcases eq_or_ne k.l 0 with hl | hl <;> simp [hl]
  · have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    rw [show (((r * Real.cos phi : ℝ) : ℂ) + Complex.I * ((r * Real.sin phi : ℝ) : ℂ)) /
        (r : ℂ) = Complex.exp ((phi : ℂ) * Complex.I) by
      rw [Complex.exp_mul_I]; push_cast; field_simp [hrC], ← Complex.exp_int_mul]
    congr 2; congr 1; ring

/-- **Erratum 1 (`\label{BasisCyl}` L338)**: `cylHarmonic k.negFlip` differs from the dual
cylindrical harmonic `J_l(α r) e^{-i l φ} e^{i E t - i k_z z}` by `(-1)^k.l`. -/
theorem cylHarmonic_negFlip_eq_neg_one_pow (k : CylMomentum) (x : Minkowski4) :
    cylHarmonic k.negFlip x = (-1 : ℂ) ^ k.l *
      ((Real.besselJ k.l (k.α * Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) : ℂ) *
        (((x 1 : ℂ) - Complex.I * (x 2 : ℂ)) / (Real.sqrt (x 1 ^ 2 + x 2 ^ 2) : ℂ)) ^ k.l *
        Complex.exp (Complex.I * (k.E : ℂ) * (x 0 : ℂ) -
          Complex.I * (k.kz : ℂ) * (x 3 : ℂ))) := by
  rw [cylHarmonic_def]; simp only [CylMomentum.negFlip_E, CylMomentum.negFlip_α,
    CylMomentum.negFlip_l, CylMomentum.negFlip_kz, Real.besselJ_neg_int]
  set r : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
  set x₁ : ℂ := (x 1 : ℂ); set x₂ : ℂ := (x 2 : ℂ)
  have hconj : ((x₁ + Complex.I * x₂) / (r : ℂ)) ^ (-k.l) =
      ((x₁ - Complex.I * x₂) / (r : ℂ)) ^ k.l := by
    rcases eq_or_ne r 0 with hr0 | hr0
    · have h0 : x 1 ^ 2 + x 2 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hr0
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 2)])
      have hx2 : x 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 1)])
      rcases eq_or_ne k.l 0 with hl | hl <;> simp [r, x₁, x₂, hr0, hx1, hx2, hl, zero_zpow]
    · have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
      have hnorm : (x₁ + Complex.I * x₂) * (x₁ - Complex.I * x₂) = (r : ℂ) ^ 2 := by
        rw [show (r : ℂ) ^ 2 = x₁ ^ 2 + x₂ ^ 2 by
          dsimp [x₁, x₂]; exact_mod_cast Real.sq_sqrt (by positivity)]
        linear_combination -x₂ ^ 2 * Complex.I_sq
      rw [zpow_neg, ← inv_zpow]; congr 1; rw [inv_div, div_eq_div_iff
        (fun hz ↦ pow_ne_zero 2 hrC (by rw [← hnorm, hz, zero_mul])) hrC]
      linear_combination -hnorm
  rw [hconj]; push_cast
  rw [show -Complex.I * -(k.E : ℂ) * (x 0 : ℂ) + Complex.I * -(k.kz : ℂ) * (x 3 : ℂ) =
    Complex.I * (k.E : ℂ) * (x 0 : ℂ) - Complex.I * (k.kz : ℂ) * (x 3 : ℂ) by ring]; ring

/-- Polar form of `cylHarmonic k.negFlip`, showing the `(-1)^k.l` factor explicitly. -/
theorem cylHarmonic_negFlip_polar (k : CylMomentum) {r : ℝ} (hr : 0 ≤ r) (phi t z : ℝ) :
    cylHarmonic k.negFlip (WithLp.toLp 2 ![t, r * Real.cos phi, r * Real.sin phi, z]) =
      (-1 : ℂ) ^ k.l * (Real.besselJ k.l (k.α * r) : ℂ) *
        Complex.exp (-Complex.I * (k.l : ℂ) * (phi : ℂ)) *
        Complex.exp (Complex.I * (k.E : ℂ) * (t : ℂ) - Complex.I * (k.kz : ℂ) * (z : ℂ)) := by
  rw [cylHarmonic_polar k.negFlip hr phi t z]
  simp only [CylMomentum.negFlip_E, CylMomentum.negFlip_α, CylMomentum.negFlip_l,
    CylMomentum.negFlip_kz, Real.besselJ_neg_int]; push_cast
  rw [show Complex.I * -(k.l : ℂ) * (phi : ℂ) = -Complex.I * (k.l : ℂ) * (phi : ℂ) by ring,
    show -Complex.I * -(k.E : ℂ) * (t : ℂ) + Complex.I * -(k.kz : ℂ) * (z : ℂ) =
      Complex.I * (k.E : ℂ) * (t : ℂ) - Complex.I * (k.kz : ℂ) * (z : ℂ) by ring, mul_assoc]

private lemma neg_one_zpow_sq (l : ℤ) : (-1 : ℂ) ^ l * (-1 : ℂ) ^ l = 1 := by
  rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num

/-- Corrected dual cylindrical harmonic `c^k(x) = (-1)^l c_{(-E, α, -l, -kz)}(x)`. -/
def cylHarmonicDual (k : CylMomentum) (x : Minkowski4) : ℂ :=
  (-1 : ℂ) ^ k.l * cylHarmonic k.negFlip x

theorem cylHarmonicDual_def (k : CylMomentum) (x : Minkowski4) :
    cylHarmonicDual k x = (-1 : ℂ) ^ k.l * cylHarmonic k.negFlip x := by rfl

/-- Polar evaluation of `cylHarmonicDual` matching `J_l(α r) e^{-i l φ} e^{i E t - i k_z z}`. -/
theorem cylHarmonicDual_polar (k : CylMomentum) {r : ℝ} (hr : 0 ≤ r) (phi t z : ℝ) :
    cylHarmonicDual k (WithLp.toLp 2 ![t, r * Real.cos phi, r * Real.sin phi, z]) =
      (Real.besselJ k.l (k.α * r) : ℂ) * Complex.exp (-Complex.I * (k.l : ℂ) * (phi : ℂ)) *
        Complex.exp (Complex.I * (k.E : ℂ) * (t : ℂ) - Complex.I * (k.kz : ℂ) * (z : ℂ)) := by
  rw [cylHarmonicDual_def, cylHarmonic_negFlip_polar k hr phi t z]
  linear_combination ((Real.besselJ k.l (k.α * r) : ℂ) * Complex.exp
    (-Complex.I * (k.l : ℂ) * (phi : ℂ)) * Complex.exp (Complex.I * (k.E : ℂ) * (t : ℂ) -
      Complex.I * (k.kz : ℂ) * (z : ℂ))) * neg_one_zpow_sq k.l

/-- `cylHarmonicDual k` is the pointwise complex conjugate of `cylHarmonic k`. -/
theorem cylHarmonicDual_eq_starRingEnd_cylHarmonic (k : CylMomentum) (x : Minkowski4) :
    cylHarmonicDual k x = starRingEnd ℂ (cylHarmonic k x) := by
  rw [cylHarmonicDual_def, cylHarmonic_negFlip_eq_neg_one_pow, cylHarmonic_def, ← mul_assoc,
    neg_one_zpow_sq, one_mul]
  simp only [map_mul, map_zpow₀, map_div₀, map_add, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_conj, map_neg, neg_neg]
  rw [show Complex.I * (k.E : ℂ) * (x 0 : ℂ) - Complex.I * (k.kz : ℂ) * (x 3 : ℂ) =
      Complex.I * (k.E : ℂ) * (x 0 : ℂ) + -Complex.I * (k.kz : ℂ) * (x 3 : ℂ) by ring]
  congr 1; congr 1; ring_nf

/-- Positivity of `J_1(1)` via the Poisson integral representation. -/
theorem besselJ_one_one_pos : 0 < Real.besselJ 1 1 := by
  rw [Real.besselJ_eq_poisson_integral (by norm_num : (-1 / 2 : ℝ) < 1) zero_lt_one]
  exact mul_pos (div_pos (by positivity) (mul_pos (Real.sqrt_pos.mpr Real.pi_pos)
    (Real.Gamma_pos_of_pos (by norm_num)))) (intervalIntegral.integral_pos (by norm_num)
    ((((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦
      Or.inr (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn)
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.two_le_pi],
        by linarith [ht.2, Real.two_le_pi]⟩)) ⟨0, by norm_num, by norm_num⟩)

/-- Explicit counterexample for **Erratum 1 (`\label{BasisCyl}` L338)**: at `k = (0, 1, 1, 0)` and
`x = (0, 1, 0, 0)`, `cylHarmonic k.negFlip x = -J₁(1) ≠ J₁(1) = cylHarmonicDual k x`. -/
theorem erratum_basisCyl_negFlip_ne :
    ∃ (k : CylMomentum) (x : Minkowski4),
      cylHarmonic k.negFlip x = -(Real.besselJ 1 1 : ℂ) ∧
      cylHarmonicDual k x = (Real.besselJ 1 1 : ℂ) ∧
      cylHarmonic k.negFlip x ≠ cylHarmonicDual k x := by
  let k : CylMomentum := ⟨0, 1, 1, 0⟩
  let x : Minkowski4 := WithLp.toLp 2 ![0, 1 * Real.cos 0, 1 * Real.sin 0, 0]
  have h1 : cylHarmonic k.negFlip x = -(Real.besselJ 1 1 : ℂ) := by
    rw [cylHarmonic_negFlip_polar k zero_le_one 0 0 0]; simp [k]
  have h2 : cylHarmonicDual k x = (Real.besselJ 1 1 : ℂ) := by
    rw [cylHarmonicDual_polar k zero_le_one 0 0 0]; simp [k]
  refine ⟨k, x, h1, h2, fun heq ↦ ?_⟩; rw [h1, h2] at heq
  have h0 : (2 : ℂ) * (Real.besselJ 1 1 : ℂ) = 0 := by linear_combination -heq
  exact besselJ_one_one_pos.ne'
    (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by norm_num)))

private lemma complex_I_zpow_eq_exp (l : ℤ) :
    Complex.I ^ l = Complex.exp (Complex.I * (l : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) := by
  rw [show Complex.I * (l : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
      (l : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]

private lemma cylHarmonic_arg_polar (k : CylMomentum) (x : Minkowski4) :
    let w : ℂ := (x 1 : ℂ) + Complex.I * (x 2 : ℂ)
    cylHarmonic k x = (Real.besselJ k.l (k.α * ‖w‖) : ℂ) *
      Complex.exp (Complex.I * (k.l : ℂ) * (Complex.arg w : ℂ)) *
      Complex.exp (-Complex.I * (k.E : ℂ) * (x 0 : ℂ) + Complex.I * (k.kz : ℂ) * (x 3 : ℂ)) := by
  intro w; have hx1 : x 1 = ‖w‖ * Real.cos w.arg := by simp [w]
  have hx2 : x 2 = ‖w‖ * Real.sin w.arg := by simp [w]
  rw [show x = WithLp.toLp 2 ![x 0, ‖w‖ * Real.cos w.arg, ‖w‖ * Real.sin w.arg, x 3] by
    ext i; fin_cases i <;> [rfl; exact hx1; exact hx2; rfl]]
  exact cylHarmonic_polar k (norm_nonneg w) w.arg (x 0) (x 3)

private lemma minkInner_toCart (k : CylMomentum) (ϑ : ℝ) (x : Minkowski4) :
    let w : ℂ := (x 1 : ℂ) + Complex.I * (x 2 : ℂ)
    minkInner (k.toCart ϑ) x = k.E * x 0 - k.α * ‖w‖ * Real.cos (w.arg - ϑ) - k.kz * x 3 := by
  intro w; rw [minkInner_def, CylMomentum.toCart_apply_zero, CylMomentum.toCart_apply_one,
    CylMomentum.toCart_apply_two, CylMomentum.toCart_apply_three, Real.cos_sub,
    show x 1 = ‖w‖ * Real.cos w.arg by simp [w], show x 2 = ‖w‖ * Real.sin w.arg by simp [w]]; ring

/-- **Jacobi--Anger expansion (`\label{eq:planetocylAdd}` L436)**:
`e_{(E, α cos ϑ, α sin ϑ, kz)}(x) = ∑_{l ∈ ℤ} i^l e^{-i l ϑ} c_{(E, α, l, kz)}(x)`. -/
theorem hasSum_planeWave_toCart_eq_cylHarmonic (E α kz ϑ : ℝ) (x : Minkowski4) :
    HasSum (fun l : ℤ ↦ Complex.I ^ l * Complex.exp (-Complex.I * (l : ℂ) * (ϑ : ℂ)) *
        cylHarmonic ⟨E, α, l, kz⟩ x)
      (planeWave (CylMomentum.toCart ⟨E, α, 0, kz⟩ ϑ) x) := by
  let w : ℂ := (x 1 : ℂ) + Complex.I * (x 2 : ℂ)
  have hJA := (Complex.hasSum_jacobiAnger ((α * ‖w‖ : ℝ) : ℂ) (Real.pi / 2 + w.arg - ϑ)).mul_right
    (Complex.exp (-Complex.I * (E : ℂ) * (x 0 : ℂ) + Complex.I * (kz : ℂ) * (x 3 : ℂ)))
  rw [show Complex.exp (Complex.I * ((α * ‖w‖ : ℝ) : ℂ) *
      (Real.sin (Real.pi / 2 + w.arg - ϑ) : ℂ)) *
      Complex.exp (-Complex.I * (E : ℂ) * (x 0 : ℂ) + Complex.I * (kz : ℂ) * (x 3 : ℂ)) =
      planeWave (CylMomentum.toCart ⟨E, α, 0, kz⟩ ϑ) x by
    rw [← Complex.exp_add, planeWave_def, minkInner_toCart ⟨E, α, 0, kz⟩ ϑ x,
      show Real.pi / 2 + w.arg - ϑ = (w.arg - ϑ) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    congr 1; dsimp [w]; push_cast; ring] at hJA
  refine hJA.congr_fun fun l ↦ ?_
  rw [cylHarmonic_arg_polar ⟨E, α, l, kz⟩ x, Real.ofReal_besselJ_intCast, complex_I_zpow_eq_exp l]
  have hexp : Complex.exp (Complex.I * (l : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (l : ℂ) * (ϑ : ℂ)) *
      Complex.exp (Complex.I * (l : ℂ) * (w.arg : ℂ)) =
      Complex.exp (Complex.I * (l : ℂ) * ((Real.pi / 2 + w.arg - ϑ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination (Complex.besselJ (l : ℂ) ((α * ‖w‖ : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (E : ℂ) * (x 0 : ℂ) + Complex.I * (kz : ℂ) * (x 3 : ℂ))) * hexp

/-- Integral representation of `cylHarmonic` via plane waves over `ϑ ∈ [-π, π]`. -/
theorem cylHarmonic_eq_integral_planeWave (k : CylMomentum) (x : Minkowski4) :
    cylHarmonic k x = (2 * Real.pi : ℂ)⁻¹ * Complex.I ^ (-k.l) *
      ∫ ϑ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (k.l : ℂ) * (ϑ : ℂ)) * planeWave (k.toCart ϑ) x := by
  let w : ℂ := (x 1 : ℂ) + Complex.I * (x 2 : ℂ); let c : ℝ := Real.pi / 2 + w.arg
  let g : ℝ → ℂ := fun θ ↦
    Complex.exp (Complex.I * (((k.α * ‖w‖ : ℝ) : ℂ) * Real.sin θ - (k.l : ℂ) * θ))
  have hintegrand : ∀ ϑ : ℝ, Complex.exp (Complex.I * (k.l : ℂ) * (ϑ : ℂ)) *
      planeWave (k.toCart ϑ) x =
      Complex.exp (-Complex.I * (k.E : ℂ) * (x 0 : ℂ) + Complex.I * (k.kz : ℂ) * (x 3 : ℂ)) *
        Complex.exp (Complex.I * (k.l : ℂ) * (w.arg : ℂ)) * Complex.I ^ k.l * g (c - ϑ) := by
    intro ϑ
    rw [planeWave_def, minkInner_toCart k ϑ x, ← show Real.sin (c - ϑ) = Real.cos (w.arg - ϑ) by
        rw [show c - ϑ = (w.arg - ϑ) + Real.pi / 2 by simp only [c]; ring,
          Real.sin_add_pi_div_two], complex_I_zpow_eq_exp k.l]
    simp only [g, ← Complex.exp_add]; congr 1; simp only [c]; dsimp [w]; push_cast; ring
  have hper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp only [g, Real.sin_add_two_pi]
    rw [show Complex.I * (((k.α * ‖w‖ : ℝ) : ℂ) * Real.sin θ -
          (k.l : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.I * (((k.α * ‖w‖ : ℝ) : ℂ) * Real.sin θ - (k.l : ℂ) * θ) +
          (-k.l : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hint_sub : ∫ ϑ in (-Real.pi)..Real.pi, g (c - ϑ) = ∫ θ in (-Real.pi)..Real.pi, g θ := by
    rw [intervalIntegral.integral_comp_sub_left g c (a := -Real.pi) (b := Real.pi)]
    simpa only [show c - Real.pi + 2 * Real.pi = c + Real.pi by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring, sub_neg_eq_add] using
      hper.intervalIntegral_add_eq (c - Real.pi) (-Real.pi)
  simp_rw [hintegrand, intervalIntegral.integral_const_mul, hint_sub]
  rw [cylHarmonic_arg_polar k x, Real.ofReal_besselJ_intCast, Complex.besselJ_int_eq_integral]
  have hz : (1 : ℂ) - Complex.I ^ (-k.l) * Complex.I ^ k.l = 0 := by
    rw [← zpow_add₀ Complex.I_ne_zero, neg_add_cancel, zpow_zero, sub_self]
  linear_combination ((2 * Real.pi : ℂ)⁻¹ * (∫ θ in (-Real.pi)..Real.pi, g θ) *
    Complex.exp (Complex.I * (k.l : ℂ) * (w.arg : ℂ)) *
    Complex.exp (-Complex.I * (k.E : ℂ) * (x 0 : ℂ) +
      Complex.I * (k.kz : ℂ) * (x 3 : ℂ))) * hz

private lemma contDiff_toCart (k : CylMomentum) : ContDiff ℝ ∞ (fun ϑ : ℝ ↦ k.toCart ϑ) := by
  rw [show (fun ϑ : ℝ ↦ k.toCart ϑ) = fun ϑ ↦ WithLp.toLp 2 ![k.E, 0, 0, k.kz] +
      (k.α * Real.cos ϑ) • EuclideanSpace.single 1 (1 : ℝ) +
      (k.α * Real.sin ϑ) • EuclideanSpace.single 2 (1 : ℝ) by ext ϑ i; fin_cases i <;> simp]
  exact ((contDiff_const.add ((contDiff_const.mul Real.contDiff_cos).smul contDiff_const)).add
    ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const))

private lemma contDiff_planeWave_toCart (k : CylMomentum) :
    ContDiff ℝ ∞ (fun p : Minkowski4 × ℝ ↦ planeWave (k.toCart p.2) p.1) := by
  have heq : (fun p : Minkowski4 × ℝ ↦ minkInner (k.toCart p.2) p.1) =
      fun p ↦ minkInnerBL (k.toCart p.2) p.1 := funext fun p ↦ (minkInnerBL_apply _ _).symm
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (heq ▸
    minkInnerBL.isBoundedBilinearMap.contDiff.comp
      (((contDiff_toCart k).comp contDiff_snd).prodMk contDiff_fst)))).cexp

private def cylKer (k : CylMomentum) (g : ℝ → ℂ) (x : Minkowski4) (ϑ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k.l : ℂ) * (ϑ : ℂ)) * g ϑ * planeWave (k.toCart ϑ) x

private lemma contDiff_cylKer (k : CylMomentum) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : Minkowski4 × ℝ ↦ cylKer k g p.1 p.2) :=
  (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp).mul
    (hg.comp contDiff_snd)).mul (contDiff_planeWave_toCart k)

private def cylIntegral (k : CylMomentum) (g : ℝ → ℂ) (x : Minkowski4) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * Complex.I ^ (-k.l) * ∫ ϑ in (-Real.pi)..Real.pi, cylKer k g x ϑ

private lemma cylIntegral_one (k : CylMomentum) : cylIntegral k (fun _ ↦ 1) = cylHarmonic k :=
  funext fun x ↦ by simp only [cylIntegral, cylKer, mul_one, cylHarmonic_eq_integral_planeWave]

/-- Smoothness of cylindrical harmonics on all of `Minkowski4`. -/
theorem contDiff_cylHarmonic (k : CylMomentum) : ContDiff ℝ ∞ (cylHarmonic k) := by
  rw [← cylIntegral_one k]
  exact contDiff_const.mul ((contDiff_cylKer k contDiff_const).parametric_intervalIntegral)

/-- Smoothness of dual cylindrical harmonics on all of `Minkowski4`. -/
theorem contDiff_cylHarmonicDual (k : CylMomentum) : ContDiff ℝ ∞ (cylHarmonicDual k) := by
  rw [show cylHarmonicDual k = fun x ↦ (-1 : ℂ) ^ k.l * cylHarmonic k.negFlip x from
    funext (cylHarmonicDual_def k)]
  exact contDiff_const.mul (contDiff_cylHarmonic k.negFlip)

private def planeWaveDerivFactor (μ : Fin 4) (k : CylMomentum) (ϑ : ℝ) : ℂ := match μ with
  | 0 => -Complex.I * (k.E : ℂ) | 1 => Complex.I * ((k.α * Real.cos ϑ : ℝ) : ℂ)
  | 2 => Complex.I * ((k.α * Real.sin ϑ : ℝ) : ℂ) | 3 => Complex.I * (k.kz : ℂ)

private lemma derivMink_planeWave_toCart (μ : Fin 4) (k : CylMomentum) (ϑ : ℝ) (x : Minkowski4) :
    derivMink μ (planeWave (k.toCart ϑ)) x =
      planeWaveDerivFactor μ k ϑ * planeWave (k.toCart ϑ) x := by
  fin_cases μ
  · simp [planeWaveDerivFactor]
  · simpa [planeWaveDerivFactor] using derivMink_succ_planeWave (k.toCart ϑ) x 0
  · simpa [planeWaveDerivFactor] using derivMink_succ_planeWave (k.toCart ϑ) x 1
  · simpa [planeWaveDerivFactor] using derivMink_succ_planeWave (k.toCart ϑ) x 2

private lemma contDiff_planeWaveDerivFactor (μ : Fin 4) (k : CylMomentum) :
    ContDiff ℝ ∞ (planeWaveDerivFactor μ k) := by
  fin_cases μ
  · exact contDiff_const
  · exact contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_cos))
  · exact contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_sin))
  · exact contDiff_const

private lemma derivMink_cylIntegral (μ : Fin 4) (k : CylMomentum) {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (x : Minkowski4) :
    derivMink μ (cylIntegral k g) x =
      cylIntegral k (fun ϑ ↦ g ϑ * planeWaveDerivFactor μ k ϑ) x := by
  have hint_deriv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun y ϑ ↦ cylKer k g y ϑ) (x₀ := x) Filter.univ_mem (a := -Real.pi) (b := Real.pi)
    ((contDiff_cylKer k hg).contDiffOn.of_le (by simp))
  rw [derivMink_def, show cylIntegral k g = fun y ↦ (2 * Real.pi : ℂ)⁻¹ * Complex.I ^ (-k.l) *
      ∫ ϑ in (-Real.pi)..Real.pi, cylKer k g y ϑ from rfl, (hint_deriv.const_mul _).fderiv]
  simp only [smul_apply, smul_eq_mul, cylIntegral]; congr 1
  have hI : IntervalIntegrable (fun ϑ ↦ fderiv ℝ (fun y ↦ cylKer k g y ϑ) x)
      volume (-Real.pi) Real.pi := by
    refine Continuous.intervalIntegrable ?_ _ _
    have hfd : ∀ ϑ, fderiv ℝ (fun y ↦ cylKer k g y ϑ) x =
        (Complex.exp (Complex.I * (k.l : ℂ) * (ϑ : ℂ)) * g ϑ *
          (-Complex.I * planeWave (k.toCart ϑ) x)) •
            (Complex.ofRealCLM.comp (minkInnerBL (k.toCart ϑ))) := fun ϑ ↦ by
      simpa only [smul_smul, cylKer] using ((hasFDerivAt_planeWave (k.toCart ϑ) x).const_mul
        (Complex.exp (Complex.I * (k.l : ℂ) * (ϑ : ℂ)) * g ϑ)).fderiv
    simp_rw [hfd]
    exact (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      hg.continuous).mul (continuous_const.mul ((contDiff_planeWave_toCart k).continuous.comp
        (continuous_const.prodMk continuous_id)))).smul
      ((ContinuousLinearMap.compL ℝ Minkowski4 ℝ ℂ Complex.ofRealCLM).continuous.comp
        (minkInnerBL.continuous.comp (contDiff_toCart k).continuous))
  rw [ContinuousLinearMap.intervalIntegral_apply hI]
  refine intervalIntegral.integral_congr fun ϑ _ ↦ ?_
  rw [show (fun y ↦ cylKer k g y ϑ) =
      fun y ↦ (Complex.exp (Complex.I * (k.l : ℂ) * (ϑ : ℂ)) * g ϑ) * planeWave (k.toCart ϑ) y
      from rfl, fderiv_const_mul ((hasFDerivAt_planeWave (k.toCart ϑ) x).differentiableAt)]
  change _ * derivMink μ (planeWave (k.toCart ϑ)) x = _
  rw [derivMink_planeWave_toCart]; simp only [cylKer]; ring

private lemma derivMink_cylHarmonic_eq_integral (μ : Fin 4) (k : CylMomentum) (x : Minkowski4) :
    derivMink μ (cylHarmonic k) x = (2 * Real.pi : ℂ)⁻¹ * Complex.I ^ (-k.l) *
      ∫ ϑ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k.l : ℂ) * (ϑ : ℂ)) *
        derivMink μ (planeWave (k.toCart ϑ)) x := by
  rw [← cylIntegral_one k, derivMink_cylIntegral μ k contDiff_const x, cylIntegral]
  congr 1; exact intervalIntegral.integral_congr fun ϑ _ ↦ by
    simp only [cylKer]; rw [derivMink_planeWave_toCart]; ring

/-- Longitudinal momentum eigenvalue `∂_z c_k = i k_z c_k` everywhere on `Minkowski4`. -/
@[simp] theorem derivZ_cylHarmonic (k : CylMomentum) (x : Minkowski4) :
    derivZ (cylHarmonic k) x = Complex.I * (k.kz : ℂ) * cylHarmonic k x := by
  rw [derivZ_def, derivMink_cylHarmonic_eq_integral 3 k x]
  simp_rw [← derivZ_def, derivZ_planeWave, CylMomentum.toCart_apply_three,
    show ∀ ϑ : ℝ, Complex.exp (Complex.I * (k.l : ℂ) * (ϑ : ℂ)) *
        (Complex.I * (k.kz : ℂ) * planeWave (k.toCart ϑ) x) =
      (Complex.I * (k.kz : ℂ)) * (Complex.exp (Complex.I * (k.l : ℂ) * (ϑ : ℂ)) *
        planeWave (k.toCart ϑ) x) from fun _ ↦ by ring,
    intervalIntegral.integral_const_mul, cylHarmonic_eq_integral_planeWave k x]; ring

/-- Angular momentum eigenvalue `∂_φ c_k = i l c_k` everywhere on `Minkowski4`. -/
@[simp] theorem derivPhi_cylHarmonic (k : CylMomentum) (x : Minkowski4) :
    derivPhi (cylHarmonic k) x = Complex.I * (k.l : ℂ) * cylHarmonic k x := by
  let u : ℝ → ℂ := fun ϑ ↦ Complex.exp (Complex.I * (k.l : ℂ) * (ϑ : ℂ))
  let v : ℝ → ℂ := fun ϑ ↦ planeWave (k.toCart ϑ) x
  have hint : ∀ μ : Fin 4, IntervalIntegrable
      (fun ϑ : ℝ ↦ u ϑ * derivMink μ (planeWave (k.toCart ϑ)) x) volume (-Real.pi) Real.pi :=
    fun μ ↦ Continuous.intervalIntegrable (by
      simp_rw [derivMink_planeWave_toCart]
      exact ((contDiff_cylKer k (contDiff_planeWaveDerivFactor μ k)).continuous.comp
        ((continuous_const : Continuous fun _ : ℝ ↦ x).prodMk continuous_id)).congr
        fun ϑ ↦ by dsimp [u, cylKer]; ring) _ _
  rw [derivPhi_def, derivMink_cylHarmonic_eq_integral 2 k x,
    derivMink_cylHarmonic_eq_integral 1 k x,
    mul_left_comm (x 1 : ℂ) ((2 * Real.pi : ℂ)⁻¹ * Complex.I ^ (-k.l)),
    mul_left_comm (x 2 : ℂ) ((2 * Real.pi : ℂ)⁻¹ * Complex.I ^ (-k.l)), ← mul_sub,
    ← intervalIntegral.integral_const_mul (x 1 : ℂ),
    ← intervalIntegral.integral_const_mul (x 2 : ℂ),
    ← intervalIntegral.integral_sub ((hint 2).const_mul _) ((hint 1).const_mul _)]
  simp_rw [show ∀ ϑ : ℝ, (x 1 : ℂ) * (u ϑ * derivMink 2 (planeWave (k.toCart ϑ)) x) -
      (x 2 : ℂ) * (u ϑ * derivMink 1 (planeWave (k.toCart ϑ)) x) =
      u ϑ * derivPhi (planeWave (k.toCart ϑ)) x from fun ϑ ↦ by rw [derivPhi_def]; ring]
  have hu : ∀ ϑ ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt u (Complex.I * (k.l : ℂ) * u ϑ) ϑ :=
    fun ϑ _ ↦ by
      simpa [u, mul_comm] using ((hasDerivAt_id ϑ).ofReal_comp.const_mul (Complex.I * k.l)).cexp
  have hv : ∀ ϑ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt v (-derivPhi (planeWave (k.toCart ϑ)) x) ϑ := fun ϑ _ ↦ by
    have hinner : HasDerivAt (fun t : ℝ ↦ -Complex.I * (minkInner (k.toCart t) x : ℂ))
        (Complex.I * ((k.α * Real.cos ϑ * x 2 - k.α * Real.sin ϑ * x 1 : ℝ) : ℂ)) ϑ := by
      rw [show (fun t : ℝ ↦ -Complex.I * (minkInner (k.toCart t) x : ℂ)) = fun t ↦
          -Complex.I * (k.E * x 0 - k.kz * x 3 : ℂ) + Complex.I * (k.α * x 1 : ℂ) *
            (Real.cos t : ℂ) + Complex.I * (k.α * x 2 : ℂ) * (Real.sin t : ℂ) by
        ext t; simp only [minkInner_def, CylMomentum.toCart_apply_zero,
          CylMomentum.toCart_apply_one, CylMomentum.toCart_apply_two,
          CylMomentum.toCart_apply_three, Complex.ofReal_sub, Complex.ofReal_mul]; ring]
      convert ((hasDerivAt_const ϑ (-Complex.I * (k.E * x 0 - k.kz * x 3 : ℂ))).add
        ((Real.hasDerivAt_cos ϑ).ofReal_comp.const_mul (Complex.I * (k.α * x 1 : ℂ)))).add
        ((Real.hasDerivAt_sin ϑ).ofReal_comp.const_mul (Complex.I * (k.α * x 2 : ℂ))) using 1
      push_cast; ring
    dsimp only [v]; simp_rw [planeWave_def]; convert hinner.cexp using 1
    rw [derivPhi_planeWave, CylMomentum.toCart_apply_one, CylMomentum.toCart_apply_two,
      planeWave_def]; push_cast; ring
  have hc_uv : Continuous fun ϑ : ℝ ↦ -derivPhi (planeWave (k.toCart ϑ)) x := by
    simp_rw [derivPhi_planeWave, CylMomentum.toCart_apply_one, CylMomentum.toCart_apply_two]
    exact ((by fun_prop : Continuous fun ϑ : ℝ ↦ -(Complex.I *
      ((x 1 * (k.α * Real.sin ϑ) - x 2 * (k.α * Real.cos ϑ) : ℝ) : ℂ))).mul
      ((contDiff_planeWave_toCart k).continuous.comp
        ((continuous_const : Continuous fun _ : ℝ ↦ x).prodMk continuous_id))).congr
      fun ϑ ↦ by dsimp; push_cast; ring
  have huv := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((by fun_prop : Continuous fun ϑ : ℝ ↦ Complex.I * (k.l : ℂ) * u ϑ).intervalIntegrable _ _)
    (hc_uv.intervalIntegrable _ _)
  have hper_u : u Real.pi = u (-Real.pi) := by
    simp only [u]; rw [show Complex.I * (k.l : ℂ) * (Real.pi : ℂ) = Complex.I * (k.l : ℂ) *
        ((-Real.pi : ℝ) : ℂ) + (k.l : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hper_v : v Real.pi = v (-Real.pi) := by
    simp only [v, CylMomentum.toCart_def, Real.cos_neg, Real.sin_pi, Real.sin_neg, neg_zero]
  rw [hper_u, hper_v, sub_self, zero_sub] at huv
  simp_rw [mul_neg, intervalIntegral.integral_neg, mul_assoc, intervalIntegral.integral_const_mul]
    at huv
  rw [show ∫ ϑ in (-Real.pi)..Real.pi, u ϑ * derivPhi (planeWave (k.toCart ϑ)) x =
      Complex.I * (k.l : ℂ) * ∫ ϑ in (-Real.pi)..Real.pi, u ϑ * v ϑ by linear_combination -huv,
    cylHarmonic_eq_integral_planeWave k x]; dsimp only [u, v]; ring

private lemma derivMink_twice_cylHarmonic (μ : Fin 4) (k : CylMomentum) (x : Minkowski4) :
    derivMink μ (derivMink μ (cylHarmonic k)) x =
      cylIntegral k (fun ϑ ↦ planeWaveDerivFactor μ k ϑ ^ 2) x := by
  have h1 : derivMink μ (cylHarmonic k) = cylIntegral k (fun ϑ ↦ 1 * planeWaveDerivFactor μ k ϑ) :=
    funext fun y ↦ by rw [← cylIntegral_one k, derivMink_cylIntegral μ k contDiff_const y]
  rw [h1, derivMink_cylIntegral μ k (contDiff_const.mul (contDiff_planeWaveDerivFactor μ k)) x]
  simp only [cylIntegral, cylKer, one_mul, sq]

/-- Klein--Gordon / d'Alembertian eigenvalue `□ c_k = -k^2 c_k` everywhere on `Minkowski4`. -/
@[simp] theorem boxOp_cylHarmonic (k : CylMomentum) (x : Minkowski4) :
    boxOp (cylHarmonic k) x = -(k.minkSq : ℂ) * cylHarmonic k x := by
  rw [boxOp_eq_sub, derivMink_twice_cylHarmonic 0, derivMink_twice_cylHarmonic 1,
    derivMink_twice_cylHarmonic 2, derivMink_twice_cylHarmonic 3]
  have hint : ∀ μ : Fin 4, IntervalIntegrable
      (fun ϑ : ℝ ↦ cylKer k (fun θ ↦ planeWaveDerivFactor μ k θ ^ 2) x ϑ)
      volume (-Real.pi) Real.pi := fun μ ↦
    ((contDiff_cylKer k ((contDiff_planeWaveDerivFactor μ k).pow 2)).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  simp only [cylIntegral]
  rw [← mul_sub, ← mul_sub, ← mul_sub, ← intervalIntegral.integral_sub (hint 0) (hint 1),
    ← intervalIntegral.integral_sub ((hint 0).sub (hint 1)) (hint 2),
    ← intervalIntegral.integral_sub (((hint 0).sub (hint 1)).sub (hint 2)) (hint 3)]
  have hsq : ∀ ϑ : ℝ, planeWaveDerivFactor 0 k ϑ ^ 2 - planeWaveDerivFactor 1 k ϑ ^ 2 -
      planeWaveDerivFactor 2 k ϑ ^ 2 - planeWaveDerivFactor 3 k ϑ ^ 2 = -(k.minkSq : ℂ) := by
    intro ϑ; simp only [planeWaveDerivFactor, CylMomentum.minkSq_def, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_mul]
    have htrig : (Real.cos ϑ : ℂ) ^ 2 + (Real.sin ϑ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq ϑ
    linear_combination ((k.E : ℂ) ^ 2 - (k.α : ℂ) ^ 2 * ((Real.cos ϑ : ℂ) ^ 2 +
      (Real.sin ϑ : ℂ) ^ 2) - (k.kz : ℂ) ^ 2) * Complex.I_sq + (k.α : ℂ) ^ 2 * htrig
  rw [show (∫ ϑ in (-Real.pi)..Real.pi,
      ((cylKer k (fun θ ↦ planeWaveDerivFactor 0 k θ ^ 2) x ϑ -
        cylKer k (fun θ ↦ planeWaveDerivFactor 1 k θ ^ 2) x ϑ) -
        cylKer k (fun θ ↦ planeWaveDerivFactor 2 k θ ^ 2) x ϑ) -
        cylKer k (fun θ ↦ planeWaveDerivFactor 3 k θ ^ 2) x ϑ) = -(k.minkSq : ℂ) *
      ∫ ϑ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (k.l : ℂ) * (ϑ : ℂ)) * planeWave (k.toCart ϑ) x by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun ϑ _ ↦ ?_
    simp only [cylKer]; linear_combination (Complex.exp (Complex.I * (k.l : ℂ) * (ϑ : ℂ)) *
      planeWave (k.toCart ϑ) x) * hsq ϑ, cylHarmonic_eq_integral_planeWave k x]; ring

/-- Longitudinal momentum eigenvalue `∂_z c^k = -i k_z c^k` on dual cylindrical harmonics. -/
@[simp] theorem derivZ_cylHarmonicDual (k : CylMomentum) (x : Minkowski4) :
    derivZ (cylHarmonicDual k) x = -Complex.I * (k.kz : ℂ) * cylHarmonicDual k x := by
  rw [show cylHarmonicDual k = fun y ↦ (-1 : ℂ) ^ k.l * cylHarmonic k.negFlip y from
    funext (cylHarmonicDual_def k), derivZ_def,
    derivMink_const_mul ((contDiff_cylHarmonic _).differentiable (by simp) _), ← derivZ_def,
    derivZ_cylHarmonic]
  dsimp only; simp only [CylMomentum.negFlip_kz, Complex.ofReal_neg]; ring

/-- Angular momentum eigenvalue `∂_φ c^k = -i l c^k` on dual cylindrical harmonics. -/
@[simp] theorem derivPhi_cylHarmonicDual (k : CylMomentum) (x : Minkowski4) :
    derivPhi (cylHarmonicDual k) x = -Complex.I * (k.l : ℂ) * cylHarmonicDual k x := by
  rw [show cylHarmonicDual k = fun y ↦ (-1 : ℂ) ^ k.l * cylHarmonic k.negFlip y from
    funext (cylHarmonicDual_def k),
    derivPhi_const_mul ((contDiff_cylHarmonic _).differentiable (by simp) _),
    derivPhi_cylHarmonic]
  dsimp only; simp only [CylMomentum.negFlip_l, Int.cast_neg]; ring

/-- Klein--Gordon / d'Alembertian eigenvalue `□ c^k = -k^2 c^k` on dual cylindrical
harmonics. -/
@[simp] theorem boxOp_cylHarmonicDual (k : CylMomentum) (x : Minkowski4) :
    boxOp (cylHarmonicDual k) x = -(k.minkSq : ℂ) * cylHarmonicDual k x := by
  rw [show cylHarmonicDual k = fun y ↦ (-1 : ℂ) ^ k.l * cylHarmonic k.negFlip y from
    funext (cylHarmonicDual_def k),
    boxOp_const_mul ((contDiff_cylHarmonic _).of_le (by simp)), boxOp_cylHarmonic]
  dsimp only; simp only [CylMomentum.minkSq_negFlip]; ring

end Papers.arxiv_2604_28114

end
