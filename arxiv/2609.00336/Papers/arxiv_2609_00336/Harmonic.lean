module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Goncalo Oliveira, "Critical points of point charge potentials along lines", arXiv:2609.00336,
https://arxiv.org/abs/2609.00336. Original paper copyright (c) 2026 Goncalo Oliveira, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_00336.Homogeneous

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Harmonic Homogeneous Polynomials and Gradient Circle Degrees on the Plane

Classification of two-dimensional harmonic homogeneous polynomials and computation of the
normalized unit-circle gradient mapping degree `1 - k` for both the Weinstein homogeneous model
(via homotopy to `p = 0`) and harmonic homogeneous polynomials.

## Main declarations

* `Papers.arxiv_2609_00336.harmonicBasisPoly`: canonical `ℝ`-linear map `c ↦ Re(c (X₀ + i X₁)^k)`
  into degree-`k` harmonic homogeneous polynomials.
* `Papers.arxiv_2609_00336.circleDegree_weinsteinUnitGrad`: unit-circle gradient mapping degree
  `1 - k` of `weinsteinPoly k p` for `1 ≤ k` and `0 ≤ p` (plus nonzero scalar multiples).
* `Papers.arxiv_2609_00336.exists_complex_mul_pow_re_of_harmonic_isHomogeneous`,
  `Papers.arxiv_2609_00336.mvPolyGrad_ne_zero_of_harmonic_isHomogeneous`,
  `Papers.arxiv_2609_00336.circleDegree_mvPolyUnitGrad_of_harmonic_isHomogeneous`: complex-power
  representation, non-vanishing gradient off the origin, and unit-circle gradient mapping degree
  `1 - k` for nonzero harmonic homogeneous polynomials in two variables.

## Source correspondence

* `line_restriction.tex`:
  - `\label{eq:degree-homogeneous}`: `Papers.arxiv_2609_00336.circleDegree_weinsteinUnitGrad`.
  - Off-axis harmonic Taylor model in the proof of `\label{prop:local-perturbation}`:
    `Papers.arxiv_2609_00336.harmonicBasisPoly`,
    `Papers.arxiv_2609_00336.exists_complex_mul_pow_re_of_harmonic_isHomogeneous`,
    `Papers.arxiv_2609_00336.mvPolyGrad_ne_zero_of_harmonic_isHomogeneous`,
    `Papers.arxiv_2609_00336.circleDegree_mvPolyUnitGrad_of_harmonic_isHomogeneous`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Real
open scoped BigOperators

namespace Papers.arxiv_2609_00336

private lemma fin2_eta (v : Fin 2 → ℝ) : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl

private lemma hasDerivAt_eval_fst (P : MvPolynomial (Fin 2) ℝ) (a b : ℝ) :
    HasDerivAt (fun s ↦ MvPolynomial.eval ![s, b] P)
      (MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 P)) a := by
  simpa using hasDerivAt_eval_mvPoly P (hasDerivAt_id a) (hasDerivAt_const a b)

private lemma hasDerivAt_eval_snd (P : MvPolynomial (Fin 2) ℝ) (a b : ℝ) :
    HasDerivAt (fun s ↦ MvPolynomial.eval ![a, s] P)
      (MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 1 P)) b := by
  simpa using hasDerivAt_eval_mvPoly P (hasDerivAt_const b a) (hasDerivAt_id b)

/-! ### 1. Harmonic homogeneous polynomials in two variables -/

/-- The canonical `ℝ`-linear embedding of `c : ℂ` into degree-`k` harmonic homogeneous
polynomials `MvPolynomial (Fin 2) ℝ`, sending `c` to the polynomial whose evaluation at
`(a, b)` is `Re(c * (a + ib)^k)`. -/
def harmonicBasisPoly (k : ℕ) (c : ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ m ∈ Finset.range (k + 1),
    MvPolynomial.C ((c * Complex.I ^ m).re * (k.choose m : ℝ)) *
      MvPolynomial.X 0 ^ (k - m) * MvPolynomial.X 1 ^ m

/-- Definitional unfolding of `harmonicBasisPoly`. -/
theorem harmonicBasisPoly_def (k : ℕ) (c : ℂ) : harmonicBasisPoly k c =
    ∑ m ∈ Finset.range (k + 1), MvPolynomial.C ((c * Complex.I ^ m).re * (k.choose m : ℝ)) *
      MvPolynomial.X 0 ^ (k - m) * MvPolynomial.X 1 ^ m := rfl

@[simp, grind =] theorem eval_harmonicBasisPoly (k : ℕ) (c : ℂ) (a b : ℝ) :
    MvPolynomial.eval ![a, b] (harmonicBasisPoly k c) =
      (c * ((a : ℂ) + b * Complex.I) ^ k).re := by
  rw [harmonicBasisPoly_def, map_sum, add_comm (a : ℂ) ((b : ℂ) * Complex.I), add_pow,
    Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_pow, show c * (((b : ℂ) ^ m * Complex.I ^ m) * (a : ℂ) ^ (k - m) * (k.choose m : ℂ)) =
      ((a ^ (k - m) * b ^ m * (k.choose m : ℝ) : ℝ) : ℂ) * (c * Complex.I ^ m) by push_cast; ring,
    Complex.re_ofReal_mul]
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

@[simp] theorem harmonicBasisPoly_zero_coeff (k : ℕ) : harmonicBasisPoly k 0 = 0 := by
  simp [harmonicBasisPoly_def]

/-- Additivity of `harmonicBasisPoly k` in the complex coefficient. -/
theorem harmonicBasisPoly_add (k : ℕ) (c₁ c₂ : ℂ) :
    harmonicBasisPoly k (c₁ + c₂) = harmonicBasisPoly k c₁ + harmonicBasisPoly k c₂ := by
  refine MvPolynomial.funext fun v ↦ ?_; rw [fin2_eta v]; simp [add_mul]

/-- `ℝ`-linearity of `harmonicBasisPoly k` in the complex coefficient. -/
theorem harmonicBasisPoly_smul (k : ℕ) (r : ℝ) (c : ℂ) :
    harmonicBasisPoly k (r • c) = r • harmonicBasisPoly k c := by
  refine MvPolynomial.funext fun v ↦ ?_; rw [fin2_eta v]; simp [Algebra.smul_def, mul_assoc]

/-- `harmonicBasisPoly k c` is homogeneous of degree `k`. -/
theorem isHomogeneous_harmonicBasisPoly (k : ℕ) (c : ℂ) :
    (harmonicBasisPoly k c).IsHomogeneous k := by
  rw [harmonicBasisPoly_def]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  have h := (MvPolynomial.isHomogeneous_C_mul_X_pow ((c * Complex.I ^ m).re * (k.choose m : ℝ))
    (0 : Fin 2) (k - m)).mul (MvPolynomial.isHomogeneous_X_pow (R := ℝ) (1 : Fin 2) m)
  rwa [show (k - m) + m = k by omega] at h

/-- `harmonicBasisPoly k 1` coincides with `weinsteinPoly k 0`. -/
theorem harmonicBasisPoly_one_eq_weinsteinPoly (k : ℕ) :
    harmonicBasisPoly k 1 = weinsteinPoly k 0 := by
  refine MvPolynomial.funext fun v ↦ ?_
  rw [fin2_eta v, eval_harmonicBasisPoly, eval_weinsteinPoly_zero, one_mul]

private lemma pderiv_zero_harmonicBasisPoly (k : ℕ) (c : ℂ) :
    MvPolynomial.pderiv 0 (harmonicBasisPoly (k + 1) c) =
      ((k + 1 : ℝ)) • harmonicBasisPoly k c := by
  refine MvPolynomial.funext fun v ↦ ?_; rw [fin2_eta v]; set a := v 0; set b := v 1
  have hc : HasDerivAt (fun z : ℂ ↦ c * (z + (b : ℂ) * Complex.I) ^ (k + 1))
      (c * (((k + 1 : ℕ) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) ^ k)) (a : ℂ) := by
    simpa using (HasDerivAt.pow ((hasDerivAt_id (a : ℂ)).add_const ((b : ℂ) * Complex.I))
      (k + 1)).const_mul c
  have h2 : HasDerivAt (fun s ↦ MvPolynomial.eval ![s, b] (harmonicBasisPoly (k + 1) c))
      ((k + 1 : ℝ) * (c * ((a : ℂ) + (b : ℂ) * Complex.I) ^ k).re) a := by
    refine (hc.real_of_complex.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
      eval_harmonicBasisPoly (k + 1) c s b)).congr_deriv ?_
    rw [show c * (((k + 1 : ℕ) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) ^ k) =
        (((k + 1 : ℝ) : ℂ) * (c * ((a : ℂ) + (b : ℂ) * Complex.I) ^ k)) by push_cast; ring,
      Complex.re_ofReal_mul]
  have hu := (hasDerivAt_eval_fst (harmonicBasisPoly (k + 1) c) a b).unique h2
  simpa [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, eval_harmonicBasisPoly] using hu

private lemma pderiv_one_harmonicBasisPoly (k : ℕ) (c : ℂ) :
    MvPolynomial.pderiv 1 (harmonicBasisPoly (k + 1) c) =
      ((k + 1 : ℝ)) • harmonicBasisPoly k (c * Complex.I) := by
  refine MvPolynomial.funext fun v ↦ ?_; rw [fin2_eta v]; set a := v 0; set b := v 1
  have hc : HasDerivAt (fun z : ℂ ↦ c * ((a : ℂ) + z * Complex.I) ^ (k + 1))
      (c * (((k + 1 : ℕ) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) ^ k * Complex.I)) (b : ℂ) := by
    simpa using (HasDerivAt.pow (((hasDerivAt_id (b : ℂ)).mul_const Complex.I).const_add (a : ℂ))
      (k + 1)).const_mul c
  have h2 : HasDerivAt (fun s ↦ MvPolynomial.eval ![a, s] (harmonicBasisPoly (k + 1) c))
      ((k + 1 : ℝ) * ((c * Complex.I) * ((a : ℂ) + (b : ℂ) * Complex.I) ^ k).re) b := by
    refine (hc.real_of_complex.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
      eval_harmonicBasisPoly (k + 1) c a s)).congr_deriv ?_
    rw [show c * (((k + 1 : ℕ) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) ^ k * Complex.I) =
        (((k + 1 : ℝ) : ℂ) * ((c * Complex.I) * ((a : ℂ) + (b : ℂ) * Complex.I) ^ k)) by
          push_cast; ring, Complex.re_ofReal_mul]
  have hu := (hasDerivAt_eval_snd (harmonicBasisPoly (k + 1) c) a b).unique h2
  simpa [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, eval_harmonicBasisPoly] using hu

/-- Every `harmonicBasisPoly k c` is harmonic (`∂₀² P + ∂₁² P = 0`). -/
theorem harmonic_harmonicBasisPoly (k : ℕ) (c : ℂ) :
    MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (harmonicBasisPoly k c)) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (harmonicBasisPoly k c)) = 0 := by
  rcases k with _ | _ | k
  · simp [harmonicBasisPoly_def]
  · simp [harmonicBasisPoly_def, Finset.sum_range_succ]
  · simp only [pderiv_zero_harmonicBasisPoly, pderiv_one_harmonicBasisPoly, Derivation.map_smul]
    rw [show c * Complex.I * Complex.I = (-1 : ℝ) • c by
      rw [mul_assoc, Complex.I_mul_I, Complex.real_smul]; simp,
      harmonicBasisPoly_smul, smul_smul, smul_smul]; simp

/-- Explicit complex formula for `mvPolyGrad (harmonicBasisPoly k c)`. -/
theorem mvPolyGrad_harmonicBasisPoly {k : ℕ} (hk : 1 ≤ k) (c : ℂ) (z : EuclideanSpace ℝ (Fin 2)) :
    mvPolyGrad (harmonicBasisPoly k c) z =
      (k : ℂ) * starRingEnd ℂ (c * ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) ^ (k - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hre : (mvPolyGrad (harmonicBasisPoly (n + 1) c) z).re =
      (n + 1 : ℝ) * (c * ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) ^ n).re := by
    rw [mvPolyGrad_re, pderiv_zero_harmonicBasisPoly, Algebra.smul_def,
      ← MvPolynomial.C_eq_algebraMap, map_mul, MvPolynomial.eval_C, eval_harmonicBasisPoly]
  have him : (mvPolyGrad (harmonicBasisPoly (n + 1) c) z).im =
      -((n + 1 : ℝ) * (c * ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) ^ n).im) := by
    rw [mvPolyGrad_im, pderiv_one_harmonicBasisPoly, Algebra.smul_def,
      ← MvPolynomial.C_eq_algebraMap, map_mul, MvPolynomial.eval_C, eval_harmonicBasisPoly,
      show c * Complex.I * ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) ^ n =
        (c * ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) ^ n) * Complex.I by ring,
      Complex.mul_I_re]; ring
  apply Complex.ext
  · rw [hre]; have hm := Complex.re_ofReal_mul (n + 1 : ℝ)
      (starRingEnd ℂ (c * ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) ^ n))
    rw [Complex.conj_re] at hm; push_cast at hm ⊢; exact hm.symm
  · rw [him]; have hm := Complex.im_ofReal_mul (n + 1 : ℝ)
      (starRingEnd ℂ (c * ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) ^ n))
    rw [Complex.conj_im, mul_neg] at hm; push_cast at hm ⊢; exact hm.symm

private lemma mvPolyGrad_harmonicBasisPoly_circle {k : ℕ} (hk : 1 ≤ k) (c : ℂ) (w : Circle) :
    mvPolyGrad (harmonicBasisPoly k c) !₂[(w : ℂ).re, (w : ℂ).im] =
      (k : ℂ) * starRingEnd ℂ c * (w : ℂ) ^ (1 - (k : ℤ)) := by
  rw [mvPolyGrad_harmonicBasisPoly hk c !₂[(w : ℂ).re, (w : ℂ).im]]
  have hw : ((!₂[(w : ℂ).re, (w : ℂ).im] 0 : ℂ) +
      (!₂[(w : ℂ).re, (w : ℂ).im] 1 : ℂ) * Complex.I) = (w : ℂ) := Complex.re_add_im (w : ℂ)
  rw [hw, map_mul, map_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
    ← zpow_natCast ((w : ℂ)⁻¹), inv_zpow, ← zpow_neg, mul_assoc,
    show (-((k - 1 : ℕ) : ℤ)) = 1 - (k : ℤ) by omega]

/-! ### 2. Unit-circle gradient degree for Weinstein and harmonic homogeneous polynomials -/

/-- At `p = 0`, `weinsteinUnitGrad` equals the power map `w ↦ w ^ (1 - k)` on `Circle`. -/
theorem weinsteinUnitGrad_zero_eq_zpow (k : ℕ) (hk : 1 ≤ k) :
    weinsteinUnitGrad k hk 0 le_rfl = Circle.zpowContinuousMap (1 - (k : ℤ)) := by
  ext w; rw [coe_weinsteinUnitGrad_apply, ← harmonicBasisPoly_one_eq_weinsteinPoly,
    Circle.zpowContinuousMap_apply, Circle.coe_zpow]
  have hgrad := mvPolyGrad_harmonicBasisPoly_circle hk 1 w; simp only [map_one, mul_one] at hgrad
  have hnorm : ‖mvPolyGrad (harmonicBasisPoly k 1) !₂[(w : ℂ).re, (w : ℂ).im]‖ = (k : ℝ) := by
    rw [hgrad, norm_mul, Complex.norm_natCast, norm_zpow, Circle.norm_coe, one_zpow, mul_one]
  rw [hnorm, hgrad]; push_cast; field_simp [(Nat.cast_ne_zero.2 (by omega) : (k : ℂ) ≠ 0)]

/-- For `1 ≤ k` and `0 ≤ p`, the normalized gradient map
`weinsteinUnitGrad k hk p hp : C(Circle, Circle)` has mapping degree `1 - k`. -/
theorem circleDegree_weinsteinUnitGrad (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : 0 ≤ p) :
    (weinsteinUnitGrad k hk p hp).circleDegree = 1 - (k : ℤ) := by
  rw [← ContinuousMap.circleDegree_eq_of_homotopic (homotopic_weinsteinUnitGrad_zero k hk p hp),
    weinsteinUnitGrad_zero_eq_zpow k hk, ContinuousMap.circleDegree_zpowContinuousMap]

/-- Nonzero scalar multiples of `weinsteinPoly k p` (`1 ≤ k`, `0 ≤ p`) have normalized unit-circle
gradient degree `1 - k`. -/
theorem circleDegree_mvPolyUnitGrad_smul_weinsteinPoly {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 ≤ p)
    {c : ℝ} (hc : c ≠ 0)
    (hcP : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → mvPolyGrad (c • weinsteinPoly k p) z ≠ 0) :
    (mvPolyUnitGrad (c • weinsteinPoly k p) hcP).circleDegree = 1 - (k : ℤ) := by
  rw [circleDegree_mvPolyUnitGrad_smul hc (mvPolyGrad_weinsteinPoly_ne_zero k hk p hp) hcP]
  exact circleDegree_weinsteinUnitGrad k hk p hp

/-- Any nonzero element of `weinsteinHomogSubmodule k p` (`1 ≤ k`, `0 ≤ p`) has normalized
unit-circle gradient degree `1 - k`. -/
theorem circleDegree_mvPolyUnitGrad_of_mem_weinsteinHomogSubmodule {k : ℕ} (hk : 1 ≤ k)
    {p : ℝ} (hp : 0 ≤ p) {P : MvPolynomial (Fin 2) ℝ} (hP : P ∈ weinsteinHomogSubmodule k p)
    (hP0 : P ≠ 0) (hgrad : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → mvPolyGrad P z ≠ 0) :
    (mvPolyUnitGrad P hgrad).circleDegree = 1 - (k : ℤ) := by
  have hPeq := eq_eval_smul_weinsteinPoly_of_mem hp hP
  have hc : MvPolynomial.eval ![1, 0] P ≠ 0 := fun h0 ↦ hP0 (by rw [hPeq, h0, zero_smul])
  rw [show mvPolyUnitGrad P hgrad = mvPolyUnitGrad (MvPolynomial.eval ![1, 0] P • weinsteinPoly k p)
      (fun z hz ↦ by simpa [← hPeq] using hgrad z hz) by ext w; simp [← hPeq]]
  exact circleDegree_mvPolyUnitGrad_smul_weinsteinPoly hk hp hc _

/-- Polynomial harmonicity `∂₀² P + ∂₁² P = 0` is equivalent to pointwise vanishing of the
Laplacian on `ℝ × ℝ`. -/
theorem laplacian_eq_zero_iff_eval (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
        MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P) = 0 ↔
      ∀ a b : ℝ, MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
          MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) = 0 := by
  rw [MvPolynomial.funext_iff]
  exact ⟨fun h a b ↦ by simpa using h ![a, b], fun h v ↦ by rw [fin2_eta v, map_zero]; exact h _ _⟩

private lemma aeval_neg_X1_pderiv0 (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv (0 : Fin 2)
        (MvPolynomial.aeval (σ := Fin 2) ![MvPolynomial.X 0, -MvPolynomial.X 1] P) =
      MvPolynomial.aeval ![MvPolynomial.X (R := ℝ) 0, -MvPolynomial.X 1]
        (MvPolynomial.pderiv 0 P) := by
  refine MvPolynomial.funext (σ := Fin 2) fun v ↦ ?_; rw [fin2_eta v]
  rw [eval_aeval_neg_X1, (hasDerivAt_eval_fst _ (v 0) (v 1)).unique
    ((hasDerivAt_eval_fst P (v 0) (-v 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ eval_aeval_neg_X1 s (v 1) P))]

private lemma aeval_neg_X1_pderiv1 (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv (1 : Fin 2)
        (MvPolynomial.aeval (σ := Fin 2) ![MvPolynomial.X 0, -MvPolynomial.X 1] P) =
      -MvPolynomial.aeval ![MvPolynomial.X (R := ℝ) 0, -MvPolynomial.X 1]
        (MvPolynomial.pderiv 1 P) := by
  refine MvPolynomial.funext (σ := Fin 2) fun v ↦ ?_; rw [fin2_eta v]
  have h1 := hasDerivAt_eval_snd
    (MvPolynomial.aeval ![MvPolynomial.X (R := ℝ) 0, -MvPolynomial.X 1] P) (v 0) (v 1)
  have h2 := ((hasDerivAt_eval_snd P (v 0) (-v 1)).comp (v 1)
    (hasDerivAt_id (v 1)).neg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ eval_aeval_neg_X1 (v 0) s P)
  have hu := h1.unique h2; simp only [mul_neg] at hu
  rw [map_neg, eval_aeval_neg_X1, hu, mul_one]

private lemma aeval_neg_X1_involutive (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.aeval ![MvPolynomial.X (R := ℝ) 0, -MvPolynomial.X 1]
        (MvPolynomial.aeval ![MvPolynomial.X (R := ℝ) 0, -MvPolynomial.X 1] P) = P := by
  refine MvPolynomial.funext (σ := Fin 2) fun v ↦ ?_
  rw [fin2_eta v, eval_aeval_neg_X1, eval_aeval_neg_X1, neg_neg]

private lemma eq_zero_of_pderiv1_eq_zero_of_odd {Q : MvPolynomial (Fin 2) ℝ}
    (hp1 : MvPolynomial.pderiv 1 Q = 0)
    (hodd : MvPolynomial.aeval ![MvPolynomial.X (R := ℝ) 0, -MvPolynomial.X 1] Q = -Q) :
    Q = 0 := by
  ext d; simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hd1 : d 1 = 0
  · have hc := congrArg (fun R : MvPolynomial (Fin 2) ℝ ↦ R.coeff d) hodd
    rw [coeff_aeval_neg_X1, hd1, pow_zero, one_mul] at hc
    change Q.coeff d = -Q.coeff d at hc; linarith
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd1
    let d' : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 m
    have hd'_add : d' + Finsupp.single 1 1 = d := by ext i; fin_cases i <;> simp [d', hm]
    have hc := congrArg (fun R : MvPolynomial (Fin 2) ℝ ↦ R.coeff d') hp1
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      MvPolynomial.coeff_pderiv, hd'_add] at hc
    exact (mul_eq_zero.1 hc).resolve_right (by positivity : ((d' 1 : ℝ) + 1) ≠ 0)

/-- Every harmonic homogeneous polynomial of degree `k ≥ 1` in two variables is
`harmonicBasisPoly k c` for some `c : ℂ`. -/
theorem exists_harmonicBasisPoly_eq_of_harmonic_isHomogeneous {k : ℕ} (hk : 1 ≤ k)
    {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.IsHomogeneous k)
    (hharm : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P) = 0) :
    ∃ c : ℂ, P = harmonicBasisPoly k c := by
  let flip : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1]
  let Peven := (1 / 2 : ℝ) • (P + flip P); let Podd := (1 / 2 : ℝ) • (P - flip P)
  have hPsplit : P = Peven + Podd := by
    simp only [Peven, Podd, ← smul_add]
    rw [show P + flip P + (P - flip P) = (2 : ℝ) • P by rw [two_smul]; abel, smul_smul]; norm_num
  have hflip_deg : (flip P).IsHomogeneous k := by
    simpa using hdeg.aeval (n := 1) _ fun i ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact MvPolynomial.isHomogeneous_X ℝ 0
      · exact (MvPolynomial.isHomogeneous_X ℝ 1).neg
  have hflip_harm : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (flip P)) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (flip P)) = 0 := by
    simp only [flip, aeval_neg_X1_pderiv0, aeval_neg_X1_pderiv1, map_neg, neg_neg, ← map_add,
      hharm, map_zero]
  have hPeven_mem : Peven ∈ weinsteinHomogSubmodule k 0 := by
    refine mem_weinsteinHomogSubmodule_iff_pde.2
      ⟨(MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k).smul_mem _ (hdeg.add hflip_deg),
        (aeval_neg_X1_eq_self_iff_eval Peven).1 (by
          simp only [Peven, map_smul, map_add]
          change (1 / 2 : ℝ) • (flip P + flip (flip P)) = (1 / 2 : ℝ) • (P + flip P)
          rw [aeval_neg_X1_involutive, add_comm]), ?_⟩
    simp only [MvPolynomial.C_0, zero_mul, add_zero, Peven, Derivation.map_smul, map_add,
      ← smul_add]
    rw [show MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
        MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (flip P)) +
        (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P) +
          MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (flip P))) = 0 by
      linear_combination hharm + hflip_harm, smul_zero, mul_zero]
  let α := MvPolynomial.eval ![1, 0] Peven
  have hPeven_eq : Peven = α • harmonicBasisPoly k 1 := by
    rw [harmonicBasisPoly_one_eq_weinsteinPoly]
    exact eq_eval_smul_weinsteinPoly_of_mem le_rfl hPeven_mem
  have hPodd_harm : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 Podd) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 Podd) = 0 := by
    simp only [Podd, Derivation.map_smul, map_sub, ← smul_add]
    rw [show MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) -
        MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (flip P)) +
        (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P) -
          MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (flip P))) = 0 by
      linear_combination hharm - hflip_harm, smul_zero]
  have hPodd_flip : flip Podd = -Podd := by
    simp only [Podd, flip, map_smul, map_sub, aeval_neg_X1_involutive, ← smul_neg]; congr 1; abel
  have hd1_mem : MvPolynomial.pderiv 1 Podd ∈ weinsteinHomogSubmodule (k - 1) 0 := by
    refine mem_weinsteinHomogSubmodule_iff_pde.2 ⟨isHomogeneous_pderiv
        ((MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k).smul_mem _ (hdeg.sub hflip_deg)) 1, ?_, ?_⟩
    · refine (aeval_neg_X1_eq_self_iff_eval _).1 ?_
      have heq := aeval_neg_X1_pderiv1 Podd
      change MvPolynomial.pderiv 1 (flip Podd) = -flip (MvPolynomial.pderiv 1 Podd) at heq
      rw [hPodd_flip, map_neg] at heq; exact neg_inj.1 heq.symm
    · simp only [MvPolynomial.C_0, zero_mul, add_zero]
      rw [MvPolynomial.pderiv_comm 0 1 Podd,
        MvPolynomial.pderiv_comm 0 1 (MvPolynomial.pderiv 0 Podd), ← map_add, hPodd_harm,
        map_zero, mul_zero]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp only [Nat.add_sub_cancel] at hd1_mem
  let β := MvPolynomial.eval ![1, 0] (MvPolynomial.pderiv 1 Podd)
  have hd1_eq : MvPolynomial.pderiv 1 Podd = β • harmonicBasisPoly n 1 := by
    rw [harmonicBasisPoly_one_eq_weinsteinPoly]
    exact eq_eval_smul_weinsteinPoly_of_mem le_rfl hd1_mem
  let Q := Podd - (β / (n + 1 : ℝ)) • harmonicBasisPoly (n + 1) (-Complex.I)
  have hQ_deriv : MvPolynomial.pderiv 1 Q = 0 := by
    simp only [Q, map_sub, Derivation.map_smul, pderiv_one_harmonicBasisPoly,
      show -Complex.I * Complex.I = 1 by simp, hd1_eq, smul_smul]
    rw [div_mul_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0), sub_self]
  have hQ_odd : flip Q = -Q := by
    have hhi_odd : flip (harmonicBasisPoly (n + 1) (-Complex.I)) =
        -harmonicBasisPoly (n + 1) (-Complex.I) := by
      refine MvPolynomial.funext (σ := Fin 2) fun v ↦ ?_; rw [fin2_eta v]
      simp only [flip, eval_aeval_neg_X1, map_neg, eval_harmonicBasisPoly]
      have hz : ((v 0 : ℂ) + (-v 1 : ℝ) * Complex.I) =
          starRingEnd ℂ ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) := by apply Complex.ext <;> simp
      rw [hz, ← map_pow, show (-Complex.I) * starRingEnd ℂ
          (((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) ^ (n + 1)) =
          starRingEnd ℂ (Complex.I * ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) ^ (n + 1)) by simp,
        Complex.conj_re]; simp [Complex.mul_re]
    simp only [Q, map_sub, map_smul, hPodd_flip, hhi_odd, smul_neg, neg_sub]; abel
  have hPodd_eq : Podd = (β / (n + 1 : ℝ)) • harmonicBasisPoly (n + 1) (-Complex.I) :=
    sub_eq_zero.1 (eq_zero_of_pderiv1_eq_zero_of_odd hQ_deriv hQ_odd)
  refine ⟨(α : ℂ) + ((β / (n + 1 : ℝ) : ℝ) : ℂ) * (-Complex.I), ?_⟩
  rw [hPsplit, hPeven_eq, hPodd_eq, ← harmonicBasisPoly_smul, ← harmonicBasisPoly_smul,
    ← harmonicBasisPoly_add]
  simp [Complex.real_smul]

/-- **Harmonic homogeneous representation in 2D.** Every nonzero harmonic homogeneous polynomial
`P` of degree `k ≥ 1` in two variables satisfies `P(a, b) = \mathrm{Re}(c (a + ib)^k)` for some
nonzero `c : ℂ`. -/
theorem exists_complex_mul_pow_re_of_harmonic_isHomogeneous {k : ℕ} (hk : 1 ≤ k)
    {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.IsHomogeneous k) (hP0 : P ≠ 0)
    (hharm : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P) = 0) :
    ∃ c : ℂ, c ≠ 0 ∧
      ∀ a b : ℝ, MvPolynomial.eval ![a, b] P = (c * ((a : ℂ) + b * Complex.I) ^ k).re := by
  obtain ⟨c, rfl⟩ := exists_harmonicBasisPoly_eq_of_harmonic_isHomogeneous hk hdeg hharm
  exact ⟨c, fun h0 ↦ hP0 (by rw [h0, harmonicBasisPoly_zero_coeff]),
    fun a b ↦ eval_harmonicBasisPoly k c a b⟩

/-- Every nonzero harmonic homogeneous polynomial of degree `k ≥ 1` in two variables has
nonvanishing gradient everywhere off the origin. -/
theorem mvPolyGrad_ne_zero_of_harmonic_isHomogeneous {k : ℕ} (hk : 1 ≤ k)
    {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.IsHomogeneous k) (hP0 : P ≠ 0)
    (hharm : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P) = 0)
    (z : EuclideanSpace ℝ (Fin 2)) (hz : z ≠ 0) : mvPolyGrad P z ≠ 0 := by
  obtain ⟨c, rfl⟩ := exists_harmonicBasisPoly_eq_of_harmonic_isHomogeneous hk hdeg hharm
  have hc0 : c ≠ 0 := fun h0 ↦ hP0 (by rw [h0, harmonicBasisPoly_zero_coeff])
  rw [mvPolyGrad_harmonicBasisPoly hk c z]
  have hzC : (z 0 : ℂ) + (z 1 : ℂ) * Complex.I ≠ 0 := fun h0 ↦ hz <| by
    have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
    simp at hre him; ext i; fin_cases i <;> simp [hre, him]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega))
    (star_ne_zero.2 (mul_ne_zero hc0 (pow_ne_zero _ hzC)))

/-- Every nonzero harmonic homogeneous polynomial of degree `k ≥ 1` in two variables has
normalized unit-circle gradient mapping degree `1 - k`. -/
theorem circleDegree_mvPolyUnitGrad_of_harmonic_isHomogeneous {k : ℕ} (hk : 1 ≤ k)
    {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.IsHomogeneous k) (hP0 : P ≠ 0)
    (hharm : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P) = 0)
    (hgrad : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → mvPolyGrad P z ≠ 0) :
    (mvPolyUnitGrad P hgrad).circleDegree = 1 - (k : ℤ) := by
  obtain ⟨c, rfl⟩ := exists_harmonicBasisPoly_eq_of_harmonic_isHomogeneous hk hdeg hharm
  have hc0 : c ≠ 0 := fun h0 ↦ hP0 (by rw [h0, harmonicBasisPoly_zero_coeff])
  have hstar : starRingEnd ℂ c ≠ 0 := by simp [hc0]
  let u₀ : Circle := ⟨starRingEnd ℂ c / ‖starRingEnd ℂ c‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 hstar)])⟩
  have heq : mvPolyUnitGrad (harmonicBasisPoly k c) hgrad =
      ContinuousMap.const Circle u₀ * Circle.zpowContinuousMap (1 - (k : ℤ)) := by
    ext w; rw [coe_mvPolyUnitGrad_apply, ContinuousMap.mul_apply, ContinuousMap.const_apply,
      Circle.zpowContinuousMap_apply, Circle.coe_mul, Circle.coe_zpow]
    have hgrad_w := mvPolyGrad_harmonicBasisPoly_circle hk c w
    have hnorm_w : ‖mvPolyGrad (harmonicBasisPoly k c) !₂[(w : ℂ).re, (w : ℂ).im]‖ =
        (k : ℝ) * ‖starRingEnd ℂ c‖ := by
      rw [hgrad_w, norm_mul, norm_mul, Complex.norm_natCast, norm_zpow, Circle.norm_coe,
        one_zpow, mul_one]
    rw [hnorm_w, hgrad_w]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hc_norm : (‖starRingEnd ℂ c‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hstar)
    push_cast; dsimp only [u₀]; field_simp [hk0, hc_norm]
  rw [heq, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_const,
    ContinuousMap.circleDegree_zpowContinuousMap, zero_add]

end Papers.arxiv_2609_00336

end
