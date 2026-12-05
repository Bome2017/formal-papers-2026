module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Bašić, Lejla Smajlović, and
   Zenan Šabanac, "Discrete space-time wave kernels on regular trees", arXiv:2606.27083 (v1),
   https://arxiv.org/abs/2606.27083. Original paper copyright (c) 2026 Amar Bašić, Lejla
   Smajlović, and Zenan Šabanac, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section
   5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_27083/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.DiscreteBessel.Integral
public import Papers.arxiv_2606_27083.Defs

/-!
# Boundary-Case Wave Kernels and Discrete Bessel Connection Identities

In the boundary regime $a = b(q + 1 - 2\sqrt{q})$ with $b > 0$, the generalized Laplacian
$\Delta_{q+1}^{a,b} = b\Delta_{q+1} - b(q + 1 - 2\sqrt{q})I$ on a $(q + 1)$-regular tree attains
unit normalized coupling $c_{a,b} = 1$ and spectral bottom $0$. This module formalizes the
discrete $J$-Bessel representations of the radial wave kernels $W_{q+1}^{a,b}$ and
$V_{q+1}^{a,b}$, the trigonometric Fourier-moment and combinatorial double-sum reductions in
the boundary regime, the one-dimensional specialization on $T_2 \cong \mathbb{Z}$, and the finite
convolution-type connection identity between discrete $J$-Bessel and $I$-Bessel functions from
Amar Bašić, Lejla Smajlović, and Zenan Šabanac, *"Discrete space-time wave kernels on regular
trees"* (`arXiv:2606.27083v1`), proved under standard Lean axioms.

## Main declarations

* `boundaryParamJ`, `boundaryParamJ_def`, `boundaryParamJ_nonneg`, `boundaryParamJ_pos`,
  `boundaryParamJ_sq`, `boundaryParamJ_div_two_sq`, `boundaryParamJ_one_sq`: the boundary
  $J$-Bessel scaling parameter $c_J(b) = 2(q b^2)^{1/4}$ and its positivity and quadratic
  identities.
* `boundaryWaveKernelWJ`, `boundaryWaveKernelWJ_def`, `boundaryWaveKernelVJ`,
  `boundaryWaveKernelVJ_def`, `boundaryWaveKernelVJ_eq_sum_range`,
  `boundaryWaveKernelWJ_eq_zero_of_lt`, `boundaryWaveKernelVJ_eq_zero_of_lt`: discrete $J$-Bessel
  boundary wave kernels, time-summation bridge, initial values, and light-cone vanishing.
* `sin_half_even_pow_fourier_integral`, `cos_even_pow_quarter_integral`,
  `boundary_sin_fourier_sum`, `discreteBesselI_unit_eq_choose`,
  `treeWaveKernelW_boundary_binomial_sum`, `binomial_single_sum_eq_discreteBesselJ`,
  `binomial_double_sum_eq_sum_discreteBesselJ`: trigonometric Fourier-moment evaluations and
  combinatorial double-sum reductions to discrete $J$-Bessel functions.
* `treeWaveKernelW_boundary_eq`, `treeWaveKernelV_boundary_eq`, `boundaryWaveKernelWJ_one_sq`,
  `discreteBesselJ_eq_sum_discreteBesselI_one`: equivalence of the $I$-Bessel and $J$-Bessel
  boundary wave kernels, one-dimensional $q = 1, b = c^2$ specialization, and the discrete
  $I \leftrightarrow J$ connection formula.

## Source correspondence

Corresponds to `arXiv_Wave_Kernels_on_Trees.tex`
(`arXiv:2606.27083v1`), Section 5:
* Proposition 5.1 (`\label{prop:boundary}`, `\eqref{eq:J-form}`, `\eqref{eq:J-form2}`,
  `\eqref{eq. sin int}`, `\eqref{eq. sin int eval}`, `\eqref{eq. W precomp}`,
  `\eqref{eq. identity for J bess}`): `boundaryParamJ`, `boundaryWaveKernelWJ`,
  `boundaryWaveKernelVJ`, `boundaryWaveKernelVJ_eq_sum_range`,
  `sin_half_even_pow_fourier_integral`, `cos_even_pow_quarter_integral`,
  `boundary_sin_fourier_sum`, `treeWaveKernelW_boundary_binomial_sum`,
  `binomial_single_sum_eq_discreteBesselJ`, `binomial_double_sum_eq_sum_discreteBesselJ`,
  `treeWaveKernelW_boundary_eq`, `treeWaveKernelV_boundary_eq`.
* Remark 5.2 (`\eqref{eq. indentity I1}`): `discreteBesselI_unit_eq_choose`.
* Remark 5.3: `boundaryWaveKernelWJ_one_sq`.
* Corollary 5.4 (`\label{cor: I and J rel}`, `\eqref{discrete_analog}`):
  `discreteBesselJ_eq_sum_discreteBesselI_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_27083

open Finset MeasureTheory

/-! ### 1. Boundary Scaling Parameter and Discrete $J$-Bessel Wave Kernels -/

/-- Scaling parameter $c_J(b) = 2(q b^2)^{1/4}$ for the discrete $J$-Bessel representation of the
boundary wave kernels on a $(q + 1)$-regular tree. -/
noncomputable def boundaryParamJ (q : ℕ) (b : ℝ) : ℝ :=
  2 * ((q : ℝ) * b ^ 2) ^ (1 / 4 : ℝ)
/-- Definitional formula for `boundaryParamJ`. -/
theorem boundaryParamJ_def (q : ℕ) (b : ℝ) :
    boundaryParamJ q b = 2 * ((q : ℝ) * b ^ 2) ^ (1 / 4 : ℝ) := by rfl
/-- Nonnegativity of `boundaryParamJ q b` for all `q : ℕ` and `b : ℝ`. -/
theorem boundaryParamJ_nonneg (q : ℕ) (b : ℝ) : 0 ≤ boundaryParamJ q b := by
  rw [boundaryParamJ_def]; positivity
/-- Strict positivity of `boundaryParamJ q b` when `1 ≤ q` and `0 < b`. -/
theorem boundaryParamJ_pos {q : ℕ} (hq : 1 ≤ q) {b : ℝ} (hb : 0 < b) :
    0 < boundaryParamJ q b := by
  have hprod : 0 < (q : ℝ) * b ^ 2 := mul_pos (Nat.cast_pos.mpr hq) (sq_pos_of_pos hb)
  rw [boundaryParamJ_def]
  exact mul_pos zero_lt_two (Real.rpow_pos_of_pos hprod (1 / 4 : ℝ))
/-- Quadratic identity `(boundaryParamJ q b / 2) ^ 2 = b * √q` for `1 ≤ q` and `0 ≤ b`. -/
theorem boundaryParamJ_div_two_sq {q : ℕ} (hq : 1 ≤ q) {b : ℝ} (hb : 0 ≤ b) :
    (boundaryParamJ q b / 2) ^ 2 = b * Real.sqrt q := by
  have hq0 : (0 : ℝ) ≤ q := (Nat.cast_pos.mpr hq).le
  have hq_part : ((q : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0, Real.sqrt_eq_rpow]; norm_num
  have hb_part : ((b ^ 2) ^ (1 / 4 : ℝ)) ^ 2 = b := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (sq_nonneg b),
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hb]
  rw [boundaryParamJ_def, mul_div_cancel_left₀ _ two_ne_zero,
    Real.mul_rpow hq0 (sq_nonneg b), mul_pow, hq_part, hb_part, mul_comm]
/-- Quadratic identity `(boundaryParamJ q b) ^ 2 = 4 * b * √q` for `1 ≤ q` and `0 ≤ b`. -/
theorem boundaryParamJ_sq {q : ℕ} (hq : 1 ≤ q) {b : ℝ} (hb : 0 ≤ b) :
    (boundaryParamJ q b) ^ 2 = 4 * b * Real.sqrt q := by
  linear_combination 4 * boundaryParamJ_div_two_sq hq hb
/-- Specialization `boundaryParamJ 1 (c ^ 2) = 2 * c` for `0 ≤ c`. -/
theorem boundaryParamJ_one_sq {c : ℝ} (hc : 0 ≤ c) :
    boundaryParamJ 1 (c ^ 2) = 2 * c := by
  have hsq : (boundaryParamJ 1 (c ^ 2) / 2) ^ 2 = c ^ 2 := by
    simpa using boundaryParamJ_div_two_sq le_rfl (sq_nonneg c)
  have hnn : 0 ≤ boundaryParamJ 1 (c ^ 2) / 2 :=
    div_nonneg (boundaryParamJ_nonneg 1 (c ^ 2)) zero_le_two
  have heq : boundaryParamJ 1 (c ^ 2) / 2 = c := by
    rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_sq hc]
  linarith

/-- Even radial discrete wave kernel $W_{q+1}^{b(q+1-2\sqrt{q}),b}(r; t)$ in the boundary case,
defined as a finite linear combination of discrete $J$-Bessel functions of even order. -/
noncomputable def boundaryWaveKernelWJ (q : ℕ) (b : ℝ) (r t : ℕ) : ℝ :=
  (q : ℝ) ^ (-(r : ℝ) / 2) * Real.discreteBesselJ (boundaryParamJ q b) (2 * r) t -
    ((q : ℝ) - 1) * ∑ ℓ ∈ Finset.Icc 1 ((t - 2 * r) / 4),
      (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) *
        Real.discreteBesselJ (boundaryParamJ q b) (2 * r + 4 * ℓ) t
/-- Definitional formula for `boundaryWaveKernelWJ`. -/
theorem boundaryWaveKernelWJ_def (q : ℕ) (b : ℝ) (r t : ℕ) :
    boundaryWaveKernelWJ q b r t =
      (q : ℝ) ^ (-(r : ℝ) / 2) * Real.discreteBesselJ (boundaryParamJ q b) (2 * r) t -
        ((q : ℝ) - 1) * ∑ ℓ ∈ Finset.Icc 1 ((t - 2 * r) / 4),
          (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) *
            Real.discreteBesselJ (boundaryParamJ q b) (2 * r + 4 * ℓ) t := by rfl
/-- Odd radial discrete wave kernel $V_{q+1}^{b(q+1-2\sqrt{q}),b}(r; t)$ in the boundary case,
defined by cumulative discrete-time summation of the $J$-Bessel terms up to `t - 1`. -/
noncomputable def boundaryWaveKernelVJ (q : ℕ) (b : ℝ) (r t : ℕ) : ℝ :=
  ∑ m ∈ Finset.range t,
    ((q : ℝ) ^ (-(r : ℝ) / 2) * Real.discreteBesselJ (boundaryParamJ q b) (2 * r) m -
      ((q : ℝ) - 1) * ∑ ℓ ∈ Finset.Icc 1 ((t - 2 * r) / 4),
        (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) *
          Real.discreteBesselJ (boundaryParamJ q b) (2 * r + 4 * ℓ) m)
/-- Definitional formula for `boundaryWaveKernelVJ`. -/
theorem boundaryWaveKernelVJ_def (q : ℕ) (b : ℝ) (r t : ℕ) :
    boundaryWaveKernelVJ q b r t =
      ∑ m ∈ Finset.range t,
        ((q : ℝ) ^ (-(r : ℝ) / 2) * Real.discreteBesselJ (boundaryParamJ q b) (2 * r) m -
          ((q : ℝ) - 1) * ∑ ℓ ∈ Finset.Icc 1 ((t - 2 * r) / 4),
            (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) *
              Real.discreteBesselJ (boundaryParamJ q b) (2 * r + 4 * ℓ) m) := by rfl
/-- Time-summation bridge identifying `boundaryWaveKernelVJ q b r t` with
`∑ m ∈ Finset.range t, boundaryWaveKernelWJ q b r m`. -/
theorem boundaryWaveKernelVJ_eq_sum_range (q : ℕ) (b : ℝ) (r t : ℕ) :
    boundaryWaveKernelVJ q b r t = ∑ m ∈ Finset.range t, boundaryWaveKernelWJ q b r m := by
  rw [boundaryWaveKernelVJ_def]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [boundaryWaveKernelWJ_def]; congr 2
  have hmt : m < t := Finset.mem_range.mp hm
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun ℓ hℓ hnot ↦ ?_
  have hlt : m < 2 * r + 4 * ℓ := by
    simp only [Finset.mem_Icc, not_and, not_le] at hℓ hnot; have := hnot hℓ.1; omega
  rw [Real.discreteBesselJ_of_lt _ hlt, mul_zero]
/-- Light-cone vanishing of `boundaryWaveKernelWJ`: vanishes whenever `t < 2 * r`. -/
theorem boundaryWaveKernelWJ_eq_zero_of_lt (q : ℕ) (b : ℝ) {r t : ℕ} (h : t < 2 * r) :
    boundaryWaveKernelWJ q b r t = 0 := by
  rw [boundaryWaveKernelWJ_def, Real.discreteBesselJ_of_lt _ h,
    show (t - 2 * r) / 4 = 0 by omega, Finset.Icc_eq_empty (by omega)]; simp
/-- Light-cone vanishing of `boundaryWaveKernelVJ`: vanishes whenever `t < 2 * r + 1`. -/
theorem boundaryWaveKernelVJ_eq_zero_of_lt (q : ℕ) (b : ℝ) {r t : ℕ} (h : t < 2 * r + 1) :
    boundaryWaveKernelVJ q b r t = 0 := by
  rw [boundaryWaveKernelVJ_eq_sum_range]
  refine Finset.sum_eq_zero fun m hm ↦ boundaryWaveKernelWJ_eq_zero_of_lt q b ?_
  have := Finset.mem_range.mp hm; omega

private lemma discreteBesselJ_zero_one (α : ℝ) : Real.discreteBesselJ α 0 1 = 1 := by
  rw [Real.discreteBesselJ_eq_sum_choose α (Nat.zero_le 1)]; simp

/-- Initial value of `boundaryWaveKernelWJ` at `t = 0`. -/
@[simp] theorem boundaryWaveKernelWJ_zero_right (q : ℕ) (b : ℝ) (r : ℕ) :
    boundaryWaveKernelWJ q b r 0 = if r = 0 then 1 else 0 := by
  rcases r with _ | r
  · simp [boundaryWaveKernelWJ_def]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero r)]
    exact boundaryWaveKernelWJ_eq_zero_of_lt q b (by omega)
/-- Evaluation of `boundaryWaveKernelWJ` at `t = 1`. -/
@[simp] theorem boundaryWaveKernelWJ_one_right (q : ℕ) (b : ℝ) (r : ℕ) :
    boundaryWaveKernelWJ q b r 1 = if r = 0 then 1 else 0 := by
  rcases r with _ | r
  · simp [boundaryWaveKernelWJ_def, discreteBesselJ_zero_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero r)]
    exact boundaryWaveKernelWJ_eq_zero_of_lt q b (by omega)
/-- Initial value of `boundaryWaveKernelVJ` at `t = 0`. -/
@[simp] theorem boundaryWaveKernelVJ_zero_right (q : ℕ) (b : ℝ) (r : ℕ) :
    boundaryWaveKernelVJ q b r 0 = 0 := by simp [boundaryWaveKernelVJ_def]
/-- Evaluation of `boundaryWaveKernelVJ` at `t = 1`. -/
@[simp] theorem boundaryWaveKernelVJ_one_right (q : ℕ) (b : ℝ) (r : ℕ) :
    boundaryWaveKernelVJ q b r 1 = if r = 0 then 1 else 0 := by
  rw [boundaryWaveKernelVJ_eq_sum_range, Finset.sum_range_one, boundaryWaveKernelWJ_zero_right]

/-! ### 2. Trigonometric Fourier Integrals and Combinatorial Double-Sum Identities -/

/-- Fourier integral of $\sin^{2k}(u / 2) e^{i n u}$ over $[-\pi, \pi]$ reduced to the
quarter-period cosine moment on $[0, \pi / 2]$. -/
theorem sin_half_even_pow_fourier_integral (k n : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ * (2 : ℂ) ^ k *
        (∫ u in (-Real.pi)..Real.pi,
          (Real.sin (u / 2) : ℂ) ^ (2 * k) * Complex.exp (Complex.I * (n : ℂ) * u)) =
      (((-1 : ℝ) ^ n * ((2 : ℝ) ^ (k + 1) / Real.pi) *
        ∫ x in (0 : ℝ)..(Real.pi / 2),
          (Real.cos x) ^ (2 * k) * Real.cos (2 * (n : ℝ) * x) : ℝ) : ℂ) := by
  have htrig (u : ℝ) : (2 : ℂ) ^ k * (Real.sin (u / 2) : ℂ) ^ (2 * k) =
      (1 + (-1 : ℂ) * Real.cos u) ^ k := by
    have hreal : 2 * Real.sin (u / 2) ^ 2 = 1 - Real.cos u := by
      have h1 := Real.cos_two_mul (u / 2); have h2 := Real.sin_sq_add_cos_sq (u / 2)
      rw [show 2 * (u / 2) = u by ring] at h1; linarith
    have hcast : (2 : ℂ) * (Real.sin (u / 2) : ℂ) ^ 2 = 1 + (-1 : ℂ) * (Real.cos u : ℂ) := by
      calc (2 : ℂ) * (Real.sin (u / 2) : ℂ) ^ 2 = ((2 * Real.sin (u / 2) ^ 2 : ℝ) : ℂ) := by
            simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
        _ = ((1 - Real.cos u : ℝ) : ℂ) := congrArg Complex.ofReal hreal
        _ = 1 + (-1 : ℂ) * (Real.cos u : ℂ) := by
            simp only [Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [pow_mul, ← mul_pow, hcast]
  have hint :
      (2 * Real.pi : ℂ)⁻¹ * (2 : ℂ) ^ k *
          (∫ u in (-Real.pi)..Real.pi,
            (Real.sin (u / 2) : ℂ) ^ (2 * k) * Complex.exp (Complex.I * (n : ℂ) * u)) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ u in (-Real.pi)..Real.pi,
          (1 + (-1 : ℂ) * Real.cos u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u) := by
    rw [mul_assoc, ← intervalIntegral.integral_const_mul]; congr 1
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [← mul_assoc, htrig u]
  rw [hint, Complex.discreteBesselI_eq_integral (-1 : ℂ) n k,
    show (-1 : ℂ) = -((1 : ℝ) : ℂ) by norm_num, Complex.discreteBesselI_neg,
    ← Complex.ofReal_discreteBesselI, mul_assoc ((-1 : ℝ) ^ n),
    Real.integral_cos_even_pow_mul_cos_eq_discreteBesselI k n]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
/-- Exact binomial evaluation of the normalized quarter-period cosine moment
$\frac{2^{k+1}}{\pi}\int_0^{\pi/2} \cos^{2k}(x) \cos(2nx)\,\mathrm{d}x$. -/
theorem cos_even_pow_quarter_integral (k n : ℕ) :
    ((2 : ℝ) ^ (k + 1) / Real.pi) *
        (∫ x in (0 : ℝ)..(Real.pi / 2), (Real.cos x) ^ (2 * k) * Real.cos (2 * (n : ℝ) * x)) =
      (2 : ℝ) ^ (-(k : ℤ)) * if n ≤ k then ((2 * k).choose (k - n) : ℝ) else 0 :=
  Real.integral_cos_even_pow_mul_cos k n
/-- Telescoping evaluation of the boundary spherical Fourier integral series over `ℓ : ℕ` into a
finite central-binomial sum for `1 ≤ q`. -/
theorem boundary_sin_fourier_sum {q : ℕ} (hq : 1 ≤ q) (k r : ℕ) :
    (∑' ℓ : ℕ, (q : ℂ) ^ (-(ℓ : ℤ)) * (2 * Real.pi : ℂ)⁻¹ * (2 : ℂ) ^ k *
        ∫ u in (-Real.pi)..Real.pi,
          (Real.sin (u / 2) : ℂ) ^ (2 * k) *
            (Complex.exp (Complex.I * ((r + 2 * ℓ : ℕ) : ℂ) * u) -
              Complex.exp (Complex.I * ((r + 2 * ℓ + 2 : ℕ) : ℂ) * u))) =
      if r ≤ k then
        ((2 : ℝ) ^ (-(k : ℤ)) *
          ((-1 : ℝ) ^ r * ((2 * k).choose (k - r) : ℝ) -
            ((q : ℝ) - 1) * ∑ ℓ ∈ Finset.Icc 1 ((k - r) / 2),
              (q : ℝ) ^ (-(ℓ : ℤ)) * (-1 : ℝ) ^ r *
                ((2 * k).choose (k - (r + 2 * ℓ)) : ℝ)) : ℝ)
      else 0 := by
  let A (m : ℕ) : ℝ := (-1 : ℝ) ^ (r + 2 * m) * (2 : ℝ) ^ (-(k : ℤ)) *
    if r + 2 * m ≤ k then ((2 * k).choose (k - (r + 2 * m)) : ℝ) else 0
  have hA_zero (m : ℕ) (hm : k < r + 2 * m) : A m = 0 := by
    dsimp only [A]; rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega), mul_zero]
  have hA_sign (m : ℕ) : (-1 : ℝ) ^ (r + 2 * m) = (-1 : ℝ) ^ r := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have hmode (n : ℕ) :
      (2 * Real.pi : ℂ)⁻¹ * (2 : ℂ) ^ k *
          (∫ u in (-Real.pi)..Real.pi,
            (Real.sin (u / 2) : ℂ) ^ (2 * k) * Complex.exp (Complex.I * (n : ℂ) * u)) =
        (((-1 : ℝ) ^ n * (2 : ℝ) ^ (-(k : ℤ)) *
          if n ≤ k then ((2 * k).choose (k - n) : ℝ) else 0 : ℝ) : ℂ) := by
    rw [sin_half_even_pow_fourier_integral k n, mul_assoc, cos_even_pow_quarter_integral k n,
      ← mul_assoc]
  have hterm (ℓ : ℕ) :
      (q : ℂ) ^ (-(ℓ : ℤ)) * (2 * Real.pi : ℂ)⁻¹ * (2 : ℂ) ^ k *
          (∫ u in (-Real.pi)..Real.pi,
            (Real.sin (u / 2) : ℂ) ^ (2 * k) *
              (Complex.exp (Complex.I * ((r + 2 * ℓ : ℕ) : ℂ) * u) -
                Complex.exp (Complex.I * ((r + 2 * ℓ + 2 : ℕ) : ℂ) * u))) =
        (((q : ℝ) ^ (-(ℓ : ℤ)) * (A ℓ - A (ℓ + 1)) : ℝ) : ℂ) := by
    have hint1 : IntervalIntegrable
        (fun u : ℝ ↦ (Real.sin (u / 2) : ℂ) ^ (2 * k) *
          Complex.exp (Complex.I * ((r + 2 * ℓ : ℕ) : ℂ) * u)) volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun u : ℝ ↦ (Real.sin (u / 2) : ℂ) ^ (2 * k) *
          Complex.exp (Complex.I * ((r + 2 * ℓ + 2 : ℕ) : ℂ) * u)) volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hint1 hint2, mul_sub,
      show (q : ℂ) ^ (-(ℓ : ℤ)) * (2 * Real.pi : ℂ)⁻¹ * (2 : ℂ) ^ k =
        (q : ℂ) ^ (-(ℓ : ℤ)) * ((2 * Real.pi : ℂ)⁻¹ * (2 : ℂ) ^ k) by ring,
      mul_assoc ((q : ℂ) ^ (-(ℓ : ℤ))), mul_assoc ((q : ℂ) ^ (-(ℓ : ℤ))),
      hmode (r + 2 * ℓ), hmode (r + 2 * ℓ + 2)]
    dsimp only [A]; rw [show r + 2 * (ℓ + 1) = r + 2 * ℓ + 2 by omega]; push_cast; ring
  simp_rw [hterm]
  have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  split_ifs with hrk
  · let N := (k - r) / 2
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · rw [← Complex.ofReal_sum]; congr 1
      have htel :
          (∑ ℓ ∈ Finset.range (N + 1), (q : ℝ) ^ (-(ℓ : ℤ)) * (A ℓ - A (ℓ + 1))) =
            A 0 - ((q : ℝ) - 1) * (∑ ℓ ∈ Finset.Icc 1 N, (q : ℝ) ^ (-(ℓ : ℤ)) * A ℓ) -
              (q : ℝ) ^ (-(N : ℤ)) * A (N + 1) := by
        induction N with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih,
            show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp),
            show -(((m + 1 : ℕ) : ℤ)) = -(m : ℤ) - 1 by omega, zpow_sub₀ hq0, zpow_one]
          field_simp [hq0]; ring
      rw [htel, hA_zero (N + 1) (by omega), mul_zero, sub_zero]
      have hA0 : A 0 = (2 : ℝ) ^ (-(k : ℤ)) * ((-1 : ℝ) ^ r * ((2 * k).choose (k - r) : ℝ)) := by
        dsimp only [A]; simp only [mul_zero, add_zero]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hrk h]; ring
      have hAℓ : ∀ ℓ ∈ Finset.Icc 1 N,
          (q : ℝ) ^ (-(ℓ : ℤ)) * A ℓ = (2 : ℝ) ^ (-(k : ℤ)) *
            ((q : ℝ) ^ (-(ℓ : ℤ)) * (-1 : ℝ) ^ r * ((2 * k).choose (k - (r + 2 * ℓ)) : ℝ)) := by
        intro ℓ hℓ
        have hle : r + 2 * ℓ ≤ k := by have := (Finset.mem_Icc.mp hℓ).2; omega
        dsimp only [A]; rw [hA_sign ℓ, ite_eq_left_iff.mpr fun h ↦ absurd hle h]; ring
      rw [hA0, Finset.sum_congr rfl hAℓ, ← Finset.mul_sum]; ring
    · intro ℓ hℓ
      have hgt : k < r + 2 * ℓ := by simp only [Finset.mem_range, not_lt] at hℓ; omega
      simp [hA_zero ℓ hgt, hA_zero (ℓ + 1) (by omega)]
  · have hzero (ℓ : ℕ) : (((q : ℝ) ^ (-(ℓ : ℤ)) * (A ℓ - A (ℓ + 1)) : ℝ) : ℂ) = 0 := by
      simp [hA_zero ℓ (by omega), hA_zero (ℓ + 1) (by omega)]
    simp_rw [hzero]; exact tsum_zero

/-- Unit-parameter evaluation $I_n^1(k) = 2^{-k} \binom{2k}{k - n}$ for `n ≤ k`. -/
theorem discreteBesselI_unit_eq_choose {n k : ℕ} (h : n ≤ k) :
    Real.discreteBesselI 1 n k = (2 : ℝ) ^ (-(k : ℤ)) * ((2 * k).choose (k - n) : ℝ) := by
  rw [Real.discreteBesselI_one_of_le h, zpow_neg, zpow_natCast, ← inv_pow, one_div]

private lemma natCast_rpow_neg_div_two {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    (q : ℝ) ^ (-(m : ℝ) / 2) = (Real.sqrt q)⁻¹ ^ m := by
  have hq0 : (0 : ℝ) ≤ q := (Nat.cast_pos.mpr hq).le
  rw [show -(m : ℝ) / 2 = (-(1 / 2 : ℝ)) * (m : ℝ) by ring, Real.rpow_mul hq0,
    Real.rpow_natCast, Real.rpow_neg hq0, Real.sqrt_eq_rpow]

private lemma natCast_rpow_half_sub {q : ℕ} (hq : 1 ≤ q) (m k : ℕ) :
    (q : ℝ) ^ (-(m : ℝ) / 2 + (k : ℝ) / 2) = (Real.sqrt q)⁻¹ ^ m * (Real.sqrt q) ^ k := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [Real.rpow_add hq_pos, natCast_rpow_neg_div_two hq m,
    show (k : ℝ) / 2 = (1 / 2 : ℝ) * (k : ℝ) by ring, Real.rpow_mul hq_pos.le,
    Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- Central-binomial expansion of `treeWaveKernelW` in the boundary case
$a = b(q + 1 - 2\sqrt{q})$ for `1 ≤ q` and `0 < b`. -/
theorem treeWaveKernelW_boundary_binomial_sum {q : ℕ} (hq : 1 ≤ q) {b : ℝ} (hb : 0 < b)
    (r t : ℕ) :
    treeWaveKernelW q (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b r t =
      ∑ k ∈ Finset.Icc r (t / 2),
        (-1 : ℝ) ^ (k + r) * (q : ℝ) ^ (-(r : ℝ) / 2 + (k : ℝ) / 2) * b ^ k *
          (t.choose (2 * k) : ℝ) *
          (((2 * k).choose (k - r) : ℝ) -
            ((q : ℝ) - 1) * ∑ ℓ ∈ Finset.Icc 1 ((k - r) / 2),
              (q : ℝ) ^ (-(ℓ : ℤ)) * ((2 * k).choose (k - (r + 2 * ℓ)) : ℝ)) := by
  have hc : paramC q (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b = 1 := paramC_boundary hq hb
  rw [paramC_def] at hc
  rw [treeWaveKernelW_def]; dsimp only
  rw [hc, show b * ((q : ℝ) + 1) - b * ((q : ℝ) + 1 - 2 * Real.sqrt q) =
    2 * b * Real.sqrt q by ring]
  have hsub : Finset.Icc r (t / 2) ⊆ Finset.range (t / 2 + 1) := fun k hk ↦
    Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hrk : r ≤ k := (Finset.mem_Icc.mp hk).1
    have hinner :
        (∑ ℓ ∈ Finset.Icc 1 ((k - r) / 2),
          (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) * Real.discreteBesselI 1 (r + 2 * ℓ) k) =
        (Real.sqrt q)⁻¹ ^ r * (2 : ℝ) ^ (-(k : ℤ)) *
          ∑ ℓ ∈ Finset.Icc 1 ((k - r) / 2),
            (q : ℝ) ^ (-(ℓ : ℤ)) * ((2 * k).choose (k - (r + 2 * ℓ)) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓk : r + 2 * ℓ ≤ k := by have := (Finset.mem_Icc.mp hℓ).2; omega
      rw [natCast_rpow_neg_div_two hq (r + 2 * ℓ), discreteBesselI_unit_eq_choose hℓk,
        pow_add, pow_mul, inv_pow (Real.sqrt q) 2, Real.sq_sqrt (Nat.cast_nonneg q),
        zpow_neg (q : ℝ) ℓ, zpow_natCast (q : ℝ) ℓ, inv_pow (q : ℝ) ℓ]
      ring
    rw [discreteBesselI_unit_eq_choose hrk, natCast_rpow_neg_div_two hq r,
      natCast_rpow_half_sub hq r k, hinner,
      show (2 * b * Real.sqrt q) ^ k = (2 : ℝ) ^ k * b ^ k * (Real.sqrt q) ^ k by ring]
    have h2 : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero k two_ne_zero)]
    linear_combination
      (-1 : ℝ) ^ (k + r) * (t.choose (2 * k) : ℝ) * b ^ k *
        (Real.sqrt q) ^ k * (Real.sqrt q)⁻¹ ^ r *
        (((2 * k).choose (k - r) : ℝ) -
          ((q : ℝ) - 1) * ∑ ℓ ∈ Finset.Icc 1 ((k - r) / 2),
            (q : ℝ) ^ (-(ℓ : ℤ)) * ((2 * k).choose (k - (r + 2 * ℓ)) : ℝ)) * h2
  · intro k hk hnot
    have hlt : k < r := by
      simp only [Finset.mem_range, Finset.mem_Icc, not_and] at hk hnot; omega
    rw [Real.discreteBesselI_of_lt 1 hlt, Nat.sub_eq_zero_of_le hlt.le, Nat.zero_div,
      Finset.Icc_eq_empty (by omega)]; simp

/-- Single-mode alternating binomial sum identified with a discrete $J$-Bessel function of even
order `2 * m`. -/
theorem binomial_single_sum_eq_discreteBesselJ {q : ℕ} (hq : 1 ≤ q) {b : ℝ} (hb : 0 ≤ b)
    (m t : ℕ) :
    (∑ k ∈ Finset.Icc m (t / 2),
        (-1 : ℝ) ^ (k + m) * (q : ℝ) ^ (-(m : ℝ) / 2 + (k : ℝ) / 2) * b ^ k *
          (t.choose (2 * k) : ℝ) * ((2 * k).choose (k - m) : ℝ)) =
      (q : ℝ) ^ (-(m : ℝ) / 2) * Real.discreteBesselJ (boundaryParamJ q b) (2 * m) t := by
  by_cases ht : 2 * m ≤ t
  · rw [Real.discreteBesselJ_eq_sum_choose (boundaryParamJ q b) ht, Finset.mul_sum]; symm
    refine Finset.sum_nbij (fun j ↦ m + j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ heq; dsimp only at heq; omega
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hmk, hkt⟩
      exact ⟨k - m, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by simp only; omega⟩
    · intro j _
      rw [natCast_rpow_neg_div_two hq m, natCast_rpow_half_sub hq m (m + j),
        show 2 * j + 2 * m = 2 * (m + j) by omega, pow_mul, boundaryParamJ_div_two_sq hq hb,
        mul_pow, show 2 * (m + j) = 2 * m + 2 * j by omega,
        show m + j - m = j by omega, show m + j + m = j + 2 * m by omega,
        pow_add (-1 : ℝ) j (2 * m), pow_mul (-1 : ℝ) 2 m, neg_one_sq, one_pow, mul_one]
      ring
  · have hlt : t < 2 * m := Nat.lt_of_not_ge ht
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Real.discreteBesselJ_of_lt _ hlt,
      mul_zero]

/-- Combinatorial double-sum identity reducing the geometric-binomial sum over `k` and `ℓ` to a
finite sum of discrete $J$-Bessel functions of orders `2 * (r + 2 * ℓ)`. -/
theorem binomial_double_sum_eq_sum_discreteBesselJ {q : ℕ} (hq : 1 ≤ q) {b : ℝ} (hb : 0 < b)
    (r t : ℕ) :
    (∑ k ∈ Finset.Icc r (t / 2),
        (-1 : ℝ) ^ (k + r) * (q : ℝ) ^ (-(r : ℝ) / 2 + (k : ℝ) / 2) * b ^ k *
          (t.choose (2 * k) : ℝ) *
          (∑ ℓ ∈ Finset.range ((k - r) / 2 + 1),
            (q : ℝ) ^ (-(ℓ : ℤ)) * ((2 * k).choose (k - (r + 2 * ℓ)) : ℝ))) =
      ∑ ℓ ∈ Finset.range ((t - 2 * r) / 4 + 1),
        (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) *
          Real.discreteBesselJ (boundaryParamJ q b) (2 * (r + 2 * ℓ)) t := by
  let F : ℕ → ℕ → ℝ := fun k ℓ ↦
    (-1 : ℝ) ^ (k + r) * (q : ℝ) ^ (-(r : ℝ) / 2 + (k : ℝ) / 2) * b ^ k *
      (t.choose (2 * k) : ℝ) *
      ((q : ℝ) ^ (-(ℓ : ℤ)) * ((2 * k).choose (k - (r + 2 * ℓ)) : ℝ))
  have hexpand : ∀ k ∈ Finset.Icc r (t / 2),
      (-1 : ℝ) ^ (k + r) * (q : ℝ) ^ (-(r : ℝ) / 2 + (k : ℝ) / 2) * b ^ k *
          (t.choose (2 * k) : ℝ) *
          (∑ ℓ ∈ Finset.range ((k - r) / 2 + 1),
            (q : ℝ) ^ (-(ℓ : ℤ)) * ((2 * k).choose (k - (r + 2 * ℓ)) : ℝ)) =
        ∑ ℓ ∈ Finset.range ((t - 2 * r) / 4 + 1), if r + 2 * ℓ ≤ k then F k ℓ else 0 := by
    intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hrk, hkt⟩; rw [Finset.mul_sum]
    change ∑ ℓ ∈ Finset.range ((k - r) / 2 + 1), F k ℓ = _
    have hsub_l : Finset.range ((k - r) / 2 + 1) ⊆ Finset.range ((t - 2 * r) / 4 + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub_l]
    · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hle : r + 2 * ℓ ≤ k := by rw [Finset.mem_range] at hℓ; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    · intro ℓ _ hnot
      have hgt : ¬(r + 2 * ℓ ≤ k) := by rw [Finset.mem_range] at hnot; omega
      rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hgt]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hsub_k : Finset.Icc (r + 2 * ℓ) (t / 2) ⊆ Finset.Icc r (t / 2) :=
    Finset.Icc_subset_Icc_left (by omega)
  have hcol :
      (∑ k ∈ Finset.Icc r (t / 2), if r + 2 * ℓ ≤ k then F k ℓ else 0) =
        ∑ k ∈ Finset.Icc (r + 2 * ℓ) (t / 2), F k ℓ := by
    rw [← Finset.sum_subset hsub_k]
    · exact Finset.sum_congr rfl fun k hk ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hk).1 h
    · intro k _ hnot
      refine ite_eq_right_iff.mpr fun hle ↦ ?_
      simp only [Finset.mem_Icc] at *; omega
  rw [hcol, ← binomial_single_sum_eq_discreteBesselJ hq hb.le (r + 2 * ℓ) t]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [F]
  rw [natCast_rpow_half_sub hq r k, natCast_rpow_half_sub hq (r + 2 * ℓ) k,
    pow_add (Real.sqrt q)⁻¹ r (2 * ℓ), pow_mul (Real.sqrt q)⁻¹ 2 ℓ, inv_pow (Real.sqrt q) 2,
    Real.sq_sqrt (Nat.cast_nonneg q), zpow_neg (q : ℝ) ℓ, zpow_natCast (q : ℝ) ℓ,
    inv_pow (q : ℝ) ℓ, show k + (r + 2 * ℓ) = (k + r) + 2 * ℓ by omega,
    pow_add (-1 : ℝ) (k + r) (2 * ℓ), pow_mul (-1 : ℝ) 2 ℓ, neg_one_sq, one_pow, mul_one]
  ring

/-! ### 3. Boundary Wave Kernel Identities and Discrete $I \leftrightarrow J$ Formula -/

/-- Equality between the $I$-Bessel even wave kernel `treeWaveKernelW` at the boundary parameter
$a = b(q + 1 - 2\sqrt{q})$ and the $J$-Bessel kernel `boundaryWaveKernelWJ`. -/
theorem treeWaveKernelW_boundary_eq {q : ℕ} (hq : 1 ≤ q) {b : ℝ} (hb : 0 < b) (r t : ℕ) :
    treeWaveKernelW q (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b r t =
      boundaryWaveKernelWJ q b r t := by
  let L : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc m (t / 2),
    (-1 : ℝ) ^ (k + m) * (q : ℝ) ^ (-(m : ℝ) / 2 + (k : ℝ) / 2) * b ^ k *
      (t.choose (2 * k) : ℝ) *
      (∑ ℓ ∈ Finset.range ((k - m) / 2 + 1),
        (q : ℝ) ^ (-(ℓ : ℤ)) * ((2 * k).choose (k - (m + 2 * ℓ)) : ℝ))
  have hS0 : L r = _ := binomial_double_sum_eq_sum_discreteBesselJ hq hb r t
  have hS1 : L (r + 2) = _ := binomial_double_sum_eq_sum_discreteBesselJ hq hb (r + 2) t
  have hbin : treeWaveKernelW q (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b r t =
      L r - (q : ℝ) * L (r + 2) := by
    rw [treeWaveKernelW_boundary_binomial_sum hq hb r t]
    have hsub_r2 : Finset.Icc (r + 2) (t / 2) ⊆ Finset.Icc r (t / 2) :=
      Finset.Icc_subset_Icc_left (by omega)
    have hexp2 : (q : ℝ) * L (r + 2) = ∑ k ∈ Finset.Icc r (t / 2),
        (q : ℝ) * ((-1 : ℝ) ^ (k + r) * (q : ℝ) ^ (-(r : ℝ) / 2 + (k : ℝ) / 2) * b ^ k *
          (t.choose (2 * k) : ℝ) * ∑ ℓ ∈ Finset.Icc 1 ((k - r) / 2),
            (q : ℝ) ^ (-(ℓ : ℤ)) * ((2 * k).choose (k - (r + 2 * ℓ)) : ℝ)) := by
      dsimp only [L]; rw [Finset.mul_sum, ← Finset.sum_subset hsub_r2]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hr2 : r + 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
        have hshift :
            (∑ ℓ ∈ Finset.Icc 1 ((k - r) / 2),
              (q : ℝ) ^ (-(ℓ : ℤ)) * ((2 * k).choose (k - (r + 2 * ℓ)) : ℝ)) =
            (q : ℝ)⁻¹ * ∑ j ∈ Finset.range ((k - (r + 2)) / 2 + 1),
              (q : ℝ) ^ (-(j : ℤ)) * ((2 * k).choose (k - (r + 2 + 2 * j)) : ℝ) := by
          rw [Finset.mul_sum]; symm
          refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro _ _ _ _ h; dsimp only at h; omega
          · intro ℓ hℓ
            rcases Finset.mem_Icc.mp hℓ with ⟨h1, h2⟩
            exact ⟨ℓ - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by simp only; omega⟩
          · intro j _
            rw [show -(((j + 1 : ℕ) : ℤ)) = -(j : ℤ) - 1 by omega, zpow_sub₀ hq_ne, zpow_one,
              show r + 2 * (j + 1) = r + 2 + 2 * j by omega]
            field_simp [hq_ne]
        rw [hshift, natCast_rpow_half_sub hq r k, natCast_rpow_half_sub hq (r + 2) k,
          pow_add (Real.sqrt q)⁻¹ r 2, inv_pow (Real.sqrt q) 2, Real.sq_sqrt (Nat.cast_nonneg q),
          show k + (r + 2) = (k + r) + 2 by omega, pow_add (-1 : ℝ) (k + r) 2, neg_one_sq,
          mul_one]
        field_simp [hq_ne]
      · intro k hk hnot
        have hlt : k < r + 2 := by simp only [Finset.mem_Icc, not_and] at hk hnot; omega
        rw [show (k - r) / 2 = 0 by omega, Finset.Icc_eq_empty (by omega), Finset.sum_empty,
          mul_zero, mul_zero]
    dsimp only [L]; rw [hexp2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsplit :
        (∑ ℓ ∈ Finset.range ((k - r) / 2 + 1),
          (q : ℝ) ^ (-(ℓ : ℤ)) * ((2 * k).choose (k - (r + 2 * ℓ)) : ℝ)) =
        ((2 * k).choose (k - r) : ℝ) +
          ∑ ℓ ∈ Finset.Icc 1 ((k - r) / 2),
            (q : ℝ) ^ (-(ℓ : ℤ)) * ((2 * k).choose (k - (r + 2 * ℓ)) : ℝ) := by
      rw [show Finset.range ((k - r) / 2 + 1) = insert 0 (Finset.Icc 1 ((k - r) / 2)) by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp)]; simp
    rw [hsplit]; ring
  rw [hbin, hS0, hS1, boundaryWaveKernelWJ_def]
  have hsplit_rhs :
      (∑ ℓ ∈ Finset.range ((t - 2 * r) / 4 + 1),
        (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) *
          Real.discreteBesselJ (boundaryParamJ q b) (2 * (r + 2 * ℓ)) t) =
      (q : ℝ) ^ (-(r : ℝ) / 2) * Real.discreteBesselJ (boundaryParamJ q b) (2 * r) t +
        ∑ ℓ ∈ Finset.Icc 1 ((t - 2 * r) / 4),
          (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) *
            Real.discreteBesselJ (boundaryParamJ q b) (2 * r + 4 * ℓ) t := by
    rw [show Finset.range ((t - 2 * r) / 4 + 1) = insert 0 (Finset.Icc 1 ((t - 2 * r) / 4)) by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    simp only [mul_zero, add_zero]; congr 1
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [show 2 * (r + 2 * ℓ) = 2 * r + 4 * ℓ by omega]
  have hshift_rhs :
      (q : ℝ) *
        (∑ j ∈ Finset.range ((t - 2 * (r + 2)) / 4 + 1),
          (q : ℝ) ^ (-((r + 2 + 2 * j : ℕ) : ℝ) / 2) *
            Real.discreteBesselJ (boundaryParamJ q b) (2 * (r + 2 + 2 * j)) t) =
      (q : ℝ) * ∑ ℓ ∈ Finset.Icc 1 ((t - 2 * r) / 4),
        (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) *
          Real.discreteBesselJ (boundaryParamJ q b) (2 * r + 4 * ℓ) t := by
    congr 1
    by_cases h4 : 2 * r + 4 ≤ t
    · refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro _ _ _ _ h; dsimp only at h; omega
      · intro ℓ hℓ
        rcases Finset.mem_Icc.mp hℓ with ⟨h1, h2⟩
        exact ⟨ℓ - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by simp only; omega⟩
      · intro j _
        rw [show r + 2 * (j + 1) = r + 2 + 2 * j by omega,
          show 2 * (r + 2 + 2 * j) = 2 * r + 4 * (j + 1) by omega]
    · rw [show (t - 2 * (r + 2)) / 4 = 0 by omega, show (t - 2 * r) / 4 = 0 by omega,
        Finset.range_one, Finset.sum_singleton, Finset.Icc_eq_empty (by omega), Finset.sum_empty,
        mul_zero, add_zero, Real.discreteBesselJ_of_lt _ (by omega : t < 2 * (r + 2)), mul_zero]
  rw [hsplit_rhs, hshift_rhs]; ring

/-- Equality between the $I$-Bessel odd wave kernel `treeWaveKernelV` at the boundary parameter
$a = b(q + 1 - 2\sqrt{q})$ and the $J$-Bessel kernel `boundaryWaveKernelVJ`. -/
theorem treeWaveKernelV_boundary_eq {q : ℕ} (hq : 1 ≤ q) {b : ℝ} (hb : 0 < b) (r t : ℕ) :
    treeWaveKernelV q (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b r t =
      boundaryWaveKernelVJ q b r t := by
  rw [treeWaveKernelV_eq_sum_range, boundaryWaveKernelVJ_eq_sum_range]
  exact Finset.sum_congr rfl fun m _ ↦ treeWaveKernelW_boundary_eq hq hb r m

/-- One-dimensional specialization ($q = 1$, $a = 0$, $b = c^2$ with $c > 0$) identifying both
`boundaryWaveKernelWJ 1 (c ^ 2) r t` and `treeWaveKernelW 1 0 (c ^ 2) r t` with
`Real.discreteBesselJ (2 * c) (2 * r) t`. -/
theorem boundaryWaveKernelWJ_one_sq {c : ℝ} (hc : 0 < c) (r t : ℕ) :
    boundaryWaveKernelWJ 1 (c ^ 2) r t = Real.discreteBesselJ (2 * c) (2 * r) t ∧
      treeWaveKernelW 1 0 (c ^ 2) r t = Real.discreteBesselJ (2 * c) (2 * r) t := by
  have hbJ : boundaryWaveKernelWJ 1 (c ^ 2) r t = Real.discreteBesselJ (2 * c) (2 * r) t := by
    rw [boundaryWaveKernelWJ_def, boundaryParamJ_one_sq hc.le]; simp
  refine ⟨hbJ, ?_⟩
  have ha : c ^ 2 * (((1 : ℕ) : ℝ) + 1 - 2 * Real.sqrt (1 : ℕ)) = 0 := by
    rw [Nat.cast_one, Real.sqrt_one]; ring
  rw [← ha, treeWaveKernelW_boundary_eq le_rfl (sq_pos_of_pos hc) r t, hbJ]

/-- Discrete $I \leftrightarrow J$ connection identity for $c > 0$ and $n, t \in \mathbb{N}$,
equating $J_{2n}^{2c}(t)$ with the finite central-$I$-Bessel sum via the one-dimensional
wave-kernel specialization on $T_2 \cong \mathbb{Z}$. -/
theorem discreteBesselJ_eq_sum_discreteBesselI_one {c : ℝ} (hc : 0 < c) (n t : ℕ) :
    Real.discreteBesselJ (2 * c) (2 * n) t =
      ∑ k ∈ Finset.range (t / 2 + 1),
        (-1 : ℝ) ^ (k + n) * (2 * c ^ 2) ^ k * (t.choose (2 * k) : ℝ) *
          Real.discreteBesselI 1 n k := by
  rw [← (boundaryWaveKernelWJ_one_sq hc n t).2, treeWaveKernelW_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc2 : 2 * c ^ 2 ≠ 0 := by positivity
  rw [sub_zero, div_self hc2]
  ring

end Papers.arxiv_2606_27083
