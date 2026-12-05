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

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2606_27083.ConvolutionKernels
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2606_27083.ArbitraryParameters

/-!
# Spherical Fourier Analysis on Regular Trees and Classical Fourier Analysis on $\mathbb{Z}$

Spherical harmonic transform and Plancherel inversion derivation of the explicit discrete
$I$-Bessel wave kernel on $(q + 1)$-regular trees ($q \ge 2$), together with the classical Fourier
transform and inversion derivation on $T_2 \cong \mathbb{Z}$ ($q = 1$), from Amar Bašić, Lejla
Smajlović, and Zenan Šabanac, *"Discrete space-time wave kernels on regular trees"*
(`arXiv:2606.27083v1`), proved under standard Lean axioms.

## Main declarations
* `harishChandraC`, `sphericalPhi`, `plancherelConst`, `sphericalPhi_zero`, `sphericalPhi_one`.
* `sphericalTransform_genLaplacianKernel`, `sphericalInversion_integral_change_of_vars`,
  `sphericalBessel_geom_series_integral`, `treeWaveKernelW_eq_spherical_integral`.
* `fourierTransform_genLaplacianKernel_one`, `treeWaveKernelW_one_eq_fourier_integral`.

## Source correspondence
Corresponds to `arXiv_Wave_Kernels_on_Trees.tex`
(`arXiv:2606.27083v1`), Section 4.1 (`\eqref{ft}`, `\eqref{conv_kernel_transform}`,
`\eqref{inverse1}`, `\eqref{w_t_1}`, `\eqref{integ_I}`, `\eqref{integ_I2}`, and
`\eqref{eq. W2 evaluation}`).

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2606_27083
open Filter Finset MeasureTheory SimpleGraph

/-- Harish-Chandra $\mathbf{c}$-function on a $(q + 1)$-regular tree:
$\mathbf{c}(z) = \frac{\sqrt{q}}{q + 1}\frac{q^{1/2 + iz} - q^{-1/2 - iz}}{q^{iz} - q^{-iz}}$. -/
noncomputable def harishChandraC (q : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt q : ℝ) : ℂ) / ((q : ℂ) + 1) *
    (((q : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * z) - (q : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * z)) /
      ((q : ℂ) ^ (Complex.I * z) - (q : ℂ) ^ (-Complex.I * z)))
/-- Definitional formula for `harishChandraC`. -/
theorem harishChandraC_def (q : ℕ) (z : ℂ) : harishChandraC q z =
    ((Real.sqrt q : ℝ) : ℂ) / ((q : ℂ) + 1) *
      (((q : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * z) - (q : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * z)) /
        ((q : ℂ) ^ (Complex.I * z) - (q : ℂ) ^ (-Complex.I * z))) := by rfl
/-- Radial spherical function $\phi_z(r) = \mathbf{c}(z) q^{(iz - 1/2) r} +
\mathbf{c}(-z) q^{(-iz - 1/2) r}$ on $T_{q+1}$. -/
noncomputable def sphericalPhi (q : ℕ) (z : ℂ) (r : ℕ) : ℂ :=
  harishChandraC q z * (q : ℂ) ^ ((Complex.I * z - (1 / 2 : ℂ)) * (r : ℂ)) +
    harishChandraC q (-z) * (q : ℂ) ^ ((-Complex.I * z - (1 / 2 : ℂ)) * (r : ℂ))
/-- Definitional formula for `sphericalPhi`. -/
theorem sphericalPhi_def (q : ℕ) (z : ℂ) (r : ℕ) : sphericalPhi q z r =
    harishChandraC q z * (q : ℂ) ^ ((Complex.I * z - (1 / 2 : ℂ)) * (r : ℂ)) +
      harishChandraC q (-z) * (q : ℂ) ^ ((-Complex.I * z - (1 / 2 : ℂ)) * (r : ℂ)) := by rfl
/-- Plancherel normalization constant $c_G = \frac{q \log q}{4\pi (q + 1)}$ on $T_{q+1}$. -/
noncomputable def plancherelConst (q : ℕ) : ℝ :=
  (q : ℝ) * Real.log q / (4 * Real.pi * ((q : ℝ) + 1))
/-- Definitional formula for `plancherelConst`. -/
theorem plancherelConst_def (q : ℕ) :
    plancherelConst q = (q : ℝ) * Real.log q / (4 * Real.pi * ((q : ℝ) + 1)) := by rfl
private lemma nat_cpow_eq_cexp {q : ℕ} (hq : 1 ≤ q) (w : ℂ) :
    (q : ℂ) ^ w = Complex.exp (w * (Real.log q : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)), ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg q), mul_comm]
private lemma ofReal_sqrt_nat_props {q : ℕ} (hq : 1 ≤ q) :
    ((Real.sqrt q : ℝ) : ℂ) ≠ 0 ∧ ((Real.sqrt q : ℝ) : ℂ) ^ 2 = (q : ℂ) ∧
      Complex.exp ((1 / 2 : ℂ) * (Real.log q : ℂ)) = ((Real.sqrt q : ℝ) : ℂ) :=
  ⟨Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne',
    by rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast],
    by rw [← Real.exp_log (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)),
         Real.log_sqrt (Nat.cast_nonneg q), Complex.ofReal_exp]; congr 1; push_cast; ring⟩
private lemma harishChandraC_eq_cexp {q : ℕ} (hq : 1 ≤ q) (z : ℂ) :
    let Z : ℂ := Complex.exp (Complex.I * z * (Real.log q : ℂ))
    harishChandraC q z = ((q : ℂ) * Z - Z⁻¹) / (((q : ℂ) + 1) * (Z - Z⁻¹)) := by
  intro Z; obtain ⟨hE_ne, hE_sq, hE_exp⟩ := ofReal_sqrt_nat_props hq
  let E : ℂ := ((Real.sqrt q : ℝ) : ℂ)
  have hp1 : (q : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * z) = E * Z := by
    rw [nat_cpow_eq_cexp hq, add_mul, Complex.exp_add, hE_exp]
  have hp2 : (q : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * z) = E⁻¹ * Z⁻¹ := by
    rw [nat_cpow_eq_cexp hq, show (-(1 / 2 : ℂ) - Complex.I * z) * (Real.log q : ℂ) =
      -((1 / 2 : ℂ) * (Real.log q : ℂ)) + -(Complex.I * z * (Real.log q : ℂ)) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_neg, hE_exp]
  have hp4 : (q : ℂ) ^ (-Complex.I * z) = Z⁻¹ := by
    rw [nat_cpow_eq_cexp hq, show -Complex.I * z * (Real.log q : ℂ) =
      -(Complex.I * z * (Real.log q : ℂ)) by ring, Complex.exp_neg]
  rw [harishChandraC_def, hp1, hp2, nat_cpow_eq_cexp hq (Complex.I * z), hp4]
  change (E / ((q : ℂ) + 1)) * ((E * Z - E⁻¹ * Z⁻¹) / (Z - Z⁻¹)) = _
  rw [div_mul_div_comm]; congr 1
  rw [mul_sub, ← mul_assoc, ← sq, hE_sq, ← mul_assoc, mul_inv_cancel₀ hE_ne, one_mul]
private lemma exp_sub_inv_ne_zero_of_cpow_ne {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : (q : ℂ) ^ (Complex.I * z) ≠ (q : ℂ) ^ (-Complex.I * z)) :
    Complex.exp (Complex.I * z * (Real.log q : ℂ)) -
      (Complex.exp (Complex.I * z * (Real.log q : ℂ)))⁻¹ ≠ 0 := by
  rw [nat_cpow_eq_cexp hq, nat_cpow_eq_cexp hq, show -Complex.I * z * (Real.log q : ℂ) =
    -(Complex.I * z * (Real.log q : ℂ)) by ring, Complex.exp_neg] at hz
  exact sub_ne_zero.mpr hz
/-- Normalization $\phi_z(0) = 1$ of the spherical function away from $q^{iz} = q^{-iz}$. -/
theorem sphericalPhi_zero {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : (q : ℂ) ^ (Complex.I * z) ≠ (q : ℂ) ^ (-Complex.I * z)) : sphericalPhi q z 0 = 1 := by
  let Z : ℂ := Complex.exp (Complex.I * z * (Real.log q : ℂ))
  have hD : ((q : ℂ) + 1) * (Z - Z⁻¹) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero q) (exp_sub_inv_ne_zero_of_cpow_ne hq hz)
  have hc_neg : harishChandraC q (-z) = ((q : ℂ) * Z⁻¹ - Z) / (((q : ℂ) + 1) * (Z⁻¹ - Z)) := by
    rw [harishChandraC_eq_cexp hq (-z)]; simp only [Z, mul_neg, neg_mul, Complex.exp_neg, inv_inv]
  rw [sphericalPhi_def, Nat.cast_zero, mul_zero, mul_zero, Complex.cpow_zero, mul_one, mul_one,
    harishChandraC_eq_cexp hq z, hc_neg]
  change ((q : ℂ) * Z - Z⁻¹) / (((q : ℂ) + 1) * (Z - Z⁻¹)) +
      ((q : ℂ) * Z⁻¹ - Z) / (((q : ℂ) + 1) * (Z⁻¹ - Z)) = 1
  rw [show ((q : ℂ) + 1) * (Z⁻¹ - Z) = -(((q : ℂ) + 1) * (Z - Z⁻¹)) by ring, div_neg,
    ← sub_eq_add_neg, ← sub_div,
    show ((q : ℂ) * Z - Z⁻¹) - ((q : ℂ) * Z⁻¹ - Z) = ((q : ℂ) + 1) * (Z - Z⁻¹) by ring]
  exact div_self hD
/-- Unit-sphere evaluation $\phi_z(1) = \frac{2\sqrt{q}}{q + 1}\cos(z \log q)$ away from
$q^{iz} = q^{-iz}$ for $q \ge 1$. -/
theorem sphericalPhi_one {q : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (hz : (q : ℂ) ^ (Complex.I * z) ≠ (q : ℂ) ^ (-Complex.I * z)) : sphericalPhi q z 1 =
      (2 * ((Real.sqrt q : ℝ) : ℂ) / ((q : ℂ) + 1)) * Complex.cos (z * (Real.log q : ℂ)) := by
  let Z : ℂ := Complex.exp (Complex.I * z * (Real.log q : ℂ))
  obtain ⟨hE_ne, hE_sq, hE_exp⟩ := ofReal_sqrt_nat_props hq
  let E : ℂ := ((Real.sqrt q : ℝ) : ℂ)
  have hq1 : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  let D : ℂ := ((q : ℂ) + 1) * (Z - Z⁻¹)
  have hD : D ≠ 0 := mul_ne_zero hq1 (exp_sub_inv_ne_zero_of_cpow_ne hq hz)
  have hc_neg : harishChandraC q (-z) = ((q : ℂ) * Z⁻¹ - Z) / (((q : ℂ) + 1) * (Z⁻¹ - Z)) := by
    rw [harishChandraC_eq_cexp hq (-z)]; simp only [Z, mul_neg, neg_mul, Complex.exp_neg, inv_inv]
  have hp1 : (q : ℂ) ^ ((Complex.I * z - (1 / 2 : ℂ)) * (1 : ℂ)) = Z * E⁻¹ := by
    rw [mul_one, nat_cpow_eq_cexp hq, sub_mul, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
      hE_exp]
  have hp2 : (q : ℂ) ^ ((-Complex.I * z - (1 / 2 : ℂ)) * (1 : ℂ)) = Z⁻¹ * E⁻¹ := by
    rw [mul_one, nat_cpow_eq_cexp hq, show (-Complex.I * z - (1 / 2 : ℂ)) * (Real.log q : ℂ) =
      -(Complex.I * z * (Real.log q : ℂ)) + -((1 / 2 : ℂ) * (Real.log q : ℂ)) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_neg, hE_exp]
  have hcos : Complex.cos (z * (Real.log q : ℂ)) = (Z + Z⁻¹) / 2 := by
    rw [Complex.cos, show z * (Real.log q : ℂ) * Complex.I =
      Complex.I * z * (Real.log q : ℂ) by ring, show -(z * (Real.log q : ℂ)) * Complex.I =
      -(Complex.I * z * (Real.log q : ℂ)) by ring, Complex.exp_neg]
  rw [sphericalPhi_def, Nat.cast_one, hp1, hp2, harishChandraC_eq_cexp hq z, hc_neg, hcos]
  change ((q : ℂ) * Z - Z⁻¹) / D * (Z * E⁻¹) +
      ((q : ℂ) * Z⁻¹ - Z) / (((q : ℂ) + 1) * (Z⁻¹ - Z)) * (Z⁻¹ * E⁻¹) =
    2 * E / ((q : ℂ) + 1) * ((Z + Z⁻¹) / 2)
  have hqq : (2 * E / ((q : ℂ) + 1) * ((Z + Z⁻¹) / 2)) * D = E * (Z - Z⁻¹) * (Z + Z⁻¹) := by
    dsimp only [D]; rw [show 2 * E / ((q : ℂ) + 1) * ((Z + Z⁻¹) / 2) * (((q : ℂ) + 1) * (Z - Z⁻¹)) =
      (2 * E / ((q : ℂ) + 1) * ((q : ℂ) + 1)) * ((Z + Z⁻¹) / 2) * (Z - Z⁻¹) by ring,
      div_mul_cancel₀ _ hq1]; ring
  rw [show ((q : ℂ) + 1) * (Z⁻¹ - Z) = -D by dsimp only [D]; ring, div_neg, neg_mul,
    ← sub_eq_add_neg, show ((q : ℂ) * Z - Z⁻¹) / D * (Z * E⁻¹) -
      ((q : ℂ) * Z⁻¹ - Z) / D * (Z⁻¹ * E⁻¹) =
      (((q : ℂ) * Z - Z⁻¹) * Z - ((q : ℂ) * Z⁻¹ - Z) * Z⁻¹) * E⁻¹ / D by ring,
    div_eq_iff hD, hqq, ← hE_sq]
  linear_combination E * (Z - Z⁻¹) * (Z + Z⁻¹) * (mul_inv_cancel₀ hE_ne)
/-- Spherical Fourier transform of the generalized Laplacian step kernel
$g_{a,b} = (b(q + 1) - a)\delta_0 - b(q + 1)\nu$, factored as
$d_{a,b}\bigl(1 - c_{a,b}\cos(z \log q)\bigr)$ when $d_{a,b} \neq 0$. -/
theorem sphericalTransform_genLaplacianKernel {q : ℕ} (hq : 1 ≤ q) {a b : ℝ}
    (hd : b * ((q : ℝ) + 1) - a ≠ 0) {z : ℂ}
    (hz : (q : ℂ) ^ (Complex.I * z) ≠ (q : ℂ) ^ (-Complex.I * z)) :
    ((b * ((q : ℝ) + 1) - a : ℝ) : ℂ) * sphericalPhi q z 0 -
        ((b * ((q : ℝ) + 1) : ℝ) : ℂ) * sphericalPhi q z 1 =
      (paramD q a b : ℂ) * (1 - (paramC q a b : ℂ) * Complex.cos (z * (Real.log q : ℂ))) := by
  have hq1 : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  rw [sphericalPhi_zero hq hz, sphericalPhi_one hq hz, paramD_def, paramC_def]
  set d : ℝ := b * ((q : ℝ) + 1) - a
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp [hq1, hdC]
private lemma one_sub_inv_nat_mul_cexp_ne_zero {q : ℕ} (hq : 2 ≤ q) (u : ℝ) :
    1 - (q : ℂ)⁻¹ * Complex.exp (2 * Complex.I * (u : ℂ)) ≠ 0 := by
  intro h
  have hnorm : ‖(q : ℂ)⁻¹ * Complex.exp (2 * Complex.I * (u : ℂ))‖ = (1 : ℝ) := by
    rw [sub_eq_zero] at h; rw [← h, norm_one]
  rw [norm_mul, norm_inv, Complex.norm_natCast,
    show 2 * Complex.I * (u : ℂ) = ((2 * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
  linarith [inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < q) : (1 : ℝ) < q)]
private lemma harishChandraC_inv_mul_cpow_eq {q : ℕ} (hq : 2 ≤ q) (r : ℕ) (z : ℝ) :
    let u : ℝ := -Real.log q * z
    (harishChandraC q (z : ℂ))⁻¹ * (q : ℂ) ^ ((-Complex.I * (z : ℂ) - (1 / 2 : ℂ)) * (r : ℂ)) =
      (((q : ℂ) + 1) / (q : ℂ)) * (((q : ℝ) ^ (-(r : ℝ) / 2) : ℝ) : ℂ) *
        ((Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) -
            Complex.exp (Complex.I * ((r + 2 : ℕ) : ℂ) * (u : ℂ))) /
          (1 - (q : ℂ)⁻¹ * Complex.exp (2 * Complex.I * (u : ℂ)))) := by
  intro u; have hq1 : 1 ≤ q := by omega
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Z : ℂ := Complex.exp (Complex.I * (z : ℂ) * (Real.log q : ℂ))
  let W : ℂ := Complex.exp (2 * Complex.I * (u : ℂ))
  have hZ_ne : Z ≠ 0 := Complex.exp_ne_zero _
  have hZ_inv_sq : Z⁻¹ ^ 2 = W := by
    have hZ_inv : Z⁻¹ = Complex.exp (Complex.I * (u : ℂ)) := by
      dsimp only [Z, u]; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [sq, hZ_inv, ← Complex.exp_add]; congr 1; ring
  have hcpow : (q : ℂ) ^ ((-Complex.I * (z : ℂ) - (1 / 2 : ℂ)) * (r : ℂ)) =
      (((q : ℝ) ^ (-(r : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) := by
    rw [nat_cpow_eq_cexp hq1, Real.rpow_def_of_pos (Nat.cast_pos.mpr hq1), Complex.ofReal_exp,
      ← Complex.exp_add]; congr 1; dsimp only [u]; push_cast; ring
  have hnum_u : (1 - W) * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) =
      Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) -
        Complex.exp (Complex.I * ((r + 2 : ℕ) : ℂ) * (u : ℂ)) := by
    dsimp only [W]; rw [sub_mul, one_mul, ← Complex.exp_add]; congr 2; push_cast; ring
  have hc_inv : (harishChandraC q (z : ℂ))⁻¹ =
      (((q : ℂ) + 1) / (q : ℂ)) * ((1 - W) / (1 - (q : ℂ)⁻¹ * W)) := by
    rw [harishChandraC_eq_cexp hq1 (z : ℂ)]
    change (((q : ℂ) * Z - Z⁻¹) / (((q : ℂ) + 1) * (Z - Z⁻¹)))⁻¹ = _
    by_cases hZ : Z - Z⁻¹ = 0
    · have he2 : W = 1 := by
        rw [← hZ_inv_sq, sq]; nth_rw 1 [← sub_eq_zero.mp hZ]; exact mul_inv_cancel₀ hZ_ne
      rw [hZ, mul_zero, div_zero, inv_zero, he2, sub_self, zero_div, mul_zero]
    · rw [inv_div]
      have hf1 : Z - Z⁻¹ = Z * (1 - W) := by
        rw [← hZ_inv_sq, mul_sub, mul_one, sq, ← mul_assoc, mul_inv_cancel₀ hZ_ne, one_mul]
      have hf2 : (q : ℂ) * Z - Z⁻¹ = Z * ((q : ℂ) * (1 - (q : ℂ)⁻¹ * W)) := by
        rw [← hZ_inv_sq, mul_sub, mul_one, ← mul_assoc (q : ℂ), mul_inv_cancel₀ hq0, one_mul,
          mul_sub, sq, ← mul_assoc Z, mul_inv_cancel₀ hZ_ne, one_mul, mul_comm Z (q : ℂ)]
      rw [hf1, hf2, show ((q : ℂ) + 1) * (Z * (1 - W)) = Z * (((q : ℂ) + 1) * (1 - W)) by ring,
        mul_div_mul_left _ _ hZ_ne, div_mul_div_comm]
  rw [hc_inv, hcpow, ← hnum_u]; ring
private lemma continuous_harishChandraC_inv_mul_cpow {q : ℕ} (hq : 2 ≤ q) (r : ℕ) :
    Continuous fun z : ℝ ↦ (harishChandraC q (z : ℂ))⁻¹ *
      (q : ℂ) ^ ((-Complex.I * (z : ℂ) - (1 / 2 : ℂ)) * (r : ℂ)) := by
  rw [funext (harishChandraC_inv_mul_cpow_eq hq r)]
  exact Continuous.mul continuous_const (Continuous.div (by fun_prop) (by fun_prop) fun z ↦
    one_sub_inv_nat_mul_cexp_ne_zero hq (-Real.log q * z))
/-- Spherical Fourier inversion change of variables $u = -z \log q$ reducing the mode-$k$ tree
inversion integral on $[-\pi / \log q, \pi / \log q]$ to a rational-trigonometric integral on
$[-\pi, \pi]$ for $q \ge 2$. -/
theorem sphericalInversion_integral_change_of_vars {q : ℕ} (hq : 2 ≤ q) (c : ℝ) (k r : ℕ) :
    2 * (plancherelConst q : ℂ) *
        (∫ z in (-Real.pi / Real.log q)..(Real.pi / Real.log q),
          (1 - (c : ℂ) * Complex.cos ((z : ℂ) * (Real.log q : ℂ))) ^ k *
            (harishChandraC q (z : ℂ))⁻¹ *
            (q : ℂ) ^ ((-Complex.I * (z : ℂ) - (1 / 2 : ℂ)) * (r : ℂ))) =
      (2 * Real.pi : ℂ)⁻¹ * (((q : ℝ) ^ (-(r : ℝ) / 2) : ℝ) : ℂ) *
        ∫ u in (-Real.pi)..Real.pi, (1 - (c : ℂ) * Real.cos u) ^ k *
          ((Complex.exp (Complex.I * (r : ℂ) * u) -
              Complex.exp (Complex.I * ((r + 2 : ℕ) : ℂ) * u)) /
            (1 - (q : ℂ)⁻¹ * Complex.exp (2 * Complex.I * u))) := by
  have hlog_ne : Real.log q ≠ 0 := (Real.log_pos (by exact_mod_cast hq)).ne'
  let f : ℝ → ℂ := fun u ↦ (1 - (c : ℂ) * Real.cos u) ^ k *
    ((Complex.exp (Complex.I * (r : ℂ) * u) - Complex.exp (Complex.I * ((r + 2 : ℕ) : ℂ) * u)) /
      (1 - (q : ℂ)⁻¹ * Complex.exp (2 * Complex.I * u)))
  let α : ℂ := (((q : ℂ) + 1) / (q : ℂ)) * (((q : ℝ) ^ (-(r : ℝ) / 2) : ℝ) : ℂ)
  have hpt (z : ℝ) : (1 - (c : ℂ) * Complex.cos ((z : ℂ) * (Real.log q : ℂ))) ^ k *
        (harishChandraC q (z : ℂ))⁻¹ * (q : ℂ) ^ ((-Complex.I * (z : ℂ) - (1 / 2 : ℂ)) * (r : ℂ)) =
      α * f (-Real.log q * z) := by
    rw [mul_assoc, harishChandraC_inv_mul_cpow_eq hq r z]
    have hcos : Complex.cos ((z : ℂ) * (Real.log q : ℂ)) = (Real.cos (-Real.log q * z) : ℂ) := by
      rw [Complex.ofReal_cos, ← Complex.cos_neg]; congr 1; push_cast; ring
    dsimp only [α, f]; rw [hcos]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left f (neg_ne_zero.mpr hlog_ne),
    show -Real.log q * (-Real.pi / Real.log q) = Real.pi by field_simp [hlog_ne],
    show -Real.log q * (Real.pi / Real.log q) = -Real.pi by field_simp [hlog_ne],
    intervalIntegral.integral_symm (-Real.pi) Real.pi, Complex.real_smul]
  have hscal_real : 2 * plancherelConst q * (((q : ℝ) + 1) / (q : ℝ)) * (Real.log q)⁻¹ =
      (2 * Real.pi)⁻¹ := by
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [plancherelConst_def]; field_simp [hq0, (by positivity : ((q : ℝ) + 1) ≠ 0),
      Real.pi_ne_zero, hlog_ne]; ring
  have hscal : 2 * (plancherelConst q : ℂ) * (((q : ℂ) + 1) / (q : ℂ)) * ((Real.log q : ℂ))⁻¹ =
      (2 * Real.pi : ℂ)⁻¹ := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_inv] using
      congrArg Complex.ofReal hscal_real
  change 2 * (plancherelConst q : ℂ) * (α * (((-Real.log q)⁻¹ : ℝ) * -∫ u in (-Real.pi)..Real.pi,
      f u)) = (2 * Real.pi : ℂ)⁻¹ * (((q : ℝ) ^ (-(r : ℝ) / 2) : ℝ) : ℂ) *
    ∫ u in (-Real.pi)..Real.pi, f u
  dsimp only [α]; rw [Complex.ofReal_inv, Complex.ofReal_neg, inv_neg, mul_neg]
  linear_combination (((q : ℝ) ^ (-(r : ℝ) / 2) : ℝ) : ℂ) *
    (∫ u in (-Real.pi)..Real.pi, f u) * hscal
/-- Geometric-series evaluation of the rational-trigonometric integral on $[-\pi, \pi]$ in terms of
paired differences of discrete $I$-Bessel functions for $q \ge 2$. -/
theorem sphericalBessel_geom_series_integral {q : ℕ} (hq : 2 ≤ q) (c : ℝ) (k r : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ u in (-Real.pi)..Real.pi, (1 - (c : ℂ) * Real.cos u) ^ k *
          ((Complex.exp (Complex.I * (r : ℂ) * u) -
              Complex.exp (Complex.I * ((r + 2 : ℕ) : ℂ) * u)) /
            (1 - (q : ℂ)⁻¹ * Complex.exp (2 * Complex.I * u)))) =
      (((∑ ℓ ∈ Finset.range ((k - r) / 2 + 1), (q : ℝ) ^ (-(ℓ : ℤ)) *
        (Real.discreteBesselI (-c) (r + 2 * ℓ) k -
          Real.discreteBesselI (-c) (r + 2 * ℓ + 2) k)) : ℝ) : ℂ) := by
  let N : ℕ := (k - r) / 2 + 1
  let P : ℝ → ℂ := fun u ↦ (1 - (c : ℂ) * Real.cos u) ^ k *
    (Complex.exp (Complex.I * (r : ℂ) * u) - Complex.exp (Complex.I * ((r + 2 : ℕ) : ℂ) * u))
  let w : ℝ → ℂ := fun u ↦ (q : ℂ)⁻¹ * Complex.exp (2 * Complex.I * (u : ℂ))
  let LHS : ℂ := (2 * Real.pi : ℂ)⁻¹ * ∫ u in (-Real.pi)..Real.pi, P u / (1 - w u)
  let RHS : ℂ := (((∑ ℓ ∈ range N, (q : ℝ) ^ (-(ℓ : ℤ)) *
    (Real.discreteBesselI (-c) (r + 2 * ℓ) k -
      Real.discreteBesselI (-c) (r + 2 * ℓ + 2) k)) : ℝ) : ℂ)
  simp_rw [← mul_div_assoc]; change LHS = RHS
  have hw_norm (u : ℝ) : ‖w u‖ = (q : ℝ)⁻¹ := by
    dsimp only [w]; rw [norm_mul, norm_inv, Complex.norm_natCast,
      show 2 * Complex.I * (u : ℂ) = ((2 * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hden_ge (u : ℝ) : (1 / 2 : ℝ) ≤ ‖1 - w u‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (w u); rw [norm_one, hw_norm u] at h1
    have hq_inv : (q : ℝ)⁻¹ ≤ 1 / 2 :=
      one_div (2 : ℝ) ▸ inv_anti₀ zero_lt_two (by exact_mod_cast hq)
    linarith [le_trans h1 (le_abs_self _)]
  have hden_ne (u : ℝ) : 1 - w u ≠ 0 := one_sub_inv_nat_mul_cexp_ne_zero hq u
  have hmode (ℓ : ℕ) : (2 * Real.pi : ℂ)⁻¹ * (∫ u in (-Real.pi)..Real.pi, P u * w u ^ ℓ) =
      (((q : ℝ) ^ (-(ℓ : ℤ)) * (Real.discreteBesselI (-c) (r + 2 * ℓ) k -
        Real.discreteBesselI (-c) (r + 2 * ℓ + 2) k) : ℝ) : ℂ) := by
    have hpt (u : ℝ) : P u * w u ^ ℓ = ((q : ℝ) ^ (-(ℓ : ℤ)) : ℂ) *
        ((1 + ((-c : ℝ) : ℂ) * Real.cos u) ^ k *
          Complex.exp (Complex.I * ((r + 2 * ℓ : ℕ) : ℂ) * u) -
        (1 + ((-c : ℝ) : ℂ) * Real.cos u) ^ k *
          Complex.exp (Complex.I * ((r + 2 * ℓ + 2 : ℕ) : ℂ) * u)) := by
      dsimp only [P, w]
      rw [mul_pow, ← Complex.exp_nat_mul, zpow_neg, zpow_natCast, Complex.ofReal_natCast,
        Complex.ofReal_neg, inv_pow]
      have he1 : Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) *
          Complex.exp ((ℓ : ℂ) * (2 * Complex.I * (u : ℂ))) =
          Complex.exp (Complex.I * ((r + 2 * ℓ : ℕ) : ℂ) * (u : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (Complex.I * ((r + 2 : ℕ) : ℂ) * (u : ℂ)) *
          Complex.exp ((ℓ : ℂ) * (2 * Complex.I * (u : ℂ))) =
          Complex.exp (Complex.I * ((r + 2 * ℓ + 2 : ℕ) : ℂ) * (u : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (1 - (c : ℂ) * (Real.cos u : ℂ)) ^ k * ((q : ℂ) ^ ℓ)⁻¹ * (he1 - he2)
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      ← mul_assoc, mul_comm (2 * Real.pi : ℂ)⁻¹, mul_assoc, mul_sub,
      discreteBesselI_integral_eq (r + 2 * ℓ) k (-c),
      discreteBesselI_integral_eq (r + 2 * ℓ + 2) k (-c)]; push_cast; ring
  have hrem_eq (M : ℕ) : LHS - RHS =
      (2 * Real.pi : ℂ)⁻¹ * ∫ u in (-Real.pi)..Real.pi, P u * (w u ^ (N + M) / (1 - w u)) := by
    let M' := N + M
    have hgeom (u : ℝ) : P u / (1 - w u) =
        (∑ ℓ ∈ range M', P u * w u ^ ℓ) + P u * (w u ^ M' / (1 - w u)) := by
      rw [div_eq_iff (hden_ne u), add_mul, mul_assoc (P u), div_mul_cancel₀ _ (hden_ne u),
        ← mul_sum]; linear_combination -P u * geom_sum_mul_neg (w u) M'
    have hisum : IntervalIntegrable (fun u : ℝ ↦ ∑ ℓ ∈ range M', P u * w u ^ ℓ)
        volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hirem : IntervalIntegrable (fun u : ℝ ↦ P u * (w u ^ M' / (1 - w u)))
        volume (-Real.pi) Real.pi :=
      (Continuous.mul (by fun_prop)
        (Continuous.div (by fun_prop) (by fun_prop) fun u ↦ hden_ne u)).intervalIntegrable _ _
    have hsum_eval : (2 * Real.pi : ℂ)⁻¹ *
        (∫ u in (-Real.pi)..Real.pi, ∑ ℓ ∈ range M', P u * w u ^ ℓ) = RHS := by
      rw [intervalIntegral.integral_finsetSum fun ℓ _ ↦
        (by fun_prop : Continuous _).intervalIntegrable _ _, mul_sum]
      simp_rw [hmode]; dsimp only [RHS]; rw [Complex.ofReal_sum]
      refine (sum_subset (range_mono (by omega : N ≤ M')) fun ℓ _ hnot ↦ ?_).symm
      have hgt : k < r + 2 * ℓ := by rw [mem_range] at hnot; omega
      rw [Real.discreteBesselI_of_lt _ hgt, Real.discreteBesselI_of_lt _ (by omega)]; simp
    dsimp only [LHS]; simp_rw [hgeom]
    rw [intervalIntegral.integral_add hisum hirem, mul_add, hsum_eval, add_sub_cancel_left]
  let C₀ : ℝ := 4 * (1 + |c|) ^ k * ((q : ℝ)⁻¹) ^ N
  have hP_norm (u : ℝ) : ‖P u‖ ≤ 2 * (1 + |c|) ^ k := by
    dsimp only [P]; rw [norm_mul, norm_pow]
    have h1 : ‖1 - (c : ℂ) * (Real.cos u : ℂ)‖ ≤ 1 + |c| := (norm_sub_le _ _).trans <| by
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_eq_abs]; nlinarith [abs_nonneg c, Real.abs_cos_le_one u]
    have h2 : ‖Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) -
        Complex.exp (Complex.I * ((r + 2 : ℕ) : ℂ) * (u : ℂ))‖ ≤ 2 := (norm_sub_le _ _).trans <| by
      rw [show Complex.I * (r : ℂ) * (u : ℂ) = ((r * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show Complex.I * ((r + 2 : ℕ) : ℂ) * (u : ℂ) = (((r + 2) * u : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 k,
      pow_nonneg (norm_nonneg (1 - (c : ℂ) * (Real.cos u : ℂ))) k]
  have hbound (M : ℕ) : ‖LHS - RHS‖ ≤ C₀ * ((q : ℝ)⁻¹) ^ M := by
    rw [hrem_eq M, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hq_nn : (0 : ℝ) ≤ ((q : ℝ)⁻¹) ^ (N + M) := by positivity
    have hint_le : ‖∫ u in (-Real.pi)..Real.pi, P u * (w u ^ (N + M) / (1 - w u))‖ ≤
        (4 * (1 + |c|) ^ k * ((q : ℝ)⁻¹) ^ (N + M)) * |Real.pi - -Real.pi| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ ?_
      rw [norm_mul, norm_div, norm_pow, hw_norm u]
      have hdiv : ((q : ℝ)⁻¹) ^ (N + M) / ‖1 - w u‖ ≤ 2 * ((q : ℝ)⁻¹) ^ (N + M) := by
        rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) (hden_ge u))]
        nlinarith [hden_ge u, hq_nn]
      linarith [mul_le_mul (hP_norm u) hdiv (div_nonneg hq_nn (norm_nonneg _)) (by positivity)]
    rw [show |Real.pi - -Real.pi| = 2 * Real.pi by
      rw [sub_neg_eq_add, ← two_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]] at hint_le
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
    calc (2 * Real.pi)⁻¹ * ‖∫ u in (-Real.pi)..Real.pi, P u * (w u ^ (N + M) / (1 - w u))‖
        ≤ (2 * Real.pi)⁻¹ * ((4 * (1 + |c|) ^ k * ((q : ℝ)⁻¹) ^ (N + M)) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpi_pos.le)
      _ = C₀ * ((q : ℝ)⁻¹) ^ M := by dsimp only [C₀]; rw [pow_add]; field_simp [hpi_pos.ne']
  have htend : Tendsto (fun M : ℕ ↦ C₀ * ((q : ℝ)⁻¹) ^ M) atTop (nhds 0) := by
    simpa only [mul_zero] using Filter.Tendsto.const_mul C₀
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < q))))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend
    hbound))
private lemma spatialBesselFactor_neg_left (q : ℕ) (c : ℝ) (r k : ℕ) :
    spatialBesselFactor q (-c) r k = (-1 : ℝ) ^ r * spatialBesselFactor q c r k := by
  rw [spatialBesselFactor_def, spatialBesselFactor_def, Real.discreteBesselI_neg]
  have hsum : (∑ ℓ ∈ Icc 1 ((k - r) / 2),
        (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) * Real.discreteBesselI (-c) (r + 2 * ℓ) k) =
      (-1 : ℝ) ^ r * ∑ ℓ ∈ Icc 1 ((k - r) / 2),
        (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) * Real.discreteBesselI c (r + 2 * ℓ) k := by
    rw [mul_sum]; refine sum_congr rfl fun ℓ _ ↦ ?_
    rw [Real.discreteBesselI_neg, pow_add (-1 : ℝ) r (2 * ℓ), pow_mul (-1 : ℝ) 2 ℓ, neg_one_sq,
      one_pow, mul_one]; ring
  rw [hsum]; ring
/-- Spherical Fourier inversion representation of the even radial wave kernel
$W_{q+1}^{a,b}(r; t)$ for $q \ge 2$ and arbitrary real parameters $a, b$. -/
theorem treeWaveKernelW_eq_spherical_integral {q : ℕ} (hq : 2 ≤ q) (a b : ℝ) (r t : ℕ) :
    2 * (plancherelConst q : ℂ) *
        (∫ z in (-Real.pi / Real.log q)..(Real.pi / Real.log q),
          (∑ k ∈ Finset.range (t / 2 + 1),
            (-1 : ℂ) ^ k * (t.choose (2 * k) : ℂ) * (paramD q a b : ℂ) ^ k *
              (1 - (paramC q a b : ℂ) * Complex.cos ((z : ℂ) * (Real.log q : ℂ))) ^ k) *
            (harishChandraC q (z : ℂ))⁻¹ *
            (q : ℂ) ^ ((-Complex.I * (z : ℂ) - (1 / 2 : ℂ)) * (r : ℂ))) =
      (treeWaveKernelW q a b r t : ℂ) := by
  let coeff (k : ℕ) : ℂ := (-1 : ℂ) ^ k * (t.choose (2 * k) : ℂ) * (paramD q a b : ℂ) ^ k
  let mode (k : ℕ) (z : ℝ) : ℂ :=
    (1 - (paramC q a b : ℂ) * Complex.cos ((z : ℂ) * (Real.log q : ℂ))) ^ k *
      (harishChandraC q (z : ℂ))⁻¹ * (q : ℂ) ^ ((-Complex.I * (z : ℂ) - (1 / 2 : ℂ)) * (r : ℂ))
  have hmode_int (k : ℕ) : IntervalIntegrable (fun z : ℝ ↦ coeff k * mode k z)
      volume (-Real.pi / Real.log q) (Real.pi / Real.log q) := by
    have hcont : Continuous fun z : ℝ ↦ coeff k * mode k z := by
      have heq : (fun z : ℝ ↦ coeff k * mode k z) = fun z : ℝ ↦
          coeff k * ((1 - (paramC q a b : ℂ) * Complex.cos ((z : ℂ) * (Real.log q : ℂ))) ^ k *
            ((harishChandraC q (z : ℂ))⁻¹ *
              (q : ℂ) ^ ((-Complex.I * (z : ℂ) - (1 / 2 : ℂ)) * (r : ℂ)))) := by
        ext z; dsimp only [mode]; ring
      rw [heq]; exact Continuous.mul continuous_const
        (Continuous.mul (by fun_prop) (continuous_harishChandraC_inv_mul_cpow hq r))
    exact hcont.intervalIntegrable _ _
  have hsum_expand (z : ℝ) :
      (∑ k ∈ range (t / 2 + 1), (-1 : ℂ) ^ k * (t.choose (2 * k) : ℂ) * (paramD q a b : ℂ) ^ k *
          (1 - (paramC q a b : ℂ) * Complex.cos ((z : ℂ) * (Real.log q : ℂ))) ^ k) *
        (harishChandraC q (z : ℂ))⁻¹ *
        (q : ℂ) ^ ((-Complex.I * (z : ℂ) - (1 / 2 : ℂ)) * (r : ℂ)) =
      ∑ k ∈ range (t / 2 + 1), coeff k * mode k z := by
    rw [sum_mul, sum_mul]; exact sum_congr rfl fun k _ ↦ by dsimp only [coeff, mode]; ring
  simp_rw [hsum_expand]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ hmode_int k, mul_sum,
    treeWaveKernelW_def, ← paramC_def, ← paramD_def, Complex.ofReal_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    show 2 * (plancherelConst q : ℂ) *
        (coeff k * ∫ z in (-Real.pi / Real.log q)..(Real.pi / Real.log q), mode k z) =
      coeff k * (2 * (plancherelConst q : ℂ) *
        ∫ z in (-Real.pi / Real.log q)..(Real.pi / Real.log q), mode k z) by ring,
    sphericalInversion_integral_change_of_vars hq (paramC q a b) k r,
    mul_comm (2 * Real.pi : ℂ)⁻¹ ((((q : ℝ) ^ (-(r : ℝ) / 2) : ℝ) : ℂ)),
    mul_assoc ((((q : ℝ) ^ (-(r : ℝ) / 2) : ℝ) : ℂ)),
    sphericalBessel_geom_series_integral hq (paramC q a b) k r,
    ← Complex.ofReal_mul, ← spatialBesselFactor_eq_telescoping (by omega : 1 ≤ q),
    spatialBesselFactor_neg_left, spatialBesselFactor_def]
  dsimp only [coeff]; rw [pow_add (-1 : ℝ) k r]; push_cast; ring
/-- Classical Fourier transform of the generalized Laplacian step kernel on $\mathbb{Z}$ ($q = 1$),
factored as $d_{a,b}(1 - c_{a,b}\cos z)$ when $2b - a \neq 0$. -/
theorem fourierTransform_genLaplacianKernel_one {a b : ℝ} (hd : 2 * b - a ≠ 0) (z : ℂ) :
    ((2 * b - a : ℝ) : ℂ) - (b : ℂ) * Complex.exp (-Complex.I * z) -
        (b : ℂ) * Complex.exp (Complex.I * z) =
      (paramD 1 a b : ℂ) * (1 - (paramC 1 a b : ℂ) * Complex.cos z) := by
  have hcos : Complex.cos z = (Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z)) / 2 := by
    rw [Complex.cos, show z * Complex.I = Complex.I * z by ring,
      show -z * Complex.I = -Complex.I * z by ring]
  rw [paramD_def, paramC_def, Nat.cast_one, Real.sqrt_one, mul_one,
    show b * (1 + 1) - a = 2 * b - a by ring, hcos]
  set d : ℝ := 2 * b - a
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hdC]; ring
/-- Classical Fourier inversion representation of the one-dimensional even wave kernel
$W_2^{a,b}(r; t)$ ($q = 1$, corresponding to $T_2 \cong \mathbb{Z}$). -/
theorem treeWaveKernelW_one_eq_fourier_integral (a b : ℝ) (r t : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ z in (-Real.pi)..Real.pi,
          (∑ k ∈ Finset.range (t / 2 + 1),
            (-1 : ℂ) ^ k * (t.choose (2 * k) : ℂ) * (paramD 1 a b : ℂ) ^ k *
              (1 - (paramC 1 a b : ℂ) * Real.cos z) ^ k) *
            Complex.exp (Complex.I * (r : ℂ) * z)) =
      (treeWaveKernelW 1 a b r t : ℂ) := by
  let coeff (k : ℕ) : ℂ := (-1 : ℂ) ^ k * (t.choose (2 * k) : ℂ) * (paramD 1 a b : ℂ) ^ k
  have hexp (z : ℝ) :
      (∑ k ∈ range (t / 2 + 1), (-1 : ℂ) ^ k * (t.choose (2 * k) : ℂ) * (paramD 1 a b : ℂ) ^ k *
          (1 - (paramC 1 a b : ℂ) * Real.cos z) ^ k) * Complex.exp (Complex.I * (r : ℂ) * z) =
      ∑ k ∈ range (t / 2 + 1), coeff k *
        ((1 + ((-paramC 1 a b : ℝ) : ℂ) * Real.cos z) ^ k *
          Complex.exp (Complex.I * (r : ℂ) * z)) := by
    rw [sum_mul]; refine sum_congr rfl fun k _ ↦ ?_
    dsimp only [coeff]; rw [Complex.ofReal_neg]; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    (by fun_prop : Continuous _).intervalIntegrable _ _, mul_sum, treeWaveKernelW_one,
    Complex.ofReal_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi : ℂ)⁻¹, mul_assoc,
    discreteBesselI_integral_eq r k (-paramC 1 a b), Real.discreteBesselI_neg]
  dsimp only [coeff]
  rw [paramD_def, paramC_def, Nat.cast_one, Real.sqrt_one, mul_one,
    show b * (1 + 1) - a = 2 * b - a by ring, pow_add (-1 : ℝ) k r]
  push_cast; ring

end Papers.arxiv_2606_27083
