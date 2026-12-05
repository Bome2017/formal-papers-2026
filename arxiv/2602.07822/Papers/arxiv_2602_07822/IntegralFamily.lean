module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kruchinin, Vladimir Kruchinin, "A
   Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications",
   arXiv:2602.07822, https://arxiv.org/abs/2602.07822. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07822.MainGeneratingFunction
public import TauCeti.RingTheory.MvPowerSeries.Primitive.Basic

import Mathlib.RingTheory.MvPowerSeries.Inverse
import TauCeti.RingTheory.MvPowerSeries.Derivative

/-!
# Integral Family of Generating Functions for Reciprocal Binomial Coefficients

Formalization of Section 3.3 (lines 392--535) of Dmitry Kruchinin and Vladimir Kruchinin, *"A
Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications"*
(`arXiv:2602.07822`, `ReciprecalBinomial_26_AAM_v3_engl.tex`), covering:
1. Formal division `divX` by the first variable $x = X_0$ on bivariate formal power series;
2. The single-primitive generating function $I(x, y) = \int A(x, y)\,dx$ (line 412);
3. The double-primitive dilogarithmic generating function $J(x, y) = \iint A(x, y)\,dx\,dy$
   (line 442);
4. The $y$-primitive generating function $K(x, y) = \partial_x J(x, y) = \int A(x, y)\,dy$
   (lines 476--480);
5. The 12 parity modifications $I_1, \dots, I_4, J_1, \dots, J_4, K_1, \dots, K_4$ obtained by
   extracting even and odd rows/columns (with the shifted odd extractions `oddRowExtract` and
   `oddColExtract`);
6. Summary Table 1 covering all 20 cells across `(A, I, J, K)` and rows `0..4`,
   together with explicit coefficient counterexamples (Erratum 2) for the unshifted odd-extraction
   formulas printed for $I_3, I_4, J_3, J_4, K_3, K_4$.

## Main declarations

- **Formal division by $x$**: `Papers.arxiv_2602_07822.divX`, `divX_def`, `bivCoeff_divX`,
  `X_zero_mul_divX_eq`, `divX_X_zero_mul`, `divX_add`, `divX_sub`, `divX_neg`.
- **Integral generating functions (Section 3.3)**:
  `Papers.arxiv_2602_07822.genFunI`, `genFunI_def`, `genFunI_eq_neg_div`,
  `pderiv_zero_genFunI`, `genFunI_eq_primitive`, `bivCoeff_genFunI`,
  `Papers.arxiv_2602_07822.genFunJ`, `genFunJ_def`, `pderiv_one_genFunJ`,
  `genFunJ_eq_primitive`, `bivCoeff_genFunJ`,
  `Papers.arxiv_2602_07822.genFunK`, `genFunK_def`, `genFunK_eq_pderiv_zero_genFunJ`,
  `pderiv_one_genFunK`, `genFunK_eq_primitive`, `bivCoeff_genFunK`.
- **Parity modifications**: `genFunI₁`..`genFunI₄`, `genFunJ₁`..`genFunJ₄`,
  `genFunK₁`..`genFunK₄`, together with `*_def`, `bivCoeff_*`, and `*_subst_sq`.
- **Summary Table 1 and Erratum 2 disproofs**: `table1_coefficients`,
  `erratum_printed_I3_coeff`, `erratum_printed_I4_coeff`, `erratum_printed_J3_coeff`,
  `erratum_printed_J4_coeff`, `erratum_printed_K3_coeff`, `erratum_printed_K4_coeff`.

## Formalization Notes

- Lines 430--433, 461--464, 494--497 (Erratum 2): as in Section 3.2, the printed unshifted
  expressions $(F(\sqrt{x}, y) - F(-\sqrt{x}, y)) / (2\sqrt{x})$ and
  $(F(x, \sqrt{y}) - F(x, -\sqrt{y})) / (2\sqrt{y})$ produce zero-based odd slices
  (`oddRowZeroBasedExtract` and `oddColZeroBasedExtract`) rather than the 1-based shifted
  coefficients $\frac{1}{(2n - 1)\binom{2n - 2}{m}}$, etc., claimed alongside them; disproved for
  $I_3, I_4, J_3, J_4, K_3, K_4$ by `erratum_printed_I3_coeff`..`erratum_printed_K4_coeff`.
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2602_07822

/-! ### Formal Division by `X 0` and Algebraic / Differential Helpers -/

section DivXAndHelpers

/-- Formal division by $x = X_0$ on bivariate formal power series: shifts the `X 0`-exponent
down by `1`, sending $\sum_{n, m} c_{n, m} x^n y^m$ to $\sum_{n, m} c_{n + 1, m} x^n y^m$. -/
noncomputable def divX {R : Type*} [Semiring R] (f : MvPowerSeries (Fin 2) R) :
    MvPowerSeries (Fin 2) R :=
  mkBiv fun n m ↦ bivCoeff (n + 1) m f

/-- Definitional unfolding of `Papers.arxiv_2602_07822.divX`. -/
theorem divX_def {R : Type*} [Semiring R] (f : MvPowerSeries (Fin 2) R) :
    divX f = mkBiv fun n m ↦ bivCoeff (n + 1) m f := by rfl

@[simp]
theorem bivCoeff_divX {R : Type*} [Semiring R] (n m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff n m (divX f) = bivCoeff (n + 1) m f := by
  rw [divX_def, bivCoeff_mkBiv]

/-- When `f` has no `X 0`-free terms (`∀ m, bivCoeff 0 m f = 0`), multiplying `divX f` by `X 0`
recovers `f`. -/
theorem X_zero_mul_divX_eq {R : Type*} [Semiring R] {f : MvPowerSeries (Fin 2) R}
    (hf : ∀ m, bivCoeff 0 m f = 0) :
    MvPowerSeries.X 0 * divX f = f := by
  refine bivExt fun n m ↦ ?_
  cases n with
  | zero => rw [bivCoeff_zero_X_zero_mul, hf]
  | succ k => rw [bivCoeff_X_zero_mul, bivCoeff_divX]

/-- Formal division by `X 0` cancels left multiplication by `X 0`. -/
@[simp]
theorem divX_X_zero_mul {R : Type*} [Semiring R] (f : MvPowerSeries (Fin 2) R) :
    divX (MvPowerSeries.X 0 * f) = f := by
  refine bivExt fun n m ↦ ?_
  rw [bivCoeff_divX, bivCoeff_X_zero_mul]

/-- Additivity of `divX`. -/
theorem divX_add {R : Type*} [Semiring R] (f g : MvPowerSeries (Fin 2) R) :
    divX (f + g) = divX f + divX g := by
  refine bivExt fun n m ↦ ?_
  rw [bivCoeff_divX, bivCoeff_add, bivCoeff_add, bivCoeff_divX, bivCoeff_divX]

/-- Subtraction law for `divX`. -/
theorem divX_sub {R : Type*} [Ring R] (f g : MvPowerSeries (Fin 2) R) :
    divX (f - g) = divX f - divX g := by
  refine bivExt fun n m ↦ ?_
  rw [bivCoeff_divX, bivCoeff_sub, bivCoeff_sub, bivCoeff_divX, bivCoeff_divX]

/-- Negation law for `divX`. -/
theorem divX_neg {R : Type*} [Ring R] (f : MvPowerSeries (Fin 2) R) :
    divX (-f) = -divX f := by
  refine bivExt fun n m ↦ ?_
  rw [bivCoeff_divX, bivCoeff_neg, bivCoeff_neg, bivCoeff_divX]

private lemma ring_inverse_neg {R : Type*} [CommRing R] {u : R} (hu : IsUnit u) :
    Ring.inverse (-u) = -Ring.inverse u := by
  have h : (-u) * (-Ring.inverse u) = 1 := by
    rw [neg_mul_neg, Ring.mul_inverse_cancel u hu]
  exact hu.neg.mul_left_cancel ((Ring.mul_inverse_cancel (-u) hu.neg).trans h.symm)

private lemma ring_inverse_sq {R : Type*} [CommRing R] {u : R} (hu : IsUnit u) :
    (Ring.inverse u) ^ 2 = Ring.inverse (u ^ 2) := by
  rw [sq, sq, Ring.inverse_mul (Or.inl hu)]

private lemma pderiv_ringInverse {R : Type*} [CommRing R]
    {u : MvPowerSeries (Fin 2) R} (hu : IsUnit u) (i : Fin 2) :
    MvPowerSeries.pderiv i (Ring.inverse u) =
      -(Ring.inverse u) ^ 2 * MvPowerSeries.pderiv i u :=
  (MvPowerSeries.pderiv i).leibniz_of_mul_eq_one (Ring.inverse_mul_cancel u hu)

private lemma pderiv_comm {R : Type*} [CommSemiring R] (i j : Fin 2)
    (f : MvPowerSeries (Fin 2) R) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j f) =
      MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f) := by
  ext d
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv,
    MvPowerSeries.coeff_pderiv, add_right_comm d (Finsupp.single i 1) (Finsupp.single j 1)]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij)]
    ring

private lemma bivCoeff_zero_left_mul_of_left {R : Type*} [Semiring R]
    {f g : MvPowerSeries (Fin 2) R} (hf : ∀ m, bivCoeff 0 m f = 0) (m : ℕ) :
    bivCoeff 0 m (f * g) = 0 := by
  rw [bivCoeff_mul]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [Finset.mem_range] at *
  have hi : i = 0 := by omega
  subst hi
  rw [hf j, zero_mul]

private lemma bivCoeff_zero_right_mul_of_left {R : Type*} [Semiring R]
    {f g : MvPowerSeries (Fin 2) R} (hf : ∀ n, bivCoeff n 0 f = 0) (n : ℕ) :
    bivCoeff n 0 (f * g) = 0 := by
  rw [bivCoeff_mul]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [Finset.mem_range] at *
  have hj : j = 0 := by omega
  subst hj
  rw [hf i, zero_mul]

private lemma bivCoeff_zero_left_formalLog_one_sub_X_zero_mul (u : MvPowerSeries (Fin 2) ℚ)
    (m : ℕ) :
    bivCoeff 0 m (MvPowerSeries.formalLog (1 - MvPowerSeries.X 0 * u)) = 0 := by
  rw [MvPowerSeries.formalLog_def, sub_sub_cancel_left]
  have h0 : MvPowerSeries.constantCoeff (-(MvPowerSeries.X 0 * u)) = 0 := by simp
  rw [bivCoeff_subst_powerSeries _ h0 0 m]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  cases k with
  | zero =>
    rw [PowerSeries.coeff_log, ite_eq_left rfl, zero_mul]
  | succ r =>
    have hmul : (-(MvPowerSeries.X 0 * u)) ^ (r + 1) =
        MvPowerSeries.X 0 * (MvPowerSeries.X 0 ^ r * (-u) ^ (r + 1)) := by
      rw [show -(MvPowerSeries.X 0 * u) = MvPowerSeries.X 0 * (-u) by ring, mul_pow,
        pow_succ']
      ring
    rw [hmul, bivCoeff_zero_X_zero_mul, mul_zero]

private lemma subst_logOf_one_sub_X {u : MvPowerSeries (Fin 2) ℚ}
    (hu : MvPowerSeries.constantCoeff u = 0) :
    (PowerSeries.logOf (1 - PowerSeries.X : PowerSeries ℚ)).subst u =
      MvPowerSeries.formalLog (1 - u) := by
  have hsX : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hsu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu
  have hsub : (-PowerSeries.X : PowerSeries ℚ).subst u = -u := by
    rw [← PowerSeries.coe_substAlgHom hsu, map_neg, PowerSeries.coe_substAlgHom hsu,
      PowerSeries.subst_X hsu]
  rw [PowerSeries.logOf_eq, sub_sub_cancel_left,
    PowerSeries.subst_comp_subst_apply hsX hsu, hsub, MvPowerSeries.formalLog_def,
    sub_sub_cancel_left]

end DivXAndHelpers

/-! ### Generating Function `I(x, y)` (Section 3.3, line 412) -/

section GenFunI

/-- The single-integral generating function $I(x, y) = \int A(x, y)\,dx$ (line 412):
$I(x, y) = \frac{\log(1 - x + (x^2 - x)y)}{(x - 1)y - 1}$. -/
noncomputable def genFunI : MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.formalLog
      (1 - MvPowerSeries.X 0 + (MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 0) * MvPowerSeries.X 1) *
    Ring.inverse ((MvPowerSeries.X 0 - 1) * MvPowerSeries.X 1 - 1)

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunI`. -/
theorem genFunI_def :
    genFunI =
      MvPowerSeries.formalLog
          (1 - MvPowerSeries.X 0 +
            (MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 0) * MvPowerSeries.X 1) *
        Ring.inverse ((MvPowerSeries.X 0 - 1) * MvPowerSeries.X 1 - 1) := by rfl

/-- Factored negative-denominator form of `genFunI`:
$I(x, y) = -\frac{\log((1 - x)(1 - xy))}{1 + y - xy}$. -/
theorem genFunI_eq_neg_div :
    genFunI =
      -MvPowerSeries.formalLog
          ((1 - MvPowerSeries.X 0) * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)) *
        Ring.inverse (1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) := by
  rw [genFunI_def,
    show (1 - MvPowerSeries.X 0 +
        (MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 0) * MvPowerSeries.X 1 :
          MvPowerSeries (Fin 2) ℚ) =
      (1 - MvPowerSeries.X 0) * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) by ring,
    show ((MvPowerSeries.X 0 - 1) * MvPowerSeries.X 1 - 1 : MvPowerSeries (Fin 2) ℚ) =
      -(1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) by ring,
    ring_inverse_neg isUnit_one_add_X_one_sub_mul]
  ring

private lemma pderiv_zero_genFunI_ring_step {R : Type*} [CommRing R]
    (x y inv1 inv3 inv3sq inv23 L dL : R)
    (h1 : (1 - x) * inv1 = 1)
    (h3 : (1 + y - x * y) * inv3 = 1)
    (h3sq : (1 + y - x * y) ^ 2 * inv3sq = 1)
    (h23 : ((1 - x * y) * (1 + y - x * y)) * inv23 = 1)
    (hsq : inv3 ^ 2 = inv3sq)
    (hdL : ((1 - x) * (1 - x * y)) * dL = -(1 + y - 2 * x * y)) :
    (1 - x) * (1 - x * y) * (1 + y - x * y) ^ 2 *
        (-dL * inv3 - L * (inv3 ^ 2 * y)) =
      (1 - x) * (1 - x * y) * (1 + y - x * y) ^ 2 *
        (-(y * L) * inv3sq + (x * y ^ 2) * inv23 + inv1) := by
  let d1 := 1 - x
  let d2 := 1 - x * y
  let d3 := 1 + y - x * y
  have hlhs : d1 * d2 * d3 ^ 2 * (-dL * inv3 - L * (inv3 ^ 2 * y)) =
      -(d3 * (d1 * d2 * dL) * (d3 * inv3)) - d1 * d2 * (y * L) * (d3 ^ 2 * inv3 ^ 2) := by
    dsimp only [d1, d2, d3]
    ring
  have hrhs : d1 * d2 * d3 ^ 2 * (-(y * L) * inv3sq + (x * y ^ 2) * inv23 + inv1) =
      -(d1 * d2 * (y * L) * (d3 ^ 2 * inv3sq)) + d1 * d3 * (x * y ^ 2) * ((d2 * d3) * inv23) +
        d2 * d3 ^ 2 * (d1 * inv1) := by
    dsimp only [d1, d2, d3]
    ring
  rw [hlhs, hrhs, hdL, h3, hsq, h3sq, h23, h1]
  dsimp only [d1, d2, d3]
  ring

/-- Partial differentiation identity $\partial_x I(x, y) = A(x, y)$. -/
theorem pderiv_zero_genFunI : MvPowerSeries.pderiv 0 genFunI = genFunA := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let d1 : MvPowerSeries (Fin 2) ℚ := 1 - x
  let d2 : MvPowerSeries (Fin 2) ℚ := 1 - x * y
  let d3 : MvPowerSeries (Fin 2) ℚ := 1 + y - x * y
  have hu1 : IsUnit d1 := isUnit_one_sub_X_zero
  have hu2 : IsUnit d2 := isUnit_one_sub_X_zero_mul_X_one
  have hu3 : IsUnit d3 := isUnit_one_add_X_one_sub_mul
  have hu : IsUnit (d1 * d2 * d3 ^ 2) := (hu1.mul hu2).mul (hu3.pow 2)
  have h1 : d1 * Ring.inverse d1 = 1 := Ring.mul_inverse_cancel d1 hu1
  have h3 : d3 * Ring.inverse d3 = 1 := Ring.mul_inverse_cancel d3 hu3
  have h3sq : d3 ^ 2 * Ring.inverse (d3 ^ 2) = 1 := Ring.mul_inverse_cancel _ (hu3.pow 2)
  have h23 : (d2 * d3) * Ring.inverse (d2 * d3) = 1 := Ring.mul_inverse_cancel _ (hu2.mul hu3)
  have hsq : (Ring.inverse d3) ^ 2 = Ring.inverse (d3 ^ 2) := ring_inverse_sq hu3
  have hcc : MvPowerSeries.constantCoeff (d1 * d2) = 1 := by simp [d1, d2, x, y]
  have hd12 : MvPowerSeries.pderiv 0 (d1 * d2) = -(1 + y - 2 * x * y) := by
    have hpd1 : MvPowerSeries.pderiv 0 d1 = -1 := by simp [d1, x]
    have hpd2 : MvPowerSeries.pderiv 0 d2 = -y := by
      simp [d2, x, y, Derivation.leibniz, smul_eq_mul]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpd1, hpd2]
    dsimp only [d1, d2, x, y]; ring
  have hdL : (d1 * d2) * MvPowerSeries.pderiv 0 (MvPowerSeries.formalLog (d1 * d2)) =
      -(1 + y - 2 * x * y) := by
    rw [MvPowerSeries.mul_pderiv_formalLog hcc, hd12]
  have hpd3 : MvPowerSeries.pderiv 0 d3 = -y := by
    simp [d3, x, y, Derivation.leibniz, smul_eq_mul]
  have hpI : MvPowerSeries.pderiv 0 genFunI =
      -MvPowerSeries.pderiv 0 (MvPowerSeries.formalLog (d1 * d2)) * Ring.inverse d3 -
        MvPowerSeries.formalLog (d1 * d2) * ((Ring.inverse d3) ^ 2 * y) := by
    rw [genFunI_eq_neg_div]
    change MvPowerSeries.pderiv 0 (-MvPowerSeries.formalLog (d1 * d2) * Ring.inverse d3) = _
    rw [Derivation.leibniz, map_neg, smul_eq_mul, smul_eq_mul, pderiv_ringInverse hu3 0, hpd3]
    ring
  have hring := pderiv_zero_genFunI_ring_step x y (Ring.inverse d1) (Ring.inverse d3)
    (Ring.inverse (d3 ^ 2)) (Ring.inverse (d2 * d3)) (MvPowerSeries.formalLog (d1 * d2))
    (MvPowerSeries.pderiv 0 (MvPowerSeries.formalLog (d1 * d2))) h1 h3 h3sq h23 hsq hdL
  rw [← hpI, ← genFunA_def] at hring
  exact hu.mul_left_cancel hring

/-- Termwise primitive representation $I(x, y) = \int A(x, y)\,dX_0$. -/
theorem genFunI_eq_primitive : genFunI = MvPowerSeries.primitive 0 genFunA := by
  rw [MvPowerSeries.eq_primitive_iff]
  refine ⟨pderiv_zero_genFunI, fun d hd ↦ ?_⟩
  rw [eq_bivIdx d, hd, ← bivCoeff_def, genFunI_eq_neg_div]
  have hlog : ∀ m, bivCoeff 0 m (-MvPowerSeries.formalLog
      ((1 - MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) *
        (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1))) = 0 := by
    intro m
    have hfac : ((1 - MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) *
        (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)) =
        (1 - MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1) :
          MvPowerSeries (Fin 2) ℚ) := by ring
    rw [bivCoeff_neg, hfac, bivCoeff_zero_left_formalLog_one_sub_X_zero_mul, neg_zero]
  exact bivCoeff_zero_left_mul_of_left hlog (d 1)

/-- Exact coefficient formula for $I(x, y)$:
$[x^n y^m] I(x, y) = \frac{1}{n \binom{n - 1}{m}}$ for $n \ge 1$, and $0$ for $n = 0$. -/
@[simp, grind =]
theorem bivCoeff_genFunI (n m : ℕ) :
    bivCoeff n m genFunI = if n = 0 then 0 else (n : ℚ)⁻¹ * recipBinom (n - 1) m := by
  rw [genFunI_eq_primitive]
  cases n with
  | zero => simp [bivCoeff_primitive_zero_left]
  | succ k =>
    rw [bivCoeff_primitive_zero_succ, smul_eq_mul, bivCoeff_genFunA]
    simp [Nat.cast_add_one]

end GenFunI

/-! ### Generating Function `J(x, y)` (Section 3.3, line 442) -/

section GenFunJ

/-- The double-integral generating function $J(x, y) = \iint A(x, y)\,dx\,dy$ (line 442):
$J(x, y) = \frac{\mathrm{Li}_2(x(1 + (1 - x)y)) - \mathrm{Li}_2(x)}{1 - x}$. -/
noncomputable def genFunJ : MvPowerSeries (Fin 2) ℚ :=
  ((dilogSeries ℚ).subst (MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1)) -
      (dilogSeries ℚ).subst (MvPowerSeries.X 0)) *
    Ring.inverse (1 - MvPowerSeries.X 0)

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunJ`. -/
theorem genFunJ_def :
    genFunJ =
      ((dilogSeries ℚ).subst
            (MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1)) -
          (dilogSeries ℚ).subst (MvPowerSeries.X 0)) *
        Ring.inverse (1 - MvPowerSeries.X 0) := by rfl

/-- Partial differentiation identity $\partial_y J(x, y) = I(x, y)$. -/
theorem pderiv_one_genFunJ : MvPowerSeries.pderiv 1 genFunJ = genFunI := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let u : MvPowerSeries (Fin 2) ℚ := x * (1 + (1 - x) * y)
  let d1 : MvPowerSeries (Fin 2) ℚ := 1 - x
  let d3 : MvPowerSeries (Fin 2) ℚ := 1 + y - x * y
  have hu1 : IsUnit d1 := isUnit_one_sub_X_zero
  have hu3 : IsUnit d3 := isUnit_one_add_X_one_sub_mul
  have hu0 : MvPowerSeries.constantCoeff u = 0 := by simp [u, x, y]
  have hsu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu0
  have hsx : PowerSeries.HasSubst x := PowerSeries.HasSubst.X 0
  have hpu : MvPowerSeries.pderiv 1 u = x * d1 := by
    have hp1 : MvPowerSeries.pderiv 1 (1 + (1 - x) * y) = d1 := by
      simp [d1, x, y, Derivation.leibniz, smul_eq_mul]
    have hp0 : MvPowerSeries.pderiv 1 x = 0 := MvPowerSeries.pderiv_X_of_ne (by decide)
    rw [show u = x * (1 + (1 - x) * y) from rfl, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hp1, hp0, mul_zero, add_zero]
  have hpx : MvPowerSeries.pderiv 1 ((dilogSeries ℚ).subst x) = 0 := by
    rw [PowerSeries.pderiv_subst hsx, MvPowerSeries.pderiv_X_of_ne (by decide), mul_zero]
  have hpinv : MvPowerSeries.pderiv 1 (Ring.inverse d1) = 0 := by
    have hpd1 : MvPowerSeries.pderiv 1 d1 = 0 := by
      rw [show d1 = 1 - x from rfl, map_sub, MvPowerSeries.pderiv_one,
        MvPowerSeries.pderiv_X_of_ne (by decide), sub_zero]
    rw [pderiv_ringInverse hu1 1, hpd1, mul_zero]
  have hpJ : MvPowerSeries.pderiv 1 genFunJ = (d⁄dX (dilogSeries ℚ)).subst u * x := by
    rw [genFunJ_def]
    change MvPowerSeries.pderiv 1
      (((dilogSeries ℚ).subst u - (dilogSeries ℚ).subst x) * Ring.inverse d1) = _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpinv, mul_zero, zero_add,
      map_sub, PowerSeries.pderiv_subst hsu, hpx, sub_zero, hpu]
    calc
      Ring.inverse d1 * ((d⁄dX (dilogSeries ℚ)).subst u * (x * d1))
        = ((d⁄dX (dilogSeries ℚ)).subst u * x) * (d1 * Ring.inverse d1) := by ring
      _ = (d⁄dX (dilogSeries ℚ)).subst u * x := by rw [Ring.mul_inverse_cancel d1 hu1, mul_one]
  have hd3u : d3 * x = u := by dsimp only [d3, u]; ring
  have h1u : 1 - u = (1 - x) * (1 - x * y) := by dsimp only [u]; ring
  have hdilog := congrArg (PowerSeries.substAlgHom hsu) (X_mul_derivative_dilogSeries ℚ)
  simp only [PowerSeries.coe_substAlgHom, map_mul, map_neg, PowerSeries.subst_X hsu,
    subst_logOf_one_sub_X hu0] at hdilog
  refine hu3.mul_left_cancel ?_
  calc
    d3 * MvPowerSeries.pderiv 1 genFunJ
      = (d3 * x) * (d⁄dX (dilogSeries ℚ)).subst u := by rw [hpJ]; ring
    _ = u * (d⁄dX (dilogSeries ℚ)).subst u := by rw [hd3u]
    _ = -MvPowerSeries.formalLog (1 - u) := hdilog
    _ = -MvPowerSeries.formalLog ((1 - x) * (1 - x * y)) := by rw [h1u]
    _ = d3 * genFunI := by
        rw [genFunI_eq_neg_div]
        change _ = d3 * (-MvPowerSeries.formalLog ((1 - x) * (1 - x * y)) * Ring.inverse d3)
        rw [← mul_assoc, mul_comm d3 _, mul_assoc, Ring.mul_inverse_cancel d3 hu3, mul_one]

/-- Termwise primitive representation $J(x, y) = \int I(x, y)\,dX_1$. -/
theorem genFunJ_eq_primitive : genFunJ = MvPowerSeries.primitive 1 genFunI := by
  rw [MvPowerSeries.eq_primitive_iff]
  refine ⟨pderiv_one_genFunJ, fun d hd ↦ ?_⟩
  rw [eq_bivIdx d, hd, ← bivCoeff_def, genFunJ_def]
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let u : MvPowerSeries (Fin 2) ℚ := x * (1 + (1 - x) * y)
  have hu0 : MvPowerSeries.constantCoeff u = 0 := by simp [u, x, y]
  have hx0 : MvPowerSeries.constantCoeff x = 0 := by simp [x]
  have hnum : ∀ n, bivCoeff n 0 ((dilogSeries ℚ).subst u - (dilogSeries ℚ).subst x) = 0 := by
    intro n
    rw [bivCoeff_sub, bivCoeff_subst_powerSeries _ hu0 n 0,
      bivCoeff_subst_powerSeries _ hx0 n 0, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← mul_sub, ← bivCoeff_sub]
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow u x k
    have hux : u - x = y * (x * (1 - x)) := by dsimp only [u]; ring
    rw [hq, hux, mul_assoc]
    change _ * bivCoeff n 0 (MvPowerSeries.X 1 * _) = 0
    rw [bivCoeff_zero_X_one_mul, mul_zero]
  exact bivCoeff_zero_right_mul_of_left hnum (d 0)

/-- Exact coefficient formula for $J(x, y)$:
$[x^n y^m] J(x, y) = \frac{1}{n m \binom{n - 1}{m - 1}}$ for $n, m \ge 1$, and $0$ otherwise. -/
@[simp, grind =]
theorem bivCoeff_genFunJ (n m : ℕ) :
    bivCoeff n m genFunJ =
      if n = 0 ∨ m = 0 then 0 else (n * m : ℚ)⁻¹ * recipBinom (n - 1) (m - 1) := by
  rw [genFunJ_eq_primitive]
  cases m with
  | zero => simp [bivCoeff_primitive_one_left]
  | succ r =>
    rw [bivCoeff_primitive_one_succ, smul_eq_mul, bivCoeff_genFunI]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [mul_inv_rev]
      push_cast
      ring

end GenFunJ

/-! ### Generating Function `K(x, y)` (Section 3.3, lines 476--480) -/

section GenFunK

/-- The mixed generating function $K(x, y) = \partial_x J(x, y) = \int A(x, y)\,dy$
(lines 476--480). -/
noncomputable def genFunK : MvPowerSeries (Fin 2) ℚ :=
  Ring.inverse (1 - MvPowerSeries.X 0) *
      (divX (MvPowerSeries.formalLog (1 - MvPowerSeries.X 0)) -
        (1 + (1 - 2 * MvPowerSeries.X 0) * MvPowerSeries.X 1) *
          Ring.inverse (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1) *
          divX
            (MvPowerSeries.formalLog
              (1 - MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1)))) +
    ((dilogSeries ℚ).subst
          (MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1)) -
        (dilogSeries ℚ).subst (MvPowerSeries.X 0)) *
      Ring.inverse ((1 - MvPowerSeries.X 0) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunK`. -/
theorem genFunK_def :
    genFunK =
      Ring.inverse (1 - MvPowerSeries.X 0) *
          (divX (MvPowerSeries.formalLog (1 - MvPowerSeries.X 0)) -
            (1 + (1 - 2 * MvPowerSeries.X 0) * MvPowerSeries.X 1) *
              Ring.inverse (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1) *
              divX
                (MvPowerSeries.formalLog
                  (1 -
                    MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1)))) +
        ((dilogSeries ℚ).subst
              (MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1)) -
            (dilogSeries ℚ).subst (MvPowerSeries.X 0)) *
          Ring.inverse ((1 - MvPowerSeries.X 0) ^ 2) := by rfl

/-- Explicit differential identity $K(x, y) = \partial_x J(x, y)$ (lines 472--480). -/
theorem genFunK_eq_pderiv_zero_genFunJ : genFunK = MvPowerSeries.pderiv 0 genFunJ := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let w : MvPowerSeries (Fin 2) ℚ := 1 + (1 - x) * y
  let u : MvPowerSeries (Fin 2) ℚ := x * w
  have hu1 : IsUnit (1 - x) := isUnit_one_sub_X_zero
  have huw : IsUnit w := by
    rw [show w = 1 + y - x * y by dsimp only [w]; ring]
    exact isUnit_one_add_X_one_sub_mul
  have hx0 : MvPowerSeries.constantCoeff x = 0 := by simp [x]
  have hu0 : MvPowerSeries.constantCoeff u = 0 := by simp [u, x]
  have hsx : PowerSeries.HasSubst x := PowerSeries.HasSubst.X 0
  have hsu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu0
  have hxdiv : x * divX (MvPowerSeries.formalLog (1 - x)) = MvPowerSeries.formalLog (1 - x) :=
    X_zero_mul_divX_eq fun m ↦ by
      rw [show (1 - x : MvPowerSeries (Fin 2) ℚ) = 1 - x * 1 by ring]
      exact bivCoeff_zero_left_formalLog_one_sub_X_zero_mul 1 m
  have hdlog_x : x * (d⁄dX (dilogSeries ℚ)).subst x =
      x * (-divX (MvPowerSeries.formalLog (1 - x))) := by
    have h := congrArg (PowerSeries.substAlgHom hsx) (X_mul_derivative_dilogSeries ℚ)
    simp only [PowerSeries.coe_substAlgHom, map_mul, map_neg, PowerSeries.subst_X hsx,
      subst_logOf_one_sub_X hx0] at h
    rw [h]
    nth_rw 1 [← hxdiv]
    ring
  have hderiv_x : (d⁄dX (dilogSeries ℚ)).subst x = -divX (MvPowerSeries.formalLog (1 - x)) := by
    have h := congrArg divX hdlog_x
    rwa [divX_X_zero_mul, divX_X_zero_mul] at h
  have hudiv : x * divX (MvPowerSeries.formalLog (1 - u)) = MvPowerSeries.formalLog (1 - u) :=
    X_zero_mul_divX_eq fun m ↦ bivCoeff_zero_left_formalLog_one_sub_X_zero_mul w m
  have hdlog_u : x * (w * (d⁄dX (dilogSeries ℚ)).subst u) =
      x * (-divX (MvPowerSeries.formalLog (1 - u))) := by
    have h := congrArg (PowerSeries.substAlgHom hsu) (X_mul_derivative_dilogSeries ℚ)
    simp only [PowerSeries.coe_substAlgHom, map_mul, map_neg, PowerSeries.subst_X hsu,
      subst_logOf_one_sub_X hu0] at h
    rw [show x * (w * (d⁄dX (dilogSeries ℚ)).subst u) =
        u * (d⁄dX (dilogSeries ℚ)).subst u by dsimp only [u]; ring, h]
    nth_rw 1 [← hudiv]
    ring
  have hderiv_u : (d⁄dX (dilogSeries ℚ)).subst u =
      -Ring.inverse w * divX (MvPowerSeries.formalLog (1 - u)) := by
    have h := congrArg divX hdlog_u
    rw [divX_X_zero_mul, divX_X_zero_mul] at h
    calc
      (d⁄dX (dilogSeries ℚ)).subst u
        = Ring.inverse w * (w * (d⁄dX (dilogSeries ℚ)).subst u) := by
            rw [← mul_assoc, Ring.inverse_mul_cancel w huw, one_mul]
      _ = Ring.inverse w * (-divX (MvPowerSeries.formalLog (1 - u))) := by rw [h]
      _ = -Ring.inverse w * divX (MvPowerSeries.formalLog (1 - u)) := by ring
  have hpu : MvPowerSeries.pderiv 0 u = 1 + (1 - 2 * x) * y := by
    have hpw : MvPowerSeries.pderiv 0 w = -y := by
      simp [w, x, y, Derivation.leibniz, smul_eq_mul]
    change MvPowerSeries.pderiv 0 (x * w) = _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpw, MvPowerSeries.pderiv_X_self, mul_one]
    dsimp only [w]; ring
  have hpinv : MvPowerSeries.pderiv 0 (Ring.inverse (1 - x)) = Ring.inverse ((1 - x) ^ 2) := by
    have hpd1 : MvPowerSeries.pderiv 0 (1 - x) = -1 := by
      rw [map_sub, MvPowerSeries.pderiv_one, show x = MvPowerSeries.X 0 from rfl,
        MvPowerSeries.pderiv_X_self, zero_sub]
    rw [pderiv_ringInverse hu1 0, hpd1, ← ring_inverse_sq hu1]
    ring
  symm
  rw [genFunJ_def]
  change MvPowerSeries.pderiv 0
    (((dilogSeries ℚ).subst u - (dilogSeries ℚ).subst x) * Ring.inverse (1 - x)) = genFunK
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpinv, map_sub, PowerSeries.pderiv_subst hsu,
    PowerSeries.pderiv_subst hsx, MvPowerSeries.pderiv_X_self, mul_one, hpu, hderiv_u, hderiv_x,
    genFunK_def]
  change _ = Ring.inverse (1 - x) *
      (divX (MvPowerSeries.formalLog (1 - x)) -
        (1 + (1 - 2 * x) * y) * Ring.inverse w * divX (MvPowerSeries.formalLog (1 - u))) +
    ((dilogSeries ℚ).subst u - (dilogSeries ℚ).subst x) * Ring.inverse ((1 - x) ^ 2)
  ring

/-- Partial differentiation identity $\partial_y K(x, y) = A(x, y)$. -/
theorem pderiv_one_genFunK : MvPowerSeries.pderiv 1 genFunK = genFunA := by
  rw [genFunK_eq_pderiv_zero_genFunJ, pderiv_comm, pderiv_one_genFunJ, pderiv_zero_genFunI]

/-- Termwise primitive representation $K(x, y) = \int A(x, y)\,dX_1$. -/
theorem genFunK_eq_primitive : genFunK = MvPowerSeries.primitive 1 genFunA := by
  rw [MvPowerSeries.eq_primitive_iff]
  refine ⟨pderiv_one_genFunK, fun d hd ↦ ?_⟩
  rw [eq_bivIdx d, hd, ← bivCoeff_def, genFunK_eq_pderiv_zero_genFunJ, bivCoeff_pderiv_zero,
    bivCoeff_genFunJ]
  simp

/-- Exact coefficient formula for $K(x, y)$:
$[x^n y^m] K(x, y) = \frac{1}{m \binom{n}{m - 1}}$ for $m \ge 1$, and $0$ for $m = 0$. -/
@[simp, grind =]
theorem bivCoeff_genFunK (n m : ℕ) :
    bivCoeff n m genFunK = if m = 0 then 0 else (m : ℚ)⁻¹ * recipBinom n (m - 1) := by
  rw [genFunK_eq_primitive]
  cases m with
  | zero => simp [bivCoeff_primitive_one_left]
  | succ r =>
    rw [bivCoeff_primitive_one_succ, smul_eq_mul, bivCoeff_genFunA]
    simp [Nat.cast_add_one]

end GenFunK

/-! ### Parity Modifications `I₁..I₄`, `J₁..J₄`, `K₁..K₄` (Section 3.3) -/

section ParityModifications

/-- Even-row modification $I_1(x, y) = \frac{I(\sqrt{x}, y) + I(-\sqrt{x}, y)}{2}$ (line 426). -/
noncomputable def genFunI₁ : MvPowerSeries (Fin 2) ℚ := evenRowExtract genFunI

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunI₁`. -/
theorem genFunI₁_def : genFunI₁ = evenRowExtract genFunI := by rfl

@[simp, grind =]
theorem bivCoeff_genFunI₁ (n m : ℕ) :
    bivCoeff n m genFunI₁ =
      if n = 0 then 0 else (2 * (n : ℚ))⁻¹ * recipBinom (2 * n - 1) m := by
  rw [genFunI₁_def, bivCoeff_evenRowExtract, bivCoeff_genFunI]
  rcases n with _ | k <;> simp [Nat.cast_mul, Nat.cast_ofNat]

/-- Functional identity $I_1(x^2, y) = \frac{I(x, y) + I(-x, y)}{2}$ (line 426). -/
theorem genFunI₁_subst_sq :
    genFunI₁.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] =
      (1 / 2 : ℚ) • (genFunI + genFunI.subst ![-MvPowerSeries.X 0, MvPowerSeries.X 1]) :=
  evenRowExtract_subst_sq genFunI

/-- Even-column modification $I_2(x, y) = \frac{I(x, \sqrt{y}) + I(x, -\sqrt{y})}{2}$
(line 428). -/
noncomputable def genFunI₂ : MvPowerSeries (Fin 2) ℚ := evenColExtract genFunI

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunI₂`. -/
theorem genFunI₂_def : genFunI₂ = evenColExtract genFunI := by rfl

@[simp, grind =]
theorem bivCoeff_genFunI₂ (n m : ℕ) :
    bivCoeff n m genFunI₂ =
      if n = 0 then 0 else (n : ℚ)⁻¹ * recipBinom (n - 1) (2 * m) := by
  rw [genFunI₂_def, bivCoeff_evenColExtract, bivCoeff_genFunI]

/-- Functional identity $I_2(x, y^2) = \frac{I(x, y) + I(x, -y)}{2}$ (line 428). -/
theorem genFunI₂_subst_sq :
    genFunI₂.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] =
      (1 / 2 : ℚ) • (genFunI + genFunI.subst ![MvPowerSeries.X 0, -MvPowerSeries.X 1]) :=
  evenColExtract_subst_sq genFunI

/-- Shifted odd-row modification $I_3(x, y)$ (lines 430--431):
$I_3(x^2, y) = x \cdot \frac{I(x, y) - I(-x, y)}{2}$. -/
noncomputable def genFunI₃ : MvPowerSeries (Fin 2) ℚ := oddRowExtract genFunI

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunI₃`. -/
theorem genFunI₃_def : genFunI₃ = oddRowExtract genFunI := by rfl

@[simp, grind =]
theorem bivCoeff_genFunI₃ (n m : ℕ) :
    bivCoeff n m genFunI₃ =
      if n = 0 then 0 else (2 * (n : ℚ) - 1)⁻¹ * recipBinom (2 * n - 2) m := by
  rw [genFunI₃_def, bivCoeff_oddRowExtract]
  rcases n with _ | k
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (Nat.succ_ne_zero k), bivCoeff_genFunI,
      ite_eq_right (by omega : 2 * (k + 1) - 1 ≠ 0),
      show 2 * (k + 1) - 1 - 1 = 2 * (k + 1) - 2 by omega,
      Nat.cast_sub (by omega : 1 ≤ 2 * (k + 1))]
    push_cast; rfl

/-- Shifted functional identity $I_3(x^2, y) = x \cdot \frac{I(x, y) - I(-x, y)}{2}$
(line 430). -/
theorem genFunI₃_subst_sq :
    genFunI₃.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] =
      MvPowerSeries.X 0 *
        ((1 / 2 : ℚ) • (genFunI - genFunI.subst ![-MvPowerSeries.X 0, MvPowerSeries.X 1])) :=
  oddRowExtract_subst_sq genFunI

/-- Shifted odd-column modification $I_4(x, y)$ (lines 432--433):
$I_4(x, y^2) = y \cdot \frac{I(x, y) - I(x, -y)}{2}$. -/
noncomputable def genFunI₄ : MvPowerSeries (Fin 2) ℚ := oddColExtract genFunI

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunI₄`. -/
theorem genFunI₄_def : genFunI₄ = oddColExtract genFunI := by rfl

@[simp, grind =]
theorem bivCoeff_genFunI₄ (n m : ℕ) :
    bivCoeff n m genFunI₄ =
      if n = 0 ∨ m = 0 then 0 else (n : ℚ)⁻¹ * recipBinom (n - 1) (2 * m - 1) := by
  rw [genFunI₄_def, bivCoeff_oddColExtract]
  rcases m with _ | r <;> rcases n with _ | k <;> simp [bivCoeff_genFunI]

/-- Shifted functional identity $I_4(x, y^2) = y \cdot \frac{I(x, y) - I(x, -y)}{2}$
(line 432). -/
theorem genFunI₄_subst_sq :
    genFunI₄.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] =
      MvPowerSeries.X 1 *
        ((1 / 2 : ℚ) • (genFunI - genFunI.subst ![MvPowerSeries.X 0, -MvPowerSeries.X 1])) :=
  oddColExtract_subst_sq genFunI

/-- Even-row modification $J_1(x, y) = \frac{J(\sqrt{x}, y) + J(-\sqrt{x}, y)}{2}$ (line 457). -/
noncomputable def genFunJ₁ : MvPowerSeries (Fin 2) ℚ := evenRowExtract genFunJ

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunJ₁`. -/
theorem genFunJ₁_def : genFunJ₁ = evenRowExtract genFunJ := by rfl

@[simp, grind =]
theorem bivCoeff_genFunJ₁ (n m : ℕ) :
    bivCoeff n m genFunJ₁ =
      if n = 0 ∨ m = 0 then 0 else (2 * (n : ℚ) * m)⁻¹ * recipBinom (2 * n - 1) (m - 1) := by
  rw [genFunJ₁_def, bivCoeff_evenRowExtract, bivCoeff_genFunJ]
  rcases n with _ | k <;> rcases m with _ | r <;> simp [mul_assoc]

/-- Functional identity $J_1(x^2, y) = \frac{J(x, y) + J(-x, y)}{2}$ (line 457). -/
theorem genFunJ₁_subst_sq :
    genFunJ₁.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] =
      (1 / 2 : ℚ) • (genFunJ + genFunJ.subst ![-MvPowerSeries.X 0, MvPowerSeries.X 1]) :=
  evenRowExtract_subst_sq genFunJ

/-- Even-column modification $J_2(x, y) = \frac{J(x, \sqrt{y}) + J(x, -\sqrt{y})}{2}$
(line 459). -/
noncomputable def genFunJ₂ : MvPowerSeries (Fin 2) ℚ := evenColExtract genFunJ

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunJ₂`. -/
theorem genFunJ₂_def : genFunJ₂ = evenColExtract genFunJ := by rfl

@[simp, grind =]
theorem bivCoeff_genFunJ₂ (n m : ℕ) :
    bivCoeff n m genFunJ₂ =
      if n = 0 ∨ m = 0 then 0 else ((n : ℚ) * (2 * m))⁻¹ * recipBinom (n - 1) (2 * m - 1) := by
  rw [genFunJ₂_def, bivCoeff_evenColExtract, bivCoeff_genFunJ]
  rcases m with _ | r <;> rcases n with _ | k <;> simp

/-- Functional identity $J_2(x, y^2) = \frac{J(x, y) + J(x, -y)}{2}$ (line 459). -/
theorem genFunJ₂_subst_sq :
    genFunJ₂.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] =
      (1 / 2 : ℚ) • (genFunJ + genFunJ.subst ![MvPowerSeries.X 0, -MvPowerSeries.X 1]) :=
  evenColExtract_subst_sq genFunJ

/-- Shifted odd-row modification $J_3(x, y)$ (lines 461--462):
$J_3(x^2, y) = x \cdot \frac{J(x, y) - J(-x, y)}{2}$. -/
noncomputable def genFunJ₃ : MvPowerSeries (Fin 2) ℚ := oddRowExtract genFunJ

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunJ₃`. -/
theorem genFunJ₃_def : genFunJ₃ = oddRowExtract genFunJ := by rfl

@[simp, grind =]
theorem bivCoeff_genFunJ₃ (n m : ℕ) :
    bivCoeff n m genFunJ₃ =
      if n = 0 ∨ m = 0 then 0
      else ((2 * (n : ℚ) - 1) * m)⁻¹ * recipBinom (2 * n - 2) (m - 1) := by
  rw [genFunJ₃_def, bivCoeff_oddRowExtract]
  rcases n with _ | k
  · simp
  · rcases m with _ | r
    · simp [bivCoeff_genFunJ]
    · rw [ite_eq_right (Nat.succ_ne_zero k), bivCoeff_genFunJ,
        ite_eq_right (by omega : ¬ (2 * (k + 1) - 1 = 0 ∨ r + 1 = 0)),
        ite_eq_right (by omega : ¬ (k + 1 = 0 ∨ r + 1 = 0)),
        show 2 * (k + 1) - 1 - 1 = 2 * (k + 1) - 2 by omega,
        Nat.cast_sub (by omega : 1 ≤ 2 * (k + 1))]
      push_cast; rfl

/-- Shifted functional identity $J_3(x^2, y) = x \cdot \frac{J(x, y) - J(-x, y)}{2}$
(line 461). -/
theorem genFunJ₃_subst_sq :
    genFunJ₃.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] =
      MvPowerSeries.X 0 *
        ((1 / 2 : ℚ) • (genFunJ - genFunJ.subst ![-MvPowerSeries.X 0, MvPowerSeries.X 1])) :=
  oddRowExtract_subst_sq genFunJ

/-- Shifted odd-column modification $J_4(x, y)$ (lines 463--464):
$J_4(x, y^2) = y \cdot \frac{J(x, y) - J(x, -y)}{2}$. -/
noncomputable def genFunJ₄ : MvPowerSeries (Fin 2) ℚ := oddColExtract genFunJ

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunJ₄`. -/
theorem genFunJ₄_def : genFunJ₄ = oddColExtract genFunJ := by rfl

@[simp, grind =]
theorem bivCoeff_genFunJ₄ (n m : ℕ) :
    bivCoeff n m genFunJ₄ =
      if n = 0 ∨ m = 0 then 0
      else ((n : ℚ) * (2 * m - 1))⁻¹ * recipBinom (n - 1) (2 * m - 2) := by
  rw [genFunJ₄_def, bivCoeff_oddColExtract]
  rcases m with _ | r
  · simp
  · rcases n with _ | k
    · simp [bivCoeff_genFunJ]
    · rw [ite_eq_right (Nat.succ_ne_zero r), bivCoeff_genFunJ,
        ite_eq_right (by omega : ¬ (k + 1 = 0 ∨ 2 * (r + 1) - 1 = 0)),
        ite_eq_right (by omega : ¬ (k + 1 = 0 ∨ r + 1 = 0)),
        show 2 * (r + 1) - 1 - 1 = 2 * (r + 1) - 2 by omega,
        Nat.cast_sub (by omega : 1 ≤ 2 * (r + 1))]
      push_cast; rfl

/-- Shifted functional identity $J_4(x, y^2) = y \cdot \frac{J(x, y) - J(x, -y)}{2}$
(line 463). -/
theorem genFunJ₄_subst_sq :
    genFunJ₄.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] =
      MvPowerSeries.X 1 *
        ((1 / 2 : ℚ) • (genFunJ - genFunJ.subst ![MvPowerSeries.X 0, -MvPowerSeries.X 1])) :=
  oddColExtract_subst_sq genFunJ

/-- Even-row modification $K_1(x, y) = \frac{K(\sqrt{x}, y) + K(-\sqrt{x}, y)}{2}$ (line 490). -/
noncomputable def genFunK₁ : MvPowerSeries (Fin 2) ℚ := evenRowExtract genFunK

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunK₁`. -/
theorem genFunK₁_def : genFunK₁ = evenRowExtract genFunK := by rfl

@[simp, grind =]
theorem bivCoeff_genFunK₁ (n m : ℕ) :
    bivCoeff n m genFunK₁ = if m = 0 then 0 else (m : ℚ)⁻¹ * recipBinom (2 * n) (m - 1) := by
  rw [genFunK₁_def, bivCoeff_evenRowExtract, bivCoeff_genFunK]

/-- Functional identity $K_1(x^2, y) = \frac{K(x, y) + K(-x, y)}{2}$ (line 490). -/
theorem genFunK₁_subst_sq :
    genFunK₁.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] =
      (1 / 2 : ℚ) • (genFunK + genFunK.subst ![-MvPowerSeries.X 0, MvPowerSeries.X 1]) :=
  evenRowExtract_subst_sq genFunK

/-- Even-column modification $K_2(x, y) = \frac{K(x, \sqrt{y}) + K(x, -\sqrt{y})}{2}$
(line 492). -/
noncomputable def genFunK₂ : MvPowerSeries (Fin 2) ℚ := evenColExtract genFunK

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunK₂`. -/
theorem genFunK₂_def : genFunK₂ = evenColExtract genFunK := by rfl

@[simp, grind =]
theorem bivCoeff_genFunK₂ (n m : ℕ) :
    bivCoeff n m genFunK₂ =
      if m = 0 then 0 else (2 * (m : ℚ))⁻¹ * recipBinom n (2 * m - 1) := by
  rw [genFunK₂_def, bivCoeff_evenColExtract, bivCoeff_genFunK]
  rcases m with _ | r <;> simp [Nat.cast_mul, Nat.cast_ofNat]

/-- Functional identity $K_2(x, y^2) = \frac{K(x, y) + K(x, -y)}{2}$ (line 492). -/
theorem genFunK₂_subst_sq :
    genFunK₂.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] =
      (1 / 2 : ℚ) • (genFunK + genFunK.subst ![MvPowerSeries.X 0, -MvPowerSeries.X 1]) :=
  evenColExtract_subst_sq genFunK

/-- Shifted odd-row modification $K_3(x, y)$ (lines 494--495):
$K_3(x^2, y) = x \cdot \frac{K(x, y) - K(-x, y)}{2}$. -/
noncomputable def genFunK₃ : MvPowerSeries (Fin 2) ℚ := oddRowExtract genFunK

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunK₃`. -/
theorem genFunK₃_def : genFunK₃ = oddRowExtract genFunK := by rfl

@[simp, grind =]
theorem bivCoeff_genFunK₃ (n m : ℕ) :
    bivCoeff n m genFunK₃ =
      if n = 0 ∨ m = 0 then 0 else (m : ℚ)⁻¹ * recipBinom (2 * n - 1) (m - 1) := by
  rw [genFunK₃_def, bivCoeff_oddRowExtract]
  rcases n with _ | k <;> rcases m with _ | r <;> simp [bivCoeff_genFunK]

/-- Shifted functional identity $K_3(x^2, y) = x \cdot \frac{K(x, y) - K(-x, y)}{2}$
(line 494). -/
theorem genFunK₃_subst_sq :
    genFunK₃.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] =
      MvPowerSeries.X 0 *
        ((1 / 2 : ℚ) • (genFunK - genFunK.subst ![-MvPowerSeries.X 0, MvPowerSeries.X 1])) :=
  oddRowExtract_subst_sq genFunK

/-- Shifted odd-column modification $K_4(x, y)$ (lines 496--497):
$K_4(x, y^2) = y \cdot \frac{K(x, y) - K(x, -y)}{2}$. -/
noncomputable def genFunK₄ : MvPowerSeries (Fin 2) ℚ := oddColExtract genFunK

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunK₄`. -/
theorem genFunK₄_def : genFunK₄ = oddColExtract genFunK := by rfl

@[simp, grind =]
theorem bivCoeff_genFunK₄ (n m : ℕ) :
    bivCoeff n m genFunK₄ =
      if m = 0 then 0 else (2 * (m : ℚ) - 1)⁻¹ * recipBinom n (2 * m - 2) := by
  rw [genFunK₄_def, bivCoeff_oddColExtract]
  rcases m with _ | r
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero r), ite_eq_right (Nat.succ_ne_zero r), bivCoeff_genFunK,
      ite_eq_right (by omega : 2 * (r + 1) - 1 ≠ 0),
      show 2 * (r + 1) - 1 - 1 = 2 * (r + 1) - 2 by omega,
      Nat.cast_sub (by omega : 1 ≤ 2 * (r + 1))]
    push_cast; rfl

/-- Shifted functional identity $K_4(x, y^2) = y \cdot \frac{K(x, y) - K(x, -y)}{2}$
(line 496). -/
theorem genFunK₄_subst_sq :
    genFunK₄.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] =
      MvPowerSeries.X 1 *
        ((1 / 2 : ℚ) • (genFunK - genFunK.subst ![MvPowerSeries.X 0, -MvPowerSeries.X 1])) :=
  oddColExtract_subst_sq genFunK

end ParityModifications

/-! ### Summary Table 1 and Erratum 2 Disproofs -/

section Table1AndErrata

/-- Coefficient of the even-row extraction of `genFunA`: `[x^n y^m] A₁ = binom(2n, m)⁻¹`. -/
theorem bivCoeff_evenRowExtract_genFunA (n m : ℕ) :
    bivCoeff n m (evenRowExtract genFunA) = recipBinom (2 * n) m := by
  rw [bivCoeff_evenRowExtract, bivCoeff_genFunA]

/-- Coefficient of the even-column extraction of `genFunA`: `[x^n y^m] A₂ = binom(n, 2m)⁻¹`. -/
theorem bivCoeff_evenColExtract_genFunA (n m : ℕ) :
    bivCoeff n m (evenColExtract genFunA) = recipBinom n (2 * m) := by
  rw [bivCoeff_evenColExtract, bivCoeff_genFunA]

/-- Coefficient of the shifted odd-row extraction of `genFunA`:
`[x^n y^m] A₃ = binom(2n - 1, m)⁻¹` for `n ≥ 1`, and `0` for `n = 0`. -/
theorem bivCoeff_oddRowExtract_genFunA (n m : ℕ) :
    bivCoeff n m (oddRowExtract genFunA) = if n = 0 then 0 else recipBinom (2 * n - 1) m := by
  rw [bivCoeff_oddRowExtract]
  split_ifs <;> simp [bivCoeff_genFunA]

/-- Coefficient of the shifted odd-column extraction of `genFunA`:
`[x^n y^m] A₄ = binom(n, 2m - 1)⁻¹` for `m ≥ 1`, and `0` for `m = 0`. -/
theorem bivCoeff_oddColExtract_genFunA (n m : ℕ) :
    bivCoeff n m (oddColExtract genFunA) = if m = 0 then 0 else recipBinom n (2 * m - 1) := by
  rw [bivCoeff_oddColExtract]
  split_ifs <;> simp [bivCoeff_genFunA]

/-- **Summary Table 1**: exact `[x^n y^m]` coefficients for all 20 cells across
the four generating-function columns `(A, I, J, K)` and five rows (0: original triangle, 1: even
rows, 2: even columns, 3: odd rows, 4: odd columns). -/
theorem table1_coefficients (n m : ℕ) :
    (bivCoeff n m genFunA = recipBinom n m ∧
      bivCoeff n m genFunI = (if n = 0 then 0 else (n : ℚ)⁻¹ * recipBinom (n - 1) m) ∧
      bivCoeff n m genFunJ =
        (if n = 0 ∨ m = 0 then 0 else (n * m : ℚ)⁻¹ * recipBinom (n - 1) (m - 1)) ∧
      bivCoeff n m genFunK = (if m = 0 then 0 else (m : ℚ)⁻¹ * recipBinom n (m - 1))) ∧
    (bivCoeff n m (evenRowExtract genFunA) = recipBinom (2 * n) m ∧
      bivCoeff n m genFunI₁ =
        (if n = 0 then 0 else (2 * (n : ℚ))⁻¹ * recipBinom (2 * n - 1) m) ∧
      bivCoeff n m genFunJ₁ =
        (if n = 0 ∨ m = 0 then 0 else (2 * (n : ℚ) * m)⁻¹ * recipBinom (2 * n - 1) (m - 1)) ∧
      bivCoeff n m genFunK₁ = (if m = 0 then 0 else (m : ℚ)⁻¹ * recipBinom (2 * n) (m - 1))) ∧
    (bivCoeff n m (evenColExtract genFunA) = recipBinom n (2 * m) ∧
      bivCoeff n m genFunI₂ =
        (if n = 0 then 0 else (n : ℚ)⁻¹ * recipBinom (n - 1) (2 * m)) ∧
      bivCoeff n m genFunJ₂ =
        (if n = 0 ∨ m = 0 then 0 else ((n : ℚ) * (2 * m))⁻¹ * recipBinom (n - 1) (2 * m - 1)) ∧
      bivCoeff n m genFunK₂ =
        (if m = 0 then 0 else (2 * (m : ℚ))⁻¹ * recipBinom n (2 * m - 1))) ∧
    (bivCoeff n m (oddRowExtract genFunA) = (if n = 0 then 0 else recipBinom (2 * n - 1) m) ∧
      bivCoeff n m genFunI₃ =
        (if n = 0 then 0 else (2 * (n : ℚ) - 1)⁻¹ * recipBinom (2 * n - 2) m) ∧
      bivCoeff n m genFunJ₃ =
        (if n = 0 ∨ m = 0 then 0
        else ((2 * (n : ℚ) - 1) * m)⁻¹ * recipBinom (2 * n - 2) (m - 1)) ∧
      bivCoeff n m genFunK₃ =
        (if n = 0 ∨ m = 0 then 0 else (m : ℚ)⁻¹ * recipBinom (2 * n - 1) (m - 1))) ∧
    (bivCoeff n m (oddColExtract genFunA) = (if m = 0 then 0 else recipBinom n (2 * m - 1)) ∧
      bivCoeff n m genFunI₄ =
        (if n = 0 ∨ m = 0 then 0 else (n : ℚ)⁻¹ * recipBinom (n - 1) (2 * m - 1)) ∧
      bivCoeff n m genFunJ₄ =
        (if n = 0 ∨ m = 0 then 0
        else ((n : ℚ) * (2 * m - 1))⁻¹ * recipBinom (n - 1) (2 * m - 2)) ∧
      bivCoeff n m genFunK₄ =
        (if m = 0 then 0 else (2 * (m : ℚ) - 1)⁻¹ * recipBinom n (2 * m - 2))) := by
  refine ⟨⟨bivCoeff_genFunA n m, bivCoeff_genFunI n m, bivCoeff_genFunJ n m,
      bivCoeff_genFunK n m⟩,
    ⟨bivCoeff_evenRowExtract_genFunA n m, bivCoeff_genFunI₁ n m, bivCoeff_genFunJ₁ n m,
      bivCoeff_genFunK₁ n m⟩,
    ⟨bivCoeff_evenColExtract_genFunA n m, bivCoeff_genFunI₂ n m, bivCoeff_genFunJ₂ n m,
      bivCoeff_genFunK₂ n m⟩,
    ⟨bivCoeff_oddRowExtract_genFunA n m, bivCoeff_genFunI₃ n m, bivCoeff_genFunJ₃ n m,
      bivCoeff_genFunK₃ n m⟩,
    ⟨bivCoeff_oddColExtract_genFunA n m, bivCoeff_genFunI₄ n m, bivCoeff_genFunJ₄ n m,
      bivCoeff_genFunK₄ n m⟩⟩

/-- Erratum 2 counterexample (lines 430--431): the unshifted odd-row extraction
`(I(√x, y) - I(-√x, y)) / (2√x)` has `[x^1 y^0]` equal to `1 / 3 ≠ 1`, refuting the printed
formula `1 / ((2n - 1) binom(2n - 2, m))`. -/
theorem erratum_printed_I3_coeff :
    bivCoeff 1 0 (oddRowZeroBasedExtract genFunI) ≠
      (2 * (1 : ℚ) - 1)⁻¹ * recipBinom (2 * 1 - 2) 0 := by
  simp [recipBinom_def]
  norm_num

/-- Erratum 2 counterexample (lines 432--433): the unshifted odd-column extraction
`(I(x, √y) - I(x, -√y)) / (2√y)` has `[x^4 y^1]` equal to `1 / 4 ≠ 1 / 12`, refuting the printed
formula `1 / (n binom(n - 1, 2m - 1))`. -/
theorem erratum_printed_I4_coeff :
    bivCoeff 4 1 (oddColZeroBasedExtract genFunI) ≠
      (4 : ℚ)⁻¹ * recipBinom (4 - 1) (2 * 1 - 1) := by
  simp [recipBinom_def]

/-- Erratum 2 counterexample (lines 461--462): the unshifted odd-row extraction
`(J(√x, y) - J(-√x, y)) / (2√x)` has `[x^1 y^1]` equal to `1 / 3 ≠ 1`, refuting the printed
formula `1 / ((2n - 1) m binom(2n - 2, m - 1))`. -/
theorem erratum_printed_J3_coeff :
    bivCoeff 1 1 (oddRowZeroBasedExtract genFunJ) ≠
      ((2 * (1 : ℚ) - 1) * 1)⁻¹ * recipBinom (2 * 1 - 2) (1 - 1) := by
  simp [recipBinom_def]
  norm_num

/-- Erratum 2 counterexample (lines 463--464): the unshifted odd-column extraction
`(J(x, √y) - J(x, -√y)) / (2√y)` has `[x^3 y^1]` equal to `1 / 9 ≠ 1 / 3`, refuting the printed
formula `1 / (n (2m - 1) binom(n - 1, 2m - 2))`. -/
theorem erratum_printed_J4_coeff :
    bivCoeff 3 1 (oddColZeroBasedExtract genFunJ) ≠
      ((3 : ℚ) * (2 * 1 - 1))⁻¹ * recipBinom (3 - 1) (2 * 1 - 2) := by
  simp [recipBinom_def]
  norm_num

/-- Erratum 2 counterexample (lines 494--495): the unshifted odd-row extraction
`(K(√x, y) - K(-√x, y)) / (2√x)` has `[x^1 y^2]` equal to `1 / 6 ≠ 1 / 2`, refuting the printed
formula `1 / (m binom(2n - 1, m - 1))`. -/
theorem erratum_printed_K3_coeff :
    bivCoeff 1 2 (oddRowZeroBasedExtract genFunK) ≠
      (2 : ℚ)⁻¹ * recipBinom (2 * 1 - 1) (2 - 1) := by
  simp [recipBinom_def]

/-- Erratum 2 counterexample (lines 496--497): the unshifted odd-column extraction
`(K(x, √y) - K(x, -√y)) / (2√y)` has `[x^2 y^1]` equal to `1 / 3 ≠ 1`, refuting the printed
formula `1 / ((2m - 1) binom(n, 2m - 2))`. -/
theorem erratum_printed_K4_coeff :
    bivCoeff 2 1 (oddColZeroBasedExtract genFunK) ≠
      (2 * (1 : ℚ) - 1)⁻¹ * recipBinom 2 (2 * 1 - 2) := by
  simp [recipBinom_def]
  norm_num

end Table1AndErrata

end Papers.arxiv_2602_07822
