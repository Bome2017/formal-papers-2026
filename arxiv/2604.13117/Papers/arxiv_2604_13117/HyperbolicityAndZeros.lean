module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Structure and
   Zero Asymptotics of Differential Operators Associated with Ξ_n and Λ_n", arXiv:2604.13117
   (v1), https://arxiv.org/abs/2604.13117v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13117.Operators
public import PaperLib.Analysis.PolyaSchur.Basic
public import PaperLib.Analysis.Interlacing.Obreschkoff

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic

/-!
# Hyperbolicity, Root Location in $(0, b)$, and Interlacing

This module formalizes Part I, Sections 4–6 of Luc Ramsès Talla Waffo's preprint
*Structure and Zero Asymptotics of Differential Operators Associated with $\Xi_n$ and $\Lambda_n$*
(`arXiv:2604.13117v1`) under standard Lean axioms.

## Main declarations

* **Section 4**: complex lifts `complexAOp`, `complexBOp`, upper-half-plane
  stability preservation (`isHalfPlaneStable_complexBOp`, `isHalfPlaneStable_complexAOp`,
  `isHalfPlaneStable_complexAOp_of_pos`), real hyperbolicity preservation (`isRealHyperbolic_aOp`,
  `isRealHyperbolic_bOp`, `isRealHyperbolic_dXi`, `isRealHyperbolic_dLambda`), and positive-leading
  real-rootedness (`isPosLeadRealRooted_dXi`, `isPosLeadRealRooted_dLambda`).
* **Section 5**: `AllRootsInIoo`, real logarithmic-derivative partial fractions
  (`eval_derivative_div_eval_eq_sum_roots_real`), repaired $(0, b)$ preservation theorems
  (`allRootsInIoo_aOp`, `allRootsInIoo_bOp`, `allRootsInIoo_dXi`, `allRootsInIoo_dLambda`),
  $n = 0$ erratum witnesses (`lem_An_interval_0b_erratum_witness_const`,
  `lem_An_interval_0b_erratum_witness_linear`, `lem_Bn_interval_0b_erratum_witness`), and
  $0 < b < 1$ sharpness counterexamples.
* **Section 6**: strict root
  interlacing for $A_n$ and $B_n$ (`strictInterlacing_aOp`, `strictInterlacing_bOp`),
  non-interlacing counterexamples for $\mathcal{D}_{\Xi}$ and $\mathcal{D}_{\Lambda}$, proper
  position `InProperPosition`, and preservation of both `InProperPosition` and
  `BrandenInterlaces` (`inProperPosition_dXi`, `inProperPosition_dLambda`,
  `brandenInterlaces_dXi`, `brandenInterlaces_dLambda`).

## Source correspondence

* Section 4 (`article4.tex`, lines 694–788): `complexAOp`, `complexBOp`,
  `isHalfPlaneStable_complexBOp`, `isHalfPlaneStable_complexAOp`, `isRealHyperbolic_aOp`,
  `isRealHyperbolic_bOp`, `isRealHyperbolic_dXi`, `isRealHyperbolic_dLambda`.
* Section 5 (`article4.tex`, lines 790–939): `AllRootsInIoo`,
  `eval_derivative_div_eval_eq_sum_roots_real`, `allRootsInIoo_aOp`, `allRootsInIoo_bOp`,
  `allRootsInIoo_dXi`, `allRootsInIoo_dLambda`, and sharpness counterexamples.
* Section 6 (`article4.tex`, lines 941–1187): `strictInterlacing_aOp`, `strictInterlacing_bOp`,
  `InProperPosition`, `inProperPosition_dXi`, `inProperPosition_dLambda`,
  `brandenInterlaces_dXi`, `brandenInterlaces_dLambda`.

## Formalization Notes

* In Section 5 (`article4.tex`, lines 805–807), the case $n = 0$ is
  not excluded: for $n = 0$, $b = 1$, and $f = 1$, $A_0[1] = 0$
  (`lem_An_interval_0b_erratum_witness_const`); for $n = 0$, $b = 1$, and $f(x) = x - 1/2$,
  $A_0[f](x) = 2(x - 1)$ has root $1 \notin (0, 1)$ (`lem_An_interval_0b_erratum_witness_linear`).
  Repair (`allRootsInIoo_aOp`): require `1 ≤ n ∨ (1 < b ∧ 0 < f.natDegree)`.
* In Section 5 (`article4.tex`, lines 846–848), the case $n = 0$ is
  not excluded: for $n = 0$, $b = 1$, and $f(x) = x - 1/2$, $B_0[f](1) = 0$ so
  $1 \notin (0, 1)$ (`lem_Bn_interval_0b_erratum_witness`). Repair (`allRootsInIoo_bOp`): require
  `1 ≤ n ∨ 1 < b`.
-/

@[expose] public section

open Filter Polynomial Set
open scoped Topology

namespace Papers.arxiv_2604_13117

/-! ### Degree and leading-coefficient helpers for $A_n$ and $B_n$ -/

section DegreeHelpers

variable {R : Type*} [CommRing R]

private lemma aOp_split_form (n : ℕ) (f : R[X]) :
    aOp R n f = C 2 * (X * derivative f) - C 2 * derivative f + C (n : R) * f := by
  rw [aOp_def]
  simp only [map_ofNat, map_natCast, nsmul_eq_mul]
  ring

private lemma bOp_split_form (n : ℕ) (f : R[X]) :
    bOp R n f =
      C 2 * (X ^ 2 * derivative f) - C 2 * (X * derivative f) +
        C ((n : R) + 1) * (X * f) - f := by
  rw [bOp_def]
  simp only [map_add, map_natCast, map_one, map_ofNat, nsmul_eq_mul]
  push_cast
  ring

theorem natDegree_aOp_le (n : ℕ) (f : R[X]) : (aOp R n f).natDegree ≤ f.natDegree := by
  rw [aOp_split_form]
  rcases Nat.eq_zero_or_pos f.natDegree with hdeg | hdeg
  · have hd0 : f.derivative = 0 := by rw [eq_C_of_natDegree_eq_zero hdeg, derivative_C]
    simpa [hd0, hdeg] using natDegree_C_mul_le (n : R) f
  · refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
      (natDegree_C_mul_le _ _))
    · have h1 : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
      have h2 : f.derivative.natDegree ≤ f.natDegree - 1 := natDegree_derivative_le f
      exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le f).trans (Nat.sub_le _ _))

theorem coeff_aOp_natDegree (n : ℕ) (f : R[X]) :
    (aOp R n f).coeff f.natDegree = (2 * (f.natDegree : R) + n) * f.leadingCoeff := by
  rw [aOp_split_form]
  simp only [coeff_add, coeff_sub, coeff_C_mul]
  rcases eq_or_ne f.natDegree 0 with hdeg | hdeg
  · have hd0 : f.derivative = 0 := by rw [eq_C_of_natDegree_eq_zero hdeg, derivative_C]
    simp [hdeg, hd0, leadingCoeff]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
    have hcoeff_d : f.derivative.coeff f.natDegree = 0 :=
      coeff_eq_zero_of_natDegree_lt (by have := natDegree_derivative_le f; omega)
    have hcoeff_Xd : (X * f.derivative).coeff f.natDegree = f.natDegree * f.leadingCoeff := by
      rw [hk, coeff_X_mul, coeff_derivative, leadingCoeff, hk]; push_cast; ring
    rw [hcoeff_Xd, hcoeff_d, leadingCoeff]; ring

theorem natDegree_bOp_le (n : ℕ) (f : R[X]) : (bOp R n f).natDegree ≤ f.natDegree + 1 := by
  rw [bOp_split_form]
  rcases Nat.eq_zero_or_pos f.natDegree with hdeg | hdeg
  · have hd0 : f.derivative = 0 := by rw [eq_C_of_natDegree_eq_zero hdeg, derivative_C]
    simp only [hd0, mul_zero, sub_zero, zero_add]
    have hX : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))) (Nat.le_succ _))
  · refine (natDegree_sub_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_))
      (Nat.le_succ _))
    · have hX2 : (X ^ 2 : R[X]).natDegree ≤ 2 :=
        (natDegree_pow_le (p := (X : R[X])) (n := 2)).trans
          (by simpa using Nat.mul_le_mul_left 2 natDegree_X_le)
      have hd : f.derivative.natDegree ≤ f.natDegree - 1 := natDegree_derivative_le f
      exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
    · have hX : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
      have hd : f.derivative.natDegree ≤ f.natDegree - 1 := natDegree_derivative_le f
      exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
    · have hX : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
      exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))

theorem coeff_bOp_natDegree_succ (n : ℕ) (f : R[X]) :
    (bOp R n f).coeff (f.natDegree + 1) = (2 * (f.natDegree : R) + n + 1) * f.leadingCoeff := by
  rw [bOp_split_form]
  simp only [coeff_add, coeff_sub, coeff_C_mul]
  have hf_succ : f.coeff (f.natDegree + 1) = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
  have hXf_succ : (X * f).coeff (f.natDegree + 1) = f.leadingCoeff := by
    rw [coeff_X_mul, leadingCoeff]
  have hXd_succ : (X * f.derivative).coeff (f.natDegree + 1) = 0 := by
    rw [coeff_X_mul]
    rcases eq_or_ne f.natDegree 0 with hdeg | hdeg
    · rw [eq_C_of_natDegree_eq_zero hdeg, derivative_C, coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt (by have := natDegree_derivative_le f; omega)
  have hX2d_succ : (X ^ 2 * f.derivative).coeff (f.natDegree + 1) =
      (f.natDegree : R) * f.leadingCoeff := by
    rcases eq_or_ne f.natDegree 0 with hdeg | hdeg
    · conv_lhs => rw [eq_C_of_natDegree_eq_zero hdeg]
      rw [derivative_C, mul_zero, coeff_zero, hdeg, Nat.cast_zero, zero_mul]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
      rw [hk, coeff_X_pow_mul', ite_eq_left (by omega), show k + 2 - 2 = k by omega,
        coeff_derivative, leadingCoeff, hk]; push_cast; ring
  rw [hX2d_succ, hXd_succ, hXf_succ, hf_succ]; ring

private lemma coeff_aOp_natDegree_ne_zero [IsDomain R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    {f : R[X]} (hf0 : f ≠ 0) : (aOp R n f).coeff f.natDegree ≠ 0 := by
  rw [coeff_aOp_natDegree, show (2 * (f.natDegree : R) + n) = ((2 * f.natDegree + n : ℕ) : R) by
    push_cast; ring]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (leadingCoeff_ne_zero.mpr hf0)

theorem natDegree_aOp [IsDomain R] [CharZero R] {n : ℕ} (hn : 1 ≤ n) (f : R[X]) :
    (aOp R n f).natDegree = f.natDegree := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  · exact natDegree_eq_of_le_of_coeff_ne_zero (natDegree_aOp_le n f)
      (coeff_aOp_natDegree_ne_zero hn hf0)

theorem leadingCoeff_aOp [IsDomain R] [CharZero R] {n : ℕ} (hn : 1 ≤ n) (f : R[X]) :
    (aOp R n f).leadingCoeff = (2 * (f.natDegree : R) + n) * f.leadingCoeff := by
  rw [leadingCoeff, natDegree_aOp hn f, coeff_aOp_natDegree]

theorem aOp_ne_zero_of_pos [IsDomain R] [CharZero R] {n : ℕ} (hn : 1 ≤ n) {f : R[X]}
    (hf0 : f ≠ 0) : aOp R n f ≠ 0 :=
  fun h0 ↦ coeff_aOp_natDegree_ne_zero hn hf0 (by rw [h0, coeff_zero])

private lemma coeff_bOp_natDegree_succ_ne_zero [IsDomain R] [CharZero R] (n : ℕ) {f : R[X]}
    (hf0 : f ≠ 0) : (bOp R n f).coeff (f.natDegree + 1) ≠ 0 := by
  rw [coeff_bOp_natDegree_succ,
    show (2 * (f.natDegree : R) + n + 1) = ((2 * f.natDegree + n + 1 : ℕ) : R) by push_cast; ring]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (leadingCoeff_ne_zero.mpr hf0)

theorem natDegree_bOp [IsDomain R] [CharZero R] (n : ℕ) {f : R[X]} (hf0 : f ≠ 0) :
    (bOp R n f).natDegree = f.natDegree + 1 :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_bOp_le n f)
    (coeff_bOp_natDegree_succ_ne_zero n hf0)

theorem leadingCoeff_bOp [IsDomain R] [CharZero R] (n : ℕ) {f : R[X]} (hf0 : f ≠ 0) :
    (bOp R n f).leadingCoeff = (2 * (f.natDegree : R) + n + 1) * f.leadingCoeff := by
  rw [leadingCoeff, natDegree_bOp n hf0, coeff_bOp_natDegree_succ]

theorem bOp_ne_zero [IsDomain R] [CharZero R] (n : ℕ) {f : R[X]} (hf0 : f ≠ 0) :
    bOp R n f ≠ 0 :=
  fun h0 ↦ coeff_bOp_natDegree_succ_ne_zero n hf0 (by rw [h0, coeff_zero])

end DegreeHelpers

/-! ### Section 4: Hyperbolicity preservation -/

section Hyperbolicity

/-- Complex lift of the first-order differential operator $A_n = 2(X - 1)D + n$. -/
noncomputable def complexAOp (n : ℕ) (H : ℂ[X]) : ℂ[X] :=
  2 • (X - 1) * derivative H + (n : ℂ[X]) * H

/-- Complex lift of the first-order differential operator $B_n = 2X(X - 1)D + ((n + 1)X - 1)$. -/
noncomputable def complexBOp (n : ℕ) (H : ℂ[X]) : ℂ[X] :=
  2 • X * (X - 1) * derivative H + (((n + 1 : ℕ) : ℂ[X]) * X - 1) * H

theorem complexAOp_def (n : ℕ) (H : ℂ[X]) :
    complexAOp n H = 2 • (X - 1) * derivative H + (n : ℂ[X]) * H := rfl

theorem complexBOp_def (n : ℕ) (H : ℂ[X]) :
    complexBOp n H = 2 • X * (X - 1) * derivative H + (((n + 1 : ℕ) : ℂ[X]) * X - 1) * H := rfl

theorem complexAOp_eq_aOp (n : ℕ) (H : ℂ[X]) : complexAOp n H = aOp ℂ n H := rfl

theorem complexBOp_eq_bOp (n : ℕ) (H : ℂ[X]) : complexBOp n H = bOp ℂ n H := rfl

@[simp, grind =]
theorem eval_complexAOp (n : ℕ) (H : ℂ[X]) (z : ℂ) :
    (complexAOp n H).eval z = 2 * (z - 1) * H.derivative.eval z + (n : ℂ) * H.eval z :=
  eval_aOp n H z

@[simp, grind =]
theorem eval_complexBOp (n : ℕ) (H : ℂ[X]) (z : ℂ) :
    (complexBOp n H).eval z =
      2 * z * (z - 1) * H.derivative.eval z + (((n : ℂ) + 1) * z - 1) * H.eval z :=
  eval_bOp n H z

theorem complexAOp_add (n : ℕ) (H₁ H₂ : ℂ[X]) :
    complexAOp n (H₁ + H₂) = complexAOp n H₁ + complexAOp n H₂ := (aOp ℂ n).map_add H₁ H₂

theorem complexAOp_C_mul (n : ℕ) (c : ℂ) (H : ℂ[X]) :
    complexAOp n (C c * H) = C c * complexAOp n H := by
  rw [complexAOp_eq_aOp, complexAOp_eq_aOp, ← smul_eq_C_mul, (aOp ℂ n).map_smul, smul_eq_C_mul]

theorem complexBOp_add (n : ℕ) (H₁ H₂ : ℂ[X]) :
    complexBOp n (H₁ + H₂) = complexBOp n H₁ + complexBOp n H₂ := (bOp ℂ n).map_add H₁ H₂

theorem complexBOp_C_mul (n : ℕ) (c : ℂ) (H : ℂ[X]) :
    complexBOp n (C c * H) = C c * complexBOp n H := by
  rw [complexBOp_eq_bOp, complexBOp_eq_bOp, ← smul_eq_C_mul, (bOp ℂ n).map_smul, smul_eq_C_mul]

theorem complexAOp_map_real (n : ℕ) (f : ℝ[X]) :
    complexAOp n (f.map (algebraMap ℝ ℂ)) = (aOp ℝ n f).map (algebraMap ℝ ℂ) :=
  (map_aOp (algebraMap ℝ ℂ) n f).symm

theorem complexBOp_map_real (n : ℕ) (f : ℝ[X]) :
    complexBOp n (f.map (algebraMap ℝ ℂ)) = (bOp ℝ n f).map (algebraMap ℝ ℂ) :=
  (map_bOp (algebraMap ℝ ℂ) n f).symm

private lemma im_neg_two_mul_inv_pos {w : ℂ} (hw : 0 < w.im) : 0 < (-(2 * w)⁻¹).im := by
  have h2w : 2 * w ≠ 0 := by rintro h; have := congrArg Complex.im h; simp at this; linarith
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos (by simp [hw]) (Complex.normSq_pos.mpr h2w)

/-- Upper-half-plane stability preservation for `complexBOp n`. -/
theorem isHalfPlaneStable_complexBOp (n : ℕ) {H : ℂ[X]} (hH : H.IsHalfPlaneStable) :
    (complexBOp n H).IsHalfPlaneStable := by
  refine isHalfPlaneStable_iff_forall.mpr fun z hz hzero ↦ ?_
  rw [eval_complexBOp] at hzero
  have hHz : H.eval z ≠ 0 := hH.eval_ne_zero hz
  have hz_ne : z ≠ 0 := by rintro rfl; simp at hz
  have hz1_ne : z - 1 ≠ 0 := by rintro h; have := congrArg Complex.im h; simp at this; linarith
  have hratio : H.derivative.eval z / H.eval z = -(2 * z)⁻¹ - (n : ℂ) * (2 * (z - 1))⁻¹ := by
    field_simp [hHz, mul_ne_zero two_ne_zero hz_ne, mul_ne_zero two_ne_zero hz1_ne]
    linear_combination hzero
  have hle := hH.im_eval_derivative_div_eval_nonpos hz
  have hpos1 : 0 < (-(2 * z)⁻¹).im := im_neg_two_mul_inv_pos hz
  have hpos2 : 0 < (-(2 * (z - 1))⁻¹).im := im_neg_two_mul_inv_pos (by simp [hz])
  have him_rhs : (-(2 * z)⁻¹ - (n : ℂ) * (2 * (z - 1))⁻¹).im =
      (-(2 * z)⁻¹).im + (n : ℝ) * (-(2 * (z - 1))⁻¹).im := by
    rw [sub_eq_add_neg, Complex.add_im, ← mul_neg]
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
  rw [hratio, him_rhs] at hle
  linarith [add_pos_of_pos_of_nonneg hpos1 (mul_nonneg (Nat.cast_nonneg n) hpos2.le)]

/-- Upper-half-plane stability preservation for `complexAOp n` on nonconstant polynomials. -/
theorem isHalfPlaneStable_complexAOp (n : ℕ) {H : ℂ[X]} (hH : H.IsHalfPlaneStable)
    (hdeg : 0 < H.natDegree) : (complexAOp n H).IsHalfPlaneStable := by
  refine isHalfPlaneStable_iff_forall.mpr fun z hz hzero ↦ ?_
  rw [eval_complexAOp] at hzero
  have hHz : H.eval z ≠ 0 := hH.eval_ne_zero hz
  have hz1_ne : z - 1 ≠ 0 := by rintro h; have := congrArg Complex.im h; simp at this; linarith
  have hratio : H.derivative.eval z / H.eval z = -(n : ℂ) * (2 * (z - 1))⁻¹ := by
    field_simp [hHz, mul_ne_zero two_ne_zero hz1_ne]
    linear_combination hzero
  have hlt := hH.im_eval_derivative_div_eval_neg hdeg hz
  have hpos2 : 0 < (-(2 * (z - 1))⁻¹).im := im_neg_two_mul_inv_pos (by simp [hz])
  have hnonneg : 0 ≤ (-(n : ℂ) * (2 * (z - 1))⁻¹).im := by
    rw [show -(n : ℂ) * (2 * (z - 1))⁻¹ = (n : ℂ) * (-(2 * (z - 1))⁻¹) by ring]
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_nonneg (Nat.cast_nonneg n) hpos2.le
  rw [hratio] at hlt
  linarith

/-- Upper-half-plane stability preservation for `complexAOp n` when `1 ≤ n` (including constants).
-/
theorem isHalfPlaneStable_complexAOp_of_pos (n : ℕ) (hn : 1 ≤ n) {H : ℂ[X]}
    (hH : H.IsHalfPlaneStable) : (complexAOp n H).IsHalfPlaneStable := by
  rcases Nat.eq_zero_or_pos H.natDegree with hdeg | hdeg
  · have hH_eq : H = C (H.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    have hc0 : H.coeff 0 ≠ 0 := fun hc ↦ hH.ne_zero (by rw [hH_eq, hc, C_0])
    have hA_eq : complexAOp n H = C ((n : ℂ) * H.coeff 0) := by
      conv_lhs => rw [hH_eq]
      rw [complexAOp_def, derivative_C, mul_zero, zero_add, C_mul]; simp
    rw [hA_eq, isHalfPlaneStable_C_iff]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hc0
  · exact isHalfPlaneStable_complexAOp n hH hdeg

/-- The first-order operator $A_n = 2(X - 1)D + n$ preserves real hyperbolicity for every $n \ge
0$. -/
theorem isRealHyperbolic_aOp (n : ℕ) {f : ℝ[X]} (hf : f.IsRealHyperbolic) :
    (aOp ℝ n f).IsRealHyperbolic := by
  rw [isRealHyperbolic_iff_eq_zero_or_isHalfPlaneStable] at hf ⊢
  rcases hf with rfl | hf_st
  · simp
  · rcases Nat.eq_zero_or_pos f.natDegree with hdeg | hdeg
    · have hfC : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
      have hA : aOp ℝ n f = C ((n : ℝ) * f.coeff 0) := by
        conv_lhs => rw [hfC]
        rw [aOp_def, derivative_C, mul_zero, zero_add, C_mul]; simp
      rw [← isRealHyperbolic_iff_eq_zero_or_isHalfPlaneStable, hA]
      exact isRealHyperbolic_C _
    · refine Or.inr ?_
      rw [← complexAOp_map_real]
      have hdegC : 0 < (f.map (algebraMap ℝ ℂ)).natDegree := by
        rwa [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
      exact isHalfPlaneStable_complexAOp n hf_st hdegC

/-- The first-order operator $B_n = 2X(X - 1)D + ((n + 1)X - 1)$ preserves real hyperbolicity for
every $n \ge 0$. -/
theorem isRealHyperbolic_bOp (n : ℕ) {f : ℝ[X]} (hf : f.IsRealHyperbolic) :
    (bOp ℝ n f).IsRealHyperbolic := by
  rw [isRealHyperbolic_iff_eq_zero_or_isHalfPlaneStable] at hf ⊢
  rcases hf with rfl | hf_st
  · simp
  · refine Or.inr ?_
    rw [← complexBOp_map_real]
    exact isHalfPlaneStable_complexBOp n hf_st

/-- The differential operator $\mathcal{D}_{\Xi}$ preserves real hyperbolicity. -/
theorem isRealHyperbolic_dXi {f : ℝ[X]} (hf : f.IsRealHyperbolic) :
    (dXi ℝ f).IsRealHyperbolic := by
  rw [dXi_eq_aOp_comp_bOp, LinearMap.comp_apply]
  exact isRealHyperbolic_aOp 1 (isRealHyperbolic_bOp 1 hf)

/-- The differential operator $\mathcal{D}_{\Lambda}$ preserves real hyperbolicity. -/
theorem isRealHyperbolic_dLambda {f : ℝ[X]} (hf : f.IsRealHyperbolic) :
    (dLambda ℝ f).IsRealHyperbolic := by
  rw [dLambda_eq_aOp_comp_bOp, LinearMap.comp_apply]
  exact isRealHyperbolic_aOp 2 (isRealHyperbolic_bOp 2 hf)

theorem isHyperbolicityPreserver_aOp (n : ℕ) : Polynomial.IsHyperbolicityPreserver (aOp ℝ n) :=
  fun _ hf ↦ isRealHyperbolic_aOp n hf

theorem isHyperbolicityPreserver_bOp (n : ℕ) : Polynomial.IsHyperbolicityPreserver (bOp ℝ n) :=
  fun _ hf ↦ isRealHyperbolic_bOp n hf

theorem isHyperbolicityPreserver_dXi : Polynomial.IsHyperbolicityPreserver (dXi ℝ) :=
  fun _ hf ↦ isRealHyperbolic_dXi hf

theorem isHyperbolicityPreserver_dLambda : Polynomial.IsHyperbolicityPreserver (dLambda ℝ) :=
  fun _ hf ↦ isRealHyperbolic_dLambda hf

theorem isPosLeadRealRooted_aOp_of_pos {n : ℕ} (hn : 1 ≤ n) {f : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) : (aOp ℝ n f).IsPosLeadRealRooted := by
  refine ⟨isRealHyperbolic_aOp n hf.splits, ?_⟩
  rw [leadingCoeff_aOp hn f]
  exact mul_pos (by positivity) hf.leadingCoeff_pos

theorem isPosLeadRealRooted_bOp (n : ℕ) {f : ℝ[X]} (hf : f.IsPosLeadRealRooted) :
    (bOp ℝ n f).IsPosLeadRealRooted := by
  refine ⟨isRealHyperbolic_bOp n hf.splits, ?_⟩
  rw [leadingCoeff_bOp n hf.ne_zero]
  exact mul_pos (by positivity) hf.leadingCoeff_pos

/-- $\mathcal{D}_{\Xi}$ preserves positive-leading real-rootedness.
-/
theorem isPosLeadRealRooted_dXi {f : ℝ[X]} (hf : f.IsPosLeadRealRooted) :
    (dXi ℝ f).IsPosLeadRealRooted := by
  rw [dXi_eq_aOp_comp_bOp, LinearMap.comp_apply]
  exact isPosLeadRealRooted_aOp_of_pos le_rfl (isPosLeadRealRooted_bOp 1 hf)

/-- $\mathcal{D}_{\Lambda}$ preserves positive-leading real-rootedness. -/
theorem isPosLeadRealRooted_dLambda {f : ℝ[X]} (hf : f.IsPosLeadRealRooted) :
    (dLambda ℝ f).IsPosLeadRealRooted := by
  rw [dLambda_eq_aOp_comp_bOp, LinearMap.comp_apply]
  exact isPosLeadRealRooted_aOp_of_pos (by omega) (isPosLeadRealRooted_bOp 2 hf)

end Hyperbolicity

/-! ### Section 5: Preservation of zeros in $(0, b)$ -/

section IntervalPreservation

/-- A nonzero real polynomial `f` has all its zeros in `(a, b)` if it splits over `ℝ`, is nonzero,
and every root `r ∈ f.roots` belongs to `Set.Ioo a b`. -/
def AllRootsInIoo (f : ℝ[X]) (a b : ℝ) : Prop :=
  f.Splits ∧ f ≠ 0 ∧ ∀ r ∈ f.roots, r ∈ Set.Ioo a b

theorem allRootsInIoo_def (f : ℝ[X]) (a b : ℝ) :
    AllRootsInIoo f a b = (f.Splits ∧ f ≠ 0 ∧ ∀ r ∈ f.roots, r ∈ Set.Ioo a b) := rfl

@[simp, grind =]
theorem allRootsInIoo_iff (f : ℝ[X]) (a b : ℝ) :
    AllRootsInIoo f a b ↔ f.Splits ∧ f ≠ 0 ∧ ∀ r ∈ f.roots, r ∈ Set.Ioo a b := Iff.rfl

theorem AllRootsInIoo.splits {f : ℝ[X]} {a b : ℝ} (hf : AllRootsInIoo f a b) : f.Splits := hf.1

theorem AllRootsInIoo.ne_zero {f : ℝ[X]} {a b : ℝ} (hf : AllRootsInIoo f a b) : f ≠ 0 := hf.2.1

theorem AllRootsInIoo.mem_Ioo {f : ℝ[X]} {a b : ℝ} (hf : AllRootsInIoo f a b) {r : ℝ}
    (hr : r ∈ f.roots) : r ∈ Set.Ioo a b := hf.2.2 r hr

theorem AllRootsInIoo.isRealHyperbolic {f : ℝ[X]} {a b : ℝ} (hf : AllRootsInIoo f a b) :
    f.IsRealHyperbolic := hf.1

theorem AllRootsInIoo.eval_ne_zero_of_notMem_Ioo {f : ℝ[X]} {a b : ℝ} (hf : AllRootsInIoo f a b)
    {ξ : ℝ} (hξ : ξ ∉ Set.Ioo a b) : f.eval ξ ≠ 0 := by
  intro h0
  exact hξ (hf.mem_Ioo ((mem_roots hf.ne_zero).mpr h0))

private lemma eval_prod_X_sub_C_ne_zero_real (s : Multiset ℝ) {ξ : ℝ}
    (hξ : ∀ r ∈ s, ξ - r ≠ 0) : ((s.map (X - C ·)).prod).eval ξ ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (hξ a (Multiset.mem_cons_self a s))
      (ih fun r hr ↦ hξ r (Multiset.mem_cons_of_mem hr))

private lemma eval_derivative_div_prod_X_sub_C_real (s : Multiset ℝ) {ξ : ℝ}
    (hξ : ∀ r ∈ s, ξ - r ≠ 0) :
    ((s.map (X - C ·)).prod).derivative.eval ξ / ((s.map (X - C ·)).prod).eval ξ =
      (s.map fun r ↦ (ξ - r)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : ξ - a ≠ 0 := hξ a (Multiset.mem_cons_self a s)
    have hs : ∀ r ∈ s, ξ - r ≠ 0 := fun r hr ↦ hξ r (Multiset.mem_cons_of_mem hr)
    have hprod_ne := eval_prod_X_sub_C_ne_zero_real s hs
    rw [Multiset.map_cons, Multiset.prod_cons, derivative_mul, derivative_X_sub_C, one_mul,
      eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_C, Multiset.map_cons, Multiset.sum_cons,
      ← ih hs]
    field_simp [ha, hprod_ne]

/-- Logarithmic-derivative partial-fraction identity over `ℝ` for a nonzero split polynomial at
any non-root `ξ`. -/
theorem eval_derivative_div_eval_eq_sum_roots_real {f : ℝ[X]} (hf : f.Splits) (hf0 : f ≠ 0)
    {ξ : ℝ} (hξ : f.eval ξ ≠ 0) :
    f.derivative.eval ξ / f.eval ξ = (f.roots.map fun r ↦ (ξ - r)⁻¹).sum := by
  have hξroots : ∀ r ∈ f.roots, ξ - r ≠ 0 := fun r hr hzr ↦ by
    rw [sub_eq_zero.mp hzr] at hξ
    exact hξ (isRoot_of_mem_roots hr)
  conv_lhs => rw [hf.eq_prod_roots]
  rw [derivative_C_mul, eval_mul, eval_mul, eval_C,
    mul_div_mul_left _ _ (leadingCoeff_ne_zero.mpr hf0)]
  exact eval_derivative_div_prod_X_sub_C_real f.roots hξroots

private lemma allRootsInIoo_X_sub_C {a b r : ℝ} (hr : r ∈ Set.Ioo a b) :
    AllRootsInIoo (X - C r) a b := by
  refine ⟨Splits.X_sub_C _, X_sub_C_ne_zero _, fun x hx ↦ ?_⟩
  rw [roots_X_sub_C, Multiset.mem_singleton] at hx
  exact hx ▸ hr

/-- Erratum witness 1 for `\label{lem:An-interval-0b}` (`article4.tex`, lines 805–807):
for `n = 0`, `b = 1`, and `f = 1`, `AllRootsInIoo 1 0 1` holds yet `aOp ℝ 0 1 = 0`. -/
theorem lem_An_interval_0b_erratum_witness_const :
    AllRootsInIoo (1 : ℝ[X]) 0 1 ∧ aOp ℝ 0 (1 : ℝ[X]) = 0 := by
  refine ⟨⟨Splits.one, one_ne_zero, by simp⟩, ?_⟩
  rw [aOp_def, derivative_one]; simp

/-- Erratum witness 2 for `\label{lem:An-interval-0b}` (`article4.tex`, lines 805–807):
for `n = 0`, `b = 1`, and `f = X - C (1 / 2)`, `AllRootsInIoo f 0 1` holds yet
`1 ∈ (aOp ℝ 0 f).roots` and `1 ∉ Set.Ioo (0 : ℝ) 1`. -/
theorem lem_An_interval_0b_erratum_witness_linear :
    let f : ℝ[X] := X - C (1 / 2)
    AllRootsInIoo f 0 1 ∧ (1 : ℝ) ∈ (aOp ℝ 0 f).roots ∧ (1 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := by
  intro f
  have hA_ne : aOp ℝ 0 f ≠ 0 := fun h ↦ by
    have := congrArg (fun p : ℝ[X] ↦ p.eval 0) h
    simp [eval_aOp, f] at this
  refine ⟨allRootsInIoo_X_sub_C (by norm_num), (mem_roots hA_ne).mpr ?_, by norm_num⟩
  rw [IsRoot.def, eval_aOp]; simp

/-- Erratum witness for `\label{lem:Bn-interval-0b}` (`article4.tex`, lines 846–848):
for `n = 0`, `b = 1`, and `f = X - C (1 / 2)`, `AllRootsInIoo f 0 1` holds yet
`1 ∈ (bOp ℝ 0 f).roots` and `1 ∉ Set.Ioo (0 : ℝ) 1`. -/
theorem lem_Bn_interval_0b_erratum_witness :
    let f : ℝ[X] := X - C (1 / 2)
    AllRootsInIoo f 0 1 ∧ (1 : ℝ) ∈ (bOp ℝ 0 f).roots ∧ (1 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := by
  intro f
  refine ⟨allRootsInIoo_X_sub_C (by norm_num),
    (mem_roots (bOp_ne_zero 0 (X_sub_C_ne_zero _))).mpr ?_, by norm_num⟩
  rw [IsRoot.def, eval_bOp]; simp

private lemma multiset_sum_pos_real {s : Multiset ℝ} (hne : s ≠ 0) (h : ∀ x ∈ s, 0 < x) :
    0 < s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a s _ =>
    rw [Multiset.sum_cons]
    exact add_pos_of_pos_of_nonneg (h a (Multiset.mem_cons_self a s))
      (Multiset.sum_nonneg fun x hx ↦ (h x (Multiset.mem_cons_of_mem hx)).le)

/-- Repaired `\label{lem:An-interval-0b}`: if `1 ≤ b`, `AllRootsInIoo f 0 b`, and
`1 ≤ n ∨ (1 < b ∧ 0 < f.natDegree)`, then `AllRootsInIoo (aOp ℝ n f) 0 b`. -/
theorem allRootsInIoo_aOp {n : ℕ} {b : ℝ} (hb : 1 ≤ b) {f : ℝ[X]} (hf : AllRootsInIoo f 0 b)
    (hn : 1 ≤ n ∨ (1 < b ∧ 0 < f.natDegree)) : AllRootsInIoo (aOp ℝ n f) 0 b := by
  have hA_splits : (aOp ℝ n f).Splits := isRealHyperbolic_aOp n hf.isRealHyperbolic
  have hA_ne : aOp ℝ n f ≠ 0 := by
    rcases hn with hn1 | ⟨_, _⟩
    · exact aOp_ne_zero_of_pos hn1 hf.ne_zero
    · intro h0
      have hc := congrArg (fun p : ℝ[X] ↦ p.coeff f.natDegree) h0
      rw [coeff_zero, coeff_aOp_natDegree] at hc
      exact mul_ne_zero (by positivity : (2 * (f.natDegree : ℝ) + n) ≠ 0)
        (leadingCoeff_ne_zero.mpr hf.ne_zero) hc
  refine ⟨hA_splits, hA_ne, fun ξ hξ ↦ ?_⟩
  by_cases hξf : f.eval ξ = 0
  · exact hf.mem_Ioo ((mem_roots hf.ne_zero).mpr hξf)
  · have hA_eval : (aOp ℝ n f).eval ξ = 0 := (mem_roots hA_ne).mp hξ
    by_cases hξ1 : ξ = 1
    · subst hξ1; rw [eval_aOp] at hA_eval
      have hn_nat : n = 0 := Nat.cast_eq_zero.mp
        ((mul_eq_zero.mp (by linarith : (n : ℝ) * f.eval 1 = 0)).resolve_right hξf)
      rcases hn with hn1 | ⟨hb1, _⟩ <;> [omega; exact ⟨zero_lt_one, hb1⟩]
    · have hdiv := eval_derivative_div_eval_eq_sum_roots_real hf.splits hf.ne_zero hξf
      rw [eval_aOp] at hA_eval
      have hsum_id : 2 * (f.roots.map fun r ↦ (ξ - 1) / (ξ - r)).sum + (n : ℝ) = 0 := by
        have hmap : (f.roots.map fun r ↦ (ξ - 1) / (ξ - r)).sum =
            (ξ - 1) * (f.roots.map fun r ↦ (ξ - r)⁻¹).sum := by
          simp_rw [div_eq_mul_inv, Multiset.sum_map_mul_left]
        rw [hmap, ← hdiv]; field_simp [hξf]; linarith
      have hterm_pos : ∀ r ∈ f.roots, (ξ ≤ 0 ∨ b ≤ ξ) → 0 < (ξ - 1) / (ξ - r) :=
        fun r hr hξ_out ↦ by
        obtain ⟨hr0, hrb⟩ := hf.mem_Ioo hr
        rcases hξ_out with hξ0 | hξb
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
        · have hξ_gt1 : 1 < ξ := by
            rcases eq_or_lt_of_le hb with rfl | hb1
            · exact lt_of_le_of_ne hξb (Ne.symm hξ1)
            · linarith
          exact div_pos (sub_pos.mpr hξ_gt1) (by linarith)
      have hcontra : (ξ ≤ 0 ∨ b ≤ ξ) → False := fun hξ_out ↦ by
        have hpos_sum : 0 < 2 * (f.roots.map fun r ↦ (ξ - 1) / (ξ - r)).sum + (n : ℝ) := by
          rcases hn with hn1 | ⟨_, hdeg⟩
          · have hnn : 0 ≤ (f.roots.map fun r ↦ (ξ - 1) / (ξ - r)).sum :=
              Multiset.sum_nonneg fun x hx ↦ by
                obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx; exact (hterm_pos r hr hξ_out).le
            linarith [Nat.cast_pos (α := ℝ).mpr hn1]
          · have hmap_ne : (f.roots.map fun r ↦ (ξ - 1) / (ξ - r)) ≠ 0 := by
              intro h0; have hcard := congrArg Multiset.card h0
              simp only [Multiset.card_map, ← hf.splits.natDegree_eq_card_roots,
                Multiset.card_zero] at hcard; omega
            have hsp : 0 < (f.roots.map fun r ↦ (ξ - 1) / (ξ - r)).sum :=
              multiset_sum_pos_real hmap_ne fun x hx ↦ by
                obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx; exact hterm_pos r hr hξ_out
            linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      exact ⟨by by_contra hle; exact hcontra (Or.inl (not_lt.mp hle)),
        by by_contra hle; exact hcontra (Or.inr (not_lt.mp hle))⟩

/-- Repaired `\label{lem:Bn-interval-0b}`: if `1 ≤ b`, `AllRootsInIoo f 0 b`, and
`1 ≤ n ∨ 1 < b`, then `AllRootsInIoo (bOp ℝ n f) 0 b`. -/
theorem allRootsInIoo_bOp {n : ℕ} {b : ℝ} (hb : 1 ≤ b) {f : ℝ[X]} (hf : AllRootsInIoo f 0 b)
    (hn : 1 ≤ n ∨ 1 < b) : AllRootsInIoo (bOp ℝ n f) 0 b := by
  have hB_splits : (bOp ℝ n f).Splits := isRealHyperbolic_bOp n hf.isRealHyperbolic
  have hB_ne : bOp ℝ n f ≠ 0 := bOp_ne_zero n hf.ne_zero
  refine ⟨hB_splits, hB_ne, fun ξ hξ ↦ ?_⟩
  by_cases hξf : f.eval ξ = 0
  · exact hf.mem_Ioo ((mem_roots hf.ne_zero).mpr hξf)
  · have hB_eval : (bOp ℝ n f).eval ξ = 0 := (mem_roots hB_ne).mp hξ
    by_cases hξ0 : ξ = 0
    · subst hξ0; rw [eval_bOp] at hB_eval; exact (hξf (by linarith)).elim
    · by_cases hξ1 : ξ = 1
      · subst hξ1; rw [eval_bOp] at hB_eval
        have hn_nat : n = 0 := Nat.cast_eq_zero.mp
          ((mul_eq_zero.mp (by linarith : (n : ℝ) * f.eval 1 = 0)).resolve_right hξf)
        rcases hn with hn1 | hb1 <;> [omega; exact ⟨zero_lt_one, hb1⟩]
      · have hdiv := eval_derivative_div_eval_eq_sum_roots_real hf.splits hf.ne_zero hξf
        rw [eval_bOp] at hB_eval
        have hsum_id : 2 * ξ * (ξ - 1) * (f.roots.map fun r ↦ (ξ - r)⁻¹).sum +
            (((n : ℝ) + 1) * ξ - 1) = 0 := by
          rw [← hdiv]; field_simp [hξf]; linarith
        refine ⟨?_, ?_⟩
        · by_contra hle
          rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hξ_neg
          · exact hξ0 rfl
          · have hfac : 0 < 2 * ξ * (ξ - 1) := by nlinarith
            have hsum_np : (f.roots.map fun r ↦ (ξ - r)⁻¹).sum ≤ 0 :=
              neg_nonneg.mp (by
                rw [← Multiset.sum_map_neg]
                exact Multiset.sum_nonneg fun x hx ↦ by
                  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
                  exact neg_nonneg.mpr (inv_nonpos.mpr (by linarith [(hf.mem_Ioo hr).1])))
            have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hlin_neg : ((n : ℝ) + 1) * ξ - 1 < 0 := by nlinarith
            linarith [mul_nonpos_of_nonneg_of_nonpos hfac.le hsum_np]
        · by_contra hle
          have hξ_ge : b ≤ ξ := not_lt.mp hle
          have hξ_gt1 : 1 < ξ := by
            rcases eq_or_lt_of_le hb with rfl | hb1
            · exact lt_of_le_of_ne hξ_ge (Ne.symm hξ1)
            · linarith
          have hfac : 0 < 2 * ξ * (ξ - 1) := by nlinarith
          have hsum_nn : 0 ≤ (f.roots.map fun r ↦ (ξ - r)⁻¹).sum :=
            Multiset.sum_nonneg fun x hx ↦ by
              obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
              exact inv_nonneg.mpr (by linarith [(hf.mem_Ioo hr).2])
          have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have hlin_pos : 0 < ((n : ℝ) + 1) * ξ - 1 := by nlinarith
          linarith [mul_nonneg hfac.le hsum_nn]

/-- Proposition `\label{prop:D-interval-0b}`: for every `b ≥ 1`, $\mathcal{D}_{\Xi}$ preserves the
property of having all zeros in $(0, b)$. -/
theorem allRootsInIoo_dXi {b : ℝ} (hb : 1 ≤ b) {f : ℝ[X]} (hf : AllRootsInIoo f 0 b) :
    AllRootsInIoo (dXi ℝ f) 0 b := by
  rw [dXi_eq_aOp_comp_bOp, LinearMap.comp_apply]
  exact allRootsInIoo_aOp hb (allRootsInIoo_bOp hb hf (Or.inl le_rfl)) (Or.inl le_rfl)

/-- Proposition `\label{prop:D-interval-0b}`: for every `b ≥ 1`, $\mathcal{D}_{\Lambda}$ preserves
the property of having all zeros in $(0, b)$. -/
theorem allRootsInIoo_dLambda {b : ℝ} (hb : 1 ≤ b) {f : ℝ[X]} (hf : AllRootsInIoo f 0 b) :
    AllRootsInIoo (dLambda ℝ f) 0 b := by
  rw [dLambda_eq_aOp_comp_bOp, LinearMap.comp_apply]
  exact allRootsInIoo_aOp hb (allRootsInIoo_bOp hb hf (Or.inl (by omega))) (Or.inl (by omega))

/-- Sharpness remark counterexample (`article4.tex`, lines 916–923): for `f = X - C (1 / 4)` and
`b ∈ Ioo (1 / 4) (3 / 4)`, `AllRootsInIoo f 0 b` holds while `aOp ℝ 1 f` has root
`3 / 4 ∉ Ioo 0 b`. -/
theorem aOp_one_sharpness_counterexample {b : ℝ} (hb : b ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)) :
    let f : ℝ[X] := X - C (1 / 4)
    AllRootsInIoo f 0 b ∧ (3 / 4 : ℝ) ∈ (aOp ℝ 1 f).roots ∧ ¬ AllRootsInIoo (aOp ℝ 1 f) 0 b := by
  intro f
  have hroot : (3 / 4 : ℝ) ∈ (aOp ℝ 1 f).roots := by
    rw [mem_roots (aOp_ne_zero_of_pos le_rfl (X_sub_C_ne_zero _)), IsRoot.def, eval_aOp]
    simp; norm_num
  exact ⟨allRootsInIoo_X_sub_C ⟨by norm_num, hb.1⟩, hroot,
    fun hA_oo ↦ lt_asymm (hA_oo.mem_Ioo hroot).2 hb.2⟩

/-- Sharpness remark counterexample (`article4.tex`, lines 925–936): for `f = X - C (1 / 4)` and
`b ∈ Ioo (1 / 4) ((7 + Real.sqrt 33) / 16)`, `AllRootsInIoo f 0 b` holds while `bOp ℝ 1 f` has
root `(7 + Real.sqrt 33) / 16 ∉ Ioo 0 b`. -/
theorem bOp_one_sharpness_counterexample {b : ℝ}
    (hb : b ∈ Set.Ioo (1 / 4 : ℝ) ((7 + Real.sqrt 33) / 16)) :
    let f : ℝ[X] := X - C (1 / 4)
    let r₁ : ℝ := (7 + Real.sqrt 33) / 16
    AllRootsInIoo f 0 b ∧ r₁ ∈ (bOp ℝ 1 f).roots ∧ ¬ AllRootsInIoo (bOp ℝ 1 f) 0 b := by
  intro f r₁
  have hroot : r₁ ∈ (bOp ℝ 1 f).roots := by
    rw [mem_roots (bOp_ne_zero 1 (X_sub_C_ne_zero _)), IsRoot.def, eval_bOp]
    have hder : f.derivative.eval r₁ = 1 := by simp [f]
    have hfev : f.eval r₁ = r₁ - 1 / 4 := by simp [f]
    rw [hder, hfev]
    have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    dsimp [r₁]
    linear_combination (1 / 64 : ℝ) * hsq
  exact ⟨allRootsInIoo_X_sub_C ⟨by norm_num, hb.1⟩, hroot,
    fun hB_oo ↦ lt_asymm (hB_oo.mem_Ioo hroot).2 hb.2⟩

/-- Sharpness remark counterexample at `b = 1 / 2` (`article4.tex`, lines 938–939):
for `f = X - C (1 / 4)`, `AllRootsInIoo f 0 (1 / 2)` holds while
`¬ AllRootsInIoo (dXi ℝ f) 0 (1 / 2)` and `¬ AllRootsInIoo (dLambda ℝ f) 0 (1 / 2)`. -/
theorem dXi_dLambda_sharpness_counterexample_half :
    let f : ℝ[X] := X - C (1 / 4)
    AllRootsInIoo f 0 (1 / 2) ∧
      ¬ AllRootsInIoo (dXi ℝ f) 0 (1 / 2) ∧
      ¬ AllRootsInIoo (dLambda ℝ f) 0 (1 / 2) := by
  intro f
  have hd1 : f.derivative = 1 := by simp [f]
  have hd2 : f.derivative.derivative = 0 := by rw [hd1, derivative_one]
  refine ⟨allRootsInIoo_X_sub_C (by norm_num), fun hXi_oo ↦ ?_, fun hLam_oo ↦ ?_⟩
  · obtain ⟨r, hr_Ioo, hreval⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (dXi ℝ f).continuous.continuousOn
      (⟨by rw [eval_dXi, hd2, hd1]; dsimp only [f]; simp; norm_num,
        by rw [eval_dXi_one]; dsimp only [f]; simp; norm_num⟩ : (0 : ℝ) ∈ Set.Ioo _ _)
    have hrmem := hXi_oo.mem_Ioo ((mem_roots (dXi_ne_zero (X_sub_C_ne_zero _))).mpr hreval)
    linarith [hr_Ioo.1, hrmem.2]
  · obtain ⟨r, hr_Ioo, hreval⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (dLambda ℝ f).continuous.continuousOn
      (⟨by rw [eval_dLambda, hd2, hd1]; dsimp only [f]; simp; norm_num,
        by rw [eval_dLambda_one]; dsimp only [f]; simp; norm_num⟩ : (0 : ℝ) ∈ Set.Ioo _ _)
    have hrmem := hLam_oo.mem_Ioo ((mem_roots (dLambda_ne_zero (X_sub_C_ne_zero _))).mpr hreval)
    linarith [hr_Ioo.1, hrmem.2]

end IntervalPreservation

/-! ### Section 6: Interlacing and proper position -/

section Interlacing

private lemma exists_root_Ioo_of_opp_sign {g : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hopp : g.eval u * g.eval v < 0) : ∃ r ∈ Set.Ioo u v, g.eval r = 0 := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hopp.ne) with hu | hu
  · obtain ⟨r, hr, hgr⟩ :=
      intermediate_value_Ioo huv.le g.continuous.continuousOn ⟨hu, by nlinarith⟩
    exact ⟨r, hr, hgr⟩
  · obtain ⟨r, hr, hgr⟩ :=
      intermediate_value_Ioo' huv.le g.continuous.continuousOn ⟨by nlinarith, hu⟩
    exact ⟨r, hr, hgr⟩

private lemma roots_eq_of_strictMono {g : ℝ[X]} (hg0 : g ≠ 0) {k : ℕ} (hdeg : g.natDegree = k)
    {mu : Fin k → ℝ} (hmono : StrictMono mu) (hroots : ∀ i : Fin k, g.eval (mu i) = 0) :
    g.roots = (List.ofFn mu : Multiset ℝ) := by
  let l : List ℝ := List.ofFn mu
  have hnd : l.Nodup := List.nodup_ofFn.mpr hmono.injective
  have hle : (l : Multiset ℝ) ≤ g.roots := Multiset.le_iff_count.mpr fun r ↦ by
    by_cases hr : r ∈ l
    · rw [Multiset.coe_count, List.Nodup.count hnd, ite_eq_left hr]
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact Multiset.one_le_count_iff_mem.mpr ((mem_roots hg0).mpr (hroots i))
    · rw [Multiset.coe_count, List.count_eq_zero.mpr hr]; exact Nat.zero_le _
  have hcard : g.roots.card ≤ (l : Multiset ℝ).card := by
    rw [Multiset.coe_card, List.length_ofFn, ← hdeg]; exact card_roots' g
  exact (Multiset.eq_of_le_of_card_le hle hcard).symm

private lemma sortedRootsDesc_of_strictMono {g : ℝ[X]} {k : ℕ} {mu : Fin k → ℝ}
    (hmono : StrictMono mu) (hroots : g.roots = (List.ofFn mu : Multiset ℝ)) :
    g.sortedRootsDesc = (List.ofFn mu).reverse := by
  have hanti : (List.ofFn mu).reverse.Pairwise (· ≥ ·) := by
    rw [List.pairwise_reverse]
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      simp only [List.length_ofFn] at hi hj; simp only [List.getElem_ofFn]
      exact (hmono (Fin.mk_lt_mk.mpr hij)).le
  rw [sortedRootsDesc_def, hroots, ← Multiset.coe_eq_coe.mpr (List.reverse_perm _),
    Multiset.coe_sort]
  exact List.mergeSort_of_pairwise (by simpa using hanti)

private lemma eq_leadingCoeff_mul_prod_ofFn {f : ℝ[X]} {m : ℕ} (hm : f.natDegree = m)
    {lam : Fin m → ℝ} (hroots : f.roots = (List.ofFn lam : Multiset ℝ)) :
    f = C f.leadingCoeff * ∏ j : Fin m, (X - C (lam j)) := by
  have hsplits : f.Splits :=
    splits_iff_card_roots.mpr (by rw [hroots, Multiset.coe_card, List.length_ofFn, hm])
  conv_lhs => rw [hsplits.eq_prod_roots, hroots]
  simp only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  rfl

private lemma sign_derivative_at_ofFn {f : ℝ[X]} {m : ℕ} (hm : f.natDegree = m)
    {lam : Fin m → ℝ} (hmono : StrictMono lam)
    (hroots : f.roots = (List.ofFn lam : Multiset ℝ)) (j : Fin m) :
    0 < (-1 : ℝ) ^ (m - 1 - j.1) * (f.derivative.eval (lam j) / f.leadingCoeff) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [natDegree_zero] at hm; exact False.elim (hm ▸ j).elim0
  · have hf_eq : f = (X - C (lam j)) *
        (C f.leadingCoeff * ∏ k ∈ Finset.univ.erase j, (X - C (lam k))) := by
      conv_lhs => rw [eq_leadingCoeff_mul_prod_ofFn hm hroots,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      ring
    have hd := congrArg derivative hf_eq
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hd
    have hderiv : f.derivative.eval (lam j) =
        f.leadingCoeff * ∏ k ∈ Finset.univ.erase j, (lam j - lam k) := by simp [hd, eval_prod]
    rw [hderiv, mul_div_cancel_left₀ _ (leadingCoeff_ne_zero.mpr hf0)]
    have hcard : (Finset.univ.filter fun k : Fin m ↦ j.1 < k.1).card = m - 1 - j.1 := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      have himg : (Finset.univ.filter fun k : Fin m ↦ j.1 < k.1).image Fin.val =
          Finset.Ioo j.1 m := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
        exact ⟨fun ⟨k, hk, hx⟩ ↦ hx ▸ ⟨hk, k.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩
      rw [himg, Nat.card_Ioo]; omega
    have hpow : (-1 : ℝ) ^ (m - 1 - j.1) =
        ∏ k ∈ Finset.univ.erase j, if j.1 < k.1 then (-1 : ℝ) else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        show (Finset.univ.erase j).filter (fun k ↦ j.1 < k.1) =
          Finset.univ.filter fun k : Fin m ↦ j.1 < k.1 by
          ext k
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨And.right, fun h ↦ ⟨fun heq ↦ by subst heq; exact lt_irrefl _ h, h⟩⟩,
        hcard]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun k hk ↦ ?_
    have hne : k.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
    split_ifs with hlt
    · linarith [hmono (Fin.lt_def.mpr hlt)]
    · linarith [hmono (Fin.lt_def.mpr (by omega : k.1 < j.1))]

private lemma sign_eval_one_ofFn {f : ℝ[X]} (hf0 : f ≠ 0) {m : ℕ} (hm : f.natDegree = m)
    {lam : Fin m → ℝ} (hIoo : ∀ j, lam j ∈ Set.Ioo (0 : ℝ) 1)
    (hroots : f.roots = (List.ofFn lam : Multiset ℝ)) :
    0 < f.eval 1 / f.leadingCoeff := by
  conv_rhs => arg 1; rw [eq_leadingCoeff_mul_prod_ofFn hm hroots]
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [mul_div_cancel_left₀ _ (leadingCoeff_ne_zero.mpr hf0)]
  exact Finset.prod_pos fun j _ ↦ sub_pos.mpr (hIoo j).2

private lemma sign_eval_zero_ofFn {f : ℝ[X]} (hf0 : f ≠ 0) {m : ℕ} (hm : f.natDegree = m)
    {lam : Fin m → ℝ} (hIoo : ∀ j, lam j ∈ Set.Ioo (0 : ℝ) 1)
    (hroots : f.roots = (List.ofFn lam : Multiset ℝ)) :
    0 < (-1 : ℝ) ^ m * (f.eval 0 / f.leadingCoeff) := by
  conv_rhs => arg 2; arg 1; rw [eq_leadingCoeff_mul_prod_ofFn hm hroots]
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, zero_sub]
  rw [mul_div_cancel_left₀ _ (leadingCoeff_ne_zero.mpr hf0),
    show (∏ j : Fin m, -lam j) = (-1 : ℝ) ^ m * ∏ j : Fin m, lam j by
      simp only [Finset.prod_neg, Finset.card_fin],
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num
  exact Finset.prod_pos fun j _ ↦ (hIoo j).1

private lemma opp_sign_mul_lt_zero {x y c : ℝ} (hc : c ≠ 0) {a b : ℕ} (hab : a + 1 = b)
    (hx : 0 < (-1 : ℝ) ^ a * (x / c)) (hy : 0 < (-1 : ℝ) ^ b * (y / c)) : y * x < 0 := by
  have hopp : (x / c) * (y / c) < 0 := by
    have hmul := mul_pos hx hy
    have hpow : (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = -1 := by
      rw [← hab, pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    nlinarith
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hid : y * x = (x / c) * (y / c) * c ^ 2 := by field_simp [hc]
  nlinarith

/-- Lemma `\label{lem:An-interlacing}`: for `n ≥ 1`, if `f` has `m = f.natDegree` strictly
increasing roots `lam : Fin m → ℝ` in `(0, 1)`, then `aOp ℝ n f` has degree `m`, `m` strictly
increasing roots `mu : Fin m → ℝ` strictly interlacing `lam` inside `(lam 0, 1)`, and
`f.HasInterlacingRoots (aOp ℝ n f)`. -/
theorem strictInterlacing_aOp {n : ℕ} (hn : 1 ≤ n) {f : ℝ[X]} {m : ℕ}
    (hm : f.natDegree = m) (lam : Fin m → ℝ) (hlam_mono : StrictMono lam)
    (hlam_Ioo : ∀ j, lam j ∈ Set.Ioo (0 : ℝ) 1)
    (hlam_roots : f.roots = (List.ofFn lam : Multiset ℝ)) :
    (aOp ℝ n f).natDegree = m ∧
      ∃ mu : Fin m → ℝ,
        StrictMono mu ∧
        (aOp ℝ n f).roots = (List.ofFn mu : Multiset ℝ) ∧
        (∀ j : Fin m, lam j < mu j) ∧
        (∀ (j : ℕ) (hj : j + 1 < m),
          mu ⟨j, Nat.lt_of_succ_lt hj⟩ < lam ⟨j + 1, hj⟩) ∧
        (∀ hpos : 0 < m, mu ⟨m - 1, Nat.sub_lt hpos zero_lt_one⟩ < 1) ∧
        f.HasInterlacingRoots (aOp ℝ n f) := by
  have hdegA : (aOp ℝ n f).natDegree = m := by rw [natDegree_aOp hn f, hm]
  refine ⟨hdegA, ?_⟩
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [natDegree_zero] at hm; subst hm
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp, fun i ↦ Fin.elim0 i,
      fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, fun hpos ↦ (lt_irrefl 0 hpos).elim, ?_⟩
    simp [hasInterlacingRoots_iff]
  · set g : ℝ[X] := aOp ℝ n f
    set c : ℝ := f.leadingCoeff
    have hc_ne : c ≠ 0 := leadingCoeff_ne_zero.mpr hf0
    have hsign_lam : ∀ j : Fin m, 0 < (-1 : ℝ) ^ (m - j.1) * (g.eval (lam j) / c) := fun j ↦ by
      have hf_lam : f.eval (lam j) = 0 :=
        (mem_roots hf0).mp (hlam_roots ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
      rw [show g.eval (lam j) / c = 2 * (lam j - 1) * (f.derivative.eval (lam j) / c) by
          simp only [g, eval_aOp, hf_lam, mul_zero, add_zero]; ring,
        show (-1 : ℝ) ^ (m - j.1) = -((-1 : ℝ) ^ (m - 1 - j.1)) by
          rw [show m - j.1 = (m - 1 - j.1) + 1 by omega, pow_succ]; ring]
      have h1 : 0 < 2 * (1 - lam j) := by linarith [(hlam_Ioo j).2]
      have h2 := sign_derivative_at_ofFn hm hlam_mono hlam_roots j
      nlinarith
    have hsign_one : 0 < (-1 : ℝ) ^ 0 * (g.eval 1 / c) := by
      rw [pow_zero, one_mul, show g.eval 1 / c = (n : ℝ) * (f.eval 1 / c) by
        simp only [g, eval_aOp, sub_self, mul_zero, zero_mul, zero_add]; ring]
      exact mul_pos (Nat.cast_pos.mpr hn) (sign_eval_one_ofFn hf0 hm hlam_Ioo hlam_roots)
    have hmid : ∀ j : Fin m, ∃ r ∈ Set.Ioo (lam j)
        (if h : j.1 + 1 < m then lam ⟨j.1 + 1, h⟩ else 1), g.eval r = 0 := by
      intro j; split_ifs with hj
      · exact exists_root_Ioo_of_opp_sign (hlam_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
          (opp_sign_mul_lt_zero hc_ne (by omega : (m - (j.1 + 1)) + 1 = m - j.1)
            (hsign_lam ⟨j.1 + 1, hj⟩) (hsign_lam j))
      · have hj_sign := hsign_lam j
        rw [show m - j.1 = 1 by omega] at hj_sign
        exact exists_root_Ioo_of_opp_sign (hlam_Ioo j).2
          (opp_sign_mul_lt_zero hc_ne (by omega : 0 + 1 = 1) hsign_one hj_sign)
    choose mu hmu_Ioo hmu_eval using hmid
    have hmu_lt_next : ∀ (j : ℕ) (hj : j + 1 < m),
        mu ⟨j, Nat.lt_of_succ_lt hj⟩ < lam ⟨j + 1, hj⟩ := fun j hj ↦ by
      have hmem := hmu_Ioo ⟨j, Nat.lt_of_succ_lt hj⟩
      simp only [hj, ↓reduceDIte] at hmem
      exact hmem.2
    have hmu_mono : StrictMono mu := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact fun a ↦ Fin.elim0 a
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        exact Fin.strictMono_iff_lt_succ.mpr fun j ↦
          lt_trans (hmu_lt_next j.1 (Nat.succ_lt_succ j.2))
            (hmu_Ioo ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).1
    have hmu_roots : g.roots = (List.ofFn mu : Multiset ℝ) :=
      roots_eq_of_strictMono (aOp_ne_zero_of_pos hn hf0) hdegA hmu_mono hmu_eval
    have hmu_last : ∀ hpos : 0 < m, mu ⟨m - 1, Nat.sub_lt hpos zero_lt_one⟩ < 1 := fun hpos ↦ by
      have hmem := hmu_Ioo ⟨m - 1, Nat.sub_lt hpos zero_lt_one⟩
      have hnot : ¬ (m - 1 + 1 < m) := by omega
      simp only [hnot, ↓reduceDIte] at hmem; exact hmem.2
    refine ⟨mu, hmu_mono, hmu_roots, fun j ↦ (hmu_Ioo j).1, hmu_lt_next, hmu_last, ?_⟩
    rw [hasInterlacingRoots_iff, sortedRootsDesc_of_strictMono hlam_mono hlam_roots,
      sortedRootsDesc_of_strictMono hmu_mono hmu_roots]
    simp only [List.length_reverse, List.length_ofFn, List.getElem_reverse, List.getElem_ofFn]
    refine ⟨Or.inl True.intro, fun i hi _ ↦ (hmu_Ioo ⟨m - 1 - i, by omega⟩).1.le,
      fun i hi hi' ↦ ?_⟩
    convert (hmu_lt_next (m - 1 - (i + 1)) (by omega)).le using 2; ext; dsimp only; omega

/-- Lemma `\label{lem:Bn-interlacing}`: for `n ≥ 1`, if `f ≠ 0` has `m = f.natDegree` strictly
increasing roots `lam : Fin m → ℝ` in `(0, 1)`, then `bOp ℝ n f` has degree `m + 1`, `m + 1`
strictly increasing roots `nu : Fin (m + 1) → ℝ` strictly interlacing `lam` inside `(0, 1)`, and
`f.HasInterlacingRoots (bOp ℝ n f)`. -/
theorem strictInterlacing_bOp {n : ℕ} (hn : 1 ≤ n) {f : ℝ[X]} (hf0 : f ≠ 0) {m : ℕ}
    (hm : f.natDegree = m) (lam : Fin m → ℝ) (hlam_mono : StrictMono lam)
    (hlam_Ioo : ∀ j, lam j ∈ Set.Ioo (0 : ℝ) 1)
    (hlam_roots : f.roots = (List.ofFn lam : Multiset ℝ)) :
    (bOp ℝ n f).natDegree = m + 1 ∧
      ∃ nu : Fin (m + 1) → ℝ,
        StrictMono nu ∧
        (bOp ℝ n f).roots = (List.ofFn nu : Multiset ℝ) ∧
        0 < nu ⟨0, Nat.succ_pos m⟩ ∧
        (∀ j : Fin m,
          nu ⟨j.1, Nat.lt_succ_of_lt j.2⟩ < lam j ∧
            lam j < nu ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) ∧
        nu ⟨m, Nat.lt_succ_self m⟩ < 1 ∧
        f.HasInterlacingRoots (bOp ℝ n f) := by
  have hdegB : (bOp ℝ n f).natDegree = m + 1 := by rw [natDegree_bOp n hf0, hm]
  set g : ℝ[X] := bOp ℝ n f
  set c : ℝ := f.leadingCoeff
  have hc_ne : c ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have hsign_zero : 0 < (-1 : ℝ) ^ (m + 1) * (g.eval 0 / c) := by
    rw [show g.eval 0 / c = -(f.eval 0 / c) by
      simp only [g, eval_bOp, mul_zero, zero_mul, zero_sub, zero_add, neg_one_mul]; ring, pow_succ]
    linarith [sign_eval_zero_ofFn hf0 hm hlam_Ioo hlam_roots]
  have hsign_lam : ∀ j : Fin m, 0 < (-1 : ℝ) ^ (m - j.1) * (g.eval (lam j) / c) := fun j ↦ by
    have hf_lam : f.eval (lam j) = 0 :=
      (mem_roots hf0).mp (hlam_roots ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
    rw [show g.eval (lam j) / c = 2 * lam j * (lam j - 1) * (f.derivative.eval (lam j) / c) by
        simp only [g, eval_bOp, hf_lam, mul_zero, add_zero]; ring,
      show (-1 : ℝ) ^ (m - j.1) = -((-1 : ℝ) ^ (m - 1 - j.1)) by
        rw [show m - j.1 = (m - 1 - j.1) + 1 by omega, pow_succ]; ring]
    obtain ⟨h0, h1⟩ := hlam_Ioo j
    have hpos : 0 < 2 * lam j * (1 - lam j) := by nlinarith
    have h2 := sign_derivative_at_ofFn hm hlam_mono hlam_roots j
    nlinarith
  have hsign_one : 0 < (-1 : ℝ) ^ 0 * (g.eval 1 / c) := by
    rw [pow_zero, one_mul, show g.eval 1 / c = (n : ℝ) * (f.eval 1 / c) by
      simp only [g, eval_bOp, sub_self, mul_zero, zero_mul, zero_add]; ring]
    exact mul_pos (Nat.cast_pos.mpr hn) (sign_eval_one_ofFn hf0 hm hlam_Ioo hlam_roots)
  let pt : Fin (m + 2) → ℝ := fun i ↦
    if h0 : i.1 = 0 then 0 else if hm1 : i.1 = m + 1 then 1 else lam ⟨i.1 - 1, by omega⟩
  have hpt_mono : StrictMono pt := fun a b hab ↦ by
    have hab' : a.1 < b.1 := hab; dsimp only [pt]
    split_ifs with ha0 ham1 hb0 hbm1
    · omega
    · exact zero_lt_one
    · exact (hlam_Ioo ⟨b.1 - 1, by omega⟩).1
    · omega
    · omega
    · omega
    · omega
    · exact (hlam_Ioo ⟨a.1 - 1, by omega⟩).2
    · exact hlam_mono (Fin.mk_lt_mk.mpr (by omega))
  have hpt_sign : ∀ i : Fin (m + 2),
      0 < (-1 : ℝ) ^ (m + 1 - i.1) * (g.eval (pt i) / c) := fun i ↦ by
    dsimp only [pt]
    split_ifs with h0 hm1
    · rw [h0, Nat.sub_zero]; exact hsign_zero
    · rw [hm1, Nat.sub_self]; exact hsign_one
    · rw [show m + 1 - i.1 = m - (i.1 - 1) by omega]; exact hsign_lam ⟨i.1 - 1, by omega⟩
  have hmid : ∀ j : Fin (m + 1),
      ∃ r ∈ Set.Ioo (pt ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (pt ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩),
        g.eval r = 0 := fun j ↦
    exists_root_Ioo_of_opp_sign (hpt_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1)))
      (opp_sign_mul_lt_zero hc_ne (by omega : (m + 1 - (j.1 + 1)) + 1 = m + 1 - j.1)
        (hpt_sign ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) (hpt_sign ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
  choose nu hnu_Ioo hnu_eval using hmid
  have hnu_mono : StrictMono nu :=
    Fin.strictMono_iff_lt_succ.mpr fun j ↦
      lt_trans (hnu_Ioo ⟨j.1, Nat.lt_succ_of_lt j.2⟩).2
        (hnu_Ioo ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).1
  have hnu_roots : g.roots = (List.ofFn nu : Multiset ℝ) :=
    roots_eq_of_strictMono (bOp_ne_zero n hf0) hdegB hnu_mono hnu_eval
  have hpt0 : pt ⟨0, Nat.succ_pos (m + 1)⟩ = 0 := by simp [pt]
  have hptm1 : pt ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = 1 := by simp [pt]
  have hpt_lam : ∀ j : Fin m, pt ⟨j.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.2)⟩ = lam j :=
    fun j ↦ by
      have hne : j.1 + 1 ≠ m + 1 := by omega
      simp only [pt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hne]; congr 1
  refine ⟨hdegB, nu, hnu_mono, hnu_roots, hpt0 ▸ (hnu_Ioo ⟨0, Nat.succ_pos m⟩).1, fun j ↦ ?_,
    hptm1 ▸ (hnu_Ioo ⟨m, Nat.lt_succ_self m⟩).2, ?_⟩
  · have h1 := (hnu_Ioo ⟨j.1, Nat.lt_succ_of_lt j.2⟩).2
    have h2 := (hnu_Ioo ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).1
    rw [hpt_lam j] at h1 h2; exact ⟨h1, h2⟩
  · rw [hasInterlacingRoots_iff, sortedRootsDesc_of_strictMono hlam_mono hlam_roots,
      sortedRootsDesc_of_strictMono hnu_mono hnu_roots]
    simp only [List.length_reverse, List.length_ofFn, List.getElem_reverse, List.getElem_ofFn]
    refine ⟨Or.inr True.intro, fun i hi _ ↦ ?_, fun i hi hi' ↦ ?_⟩
    · have h2 := (hnu_Ioo ⟨(m - 1 - i) + 1, by omega⟩).1
      rw [hpt_lam ⟨m - 1 - i, by omega⟩] at h2; convert h2.le using 2; ext; dsimp only; omega
    · have h1 := (hnu_Ioo ⟨m - 1 - i, by omega⟩).2
      rw [hpt_lam ⟨m - 1 - i, by omega⟩] at h1; convert h1.le using 2; ext; dsimp only; omega

/-- Remark (`article4.tex`, lines 1080–1086): for `n = 0`, `(bOp ℝ 0 f).eval 1 = 0` for every
polynomial `f : ℝ[X]`. -/
theorem eval_bOp_zero_one (f : ℝ[X]) : (bOp ℝ 0 f).eval 1 = 0 := by rw [eval_bOp]; ring

private lemma two_roots_ge_of_sign_change {g : ℝ[X]} (hg0 : g ≠ 0)
    (h1 : 0 < g.eval (7 / 10)) (h2 : g.eval (9 / 10) < 0) (h3 : 0 < g.eval 1) :
    2 ≤ (g.roots.filter fun x ↦ (7 / 10 : ℝ) ≤ x).card := by
  obtain ⟨r₁, hr₁_Ioo, hr₁⟩ := intermediate_value_Ioo' (by norm_num : (7 / 10 : ℝ) ≤ 9 / 10)
    g.continuous.continuousOn ⟨h2, h1⟩
  obtain ⟨r₂, hr₂_Ioo, hr₂⟩ := intermediate_value_Ioo (by norm_num : (9 / 10 : ℝ) ≤ 1)
    g.continuous.continuousOn ⟨h2, h3⟩
  have hne : r₁ ≠ r₂ := by linarith [hr₁_Ioo.2, hr₂_Ioo.1]
  have hle : (r₁ ::ₘ ({r₂} : Multiset ℝ)) ≤ g.roots :=
    (Multiset.cons_le_of_notMem (by simp [hne])).mpr
      ⟨(mem_roots hg0).mpr hr₁, Multiset.singleton_le.mpr ((mem_roots hg0).mpr hr₂)⟩
  have hflt := Multiset.card_le_card (Multiset.filter_le_filter (fun x ↦ (7 / 10 : ℝ) ≤ x) hle)
  have h1_ge : (7 / 10 : ℝ) ≤ r₁ := hr₁_Ioo.1.le
  have h2_ge : (7 / 10 : ℝ) ≤ r₂ := by linarith [hr₂_Ioo.1]
  have hpair : ((r₁ ::ₘ ({r₂} : Multiset ℝ)).filter fun x ↦ (7 / 10 : ℝ) ≤ x).card = 2 := by
    rw [Multiset.filter_cons, ite_eq_left h1_ge, Multiset.filter_singleton, ite_eq_left h2_ge]; rfl
  omega

private lemma not_interlacing_of_filter_card {f g : ℝ[X]} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hf_cnt : (f.roots.filter fun x ↦ (7 / 10 : ℝ) ≤ x).card = 0)
    (hg_cnt : 2 ≤ (g.roots.filter fun x ↦ (7 / 10 : ℝ) ≤ x).card) :
    ¬ f.HasInterlacingRoots g ∧ ¬ g.HasInterlacingRoots f ∧ ¬ f.BrandenInterlaces g := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have h := ((hasInterlacingRoots_iff_count_ge f g).mp h1).2 (7 / 10); omega
  · have h := ((hasInterlacingRoots_iff_count_ge g f).mp h2).2 (7 / 10); omega
  · have h := ((hasInterlacingRoots_iff_count_ge f g).mp
      (h3.hasInterlacingRoots hf0 hg0)).2 (7 / 10); omega

private lemma counterexample_quad_props :
    AllRootsInIoo ((X - C (13 / 20 : ℝ)) * (X - C (67 / 100))) 0 1 ∧
      ((X - C (13 / 20 : ℝ)) * (X - C (67 / 100))).roots.Nodup ∧
      (((X - C (13 / 20 : ℝ)) * (X - C (67 / 100))).roots.filter
        fun x ↦ (7 / 10 : ℝ) ≤ x).card = 0 ∧
      ((X - C (13 / 20 : ℝ)) * (X - C (67 / 100))).derivative =
        (X - C (67 / 100)) + (X - C (13 / 20)) ∧
      ((X - C (13 / 20 : ℝ)) * (X - C (67 / 100))).derivative.derivative = 2 := by
  have hf0 : (X - C (13 / 20 : ℝ)) * (X - C (67 / 100)) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have hroots : ((X - C (13 / 20 : ℝ)) * (X - C (67 / 100))).roots =
      (13 / 20 : ℝ) ::ₘ ({67 / 100} : Multiset ℝ) := by
    rw [roots_mul hf0, roots_X_sub_C, roots_X_sub_C]; rfl
  refine ⟨⟨(Splits.X_sub_C _).mul (Splits.X_sub_C _), hf0, fun r hr ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hroots, Multiset.mem_cons, Multiset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> norm_num
  · rw [hroots]; exact Multiset.nodup_cons.mpr ⟨by norm_num, Multiset.nodup_singleton _⟩
  · rw [hroots, Multiset.filter_cons, ite_eq_right (by norm_num : ¬ ((7 / 10 : ℝ) ≤ 13 / 20)),
      Multiset.filter_singleton, ite_eq_right (by norm_num : ¬ ((7 / 10 : ℝ) ≤ 67 / 100))]; rfl
  · simp [derivative_mul]
  · simp [derivative_mul]; norm_num

/-- Remark counterexample (`article4.tex`, lines 1088–1110): for
`f = (X - C (13 / 20)) * (X - C (67 / 100))`, `AllRootsInIoo f 0 1` and `f.roots.Nodup` hold,
yet neither `f.HasInterlacingRoots (dXi ℝ f)` nor `(dXi ℝ f).HasInterlacingRoots f` nor
`f.BrandenInterlaces (dXi ℝ f)` holds. -/
theorem not_interlacing_dXi_counterexample :
    let f : ℝ[X] := (X - C (13 / 20)) * (X - C (67 / 100))
    AllRootsInIoo f 0 1 ∧ f.roots.Nodup ∧
      ¬ f.HasInterlacingRoots (dXi ℝ f) ∧
      ¬ (dXi ℝ f).HasInterlacingRoots f ∧
      ¬ f.BrandenInterlaces (dXi ℝ f) := by
  intro f
  obtain ⟨hf_oo, hnd, hf_cnt, hd1, hd2⟩ := counterexample_quad_props
  change ((f.roots.filter fun x ↦ (7 / 10 : ℝ) ≤ x).card = 0) at hf_cnt
  refine ⟨hf_oo, hnd, not_interlacing_of_filter_card hf_oo.ne_zero (dXi_ne_zero hf_oo.ne_zero)
    hf_cnt (two_roots_ge_of_sign_change (dXi_ne_zero hf_oo.ne_zero) ?_ ?_ ?_)⟩
  · rw [eval_dXi, hd2, hd1]
    simp only [f, eval_ofNat, eval_add, eval_mul, eval_sub, eval_X, eval_C]; norm_num
  · rw [eval_dXi, hd2, hd1]
    simp only [f, eval_ofNat, eval_add, eval_mul, eval_sub, eval_X, eval_C]; norm_num
  · rw [eval_dXi_one]; simp only [f, eval_mul, eval_sub, eval_X, eval_C]; norm_num

/-- Remark counterexample (`article4.tex`, lines 1088–1110): for
`f = (X - C (13 / 20)) * (X - C (67 / 100))`, `AllRootsInIoo f 0 1` and `f.roots.Nodup` hold,
yet neither `f.HasInterlacingRoots (dLambda ℝ f)` nor `(dLambda ℝ f).HasInterlacingRoots f` nor
`f.BrandenInterlaces (dLambda ℝ f)` holds. -/
theorem not_interlacing_dLambda_counterexample :
    let f : ℝ[X] := (X - C (13 / 20)) * (X - C (67 / 100))
    AllRootsInIoo f 0 1 ∧ f.roots.Nodup ∧
      ¬ f.HasInterlacingRoots (dLambda ℝ f) ∧
      ¬ (dLambda ℝ f).HasInterlacingRoots f ∧
      ¬ f.BrandenInterlaces (dLambda ℝ f) := by
  intro f
  obtain ⟨hf_oo, hnd, hf_cnt, hd1, hd2⟩ := counterexample_quad_props
  change ((f.roots.filter fun x ↦ (7 / 10 : ℝ) ≤ x).card = 0) at hf_cnt
  refine ⟨hf_oo, hnd, not_interlacing_of_filter_card hf_oo.ne_zero (dLambda_ne_zero hf_oo.ne_zero)
    hf_cnt (two_roots_ge_of_sign_change (dLambda_ne_zero hf_oo.ne_zero) ?_ ?_ ?_)⟩
  · rw [eval_dLambda, hd2, hd1]
    simp only [f, eval_ofNat, eval_add, eval_mul, eval_sub, eval_X, eval_C]; norm_num
  · rw [eval_dLambda, hd2, hd1]
    simp only [f, eval_ofNat, eval_add, eval_mul, eval_sub, eval_X, eval_C]; norm_num
  · rw [eval_dLambda_one]; simp only [f, eval_mul, eval_sub, eval_X, eval_C]; norm_num

end Interlacing

section ProperPosition

/-- Definition `\label{def:proper-position}` (`article4.tex`, lines 1112–1116): real polynomials
`f, g : ℝ[X]` are in proper position if `g(z) + i f(z)` has no roots in the open upper half
plane `{z : ℂ | 0 < z.im}` (equivalently `IsHalfPlaneStable`). -/
def InProperPosition (f g : ℝ[X]) : Prop :=
  (g.map (algebraMap ℝ ℂ) + C Complex.I * f.map (algebraMap ℝ ℂ)).IsHalfPlaneStable

theorem inProperPosition_def (f g : ℝ[X]) :
    InProperPosition f g ↔
      (g.map (algebraMap ℝ ℂ) + C Complex.I * f.map (algebraMap ℝ ℂ)).IsHalfPlaneStable :=
  Iff.rfl

@[simp, grind =]
theorem inProperPosition_iff (f g : ℝ[X]) :
    InProperPosition f g ↔
      ∀ z : ℂ, 0 < z.im →
        (g.map (algebraMap ℝ ℂ) + C Complex.I * f.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  rw [inProperPosition_def, isHalfPlaneStable_iff_forall]

theorem inProperPosition_bOp (n : ℕ) {f g : ℝ[X]} (h : InProperPosition f g) :
    InProperPosition (bOp ℝ n f) (bOp ℝ n g) := by
  rw [inProperPosition_def, ← complexBOp_map_real, ← complexBOp_map_real,
    ← complexBOp_C_mul, ← complexBOp_add]
  exact isHalfPlaneStable_complexBOp n h

theorem inProperPosition_aOp_of_pos (n : ℕ) (hn : 1 ≤ n) {f g : ℝ[X]}
    (h : InProperPosition f g) : InProperPosition (aOp ℝ n f) (aOp ℝ n g) := by
  rw [inProperPosition_def, ← complexAOp_map_real, ← complexAOp_map_real,
    ← complexAOp_C_mul, ← complexAOp_add]
  exact isHalfPlaneStable_complexAOp_of_pos n hn h

/-- Lemma `\label{lem:proper-position-preservation}`: $\mathcal{D}_{\Xi}$ preserves proper
position. -/
theorem inProperPosition_dXi {f g : ℝ[X]} (h : InProperPosition f g) :
    InProperPosition (dXi ℝ f) (dXi ℝ g) := by
  rw [dXi_eq_aOp_comp_bOp, LinearMap.comp_apply, LinearMap.comp_apply]
  exact inProperPosition_aOp_of_pos 1 le_rfl (inProperPosition_bOp 1 h)

/-- Lemma `\label{lem:proper-position-preservation}`: $\mathcal{D}_{\Lambda}$ preserves proper
position. -/
theorem inProperPosition_dLambda {f g : ℝ[X]} (h : InProperPosition f g) :
    InProperPosition (dLambda ℝ f) (dLambda ℝ g) := by
  rw [dLambda_eq_aOp_comp_bOp, LinearMap.comp_apply, LinearMap.comp_apply]
  exact inProperPosition_aOp_of_pos 2 (by omega) (inProperPosition_bOp 2 h)

private lemma im_aeval_div_nonpos_of_brandenInterlaces {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted)
    (h : f.BrandenInterlaces g) {z : ℂ} (hz : 0 < z.im) :
    (aeval z f / aeval z g).im ≤ 0 := by
  obtain ⟨d, f₀, g₀, hd, hf₀, hg₀, hcop, rfl, rfl⟩ :=
    exists_isCoprime_factor_of_isPosLeadRealRooted hf hg
  have h₀ := (brandenInterlaces_mul_iff_of_isPosLeadRealRooted hd).mp h
  have hdz : aeval z d ≠ 0 := IsRealHyperbolic.aeval_ne_zero_of_im_pos hd.splits hd.ne_zero hz
  rw [map_mul, map_mul, mul_div_mul_left _ _ hdz]
  rcases Nat.eq_zero_or_pos g₀.natDegree with hdeg0 | _
  · have hfd0 : f₀.natDegree = 0 := by
      rcases h₀.natDegree_eq_or_succ hf₀.ne_zero hg₀.ne_zero with h1 | h1 <;> omega
    rw [eq_C_of_natDegree_eq_zero hfd0, eq_C_of_natDegree_eq_zero hdeg0, aeval_C, aeval_C]
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_div, Complex.ofReal_im, le_rfl]
  · have hint := h₀.hasInterlacingRoots hf₀.ne_zero hg₀.ne_zero
    have hnd := hint.nodup_right_of_isCoprime hf₀.ne_zero hg₀.ne_zero hcop
    have hdeg_le : f₀.natDegree ≤ g₀.natDegree := by
      rcases h₀.natDegree_eq_or_succ hf₀.ne_zero hg₀.ne_zero with h1 | h1 <;> omega
    let k := g₀.sortedRootsDesc.length
    have hk_len : k = g₀.natDegree := length_sortedRootsDesc_of_splits hg₀.splits
    let b : Fin k → ℝ := fun i ↦ g₀.sortedRootsDesc[i.1]
    let q : Fin k → ℝ[X] := fun i ↦
      C g₀.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (X - C (b j))
    have hprod_g : g₀ = C g₀.leadingCoeff * ∏ j : Fin k, (X - C (b j)) := by
      conv_lhs =>
        rw [hg₀.splits.eq_prod_roots, ← coe_sortedRootsDesc g₀,
          ← List.ofFn_getElem (xs := g₀.sortedRootsDesc)]
      simp only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn]
      rw [List.prod_ofFn]; rfl
    have hq_mul : ∀ i : Fin k, (X - C (b i)) * q i = g₀ := fun i ↦ by
      conv_rhs => rw [hprod_g, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [q]; ring
    have hq_self : ∀ i : Fin k, (q i).eval (b i) = g₀.derivative.eval (b i) := fun i ↦ by
      have hd_eq := congrArg (fun p : ℝ[X] ↦ p.derivative.eval (b i)) (hq_mul i)
      simpa [derivative_mul, derivative_sub, derivative_X, derivative_C] using hd_eq
    have hq_ne : ∀ i : Fin k, q i ≠ 0 := fun i h0 ↦
      hg₀.ne_zero (by have := hq_mul i; rw [h0, mul_zero] at this; exact this.symm)
    have hq_deg : ∀ i : Fin k, (q i).natDegree < g₀.natDegree := fun i ↦ by
      have h1 := congrArg natDegree (hq_mul i).symm
      rw [natDegree_mul (X_sub_C_ne_zero _) (hq_ne i), natDegree_X_sub_C] at h1; omega
    let c₀ : ℝ := if f₀.natDegree = g₀.natDegree then f₀.leadingCoeff / g₀.leadingCoeff else 0
    let r : ℝ[X] := f₀ - C c₀ * g₀
    let P : ℝ[X] := ∑ i : Fin k, C (f₀.eval (b i) / g₀.derivative.eval (b i)) * q i
    have hP_eq_r : P = r := by
      by_contra hne; have hsub0 : P - r ≠ 0 := sub_ne_zero.mpr hne
      have hdeg_r : r.degree < g₀.degree := by
        rw [degree_eq_natDegree hg₀.ne_zero, degree_lt_iff_coeff_zero]; intro m hm
        simp only [r, c₀, coeff_sub, coeff_C_mul]
        by_cases heq : f₀.natDegree = g₀.natDegree
        · simp only [heq, ↓reduceIte]
          rcases eq_or_lt_of_le hm with rfl | hgt
          · rw [show f₀.coeff g₀.natDegree = f₀.leadingCoeff by rw [leadingCoeff, heq],
              show g₀.coeff g₀.natDegree = g₀.leadingCoeff from rfl,
              div_mul_cancel₀ _ hg₀.leadingCoeff_pos.ne', sub_self]
          · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt hgt,
              mul_zero, sub_zero]
        · simp only [heq, ↓reduceIte, zero_mul, sub_zero]
          exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hdeg_P : P.degree < g₀.degree := by
        have hbot : (⊥ : WithBot ℕ) < g₀.degree := by
          rw [degree_eq_natDegree hg₀.ne_zero]; exact WithBot.bot_lt_coe _
        exact lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff hbot).mpr fun i _ ↦
          lt_of_le_of_lt ((degree_mul_le _ _).trans (add_le_of_nonpos_left degree_C_le))
            (by rw [degree_eq_natDegree (hq_ne i), degree_eq_natDegree hg₀.ne_zero]
                exact WithBot.coe_lt_coe.mpr (hq_deg i)))
      have hdeg_sub : (P - r).natDegree < g₀.natDegree := by
        have hlt := lt_of_le_of_lt (degree_sub_le P r) (max_lt hdeg_P hdeg_r)
        rw [degree_eq_natDegree hsub0, degree_eq_natDegree hg₀.ne_zero] at hlt; exact_mod_cast hlt
      have hb_inj : Function.Injective b := fun i j hij ↦
        Fin.ext ((List.Nodup.getElem_inj_iff ((nodup_sortedRootsDesc_iff g₀).mpr hnd)).mp hij)
      have hsub_roots : ∀ i : Fin k, b i ∈ (P - r).roots.toFinset := fun i ↦ by
        rw [Multiset.mem_toFinset, mem_roots hsub0, IsRoot.def, eval_sub, sub_eq_zero]
        have hPe : P.eval (b i) = f₀.eval (b i) := by
          change (evalRingHom (b i)) P = f₀.eval (b i)
          simp only [P, map_sum, coe_evalRingHom, eval_mul, eval_C]
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by
              simp only [q, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
              rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩)
                (sub_self _), mul_zero, mul_zero]) (fun h ↦ (h (Finset.mem_univ _)).elim),
            hq_self i, div_mul_cancel₀ _ fun h0 ↦ by
              have := eval_derivative_sortedRootsDesc_sign_pos hg₀ hnd i.2
              rw [h0, mul_zero] at this; exact lt_irrefl 0 this]
        have hgb : g₀.eval (b i) = 0 :=
          (mem_roots hg₀.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem i.2))
        simp [r, hPe, hgb]
      have hcard := Finset.card_le_card_of_injOn b (s := Finset.univ)
        (fun i _ ↦ hsub_roots i) (fun i _ j _ hij ↦ hb_inj hij)
      have hcard2 := (Multiset.toFinset_card_le _).trans (card_roots' (P - r))
      rw [Finset.card_univ, Fintype.card_fin, hk_len] at hcard; omega
    have hf₀_eq : f₀ = C c₀ * g₀ + P := by rw [hP_eq_r]; simp [r]
    have hg₀z : aeval z g₀ ≠ 0 := IsRealHyperbolic.aeval_ne_zero_of_im_pos hg₀.splits hg₀.ne_zero hz
    have hzbi : ∀ i : Fin k, z - (b i : ℂ) ≠ 0 := fun i h0 ↦ by
      have := congrArg Complex.im h0; simp at this; linarith
    have hdiv_eq : aeval z f₀ / aeval z g₀ = (c₀ : ℂ) +
        ∑ i : Fin k, ((f₀.eval (b i) / g₀.derivative.eval (b i) : ℝ) : ℂ) *
          (z - (b i : ℂ))⁻¹ := by
      conv_lhs => arg 1; rw [hf₀_eq]
      simp only [P, map_add, map_mul, map_sum, aeval_C,
        show (algebraMap ℝ ℂ) = Complex.ofReal from rfl]
      rw [add_div, mul_div_cancel_right₀ _ hg₀z, Finset.sum_div]
      refine congrArg ((c₀ : ℂ) + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hmul_z : (z - (b i : ℂ)) * aeval z (q i) = aeval z g₀ := by
        simpa [aeval_X, aeval_C] using congrArg (aeval z) (hq_mul i)
      have hq_div : aeval z (q i) / aeval z g₀ = (z - (b i : ℂ))⁻¹ := by
        rw [div_eq_iff hg₀z, eq_inv_mul_iff_mul_eq₀ (hzbi i)]; exact hmul_z
      rw [mul_div_assoc, hq_div]
    rw [hdiv_eq, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_sum]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hcoeff_pos : 0 < f₀.eval (b i) / g₀.derivative.eval (b i) := by
      have hdiv := div_pos
        (eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime hf₀ hg₀ hcop h₀ i.2)
        (eval_derivative_sortedRootsDesc_sign_pos hg₀ hnd i.2)
      rwa [mul_div_mul_left _ _ (pow_ne_zero i.1 (by norm_num : (-1 : ℝ) ≠ 0))] at hdiv
    have him_neg : ((z - (b i : ℂ))⁻¹).im < 0 := by
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (by simp [hz]) (Complex.normSq_pos.mpr (hzbi i))
    exact (mul_neg_of_pos_of_neg hcoeff_pos him_neg).le

private lemma multiset_prod_lt_of_le_of_lt {α : Type*} {s : Multiset α}
    {f₁ f₂ : α → ℝ} (hle : ∀ x ∈ s, 0 ≤ f₁ x ∧ f₁ x ≤ f₂ x) (hpos₂ : ∀ x ∈ s, 0 < f₂ x)
    {x₀ : α} (hx₀ : x₀ ∈ s) (hlt : f₁ x₀ < f₂ x₀) :
    (s.map f₁).prod < (s.map f₂).prod := by
  classical
  rw [← Multiset.cons_erase hx₀, Multiset.map_cons, Multiset.map_cons,
    Multiset.prod_cons, Multiset.prod_cons]
  have hind : ∀ t : Multiset α, (∀ x ∈ t, 0 ≤ f₁ x ∧ f₁ x ≤ f₂ x) → (∀ x ∈ t, 0 < f₂ x) →
      (t.map f₁).prod ≤ (t.map f₂).prod ∧ 0 < (t.map f₂).prod := fun t ↦
    Multiset.induction_on t (fun _ _ ↦ ⟨le_rfl, zero_lt_one⟩) fun a t ih ht1 ht2 ↦ by
      obtain ⟨hle_t, hpos_t⟩ := ih (fun x hx ↦ ht1 x (Multiset.mem_cons_of_mem hx))
        (fun x hx ↦ ht2 x (Multiset.mem_cons_of_mem hx))
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
      have ha1 := ht1 a (Multiset.mem_cons_self a t)
      have hnn : 0 ≤ (t.map f₁).prod := Multiset.prod_nonneg fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
        exact (ht1 x (Multiset.mem_cons_of_mem hx)).1
      exact ⟨mul_le_mul ha1.2 hle_t hnn (ha1.1.trans ha1.2),
        mul_pos (ht2 a (Multiset.mem_cons_self a t)) hpos_t⟩
  obtain ⟨hprod_le, hprod_pos₂⟩ := hind (s.erase x₀)
    (fun x hx ↦ hle x (Multiset.mem_of_mem_erase hx))
    (fun x hx ↦ hpos₂ x (Multiset.mem_of_mem_erase hx))
  set P₁ := ((s.erase x₀).map f₁).prod
  set P₂ := ((s.erase x₀).map f₂).prod
  have h1 : f₁ x₀ * P₁ ≤ f₁ x₀ * P₂ :=
    sub_nonneg.mp (by rw [← mul_sub]; exact mul_nonneg (hle x₀ hx₀).1 (sub_nonneg.mpr hprod_le))
  have h2 : f₁ x₀ * P₂ < f₂ x₀ * P₂ :=
    sub_pos.mp (by rw [← sub_mul]; exact mul_pos (sub_pos.mpr hlt) hprod_pos₂)
  exact lt_of_le_of_lt h1 h2

private lemma brandenInterlaces_of_inProperPosition {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted)
    (hP : InProperPosition f g) : f.BrandenInterlaces g := by
  set P : ℂ[X] := g.map (algebraMap ℝ ℂ) + C Complex.I * f.map (algebraMap ℝ ℂ)
  have hP0 : P ≠ 0 := hP.ne_zero
  by_cases him_zero : ∀ w ∈ P.roots, w.im = 0
  · let R : ℝ[X] := (P.roots.map fun w ↦ X - C w.re).prod
    have hR_monic : R.Monic := monic_multiset_prod_of_monic _ _ fun w _ ↦ monic_X_sub_C w.re
    have hR_splits : R.Splits := by
      dsimp only [R]
      induction P.roots using Multiset.induction_on with
      | empty => simp
      | cons w s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons]
        exact (Splits.X_sub_C w.re).mul ih
    have hR_pos : R.IsPosLeadRealRooted :=
      ⟨hR_splits, by rw [hR_monic.leadingCoeff]; exact zero_lt_one⟩
    have hR_map : R.map (algebraMap ℝ ℂ) = (P.roots.map fun w ↦ X - C w).prod := by
      rw [Polynomial.map_multiset_prod, Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun w hw ↦ ?_)
      have hw_eq : (w.re : ℂ) = w := Complex.ext rfl (by simp [him_zero w hw])
      simp [hw_eq]
    have hP_eq : P = C P.leadingCoeff * R.map (algebraMap ℝ ℂ) := by
      rw [hR_map]; exact (IsAlgClosed.splits P).eq_prod_roots
    set a : ℝ := P.leadingCoeff.re
    set b : ℝ := P.leadingCoeff.im
    have hg_eq : g = C a * R := by
      ext k
      have hck := congrArg Complex.re (congrArg (fun p : ℂ[X] ↦ p.coeff k) hP_eq)
      simp only [P, coeff_add, coeff_C_mul, coeff_map, Complex.coe_algebraMap, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im,
        mul_zero, sub_zero, add_zero] at hck
      simpa [a, coeff_C_mul] using hck
    have hf_eq : f = C b * R := by
      ext k
      have hck := congrArg Complex.im (congrArg (fun p : ℂ[X] ↦ p.coeff k) hP_eq)
      simp only [P, coeff_add, coeff_C_mul, coeff_map, Complex.coe_algebraMap, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, one_mul,
        zero_mul, zero_add] at hck
      simpa [b, coeff_C_mul] using hck
    have ha_pos : 0 < a := by
      have hlc := hg.leadingCoeff_pos
      rwa [hg_eq, leadingCoeff_mul, leadingCoeff_C, hR_monic.leadingCoeff, mul_one] at hlc
    have hb_pos : 0 < b := by
      have hlc := hf.leadingCoeff_pos
      rwa [hf_eq, leadingCoeff_mul, leadingCoeff_C, hR_monic.leadingCoeff, mul_one] at hlc
    rw [hf_eq, hg_eq]
    exact ((brandenInterlaces_self hR_pos).mul_C_left hb_pos).mul_C_right ha_pos
  · push Not at him_zero
    obtain ⟨w₀, hw₀, hw₀_im⟩ := him_zero
    have hw_le : ∀ w ∈ P.roots, w.im ≤ 0 := fun w hw ↦
      not_lt.mp fun hlt ↦ hP.eval_ne_zero hlt ((mem_roots hP0).mp hw)
    have hw₀_neg : w₀.im < 0 := lt_of_le_of_ne (hw_le w₀ hw₀) hw₀_im
    have him_lt : ∀ z : ℂ, 0 < z.im → (aeval z f / aeval z g).im < 0 := by
      intro z hz
      have hgz : aeval z g ≠ 0 := IsRealHyperbolic.aeval_ne_zero_of_im_pos hg.splits hg.ne_zero hz
      have hP_prod : P = C P.leadingCoeff * (P.roots.map fun w ↦ X - C w).prod :=
        (IsAlgClosed.splits P).eq_prod_roots
      have hnorm_prod : ∀ s : Multiset ℂ,
          Complex.normSq s.prod = (s.map Complex.normSq).prod := fun s ↦
        Multiset.induction_on s (by simp) fun x s ih ↦ by simp [Complex.normSq_mul, ih]
      have hnorm_eval : ∀ u : ℂ, Complex.normSq (P.eval u) =
          Complex.normSq P.leadingCoeff *
            (P.roots.map fun w ↦ Complex.normSq (u - w)).prod := fun u ↦ by
        conv_lhs => rw [hP_prod]
        simp only [eval_mul, eval_C, Complex.normSq_mul, eval_multiset_prod, Multiset.map_map,
          hnorm_prod, Function.comp_def, eval_sub, eval_X]
      have hdiff_w : ∀ w : ℂ, Complex.normSq (z - w) -
          Complex.normSq (starRingEnd ℂ z - w) = -4 * z.im * w.im := fun w ↦ by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re,
          Complex.conj_im]; ring
      have hnorm_lt : Complex.normSq (P.eval (starRingEnd ℂ z)) < Complex.normSq (P.eval z) := by
        rw [hnorm_eval, hnorm_eval]
        refine mul_lt_mul_of_pos_left (multiset_prod_lt_of_le_of_lt (s := P.roots)
          (f₁ := fun w ↦ Complex.normSq (starRingEnd ℂ z - w))
          (f₂ := fun w ↦ Complex.normSq (z - w))
          (fun w hw ↦ ⟨Complex.normSq_nonneg _, by
            have := hdiff_w w
            have h4 : 0 ≤ -4 * z.im * w.im := by nlinarith [hw_le w hw]
            linarith⟩)
          (fun w hw ↦ Complex.normSq_pos.mpr fun h0 ↦ by
            have him := congrArg Complex.im h0
            simp only [Complex.sub_im, Complex.zero_im] at him
            linarith [hw_le w hw])
          hw₀ (by
            have := hdiff_w w₀
            have h4 : 0 < -4 * z.im * w₀.im := by nlinarith
            linarith)) (Complex.normSq_pos.mpr (leadingCoeff_ne_zero.mpr hP0))
      have hPz : P.eval z = aeval z g + Complex.I * aeval z f := by
        simp [P, eval_map_algebraMap]
      have hPconj : P.eval (starRingEnd ℂ z) =
          starRingEnd ℂ (aeval z g) + Complex.I * starRingEnd ℂ (aeval z f) := by
        simp [P, eval_map_algebraMap, aeval_conj]
      set u : ℂ := aeval z g
      set v : ℂ := aeval z f
      have hid_diff : Complex.normSq (P.eval z) - Complex.normSq (P.eval (starRingEnd ℂ z)) =
          4 * (u.im * v.re - u.re * v.im) := by
        rw [hPz, hPconj]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring
      have hu2 : 0 < Complex.normSq u := Complex.normSq_pos.mpr hgz
      have him_div : (v / u).im = (u.re * v.im - u.im * v.re) / Complex.normSq u := by
        rw [Complex.div_im]; field_simp [hu2.ne']
      have hnum_neg : u.re * v.im - u.im * v.re < 0 := by linarith
      rw [him_div]
      exact div_neg_of_neg_of_pos hnum_neg hu2
    have hlin : ∀ α β : ℝ, (C α * f + C β * g).Splits := fun α β ↦ by
      by_cases h00 : α = 0 ∧ β = 0
      · rcases h00 with ⟨rfl, rfl⟩; simp
      · refine isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun z hz h0 ↦ ?_
        have hgz : aeval z g ≠ 0 := IsRealHyperbolic.aeval_ne_zero_of_im_pos hg.splits hg.ne_zero hz
        have hdiv0 : (α : ℂ) * (aeval z f / aeval z g) + (β : ℂ) = 0 := by
          simp only [map_add, map_mul, aeval_C] at h0; field_simp [hgz]; linear_combination h0
        have him0 := congrArg Complex.im hdiv0
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.zero_im] at him0
        have hα0 : α = 0 := (mul_eq_zero.mp him0).resolve_right (him_lt z hz).ne
        subst hα0
        simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_eq_zero] at hdiv0
        exact h00 ⟨rfl, hdiv0⟩
    rcases (splits_linearCombination_iff_brandenInterlaces_or hf hg).mp hlin with hfg | hgf
    · exact hfg
    · exfalso
      have hle := im_aeval_div_nonpos_of_brandenInterlaces hg hf hgf
        (by simp : (0 : ℝ) < Complex.I.im)
      have hlt := him_lt Complex.I (by simp)
      set w : ℂ := aeval Complex.I f / aeval Complex.I g
      have hw_ne : w ≠ 0 := by rintro h0; rw [h0, Complex.zero_im] at hlt; exact lt_irrefl 0 hlt
      have hinv : aeval Complex.I g / aeval Complex.I f = w⁻¹ := (inv_div _ _).symm
      rw [hinv, Complex.inv_im] at hle
      have hpos : 0 < -w.im / Complex.normSq w :=
        div_pos (neg_pos.mpr hlt) (Complex.normSq_pos.mpr hw_ne)
      linarith

/-- Equivalence between proper position and Brändén interlacing for positive-leading real-rooted
polynomials (`article4.tex`, lines 1114–1116). -/
theorem inProperPosition_iff_brandenInterlaces {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) :
    InProperPosition f g ↔ f.BrandenInterlaces g := by
  refine ⟨brandenInterlaces_of_inProperPosition hf hg, fun hfg ↦ ?_⟩
  refine (inProperPosition_iff f g).mpr fun z hz h0 ↦ ?_
  have hgz : aeval z g ≠ 0 := IsRealHyperbolic.aeval_ne_zero_of_im_pos hg.splits hg.ne_zero hz
  have hdiv : aeval z f / aeval z g = Complex.I := by
    simp only [eval_add, eval_mul, eval_C, eval_map_algebraMap] at h0
    rw [div_eq_iff hgz]
    linear_combination -Complex.I * h0 + Complex.I_sq * aeval z f
  have hle := im_aeval_div_nonpos_of_brandenInterlaces hf hg hfg hz
  rw [hdiv, Complex.I_im] at hle; linarith

/-- Corollary `\label{lem:proper-position-preservation}`: $\mathcal{D}_{\Xi}$ preserves Brändén
interlacing `f ≪ g`. -/
theorem brandenInterlaces_dXi {f g : ℝ[X]} (h : f.BrandenInterlaces g) :
    (dXi ℝ f).BrandenInterlaces (dXi ℝ g) := by
  rcases h with ⟨rfl, rfl | hg⟩ | ⟨rfl, hf⟩ | ⟨hf, hg, hfg⟩
  · rw [map_zero]; exact brandenInterlaces_zero_zero
  · rw [map_zero]; exact brandenInterlaces_zero_left (isPosLeadRealRooted_dXi hg)
  · rw [map_zero]; exact brandenInterlaces_zero_right (isPosLeadRealRooted_dXi hf)
  · exact (inProperPosition_iff_brandenInterlaces (isPosLeadRealRooted_dXi hf)
      (isPosLeadRealRooted_dXi hg)).mp
      (inProperPosition_dXi ((inProperPosition_iff_brandenInterlaces hf hg).mpr
        (brandenInterlaces_of_hasInterlacingRoots hf hg hfg)))

/-- Corollary `\label{lem:proper-position-preservation}`: $\mathcal{D}_{\Lambda}$ preserves Brändén
interlacing `f ≪ g`. -/
theorem brandenInterlaces_dLambda {f g : ℝ[X]} (h : f.BrandenInterlaces g) :
    (dLambda ℝ f).BrandenInterlaces (dLambda ℝ g) := by
  rcases h with ⟨rfl, rfl | hg⟩ | ⟨rfl, hf⟩ | ⟨hf, hg, hfg⟩
  · rw [map_zero]; exact brandenInterlaces_zero_zero
  · rw [map_zero]; exact brandenInterlaces_zero_left (isPosLeadRealRooted_dLambda hg)
  · rw [map_zero]; exact brandenInterlaces_zero_right (isPosLeadRealRooted_dLambda hf)
  · exact (inProperPosition_iff_brandenInterlaces (isPosLeadRealRooted_dLambda hf)
      (isPosLeadRealRooted_dLambda hg)).mp
      (inProperPosition_dLambda ((inProperPosition_iff_brandenInterlaces hf hg).mpr
        (brandenInterlaces_of_hasInterlacingRoots hf hg hfg)))

end ProperPosition

end Papers.arxiv_2604_13117
