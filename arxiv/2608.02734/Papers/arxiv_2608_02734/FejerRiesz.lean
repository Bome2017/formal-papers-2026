module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Pocrnic, Danial Motlagh, "Improved
   constant factors for qubitized Hamiltonian simulation", arXiv:2608.02734,
   https://arxiv.org/abs/2608.02734. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fejér--Riesz Spectral Factorization Theorem

This module proves the Fejér--Riesz theorem (`fejer_riesz`) and unit-circle reciprocal polynomial
utilities (`polyRecip`, `poly_eq_of_eval_eq_on_circle`) used to construct the $4 \times 4$ unitary
matrix polynomial completion for generalized quantum signal processing (GQSP).
-/

public section

open Filter Set Polynomial
open scoped Real Topology

namespace Papers.arxiv_2608_02734

/-! ### Unit-Circle Polynomial Identity and Reciprocal Polynomials -/

private theorem infinite_range_cexp_I : Set.Infinite (Set.range fun φ : ℝ =>
    Complex.exp ((φ : ℂ) * Complex.I)) := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ =>
      Complex.exp (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)) ?_ (fun n => ⟨_, rfl⟩)
  intro m n h
  have hlt_m : ((m : ℝ) + 1)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  have hlt_n : ((n : ℝ) + 1)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  have hcos : Real.cos ((m : ℝ) + 1)⁻¹ = Real.cos ((n : ℝ) + 1)⁻¹ := by
    dsimp only at h
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I] at h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at hre
    exact hre
  have hpi : (1 : ℝ) ≤ π := le_trans (by norm_num) Real.pi_gt_three.le
  have heq : ((m : ℝ) + 1)⁻¹ = ((n : ℝ) + 1)⁻¹ :=
    Real.injOn_cos ⟨hlt_m.1, le_trans hlt_m.2 hpi⟩ ⟨hlt_n.1, le_trans hlt_n.2 hpi⟩ hcos
  have h1 : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_injective heq
  exact_mod_cast (show (m : ℝ) = (n : ℝ) by linarith)

/-- Two complex polynomials agreeing on the entire unit circle $\{e^{i\phi} : \phi \in \mathbb{R}\}$
are equal. -/
theorem poly_eq_of_eval_eq_on_circle {P Q : ℂ[X]}
    (h : ∀ φ : ℝ, P.eval (Complex.exp ((φ : ℂ) * Complex.I)) =
      Q.eval (Complex.exp ((φ : ℂ) * Complex.I))) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub_roots : (Set.range fun φ : ℝ => Complex.exp ((φ : ℂ) * Complex.I)) ⊆
      ↑(P - Q).roots.toFinset := by
    rintro z ⟨φ, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot,
      Polynomial.eval_sub, h φ, sub_self]
  exact infinite_range_cexp_I ((P - Q).roots.toFinset.finite_toSet.subset hsub_roots)

/-- Reciprocal (conjugate-reversed) polynomial of degree $\le m$:
$P^*(w) = \sum_{k=0}^{m} \overline{P_{m - k}} w^k$. -/
noncomputable def polyRecip (m : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (m + 1), Polynomial.C (starRingEnd ℂ (P.coeff (m - k))) * Polynomial.X ^ k

theorem polyRecip_natDegree_le (m : ℕ) (P : ℂ[X]) : (polyRecip m P).natDegree ≤ m := by
  unfold polyRecip
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine le_trans Polynomial.natDegree_mul_le ?_
  simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

theorem polyRecip_coeff (m : ℕ) (P : ℂ[X]) {k : ℕ} (hk : k ≤ m) :
    (polyRecip m P).coeff k = starRingEnd ℂ (P.coeff (m - k)) := by
  unfold polyRecip
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [Finset.sum_eq_single k]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hjk
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk.symm]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h

theorem polyRecip_eval_circle (m : ℕ) {P : ℂ[X]} (hdeg : P.natDegree ≤ m) (φ : ℝ) :
    (polyRecip m P).eval (Complex.exp ((φ : ℂ) * Complex.I)) =
      Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I) *
        starRingEnd ℂ (P.eval (Complex.exp ((φ : ℂ) * Complex.I))) := by
  set w : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hconj_w : starRingEnd ℂ w = Complex.exp (-(φ : ℂ) * Complex.I) := by
    dsimp only [w]
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I]
  have hP_eval : P.eval w = ∑ j ∈ Finset.range (m + 1), P.coeff j * w ^ j :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) w
  unfold polyRecip
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  rw [hP_eval, map_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k =>
      Polynomial.eval w (Polynomial.C (starRingEnd ℂ (P.coeff (m - k))) * Polynomial.X ^ k))
      (m + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : m + 1 - 1 - j = m - j := by omega
  have hsub2 : m - (m - j) = j := by omega
  rw [hsub, hsub2]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    map_mul, map_pow, hconj_w]
  rw [show w ^ (m - j) = Complex.exp (((m - j : ℕ) : ℂ) * (φ : ℂ) * Complex.I) by
      dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; ring,
    show Complex.exp (-(φ : ℂ) * Complex.I) ^ j =
      Complex.exp (-((j : ℂ) * (φ : ℂ) * Complex.I)) by
      rw [← Complex.exp_nat_mul]; congr 1; ring]
  have hexp : Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I) *
      Complex.exp (-((j : ℂ) * (φ : ℂ) * Complex.I)) =
      Complex.exp (((m - j : ℕ) : ℂ) * (φ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    rw [Nat.cast_sub hj_le]
    ring
  rw [← hexp]
  ring

private theorem polyRecip_eval_ne_zero (m : ℕ) {P : ℂ[X]} (hdeg : P.natDegree ≤ m)
    {z : ℂ} (hz : z ≠ 0) :
    (polyRecip m P).eval z = z ^ m * starRingEnd ℂ (P.eval (starRingEnd ℂ z)⁻¹) := by
  have hP_eval : P.eval (starRingEnd ℂ z)⁻¹ =
      ∑ j ∈ Finset.range (m + 1), P.coeff j * ((starRingEnd ℂ z)⁻¹) ^ j :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (starRingEnd ℂ z)⁻¹
  unfold polyRecip
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  rw [hP_eval, map_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k =>
      Polynomial.eval z (Polynomial.C (starRingEnd ℂ (P.coeff (m - k))) * Polynomial.X ^ k))
      (m + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : m + 1 - 1 - j = m - j := by omega
  have hsub2 : m - (m - j) = j := by omega
  rw [hsub, hsub2]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    map_mul, map_pow, map_inv₀, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hpow : z ^ (m - j) = z ^ m * (z⁻¹) ^ j := by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero j hz), ← pow_add,
      Nat.sub_add_cancel hj_le]
  rw [hpow]
  ring

private theorem self_reciprocal_of_real_on_circle {d : ℕ} {Q : ℂ[X]} (hdeg : Q.natDegree ≤ 2 * d)
    (hreal : ∀ φ : ℝ,
      (Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
        Q.eval (Complex.exp ((φ : ℂ) * Complex.I))).im = 0) :
    polyRecip (2 * d) Q = Q := by
  refine poly_eq_of_eval_eq_on_circle fun φ => ?_
  rw [polyRecip_eval_circle (2 * d) hdeg φ]
  set E : ℂ := Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
    Q.eval (Complex.exp ((φ : ℂ) * Complex.I))
  have hE_conj : starRingEnd ℂ E = E := Complex.conj_eq_iff_im.mpr (hreal φ)
  have hE_expand : starRingEnd ℂ E = Complex.exp ((d : ℂ) * (φ : ℂ) * Complex.I) *
      starRingEnd ℂ (Q.eval (Complex.exp ((φ : ℂ) * Complex.I))) := by
    dsimp only [E]
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_I]
  have h1 : Complex.exp ((d : ℂ) * (φ : ℂ) * Complex.I) * E =
      Q.eval (Complex.exp ((φ : ℂ) * Complex.I)) := by
    dsimp only [E]
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : (d : ℂ) * (φ : ℂ) * Complex.I + -(d : ℂ) * (φ : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  calc
    Complex.exp (((2 * d : ℕ) : ℂ) * (φ : ℂ) * Complex.I) *
        starRingEnd ℂ (Q.eval (Complex.exp ((φ : ℂ) * Complex.I)))
        = Complex.exp ((d : ℂ) * (φ : ℂ) * Complex.I) *
            (Complex.exp ((d : ℂ) * (φ : ℂ) * Complex.I) *
              starRingEnd ℂ (Q.eval (Complex.exp ((φ : ℂ) * Complex.I)))) := by
          rw [← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
    _ = Complex.exp ((d : ℂ) * (φ : ℂ) * Complex.I) * E := by rw [← hE_expand, hE_conj]
    _ = Q.eval (Complex.exp ((φ : ℂ) * Complex.I)) := h1

private theorem factor_eval_circle (z₀ : ℂ) (φ : ℝ) :
    Complex.exp (-(φ : ℂ) * Complex.I) *
        ((Polynomial.X - Polynomial.C z₀) *
          (1 - Polynomial.C (starRingEnd ℂ z₀) * Polynomial.X)).eval
          (Complex.exp ((φ : ℂ) * Complex.I)) =
      ((‖Complex.exp ((φ : ℂ) * Complex.I) - z₀‖ ^ 2 : ℝ) : ℂ) := by
  set w : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hconj_w : starRingEnd ℂ w = Complex.exp (-(φ : ℂ) * Complex.I) := by
    dsimp only [w]
    rw [← Complex.exp_conj]
    congr 1; simp [Complex.conj_I]
  have hmul_w : Complex.exp (-(φ : ℂ) * Complex.I) * w = 1 := by
    dsimp only [w]
    rw [← Complex.exp_add]
    have : -(φ : ℂ) * Complex.I + (φ : ℂ) * Complex.I = 0 := by ring
    rw [this, Complex.exp_zero]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X]
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub, hconj_w]
  calc
    Complex.exp (-(φ : ℂ) * Complex.I) * ((w - z₀) * (1 - starRingEnd ℂ z₀ * w))
        = (w - z₀) * (Complex.exp (-(φ : ℂ) * Complex.I) -
            starRingEnd ℂ z₀ * (Complex.exp (-(φ : ℂ) * Complex.I) * w)) := by ring
    _ = (w - z₀) * (Complex.exp (-(φ : ℂ) * Complex.I) - starRingEnd ℂ z₀) := by
          rw [hmul_w, mul_one]

private theorem hasDerivAt_poly_eval_cexp (Q : ℂ[X]) (φ : ℝ) :
    HasDerivAt (fun t : ℝ => Q.eval (Complex.exp ((t : ℂ) * Complex.I)))
      (Q.derivative.eval (Complex.exp ((φ : ℂ) * Complex.I)) *
        (Complex.exp ((φ : ℂ) * Complex.I) * Complex.I)) φ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I φ := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := φ)).mul_const Complex.I
    simpa using h
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((φ : ℂ) * Complex.I) * Complex.I) φ :=
    (Complex.hasDerivAt_exp ((φ : ℂ) * Complex.I)).comp φ h1
  have h3 : HasDerivAt (fun z : ℂ => Q.eval z)
      (Q.derivative.eval (Complex.exp ((φ : ℂ) * Complex.I)))
      (Complex.exp ((φ : ℂ) * Complex.I)) := Q.hasDerivAt _
  exact h3.comp φ h2

private theorem circle_root_is_double {d : ℕ} {Q : ℂ[X]}
    (hnonneg : ∀ φ : ℝ,
      (Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
        Q.eval (Complex.exp ((φ : ℂ) * Complex.I))).im = 0 ∧
      0 ≤ (Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
        Q.eval (Complex.exp ((φ : ℂ) * Complex.I))).re)
    {z₀ : ℂ} (hz₀_norm : ‖z₀‖ = 1) (hroot : Q.IsRoot z₀) :
    (Polynomial.X - Polynomial.C z₀) ^ 2 ∣ Q := by
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : ℝ, Complex.exp ((φ₀ : ℂ) * Complex.I) = z₀ := by
    refine ⟨Complex.arg z₀, ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I z₀
    rw [hz₀_norm, Complex.ofReal_one, one_mul] at h
    exact h
  set g : ℝ → ℂ := fun t => Complex.exp (-(d : ℂ) * (t : ℂ) * Complex.I) *
    Q.eval (Complex.exp ((t : ℂ) * Complex.I))
  set f : ℝ → ℝ := fun t => (g t).re
  have hf_min : IsMinOn f Set.univ φ₀ := by
    intro t _
    have hf0 : f φ₀ = 0 := by
      dsimp only [f, g]
      rw [hφ₀, hroot.eq_zero, mul_zero, Complex.zero_re]
    rw [hf0]
    exact (hnonneg t).2
  have hf_deriv : deriv f φ₀ = 0 := (hf_min.isLocalMin Filter.univ_mem).deriv_eq_zero
  have hg_hasDeriv : HasDerivAt g
      ((-(d : ℂ) * Complex.I * Complex.exp (-(d : ℂ) * (φ₀ : ℂ) * Complex.I)) *
          Q.eval (Complex.exp ((φ₀ : ℂ) * Complex.I)) +
        Complex.exp (-(d : ℂ) * (φ₀ : ℂ) * Complex.I) *
          (Q.derivative.eval (Complex.exp ((φ₀ : ℂ) * Complex.I)) *
            (Complex.exp ((φ₀ : ℂ) * Complex.I) * Complex.I))) φ₀ := by
    have h1 : HasDerivAt (fun t : ℝ => -(d : ℂ) * (t : ℂ) * Complex.I)
        (-(d : ℂ) * Complex.I) φ₀ := by
      have h := ((Complex.ofRealCLM.hasDerivAt (x := φ₀)).const_mul (-(d : ℂ))).mul_const Complex.I
      simpa [mul_assoc] using h
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-(d : ℂ) * (t : ℂ) * Complex.I))
        (Complex.exp (-(d : ℂ) * (φ₀ : ℂ) * Complex.I) * (-(d : ℂ) * Complex.I)) φ₀ :=
      (Complex.hasDerivAt_exp _).comp φ₀ h1
    have h3 := h2.mul (hasDerivAt_poly_eval_cexp Q φ₀)
    refine h3.congr_deriv ?_
    ring
  set val : ℂ := Complex.exp (-(d : ℂ) * (φ₀ : ℂ) * Complex.I) *
    (Q.derivative.eval z₀ * (z₀ * Complex.I))
  have hval_re : val.re = 0 := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt φ₀ hg_hasDeriv
    rw [hφ₀, hroot.eq_zero, mul_zero, zero_add] at hre
    have hd : deriv f φ₀ = val.re := hre.deriv
    linarith
  have hval_im : val.im = 0 := by
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt φ₀ hg_hasDeriv
    rw [hφ₀, hroot.eq_zero, mul_zero, zero_add] at him
    have hzero_fn : (fun t : ℝ => (g t).im) = fun _ => (0 : ℝ) := funext fun t => (hnonneg t).1
    have hd : deriv (fun t : ℝ => (g t).im) φ₀ = val.im := him.deriv
    rw [hzero_fn, deriv_const] at hd
    exact hd.symm
  have hderiv_val : val = 0 := Complex.ext hval_re hval_im
  have hQ'_zero : Q.derivative.eval z₀ = 0 := by
    have h1 : Complex.exp (-(d : ℂ) * (φ₀ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hz₀_ne : z₀ ≠ 0 := by intro h; rw [h, norm_zero] at hz₀_norm; norm_num at hz₀_norm
    rcases mul_eq_zero.mp hderiv_val with h | h
    · exact absurd h h1
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h (mul_ne_zero hz₀_ne Complex.I_ne_zero)
  obtain ⟨R, hQR⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hR_root : R.IsRoot z₀ := by
    have hderiv := congrArg (fun P => Polynomial.eval z₀ P.derivative) hQR
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
      at hderiv
    rw [Polynomial.IsRoot, ← hderiv, hQ'_zero]
  obtain ⟨S, hRS⟩ := Polynomial.dvd_iff_isRoot.mpr hR_root
  refine ⟨S, ?_⟩
  rw [hQR, hRS, sq]
  ring

/-! ### Fejér--Riesz Theorem -/

/-- **Fejér--Riesz theorem**: if $Q \in \mathbb{C}[X]$ has degree $\le 2 d$ and
$e^{-i d \phi} Q(e^{i \phi}) \in \mathbb{R}_{\ge 0}$ for all $\phi \in \mathbb{R}$, then there
exists $c \in \mathbb{C}[X]$ with $\deg c \le d$ such that
$e^{-i d \phi} Q(e^{i \phi}) = |c(e^{i \phi})|^2$ for all $\phi \in \mathbb{R}$. -/
theorem fejer_riesz : ∀ (d : ℕ) (Q : ℂ[X]),
    Q.natDegree ≤ 2 * d →
    (∀ φ : ℝ,
      (Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
        Q.eval (Complex.exp ((φ : ℂ) * Complex.I))).im = 0 ∧
      0 ≤ (Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
        Q.eval (Complex.exp ((φ : ℂ) * Complex.I))).re) →
    ∃ c : ℂ[X], c.natDegree ≤ d ∧
      ∀ φ : ℝ,
        Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
            Q.eval (Complex.exp ((φ : ℂ) * Complex.I)) =
          ((‖c.eval (Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
  intro d
  induction d with
  | zero =>
    intro Q hdeg hnonneg
    have hQ : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have h0 := hnonneg 0
    simp only [Nat.cast_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul] at h0
    rw [hQ, Polynomial.eval_C] at h0
    refine ⟨Polynomial.C (Real.sqrt (Q.coeff 0).re : ℂ), by simp, fun φ => ?_⟩
    conv_lhs => rw [hQ]
    simp only [Nat.cast_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul, Polynomial.eval_C,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h0.2]
    exact Complex.ext rfl h0.1
  | succ d ih =>
    intro Q hdeg hnonneg
    by_cases hQ0 : Q = 0
    · refine ⟨0, by simp, fun φ => by rw [hQ0]; simp⟩
    have hrecip : polyRecip (2 * (d + 1)) Q = Q :=
      self_reciprocal_of_real_on_circle hdeg (fun φ => (hnonneg φ).1)
    by_cases hcoeff0 : Q.coeff 0 = 0
    · have hroot0 : Q.IsRoot 0 := by
        rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero]; exact hcoeff0
      obtain ⟨Q₁, hQQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hroot0
      rw [map_zero, sub_zero] at hQQ₁
      have htop : Q.coeff (2 * (d + 1)) = 0 := by
        rw [← hrecip, polyRecip_coeff (2 * (d + 1)) Q le_rfl, Nat.sub_self, hcoeff0, map_zero]
      have hQ_deg_lt : Q.natDegree ≤ 2 * d + 1 := by
        by_contra hgt
        push Not at hgt
        have heq : Q.natDegree = 2 * (d + 1) := by omega
        have hlc : Q.coeff (2 * (d + 1)) ≠ 0 := by
          rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ0
        exact hlc htop
      have hQ₁_deg : Q₁.natDegree ≤ 2 * d := by
        by_cases hQ₁0 : Q₁ = 0
        · simp [hQ₁0]
        have hnd : Q.natDegree = 1 + Q₁.natDegree := by
          rw [hQQ₁, Polynomial.natDegree_mul Polynomial.X_ne_zero hQ₁0, Polynomial.natDegree_X]
        omega
      have hQ₁_eval : ∀ φ : ℝ,
          Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
              Q₁.eval (Complex.exp ((φ : ℂ) * Complex.I)) =
            Complex.exp (-((d + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I) *
              Q.eval (Complex.exp ((φ : ℂ) * Complex.I)) := fun φ => by
        rw [hQQ₁, Polynomial.eval_mul, Polynomial.eval_X, ← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      obtain ⟨c, hc_deg, hc_eq⟩ := ih Q₁ hQ₁_deg (fun φ => by rw [hQ₁_eval φ]; exact hnonneg φ)
      exact ⟨c, le_trans hc_deg (Nat.le_succ d), fun φ => by rw [← hQ₁_eval φ, hc_eq φ]⟩
    · have htop : Q.coeff (2 * (d + 1)) ≠ 0 := by
        rw [← hrecip, polyRecip_coeff (2 * (d + 1)) Q le_rfl, Nat.sub_self]
        exact (map_ne_zero (starRingEnd ℂ)).mpr hcoeff0
      have hQ_deg : Q.natDegree = 2 * (d + 1) :=
        le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero htop)
      have hpos_deg : 0 < Q.degree := by
        rw [Polynomial.degree_eq_natDegree hQ0, hQ_deg]
        exact_mod_cast (show 0 < 2 * (d + 1) by omega)
      obtain ⟨z₀, hz₀⟩ := Complex.exists_root hpos_deg
      have hz₀_ne : z₀ ≠ 0 := by
        intro h0
        rw [Polynomial.IsRoot, h0, ← Polynomial.coeff_zero_eq_eval_zero] at hz₀
        exact hcoeff0 hz₀
      set F : ℂ[X] := (Polynomial.X - Polynomial.C z₀) *
        (1 - Polynomial.C (starRingEnd ℂ z₀) * Polynomial.X)
      have hF_dvd : F ∣ Q := by
        by_cases hnorm1 : ‖z₀‖ = 1
        · obtain ⟨S, hQS⟩ := circle_root_is_double hnonneg hnorm1 hz₀
          have hmul_z : starRingEnd ℂ z₀ * z₀ = 1 := by
            rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, hnorm1, one_pow,
              Complex.ofReal_one]
          have hlin : (1 : ℂ[X]) - Polynomial.C (starRingEnd ℂ z₀) * Polynomial.X =
              Polynomial.C (-(starRingEnd ℂ z₀)) * (Polynomial.X - Polynomial.C z₀) := by
            rw [mul_sub, ← Polynomial.C_mul, neg_mul, hmul_z]
            simp only [map_neg, map_one]
            ring
          refine ⟨Polynomial.C (-(starRingEnd ℂ z₀)⁻¹) * S, ?_⟩
          have hinv : Polynomial.C (-(starRingEnd ℂ z₀)) *
              Polynomial.C (-(starRingEnd ℂ z₀)⁻¹) = 1 := by
            rw [← Polynomial.C_mul, neg_mul_neg,
              mul_inv_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hz₀_ne), map_one]
          calc
            Q = (Polynomial.X - Polynomial.C z₀) ^ 2 * S := hQS
            _ = (Polynomial.X - Polynomial.C z₀) *
                  (Polynomial.C (-(starRingEnd ℂ z₀)) * (Polynomial.X - Polynomial.C z₀)) *
                  (Polynomial.C (-(starRingEnd ℂ z₀)⁻¹) * S) := by
                rw [sq]
                calc
                  (Polynomial.X - Polynomial.C z₀) * (Polynomial.X - Polynomial.C z₀) * S
                      = (Polynomial.X - Polynomial.C z₀) * (Polynomial.X - Polynomial.C z₀) *
                          (1 * S) := by rw [one_mul]
                  _ = (Polynomial.X - Polynomial.C z₀) * (Polynomial.X - Polynomial.C z₀) *
                        (Polynomial.C (-(starRingEnd ℂ z₀)) *
                          Polynomial.C (-(starRingEnd ℂ z₀)⁻¹) * S) := by rw [hinv]
                  _ = _ := by ring
            _ = F * (Polynomial.C (-(starRingEnd ℂ z₀)⁻¹) * S) := by rw [← hlin]
        · set z₁ : ℂ := (starRingEnd ℂ z₀)⁻¹
          have hz₁_ne : z₁ ≠ z₀ := by
            intro h
            have hmul : z₀ * starRingEnd ℂ z₀ = 1 := by
              calc
                z₀ * starRingEnd ℂ z₀ = z₁ * starRingEnd ℂ z₀ := by rw [h]
                _ = 1 := inv_mul_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hz₀_ne)
            rw [Complex.mul_conj', ← Complex.ofReal_pow] at hmul
            have hsq : ‖z₀‖ ^ 2 = 1 := by exact_mod_cast hmul
            have h1 : ‖z₀‖ = 1 := by nlinarith [norm_nonneg z₀]
            exact hnorm1 h1
          have hz₁_root : Q.IsRoot z₁ := by
            have heval := polyRecip_eval_ne_zero (2 * (d + 1)) hdeg hz₀_ne
            rw [hrecip, hz₀.eq_zero] at heval
            have h0 : starRingEnd ℂ (Q.eval z₁) = 0 := by
              rcases mul_eq_zero.mp heval.symm with h | h
              · exact absurd h (pow_ne_zero _ hz₀_ne)
              · exact h
            exact (map_eq_zero (starRingEnd ℂ)).mp h0
          obtain ⟨R, hQR⟩ := Polynomial.dvd_iff_isRoot.mpr hz₀
          have hR_root : R.IsRoot z₁ := by
            have heval := congrArg (Polynomial.eval z₁) hQR
            rw [hz₁_root.eq_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at heval
            rcases mul_eq_zero.mp heval.symm with h | h
            · exact absurd (sub_eq_zero.mp h) hz₁_ne
            · exact h
          obtain ⟨S, hRS⟩ := Polynomial.dvd_iff_isRoot.mpr hR_root
          have hlin : (1 : ℂ[X]) - Polynomial.C (starRingEnd ℂ z₀) * Polynomial.X =
              Polynomial.C (-(starRingEnd ℂ z₀)) * (Polynomial.X - Polynomial.C z₁) := by
            rw [mul_sub, ← Polynomial.C_mul, neg_mul]
            dsimp only [z₁]
            rw [mul_inv_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hz₀_ne)]
            simp only [map_neg, map_one]
            ring
          refine ⟨Polynomial.C (-(starRingEnd ℂ z₀)⁻¹) * S, ?_⟩
          have hinv : Polynomial.C (-(starRingEnd ℂ z₀)) *
              Polynomial.C (-(starRingEnd ℂ z₀)⁻¹) = 1 := by
            rw [← Polynomial.C_mul, neg_mul_neg,
              mul_inv_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hz₀_ne), map_one]
          calc
            Q = (Polynomial.X - Polynomial.C z₀) * ((Polynomial.X - Polynomial.C z₁) * S) := by
                rw [hQR, hRS]
            _ = (Polynomial.X - Polynomial.C z₀) *
                  (Polynomial.C (-(starRingEnd ℂ z₀)) * (Polynomial.X - Polynomial.C z₁)) *
                  (Polynomial.C (-(starRingEnd ℂ z₀)⁻¹) * S) := by
                calc
                  (Polynomial.X - Polynomial.C z₀) * ((Polynomial.X - Polynomial.C z₁) * S)
                      = (Polynomial.X - Polynomial.C z₀) * (Polynomial.X - Polynomial.C z₁) *
                          (1 * S) := by rw [one_mul]; ring
                  _ = (Polynomial.X - Polynomial.C z₀) * (Polynomial.X - Polynomial.C z₁) *
                        (Polynomial.C (-(starRingEnd ℂ z₀)) *
                          Polynomial.C (-(starRingEnd ℂ z₀)⁻¹) * S) := by rw [hinv]
                  _ = _ := by ring
            _ = F * (Polynomial.C (-(starRingEnd ℂ z₀)⁻¹) * S) := by rw [← hlin]
      obtain ⟨Q₁, hQQ₁⟩ := hF_dvd
      have hF_deg : F.natDegree = 2 := by
        have h1 : (Polynomial.X - Polynomial.C z₀).natDegree = 1 := Polynomial.natDegree_X_sub_C z₀
        have hcz_ne : -(starRingEnd ℂ z₀) ≠ 0 :=
          neg_ne_zero.mpr ((map_ne_zero (starRingEnd ℂ)).mpr hz₀_ne)
        have hlin_eq : (1 : ℂ[X]) - Polynomial.C (starRingEnd ℂ z₀) * Polynomial.X =
            Polynomial.C (-(starRingEnd ℂ z₀)) * Polynomial.X + Polynomial.C 1 := by
          rw [map_neg, map_one]; ring
        have h2 : ((1 : ℂ[X]) - Polynomial.C (starRingEnd ℂ z₀) * Polynomial.X).natDegree = 1 := by
          rw [hlin_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
            (by rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ hcz_ne]; omega),
            Polynomial.natDegree_C_mul_X _ hcz_ne]
        have h1ne : Polynomial.X - Polynomial.C z₀ ≠ 0 := Polynomial.X_sub_C_ne_zero z₀
        have h2ne : (1 : ℂ[X]) - Polynomial.C (starRingEnd ℂ z₀) * Polynomial.X ≠ 0 := by
          intro h0; rw [h0, Polynomial.natDegree_zero] at h2; omega
        dsimp only [F]
        rw [Polynomial.natDegree_mul h1ne h2ne, h1, h2]
      have hQ₁_deg : Q₁.natDegree ≤ 2 * d := by
        by_cases hQ₁0 : Q₁ = 0
        · simp [hQ₁0]
        have hF_ne : F ≠ 0 := by intro h0; rw [h0, zero_mul] at hQQ₁; exact hQ0 hQQ₁
        have hnd : Q.natDegree = F.natDegree + Q₁.natDegree := by
          rw [hQQ₁, Polynomial.natDegree_mul hF_ne hQ₁0]
        omega
      have hrel : ∀ φ : ℝ,
          Complex.exp (-((d + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I) *
              Q.eval (Complex.exp ((φ : ℂ) * Complex.I)) =
            ((‖Complex.exp ((φ : ℂ) * Complex.I) - z₀‖ ^ 2 : ℝ) : ℂ) *
              (Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
                Q₁.eval (Complex.exp ((φ : ℂ) * Complex.I))) := fun φ => by
        rw [hQQ₁, Polynomial.eval_mul, ← factor_eval_circle z₀ φ]
        have hexp : Complex.exp (-((d + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I) =
            Complex.exp (-(φ : ℂ) * Complex.I) * Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      have hQ₁_nonneg : ∀ φ : ℝ,
          (Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
            Q₁.eval (Complex.exp ((φ : ℂ) * Complex.I))).im = 0 ∧
          0 ≤ (Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
            Q₁.eval (Complex.exp ((φ : ℂ) * Complex.I))).re := by
        have haway : ∀ φ : ℝ, Complex.exp ((φ : ℂ) * Complex.I) ≠ z₀ →
            (Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
              Q₁.eval (Complex.exp ((φ : ℂ) * Complex.I))).im = 0 ∧
            0 ≤ (Complex.exp (-(d : ℂ) * (φ : ℂ) * Complex.I) *
              Q₁.eval (Complex.exp ((φ : ℂ) * Complex.I))).re := by
          intro φ hne
          have hpos : 0 < ‖Complex.exp ((φ : ℂ) * Complex.I) - z₀‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
          have h := hnonneg φ
          rw [hrel φ, Complex.im_ofReal_mul, Complex.re_ofReal_mul] at h
          exact ⟨(mul_eq_zero.mp h.1).resolve_left hpos.ne',
            nonneg_of_mul_nonneg_right h.2 hpos⟩
        intro φ
        by_cases hne : Complex.exp ((φ : ℂ) * Complex.I) ≠ z₀
        · exact haway φ hne
        · push Not at hne
          set g₁ : ℝ → ℂ := fun t => Complex.exp (-(d : ℂ) * (t : ℂ) * Complex.I) *
            Q₁.eval (Complex.exp ((t : ℂ) * Complex.I))
          have hg₁_cont : Continuous g₁ := by
            refine (Complex.continuous_exp.comp ?_).mul
              (Q₁.continuous.comp (Complex.continuous_exp.comp ?_))
            · exact (continuous_const.mul Complex.continuous_ofReal).mul continuous_const
            · exact Complex.continuous_ofReal.mul continuous_const
          have hseq_ne : ∀ n : ℕ,
              Complex.exp (((φ + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) ≠ z₀ := by
            intro n heq
            rw [← hne] at heq
            have hmul : Complex.exp (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) = 1 := by
              have hadd : Complex.exp (((φ + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) =
                  Complex.exp ((φ : ℂ) * Complex.I) *
                    Complex.exp (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) := by
                rw [← Complex.exp_add]; congr 1; push_cast; ring
              rw [hadd] at heq
              exact mul_left_cancel₀ (Complex.exp_ne_zero ((φ : ℂ) * Complex.I))
                (by simpa [mul_one] using heq)
            have hcos : Real.cos ((n : ℝ) + 1)⁻¹ = 1 := by
              rw [Complex.exp_ofReal_mul_I] at hmul
              have hre := congrArg Complex.re hmul
              simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im, Complex.one_re, mul_zero, zero_mul, sub_zero,
                add_zero] at hre
              exact hre
            have hpi : (1 : ℝ) ≤ π := le_trans (by norm_num) Real.pi_gt_three.le
            have hmem : ((n : ℝ) + 1)⁻¹ ∈ Set.Icc (0 : ℝ) π :=
              ⟨by positivity, le_trans (inv_le_one_of_one_le₀ (by linarith)) hpi⟩
            have h0 : ((n : ℝ) + 1)⁻¹ = 0 :=
              Real.injOn_cos hmem ⟨le_rfl, Real.pi_pos.le⟩ (by rw [hcos, Real.cos_zero])
            exact (inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0)) h0
          have htend : Tendsto (fun n : ℕ => φ + ((n : ℝ) + 1)⁻¹) atTop (𝓝 φ) := by
            have h1 : Tendsto (fun n : ℕ => φ + 1 / ((n : ℝ) + 1)) atTop (𝓝 (φ + 0)) :=
              tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
            simpa [one_div] using h1
          have hlim_im : Tendsto (fun n : ℕ => (g₁ (φ + ((n : ℝ) + 1)⁻¹)).im)
              atTop (𝓝 (g₁ φ).im) :=
            (Complex.continuous_im.comp hg₁_cont).continuousAt.tendsto.comp htend
          have hlim_re : Tendsto (fun n : ℕ => (g₁ (φ + ((n : ℝ) + 1)⁻¹)).re)
              atTop (𝓝 (g₁ φ).re) :=
            (Complex.continuous_re.comp hg₁_cont).continuousAt.tendsto.comp htend
          refine ⟨?_, ?_⟩
          · exact tendsto_nhds_unique hlim_im
              (tendsto_const_nhds.congr (fun n => (haway _ (hseq_ne n)).1.symm))
          · exact ge_of_tendsto hlim_re (Eventually.of_forall fun n => (haway _ (hseq_ne n)).2)
      obtain ⟨c₁, hc₁_deg, hc₁_eq⟩ := ih Q₁ hQ₁_deg hQ₁_nonneg
      refine ⟨(Polynomial.X - Polynomial.C z₀) * c₁, ?_, fun φ => ?_⟩
      · refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_X_sub_C]
        omega
      · rw [hrel φ, hc₁_eq φ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, norm_mul, mul_pow, Complex.ofReal_mul]

end Papers.arxiv_2608_02734
