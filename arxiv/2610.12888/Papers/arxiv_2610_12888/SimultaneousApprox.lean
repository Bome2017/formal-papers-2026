module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Sun, "Numerical Smoothness and Error
   Analysis for Evolution Equations", arXiv:2610.12888v1, https://arxiv.org/abs/2610.12888v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuadraticForm.CompactComparison
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A Simultaneous Approximation Theorem (`chapter02.tex`, Section 2.4)

Formalization of Chapter 2, Section 2.4 (`chapter02.tex`, lines 404–485) of Tong Sun, *Numerical
Smoothness and Error Analysis for Evolution Equations* (`arXiv:2610.12888`).

## Main declarations

* `Papers.«arxiv-2610.12888».shiftedTaylorPoly`, `Papers.«arxiv-2610.12888».shiftedTaylorQuadForm`,
  `Papers.«arxiv-2610.12888».shiftedTaylorQuadForm_posDef`,
  `Papers.«arxiv-2610.12888».continuous_shiftedTaylorQuadForm`, and
  `Papers.«arxiv-2610.12888».exists_uniform_shiftedTaylorQuadForm_coercive`.
* `Papers.«arxiv-2610.12888».abs_sub_taylorWithinEval_le_of_iteratedDerivWithin_le` and
  `Papers.«arxiv-2610.12888».abs_sub_taylorWithinEval_le`: degree-`p` Taylor bounds on `[0, h]`.
* `Papers.«arxiv-2610.12888».simultaneous_approx_uniform`,
  `Papers.«arxiv-2610.12888».simultaneous_approx_fin`,
  `Papers.«arxiv-2610.12888».simultaneous_approx_Icc`,
  `Papers.«arxiv-2610.12888».simultaneous_approx_contDiff`, and
  `Papers.«arxiv-2610.12888».simultaneous_approx_exp_witness`.

## Source correspondence

* `chapter02.tex:406-416` — Theorem (`simultaneous_approx_fin`, `simultaneous_approx_Icc`,
  `simultaneous_approx_contDiff`, with `0 < h` implicit on `[0, h]`).
* `chapter02.tex:418-461` — Taylor bound and rescaling (`abs_sub_taylorWithinEval_le`,
  `eval_iterate_derivative_comp_mul_X`, `intervalIntegral_sq_comp_mul_X`,
  `eq_shiftedTaylorPoly_of_mem_degreeLE`; line 444 writes `η = h ξ` as a typographical slip for
  `ξ = h η` used at lines 460 and 471–478).
* `chapter02.tex:463-479` — `Q_η` coercivity and `h`-uniform bound (`shiftedTaylorQuadForm`,
  `exists_uniform_shiftedTaylorQuadForm_coercive`, `simultaneous_approx_uniform`).

-/

public section
noncomputable section

namespace Papers.arxiv_2610_12888

open Polynomial

/-- The degree-`p` polynomial `∑_{j=0}^p (a_j / j!) (X - η)^j` (`chapter02.tex:465`). -/
def shiftedTaylorPoly (p : ℕ) (η : ℝ) (a : Fin (p + 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin (p + 1), C (a j / (j.1.factorial : ℝ)) * (X - C η) ^ j.1

/-- Explicit unfolding of `shiftedTaylorPoly`. -/
theorem shiftedTaylorPoly_def (p : ℕ) (η : ℝ) (a : Fin (p + 1) → ℝ) :
    shiftedTaylorPoly p η a =
      ∑ j : Fin (p + 1), C (a j / (j.1.factorial : ℝ)) * (X - C η) ^ j.1 := by rfl

/-- Evaluating `shiftedTaylorPoly p η a` at `y` gives `∑_{j=0}^p (a_j / j!) (y - η)^j`. -/
@[simp]
theorem eval_shiftedTaylorPoly (p : ℕ) (η : ℝ) (a : Fin (p + 1) → ℝ) (y : ℝ) :
    (shiftedTaylorPoly p η a).eval y =
      ∑ j : Fin (p + 1), a j / (j.1.factorial : ℝ) * (y - η) ^ j.1 := by
  rw [shiftedTaylorPoly, ← coe_evalRingHom, map_sum]; simp

/-- Every `shiftedTaylorPoly p η a` has degree at most `p`. -/
theorem shiftedTaylorPoly_mem_degreeLE (p : ℕ) (η : ℝ) (a : Fin (p + 1) → ℝ) :
    shiftedTaylorPoly p η a ∈ degreeLE ℝ p := by
  rw [shiftedTaylorPoly]
  refine Submodule.sum_mem (degreeLE ℝ p) fun j _ ↦ mem_degreeLE.mpr ?_
  have h1 : (X - C η).degree ≤ 1 :=
    (degree_sub_le X (C η)).trans (max_le degree_X_le (degree_C_le.trans zero_le_one))
  calc
    (C (a j / (j.1.factorial : ℝ)) * (X - C η) ^ j.1).degree
        ≤ 0 + j.1 • (1 : WithBot ℕ) := (degree_mul_le _ _).trans
          (add_le_add degree_C_le ((degree_pow_le _ _).trans (nsmul_le_nsmul_right h1 j.1)))
    _ = j.1 := by simp
    _ ≤ p := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)

private theorem continuous_eval (P : ℝ[X]) : Continuous fun y : ℝ ↦ P.eval y := by
  have heq : (fun y : ℝ ↦ P.eval y) =
      fun y ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * y ^ i := funext fun y ↦ by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [← coe_evalRingHom, map_sum]; simp
  rw [heq]; fun_prop

private theorem iterate_derivative_X_sub_C_pow (η : ℝ) :
    ∀ k j : ℕ, Polynomial.derivative^[k] ((X - C η) ^ j) =
      C (Nat.descFactorial j k : ℝ) * (X - C η) ^ (j - k)
  | 0, _ => by simp
  | k + 1, j => by
    rw [Function.iterate_succ_apply', iterate_derivative_X_sub_C_pow η k j, derivative_C_mul]
    by_cases hkj : k < j
    · have hsub : j - k = (j - (k + 1)) + 1 := by omega
      have hdesc : (j.descFactorial k : ℝ) * (((j - (k + 1) : ℕ) : ℝ) + 1) =
          (j.descFactorial (k + 1) : ℝ) := by
        have hjk : ((j - k : ℕ) : ℝ) = ((j - (k + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast hsub
        rw [Nat.descFactorial_succ, Nat.cast_mul, hjk]; ring
      rw [hsub, derivative_pow_succ, derivative_sub, derivative_X, derivative_C, sub_zero,
        mul_one, ← mul_assoc, ← C_mul, hdesc]
    · rw [Nat.sub_eq_zero_of_le (Nat.not_lt.mp hkj), pow_zero, derivative_one, mul_zero,
        Nat.descFactorial_of_lt (Nat.lt_succ_of_le (Nat.not_lt.mp hkj)), Nat.cast_zero, C_0,
        zero_mul]

/-- The `k`-th derivative of `shiftedTaylorPoly p η a` at `η` recovers `a k`. -/
@[simp]
theorem eval_iterate_derivative_shiftedTaylorPoly (p : ℕ) (η : ℝ) (a : Fin (p + 1) → ℝ)
    (k : Fin (p + 1)) :
    (Polynomial.derivative^[k.1] (shiftedTaylorPoly p η a)).eval η = a k := by
  let D : Module.End ℝ ℝ[X] := Polynomial.derivative
  rw [← pow_apply_eq_iterate (f := D), shiftedTaylorPoly, map_sum, ← coe_evalRingHom, map_sum]
  have hterm : ∀ j : Fin (p + 1),
      (evalRingHom η) ((D ^ k.1) (C (a j / (j.1.factorial : ℝ)) * (X - C η) ^ j.1)) =
        if j = k then a k else 0 := fun j ↦ by
    rw [coe_evalRingHom, ← smul_eq_C_mul, map_smul, pow_apply_eq_iterate,
      iterate_derivative_X_sub_C_pow, smul_eq_C_mul]
    by_cases hjk : j = k
    · subst hjk
      have hfac : (j.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.1)
      simp [Nat.descFactorial_self, div_mul_cancel₀ _ hfac]
    · simp only [hjk, ↓reduceIte]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
      · simp [Nat.descFactorial_of_lt hlt]
      · simp [zero_pow (Nat.sub_ne_zero_of_lt hgt)]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]; simp

/-- Any `Q ∈ degreeLE ℝ p` equals its degree-`p` Taylor expansion at `η` (`chapter02.tex:460`). -/
theorem eq_shiftedTaylorPoly_of_mem_degreeLE {p : ℕ} {Q : ℝ[X]} (hQ : Q ∈ degreeLE ℝ p) (η : ℝ) :
    Q = shiftedTaylorPoly p η (fun j ↦ (Polynomial.derivative^[j.1] Q).eval η) := by
  let R : ℝ[X] := Q.comp (X + C η)
  have hRdeg : R.natDegree ≤ p := natDegree_comp_le.trans ((Nat.mul_le_mul
    (natDegree_le_of_degree_le (mem_degreeLE.mp hQ))
    (natDegree_X_add_C η).le).trans_eq (Nat.mul_one p))
  have hRsum : R = ∑ j : Fin (p + 1), C (R.coeff j.1) * X ^ j.1 :=
    (Fin.sum_univ_eq_sum_range (fun j ↦ C (R.coeff j) * X ^ j) (p + 1)).trans
      (as_sum_range_C_mul_X_pow' R (Nat.lt_succ_of_le hRdeg)).symm |>.symm
  have hQR : Q = (∑ j : Fin (p + 1), C (R.coeff j.1) * X ^ j.1).comp (X - C η) :=
    (by simp [R, comp_assoc] : Q = R.comp (X - C η)).trans (congrArg (·.comp (X - C η)) hRsum)
  have hQform : Q = shiftedTaylorPoly p η (fun j ↦ R.coeff j.1 * (j.1.factorial : ℝ)) := by
    rw [hQR, shiftedTaylorPoly]; simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.1))]
  have hcoeff : (fun j : Fin (p + 1) ↦ (Polynomial.derivative^[j.1] Q).eval η) =
      fun j ↦ R.coeff j.1 * (j.1.factorial : ℝ) := funext fun j ↦ by
    conv_lhs => rw [hQform]; exact eval_iterate_derivative_shiftedTaylorPoly p η _ j
  simpa [hcoeff] using hQform

/-- Rescaling `W(x)` to `Z(y) = W(h y)` preserves `degreeLE ℝ p`. -/
theorem comp_C_mul_X_mem_degreeLE {p : ℕ} {W : ℝ[X]} (hW : W ∈ degreeLE ℝ p) (h : ℝ) :
    W.comp (C h * X) ∈ degreeLE ℝ p :=
  mem_degreeLE.mpr <| degree_le_of_natDegree_le <| natDegree_comp_le.trans <|
    (Nat.mul_le_mul (natDegree_le_of_degree_le (mem_degreeLE.mp hW))
      (natDegree_mul_le.trans (by simp))).trans_eq (Nat.mul_one p)

/-- Rescaling chain rule `Z^{(k)}(y) = h^k W^{(k)}(h y)` (`chapter02.tex:448-452`). -/
theorem eval_iterate_derivative_comp_mul_X (k : ℕ) (W : ℝ[X]) (h y : ℝ) :
    (Polynomial.derivative^[k] (W.comp (C h * X))).eval y =
      h ^ k * (Polynomial.derivative^[k] W).eval (h * y) := by
  have hpoly : ∀ m : ℕ, Polynomial.derivative^[m] (W.comp (C h * X)) =
      C (h ^ m) * (Polynomial.derivative^[m] W).comp (C h * X) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_comp, derivative_C_mul,
        derivative_X, mul_one, Function.iterate_succ_apply', pow_succ, C_mul]; ring
  rw [hpoly k]; simp [eval_comp]

/-- Rescaled `L²` integral `∫_0^1 W(h y)^2 dy = h⁻¹ ∫_0^h W(x)^2 dx` (`chapter02.tex:456`). -/
theorem intervalIntegral_sq_comp_mul_X (W : ℝ[X]) {h : ℝ} (hh : h ≠ 0) :
    ∫ y in (0 : ℝ)..1, ((W.comp (C h * X)).eval y) ^ 2 =
      h⁻¹ * ∫ x in (0 : ℝ)..h, (W.eval x) ^ 2 := by
  simp_rw [show ∀ y : ℝ, ((W.comp (C h * X)).eval y) ^ 2 = (W.eval (h * y)) ^ 2 from
    fun y ↦ by simp [eval_comp]]
  simpa [mul_zero, mul_one, smul_eq_mul] using
    intervalIntegral.integral_comp_mul_left (fun x : ℝ ↦ (W.eval x) ^ 2) hh (a := 0) (b := 1)

private theorem shiftedTaylorPoly_add (p : ℕ) (η : ℝ) (a b : Fin (p + 1) → ℝ) :
    shiftedTaylorPoly p η (a + b) = shiftedTaylorPoly p η a + shiftedTaylorPoly p η b := by
  simp only [shiftedTaylorPoly, Pi.add_apply, add_div, map_add, add_mul, Finset.sum_add_distrib]

private theorem shiftedTaylorPoly_smul (p : ℕ) (η c : ℝ) (a : Fin (p + 1) → ℝ) :
    shiftedTaylorPoly p η (c • a) = C c * shiftedTaylorPoly p η a := by
  rw [shiftedTaylorPoly, shiftedTaylorPoly, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, C_mul, mul_assoc]

private def shiftedTaylorBilinFun (p : ℕ) (η : ℝ) (a b : Fin (p + 1) → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, 2 * ((shiftedTaylorPoly p η a).eval y * (shiftedTaylorPoly p η b).eval y)

private theorem shiftedTaylorBilin_int (p : ℕ) (η : ℝ) (a b : Fin (p + 1) → ℝ) :
    IntervalIntegrable
      (fun y ↦ 2 * ((shiftedTaylorPoly p η a).eval y * (shiftedTaylorPoly p η b).eval y))
      MeasureTheory.volume 0 1 :=
  (continuous_const.mul ((continuous_eval _).mul (continuous_eval _))).intervalIntegrable 0 1

/-- The shifted Taylor `L²(0, 1)` quadratic form `Q_η` (`chapter02.tex:465`). -/
def shiftedTaylorQuadForm (p : ℕ) (η : ℝ) : QuadraticForm ℝ (Fin (p + 1) → ℝ) where
  toFun a := ∫ y in (0 : ℝ)..1, ((shiftedTaylorPoly p η a).eval y) ^ 2
  toFun_smul c a := by
    simp_rw [show ∀ y : ℝ, ((shiftedTaylorPoly p η (c • a)).eval y) ^ 2 =
      (c * c) * ((shiftedTaylorPoly p η a).eval y) ^ 2 from fun _ ↦ by
        rw [shiftedTaylorPoly_smul, eval_mul, eval_C]; ring]
    rw [intervalIntegral.integral_const_mul, smul_eq_mul]
  exists_companion' := by
    have hcomm : ∀ a b, shiftedTaylorBilinFun p η a b = shiftedTaylorBilinFun p η b a :=
      fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hadd : ∀ a₁ a₂ b, shiftedTaylorBilinFun p η (a₁ + a₂) b =
        shiftedTaylorBilinFun p η a₁ b + shiftedTaylorBilinFun p η a₂ b := fun a₁ a₂ b ↦ by
      dsimp [shiftedTaylorBilinFun]
      rw [← intervalIntegral.integral_add (shiftedTaylorBilin_int p η a₁ b)
        (shiftedTaylorBilin_int p η a₂ b)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by rw [shiftedTaylorPoly_add, eval_add]; ring
    have hsmul : ∀ (c : ℝ) a b, shiftedTaylorBilinFun p η (c • a) b =
        c • shiftedTaylorBilinFun p η a b := fun c a b ↦ by
      dsimp [shiftedTaylorBilinFun]; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by
        rw [shiftedTaylorPoly_smul, eval_mul, eval_C]; ring
    refine ⟨LinearMap.mk₂ ℝ (shiftedTaylorBilinFun p η) hadd hsmul
      (fun a b₁ b₂ ↦ by rw [hcomm, hadd, hcomm b₁, hcomm b₂])
      (fun c a b ↦ by rw [hcomm, hsmul, hcomm]), fun a b ↦ ?_⟩
    have ha : IntervalIntegrable (fun y ↦ ((shiftedTaylorPoly p η a).eval y) ^ 2)
        MeasureTheory.volume 0 1 := ((continuous_eval _).pow 2).intervalIntegrable 0 1
    have hb : IntervalIntegrable (fun y ↦ ((shiftedTaylorPoly p η b).eval y) ^ 2)
        MeasureTheory.volume 0 1 := ((continuous_eval _).pow 2).intervalIntegrable 0 1
    change (∫ y in (0 : ℝ)..1, ((shiftedTaylorPoly p η (a + b)).eval y) ^ 2) =
      _ + _ + shiftedTaylorBilinFun p η a b
    dsimp [shiftedTaylorBilinFun]
    rw [← intervalIntegral.integral_add ha hb,
      ← intervalIntegral.integral_add (ha.add hb) (shiftedTaylorBilin_int p η a b)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [shiftedTaylorPoly_add, eval_add]; ring

/-- Evaluation of `shiftedTaylorQuadForm p η` as an interval integral on `0..1`. -/
@[simp]
theorem shiftedTaylorQuadForm_apply (p : ℕ) (η : ℝ) (a : Fin (p + 1) → ℝ) :
    shiftedTaylorQuadForm p η a = ∫ y in (0 : ℝ)..1, ((shiftedTaylorPoly p η a).eval y) ^ 2 := by
  rfl

/-- Representation of `shiftedTaylorQuadForm p η a` as a set integral over `Set.Ioo 0 1`. -/
theorem shiftedTaylorQuadForm_eq_setIntegral_Ioo (p : ℕ) (η : ℝ) (a : Fin (p + 1) → ℝ) :
    shiftedTaylorQuadForm p η a =
      ∫ y in Set.Ioo (0 : ℝ) 1, ((shiftedTaylorPoly p η a).eval y) ^ 2 := by
  rw [shiftedTaylorQuadForm_apply, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Representation of `shiftedTaylorQuadForm p η a` as a set integral over `Set.Icc 0 1`. -/
theorem shiftedTaylorQuadForm_eq_setIntegral_Icc (p : ℕ) (η : ℝ) (a : Fin (p + 1) → ℝ) :
    shiftedTaylorQuadForm p η a =
      ∫ y in Set.Icc (0 : ℝ) 1, ((shiftedTaylorPoly p η a).eval y) ^ 2 := by
  rw [shiftedTaylorQuadForm_apply, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Positive definiteness of `Q_η` (`chapter02.tex:467`). -/
theorem shiftedTaylorQuadForm_posDef (p : ℕ) (η : ℝ) : (shiftedTaylorQuadForm p η).PosDef := by
  intro a ha
  have hPne : shiftedTaylorPoly p η a ≠ 0 := fun hP0 ↦ ha <| funext fun k ↦ by
    simpa [hP0] using (eval_iterate_derivative_shiftedTaylorPoly p η a k).symm
  have hex : ∃ y₀ ∈ Set.Ioo (0 : ℝ) 1, (shiftedTaylorPoly p η a).eval y₀ ≠ 0 := by
    by_contra hzero; push Not at hzero
    exact Set.Ioo_infinite zero_lt_one ((Finset.finite_toSet
      (shiftedTaylorPoly p η a).roots.toFinset).subset fun y hy ↦ by
        simp [mem_roots hPne, IsRoot.def, hzero y hy])
  obtain ⟨y₀, hy₀, hy₀_ne⟩ := hex
  rw [shiftedTaylorQuadForm_apply]
  exact intervalIntegral.integral_pos zero_lt_one ((continuous_eval _).pow 2).continuousOn
    (fun _ _ ↦ sq_nonneg _) ⟨y₀, Set.Ioo_subset_Icc_self hy₀, sq_pos_of_ne_zero hy₀_ne⟩

private theorem intervalIntegral_pow (m : ℕ) (a b : ℝ) :
    ∫ u in a..b, u ^ m = (b ^ (m + 1) - a ^ (m + 1)) / ((m : ℝ) + 1) := by
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [sub_div]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ ((hasDerivAt_pow (m + 1) x).div_const ((m : ℝ) + 1)).congr_deriv
      (by push_cast; exact mul_div_cancel_left₀ (x ^ m) hm1))
    ((continuous_pow m).intervalIntegrable a b)

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ y in a..b, ∑ i ∈ s, f i y) = ∑ i ∈ s, ∫ y in a..b, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    have hf₀ : IntervalIntegrable (f i₀) MeasureTheory.volume a b :=
      (hf i₀ (Finset.mem_insert_self i₀ s)).intervalIntegrable a b
    have hcont_s : Continuous fun y ↦ ∑ i ∈ s, f i y := by
      have hsub : ∀ i ∈ s, Continuous (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      fun_prop
    rw [show (fun y ↦ ∑ i ∈ insert i₀ s, f i y) = fun y ↦ f i₀ y + ∑ i ∈ s, f i y from
      funext fun _ ↦ Finset.sum_insert hi₀,
      intervalIntegral.integral_add hf₀ (hcont_s.intervalIntegrable a b),
      Finset.sum_insert hi₀, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Joint continuity of `(η, a) ↦ shiftedTaylorQuadForm p η a` on `ℝ × (Fin (p + 1) → ℝ)`. -/
theorem continuous_shiftedTaylorQuadForm (p : ℕ) :
    Continuous fun q : ℝ × (Fin (p + 1) → ℝ) ↦ shiftedTaylorQuadForm p q.1 q.2 := by
  have hformula : ∀ q : ℝ × (Fin (p + 1) → ℝ), shiftedTaylorQuadForm p q.1 q.2 =
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (q.2 i / (i.1.factorial : ℝ)) *
        (q.2 j / (j.1.factorial : ℝ)) * (((1 - q.1) ^ (i.1 + j.1 + 1) -
          (-q.1) ^ (i.1 + j.1 + 1)) / (((i.1 + j.1 : ℕ) : ℝ) + 1)) := fun ⟨η, a⟩ ↦ by
    rw [shiftedTaylorQuadForm_apply]
    simp_rw [show ∀ y : ℝ, ((shiftedTaylorPoly p η a).eval y) ^ 2 = ∑ i : Fin (p + 1),
      ∑ j : Fin (p + 1), ((a i / (i.1.factorial : ℝ)) * (a j / (j.1.factorial : ℝ))) *
        (y - η) ^ (i.1 + j.1) from fun y ↦ by
      rw [eval_shiftedTaylorPoly, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring]
    rw [intervalIntegral_finset_sum _ _ 0 1 (fun _ _ ↦ by fun_prop)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral_finset_sum _ _ 0 1 (fun _ _ ↦ by fun_prop)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]; congr 1
    have hsub := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ u ^ (i.1 + j.1)) η (a := 0) (b := 1)
    rw [zero_sub] at hsub; rw [hsub, intervalIntegral_pow]
  have hcont : Continuous fun q : ℝ × (Fin (p + 1) → ℝ) ↦
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (q.2 i / (i.1.factorial : ℝ)) *
        (q.2 j / (j.1.factorial : ℝ)) * (((1 - q.1) ^ (i.1 + j.1 + 1) -
          (-q.1) ^ (i.1 + j.1 + 1)) / (((i.1 + j.1 : ℕ) : ℝ) + 1)) := by fun_prop
  exact hcont.congr fun q ↦ (hformula q).symm

/-- **Uniform coercivity of `Q_η` on `[0, 1]`** (`chapter02.tex:468-471`). -/
theorem exists_uniform_shiftedTaylorQuadForm_coercive (p : ℕ) :
    ∃ C_q > 0, ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ a : Fin (p + 1) → ℝ,
      (∑ j : Fin (p + 1), (a j) ^ 2) ≤ C_q * shiftedTaylorQuadForm p η a := by
  let v₀ : Fin (p + 1) → ℝ := fun _ ↦ 1
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ by simpa [v₀] using congrFun h0 0
  have hS_ne : (Metric.sphere (0 : Fin (p + 1) → ℝ) 1).Nonempty :=
    ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]⟩
  obtain ⟨⟨η₀, u₀⟩, hmem₀, hmin⟩ := (isCompact_Icc.prod
    (isCompact_sphere (0 : Fin (p + 1) → ℝ) 1)).exists_isMinOn
      ((Set.nonempty_Icc.mpr zero_le_one).prod hS_ne)
      (continuous_shiftedTaylorQuadForm p).continuousOn
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hnorm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hmem₀.2
    simp [h0] at hnorm
  have hmin' : ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Metric.sphere (0 : Fin (p + 1) → ℝ) 1,
      shiftedTaylorQuadForm p η₀ u₀ ≤ shiftedTaylorQuadForm p η u :=
    fun η hη u hu ↦ isMinOn_iff.mp hmin (η, u) ⟨hη, hu⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = shiftedTaylorQuadForm p η₀ u₀ := ⟨_, rfl⟩
  have hm_pos : 0 < m := by rw [hm_def]; exact shiftedTaylorQuadForm_posDef p η₀ u₀ hu₀_ne
  refine ⟨((p : ℝ) + 1) / m, div_pos (by positivity) hm_pos, fun η hη a ↦ ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  · have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
    obtain ⟨u, hu_def⟩ : ∃ u : Fin (p + 1) → ℝ, u = ‖a‖⁻¹ • a := ⟨_, rfl⟩
    have hu_sphere : u ∈ Metric.sphere (0 : Fin (p + 1) → ℝ) 1 := by
      simp [hu_def, norm_smul, inv_mul_cancel₀ hna.ne']
    have ha_eq : a = ‖a‖ • u := by simp [hu_def, smul_smul, mul_inv_cancel₀ hna.ne']
    have hQ_min : m ≤ shiftedTaylorQuadForm p η u := by rw [hm_def]; exact hmin' η hη u hu_sphere
    have hnorm_u : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu_sphere
    have hsum_u : (∑ j : Fin (p + 1), (u j) ^ 2) ≤ (p : ℝ) + 1 := by
      calc
        (∑ j : Fin (p + 1), (u j) ^ 2) ≤ ∑ _j : Fin (p + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hj : |u j| ≤ 1 :=
              (Real.norm_eq_abs (u j)).symm.le.trans ((norm_le_pi_norm u j).trans hnorm_u.le)
            simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hj
        _ = (p : ℝ) + 1 := by simp
    have hsum_a : (∑ j : Fin (p + 1), (a j) ^ 2) = ‖a‖ ^ 2 * ∑ j : Fin (p + 1), (u j) ^ 2 := by
      conv_lhs => rw [ha_eq]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]; ring
    have hQ_a : shiftedTaylorQuadForm p η a = ‖a‖ ^ 2 * shiftedTaylorQuadForm p η u := by
      conv_lhs => rw [ha_eq]; rw [QuadraticMap.map_smul, smul_eq_mul, ← sq]
    have hratio : ((p : ℝ) + 1) ≤ (((p : ℝ) + 1) / m) * shiftedTaylorQuadForm p η u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
      exact mul_le_mul_of_nonneg_left hQ_min (by positivity)
    rw [hsum_a, hQ_a]
    exact (mul_le_mul_of_nonneg_left (hsum_u.trans hratio) (sq_nonneg ‖a‖)).trans_eq (by ring)

/-- Agreement of `taylorWithinEval f p s ξ x` with evaluation of `shiftedTaylorPoly`. -/
theorem taylorWithinEval_eq_eval_shiftedTaylorPoly (f : ℝ → ℝ) (p : ℕ) (s : Set ℝ) (ξ x : ℝ) :
    taylorWithinEval f p s ξ x =
      (shiftedTaylorPoly p ξ (fun j ↦ iteratedDerivWithin j.1 f s ξ)).eval x := by
  rw [taylor_within_apply, eval_shiftedTaylorPoly, Fin.sum_univ_eq_sum_range
    (fun j ↦ iteratedDerivWithin j f s ξ / (j.factorial : ℝ) * (x - ξ) ^ j) (p + 1)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_eq_mul]; ring

private theorem abs_sub_partialTaylor_le :
    ∀ (n : ℕ) {h : ℝ}, 0 < h → ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (n : ℕ) f (Set.Icc 0 h) →
      ∀ {K : ℝ}, (∀ t ∈ Set.Icc 0 h, |iteratedDerivWithin n f (Set.Icc 0 h) t| ≤ K) →
      ∀ {ξ x : ℝ}, ξ ∈ Set.Icc 0 h → x ∈ Set.Icc 0 h →
      |f x - ∑ j ∈ Finset.range n,
          iteratedDerivWithin j f (Set.Icc 0 h) ξ / (j.factorial : ℝ) * (x - ξ) ^ j| ≤
        K * |x - ξ| ^ n / (n.factorial : ℝ)
  | 0, _, _, _, _, _, hK, _, x, _, hx => by simpa using hK x hx
  | n + 1, h, hh, f, hf, K, hK, ξ, x, hξ, hx => by
    let s : Set ℝ := Set.Icc 0 h
    let f' : ℝ → ℝ := derivWithin f s
    have hf_succ : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f s := by
      simpa [Nat.cast_add, Nat.cast_one] using hf
    have hf' : ContDiffOn ℝ (n : ℕ) f' s := hf_succ.derivWithin (uniqueDiffOn_Icc hh) le_rfl
    have hiter : ∀ j t, iteratedDerivWithin j f' s t = iteratedDerivWithin (j + 1) f s t :=
      fun _ _ ↦ by
        rw [iteratedDerivWithin_eq_iterate, iteratedDerivWithin_eq_iterate,
          Function.iterate_succ_apply]
    have hIH : ∀ t ∈ s, |f' t - ∑ j ∈ Finset.range n,
        iteratedDerivWithin j f' s ξ / (j.factorial : ℝ) * (t - ξ) ^ j| ≤
        K * |t - ξ| ^ n / (n.factorial : ℝ) := fun t ht ↦
      abs_sub_partialTaylor_le n hh hf' (fun u hu ↦ by rw [hiter n u]; exact hK u hu) hξ ht
    let g : ℝ → ℝ := fun t ↦ f t - ∑ j ∈ Finset.range (n + 1),
      iteratedDerivWithin j f s ξ / (j.factorial : ℝ) * (t - ξ) ^ j
    let g' : ℝ → ℝ := fun t ↦ f' t - ∑ j ∈ Finset.range n,
      iteratedDerivWithin j f' s ξ / (j.factorial : ℝ) * (t - ξ) ^ j
    have hg_split : ∀ t : ℝ, g t = f t - (f ξ + ∑ j ∈ Finset.range n,
        iteratedDerivWithin (j + 1) f s ξ / ((j + 1).factorial : ℝ) * (t - ξ) ^ (j + 1)) := by
      intro t; simp only [g]; rw [Finset.sum_range_succ', add_comm]; simp
    have hg_xi : g ξ = 0 := by rw [hg_split ξ]; simp
    have hp₁ : Continuous fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
        iteratedDerivWithin j f s ξ / (j.factorial : ℝ) * (t - ξ) ^ j := by fun_prop
    have hp₂ : Continuous fun t : ℝ ↦ ∑ j ∈ Finset.range n,
        iteratedDerivWithin j f' s ξ / (j.factorial : ℝ) * (t - ξ) ^ j := by fun_prop
    have hg_cont : ContinuousOn g s := hf.continuousOn.sub hp₁.continuousOn
    have hg'_cont : ContinuousOn g' s := hf'.continuousOn.sub hp₂.continuousOn
    have hg_deriv : ∀ t ∈ Set.Ioo 0 h, HasDerivAt g (g' t) t := fun t ht ↦ by
      have hnhds : s ∈ nhds t := Icc_mem_nhds ht.1 ht.2
      have hfd : HasDerivAt f (f' t) t :=
        ((hf_succ.differentiableOn (by simp)).differentiableAt hnhds).hasDerivAt.congr_deriv
          (derivWithin_of_mem_nhds hnhds).symm
      have hd_each : ∀ j ∈ Finset.range n, HasDerivAt
          (fun u ↦ iteratedDerivWithin (j + 1) f s ξ / ((j + 1).factorial : ℝ) *
            (u - ξ) ^ (j + 1))
          (iteratedDerivWithin j f' s ξ / (j.factorial : ℝ) * (t - ξ) ^ j) t := fun j _ ↦ by
        have hpow0 := (hasDerivAt_pow (j + 1) (t - ξ)).comp t ((hasDerivAt_id' t).sub_const ξ)
        have hpow : HasDerivAt (fun u : ℝ ↦ (u - ξ) ^ (j + 1))
            (((j + 1 : ℕ) : ℝ) * (t - ξ) ^ j * 1) t :=
          hpow0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
        refine (hpow.const_mul _).congr_deriv ?_
        rw [hiter j ξ, Nat.factorial_succ]
        have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        push_cast; field_simp [hj1]
      exact (hfd.sub ((HasDerivAt.fun_sum hd_each).const_add (f ξ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hg_split)
    have hftc_bound : ∀ {a b : ℝ}, a ∈ s → b ∈ s → a ≤ b →
        |g b - g a| ≤ ∫ t in a..b, (K / (n.factorial : ℝ)) * |t - ξ| ^ n :=
      fun {a b} ha hb hab ↦ by
        have hsub : Set.Icc a b ⊆ s := Set.Icc_subset_Icc ha.1 hb.2
        have hg'_int : IntervalIntegrable g' MeasureTheory.volume a b :=
          (hg'_cont.mono (by simpa [Set.uIcc_of_le hab] using hsub)).intervalIntegrable
        have hmaj_c : Continuous fun t : ℝ ↦ (K / (n.factorial : ℝ)) * |t - ξ| ^ n := by fun_prop
        have heq := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hg_cont.mono hsub)
          (fun t ht ↦ hg_deriv t ⟨lt_of_le_of_lt ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩) hg'_int).symm
        exact (heq ▸ intervalIntegral.abs_integral_le_integral_abs hab).trans
          (intervalIntegral.integral_mono_on hab hg'_int.abs (hmaj_c.intervalIntegrable a b)
            fun t ht ↦ by rw [div_mul_eq_mul_div]; exact hIH t (hsub ht))
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    change |g x| ≤ K * |x - ξ| ^ (n + 1) / ((n + 1).factorial : ℝ)
    rcases le_total ξ x with hle | hle
    · calc
        |g x| = |g x - g ξ| := by rw [hg_xi, sub_zero]
        _ ≤ ∫ t in ξ..x, (K / (n.factorial : ℝ)) * |t - ξ| ^ n := hftc_bound hξ hx hle
        _ = ∫ t in ξ..x, (K / (n.factorial : ℝ)) * (t - ξ) ^ n :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [Set.uIcc_of_le hle] at ht; rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        _ = K * |x - ξ| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ n) ξ, sub_self,
            intervalIntegral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
            abs_of_nonneg (sub_nonneg.mpr hle), Nat.factorial_succ]
          push_cast; field_simp [hfac_ne, hn1_ne]
    · have habs_x : |x - ξ| = ξ - x := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      calc
        |g x| = |g ξ - g x| := by rw [hg_xi, zero_sub, abs_neg]
        _ ≤ ∫ t in x..ξ, (K / (n.factorial : ℝ)) * |t - ξ| ^ n := hftc_bound hx hξ hle
        _ = ∫ t in x..ξ, (K / (n.factorial : ℝ)) * (ξ - t) ^ n :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [Set.uIcc_of_le hle] at ht; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        _ = K * |x - ξ| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ n) ξ, sub_self,
            intervalIntegral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, habs_x,
            Nat.factorial_succ]
          push_cast; field_simp [hfac_ne, hn1_ne]

/-- Parametric degree-`p` Taylor bound on `[0, h]` (`chapter02.tex:424`). -/
theorem abs_sub_taylorWithinEval_le_of_iteratedDerivWithin_le {p : ℕ} {h : ℝ} (hh : 0 < h)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (p + 1) f (Set.Icc 0 h)) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc 0 h,
      |iteratedDerivWithin (p + 1) f (Set.Icc 0 h) t| ≤ M * ((p + 1).factorial : ℝ))
    {ξ x : ℝ} (hξ : ξ ∈ Set.Icc 0 h) (hx : x ∈ Set.Icc 0 h) :
    |f x - taylorWithinEval f p (Set.Icc 0 h) ξ x| ≤ M * h ^ (p + 1) := by
  have hf_nat : ContDiffOn ℝ ((p + 1 : ℕ) : WithTop ℕ∞) f (Set.Icc 0 h) := by
    simpa [Nat.cast_add, Nat.cast_one] using hf
  have hfac_pos : (0 : ℝ) < ((p + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (p + 1))
  have hM_nonneg : 0 ≤ M :=
    nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) (hM 0 ⟨le_rfl, hh.le⟩)) hfac_pos
  have heq : taylorWithinEval f p (Set.Icc 0 h) ξ x = ∑ j ∈ Finset.range (p + 1),
      iteratedDerivWithin j f (Set.Icc 0 h) ξ / (j.factorial : ℝ) * (x - ξ) ^ j := by
    rw [taylor_within_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_eq_mul]; ring
  have hdist : |x - ξ| ≤ h :=
    abs_sub_le_iff.mpr ⟨by linarith [hx.2, hξ.1], by linarith [hξ.2, hx.1]⟩
  calc
    |f x - taylorWithinEval f p (Set.Icc 0 h) ξ x|
        ≤ (M * ((p + 1).factorial : ℝ)) * |x - ξ| ^ (p + 1) / ((p + 1).factorial : ℝ) := by
      rw [heq]; exact abs_sub_partialTaylor_le (p + 1) hh hf_nat hM hξ hx
    _ = M * |x - ξ| ^ (p + 1) := by field_simp [hfac_pos.ne']
    _ ≤ M * h ^ (p + 1) := by gcongr

/-- Supremum-norm degree-`p` Taylor bound on `[0, h]` (`chapter02.tex:424-426`). -/
theorem abs_sub_taylorWithinEval_le {p : ℕ} {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (p + 1) f (Set.Icc 0 h)) {ξ x : ℝ}
    (hξ : ξ ∈ Set.Icc 0 h) (hx : x ∈ Set.Icc 0 h) :
    |f x - taylorWithinEval f p (Set.Icc 0 h) ξ x| ≤
      sSup ((fun t ↦ |iteratedDerivWithin (p + 1) f (Set.Icc 0 h) t| /
          ((p + 1).factorial : ℝ)) '' Set.Icc 0 h) * h ^ (p + 1) := by
  let g : ℝ → ℝ := fun t ↦
    |iteratedDerivWithin (p + 1) f (Set.Icc 0 h) t| / ((p + 1).factorial : ℝ)
  have hf_nat : ContDiffOn ℝ ((p + 1 : ℕ) : WithTop ℕ∞) f (Set.Icc 0 h) := by
    simpa [Nat.cast_add, Nat.cast_one] using hf
  have hbdd : BddAbove (g '' Set.Icc 0 h) := (isCompact_Icc.image_of_continuousOn
    (((hf_nat.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hh)).abs).div_const
      _)).bddAbove
  refine abs_sub_taylorWithinEval_le_of_iteratedDerivWithin_le hh hf ?_ hξ hx
  exact fun t ht ↦ (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (p + 1)))).mp
    (le_csSup hbdd (Set.mem_image_of_mem g ht))

/-- **Quantitative `h`-uniform Simultaneous Approximation Theorem** (`chapter02.tex:406-480`). -/
theorem simultaneous_approx_uniform (p : ℕ) :
    ∃ C_q > 0, ∀ {h : ℝ}, 0 < h → ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (p + 1) f (Set.Icc 0 h) →
      ∀ {P : ℝ[X]}, P ∈ degreeLE ℝ p → ∀ {C₀ M : ℝ},
        (∀ x ∈ Set.Icc 0 h, |f x - P.eval x| ≤ C₀ * h ^ (p + 1)) →
        (∀ x ∈ Set.Icc 0 h,
          |iteratedDerivWithin (p + 1) f (Set.Icc 0 h) x| ≤ M * ((p + 1).factorial : ℝ)) →
        ∀ {k : ℕ}, k ≤ p → ∀ x ∈ Set.Icc 0 h,
          |iteratedDerivWithin k f (Set.Icc 0 h) x - (Polynomial.derivative^[k] P).eval x| ≤
            Real.sqrt C_q * (C₀ + M) * h ^ (p + 1 - k) := by
  obtain ⟨C_q, hCq_pos, hCq⟩ := exists_uniform_shiftedTaylorQuadForm_coercive p
  refine ⟨C_q, hCq_pos, fun {h} hh {f} hf {P} hP {C₀ M} happrox hderiv {k} hk ξ hξ ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 h := ⟨le_rfl, hh.le⟩
  have hC₀_nonneg : 0 ≤ C₀ :=
    nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) (happrox 0 h0_mem)) (pow_pos hh (p + 1))
  have hM_nonneg : 0 ≤ M := nonneg_of_mul_nonneg_left
    (le_trans (abs_nonneg _) (hderiv 0 h0_mem)) (Nat.cast_pos.mpr (Nat.factorial_pos (p + 1)))
  have hCM_nonneg : 0 ≤ C₀ + M := add_nonneg hC₀_nonneg hM_nonneg
  let T : ℝ[X] := shiftedTaylorPoly p ξ (fun j ↦ iteratedDerivWithin j.1 f (Set.Icc 0 h) ξ)
  let W : ℝ[X] := P - T
  have hW_deg : W ∈ degreeLE ℝ p :=
    Submodule.sub_mem (degreeLE ℝ p) hP (shiftedTaylorPoly_mem_degreeLE p ξ _)
  have hW_bound : ∀ t ∈ Set.Icc 0 h, |W.eval t| ≤ (C₀ + M) * h ^ (p + 1) := fun t ht ↦ by
    calc
      |W.eval t| = |(P.eval t - f t) + (f t - T.eval t)| := by simp [W, eval_sub]
      _ ≤ |P.eval t - f t| + |f t - T.eval t| := abs_add_le _ _
      _ ≤ C₀ * h ^ (p + 1) + M * h ^ (p + 1) := by
        rw [abs_sub_comm (P.eval t) (f t),
          ← taylorWithinEval_eq_eval_shiftedTaylorPoly f p (Set.Icc 0 h) ξ t]
        exact add_le_add (happrox t ht)
          (abs_sub_taylorWithinEval_le_of_iteratedDerivWithin_le hh hf hderiv hξ ht)
      _ = (C₀ + M) * h ^ (p + 1) := by ring
  have hW_int : (∫ t in (0 : ℝ)..h, (W.eval t) ^ 2) ≤ (C₀ + M) ^ 2 * h ^ (2 * p + 3) := by
    calc
      (∫ t in (0 : ℝ)..h, (W.eval t) ^ 2)
          ≤ ∫ _t in (0 : ℝ)..h, ((C₀ + M) * h ^ (p + 1)) ^ 2 :=
        intervalIntegral.integral_mono_on hh.le
          (((continuous_eval W).pow 2).intervalIntegrable 0 h) intervalIntegrable_const fun t ht ↦
            (sq_abs (W.eval t)).symm.trans_le
              ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hW_bound t ht))
      _ = (C₀ + M) ^ 2 * h ^ (2 * p + 3) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  let η : ℝ := ξ / h
  have hη_mem : η ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hξ.1 hh.le, (div_le_one hh).mpr hξ.2⟩
  let Z : ℝ[X] := W.comp (C h * X)
  let a : Fin (p + 1) → ℝ := fun j ↦ (Polynomial.derivative^[j.1] Z).eval η
  have hZ_eq : Z = shiftedTaylorPoly p η a :=
    eq_shiftedTaylorPoly_of_mem_degreeLE (comp_C_mul_X_mem_degreeLE hW_deg h) η
  have hQ_le : shiftedTaylorQuadForm p η a ≤ (C₀ + M) ^ 2 * h ^ (2 * p + 2) := by
    calc
      shiftedTaylorQuadForm p η a = h⁻¹ * ∫ t in (0 : ℝ)..h, (W.eval t) ^ 2 := by
        rw [shiftedTaylorQuadForm_apply, ← hZ_eq, intervalIntegral_sq_comp_mul_X W hh.ne']
      _ ≤ h⁻¹ * ((C₀ + M) ^ 2 * h ^ (2 * p + 3)) :=
        mul_le_mul_of_nonneg_left hW_int (inv_nonneg.mpr hh.le)
      _ = (C₀ + M) ^ 2 * h ^ (2 * p + 2) := by
        rw [show h ^ (2 * p + 3) = h * h ^ (2 * p + 2) by ring]; field_simp [hh.ne']
  let k' : Fin (p + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hak_sq : (a k') ^ 2 ≤ (Real.sqrt C_q * (C₀ + M) * h ^ (p + 1)) ^ 2 := by
    calc
      (a k') ^ 2 ≤ C_q * shiftedTaylorQuadForm p η a :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ k')).trans
          (hCq η hη_mem a)
      _ ≤ C_q * ((C₀ + M) ^ 2 * h ^ (2 * p + 2)) :=
        mul_le_mul_of_nonneg_left hQ_le hCq_pos.le
      _ = (Real.sqrt C_q * (C₀ + M) * h ^ (p + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hCq_pos.le]; ring
  have hak_abs : |a k'| ≤ Real.sqrt C_q * (C₀ + M) * h ^ (p + 1) :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
  have hak_eq : a k' = h ^ k * ((Polynomial.derivative^[k] P).eval ξ -
      iteratedDerivWithin k f (Set.Icc 0 h) ξ) := by
    let D : Module.End ℝ ℝ[X] := Polynomial.derivative
    dsimp [a, Z, W, k']
    rw [eval_iterate_derivative_comp_mul_X, mul_div_cancel₀ ξ hh.ne',
      ← pow_apply_eq_iterate (f := D), map_sub, pow_apply_eq_iterate, pow_apply_eq_iterate,
      eval_sub, eval_iterate_derivative_shiftedTaylorPoly p ξ _ k']
  have hk_pos : 0 < h ^ k := pow_pos hh k
  have hpow_split : h ^ (p + 1) = h ^ k * h ^ (p + 1 - k) := by
    rw [← pow_add, Nat.add_sub_of_le (hk.trans (Nat.le_succ p))]
  refine le_of_mul_le_mul_left ?_ hk_pos
  calc
    h ^ k * |iteratedDerivWithin k f (Set.Icc 0 h) ξ - (Polynomial.derivative^[k] P).eval ξ|
        = |a k'| := by rw [hak_eq, abs_mul, abs_of_pos hk_pos, abs_sub_comm]
    _ ≤ Real.sqrt C_q * (C₀ + M) * h ^ (p + 1) := hak_abs
    _ = h ^ k * (Real.sqrt C_q * (C₀ + M) * h ^ (p + 1 - k)) := by rw [hpow_split]; ring

/-- **Simultaneous Approximation Theorem (`Fin p` indexing, `chapter02.tex:406-416`)**. -/
theorem simultaneous_approx_fin {p : ℕ} (hp : 1 ≤ p) {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (p + 1) f (Set.Icc 0 h)) {P : ℝ[X]} (hP : P ∈ degreeLE ℝ p) {C₀ : ℝ}
    (happrox : ∀ x ∈ Set.Icc 0 h, |f x - P.eval x| ≤ C₀ * h ^ (p + 1)) :
    ∃ C : Fin p → ℝ, ∀ k : Fin p, ∀ x ∈ Set.Icc 0 h,
      |iteratedDerivWithin (k.1 + 1) f (Set.Icc 0 h) x -
          (Polynomial.derivative^[k.1 + 1] P).eval x| ≤ C k * h ^ (p - k.1) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hp)
  obtain ⟨C_q, _, huni⟩ := simultaneous_approx_uniform (p' + 1)
  let g : ℝ → ℝ := fun t ↦
    |iteratedDerivWithin (p' + 2) f (Set.Icc 0 h) t| / ((p' + 2).factorial : ℝ)
  have hf_nat : ContDiffOn ℝ ((p' + 2 : ℕ) : WithTop ℕ∞) f (Set.Icc 0 h) := by
    convert hf using 2; norm_cast
  obtain ⟨x_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hh.le)
    (((hf_nat.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hh)).abs).div_const _)
  have hderiv : ∀ x ∈ Set.Icc 0 h,
      |iteratedDerivWithin (p' + 2) f (Set.Icc 0 h) x| ≤ g x_max * ((p' + 2).factorial : ℝ) :=
    fun x hx ↦ (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (p' + 2)))).mp (hmax hx)
  refine ⟨fun _ ↦ Real.sqrt C_q * (C₀ + g x_max), fun k x hx ↦ ?_⟩
  simpa [Nat.succ_sub_succ_eq_sub (p' + 1) k.1] using
    huni hh hf hP happrox hderiv (Nat.succ_le_of_lt k.2) x hx

/-- **Simultaneous Approximation Theorem (`k ∈ Set.Icc 1 p` indexing, `chapter02.tex:406-416`)**. -/
theorem simultaneous_approx_Icc {p : ℕ} (hp : 1 ≤ p) {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (p + 1) f (Set.Icc 0 h)) {P : ℝ[X]} (hP : P ∈ degreeLE ℝ p) {C₀ : ℝ}
    (happrox : ∀ x ∈ Set.Icc 0 h, |f x - P.eval x| ≤ C₀ * h ^ (p + 1)) :
    ∃ C : ℕ → ℝ, ∀ k ∈ Set.Icc 1 p, ∀ x ∈ Set.Icc 0 h,
      |iteratedDerivWithin k f (Set.Icc 0 h) x - (Polynomial.derivative^[k] P).eval x| ≤
        C k * h ^ (p + 1 - k) := by
  obtain ⟨C_fin, hC_fin⟩ := simultaneous_approx_fin hp hh hf hP happrox
  refine ⟨fun k ↦ if hk : k - 1 < p then C_fin ⟨k - 1, hk⟩ else 0,
    fun k ⟨hk_lo, hk_hi⟩ x hx ↦ ?_⟩
  have hk1 : k - 1 < p := by omega
  have hexp : p - (k - 1) = p + 1 - k := by omega
  simpa [hk1, Nat.sub_add_cancel hk_lo, hexp] using hC_fin ⟨k - 1, hk1⟩ x hx

/-- **Simultaneous Approximation Theorem for global `C^{p+1}` functions**. -/
theorem simultaneous_approx_contDiff {p : ℕ} (hp : 1 ≤ p) {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (p + 1) f) {P : ℝ[X]} (hP : P ∈ degreeLE ℝ p) {C₀ : ℝ}
    (happrox : ∀ x ∈ Set.Icc 0 h, |f x - P.eval x| ≤ C₀ * h ^ (p + 1)) :
    ∃ C : ℕ → ℝ, ∀ k ∈ Set.Icc 1 p, ∀ x ∈ Set.Icc 0 h,
      |iteratedDeriv k f x - (Polynomial.derivative^[k] P).eval x| ≤ C k * h ^ (p + 1 - k) := by
  obtain ⟨C, hC⟩ := simultaneous_approx_Icc hp hh hf.contDiffOn hP happrox
  refine ⟨C, fun k hk x hx ↦ ?_⟩
  have hf_k : ContDiff ℝ (k : ℕ) f := hf.of_le (by exact_mod_cast (hk.2.trans (Nat.le_succ p)))
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hh) hf_k.contDiffAt hx]
  exact hC k hk x hx

private theorem iteratedDeriv_exp_eq (j : ℕ) : iteratedDeriv j Real.exp = Real.exp := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]

/-- **Concrete non-vacuity witness**: `Real.exp` approximated by its Maclaurin polynomial on
`[0, h]` (`0 < h`, `1 ≤ p`) with strictly nonzero error at `x = h`. -/
theorem simultaneous_approx_exp_witness {p : ℕ} (hp : 1 ≤ p) {h : ℝ} (hh : 0 < h) :
    let P : ℝ[X] := shiftedTaylorPoly p 0 (fun _ ↦ 1)
    P ∈ degreeLE ℝ p ∧ Real.exp h ≠ P.eval h ∧
      (∀ x ∈ Set.Icc 0 h,
        |Real.exp x - P.eval x| ≤ (Real.exp h / ((p + 1).factorial : ℝ)) * h ^ (p + 1)) ∧
      ∃ C : ℕ → ℝ, ∀ k ∈ Set.Icc 1 p, ∀ x ∈ Set.Icc 0 h,
        |iteratedDeriv k Real.exp x - (Polynomial.derivative^[k] P).eval x| ≤
          C k * h ^ (p + 1 - k) := by
  intro P
  have hP_deg : P ∈ degreeLE ℝ p := shiftedTaylorPoly_mem_degreeLE p 0 (fun _ ↦ 1)
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 h := ⟨le_rfl, hh.le⟩
  have hiter_exp : ∀ j t, t ∈ Set.Icc 0 h →
      iteratedDerivWithin j Real.exp (Set.Icc 0 h) t = Real.exp t := fun _ _ ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hh)
      Real.contDiff_exp.contDiffAt ht, iteratedDeriv_exp_eq]
  have hP_taylor : ∀ x : ℝ, P.eval x = taylorWithinEval Real.exp p (Set.Icc 0 h) 0 x := fun x ↦ by
    rw [taylorWithinEval_eq_eval_shiftedTaylorPoly]
    have hcoeff : (fun j : Fin (p + 1) ↦
        iteratedDerivWithin j.1 Real.exp (Set.Icc 0 h) 0) = fun _ ↦ 1 :=
      funext fun j ↦ by rw [hiter_exp j.1 0 h0_mem, Real.exp_zero]
    rw [hcoeff]
  have hderiv_bound : ∀ t ∈ Set.Icc 0 h,
      |iteratedDerivWithin (p + 1) Real.exp (Set.Icc 0 h) t| ≤
        (Real.exp h / ((p + 1).factorial : ℝ)) * ((p + 1).factorial : ℝ) := fun t ht ↦ by
    rw [hiter_exp (p + 1) t ht, abs_of_pos (Real.exp_pos t),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p + 1)))]
    exact Real.exp_le_exp.mpr ht.2
  have happrox : ∀ x ∈ Set.Icc 0 h,
      |Real.exp x - P.eval x| ≤ (Real.exp h / ((p + 1).factorial : ℝ)) * h ^ (p + 1) :=
    fun x hx ↦ hP_taylor x ▸ abs_sub_taylorWithinEval_le_of_iteratedDerivWithin_le hh
      Real.contDiff_exp.contDiffOn hderiv_bound h0_mem hx
  have hsum_eq : P.eval h = ∑ j ∈ Finset.range (p + 1), h ^ j / (j.factorial : ℝ) := by
    rw [eval_shiftedTaylorPoly,
      Fin.sum_univ_eq_sum_range (fun j ↦ (1 : ℝ) / (j.factorial : ℝ) * (h - 0) ^ j) (p + 1)]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlt : P.eval h < Real.exp h := by
    calc
      P.eval h < P.eval h + h ^ (p + 1) / ((p + 1).factorial : ℝ) := by
        linarith [div_pos (pow_pos hh (p + 1))
          (Nat.cast_pos.mpr (Nat.factorial_pos (p + 1)) : (0 : ℝ) < (p + 1).factorial)]
      _ = ∑ j ∈ Finset.range (p + 2), h ^ j / (j.factorial : ℝ) := by
        rw [Finset.sum_range_succ, hsum_eq]
      _ ≤ Real.exp h := Real.sum_le_exp_of_nonneg hh.le (p + 2)
  exact ⟨hP_deg, hlt.ne', happrox,
    simultaneous_approx_contDiff hp hh Real.contDiff_exp hP_deg happrox⟩

end Papers.arxiv_2610_12888

end
end
