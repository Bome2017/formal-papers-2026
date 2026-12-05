module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, David J. B. Lloyd,
   Daniel J. Ratliff, Patrick Sprenger, "Heteroclinic connections between finite-amplitude
   periodic orbits emerging from a codimension two singularity", arXiv:2602.05680,
   https://arxiv.org/abs/2602.05680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05680.FloquetJordan
public import Papers.arxiv_2602_05680.PeriodicOrbits

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Bloch Spectral Operator, Polynomial Expansion, and Complex Periodic Pairing

Formalizes the complex Bloch spectral operator `(i ν + k ∂_z)^4 + σ (i ν + k ∂_z)^2 + Vpp`
and its `2π`-periodic solvability pairing for Appendix D of
`arXiv:2602.05680`. All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 0. Complex-Valued Calculus Helpers -/

section ComplexCalculusHelpers

private lemma contDiffAt_iteratedDeriv_of_le_gen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k m : ℕ} {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ (m + k : ℕ) f x) :
    ContDiffAt ℝ m (iteratedDeriv k f) x := by
  rw [show iteratedDeriv k f = fun y ↦ iteratedFDeriv ℝ k f y fun _ : Fin k ↦ (1 : ℝ) from
    funext fun y ↦ iteratedDeriv_eq_iteratedFDeriv]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) E
    (fun _ : Fin k ↦ (1 : ℝ))).contDiff.contDiffAt.comp x
    (hf.iteratedFDeriv_right (m := m) le_rfl)

private lemma hasDerivAt_iteratedDeriv_of_lt_gen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k n : ℕ} {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ n f x) (hk : k < n) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((contDiffAt_iteratedDeriv_of_le_gen
    (hf.of_le (by exact_mod_cast (by omega : 1 + k ≤ n)))).differentiableAt
    one_ne_zero).hasDerivAt

private lemma clm_iteratedDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    ∀ (n : ℕ) {f : ℝ → E} {x : ℝ}, ContDiffAt ℝ n f x →
      iteratedDeriv n (fun y ↦ L (f y)) x = L (iteratedDeriv n f x)
  | 0, _, _, _ => rfl
  | n + 1, f, x, hf => by
    have hfun : (fun y ↦ iteratedDeriv n (fun t ↦ L (f t)) y) =ᶠ[𝓝 x]
        fun y ↦ L (iteratedDeriv n f y) :=
      ((hf.of_le (by exact_mod_cast Nat.le_succ n)).eventually (by simp)).mono fun y hy ↦
        clm_iteratedDeriv L n hy
    have hd := hasDerivAt_iteratedDeriv_of_lt_gen hf (Nat.lt_succ_self n)
    rw [iteratedDeriv_succ, hfun.deriv_eq]
    exact (L.hasFDerivAt.comp_hasDerivAt x hd).deriv

/-- Commutes `iteratedDeriv n` past the real-to-complex inclusion `ℝ → ℂ`. -/
theorem iteratedDeriv_ofReal_at {n : ℕ} {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ n f x) :
    iteratedDeriv n (fun y ↦ (f y : ℂ)) x = ((iteratedDeriv n f x : ℝ) : ℂ) :=
  clm_iteratedDeriv Complex.ofRealCLM n hf

end ComplexCalculusHelpers

/-! ### 1. Bloch Spectral Operator and Polynomial Expansion -/

section BlochOperatorDefs

/-- First-order Bloch differential operator `(i ν + k ∂_z) W`. -/
noncomputable def blochShiftOp (k ν : ℝ) (W : ℝ → ℂ) (z : ℝ) : ℂ :=
  Complex.I * (ν : ℂ) * W z + (k : ℂ) * deriv W z

theorem blochShiftOp_def (k ν : ℝ) :
    blochShiftOp k ν = fun W z ↦ Complex.I * (ν : ℂ) * W z + (k : ℂ) * deriv W z := by rfl

@[simp] theorem blochShiftOp_apply (k ν : ℝ) (W : ℝ → ℂ) (z : ℝ) :
    blochShiftOp k ν W z = Complex.I * (ν : ℂ) * W z + (k : ℂ) * deriv W z := by rfl

/-- Complex linearity of `blochShiftOp` under constant scalar multiplication. -/
theorem blochShiftOp_const_mul (k ν : ℝ) (c : ℂ) (W : ℝ → ℂ) (z : ℝ) :
    blochShiftOp k ν (fun w ↦ c * W w) z = c * blochShiftOp k ν W z := by
  rw [blochShiftOp_apply, blochShiftOp_apply, deriv_const_mul_field]; ring

/-- Complex Bloch spectral operator `(i ν + k ∂_z)^4 + σ (i ν + k ∂_z)^2 + Vpp`. -/
noncomputable def blochOperator (σ k : ℝ) (Vpp : ℝ → ℝ) (ν : ℝ) (W : ℝ → ℂ) (z : ℝ) : ℂ :=
  (blochShiftOp k ν)^[4] W z + (σ : ℂ) * (blochShiftOp k ν)^[2] W z + (Vpp z : ℂ) * W z

theorem blochOperator_def (σ k : ℝ) (Vpp : ℝ → ℝ) (ν : ℝ) :
    blochOperator σ k Vpp ν = fun W z ↦ (blochShiftOp k ν)^[4] W z +
      (σ : ℂ) * (blochShiftOp k ν)^[2] W z + (Vpp z : ℂ) * W z := by rfl

@[simp] theorem blochOperator_apply (σ k : ℝ) (Vpp : ℝ → ℝ) (ν : ℝ) (W : ℝ → ℂ) (z : ℝ) :
    blochOperator σ k Vpp ν W z = (blochShiftOp k ν)^[4] W z +
      (σ : ℂ) * (blochShiftOp k ν)^[2] W z + (Vpp z : ℂ) * W z := by rfl

/-- Complex linearity of `blochOperator` under constant scalar multiplication. -/
theorem blochOperator_const_mul (σ k : ℝ) (Vpp : ℝ → ℝ) (ν : ℝ) (c : ℂ) (W : ℝ → ℂ) (z : ℝ) :
    blochOperator σ k Vpp ν (fun w ↦ c * W w) z = c * blochOperator σ k Vpp ν W z := by
  have hit : ∀ m : ℕ, ∀ w, (blochShiftOp k ν)^[m] (fun y ↦ c * W y) w =
      c * (blochShiftOp k ν)^[m] W w := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        show (blochShiftOp k ν)^[m] (fun y ↦ c * W y) = fun y ↦ c * (blochShiftOp k ν)^[m] W y
          from funext ih]
      exact blochShiftOp_const_mul k ν c _ w
  rw [blochOperator_apply, blochOperator_apply, hit 4 z, hit 2 z]; ring

/-- Complexified Taylor-coefficient operators `M_0^ℂ, ..., M_4^ℂ` of the Bloch pencil. -/
noncomputable def blochPencilCoeff (σ k : ℝ) (Vpp : ℝ → ℝ) : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0 => fun v z ↦ (k : ℂ) ^ 4 * iteratedDeriv 4 v z +
      (σ : ℂ) * (k : ℂ) ^ 2 * iteratedDeriv 2 v z + (Vpp z : ℂ) * v z
  | 1 => fun v z ↦ 4 * (k : ℂ) ^ 3 * iteratedDeriv 3 v z +
      2 * (σ : ℂ) * (k : ℂ) * deriv v z
  | 2 => fun v z ↦ 6 * (k : ℂ) ^ 2 * iteratedDeriv 2 v z + (σ : ℂ) * v z
  | 3 => fun v z ↦ 4 * (k : ℂ) * deriv v z
  | 4 => fun v z ↦ v z
  | _ + 5 => fun _ _ ↦ 0

theorem blochPencilCoeff_zero (σ k : ℝ) (Vpp : ℝ → ℝ) :
    blochPencilCoeff σ k Vpp 0 = fun v z ↦ (k : ℂ) ^ 4 * iteratedDeriv 4 v z +
      (σ : ℂ) * (k : ℂ) ^ 2 * iteratedDeriv 2 v z + (Vpp z : ℂ) * v z := by rfl

theorem blochPencilCoeff_one (σ k : ℝ) (Vpp : ℝ → ℝ) :
    blochPencilCoeff σ k Vpp 1 = fun v z ↦ 4 * (k : ℂ) ^ 3 * iteratedDeriv 3 v z +
      2 * (σ : ℂ) * (k : ℂ) * deriv v z := by rfl

theorem blochPencilCoeff_two (σ k : ℝ) (Vpp : ℝ → ℝ) :
    blochPencilCoeff σ k Vpp 2 = fun v z ↦ 6 * (k : ℂ) ^ 2 * iteratedDeriv 2 v z +
      (σ : ℂ) * v z := by rfl

theorem blochPencilCoeff_three (σ k : ℝ) (Vpp : ℝ → ℝ) :
    blochPencilCoeff σ k Vpp 3 = fun v z ↦ 4 * (k : ℂ) * deriv v z := by rfl

theorem blochPencilCoeff_four (σ k : ℝ) (Vpp : ℝ → ℝ) :
    blochPencilCoeff σ k Vpp 4 = fun v z ↦ v z := by rfl

@[simp] theorem blochPencilCoeff_zero_apply (σ k : ℝ) (Vpp : ℝ → ℝ) (v : ℝ → ℂ) (z : ℝ) :
    blochPencilCoeff σ k Vpp 0 v z = (k : ℂ) ^ 4 * iteratedDeriv 4 v z +
      (σ : ℂ) * (k : ℂ) ^ 2 * iteratedDeriv 2 v z + (Vpp z : ℂ) * v z := by rfl

@[simp] theorem blochPencilCoeff_one_apply (σ k : ℝ) (Vpp : ℝ → ℝ) (v : ℝ → ℂ) (z : ℝ) :
    blochPencilCoeff σ k Vpp 1 v z = 4 * (k : ℂ) ^ 3 * iteratedDeriv 3 v z +
      2 * (σ : ℂ) * (k : ℂ) * deriv v z := by rfl

@[simp] theorem blochPencilCoeff_two_apply (σ k : ℝ) (Vpp : ℝ → ℝ) (v : ℝ → ℂ) (z : ℝ) :
    blochPencilCoeff σ k Vpp 2 v z = 6 * (k : ℂ) ^ 2 * iteratedDeriv 2 v z +
      (σ : ℂ) * v z := by rfl

@[simp] theorem blochPencilCoeff_three_apply (σ k : ℝ) (Vpp : ℝ → ℝ) (v : ℝ → ℂ) (z : ℝ) :
    blochPencilCoeff σ k Vpp 3 v z = 4 * (k : ℂ) * deriv v z := by rfl

@[simp] theorem blochPencilCoeff_four_apply (σ k : ℝ) (Vpp : ℝ → ℝ) (v : ℝ → ℂ) (z : ℝ) :
    blochPencilCoeff σ k Vpp 4 v z = v z := by rfl

theorem blochPencilCoeff_add_five (σ k : ℝ) (Vpp : ℝ → ℝ) (r : ℕ) :
    blochPencilCoeff σ k Vpp (r + 5) = fun _ _ ↦ 0 := by rfl

@[simp] theorem blochPencilCoeff_add_five_apply (σ k : ℝ) (Vpp : ℝ → ℝ) (r : ℕ)
    (v : ℝ → ℂ) (z : ℝ) : blochPencilCoeff σ k Vpp (r + 5) v z = 0 := by rfl

/-- Complexified `blochPencilCoeff` (`j ≤ 4`) on embedded real `SmoothPeriodic` functions agrees
with `floquetPencilCoeff`. -/
theorem blochPencilCoeff_ofReal (σ k : ℝ) (Vpp v : SmoothPeriodic) {j : ℕ} (hj : j ≤ 4)
    (z : ℝ) : blochPencilCoeff σ k Vpp.1 j (fun w ↦ (v.1 w : ℂ)) z =
      ((floquetPencilCoeff σ k Vpp j v).1 z : ℂ) := by
  have hv4 : ContDiffAt ℝ (4 : ℕ) v.1 z := (smoothPeriodic_contDiff_nat v 4).contDiffAt
  have hd1 : deriv (fun w ↦ (v.1 w : ℂ)) z = ((deriv v.1 z : ℝ) : ℂ) := by
    simpa [iteratedDeriv_one] using iteratedDeriv_ofReal_at (n := 1) (hv4.of_le (by norm_num))
  have hd2 := iteratedDeriv_ofReal_at (n := 2) (hv4.of_le (by norm_num))
  have hd3 := iteratedDeriv_ofReal_at (n := 3) (hv4.of_le (by norm_num))
  have hd4 := iteratedDeriv_ofReal_at (n := 4) hv4
  match j with
  | 0 =>
    rw [blochPencilCoeff_zero_apply, hd4, hd2, floquetPencilCoeff_zero_apply]; push_cast; ring
  | 1 =>
    rw [blochPencilCoeff_one_apply, hd3, hd1, floquetPencilCoeff_one_apply]; push_cast; ring
  | 2 => rw [blochPencilCoeff_two_apply, hd2, floquetPencilCoeff_two_apply]; push_cast; ring
  | 3 => rw [blochPencilCoeff_three_apply, hd1, floquetPencilCoeff_three_apply]; push_cast; ring
  | 4 => rw [blochPencilCoeff_four_apply, floquetPencilCoeff_four_apply]
  | _ + 5 => omega

/-- Constant complex scalar multiplication pulls out of `blochPencilCoeff`. -/
theorem blochPencilCoeff_const_mul (σ k : ℝ) (Vpp : ℝ → ℝ) (j : ℕ) (c : ℂ) (v : ℝ → ℂ)
    (z : ℝ) : blochPencilCoeff σ k Vpp j (fun w ↦ c * v w) z =
      c * blochPencilCoeff σ k Vpp j v z := by
  rcases j with _ | _ | _ | _ | _ | j
  · simp [iteratedDeriv_const_mul_field]; ring
  · simp [deriv_const_mul_field, iteratedDeriv_const_mul_field]; ring
  · simp [iteratedDeriv_const_mul_field]; ring
  · simp [deriv_const_mul_field]; ring
  · simp
  · simp [blochPencilCoeff]

private lemma blochShiftOp_iterate_two {k ν : ℝ} {W : ℝ → ℂ} {z : ℝ}
    (hW : ContDiffAt ℝ (2 : ℕ) W z) :
    (blochShiftOp k ν)^[2] W z = (Complex.I * (ν : ℂ)) ^ 2 * W z +
      2 * (Complex.I * (ν : ℂ)) * (k : ℂ) * deriv W z +
      (k : ℂ) ^ 2 * iteratedDeriv 2 W z := by
  rw [Function.iterate_succ_apply', Function.iterate_one, blochShiftOp_apply]
  have hd0 := (hW.differentiableAt (by norm_num)).hasDerivAt
  have hd1 : HasDerivAt (deriv W) (iteratedDeriv 2 W z) z := by
    simpa [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_lt_gen (k := 1) (n := 2) hW (by omega)
  have hderiv : deriv (blochShiftOp k ν W) z =
      Complex.I * (ν : ℂ) * deriv W z + (k : ℂ) * iteratedDeriv 2 W z :=
    ((hd0.const_mul (Complex.I * (ν : ℂ))).add (hd1.const_mul (k : ℂ))).deriv
  rw [hderiv, blochShiftOp_apply]; ring

private lemma blochShiftOp_iterate_four {k ν : ℝ} {W : ℝ → ℂ} {z : ℝ}
    (hW : ContDiffAt ℝ (4 : ℕ) W z) :
    (blochShiftOp k ν)^[4] W z = (Complex.I * (ν : ℂ)) ^ 4 * W z +
      4 * (Complex.I * (ν : ℂ)) ^ 3 * (k : ℂ) * deriv W z +
      6 * (Complex.I * (ν : ℂ)) ^ 2 * (k : ℂ) ^ 2 * iteratedDeriv 2 W z +
      4 * (Complex.I * (ν : ℂ)) * (k : ℂ) ^ 3 * iteratedDeriv 3 W z +
      (k : ℂ) ^ 4 * iteratedDeriv 4 W z := by
  let a : ℂ := Complex.I * (ν : ℂ)
  have hev_fn : ∀ {w : ℝ}, ContDiffAt ℝ (2 : ℕ) W w → (blochShiftOp k ν)^[2] W =ᶠ[𝓝 w]
      fun t ↦ a ^ 2 * W t + 2 * a * (k : ℂ) * deriv W t +
        (k : ℂ) ^ 2 * iteratedDeriv 2 W t := fun hw ↦
    (hw.eventually (by simp)).mono fun t ht ↦ blochShiftOp_iterate_two ht
  have hd_eq : ∀ {w : ℝ}, ContDiffAt ℝ (4 : ℕ) W w →
      deriv ((blochShiftOp k ν)^[2] W) w = a ^ 2 * deriv W w +
        2 * a * (k : ℂ) * iteratedDeriv 2 W w + (k : ℂ) ^ 2 * iteratedDeriv 3 W w := by
    intro w hw
    have hdw1 : HasDerivAt (deriv W) (iteratedDeriv 2 W w) w := by
      simpa [iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_of_lt_gen (k := 1) (n := 4) hw (by omega)
    rw [(hev_fn (hw.of_le (by norm_num))).deriv_eq]
    exact ((((hw.differentiableAt (by norm_num)).hasDerivAt.const_mul _).add
      (hdw1.const_mul _)).add
      ((hasDerivAt_iteratedDeriv_of_lt_gen (k := 2) (n := 4) hw (by omega)).const_mul _)).deriv
  have h2cont : ContDiffAt ℝ (2 : ℕ) ((blochShiftOp k ν)^[2] W) z := by
    have hW1 : ContDiffAt ℝ (2 : ℕ) (deriv W) z := by
      simpa [iteratedDeriv_one] using
        contDiffAt_iteratedDeriv_of_le_gen (k := 1) (m := 2) (hW.of_le (by norm_num))
    exact (((contDiffAt_const.mul (hW.of_le (by norm_num))).add (contDiffAt_const.mul hW1)).add
      (contDiffAt_const.mul (contDiffAt_iteratedDeriv_of_le_gen (k := 2) (m := 2) hW))
      ).congr_of_eventuallyEq (hev_fn (hW.of_le (by norm_num)))
  have hd2_val : iteratedDeriv 2 ((blochShiftOp k ν)^[2] W) z =
      a ^ 2 * iteratedDeriv 2 W z + 2 * a * (k : ℂ) * iteratedDeriv 3 W z +
      (k : ℂ) ^ 2 * iteratedDeriv 4 W z := by
    have hd1 : HasDerivAt (deriv W) (iteratedDeriv 2 W z) z := by
      simpa [iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_of_lt_gen (k := 1) (n := 4) hW (by omega)
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      Filter.EventuallyEq.deriv_eq ((hW.eventually (by simp)).mono fun _ hw ↦ hd_eq hw)]
    exact (((hd1.const_mul _).add
      ((hasDerivAt_iteratedDeriv_of_lt_gen (k := 2) (n := 4) hW (by omega)).const_mul _)).add
      ((hasDerivAt_iteratedDeriv_of_lt_gen (k := 3) (n := 4) hW (by omega)).const_mul _)).deriv
  rw [show (blochShiftOp k ν)^[4] W z = (blochShiftOp k ν)^[2] ((blochShiftOp k ν)^[2] W) z
      from rfl, blochShiftOp_iterate_two h2cont,
    blochShiftOp_iterate_two (hW.of_le (by norm_num)), hd_eq hW, hd2_val]
  ring

/-- Polynomial expansion of `blochOperator` in powers of `i ν` matching `blochPencilCoeff`. -/
theorem blochOperator_eq_poly (σ k : ℝ) (Vpp : ℝ → ℝ) (ν : ℝ) {W : ℝ → ℂ} {z : ℝ}
    (hW : ContDiffAt ℝ 4 W z) :
    blochOperator σ k Vpp ν W z =
      blochPencilCoeff σ k Vpp 0 W z +
      (Complex.I * (ν : ℂ)) * blochPencilCoeff σ k Vpp 1 W z +
      (Complex.I * (ν : ℂ)) ^ 2 * blochPencilCoeff σ k Vpp 2 W z +
      (Complex.I * (ν : ℂ)) ^ 3 * blochPencilCoeff σ k Vpp 3 W z +
      (Complex.I * (ν : ℂ)) ^ 4 * blochPencilCoeff σ k Vpp 4 W z := by
  have hW4 : ContDiffAt ℝ (4 : ℕ) W z := hW
  rw [blochOperator_apply, blochShiftOp_iterate_four hW4,
    blochShiftOp_iterate_two (hW4.of_le (by norm_num))]
  simp only [blochPencilCoeff_zero_apply, blochPencilCoeff_one_apply,
    blochPencilCoeff_two_apply, blochPencilCoeff_three_apply, blochPencilCoeff_four_apply]
  ring

/-- At `ν = 0`, `blochOperator` reduces to `blochPencilCoeff σ k Vpp 0`. -/
theorem blochOperator_zero (σ k : ℝ) (Vpp : ℝ → ℝ) {W : ℝ → ℂ} {z : ℝ}
    (hW : ContDiffAt ℝ 4 W z) :
    blochOperator σ k Vpp 0 W z = blochPencilCoeff σ k Vpp 0 W z := by
  rw [blochOperator_eq_poly σ k Vpp 0 hW]; simp

end BlochOperatorDefs

/-! ### 2. Complex `2π`-Periodic Inner Product and Solvability -/

section BlochInnerProduct

/-- Complex `2π`-periodic `L²` pairing `(1 / (2π)) ∫₀^{2π} (a z : ℂ) * b z dz`. -/
noncomputable def blochInnerProdReal (a : ℝ → ℝ) (b : ℝ → ℂ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ z in (0 : ℝ)..(2 * Real.pi), (a z : ℂ) * b z

theorem blochInnerProdReal_def (a : ℝ → ℝ) (b : ℝ → ℂ) :
    blochInnerProdReal a b = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ z in (0 : ℝ)..(2 * Real.pi), (a z : ℂ) * b z := by rfl

@[simp] theorem blochInnerProdReal_apply (a : ℝ → ℝ) (b : ℝ → ℂ) :
    blochInnerProdReal a b = ((Real.pi⁻¹ * 2⁻¹ : ℝ) : ℂ) *
      ∫ z in (0 : ℝ)..(2 * Real.pi), (a z : ℂ) * b z := by
  rw [blochInnerProdReal_def, one_div, mul_inv_rev]

/-- Embedded real functions `b : ℝ → ℝ` satisfy
`blochInnerProdReal a b = (periodicInnerProd a b : ℂ)`. -/
theorem blochInnerProdReal_ofReal (a b : ℝ → ℝ) :
    blochInnerProdReal a (fun z ↦ (b z : ℂ)) = (periodicInnerProd a b : ℂ) := by
  rw [blochInnerProdReal_def, periodicInnerProd_def,
    show (fun z ↦ (a z : ℂ) * (b z : ℂ)) = fun z ↦ ((a z * b z : ℝ) : ℂ) from
      funext fun z ↦ by push_cast; rfl,
    intervalIntegral.integral_ofReal]
  push_cast; rfl

/-- Right additivity of `blochInnerProdReal`. -/
theorem blochInnerProdReal_add_right {a : ℝ → ℝ} {b c : ℝ → ℂ}
    (hab : IntervalIntegrable (fun z ↦ (a z : ℂ) * b z) volume 0 (2 * Real.pi))
    (hac : IntervalIntegrable (fun z ↦ (a z : ℂ) * c z) volume 0 (2 * Real.pi)) :
    blochInnerProdReal a (fun z ↦ b z + c z) =
      blochInnerProdReal a b + blochInnerProdReal a c := by
  simp only [blochInnerProdReal_def]
  rw [show (fun z ↦ (a z : ℂ) * (b z + c z)) = fun z ↦ (a z : ℂ) * b z + (a z : ℂ) * c z from
    funext fun z ↦ mul_add _ _ _, intervalIntegral.integral_add hab hac, mul_add]

/-- Right subtraction of `blochInnerProdReal`. -/
theorem blochInnerProdReal_sub_right {a : ℝ → ℝ} {b c : ℝ → ℂ}
    (hab : IntervalIntegrable (fun z ↦ (a z : ℂ) * b z) volume 0 (2 * Real.pi))
    (hac : IntervalIntegrable (fun z ↦ (a z : ℂ) * c z) volume 0 (2 * Real.pi)) :
    blochInnerProdReal a (fun z ↦ b z - c z) =
      blochInnerProdReal a b - blochInnerProdReal a c := by
  simp only [blochInnerProdReal_def]
  rw [show (fun z ↦ (a z : ℂ) * (b z - c z)) = fun z ↦ (a z : ℂ) * b z - (a z : ℂ) * c z from
    funext fun z ↦ mul_sub _ _ _, intervalIntegral.integral_sub hab hac, mul_sub]

/-- Right complex-scalar homogeneity of `blochInnerProdReal`. -/
theorem blochInnerProdReal_const_mul_right (c : ℂ) (a : ℝ → ℝ) (b : ℝ → ℂ) :
    blochInnerProdReal a (fun z ↦ c * b z) = c * blochInnerProdReal a b := by
  simp only [blochInnerProdReal_def]
  rw [show (fun z ↦ (a z : ℂ) * (c * b z)) = fun z ↦ c * ((a z : ℂ) * b z) from
    funext fun z ↦ by ring, intervalIntegral.integral_const_mul]
  ring

/-- Decomposition of `blochInnerProdReal` into real and imaginary `periodicInnerProd` parts. -/
theorem blochInnerProdReal_re_add_im {a : ℝ → ℝ} {b : ℝ → ℂ}
    (ha : Continuous a) (hb : Continuous b) :
    blochInnerProdReal a b =
      (periodicInnerProd a (fun z ↦ (b z).re) : ℂ) +
      Complex.I * (periodicInnerProd a (fun z ↦ (b z).im) : ℂ) := by
  have hir : IntervalIntegrable (fun z ↦ ((a z * (b z).re : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp
      (ha.mul (Complex.continuous_re.comp hb))).intervalIntegrable _ _
  have hii : IntervalIntegrable (fun z ↦ Complex.I * ((a z * (b z).im : ℝ) : ℂ)) volume
      0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (ha.mul (Complex.continuous_im.comp hb)))).intervalIntegrable _ _
  rw [blochInnerProdReal_def,
    show (fun z ↦ (a z : ℂ) * b z) =
      fun z ↦ ((a z * (b z).re : ℝ) : ℂ) + Complex.I * ((a z * (b z).im : ℝ) : ℂ) from
      funext fun z ↦ by apply Complex.ext <;> simp,
    intervalIntegral.integral_add hir hii, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    periodicInnerProd_apply, periodicInnerProd_apply]
  simp only [one_div, mul_inv_rev]; push_cast; ring

/-- Symmetry of `blochPencilCoeff σ k Vpp 0` under `blochInnerProdReal` on smooth `2π`-periodic
functions. -/
theorem blochInnerProdReal_pencilZero_symm {σ k : ℝ} {Vpp a : ℝ → ℝ} {v : ℝ → ℂ}
    (hVpp : Continuous Vpp) (ha : ContDiff ℝ 4 a) (haper : Function.Periodic a (2 * Real.pi))
    (hv : ContDiff ℝ 4 v) (hvper : Function.Periodic v (2 * Real.pi)) :
    blochInnerProdReal a (blochPencilCoeff σ k Vpp 0 v) =
      blochInnerProdReal (fun z ↦ k ^ 4 * iteratedDeriv 4 a z +
        σ * k ^ 2 * iteratedDeriv 2 a z + Vpp z * a z) v := by
  have hMv_cont : Continuous (blochPencilCoeff σ k Vpp 0 v) :=
    ((continuous_const.mul (hv.continuous_iteratedDeriv 4 le_rfl)).add
      (continuous_const.mul (hv.continuous_iteratedDeriv 2 (by norm_num)))).add
      ((Complex.continuous_ofReal.comp hVpp).mul hv.continuous)
  have haM_cont : Continuous fun z ↦ k ^ 4 * iteratedDeriv 4 a z +
      σ * k ^ 2 * iteratedDeriv 2 a z + Vpp z * a z :=
    ((continuous_const.mul (ha.continuous_iteratedDeriv 4 le_rfl)).add
      (continuous_const.mul (ha.continuous_iteratedDeriv 2 (by norm_num)))).add
      (hVpp.mul ha.continuous)
  have hsplit : ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (hfper : Function.Periodic f (2 * Real.pi)),
      periodicInnerProd a (fun z ↦ k ^ 4 * iteratedDeriv 4 f z +
        σ * k ^ 2 * iteratedDeriv 2 f z + Vpp z * f z) =
      periodicInnerProd (fun z ↦ k ^ 4 * iteratedDeriv 4 a z +
        σ * k ^ 2 * iteratedDeriv 2 a z + Vpp z * a z) f := fun f hf hfper ↦ by
    have hi : ∀ {g₁ g₂ : ℝ → ℝ}, Continuous g₁ → Continuous g₂ →
        IntervalIntegrable (fun z ↦ g₁ z * g₂ z) volume 0 (2 * Real.pi) := fun h1 h2 ↦
      (h1.mul h2).intervalIntegrable _ _
    have ha4c := hi ha.continuous (hf.continuous_iteratedDeriv 4 le_rfl)
    have ha2c := hi ha.continuous (hf.continuous_iteratedDeriv 2 (by norm_num))
    have hfa4c := hi (ha.continuous_iteratedDeriv 4 le_rfl) hf.continuous
    have hfa2c := hi (ha.continuous_iteratedDeriv 2 (by norm_num)) hf.continuous
    rw [periodicInnerProd_apply, periodicInnerProd_apply,
      show (fun z ↦ a z * (k ^ 4 * iteratedDeriv 4 f z + σ * k ^ 2 * iteratedDeriv 2 f z +
          Vpp z * f z)) = fun z ↦ k ^ 4 * (a z * iteratedDeriv 4 f z) +
          σ * k ^ 2 * (a z * iteratedDeriv 2 f z) + a z * (Vpp z * f z)
        from funext fun _ ↦ by ring,
      show (fun z ↦ (k ^ 4 * iteratedDeriv 4 a z + σ * k ^ 2 * iteratedDeriv 2 a z +
          Vpp z * a z) * f z) = fun z ↦ k ^ 4 * (iteratedDeriv 4 a z * f z) +
          σ * k ^ 2 * (iteratedDeriv 2 a z * f z) + Vpp z * a z * f z from funext fun _ ↦ by ring,
      intervalIntegral.integral_add ((ha4c.const_mul _).add (ha2c.const_mul _))
        (hi ha.continuous (g₂ := fun z ↦ Vpp z * f z) (hVpp.mul hf.continuous)),
      intervalIntegral.integral_add (ha4c.const_mul _) (ha2c.const_mul _),
      intervalIntegral.integral_add ((hfa4c.const_mul _).add (hfa2c.const_mul _))
        (hi (g₁ := fun z ↦ Vpp z * a z) (hVpp.mul ha.continuous) hf.continuous),
      intervalIntegral.integral_add (hfa4c.const_mul _) (hfa2c.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral_mul_iteratedDeriv4_periodic haper hfper ha hf,
      intervalIntegral_mul_iteratedDeriv2_periodic haper hfper
        (ha.of_le (by norm_num)) (hf.of_le (by norm_num)),
      show ∫ z in (0 : ℝ)..(2 * Real.pi), a z * (Vpp z * f z) =
          ∫ z in (0 : ℝ)..(2 * Real.pi), Vpp z * a z * f z from
        intervalIntegral.integral_congr fun z _ ↦ by ring]
  have hML : ∀ (L : ℂ →L[ℝ] ℝ) (z : ℝ), L (blochPencilCoeff σ k Vpp 0 v z) =
      k ^ 4 * iteratedDeriv 4 (fun w ↦ L (v w)) z +
      σ * k ^ 2 * iteratedDeriv 2 (fun w ↦ L (v w)) z + Vpp z * L (v z) := fun L z ↦ by
    rw [blochPencilCoeff_zero_apply, ← Complex.ofReal_pow k 4, ← Complex.ofReal_pow k 2,
      ← Complex.ofReal_mul σ (k ^ 2), ← Complex.real_smul, ← Complex.real_smul,
      ← Complex.real_smul]
    simp only [map_add, map_smul, smul_eq_mul, clm_iteratedDeriv L 4 (hv.contDiffAt (x := z)),
      clm_iteratedDeriv L 2 ((hv.of_le (by norm_num)).contDiffAt (x := z))]
  rw [blochInnerProdReal_re_add_im ha.continuous hMv_cont,
    blochInnerProdReal_re_add_im haM_cont hv.continuous,
    show (fun z ↦ (blochPencilCoeff σ k Vpp 0 v z).re) = fun z ↦
        k ^ 4 * iteratedDeriv 4 (fun w ↦ (v w).re) z +
        σ * k ^ 2 * iteratedDeriv 2 (fun w ↦ (v w).re) z + Vpp z * (v z).re from
      funext (hML Complex.reCLM),
    show (fun z ↦ (blochPencilCoeff σ k Vpp 0 v z).im) = fun z ↦
        k ^ 4 * iteratedDeriv 4 (fun w ↦ (v w).im) z +
        σ * k ^ 2 * iteratedDeriv 2 (fun w ↦ (v w).im) z + Vpp z * (v z).im from
      funext (hML Complex.imCLM),
    hsplit (fun z ↦ (v z).re) (Complex.reCLM.contDiff.comp hv)
      (fun z ↦ congrArg Complex.re (hvper z)),
    hsplit (fun z ↦ (v z).im) (Complex.imCLM.contDiff.comp hv)
      (fun z ↦ congrArg Complex.im (hvper z))]

/-- Solvability obstruction vanishing: if `M_0(a) = 0` for `C^4` `2π`-periodic `a`, then
`blochInnerProdReal a (blochPencilCoeff σ k Vpp 0 v) = 0`. -/
theorem blochInnerProdReal_pencilZero_eq_zero {σ k : ℝ} {Vpp a : ℝ → ℝ} {v : ℝ → ℂ}
    (hVpp : Continuous Vpp) (ha : ContDiff ℝ 4 a) (haper : Function.Periodic a (2 * Real.pi))
    (ha0 : ∀ z, k ^ 4 * iteratedDeriv 4 a z + σ * k ^ 2 * iteratedDeriv 2 a z +
      Vpp z * a z = 0)
    (hv : ContDiff ℝ 4 v) (hvper : Function.Periodic v (2 * Real.pi)) :
    blochInnerProdReal a (blochPencilCoeff σ k Vpp 0 v) = 0 := by
  rw [blochInnerProdReal_pencilZero_symm hVpp ha haper hv hvper]
  simp_rw [ha0]; simp

/-- `SmoothPeriodic` specialization of `blochInnerProdReal_pencilZero_eq_zero`. -/
theorem blochInnerProdReal_floquetZero_eq_zero {σ k : ℝ} {Vpp ξ₁ : SmoothPeriodic} {v : ℝ → ℂ}
    (hξ₁ : floquetPencilCoeff σ k Vpp 0 ξ₁ = 0)
    (hv : ContDiff ℝ 4 v) (hvper : Function.Periodic v (2 * Real.pi)) :
    blochInnerProdReal ξ₁.1 (blochPencilCoeff σ k Vpp.1 0 v) = 0 := by
  refine blochInnerProdReal_pencilZero_eq_zero (smoothPeriodic_contDiff_nat Vpp 0).continuous
    (smoothPeriodic_contDiff_nat ξ₁ 4) (smoothPeriodic_periodic ξ₁) (fun z ↦ ?_) hv hvper
  have h := congrFun (congrArg Subtype.val hξ₁) z
  rwa [floquetPencilCoeff_zero_apply] at h

end BlochInnerProduct

end Papers.arxiv_2602_05680
