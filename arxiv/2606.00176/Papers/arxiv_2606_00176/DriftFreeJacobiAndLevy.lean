module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swagat S. Mishra, Edmund J. Copeland, Anne
   M. Green, "Eigenvalue formulation of Stochastic Inflation and application to large
   perturbation generating inflationary features", arXiv:2606.00176 (v3),
   https://arxiv.org/abs/2606.00176. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00176.DriftFreeDiffusion
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.CosineTheta
public import PaperLib.NumberTheory.ModularForms.RogersRamanujan.ClassInvariants

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum

/-!
# Jacobi Theta Representation, Levy Limit, and Intermediate Power-Law Regime

Formalizes Section 4.2 of `arXiv:2606.00176v3` (`SI_EigenTech_arXiv3.tex`):

1. **Elliptic Jacobi theta representation** (`eq:PDF_free_diff_elliptic`): DLMF $\vartheta_2$
   bridge from `Real.jacobiTheta2` to `Real.jacobiTheta₂Cos`, termwise $z$-derivative, and
   closed-form PDF.
2. **Exact Poisson image series and small-$\mathcal{N}/\varepsilon$ Levy limit**
   (`eq:PDF_free_diff_elliptic_smallN`): Poisson image expansion, Levy distribution
   `driftFreeLevyApprox`, interior ratio convergence to $1$, and reflecting-boundary factor $2$.
3. **Initial $-\delta_D'(f)$ distributional limit** (`eq:Free_der_delta_PDF`): representation as
   the spatial derivative of the Gaussian kernel and weak convergence on $C^1$ test functions.
4. **Intermediate $\mathcal{N}^{-3/2}$ power-law regime** (`eq:PDF_free_diff_elliptic_smallf`):
   asymptotic dominance of `driftFreeIntermediatePowerLaw` when $\mathcal{N}/\varepsilon \to 0^+$
   and $f^2 / \mathcal{N} \to 0$.
-/

namespace Papers.arxiv_2606_00176

open MeasureTheory Set Filter

public section

/-! ### 1. Jacobi Theta Function $\vartheta_2$ and Closed-Form Drift-Free PDF -/

section JacobiTheta2Representation

private def natEvenOddEquiv : Bool × ℕ ≃ ℕ where
  toFun p := if p.1 then 2 * p.2 else 2 * p.2 + 1
  invFun m := (m % 2 = 0, m / 2)
  left_inv := by rintro ⟨b, k⟩; cases b <;> simp; omega
  right_inv m := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · simp [h]; omega
    · simp [h]; omega

private lemma tsum_nat_even_add_odd {f : ℕ → ℝ} (hf : Summable f) :
    ∑' m : ℕ, f m = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) := by
  have hprod : Summable (fun p : Bool × ℕ ↦ f (natEvenOddEquiv p)) :=
    hf.comp_injective natEvenOddEquiv.injective
  rw [← natEvenOddEquiv.tsum_eq f, hprod.tsum_prod, tsum_fintype, Fintype.sum_bool]
  simp only [natEvenOddEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, add_comm]

private def intEvenOddEquiv : Bool × ℤ ≃ ℤ where
  toFun p := if p.1 then 2 * p.2 else 2 * p.2 + 1
  invFun j := (j % 2 = 0, j / 2)
  left_inv := by rintro ⟨b, k⟩; cases b <;> simp; omega
  right_inv j := by
    rcases Int.emod_two_eq_zero_or_one j with h | h
    · simp [h]; omega
    · simp [h]; omega

private lemma tsum_int_even_add_odd {f : ℤ → ℝ} (hf : Summable f) :
    ∑' j : ℤ, f j = (∑' k : ℤ, f (2 * k)) + ∑' k : ℤ, f (2 * k + 1) := by
  have hprod : Summable (fun p : Bool × ℤ ↦ f (intEvenOddEquiv p)) :=
    hf.comp_injective intEvenOddEquiv.injective
  rw [← intEvenOddEquiv.tsum_eq f, hprod.tsum_prod, tsum_fintype, Fintype.sum_bool]
  simp only [intEvenOddEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, add_comm]

private lemma summable_exp_cos_nat {X : ℝ} (hX : 0 < X) (z : ℝ) :
    Summable fun m : ℕ ↦
      Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * X / 4) * Real.cos (((m + 1 : ℕ) : ℝ) * z) := by
  refine (Real.summable_exp_neg_pi_mul_sq_nat (by positivity : 0 < X / 4)).of_norm_bounded
    fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans_eq
    (by congr 1; ring)

private lemma summable_mul_exp_sin_nat {X : ℝ} (hX : 0 < X) (z : ℝ) :
    Summable fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * X / 4) *
        Real.sin (((m + 1 : ℕ) : ℝ) * z) := by
  refine (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 1
    (by positivity : 0 < X / 4)).of_norm_bounded fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m + 1 : ℕ)),
    abs_of_pos (Real.exp_pos _), pow_one]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans_eq
    (by congr 2; ring)

/-- Bridge between DLMF $\vartheta_2(z, e^{-\pi X})$ and `Real.jacobiTheta₂Cos`. -/
theorem jacobiTheta2_eq_jacobiTheta₂Cos {X : ℝ} (hX : 0 < X) (z : ℝ) :
    Real.jacobiTheta2 z (Real.exp (-Real.pi * X)) =
      Real.jacobiTheta₂Cos (X / 4) (z / (2 * Real.pi)) -
        Real.jacobiTheta₂Cos X (z / Real.pi) := by
  let a : ℕ → ℝ := fun k ↦
    Real.exp (-Real.pi * (k : ℝ) ^ 2 * X / 4) * Real.cos ((k : ℝ) * z)
  have ha : Summable (fun m : ℕ ↦ a (m + 1)) := summable_exp_cos_nat hX z
  have h1 : Real.jacobiTheta₂Cos (X / 4) (z / (2 * Real.pi)) = 1 + 2 * ∑' m : ℕ, a (m + 1) := by
    rw [Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum (by positivity : 0 < X / 4)]
    congr 2; refine tsum_congr fun m ↦ ?_; dsimp [a]
    rw [show -Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * (X / 4) =
        -Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * X / 4 by ring,
      show 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (z / (2 * Real.pi)) =
        ((m + 1 : ℕ) : ℝ) * z by field_simp [Real.pi_ne_zero]]
  have h2 : Real.jacobiTheta₂Cos X (z / Real.pi) = 1 + 2 * ∑' k : ℕ, a (2 * k + 2) := by
    rw [Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum hX]
    congr 2; refine tsum_congr fun k ↦ ?_; dsimp [a]; push_cast
    rw [show -Real.pi * ((k : ℝ) + 1) ^ 2 * X =
        -Real.pi * (2 * (k : ℝ) + 2) ^ 2 * X / 4 by ring,
      show 2 * Real.pi * ((k : ℝ) + 1) * (z / Real.pi) =
        (2 * (k : ℝ) + 2) * z by field_simp [Real.pi_ne_zero]]
  have hj2 : Real.jacobiTheta2 z (Real.exp (-Real.pi * X)) = 2 * ∑' n : ℕ, a (2 * n + 1) := by
    rw [Real.jacobiTheta2_def, mul_assoc, ← tsum_mul_left]
    congr 1; refine tsum_congr fun n ↦ ?_; dsimp [a]
    rw [← mul_assoc, ← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · push_cast; rfl
  rw [hj2, h1, h2, tsum_nat_even_add_odd ha]
  rw [show (fun k : ℕ ↦ a (2 * k + 1 + 1)) = (fun k : ℕ ↦ a (2 * k + 2)) by rfl]
  ring

/-- Termwise $z$-derivative of `fun x ↦ Real.jacobiTheta2 x (Real.exp (-Real.pi * X))` for
$X > 0$. -/
theorem hasDerivAt_jacobiTheta2_left {X : ℝ} (hX : 0 < X) (z : ℝ) :
    HasDerivAt (fun x ↦ Real.jacobiTheta2 x (Real.exp (-Real.pi * X)))
      (-2 * ∑' n : ℕ, (2 * n + 1 : ℝ) *
        Real.exp (-Real.pi * (2 * n + 1 : ℝ) ^ 2 * X / 4) *
          Real.sin ((2 * n + 1 : ℝ) * z)) z := by
  let b : ℕ → ℝ := fun k ↦
    (k : ℝ) * Real.exp (-Real.pi * (k : ℝ) ^ 2 * X / 4) * Real.sin ((k : ℝ) * z)
  have hb : Summable (fun m : ℕ ↦ b (m + 1)) := summable_mul_exp_sin_nat hX z
  have hd1 : HasDerivAt (fun x ↦ Real.jacobiTheta₂Cos (X / 4) (x / (2 * Real.pi)))
      (-2 * ∑' m : ℕ, b (m + 1)) z := by
    have hcomp := (Real.hasDerivAt_jacobiTheta₂Cos_right (by positivity : 0 < X / 4)
      (z / (2 * Real.pi))).comp z ((hasDerivAt_id z).div_const (2 * Real.pi))
    refine hcomp.congr_deriv ?_
    rw [show (-4 * Real.pi) * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * (X / 4)) *
        Real.sin (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (z / (2 * Real.pi))) =
      (-4 * Real.pi) * ∑' m : ℕ, b (m + 1) by
        congr 1; refine tsum_congr fun m ↦ ?_; dsimp [b]
        rw [show -Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * (X / 4) =
            -Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * X / 4 by ring,
          show 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (z / (2 * Real.pi)) =
            ((m + 1 : ℕ) : ℝ) * z by field_simp [Real.pi_ne_zero]]]
    field_simp [Real.pi_ne_zero]; ring
  have hd2 : HasDerivAt (fun x ↦ Real.jacobiTheta₂Cos X (x / Real.pi))
      (-2 * ∑' k : ℕ, b (2 * k + 2)) z := by
    have hcomp := (Real.hasDerivAt_jacobiTheta₂Cos_right hX (z / Real.pi)).comp z
      ((hasDerivAt_id z).div_const Real.pi)
    refine hcomp.congr_deriv ?_
    rw [show (-4 * Real.pi) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (z / Real.pi)) =
      (-2 * Real.pi) * ∑' k : ℕ, b (2 * k + 2) by
        rw [← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_; dsimp [b]; push_cast
        rw [show -Real.pi * ((k : ℝ) + 1) ^ 2 * X =
            -Real.pi * (2 * (k : ℝ) + 2) ^ 2 * X / 4 by ring,
          show 2 * Real.pi * ((k : ℝ) + 1) * (z / Real.pi) =
            (2 * (k : ℝ) + 2) * z by field_simp [Real.pi_ne_zero]]
        ring]
    field_simp [Real.pi_ne_zero]
  refine ((hd1.sub hd2).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ jacobiTheta2_eq_jacobiTheta₂Cos hX x)).congr_deriv ?_
  rw [tsum_nat_even_add_odd hb]
  rw [show (fun k : ℕ ↦ b (2 * k + 1 + 1)) = (fun k : ℕ ↦ b (2 * k + 2)) by rfl]
  have hodd : (∑' n : ℕ, (2 * n + 1 : ℝ) *
      Real.exp (-Real.pi * (2 * n + 1 : ℝ) ^ 2 * X / 4) * Real.sin ((2 * n + 1 : ℝ) * z)) =
      ∑' n : ℕ, b (2 * n + 1) := by
    refine tsum_congr fun n ↦ ?_; dsimp [b]; push_cast; rfl
  rw [hodd]; ring

/-- Explicit series formula for the $z$-derivative of `Real.jacobiTheta2`. -/
theorem deriv_jacobiTheta2_left {X : ℝ} (hX : 0 < X) (z : ℝ) :
    deriv (fun x ↦ Real.jacobiTheta2 x (Real.exp (-Real.pi * X))) z =
      -2 * ∑' n : ℕ, (2 * n + 1 : ℝ) *
        Real.exp (-Real.pi * (2 * n + 1 : ℝ) ^ 2 * X / 4) *
          Real.sin ((2 * n + 1 : ℝ) * z) :=
  (hasDerivAt_jacobiTheta2_left hX z).deriv

/-- Elliptic Jacobi theta representation of the drift-free PDF (`eq:PDF_free_diff_elliptic`). -/
theorem driftFreePDF_eq_jacobiTheta2_deriv {eps N : ℝ} (heps : 0 < eps) (hN : 0 < N)
    (f : ℝ) :
    driftFreePDF eps N f = -(Real.pi / (4 * eps)) *
      deriv (fun x ↦ Real.jacobiTheta2 x (Real.exp (-(Real.pi ^ 2 / 2) * (N / eps))))
        ((Real.pi / 2) * f) := by
  let X : ℝ := (Real.pi / 2) * (N / eps)
  have hX : 0 < X := by positivity
  have harg : -(Real.pi ^ 2 / 2) * (N / eps) = -Real.pi * X := by dsimp [X]; ring
  rw [harg, deriv_jacobiTheta2_left hX ((Real.pi / 2) * f), driftFreePDF_apply,
    show -(Real.pi / (4 * eps)) * (-2 * ∑' n : ℕ, (2 * n + 1 : ℝ) *
      Real.exp (-Real.pi * (2 * n + 1 : ℝ) ^ 2 * X / 4) *
      Real.sin ((2 * n + 1 : ℝ) * ((Real.pi / 2) * f))) =
      (1 / eps) * (Real.pi / 2) * ∑' n : ℕ, (2 * n + 1 : ℝ) *
      Real.exp (-Real.pi * (2 * n + 1 : ℝ) ^ 2 * X / 4) *
      Real.sin ((2 * n + 1 : ℝ) * ((Real.pi / 2) * f)) by ring]
  congr 1; refine tsum_congr fun n ↦ ?_
  rw [driftFreeLambda_apply, mul_right_comm ((2 * n + 1 : ℝ))]
  have hsin : (2 * n + 1 : ℝ) * ((Real.pi / 2) * f) = (2 * n + 1 : ℝ) * (Real.pi / 2) * f := by
    ring1
  have hexp : -Real.pi * (2 * n + 1 : ℝ) ^ 2 * X / 4 =
      -(((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) / eps) * N := by
    dsimp [X]; ring1
  rw [hsin, hexp]

end JacobiTheta2Representation

/-! ### 2. Exact Poisson Image Series and Small-$\mathcal{N}/\varepsilon$ Levy Limit -/

section PoissonImageAndLevyLimit

private lemma summable_sub_two_mul_exp {c : ℝ} (hc : 0 < c) (f : ℝ) :
    Summable fun j : ℤ ↦ |f - 2 * (j : ℝ)| * Real.exp (-c * (f - 2 * (j : ℝ)) ^ 2) := by
  have hs0 := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (f / 2)
    (by positivity : 0 < 1 / (4 * c))
  have hs1 := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 1 (f / 2)
    (by positivity : 0 < 1 / (4 * c))
  refine ((hs1.mul_left 2).add (hs0.mul_left |f|)).of_nonneg_of_le (fun _ ↦ by positivity)
    fun j ↦ ?_
  have hexp : Real.exp (-c * (f - 2 * (j : ℝ)) ^ 2) =
      Real.exp (-((j : ℝ) - f / 2) ^ 2 / (1 / (4 * c))) := by
    congr 1; field_simp [hc.ne']; ring
  have hlin : |f - 2 * (j : ℝ)| ≤ 2 * |(j : ℝ)| + |f| :=
    (abs_sub f (2 * (j : ℝ))).trans_eq
      (by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), add_comm])
  rw [hexp]
  simpa only [pow_zero, pow_one, one_mul] using
    (mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le).trans_eq (by ring)

private lemma rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]

private noncomputable def imageTerm (eps N f : ℝ) (j : ℤ) : ℝ :=
  (-1 : ℝ) ^ j * (f - 2 * (j : ℝ)) * Real.exp (-eps * (f - 2 * (j : ℝ)) ^ 2 / (2 * N))

private lemma summable_imageTerm {eps N : ℝ} (heps : 0 < eps) (hN : 0 < N) (f : ℝ) :
    Summable (imageTerm eps N f) :=
  (summable_sub_two_mul_exp (by positivity : 0 < eps / (2 * N)) f).of_norm_bounded fun j ↦ by
    rw [Real.norm_eq_abs, imageTerm, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
      one_mul, abs_of_pos (Real.exp_pos _)]
    exact le_of_eq (by congr 2; ring)

/-- Exact Poisson image-sum representation of the drift-free PDF. -/
theorem driftFreePDF_eq_image_series {eps N : ℝ} (heps : 0 < eps) (hN : 0 < N) (f : ℝ) :
    driftFreePDF eps N f =
      (Real.sqrt eps / (Real.sqrt (2 * Real.pi) * N ^ (3 / 2 : ℝ))) *
        ∑' j : ℤ, (-1 : ℝ) ^ j * (f - 2 * (j : ℝ)) *
          Real.exp (-eps * (f - 2 * (j : ℝ)) ^ 2 / (2 * N)) := by
  let X : ℝ := (Real.pi / 2) * (N / eps)
  have hX : 0 < X := by positivity
  have hX4 : 0 < X / 4 := by positivity
  let g : ℤ → ℝ := fun j ↦
    (f - 2 * (j : ℝ)) * Real.exp (-eps * (f - 2 * (j : ℝ)) ^ 2 / (2 * N))
  have hg_sum : Summable g :=
    (summable_sub_two_mul_exp (by positivity : 0 < eps / (2 * N)) f).of_norm_bounded fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact le_of_eq (by congr 2; ring)
  have hd1 : HasDerivAt (fun x ↦ Real.jacobiTheta₂Cos (X / 4) (x / (2 * Real.pi)))
      (-2 * X ^ (-(3 / 2 : ℝ)) * ∑' k : ℤ, g (2 * k)) ((Real.pi / 2) * f) := by
    have hcomp := (Real.hasDerivAt_jacobiTheta₂Cos_right_poisson hX4
      (((Real.pi / 2) * f) / (2 * Real.pi))).comp ((Real.pi / 2) * f)
        ((hasDerivAt_id _).div_const (2 * Real.pi))
    refine hcomp.congr_deriv ?_
    have hrpow : (X / 4) ^ (-(3 / 2 : ℝ)) = 8 * X ^ (-(3 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hX.le (by norm_num),
        show (4 : ℝ)⁻¹ ^ (-(3 / 2 : ℝ)) = 8 by
          rw [show (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num)]; norm_num]
      ring
    rw [hrpow, show ∑' n : ℤ, (((Real.pi / 2 * f) / (2 * Real.pi) - (n : ℝ)) *
        Real.exp (-Real.pi * ((Real.pi / 2 * f) / (2 * Real.pi) - (n : ℝ)) ^ 2 / (X / 4))) =
      (1 / 4) * ∑' k : ℤ, g (2 * k) by
        rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_; dsimp [g]; push_cast
        rw [show (Real.pi / 2 * f) / (2 * Real.pi) - (k : ℝ) = (f - 2 * (2 * (k : ℝ))) / 4 by
            field_simp [Real.pi_ne_zero]; ring,
          show -Real.pi * ((f - 2 * (2 * (k : ℝ))) / 4) ^ 2 / (X / 4) =
            -eps * (f - 2 * (2 * (k : ℝ))) ^ 2 / (2 * N) by
            dsimp [X]; field_simp [Real.pi_ne_zero, heps.ne', hN.ne']; ring]
        ring]
    field_simp [Real.pi_ne_zero]; ring
  have hd2 : HasDerivAt (fun x ↦ Real.jacobiTheta₂Cos X (x / Real.pi))
      (-X ^ (-(3 / 2 : ℝ)) * ∑' j : ℤ, g j) ((Real.pi / 2) * f) := by
    have hcomp := (Real.hasDerivAt_jacobiTheta₂Cos_right_poisson hX
      (((Real.pi / 2) * f) / Real.pi)).comp ((Real.pi / 2) * f)
        ((hasDerivAt_id _).div_const Real.pi)
    refine hcomp.congr_deriv ?_
    rw [show ∑' j : ℤ, (((Real.pi / 2 * f) / Real.pi - (j : ℝ)) *
        Real.exp (-Real.pi * ((Real.pi / 2 * f) / Real.pi - (j : ℝ)) ^ 2 / X)) =
      (1 / 2) * ∑' j : ℤ, g j by
        rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_; dsimp [g]
        rw [show (Real.pi / 2 * f) / Real.pi - (j : ℝ) = (f - 2 * (j : ℝ)) / 2 by
            field_simp [Real.pi_ne_zero],
          show -Real.pi * ((f - 2 * (j : ℝ)) / 2) ^ 2 / X =
            -eps * (f - 2 * (j : ℝ)) ^ 2 / (2 * N) by
            dsimp [X]; field_simp [Real.pi_ne_zero, heps.ne', hN.ne']]
        ring]
    field_simp [Real.pi_ne_zero]
  have hderiv := ((hd1.sub hd2).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ jacobiTheta2_eq_jacobiTheta₂Cos hX x)).deriv
  rw [show -Real.pi * X = -(Real.pi ^ 2 / 2) * (N / eps) by dsimp [X]; ring] at hderiv
  rw [driftFreePDF_eq_jacobiTheta2_deriv heps hN f, hderiv]
  have hsplit : ∑' j : ℤ, g j - 2 * ∑' k : ℤ, g (2 * k) =
      -∑' j : ℤ, imageTerm eps N f j := by
    rw [tsum_int_even_add_odd hg_sum, tsum_int_even_add_odd (summable_imageTerm heps hN f)]
    have hpe : ∀ k : ℤ, imageTerm eps N f (2 * k) = g (2 * k) := fun k ↦ by
      simp [imageTerm, g, zpow_mul]
    have hpo : ∀ k : ℤ, imageTerm eps N f (2 * k + 1) = -g (2 * k + 1) := fun k ↦ by
      simp [imageTerm, g, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]; ring
    simp_rw [hpe, hpo, tsum_neg]; ring
  have hcomb : -(Real.pi / (4 * eps)) * (-2 * X ^ (-(3 / 2 : ℝ)) * ∑' k : ℤ, g (2 * k) -
      -X ^ (-(3 / 2 : ℝ)) * ∑' j : ℤ, g j) =
      (Real.pi / (4 * eps) * X ^ (-(3 / 2 : ℝ))) * ∑' j : ℤ, imageTerm eps N f j := by
    have hlhs : -2 * X ^ (-(3 / 2 : ℝ)) * ∑' k : ℤ, g (2 * k) -
        -X ^ (-(3 / 2 : ℝ)) * ∑' j : ℤ, g j =
        X ^ (-(3 / 2 : ℝ)) * (∑' j : ℤ, g j - 2 * ∑' k : ℤ, g (2 * k)) := by ring
    rw [hlhs, hsplit]; ring
  have hpref : Real.pi / (4 * eps) * X ^ (-(3 / 2 : ℝ)) =
      Real.sqrt eps / (Real.sqrt (2 * Real.pi) * N ^ (3 / 2 : ℝ)) := by
    have hX_rpow : X ^ (-(3 / 2 : ℝ)) =
        (2 : ℝ) ^ (3 / 2 : ℝ) * eps ^ (3 / 2 : ℝ) /
          (Real.pi ^ (3 / 2 : ℝ) * N ^ (3 / 2 : ℝ)) := by
      rw [Real.rpow_neg hX.le, inv_eq_one_div]; dsimp [X]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (by positivity)]
      field_simp
    rw [hX_rpow, rpow_three_halves two_pos, rpow_three_halves Real.pi_pos,
      rpow_three_halves heps, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
    field_simp [heps.ne', Real.pi_ne_zero, hN.ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr two_pos).ne']
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [hcomb, hpref]; rfl

/-- Small-$\mathcal{N}/\varepsilon$ Levy approximation (`eq:PDF_free_diff_elliptic_smallN`). -/
noncomputable def driftFreeLevyApprox (eps N f : ℝ) : ℝ :=
  (Real.sqrt eps * f / Real.sqrt (2 * Real.pi)) * (1 / N ^ (3 / 2 : ℝ)) *
    Real.exp (-eps * f ^ 2 / (2 * N))

/-- Definitional unfolding of `driftFreeLevyApprox`. -/
lemma driftFreeLevyApprox_def :
    driftFreeLevyApprox = fun eps N f ↦
      (Real.sqrt eps * f / Real.sqrt (2 * Real.pi)) * (1 / N ^ (3 / 2 : ℝ)) *
        Real.exp (-eps * f ^ 2 / (2 * N)) := by
  ext eps N f; rw [driftFreeLevyApprox]

/-- Pointwise evaluation of `driftFreeLevyApprox`. -/
@[simp] lemma driftFreeLevyApprox_apply (eps N f : ℝ) :
    driftFreeLevyApprox eps N f =
      (Real.sqrt eps * f / Real.sqrt (2 * Real.pi)) * (1 / N ^ (3 / 2 : ℝ)) *
        Real.exp (-eps * f ^ 2 / (2 * N)) := by
  rw [driftFreeLevyApprox]

private lemma tendsto_one_div_pow_mul_exp_neg_div_nhdsWithin {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun N : ℝ ↦ (1 / N) ^ k * Real.exp (-a / N))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (Filter.Tendsto.const_mul_atTop ha tendsto_inv_nhdsGT_zero)).div_const (a ^ k)
  rw [zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with N hN
  rw [Set.mem_Ioi] at hN
  simp only [Function.comp_apply, one_div, neg_div, inv_pow]
  field_simp [ha.ne', hN.ne']
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hN.ne')]

private lemma summable_int_abs_mul_exp_neg_sq :
    Summable fun j : ℤ ↦ |(j : ℝ)| * Real.exp (-(j : ℝ) ^ 2) := by
  simpa only [pow_one, sub_zero, div_one] using
    Real.summable_abs_pow_mul_exp_neg_sub_sq_div 1 0 zero_lt_one

private lemma abs_tsum_subtype_compl_le (s : Finset ℤ) {h : ℤ → ℝ} (hh : Summable h) {C : ℝ}
    (hC : 0 ≤ C)
    (hle : ∀ j : ℤ, j ∉ s → |h j| ≤ C * (|(j : ℝ)| * Real.exp (-(j : ℝ) ^ 2))) :
    |∑' j : ↥((s : Set ℤ)ᶜ), h j| ≤ C * ∑' j : ℤ, |(j : ℝ)| * Real.exp (-(j : ℝ) ^ 2) := by
  have hsub : Summable fun j : ↥((s : Set ℤ)ᶜ) ↦ h j := hh.subtype _
  have hdom : Summable fun j : ↥((s : Set ℤ)ᶜ) ↦ C * (|(j : ℝ)| * Real.exp (-(j : ℝ) ^ 2)) :=
    (summable_int_abs_mul_exp_neg_sq.subtype _).mul_left C
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsub.norm).trans ((hsub.norm.tsum_le_tsum (fun j ↦ ?_) hdom).trans
    ?_)
  · rw [Real.norm_eq_abs]
    have hj := j.2; rw [Set.mem_compl_iff, Finset.mem_coe] at hj; exact hle j.1 hj
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (Summable.tsum_subtype_le
      (fun j : ℤ ↦ |(j : ℝ)| * Real.exp (-(j : ℝ) ^ 2)) ((s : Set ℤ)ᶜ)
      (fun _ ↦ by positivity) summable_int_abs_mul_exp_neg_sq) hC

private lemma abs_sub_two_mul_le {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) {j : ℤ} (hj : j ≠ 0) :
    |f - 2 * (j : ℝ)| ≤ 3 * |(j : ℝ)| := by
  have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have hsub : |f - 2 * (j : ℝ)| ≤ |f| + 2 * |(j : ℝ)| :=
    (abs_sub f (2 * (j : ℝ))).trans_eq (by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)])
  rw [abs_of_nonneg hf0] at hsub
  linarith

private lemma abs_imageTerm_mul_exp_le {eps N f a t : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    {j : ℤ} (hj0 : j ≠ 0)
    (ht : -eps * (f - 2 * (j : ℝ)) ^ 2 / (2 * N) + t ≤ -a / N - (j : ℝ) ^ 2) :
    |imageTerm eps N f j * Real.exp t| ≤
      3 * Real.exp (-a / N) * (|(j : ℝ)| * Real.exp (-(j : ℝ) ^ 2)) := by
  rw [imageTerm, abs_mul, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    mul_assoc (|f - 2 * (j : ℝ)|), ← Real.exp_add]
  calc |f - 2 * (j : ℝ)| * Real.exp (-eps * (f - 2 * (j : ℝ)) ^ 2 / (2 * N) + t)
      ≤ (3 * |(j : ℝ)|) * Real.exp (-a / N + -(j : ℝ) ^ 2) :=
        mul_le_mul (abs_sub_two_mul_le hf0 hf1 hj0)
          (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    _ = 3 * Real.exp (-a / N) * (|(j : ℝ)| * Real.exp (-(j : ℝ) ^ 2)) := by
        rw [Real.exp_add]; ring

private lemma imageTerm_compl_tendsto_zero {eps f a K : ℝ} (heps : 0 < eps) (ha : 0 < a)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hK : 0 ≤ K) (s : Finset ℤ)
    (hbound : ∀ N : ℝ, 0 < N → N < a → ∀ j : ℤ, j ∉ s →
      j ≠ 0 ∧ -eps * (f - 2 * (j : ℝ)) ^ 2 / (2 * N) + eps * f ^ 2 / (2 * N) ≤
        -a / N - (j : ℝ) ^ 2) :
    Tendsto (fun N : ℝ ↦ K * Real.exp (eps * f ^ 2 / (2 * N)) *
        ∑' j : ↥((s : Set ℤ)ᶜ), imageTerm eps N f j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let C : ℝ := 3 * K * ∑' j : ℤ, |(j : ℝ)| * Real.exp (-(j : ℝ) ^ 2)
  have hlim : Tendsto (fun N : ℝ ↦ C * ((1 / N) ^ 0 * Real.exp (-a / N)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [mul_zero] using (tendsto_one_div_pow_mul_exp_neg_div_nhdsWithin ha 0).const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ha)] with N hN hNlt
  rw [Set.mem_Ioi] at hN
  have htsum_le := abs_tsum_subtype_compl_le s
    ((summable_imageTerm heps hN f).mul_right (Real.exp (eps * f ^ 2 / (2 * N))))
    (by positivity : 0 ≤ 3 * Real.exp (-a / N)) fun j hj ↦
      abs_imageTerm_mul_exp_le hf0 hf1 (hbound N hN hNlt j hj).1 (hbound N hN hNlt j hj).2
  rw [tsum_mul_right, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm] at htsum_le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hK, abs_of_pos (Real.exp_pos _)]
  calc K * Real.exp (eps * f ^ 2 / (2 * N)) *
        |∑' j : ↥((s : Set ℤ)ᶜ : Set ℤ), imageTerm eps N f j|
      ≤ K * (3 * Real.exp (-a / N) * ∑' j : ℤ, |(j : ℝ)| * Real.exp (-(j : ℝ) ^ 2)) := by
        rw [mul_assoc K]; exact mul_le_mul_of_nonneg_left htsum_le hK
    _ = C * ((1 / N) ^ 0 * Real.exp (-a / N)) := by dsimp [C]; rw [pow_zero, one_mul]; ring

private lemma driftFreePDF_eq_pref_mul_tsum_imageTerm {eps N : ℝ} (heps : 0 < eps) (hN : 0 < N)
    (f : ℝ) :
    driftFreePDF eps N f =
      (Real.sqrt eps / (Real.sqrt (2 * Real.pi) * N ^ (3 / 2 : ℝ))) *
        ∑' j : ℤ, imageTerm eps N f j := by
  rw [driftFreePDF_eq_image_series heps hN f]; rfl

/-- Interior small-$\mathcal{N}/\varepsilon$ Levy ratio limit for $0 < f < 1$. -/
theorem driftFreePDF_tendsto_levyApprox_ratio {eps f : ℝ} (heps : 0 < eps)
    (hf0 : 0 < f) (hf1 : f < 1) :
    Tendsto (fun N : ℝ ↦ driftFreePDF eps N f / driftFreeLevyApprox eps N f)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have htail : Tendsto (fun N : ℝ ↦ (1 / f) * Real.exp (eps * f ^ 2 / (2 * N)) *
      ∑' j : ↥(({0} : Finset ℤ)ᶜ : Set ℤ), imageTerm eps N f j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine imageTerm_compl_tendsto_zero heps (mul_pos heps (sub_pos.mpr hf1)) hf0.le hf1.le
      (one_div_pos.mpr hf0).le {0} fun N hN hNlt j hj ↦ ?_
    have hj0 : j ≠ 0 := by simpa using hj
    refine ⟨hj0, ?_⟩
    have hj_sq1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj0
      rw [← sq_abs]; nlinarith
    have hj_prod : 0 ≤ (j : ℝ) * ((j : ℝ) - 1) := by
      rcases (by omega : j ≤ 0 ∨ 1 ≤ j) with hle | hge
      · have hjr : (j : ℝ) ≤ 0 := by exact_mod_cast hle
        nlinarith
      · have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hge
        nlinarith
    have hdiff : (f - 2 * (j : ℝ)) ^ 2 - f ^ 2 =
        4 * (1 - f) * (j : ℝ) ^ 2 + 4 * f * ((j : ℝ) * ((j : ℝ) - 1)) := by ring
    have hle1 : (eps / (2 * N)) * (4 * (1 - f) * (j : ℝ) ^ 2) ≤
        (eps / (2 * N)) * ((f - 2 * (j : ℝ)) ^ 2 - f ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hf0.le) hj_prod]
    have h1f : 0 < 1 - f := sub_pos.mpr hf1
    have hsq_split : (2 * (1 - f)) + (2 * (1 - f)) * (j : ℝ) ^ 2 ≤
        4 * (1 - f) * (j : ℝ) ^ 2 := by nlinarith
    have hN_ge : (j : ℝ) ^ 2 ≤ (eps * (1 - f) / N) * (j : ℝ) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) ((one_le_div hN).mpr (le_of_lt hNlt))
    have hrew : -eps * (f - 2 * (j : ℝ)) ^ 2 / (2 * N) + eps * f ^ 2 / (2 * N) =
        -(eps / (2 * N) * ((f - 2 * (j : ℝ)) ^ 2 - f ^ 2)) := by ring
    have hcalc : (eps / (2 * N)) * (2 * (1 - f) + 2 * (1 - f) * (j : ℝ) ^ 2) =
        eps * (1 - f) / N + (eps * (1 - f) / N) * (j : ℝ) ^ 2 := by ring
    have hneg : -(eps * (1 - f)) / N - (j : ℝ) ^ 2 =
        -(eps * (1 - f) / N + (j : ℝ) ^ 2) := by ring
    have hsqm := mul_le_mul_of_nonneg_left hsq_split (by positivity : 0 ≤ eps / (2 * N))
    linarith
  rw [show (1 : ℝ) = 1 + 0 by ring]
  refine (htail.const_add 1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with N hN
  rw [Set.mem_Ioi] at hN
  have hratio : driftFreePDF eps N f / driftFreeLevyApprox eps N f =
      (1 / f) * Real.exp (eps * f ^ 2 / (2 * N)) * ∑' j : ℤ, imageTerm eps N f j := by
    rw [driftFreePDF_eq_pref_mul_tsum_imageTerm heps hN f, driftFreeLevyApprox_apply,
      show Real.exp (-eps * f ^ 2 / (2 * N)) = (Real.exp (eps * f ^ 2 / (2 * N)))⁻¹ by
        rw [← Real.exp_neg]; congr 1; ring]
    field_simp [hf0.ne', (Real.sqrt_pos.mpr heps).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
      (Real.rpow_pos_of_pos hN (3 / 2 : ℝ)).ne']
  rw [hratio, ← (summable_imageTerm heps hN f).sum_add_tsum_compl (s := ({0} : Finset ℤ)),
    Finset.sum_singleton, mul_add]
  congr 1; rw [imageTerm]; simp only [zpow_zero, one_mul, Int.cast_zero, mul_zero, sub_zero]
  rw [mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add,
    show eps * f ^ 2 / (2 * N) + -eps * f ^ 2 / (2 * N) = 0 by ring, Real.exp_zero]
  field_simp [hf0.ne']

/-- Reflecting-boundary small-$\mathcal{N}/\varepsilon$ ratio limit at $f = 1$. -/
theorem driftFreePDF_one_tendsto_two_mul_levyApprox_ratio {eps : ℝ} (heps : 0 < eps) :
    Tendsto (fun N : ℝ ↦ driftFreePDF eps N 1 / driftFreeLevyApprox eps N 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
  have htail : Tendsto (fun N : ℝ ↦ 1 * Real.exp (eps * (1 : ℝ) ^ 2 / (2 * N)) *
      ∑' j : ↥(({0, 1} : Finset ℤ)ᶜ : Set ℤ), imageTerm eps N 1 j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine imageTerm_compl_tendsto_zero heps (half_pos heps) zero_le_one le_rfl zero_le_one
      {0, 1} fun N hN hNlt j hj ↦ ?_
    have hj0 : j ≠ 0 := fun h ↦ hj (by simp [h])
    have hj1 : j ≠ 1 := fun h ↦ hj (by simp [h])
    refine ⟨hj0, ?_⟩
    have hj_sq1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj0
      rw [← sq_abs]; nlinarith
    have hj_ge : 0 ≤ (j : ℝ) * ((j : ℝ) - 2) := by
      rcases (by omega : j ≤ -1 ∨ 2 ≤ j) with hle | hge
      · have hjr : (j : ℝ) ≤ -1 := by exact_mod_cast hle
        nlinarith
      · have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hge
        nlinarith
    have hdiff : (1 - 2 * (j : ℝ)) ^ 2 - 1 = 2 * (j : ℝ) ^ 2 + 2 * ((j : ℝ) * ((j : ℝ) - 2)) :=
      by ring
    have hle1 : (eps / (2 * N)) * (2 * (j : ℝ) ^ 2) ≤
        (eps / (2 * N)) * ((1 - 2 * (j : ℝ)) ^ 2 - 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith
    have hsq_split : 1 + (j : ℝ) ^ 2 ≤ 2 * (j : ℝ) ^ 2 := by linarith
    have hN_ge : (j : ℝ) ^ 2 ≤ (eps / (2 * N)) * (j : ℝ) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) ((one_le_div (by positivity : 0 < 2 * N)).mpr
        (by linarith))
    have hrew : -eps * (1 - 2 * (j : ℝ)) ^ 2 / (2 * N) + eps * (1 : ℝ) ^ 2 / (2 * N) =
        -(eps / (2 * N) * ((1 - 2 * (j : ℝ)) ^ 2 - 1)) := by ring
    have hcalc : (eps / (2 * N)) * (1 + (j : ℝ) ^ 2) =
        (eps / 2) / N + (eps / (2 * N)) * (j : ℝ) ^ 2 := by ring
    have hneg : -(eps / 2) / N - (j : ℝ) ^ 2 = -((eps / 2) / N + (j : ℝ) ^ 2) := by ring
    have hsqm := mul_le_mul_of_nonneg_left hsq_split (by positivity : 0 ≤ eps / (2 * N))
    linarith
  rw [show (2 : ℝ) = 2 + 0 by ring]
  refine (htail.const_add 2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with N hN
  rw [Set.mem_Ioi] at hN
  have hratio : driftFreePDF eps N 1 / driftFreeLevyApprox eps N 1 =
      1 * Real.exp (eps * (1 : ℝ) ^ 2 / (2 * N)) * ∑' j : ℤ, imageTerm eps N 1 j := by
    rw [driftFreePDF_eq_pref_mul_tsum_imageTerm heps hN 1, driftFreeLevyApprox_apply,
      show Real.exp (-eps * (1 : ℝ) ^ 2 / (2 * N)) = (Real.exp (eps / (2 * N)))⁻¹ by
        rw [← Real.exp_neg]; congr 1; ring]
    field_simp [(Real.sqrt_pos.mpr heps).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
      (Real.rpow_pos_of_pos hN (3 / 2 : ℝ)).ne']
  rw [hratio, ← (summable_imageTerm heps hN 1).sum_add_tsum_compl (s := ({0, 1} : Finset ℤ)),
    mul_add]
  congr 1; rw [Finset.sum_pair (by decide)]
  simp only [imageTerm, zpow_zero, one_mul, Int.cast_zero, mul_zero, sub_zero, zpow_one,
    Int.cast_one, mul_one]
  rw [show -eps * (1 - 2 : ℝ) ^ 2 / (2 * N) = -eps / (2 * N) by ring,
    show -eps * (1 : ℝ) ^ 2 / (2 * N) = -eps / (2 * N) by ring,
    show eps * (1 : ℝ) ^ 2 / (2 * N) = eps / (2 * N) by ring,
    show Real.exp (eps / (2 * N)) *
      (Real.exp (-eps / (2 * N)) + (-1 : ℝ) * (1 - 2 : ℝ) * Real.exp (-eps / (2 * N))) =
      2 * (Real.exp (eps / (2 * N)) * Real.exp (-eps / (2 * N))) by ring,
    ← Real.exp_add, show eps / (2 * N) + -eps / (2 * N) = 0 by ring, Real.exp_zero, mul_one]

end PoissonImageAndLevyLimit

/-! ### 3. Initial $-\delta_D'(f)$ Distributional Limit (`eq:Free_der_delta_PDF`) -/

section InitialDerivDeltaLimit

/-- The scaled Levy approximation $\varepsilon P_{\mathrm{Levy}}(\mathcal{N}; f)$ equals the
spatial derivative of the negative normalized Gaussian kernel (`eq:Free_der_delta_PDF`). -/
theorem driftFreeLevyApprox_eq_deriv_halfGaussian {eps N : ℝ} (heps : 0 < eps) (hN : 0 < N)
    (f : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ (-1 / Real.sqrt (2 * Real.pi * (N / eps))) *
        Real.exp (-eps * x ^ 2 / (2 * N)))
      (eps * driftFreeLevyApprox eps N f) f := by
  have hsq : HasDerivAt (fun x : ℝ ↦ -eps * x ^ 2 / (2 * N)) (-eps * f / N) f :=
    (((hasDerivAt_pow 2 f).const_mul (-eps)).div_const (2 * N)).congr_deriv (by ring)
  refine ((hsq.exp).const_mul (-1 / Real.sqrt (2 * Real.pi * (N / eps)))).congr_deriv ?_
  rw [driftFreeLevyApprox_apply, rpow_three_halves hN,
    show 2 * Real.pi * (N / eps) = (2 * Real.pi) * N / eps by ring,
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  field_simp [heps.ne', hN.ne', (Real.sqrt_pos.mpr heps).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
    (Real.sqrt_pos.mpr hN).ne']

private noncomputable def gaussKernel (eps N x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * (N / eps))) * Real.exp (-eps * x ^ 2 / (2 * N))

private lemma gaussKernel_nonneg {eps N : ℝ} (x : ℝ) : 0 ≤ gaussKernel eps N x := by
  rw [gaussKernel]; positivity

private lemma continuous_gaussKernel (eps N : ℝ) : Continuous (gaussKernel eps N) := by
  unfold gaussKernel; fun_prop

private lemma integrable_gaussKernel {eps N : ℝ} (heps : 0 < eps) (hN : 0 < N) :
    Integrable (gaussKernel eps N) volume := by
  have hfn : gaussKernel eps N = fun x ↦
      (1 / Real.sqrt (2 * Real.pi * (N / eps))) * Real.exp (-(eps / (2 * N)) * x ^ 2) := by
    ext x; rw [gaussKernel]; congr 2; ring
  rw [hfn]
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < eps / (2 * N))).const_mul _

private lemma integral_gaussKernel {eps N : ℝ} (heps : 0 < eps) (hN : 0 < N) :
    ∫ x : ℝ, gaussKernel eps N x = 1 := by
  have hfn : gaussKernel eps N = fun x ↦
      (1 / Real.sqrt (2 * Real.pi * (N / eps))) * Real.exp (-(eps / (2 * N)) * x ^ 2) := by
    ext x; rw [gaussKernel]; congr 2; ring
  rw [hfn, MeasureTheory.integral_const_mul, integral_gaussian,
    show Real.pi / (eps / (2 * N)) = 2 * Real.pi * (N / eps) by field_simp [heps.ne']]
  exact one_div_mul_cancel (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma inv_sqrt_div_le {eps N : ℝ} (heps : 0 < eps) (hN : 0 < N) (hN1 : N ≤ 1) :
    1 / Real.sqrt (2 * Real.pi * (N / eps)) ≤ Real.sqrt (eps / (2 * Real.pi)) * (1 / N) := by
  have heq : 1 / Real.sqrt (2 * Real.pi * (N / eps)) =
      Real.sqrt (eps / (2 * Real.pi)) * Real.sqrt (1 / N) := by
    rw [one_div, ← Real.sqrt_inv, show (2 * Real.pi * (N / eps))⁻¹ =
        (eps / (2 * Real.pi)) * (1 / N) by field_simp [heps.ne', hN.ne'],
      Real.sqrt_mul (by positivity)]
  have h1 : 1 ≤ 1 / N := (one_le_div hN).mpr hN1
  have hsq : Real.sqrt (1 / N) ≤ 1 / N := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  rw [heq]; gcongr

private lemma tendsto_gaussKernel_point {eps x : ℝ} (heps : 0 < eps) (hx : x ≠ 0) :
    Tendsto (fun N : ℝ ↦ gaussKernel eps N x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have ha : 0 < eps * x ^ 2 / 2 := by positivity
  have hlim := (tendsto_one_div_pow_mul_exp_neg_div_nhdsWithin ha 1).const_mul
    (Real.sqrt (eps / (2 * Real.pi)))
  rw [mul_zero] at hlim
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with N hN hN1
  rw [Set.mem_Ioi] at hN
  rw [Real.norm_eq_abs, abs_of_nonneg (gaussKernel_nonneg x), gaussKernel, pow_one,
    show -eps * x ^ 2 / (2 * N) = -(eps * x ^ 2 / 2) / N by ring]
  calc (1 / Real.sqrt (2 * Real.pi * (N / eps))) * Real.exp (-(eps * x ^ 2 / 2) / N)
      ≤ Real.sqrt (eps / (2 * Real.pi)) * (1 / N) * Real.exp (-(eps * x ^ 2 / 2) / N) :=
        mul_le_mul_of_nonneg_right (inv_sqrt_div_le heps hN hN1.le) (Real.exp_pos _).le
    _ = Real.sqrt (eps / (2 * Real.pi)) * ((1 / N) * Real.exp (-(eps * x ^ 2 / 2) / N)) := by
        ring

private lemma tendsto_setIntegral_compl_gaussKernel {eps δ : ℝ} (heps : 0 < eps) (hδ : 0 < δ) :
    Tendsto (fun N : ℝ ↦ ∫ x in (Set.Ioc (-δ) δ)ᶜ, gaussKernel eps N x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let C : ℝ := Real.sqrt (eps / (2 * Real.pi)) * Real.sqrt Real.pi
  have ha : 0 < eps * δ ^ 2 / 4 := by positivity
  have hlim : Tendsto (fun N : ℝ ↦ C * ((1 / N) ^ 1 * Real.exp (-(eps * δ ^ 2 / 4) / N)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [mul_zero] using (tendsto_one_div_pow_mul_exp_neg_div_nhdsWithin ha 1).const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  have hc : 0 < min 1 (eps / 4) := lt_min one_pos (by positivity)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hc)] with N hN hNlt
  rw [Set.mem_Ioi] at hN
  have hN1 : N ≤ 1 := (le_of_lt hNlt).trans (min_le_left _ _)
  have hNeps : 1 ≤ eps / (4 * N) :=
    (one_le_div (by positivity : 0 < 4 * N)).mpr
      (by linarith [(le_of_lt hNlt).trans (min_le_right _ _)])
  let M : ℝ := Real.sqrt (eps / (2 * Real.pi)) * ((1 / N) ^ 1 * Real.exp (-(eps * δ ^ 2 / 4) / N))
  have hle_on : ∀ x ∈ (Set.Ioc (-δ) δ)ᶜ, gaussKernel eps N x ≤ M * Real.exp (-x ^ 2) := by
    intro x hx
    rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    have hxδ : δ ^ 2 ≤ x ^ 2 := by rcases hx with h | h <;> nlinarith
    have hexp_le : -eps * x ^ 2 / (2 * N) ≤ -(eps * δ ^ 2 / 4) / N + -x ^ 2 := by
      have h1 : (eps * δ ^ 2 / 4) / N ≤ eps * x ^ 2 / (4 * N) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ eps * (4 * N) := by positivity
        nlinarith [hxδ]
      have h2 : x ^ 2 ≤ eps * x ^ 2 / (4 * N) := by
        have := mul_le_mul_of_nonneg_right hNeps (sq_nonneg x)
        linarith [show eps / (4 * N) * x ^ 2 = eps * x ^ 2 / (4 * N) by ring]
      have hneg1 : -(eps * δ ^ 2 / 4) / N + -x ^ 2 = -((eps * δ ^ 2 / 4) / N + x ^ 2) := by ring
      have hneg2 : -eps * x ^ 2 / (2 * N) =
          -(eps * x ^ 2 / (4 * N) + eps * x ^ 2 / (4 * N)) := by ring
      linarith
    have hM_eq : M * Real.exp (-x ^ 2) =
        (Real.sqrt (eps / (2 * Real.pi)) * (1 / N)) *
          (Real.exp (-(eps * δ ^ 2 / 4) / N) * Real.exp (-x ^ 2)) := by
      dsimp [M]; rw [pow_one]; ring
    rw [gaussKernel, hM_eq]
    refine mul_le_mul (inv_sqrt_div_le heps hN hN1) ?_ (Real.exp_pos _).le (by positivity)
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp_le
  have hI_exp : Integrable (fun x : ℝ ↦ M * Real.exp (-x ^ 2)) volume :=
    ((integrable_exp_neg_mul_sq one_pos).congr
      (Eventually.of_forall fun x ↦ by simp only [neg_one_mul])).const_mul M
  have hint_mono := MeasureTheory.setIntegral_mono_on (integrable_gaussKernel heps hN).integrableOn
    hI_exp.integrableOn (measurableSet_Ioc (a := -δ) (b := δ)).compl hle_on
  have hint_full : ∫ x in (Set.Ioc (-δ) δ)ᶜ, M * Real.exp (-x ^ 2) ≤
      ∫ x : ℝ, M * Real.exp (-x ^ 2) :=
    MeasureTheory.setIntegral_le_integral hI_exp (Eventually.of_forall fun _ ↦ by positivity)
  have hgauss_val : ∫ x : ℝ, M * Real.exp (-x ^ 2) =
      C * ((1 / N) ^ 1 * Real.exp (-(eps * δ ^ 2 / 4) / N)) := by
    rw [MeasureTheory.integral_const_mul]
    have hg := integral_gaussian (1 : ℝ)
    simp only [neg_mul, one_mul, div_one] at hg
    rw [hg]; dsimp [C, M]; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.setIntegral_nonneg
    (measurableSet_Ioc (a := -δ) (b := δ)).compl fun x _ ↦ gaussKernel_nonneg x)]
  exact hint_mono.trans (hint_full.trans_eq hgauss_val)

private lemma tendsto_gaussKernel_Ioc_neg_one_one {eps : ℝ} (heps : 0 < eps) :
    Tendsto (fun N : ℝ ↦ ∫ x in (-1 : ℝ)..1, gaussKernel eps N x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have heq : ∀ᶠ N in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      1 - ∫ x in (Set.Ioc (-1 : ℝ) 1)ᶜ, gaussKernel eps N x =
        ∫ x in (-1 : ℝ)..1, gaussKernel eps N x := by
    filter_upwards [self_mem_nhdsWithin] with N hN
    rw [Set.mem_Ioi] at hN
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    linarith [MeasureTheory.integral_add_compl (s := Set.Ioc (-1 : ℝ) 1)
      measurableSet_Ioc (integrable_gaussKernel heps hN), integral_gaussKernel heps hN]
  simpa only [sub_zero] using
    (tendsto_const_nhds.sub (tendsto_setIntegral_compl_gaussKernel heps one_pos)).congr' heq

private lemma tendsto_gaussKernel_Ioc_zero_one {eps : ℝ} (heps : 0 < eps) :
    Tendsto (fun N : ℝ ↦ ∫ x in (0 : ℝ)..1, gaussKernel eps N x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
  have heq : ∀ᶠ N in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, gaussKernel eps N x =
        ∫ x in (0 : ℝ)..1, gaussKernel eps N x := by
    filter_upwards [self_mem_nhdsWithin] with N hN
    have hneg : ∫ x in (-1 : ℝ)..0, gaussKernel eps N x =
        ∫ x in (0 : ℝ)..1, gaussKernel eps N x := by
      have hsub := intervalIntegral.integral_comp_neg (gaussKernel eps N) (a := (-1 : ℝ)) (b := 0)
      simp only [neg_zero, neg_neg] at hsub
      have heven : (fun x ↦ gaussKernel eps N (-x)) = gaussKernel eps N := by
        ext x; simp [gaussKernel]
      rwa [heven] at hsub
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_gaussKernel eps N).intervalIntegrable (μ := volume) (-1) 0)
      ((continuous_gaussKernel eps N).intervalIntegrable (μ := volume) 0 1)
    linarith
  simpa only [mul_one] using
    ((tendsto_gaussKernel_Ioc_neg_one_one heps).const_mul (1 / 2)).congr' heq

private lemma tendsto_gaussKernel_abs_sub {eps : ℝ} (heps : 0 < eps) {g : ℝ → ℝ}
    (hg : Continuous g) :
    Tendsto (fun N : ℝ ↦ ∫ x in Set.Ioc (-1 : ℝ) 1, |g x - g 0| * gaussKernel eps N x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  obtain ⟨δ0, hδ0, hgδ⟩ := Metric.continuousAt_iff.mp hg.continuousAt (η / 2) (half_pos hη)
  let δ : ℝ := min 1 (δ0 / 2)
  have hδ : 0 < δ := lt_min one_pos (half_pos hδ0)
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hg.sub continuous_const).continuousOn : ContinuousOn (fun x ↦ g x - g 0) (Set.Icc (-1) 1))
  let M : ℝ := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hlim0 : Tendsto (fun N : ℝ ↦ M * ∫ x in (Set.Ioc (-δ) δ)ᶜ, gaussKernel eps N x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [mul_zero] using (tendsto_setIntegral_compl_gaussKernel heps hδ).const_mul M
  have hcompl : ∀ᶠ N in nhdsWithin 0 (Set.Ioi 0),
      M * ∫ x in (Set.Ioc (-δ) δ)ᶜ, gaussKernel eps N x < η / 2 :=
    hlim0.eventually (Iio_mem_nhds (half_pos hη))
  filter_upwards [self_mem_nhdsWithin, hcompl] with N hN hNcompl
  rw [Set.mem_Ioi] at hN
  have hle : ∀ x ∈ Set.Ioc (-1 : ℝ) 1, |g x - g 0| * gaussKernel eps N x ≤
      (η / 2) * gaussKernel eps N x +
        M * (Set.Ioc (-δ) δ)ᶜ.indicator (gaussKernel eps N) x := fun x hx ↦ by
    by_cases hxd : x ∈ Set.Ioc (-δ) δ
    · have hdist : dist x 0 < δ0 := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        have h1 : δ ≤ δ0 / 2 := min_le_right _ _
        exact ⟨by linarith [hxd.1], by linarith [hxd.2]⟩
      have hgx : |g x - g 0| ≤ η / 2 := le_of_lt (by simpa [Real.dist_eq] using hgδ hdist)
      have h1 := mul_le_mul_of_nonneg_right hgx (gaussKernel_nonneg (eps := eps) (N := N) x)
      have h2 : 0 ≤ M * (Set.Ioc (-δ) δ)ᶜ.indicator (gaussKernel eps N) x :=
        mul_nonneg hM (Set.indicator_nonneg (fun _ _ ↦ gaussKernel_nonneg _) _)
      linarith
    · have hgx : |g x - g 0| ≤ M := by
        have hx' : x ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
        have hmx : |g x - g 0| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 x hx'
        exact hmx.trans (le_max_left M0 0)
      rw [Set.indicator_of_mem hxd]
      have h1 : 0 ≤ (η / 2) * gaussKernel eps N x :=
        mul_nonneg (half_pos hη).le (gaussKernel_nonneg x)
      have h2 := mul_le_mul_of_nonneg_right hgx (gaussKernel_nonneg (eps := eps) (N := N) x)
      linarith
  have hint_lhs : IntegrableOn (fun x ↦ |g x - g 0| * gaussKernel eps N x) (Set.Ioc (-1) 1) :=
    ((hg.sub continuous_const).abs.mul (continuous_gaussKernel eps N)).integrableOn_Ioc
  have hint1 : IntegrableOn (fun x ↦ (η / 2) * gaussKernel eps N x) (Set.Ioc (-1) 1) :=
    ((integrable_gaussKernel heps hN).const_mul (η / 2)).integrableOn
  have hint2 : IntegrableOn (fun x ↦ M * (Set.Ioc (-δ) δ)ᶜ.indicator (gaussKernel eps N) x)
      (Set.Ioc (-1) 1) :=
    (((integrable_gaussKernel heps hN).indicator measurableSet_Ioc.compl).const_mul M).integrableOn
  have hmono := (MeasureTheory.setIntegral_mono_on hint_lhs (hint1.add hint2)
    measurableSet_Ioc hle).trans_eq (MeasureTheory.integral_add hint1 hint2)
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  have h1 : ∫ x in Set.Ioc (-1 : ℝ) 1, gaussKernel eps N x ≤ 1 :=
    (MeasureTheory.setIntegral_le_integral (integrable_gaussKernel heps hN)
      (Eventually.of_forall fun x ↦ gaussKernel_nonneg x)).trans_eq (integral_gaussKernel heps hN)
  have h2 : ∫ x in Set.Ioc (-1 : ℝ) 1, (Set.Ioc (-δ) δ)ᶜ.indicator (gaussKernel eps N) x ≤
      ∫ x in (Set.Ioc (-δ) δ)ᶜ, gaussKernel eps N x :=
    (MeasureTheory.setIntegral_le_integral
      ((integrable_gaussKernel heps hN).indicator measurableSet_Ioc.compl)
      (Eventually.of_forall fun _ ↦
        Set.indicator_nonneg (fun _ _ ↦ gaussKernel_nonneg _) _)).trans_eq
      (MeasureTheory.integral_indicator measurableSet_Ioc.compl)
  have hnonneg : 0 ≤ ∫ x in Set.Ioc (-1 : ℝ) 1, |g x - g 0| * gaussKernel eps N x :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      mul_nonneg (abs_nonneg _) (gaussKernel_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  nlinarith

private lemma ibp_levyApprox {eps N : ℝ} (heps : 0 < eps) (hN : 0 < N)
    {phi : ℝ → ℝ} (hphi : ContDiff ℝ 1 phi) (a b : ℝ) :
    ∫ f in a..b, phi f * (eps * driftFreeLevyApprox eps N f) =
      (∫ f in a..b, deriv phi f * gaussKernel eps N f) +
        phi a * gaussKernel eps N a - phi b * gaussKernel eps N b := by
  have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt phi (deriv phi x) x := fun x _ ↦
    (hphi.differentiable one_ne_zero x).hasDerivAt
  have hv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t ↦ -gaussKernel eps N t)
      (eps * driftFreeLevyApprox eps N x) x := fun x _ ↦ by
    simpa only [neg_div, neg_mul] using
      (driftFreeLevyApprox_eq_deriv_halfGaussian heps hN x).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by rw [gaussKernel]; ring)
  have hu' : IntervalIntegrable (deriv phi) volume a b :=
    (hphi.continuous_deriv le_rfl).intervalIntegrable a b
  have hv' : IntervalIntegrable (fun x ↦ eps * driftFreeLevyApprox eps N x) volume a b := by
    have hcont : Continuous (fun x ↦ eps * driftFreeLevyApprox eps N x) := by
      simp_rw [driftFreeLevyApprox_apply]; fun_prop
    exact hcont.intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simp_rw [mul_neg, intervalIntegral.integral_neg] at hibp
  linarith

/-- Distributional convergence of $\varepsilon P_{\mathrm{Levy}}(\mathcal{N}; f)$ to
$-\delta_D'(f)$ against $C^1$ test functions (`eq:Free_der_delta_PDF`). -/
theorem driftFreeLevyApprox_distributional_deriv_delta {eps : ℝ} (heps : 0 < eps)
    {phi : ℝ → ℝ} (hphi : ContDiff ℝ 1 phi) :
    Tendsto (fun N : ℝ ↦ ∫ f in (-1 : ℝ)..1, phi f * (eps * driftFreeLevyApprox eps N f))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv phi 0)) := by
  have hmain : Tendsto (fun N : ℝ ↦
      ((∫ f in (-1 : ℝ)..1, deriv phi f * gaussKernel eps N f) - deriv phi 0) +
        phi (-1) * gaussKernel eps N (-1) - phi 1 * gaussKernel eps N 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hdiff : Tendsto (fun N : ℝ ↦
        (∫ f in (-1 : ℝ)..1, deriv phi f * gaussKernel eps N f) - deriv phi 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hsum : Tendsto (fun N : ℝ ↦
          (∫ f in Set.Ioc (-1 : ℝ) 1, |deriv phi f - deriv phi 0| * gaussKernel eps N f) +
            |deriv phi 0| * |(∫ f in (-1 : ℝ)..1, gaussKernel eps N f) - 1|)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hlim := (tendsto_gaussKernel_abs_sub heps (hphi.continuous_deriv le_rfl)).add
          (((tendsto_gaussKernel_Ioc_neg_one_one heps).sub_const 1).norm.const_mul
            |deriv phi 0|)
        simp only [sub_self, norm_zero, mul_zero, add_zero] at hlim
        exact hlim.congr (fun _ ↦ by simp only [Real.norm_eq_abs])
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hsum (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [self_mem_nhdsWithin] with N hN
      rw [Set.mem_Ioi] at hN
      have heq : (∫ f in (-1 : ℝ)..1, deriv phi f * gaussKernel eps N f) - deriv phi 0 =
          (∫ f in Set.Ioc (-1 : ℝ) 1, (deriv phi f - deriv phi 0) * gaussKernel eps N f) +
            deriv phi 0 * ((∫ f in (-1 : ℝ)..1, gaussKernel eps N f) - 1) := by
        have h1 : IntervalIntegrable (fun f ↦ deriv phi f * gaussKernel eps N f) volume (-1) 1 :=
          ((hphi.continuous_deriv le_rfl).mul (continuous_gaussKernel eps N)).intervalIntegrable
            (-1) 1
        have h2 : IntervalIntegrable (fun f ↦ deriv phi 0 * gaussKernel eps N f) volume (-1) 1 :=
          ((continuous_gaussKernel eps N).const_mul (deriv phi 0)).intervalIntegrable (-1) 1
        rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          show (fun f ↦ (deriv phi f - deriv phi 0) * gaussKernel eps N f) =
            fun f ↦ deriv phi f * gaussKernel eps N f - deriv phi 0 * gaussKernel eps N f by
            ext f; ring,
          intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
        ring
      rw [heq, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul]))
      have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (a := (-1 : ℝ)) (b := 1)
        (f := fun f ↦ (deriv phi f - deriv phi 0) * gaussKernel eps N f)
        (by norm_num : (-1 : ℝ) ≤ 1)
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), Real.norm_eq_abs] at hnorm
      refine hnorm.trans ?_
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine MeasureTheory.setIntegral_mono_on
        (((hphi.continuous_deriv le_rfl).sub continuous_const).mul
          (continuous_gaussKernel eps N)).norm.integrableOn_Ioc
        (((hphi.continuous_deriv le_rfl).sub continuous_const).abs.mul
          (continuous_gaussKernel eps N)).integrableOn_Ioc measurableSet_Ioc fun f _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernel_nonneg f)]
    have hb1 := (tendsto_gaussKernel_point heps (by norm_num : (-1 : ℝ) ≠ 0)).const_mul (phi (-1))
    have hb2 := (tendsto_gaussKernel_point heps one_ne_zero).const_mul (phi 1)
    have hlim := (hdiff.add hb1).sub hb2
    simp only [mul_zero, add_zero, sub_zero] at hlim
    exact hlim
  rw [show deriv phi 0 = deriv phi 0 + 0 by ring]
  refine (hmain.const_add (deriv phi 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with N hN
  rw [Set.mem_Ioi] at hN
  rw [ibp_levyApprox heps hN hphi (-1) 1]; ring

private lemma continuous_driftFreePDF {eps N : ℝ} (heps : 0 < eps) (hN : 0 < N) :
    Continuous (driftFreePDF eps N) := by
  let c : ℝ := (Real.pi ^ 2 / 8) * (N / eps)
  have hc : 0 < c := by positivity
  let u : ℕ → ℝ := fun n ↦
    2 * (((n + 1 : ℕ) : ℝ) ^ 1 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (c / Real.pi)))
  have hu : Summable u :=
    (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 1 (by positivity : 0 < c / Real.pi)).mul_left 2
  have htsum : Continuous fun f : ℝ ↦ ∑' n : ℕ, (2 * n + 1 : ℝ) *
      Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) * Real.exp (-driftFreeLambda eps n * N) := by
    refine continuous_tsum (fun n ↦ by fun_prop) hu fun n f ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * n + 1),
      abs_of_pos (Real.exp_pos _), driftFreeLambda_apply]
    have hn1 : (2 * n + 1 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * n + 1 : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast; nlinarith
    have hexp : Real.exp (-((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8 / eps) * N) ≤
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (c / Real.pi)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [show -((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8 / eps) * N = -c * (2 * n + 1 : ℝ) ^ 2 by
          dsimp [c]; ring,
        show -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (c / Real.pi) = -c * ((n + 1 : ℕ) : ℝ) ^ 2 by
          field_simp [Real.pi_ne_zero]]
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left
      (Real.abs_sin_le_one ((2 * (n : ℝ) + 1) * (Real.pi / 2) * f))
      (by positivity : (0 : ℝ) ≤ 2 * n + 1)
    rw [mul_one] at h1
    refine (mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)).trans ?_
    dsimp [u]; rw [pow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn1 (Real.exp_pos _).le
  rw [show driftFreePDF eps N = fun f ↦ (1 / eps) * (Real.pi / 2) * ∑' n : ℕ,
      (2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) *
        Real.exp (-driftFreeLambda eps n * N) by ext f; exact driftFreePDF_apply eps N f]
  exact htsum.const_mul _

/-- Half-domain $-\delta_D'(f)$ limit of `driftFreePDF` on $[0, 1]$ (`eq:Free_der_delta_PDF`). -/
theorem driftFreePDF_tendsto_half_deriv_delta_Icc {eps : ℝ} (heps : 0 < eps)
    {phi : ℝ → ℝ} (hphi : ContDiff ℝ 1 phi) (hphi0 : phi 0 = 0) :
    Tendsto (fun N : ℝ ↦ ∫ f in (0 : ℝ)..1, phi f * driftFreePDF eps N f)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / (2 * eps)) * deriv phi 0)) := by
  have hlevy_eps : Tendsto (fun N : ℝ ↦
      ∫ f in (0 : ℝ)..1, phi f * (eps * driftFreeLevyApprox eps N f))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 2) * deriv phi 0)) := by
    have hmain : Tendsto (fun N : ℝ ↦
        ((∫ f in (0 : ℝ)..1, deriv phi f * gaussKernel eps N f) - (1 / 2) * deriv phi 0) -
          phi 1 * gaussKernel eps N 1)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hdiff : Tendsto (fun N : ℝ ↦
          (∫ f in (0 : ℝ)..1, deriv phi f * gaussKernel eps N f) - (1 / 2) * deriv phi 0)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hsum : Tendsto (fun N : ℝ ↦
            (∫ f in Set.Ioc (-1 : ℝ) 1, |deriv phi f - deriv phi 0| * gaussKernel eps N f) +
              |deriv phi 0| * |(∫ f in (0 : ℝ)..1, gaussKernel eps N f) - 1 / 2|)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hlim := (tendsto_gaussKernel_abs_sub heps (hphi.continuous_deriv le_rfl)).add
            (((tendsto_gaussKernel_Ioc_zero_one heps).sub_const (1 / 2)).norm.const_mul
              |deriv phi 0|)
          simp only [sub_self, norm_zero, mul_zero, add_zero] at hlim
          exact hlim.congr (fun _ ↦ by simp only [Real.norm_eq_abs])
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
          tendsto_const_nhds hsum (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
        filter_upwards [self_mem_nhdsWithin] with N hN
        rw [Set.mem_Ioi] at hN
        have heq : (∫ f in (0 : ℝ)..1, deriv phi f * gaussKernel eps N f) - (1 / 2) * deriv phi 0 =
            (∫ f in Set.Ioc (0 : ℝ) 1, (deriv phi f - deriv phi 0) * gaussKernel eps N f) +
              deriv phi 0 * ((∫ f in (0 : ℝ)..1, gaussKernel eps N f) - 1 / 2) := by
          have h1 : IntervalIntegrable (fun f ↦ deriv phi f * gaussKernel eps N f) volume 0 1 :=
            ((hphi.continuous_deriv le_rfl).mul (continuous_gaussKernel eps N)).intervalIntegrable
              0 1
          have h2 : IntervalIntegrable (fun f ↦ deriv phi 0 * gaussKernel eps N f) volume 0 1 :=
            ((continuous_gaussKernel eps N).const_mul (deriv phi 0)).intervalIntegrable 0 1
          rw [← intervalIntegral.integral_of_le zero_le_one,
            show (fun f ↦ (deriv phi f - deriv phi 0) * gaussKernel eps N f) =
              fun f ↦ deriv phi f * gaussKernel eps N f - deriv phi 0 * gaussKernel eps N f by
              ext f; ring,
            intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
          ring
        rw [heq, Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul]))
        have hsub01 : ∫ f in Set.Ioc (0 : ℝ) 1,
            |(deriv phi f - deriv phi 0) * gaussKernel eps N f| ≤
            ∫ f in Set.Ioc (-1 : ℝ) 1, |deriv phi f - deriv phi 0| * gaussKernel eps N f := by
          have hi_sub : IntegrableOn
              (fun f ↦ |deriv phi f - deriv phi 0| * gaussKernel eps N f)
              (Set.Ioc (-1 : ℝ) 1) volume :=
            (((hphi.continuous_deriv le_rfl).sub continuous_const).abs.mul
              (continuous_gaussKernel eps N)).integrableOn_Ioc
          have hmono := MeasureTheory.setIntegral_mono_set (μ := volume) hi_sub
            (Eventually.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (gaussKernel_nonneg _))
            (Eventually.of_forall fun x (hx : x ∈ Set.Ioc (0 : ℝ) 1) ↦
              (⟨by linarith [hx.1], hx.2⟩ : x ∈ Set.Ioc (-1 : ℝ) 1))
          refine hmono.trans_eq' ?_; congr 1; ext f
          rw [abs_mul, abs_of_nonneg (gaussKernel_nonneg f)]
        refine hsub01.trans' ?_
        have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (a := (0 : ℝ)) (b := 1)
          (f := fun f ↦ (deriv phi f - deriv phi 0) * gaussKernel eps N f) zero_le_one
        simpa only [intervalIntegral.integral_of_le zero_le_one, Real.norm_eq_abs] using hnorm
      have hlim := hdiff.sub ((tendsto_gaussKernel_point heps one_ne_zero).const_mul (phi 1))
      simp only [mul_zero, sub_zero] at hlim
      exact hlim
    rw [show (1 / 2 : ℝ) * deriv phi 0 = (1 / 2) * deriv phi 0 + 0 by ring]
    refine (hmain.const_add ((1 / 2) * deriv phi 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with N hN
    rw [Set.mem_Ioi] at hN
    rw [ibp_levyApprox heps hN hphi 0 1, hphi0, zero_mul, add_zero]; ring
  have hlevy : Tendsto (fun N : ℝ ↦ ∫ f in (0 : ℝ)..1, phi f * driftFreeLevyApprox eps N f)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / (2 * eps)) * deriv phi 0)) := by
    have heq : ∀ N, (1 / eps) * ∫ f in (0 : ℝ)..1, phi f * (eps * driftFreeLevyApprox eps N f) =
        ∫ f in (0 : ℝ)..1, phi f * driftFreeLevyApprox eps N f := fun N ↦ by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext f; field_simp [heps.ne']
    have hlim := (hlevy_eps.const_mul (1 / eps)).congr' (Eventually.of_forall fun N ↦ heq N)
    rwa [show (1 / eps) * ((1 / 2) * deriv phi 0) = (1 / (2 * eps)) * deriv phi 0 by ring] at hlim
  let Iphi : ℝ := ∫ f in (0 : ℝ)..1, |phi f|
  let C : ℝ := Iphi * (Real.sqrt eps / Real.sqrt (2 * Real.pi)) *
    (3 * ∑' j : ℤ, |(j : ℝ)| * Real.exp (-(j : ℝ) ^ 2))
  have hrem : Tendsto (fun N : ℝ ↦
      (∫ f in (0 : ℝ)..1, phi f * driftFreePDF eps N f) -
        ∫ f in (0 : ℝ)..1, phi f * driftFreeLevyApprox eps N f)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hlim : Tendsto (fun N : ℝ ↦ C * ((1 / N) ^ 2 * Real.exp (-(eps / 4) / N)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_one_div_pow_mul_exp_neg_div_nhdsWithin (by positivity : 0 < eps / 4) 2).const_mul C
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    have hc : 0 < min 1 (eps / 4) := lt_min one_pos (by positivity)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hc)] with N hN hNlt
    rw [Set.mem_Ioi] at hN
    have hN1 : N ≤ 1 := (le_of_lt hNlt).trans (min_le_left _ _)
    have hNeps : 1 ≤ eps / (4 * N) :=
      (one_le_div (by positivity : 0 < 4 * N)).mpr
        (by linarith [(le_of_lt hNlt).trans (min_le_right _ _)])
    have hNrpow : (1 : ℝ) / N ^ (3 / 2 : ℝ) ≤ (1 / N) ^ 2 := by
      have hle := Real.rpow_le_rpow_of_exponent_ge hN hN1 (by norm_num : (3 / 2 : ℝ) ≤ 2)
      rw [Real.rpow_two] at hle
      calc 1 / N ^ (3 / 2 : ℝ) ≤ 1 / N ^ 2 := one_div_le_one_div_of_le (by positivity) hle
        _ = (1 / N) ^ 2 := by ring
    have hunif : ∀ f ∈ Set.Icc (0 : ℝ) 1,
        |driftFreePDF eps N f - driftFreeLevyApprox eps N f| ≤
          (Real.sqrt eps / Real.sqrt (2 * Real.pi)) *
            (3 * ∑' j : ℤ, |(j : ℝ)| * Real.exp (-(j : ℝ) ^ 2)) *
              ((1 / N) ^ 2 * Real.exp (-(eps / 4) / N)) := fun f ⟨hf0, hf1⟩ ↦ by
      have hg_sum := summable_imageTerm heps hN f
      have h0 : (Real.sqrt eps / (Real.sqrt (2 * Real.pi) * N ^ (3 / 2 : ℝ))) *
          imageTerm eps N f 0 = driftFreeLevyApprox eps N f := by
        rw [imageTerm, driftFreeLevyApprox_apply]; simp; ring
      have hdiff : driftFreePDF eps N f - driftFreeLevyApprox eps N f =
          (Real.sqrt eps / (Real.sqrt (2 * Real.pi) * N ^ (3 / 2 : ℝ))) *
            ∑' j : ↥(({0} : Finset ℤ)ᶜ : Set ℤ), imageTerm eps N f j := by
        rw [driftFreePDF_eq_pref_mul_tsum_imageTerm heps hN f,
          ← hg_sum.sum_add_tsum_compl (s := ({0} : Finset ℤ)), Finset.sum_singleton, mul_add, h0]
        ring
      have htsum_le := abs_tsum_subtype_compl_le {0} hg_sum
        (by positivity : 0 ≤ 3 * Real.exp (-(eps / 4) / N)) fun j hj ↦ ?_
      · rw [hdiff, abs_mul, abs_of_pos (by positivity :
            0 < Real.sqrt eps / (Real.sqrt (2 * Real.pi) * N ^ (3 / 2 : ℝ)))]
        calc (Real.sqrt eps / (Real.sqrt (2 * Real.pi) * N ^ (3 / 2 : ℝ))) *
              |∑' j : ↥(({0} : Finset ℤ)ᶜ : Set ℤ), imageTerm eps N f j|
            ≤ (Real.sqrt eps / Real.sqrt (2 * Real.pi)) * (1 / N ^ (3 / 2 : ℝ)) *
                (3 * Real.exp (-(eps / 4) / N) *
                  ∑' j : ℤ, |(j : ℝ)| * Real.exp (-(j : ℝ) ^ 2)) := by
              rw [show Real.sqrt eps / (Real.sqrt (2 * Real.pi) * N ^ (3 / 2 : ℝ)) =
                  (Real.sqrt eps / Real.sqrt (2 * Real.pi)) * (1 / N ^ (3 / 2 : ℝ)) by ring]
              exact mul_le_mul_of_nonneg_left htsum_le (by positivity)
          _ ≤ (Real.sqrt eps / Real.sqrt (2 * Real.pi)) * ((1 / N) ^ 2) *
                (3 * Real.exp (-(eps / 4) / N) *
                  ∑' j : ℤ, |(j : ℝ)| * Real.exp (-(j : ℝ) ^ 2)) := by
              gcongr
          _ = (Real.sqrt eps / Real.sqrt (2 * Real.pi)) *
                (3 * ∑' j : ℤ, |(j : ℝ)| * Real.exp (-(j : ℝ) ^ 2)) *
                  ((1 / N) ^ 2 * Real.exp (-(eps / 4) / N)) := by ring
      · have hj0 : j ≠ 0 := by simpa using hj
        simpa only [Real.exp_zero, mul_one] using
          abs_imageTerm_mul_exp_le hf0 hf1 hj0 (t := 0) (by
            have hj_abs : |(j : ℝ)| ≥ 1 := by exact_mod_cast Int.one_le_abs hj0
            have hgej : |(j : ℝ)| ≤ |f - 2 * (j : ℝ)| := by
              have := abs_sub_abs_le_abs_sub (2 * (j : ℝ)) f
              rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_sub_comm] at this
              rw [abs_of_nonneg hf0] at this; linarith
            have hsq1 : 1 ≤ (f - 2 * (j : ℝ)) ^ 2 := by rw [← sq_abs]; nlinarith
            have hsqj : (j : ℝ) ^ 2 ≤ (f - 2 * (j : ℝ)) ^ 2 := by
              rw [← sq_abs (j : ℝ), ← sq_abs (f - 2 * (j : ℝ))]; nlinarith
            have h1 : (eps / 4) / N ≤ eps * (f - 2 * (j : ℝ)) ^ 2 / (4 * N) := by
              calc (eps / 4) / N = eps * 1 / (4 * N) := by ring
                _ ≤ eps * (f - 2 * (j : ℝ)) ^ 2 / (4 * N) := by gcongr
            have h2 : (j : ℝ) ^ 2 ≤ eps * (f - 2 * (j : ℝ)) ^ 2 / (4 * N) := by
              have := mul_le_mul_of_nonneg_right hNeps (sq_nonneg (f - 2 * (j : ℝ)))
              have h3 : (j : ℝ) ^ 2 ≤ eps / (4 * N) * (f - 2 * (j : ℝ)) ^ 2 := by linarith
              linarith [show eps / (4 * N) * (f - 2 * (j : ℝ)) ^ 2 =
                eps * (f - 2 * (j : ℝ)) ^ 2 / (4 * N) by ring]
            have hneg1 : -(eps / 4) / N - (j : ℝ) ^ 2 = -((eps / 4) / N + (j : ℝ) ^ 2) := by ring
            have hneg2 : -eps * (f - 2 * (j : ℝ)) ^ 2 / (2 * N) + 0 =
                -(eps * (f - 2 * (j : ℝ)) ^ 2 / (4 * N) +
                  eps * (f - 2 * (j : ℝ)) ^ 2 / (4 * N)) := by ring
            linarith)
    have hcont_phi := hphi.continuous
    have hcont_pdf := continuous_driftFreePDF heps hN
    have hcont_levy : Continuous (driftFreeLevyApprox eps N) := by
      rw [driftFreeLevyApprox_def]; fun_prop
    have hi1 : IntervalIntegrable (fun f ↦ phi f * driftFreePDF eps N f) volume 0 1 :=
      (hcont_phi.mul hcont_pdf).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun f ↦ phi f * driftFreeLevyApprox eps N f) volume 0 1 :=
      (hcont_phi.mul hcont_levy).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (a := (0 : ℝ)) (b := 1)
      (f := fun f ↦ phi f * driftFreePDF eps N f - phi f * driftFreeLevyApprox eps N f)
      zero_le_one
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1)
      zero_le_one
      (((hcont_phi.mul hcont_pdf).sub (hcont_phi.mul hcont_levy)).norm.intervalIntegrable 0 1)
      ((hcont_phi.abs.mul_const _).intervalIntegrable 0 1)
      fun f hf ↦ by
        change ‖phi f * driftFreePDF eps N f - phi f * driftFreeLevyApprox eps N f‖ ≤ _
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (hunif f hf) (abs_nonneg _)
    refine hnorm.trans (hmono.trans_eq ?_)
    rw [intervalIntegral.integral_mul_const]
    dsimp [C, Iphi]; ring
  have htot := (hrem.add hlevy).congr' (Eventually.of_forall fun _ ↦ by ring)
  rwa [zero_add] at htot

end InitialDerivDeltaLimit

/-! ### 4. Intermediate $\mathcal{N}^{-3/2}$ Power-Law Regime
(`eq:PDF_free_diff_elliptic_smallf`) -/

section IntermediatePowerLawRegime

/-- Intermediate power-law asymptote (`eq:PDF_free_diff_elliptic_smallf`). -/
noncomputable def driftFreeIntermediatePowerLaw (eps N f : ℝ) : ℝ :=
  (Real.sqrt eps * f / Real.sqrt (2 * Real.pi)) * (1 / N ^ (3 / 2 : ℝ))

/-- Definitional unfolding of `driftFreeIntermediatePowerLaw`. -/
lemma driftFreeIntermediatePowerLaw_def :
    driftFreeIntermediatePowerLaw = fun eps N f ↦
      (Real.sqrt eps * f / Real.sqrt (2 * Real.pi)) * (1 / N ^ (3 / 2 : ℝ)) := by
  ext eps N f; rw [driftFreeIntermediatePowerLaw]

/-- Pointwise evaluation of `driftFreeIntermediatePowerLaw`. -/
@[simp] lemma driftFreeIntermediatePowerLaw_apply (eps N f : ℝ) :
    driftFreeIntermediatePowerLaw eps N f =
      (Real.sqrt eps * f / Real.sqrt (2 * Real.pi)) * (1 / N ^ (3 / 2 : ℝ)) := by
  rw [driftFreeIntermediatePowerLaw]

/-- Exact ratio and linear-envelope bounds between `driftFreeLevyApprox` and
`driftFreeIntermediatePowerLaw`. -/
theorem driftFreeLevyApprox_div_intermediatePowerLaw {eps N f : ℝ} (heps : 0 < eps)
    (hN : 0 < N) (hf : 0 < f) :
    driftFreeLevyApprox eps N f / driftFreeIntermediatePowerLaw eps N f =
      Real.exp (-eps * f ^ 2 / (2 * N)) ∧
    1 - eps * f ^ 2 / (2 * N) ≤
      driftFreeLevyApprox eps N f / driftFreeIntermediatePowerLaw eps N f ∧
    driftFreeLevyApprox eps N f / driftFreeIntermediatePowerLaw eps N f ≤ 1 := by
  have heq : driftFreeLevyApprox eps N f / driftFreeIntermediatePowerLaw eps N f =
      Real.exp (-eps * f ^ 2 / (2 * N)) := by
    rw [driftFreeLevyApprox_apply, driftFreeIntermediatePowerLaw_apply]
    field_simp [hf.ne', (Real.sqrt_pos.mpr heps).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
      (Real.rpow_pos_of_pos hN (3 / 2 : ℝ)).ne']
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    have hexp := Real.add_one_le_exp (-eps * f ^ 2 / (2 * N))
    linarith [show -eps * f ^ 2 / (2 * N) = -(eps * f ^ 2 / (2 * N)) by ring]
  · rw [heq, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr heps.le) (sq_nonneg f)) (by positivity)

private def intNonzeroEquiv : Bool × ℕ ≃ ↥(({0} : Finset ℤ)ᶜ : Set ℤ) where
  toFun p := if p.1 then ⟨(p.2 : ℤ) + 1, by simp; omega⟩ else ⟨-((p.2 : ℤ) + 1), by simp; omega⟩
  invFun j := if 0 < j.1 then (true, (j.1 - 1).toNat) else (false, (-j.1 - 1).toNat)
  left_inv := by
    rintro ⟨b, k⟩; cases b <;> simp
  right_inv j := by
    have hj0 : j.1 ≠ 0 := by simpa using j.2
    by_cases hp : 0 < j.1
    · simp only [hp, ↓reduceIte, Subtype.ext_iff]; omega
    · simp only [hp, ↓reduceIte, Bool.false_eq_true, Subtype.ext_iff]; omega

private lemma tsum_int_eq_zero_add_pairs {g : ℤ → ℝ} (hg : Summable g) :
    ∑' j : ℤ, g j = g 0 + ∑' k : ℕ, (g ((k + 1 : ℕ) : ℤ) + g (-((k + 1 : ℕ) : ℤ))) := by
  rw [← hg.sum_add_tsum_compl (s := ({0} : Finset ℤ)), Finset.sum_singleton]
  congr 1
  have hsub : Summable fun j : ↥(({0} : Finset ℤ)ᶜ : Set ℤ) ↦ g j.1 := hg.subtype _
  have hprod : Summable fun p : Bool × ℕ ↦ g (intNonzeroEquiv p).1 :=
    hsub.comp_injective intNonzeroEquiv.injective
  rw [← intNonzeroEquiv.tsum_eq (fun j ↦ g j.1), hprod.tsum_prod, tsum_fintype, Fintype.sum_bool]
  have hpos : Summable fun k : ℕ ↦ g ((k : ℤ) + 1) :=
    hg.comp_injective
      (show Function.Injective (fun k : ℕ ↦ (k : ℤ) + 1) from
        fun a b h ↦ by dsimp at h; omega)
  have hneg : Summable fun k : ℕ ↦ g (-((k : ℤ) + 1)) :=
    hg.comp_injective
      (show Function.Injective (fun k : ℕ ↦ -((k : ℤ) + 1)) from
        fun a b h ↦ by dsimp at h; omega)
  simp only [intNonzeroEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
  rw [← hpos.tsum_add hneg]
  exact tsum_congr fun k ↦ by push_cast; rfl

private noncomputable def psiFn (eps N u : ℝ) : ℝ :=
  u * Real.exp (-eps * u ^ 2 / (2 * N))

private lemma hasDerivAt_psiFn (eps N u : ℝ) :
    HasDerivAt (psiFn eps N) ((1 - eps * u ^ 2 / N) * Real.exp (-eps * u ^ 2 / (2 * N))) u := by
  have hsq : HasDerivAt (fun x : ℝ ↦ -eps * x ^ 2 / (2 * N)) (-eps * u / N) u :=
    (((hasDerivAt_pow 2 u).const_mul (-eps)).div_const (2 * N)).congr_deriv (by ring)
  refine (((hasDerivAt_id u).mul hsq.exp).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by rw [psiFn]; rfl)).congr_deriv ?_
  simp only [id_eq, one_mul]; ring

private lemma abs_pairTerm_div_le {eps N f : ℝ} (heps : 0 < eps) (hN : 0 < N)
    (hNeps : N ≤ eps / 4) (hf0 : 0 < f) (hf12 : f ≤ 1 / 2) (k : ℕ) :
    |(1 / f) * (imageTerm eps N f ((k + 1 : ℕ) : ℤ) +
        imageTerm eps N f (-((k + 1 : ℕ) : ℤ)))| ≤
      2 * (1 + 7 * eps / N) * Real.exp (-(9 * eps / 16) / N) *
        (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2)) := by
  let m : ℝ := ((k + 1 : ℕ) : ℝ)
  have hm1 : (1 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_pos k
  let h : ℝ → ℝ := fun x ↦ psiFn eps N (x - 2 * m) + psiFn eps N (x + 2 * m)
  let h' : ℝ → ℝ := fun x ↦
    (1 - eps * (x - 2 * m) ^ 2 / N) * Real.exp (-eps * (x - 2 * m) ^ 2 / (2 * N)) +
      (1 - eps * (x + 2 * m) ^ 2 / N) * Real.exp (-eps * (x + 2 * m) ^ 2 / (2 * N))
  have hh : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ psiFn eps N (t - 2 * m))
        ((1 - eps * (x - 2 * m) ^ 2 / N) * Real.exp (-eps * (x - 2 * m) ^ 2 / (2 * N))) x := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hasDerivAt_psiFn eps N (x - 2 * m)).comp x ((hasDerivAt_id x).sub_const (2 * m))
    have h2 : HasDerivAt (fun t ↦ psiFn eps N (t + 2 * m))
        ((1 - eps * (x + 2 * m) ^ 2 / N) * Real.exp (-eps * (x + 2 * m) ^ 2 / (2 * N))) x := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hasDerivAt_psiFn eps N (x + 2 * m)).comp x ((hasDerivAt_id x).add_const (2 * m))
    exact h1.add h2
  let C : ℝ := 2 * (1 + 7 * eps / N) * Real.exp (-(9 * eps / 16) / N) *
    (m ^ 2 * Real.exp (-m ^ 2))
  have hC : 0 ≤ C := by positivity
  have hterm_le : ∀ u : ℝ, (3 / 2 : ℝ) * m ≤ |u| → |u| ≤ (5 / 2 : ℝ) * m →
      |(1 - eps * u ^ 2 / N) * Real.exp (-eps * u ^ 2 / (2 * N))| ≤ C / 2 := fun u hu1 hu2 ↦ by
    have husq1 : (9 / 4 : ℝ) * m ^ 2 ≤ u ^ 2 := by rw [← sq_abs u]; nlinarith
    have husq2 : u ^ 2 ≤ (25 / 4 : ℝ) * m ^ 2 := by rw [← sq_abs u]; nlinarith
    have hm2 : 1 ≤ m ^ 2 := by nlinarith
    have hpoly : |1 - eps * u ^ 2 / N| ≤ (1 + 7 * eps / N) * m ^ 2 := by
      refine (abs_sub (1 : ℝ) (eps * u ^ 2 / N)).trans ?_
      rw [abs_one, abs_of_nonneg (by positivity : 0 ≤ eps * u ^ 2 / N)]
      have hdiv : eps * u ^ 2 / N ≤ eps * (25 / 4 * m ^ 2) / N := by gcongr
      have hre : eps * (25 / 4 * m ^ 2) / N = 25 / 4 * (eps / N) * m ^ 2 := by ring
      have h7 : (1 : ℝ) + 25 / 4 * (eps / N) * m ^ 2 ≤ (1 + 7 * eps / N) * m ^ 2 := by
        rw [show (1 + 7 * eps / N) * m ^ 2 = m ^ 2 + 7 * (eps / N) * m ^ 2 by ring]
        nlinarith [mul_nonneg (div_nonneg heps.le hN.le) (sq_nonneg m), hm2]
      linarith
    have hexp : Real.exp (-eps * u ^ 2 / (2 * N)) ≤
        Real.exp (-(9 * eps / 16) / N) * Real.exp (-m ^ 2) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h94 : (9 / 4 : ℝ) ≤ u ^ 2 := by nlinarith
      have h1 : (9 * eps / 16) / N ≤ eps * u ^ 2 / (4 * N) := by
        calc (9 * eps / 16) / N = eps * (9 / 4) / (4 * N) := by ring
          _ ≤ eps * u ^ 2 / (4 * N) := by gcongr
      have h2 : m ^ 2 ≤ eps * u ^ 2 / (4 * N) := by
        have hN4 : 1 ≤ eps / (4 * N) := (one_le_div (by positivity : 0 < 4 * N)).mpr (by linarith)
        have h3 : m ^ 2 ≤ (eps / (4 * N)) * u ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_right hN4 (sq_nonneg u)]
        linarith [show eps / (4 * N) * u ^ 2 = eps * u ^ 2 / (4 * N) by ring]
      have hneg1 : -(9 * eps / 16) / N + -m ^ 2 = -((9 * eps / 16) / N + m ^ 2) := by ring
      have hneg2 : -eps * u ^ 2 / (2 * N) =
          -(eps * u ^ 2 / (4 * N) + eps * u ^ 2 / (4 * N)) := by ring
      linarith
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity)).trans_eq ?_
    dsimp [C]; ring
  have hderiv_le : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), ‖deriv h x‖ ≤ C := fun x ⟨hx0, hx12⟩ ↦ by
    rw [(hh x).deriv, Real.norm_eq_abs]
    have hb1 : (3 / 2 : ℝ) * m ≤ |x - 2 * m| ∧ |x - 2 * m| ≤ (5 / 2 : ℝ) * m := by
      rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
    have hb2 : (3 / 2 : ℝ) * m ≤ |x + 2 * m| ∧ |x + 2 * m| ≤ (5 / 2 : ℝ) * m := by
      rw [abs_of_nonneg (by linarith)]; constructor <;> linarith
    exact (abs_add_le _ _).trans (by linarith [hterm_le _ hb1.1 hb1.2, hterm_le _ hb2.1 hb2.2])
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ (hh x).differentiableAt)
    hderiv_le (convex_Icc 0 (1 / 2)) ⟨le_rfl, by norm_num⟩ ⟨hf0.le, hf12⟩
  have hh0 : h 0 = 0 := by dsimp [h, psiFn]; simp
  rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hf0] at hmvt
  have hpair : imageTerm eps N f ((k + 1 : ℕ) : ℤ) +
      imageTerm eps N f (-((k + 1 : ℕ) : ℤ)) = (-1 : ℝ) ^ ((k + 1 : ℕ) : ℤ) * h f := by
    have hpow : (-1 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (-1 : ℝ) ^ ((k + 1 : ℕ) : ℤ) := by
      rw [zpow_neg, ← inv_zpow]; norm_num
    simp only [imageTerm, hpow]; dsimp [h, m, psiFn]; push_cast
    rw [show -eps * (f - 2 * -((k : ℝ) + 1)) ^ 2 / (2 * N) =
        -eps * (f + 2 * ((k : ℝ) + 1)) ^ 2 / (2 * N) by ring1]
    ring1
  rw [hpair, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    abs_of_pos (one_div_pos.mpr hf0)]
  calc (1 / f) * |h f| ≤ (1 / f) * (C * f) := mul_le_mul_of_nonneg_left hmvt (by positivity)
    _ = C := by field_simp [hf0.ne']

/-- Intermediate $\mathcal{N}^{-3/2}$ power-law regime (`eq:PDF_free_diff_elliptic_smallf`,
Section 4.2): when $0 < f \le 1/2$, $\mathcal{N} \to 0^+$, and $f^2 / \mathcal{N} \to 0$,
we have
$P(\mathcal{N}; f) / \bigl(\frac{\sqrt{\varepsilon} f}{\sqrt{2\pi}\mathcal{N}^{3/2}}\bigr)
\to 1$. -/
theorem driftFreePDF_tendsto_intermediatePowerLaw_scaling {eps : ℝ} (heps : 0 < eps)
    {f N : ℝ → ℝ}
    (hdom : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), 0 < f t ∧ f t ≤ 1 / 2 ∧ 0 < N t)
    (hN_tend : Tendsto N (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)))
    (hratio : Tendsto (fun t ↦ f t ^ 2 / N t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Tendsto (fun t ↦ driftFreePDF eps (N t) (f t) /
        driftFreeIntermediatePowerLaw eps (N t) (f t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hsum_nat : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2) :=
    (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat 2 (one_div_pos.mpr Real.pi_pos)).congr fun k ↦ by
      congr 2; field_simp [Real.pi_ne_zero]
  let S : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2)
  have hj0 : Tendsto (fun t ↦ Real.exp (-eps * (f t ^ 2 / N t) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hexp : Tendsto (fun t ↦ -eps * (f t ^ 2 / N t) / 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hm := (hratio.const_mul (-eps)).div_const 2
      rw [mul_zero, zero_div] at hm
      exact hm.congr (fun _ ↦ by ring)
    rw [← Real.exp_zero]
    exact (Real.continuous_exp.continuousAt.tendsto.comp hexp).congr (fun _ ↦ rfl)
  have hrem_N : Tendsto (fun N0 : ℝ ↦
      (2 * S) * ((1 / N0) ^ 0 * Real.exp (-(9 * eps / 16) / N0) +
        (7 * eps) * ((1 / N0) ^ 1 * Real.exp (-(9 * eps / 16) / N0))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 := tendsto_one_div_pow_mul_exp_neg_div_nhdsWithin (by positivity : 0 < 9 * eps / 16) 0
    have h1 := tendsto_one_div_pow_mul_exp_neg_div_nhdsWithin (by positivity : 0 < 9 * eps / 16) 1
    simpa only [add_zero, mul_zero] using (h0.add (h1.const_mul (7 * eps))).const_mul (2 * S)
  have hrem_t : Tendsto (fun t ↦
      driftFreePDF eps (N t) (f t) / driftFreeIntermediatePowerLaw eps (N t) (f t) -
        Real.exp (-eps * (f t ^ 2 / N t) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (hrem_N.comp hN_tend) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    have hNeps_ev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), N t < eps / 4 :=
      hN_tend.eventually (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : 0 < eps / 4)))
    filter_upwards [hdom, hNeps_ev] with t ⟨hf0, hf12, hNt⟩ hNlt
    have hsum := summable_imageTerm heps hNt (f t)
    have hratio_eq : driftFreePDF eps (N t) (f t) /
        driftFreeIntermediatePowerLaw eps (N t) (f t) =
        Real.exp (-eps * (f t ^ 2 / N t) / 2) +
          ∑' k : ℕ, (1 / f t) * (imageTerm eps (N t) (f t) ((k + 1 : ℕ) : ℤ) +
            imageTerm eps (N t) (f t) (-((k + 1 : ℕ) : ℤ))) := by
      rw [driftFreePDF_eq_pref_mul_tsum_imageTerm heps hNt (f t),
        driftFreeIntermediatePowerLaw_apply, tsum_int_eq_zero_add_pairs hsum]
      have hpref_eq : (Real.sqrt eps / (Real.sqrt (2 * Real.pi) * N t ^ (3 / 2 : ℝ))) /
          ((Real.sqrt eps * f t / Real.sqrt (2 * Real.pi)) * (1 / N t ^ (3 / 2 : ℝ))) =
          1 / f t := by
        field_simp [hf0.ne', (Real.sqrt_pos.mpr heps).ne',
          (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
          (Real.rpow_pos_of_pos hNt (3 / 2 : ℝ)).ne']
      have hpair_sum : Summable fun k : ℕ ↦ imageTerm eps (N t) (f t) ((k + 1 : ℕ) : ℤ) +
          imageTerm eps (N t) (f t) (-((k + 1 : ℕ) : ℤ)) :=
        (hsum.comp_injective (show Function.Injective (fun k : ℕ ↦ ((k + 1 : ℕ) : ℤ)) from
          fun a b h ↦ by dsimp at h; omega)).add
          (hsum.comp_injective (show Function.Injective (fun k : ℕ ↦ -((k + 1 : ℕ) : ℤ)) from
            fun a b h ↦ by dsimp at h; omega))
      rw [div_eq_mul_inv, mul_comm _ (((Real.sqrt eps * f t / Real.sqrt (2 * Real.pi)) *
          (1 / N t ^ (3 / 2 : ℝ)))⁻¹), ← mul_assoc, ← div_eq_inv_mul, hpref_eq, mul_add,
        ← hpair_sum.tsum_mul_left]
      congr 1; rw [imageTerm]; simp only [zpow_zero, one_mul, Int.cast_zero, mul_zero, sub_zero]
      rw [show -eps * f t ^ 2 / (2 * N t) = -eps * (f t ^ 2 / N t) / 2 by ring]
      field_simp [hf0.ne']
    rw [hratio_eq, add_sub_cancel_left, Real.norm_eq_abs]
    let M : ℝ := 2 * (1 + 7 * eps / N t) * Real.exp (-(9 * eps / 16) / N t)
    have hterm_sum : Summable fun k : ℕ ↦ (1 / f t) * (imageTerm eps (N t) (f t) ((k + 1 : ℕ) : ℤ) +
        imageTerm eps (N t) (f t) (-((k + 1 : ℕ) : ℤ))) :=
      (hsum_nat.mul_left M).of_norm_bounded fun k ↦ by
        simpa [Real.norm_eq_abs, M, mul_assoc] using
          abs_pairTerm_div_le heps hNt hNlt.le hf0 hf12 k
    refine (norm_tsum_le_tsum_norm hterm_sum.norm).trans ?_
    have hle := hterm_sum.norm.tsum_le_tsum
      (fun k ↦ by simpa [Real.norm_eq_abs, M, mul_assoc] using
        abs_pairTerm_div_le heps hNt hNlt.le hf0 hf12 k)
      (hsum_nat.mul_left M)
    rw [tsum_mul_left] at hle
    refine hle.trans_eq ?_
    dsimp [M, S]; simp only [pow_zero, pow_one, one_mul]; ring
  have htot : Tendsto (fun t ↦ driftFreePDF eps (N t) (f t) /
      driftFreeIntermediatePowerLaw eps (N t) (f t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 + 1)) :=
    (hrem_t.add hj0).congr' (Eventually.of_forall fun _ ↦ by ring)
  rwa [zero_add] at htot

/-- Explicit intermediate power-law corollary along $\mathcal{N}(t) = \sqrt{t}$, $f(t) = t$ as
$t \to 0^+$, demonstrating non-vacuous $\mathcal{N}^{-3/2}$ scaling independent of the tail
exponent (`eq:PDF_free_diff_elliptic_smallf`). -/
theorem driftFreePDF_tendsto_intermediatePowerLaw_sqrt {eps : ℝ} (heps : 0 < eps) :
    Tendsto (fun t : ℝ ↦ driftFreePDF eps (Real.sqrt t) t /
        driftFreeIntermediatePowerLaw eps (Real.sqrt t) t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine driftFreePDF_tendsto_intermediatePowerLaw_scaling heps ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht ht12
    exact ⟨ht, ht12.le, Real.sqrt_pos.mpr ht⟩
  · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ Real.sqrt_pos.mpr ht)
    have hlim : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [Real.sqrt_zero] at hlim
  · have hlim : Tendsto (fun t : ℝ ↦ t * Real.sqrt t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * Real.sqrt 0)) :=
      ((continuous_id.mul Real.continuous_sqrt).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr (fun _ ↦ rfl)
    rw [zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    field_simp [(Real.sqrt_pos.mpr ht).ne']
    nlinarith [Real.mul_self_sqrt ht.le]

end IntermediatePowerLawRegime

end

end Papers.arxiv_2606_00176
