module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   new identities connecting Ramanujan-Göllnitz-Gordon continued fraction and Ramanujan's
   continued fraction of order four", arXiv:2603.29284, https://arxiv.org/abs/2603.29284.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Papers.arxiv_2603_29284.ThetaPrelims

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Jacobi's Odd Theta Function, Eighth-Period Evaluations, and Holomorphic Fractional Powers

Section 3 preliminaries and canonical upper-half-plane root branches for `arXiv:2603.29284v2`
(`arXiv:2603.29284`), formalized under standard Lean axioms on `jacobiTheta₂`,
`TauCeti.qPochhammerInf`, `QCalculus`, and `ModularForm.eta`.

## Main declarations

* `jacobiTheta₁`, `jacobiTheta₁_def`, `summable_norm_jacobiTheta₁`, `jacobiTheta₁_eq_qParam`,
  `jacobiTheta₁_eq_jacobiTheta₂`.
* `tsum_bilateral_theta₁_sin`, `tsum_theta₁_sin_eq_qPochhammerInf`,
  `jacobiTheta₁_eq_sin_qPochhammerInf`, `jacobiTheta₁_eq_exp_qPochhammerInf`.
* `jacobiTheta₁_pi_div_eight`, `jacobiTheta₁_two_pi_div_eight`,
  `jacobiTheta₁_three_pi_div_eight`, `sin_pi_div_eight_mul_two_mul_three`,
  `eight_roots_unity_factorization`, `jacobiTheta₁_prod_eight_eq_eta`.
* `beta₁`, `beta₁_def`, `beta₂`, `beta₂_def`, `beta₃`, `beta₃_def`, `gammaProd`, `gammaProd_def`,
  `gamma₁`, `gamma₁_def`, `gamma₂`, `gamma₂_def`, `gamma₃`, `gamma₃_def`,
  `gamma₁_eq_jacobiTheta₁_div_eta`, `gamma₂_eq_jacobiTheta₁_div_eta`,
  `gamma₃_eq_jacobiTheta₁_div_eta`, `gamma₁_mul_gamma₂_mul_gamma₃`.
* `logQPochhammerInf`, `etaHolPow`, `ramanujanHSqrt`, `ramanujanIFourthRoot`, and their
  imaginary-axis `Complex.cpow` bridges.

## Source correspondence

* `Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex`
  (`arXiv:2603.29284v2`):
  `\eqref{t1}`, `\eqref{t2}`, `\eqref{t3}`, `\eqref{t81}`--`\eqref{t83}`, `\eqref{prodsine}`,
  the eighth-root factorization, `\eqref{tm}`, `\eqref{O1}`--`\eqref{O3}`, and `\eqref{prodK}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_29284

open Complex
open scoped Real

/-! ### Private arithmetic and analytic helpers -/

section Helpers

private lemma two_mul_tri_nat (j : ℕ) : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self j))

private lemma odd_sq_div_eight_nat (j : ℕ) :
    ((2 * (j : ℂ) + 1) ^ 2 / 8 : ℂ) = 1 / 8 + ((j * (j + 1) / 2 : ℕ) : ℂ) := by
  have h : (2 : ℂ) * ((j * (j + 1) / 2 : ℕ) : ℂ) = (j : ℂ) * ((j : ℂ) + 1) := by
    exact_mod_cast two_mul_tri_nat j
  linear_combination -h / 2

private lemma cexp_nat_mul_pi_I (j : ℕ) : cexp ((j : ℂ) * (π * I)) = (-1 : ℂ) ^ j := by
  rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma cexp_neg_nat_mul_pi_I (j : ℕ) : cexp (-((j : ℂ) * (π * I))) = (-1 : ℂ) ^ j := by
  rw [Complex.exp_neg, cexp_nat_mul_pi_I, ← inv_pow, inv_neg, inv_one]

private lemma two_sin_eq_neg_I_mul_sub (θ : ℂ) :
    2 * Complex.sin θ = -I * (cexp (I * θ) - cexp (-I * θ)) := by
  rw [Complex.sin, mul_comm I θ, show -I * θ = -θ * I by ring]; ring

private lemma jacobiTheta₁_term_eq_jacobiTheta₂_pair (z τ : ℂ) (j : ℕ) :
    2 * ((-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((2 * j + 1 : ℂ) ^ 2 / 8)) *
      Complex.sin ((2 * j + 1 : ℂ) * z)) =
      -I * cexp (I * z + π * I * τ / 4) *
        (jacobiTheta₂_term (j : ℤ) (z / π + τ / 2 + 1 / 2) τ +
          jacobiTheta₂_term (-(j + 1 : ℤ)) (z / π + τ / 2 + 1 / 2) τ) := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let m : ℤ := -(j + 1 : ℤ)
  change _ = -I * cexp (I * z + π * I * τ / 4) *
    (jacobiTheta₂_term (j : ℤ) (z / π + τ / 2 + 1 / 2) τ +
      jacobiTheta₂_term m (z / π + τ / 2 + 1 / 2) τ)
  rw [jacobiTheta₂_term, jacobiTheta₂_term]
  have hpos : I * z + π * I * τ / 4 +
      (2 * π * I * ((j : ℤ) : ℂ) * (z / π + τ / 2 + 1 / 2) +
        π * I * ((j : ℤ) : ℂ) ^ 2 * τ) =
      (2 * π * I * τ * ((2 * j + 1 : ℂ) ^ 2 / 8) + I * ((2 * j + 1 : ℂ) * z)) +
        (j : ℂ) * (π * I) := by
    push_cast; field_simp [hpi]; ring
  have hneg : I * z + π * I * τ / 4 +
      (2 * π * I * (m : ℂ) * (z / π + τ / 2 + 1 / 2) + π * I * (m : ℂ) ^ 2 * τ) =
      (2 * π * I * τ * ((2 * j + 1 : ℂ) ^ 2 / 8) + -I * ((2 * j + 1 : ℂ) * z)) +
        (-((j : ℂ) * (π * I)) + -(π * I)) := by
    dsimp only [m]; push_cast; field_simp [hpi]; ring
  have hneg_pi : cexp (-(π * I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [mul_assoc (-I), mul_add (cexp _), ← Complex.exp_add, ← Complex.exp_add, hpos, hneg,
    Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    cexp_nat_mul_pi_I, cexp_neg_nat_mul_pi_I, hneg_pi]
  linear_combination ((-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((2 * j + 1 : ℂ) ^ 2 / 8))) *
    two_sin_eq_neg_I_mul_sub ((2 * j + 1 : ℂ) * z)

private lemma tri_neg_succ_int (k : ℕ) :
    (-(k + 1 : ℤ)) * (-(k + 1 : ℤ) + 1) / 2 = ((k * (k + 1) / 2 : ℕ) : ℤ) := by
  have h1 : (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    exact_mod_cast two_mul_tri_nat k
  rw [show (-(k + 1 : ℤ)) * (-(k + 1 : ℤ) + 1) = (k : ℤ) * ((k : ℤ) + 1) by ring, ← h1,
    Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma tri_natCast_int (k : ℕ) :
    (k : ℤ) * ((k : ℤ) + 1) / 2 = ((k * (k + 1) / 2 : ℕ) : ℤ) := by
  have h1 : (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    exact_mod_cast two_mul_tri_nat k
  rw [← h1, Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma qPochhammerInf_eq_tprod_pow_mul {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    TauCeti.qPochhammerInf a q = ∏' n : ℕ, (1 - q ^ n * a) := by
  rw [TauCeti.qPochhammerInf_def,
    tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ n * a)
      (TauCeti.multipliable_one_sub_pow_mul hq a)]
  simp

private lemma norm_pow_lt_one_of_pos {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn

end Helpers

/-! ### Jacobi's odd theta function $\theta_1(z \mid \tau)$ and bridge to `jacobiTheta₂` -/

section JacobiTheta₁

/-- Jacobi's odd theta function
$\theta_1(z \mid \tau) = 2 \sum_{j = 0}^\infty (-1)^j e^{2 \pi i \tau (2j+1)^2 / 8}
\sin((2j+1) z)$. -/
noncomputable def jacobiTheta₁ (z τ : ℂ) : ℂ :=
  2 * ∑' j : ℕ, (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((2 * j + 1 : ℂ) ^ 2 / 8)) *
    Complex.sin ((2 * j + 1 : ℂ) * z)
/-- Defining series formula for `jacobiTheta₁`. -/
theorem jacobiTheta₁_def (z τ : ℂ) :
    jacobiTheta₁ z τ = 2 * ∑' j : ℕ,
      (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((2 * j + 1 : ℂ) ^ 2 / 8)) *
        Complex.sin ((2 * j + 1 : ℂ) * z) := by rfl
@[simp] theorem jacobiTheta₁_zero_left (τ : ℂ) : jacobiTheta₁ 0 τ = 0 := by
  simp [jacobiTheta₁_def]

/-- Oddness $\theta_1(-z \mid \tau) = -\theta_1(z \mid \tau)$ in the elliptic argument. -/
theorem jacobiTheta₁_neg_left (z τ : ℂ) : jacobiTheta₁ (-z) τ = -jacobiTheta₁ z τ := by
  rw [jacobiTheta₁_def, jacobiTheta₁_def]
  have h : (∑' j : ℕ, (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((2 * j + 1 : ℂ) ^ 2 / 8)) *
        Complex.sin ((2 * j + 1 : ℂ) * (-z))) =
      -(∑' j : ℕ, (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((2 * j + 1 : ℂ) ^ 2 / 8)) *
        Complex.sin ((2 * j + 1 : ℂ) * z)) := by
    rw [← tsum_neg]; refine tsum_congr fun j ↦ ?_
    rw [mul_neg, Complex.sin_neg]; ring
  rw [h]; ring

/-- Absolute summability of the defining series of `jacobiTheta₁ z τ` for $\mathrm{Im}(\tau) > 0$.
-/
theorem summable_norm_jacobiTheta₁ {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun j : ℕ ↦ ‖(-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((2 * j + 1 : ℂ) ^ 2 / 8)) *
      Complex.sin ((2 * j + 1 : ℂ) * z)‖ := by
  let w : ℂ := z / π + τ / 2 + 1 / 2
  have hθ : Summable fun n : ℤ ↦ ‖jacobiTheta₂_term n w τ‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa only [pow_zero, one_mul] using
        norm_jacobiTheta₂_term_le hτ (le_rfl : |w.im| ≤ |w.im|) le_rfl n)
      (summable_pow_mul_jacobiTheta₂_term_bound |w.im| hτ 0)
  have h1 : Summable fun j : ℕ ↦ ‖jacobiTheta₂_term (j : ℤ) w τ‖ :=
    hθ.comp_injective fun _ _ h ↦ Int.ofNat.inj h
  have h2 : Summable fun j : ℕ ↦ ‖jacobiTheta₂_term (-(j + 1 : ℤ)) w τ‖ :=
    hθ.comp_injective fun _ _ h ↦ by omega
  let C : ℝ := ‖-I * cexp (I * z + π * I * τ / 4)‖ / 2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) ((h1.add h2).mul_left C)
  have hid := congrArg (fun u : ℂ ↦ ‖u‖ / 2) (jacobiTheta₁_term_eq_jacobiTheta₂_pair z τ j)
  rw [norm_mul, Complex.norm_two, mul_div_cancel_left₀ _ two_ne_zero] at hid
  rw [hid, norm_mul, div_eq_mul_inv]
  calc ‖-I * cexp (I * z + π * I * τ / 4)‖ *
        ‖jacobiTheta₂_term (j : ℤ) w τ + jacobiTheta₂_term (-(j + 1 : ℤ)) w τ‖ * 2⁻¹
      ≤ ‖-I * cexp (I * z + π * I * τ / 4)‖ *
          (‖jacobiTheta₂_term (j : ℤ) w τ‖ + ‖jacobiTheta₂_term (-(j + 1 : ℤ)) w τ‖) * 2⁻¹ := by
        gcongr; exact norm_add_le _ _
    _ = C * (‖jacobiTheta₂_term (j : ℤ) w τ‖ + ‖jacobiTheta₂_term (-(j + 1 : ℤ)) w τ‖) := by
        dsimp only [C]; ring

/-- Bridge between `jacobiTheta₁` and Mathlib's two-variable theta function `jacobiTheta₂` on
$\mathrm{Im}(\tau) > 0$. -/
theorem jacobiTheta₁_eq_jacobiTheta₂ {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₁ z τ =
      -I * cexp (I * z + π * I * τ / 4) * jacobiTheta₂ (z / π + τ / 2 + 1 / 2) τ := by
  have hpair := ((hasSum_jacobiTheta₂_term (z / π + τ / 2 + 1 / 2) hτ).nat_add_neg_add_one).mul_left
    (-I * cexp (I * z + π * I * τ / 4))
  have hcongr : HasSum (fun j : ℕ ↦ 2 * ((-1 : ℂ) ^ j *
      cexp (2 * π * I * τ * ((2 * j + 1 : ℂ) ^ 2 / 8)) *
        Complex.sin ((2 * j + 1 : ℂ) * z)))
      (-I * cexp (I * z + π * I * τ / 4) * jacobiTheta₂ (z / π + τ / 2 + 1 / 2) τ) :=
    hpair.congr_fun (jacobiTheta₁_term_eq_jacobiTheta₂_pair z τ)
  rw [jacobiTheta₁_def, ← ((summable_norm_jacobiTheta₁ hτ z).of_norm.hasSum.mul_left 2).unique
    hcongr]

/-- Series expansion of `jacobiTheta₁ z τ` in powers of the modular nome `qParam τ` on
$\mathrm{Im}(\tau) > 0$. -/
theorem jacobiTheta₁_eq_qParam {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₁ z τ = 2 * cexp (2 * π * I * τ / 8) *
      ∑' j : ℕ, (-1 : ℂ) ^ j * qParam τ ^ (j * (j + 1) / 2) *
        Complex.sin ((2 * j + 1 : ℂ) * z) := by
  have hsum := (summable_norm_jacobiTheta₁ hτ z).of_norm.hasSum
  have hterm : ∀ j : ℕ, cexp (2 * π * I * τ / 8) *
      ((-1 : ℂ) ^ j * qParam τ ^ (j * (j + 1) / 2) * Complex.sin ((2 * j + 1 : ℂ) * z)) =
      (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((2 * j + 1 : ℂ) ^ 2 / 8)) *
        Complex.sin ((2 * j + 1 : ℂ) * z) := fun j ↦ by
    rw [odd_sq_div_eight_nat j, show 2 * π * I * τ * (1 / 8 + ((j * (j + 1) / 2 : ℕ) : ℂ)) =
        2 * π * I * τ / 8 + ((j * (j + 1) / 2 : ℕ) : ℂ) * (2 * π * I * τ) by ring,
      Complex.exp_add, Complex.exp_nat_mul, ← qParam_def]; ring
  have hdiv := ((hsum.congr_fun hterm).mul_left (cexp (-(2 * π * I * τ / 8)))).congr_fun fun j ↦ by
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [jacobiTheta₁_def, hdiv.tsum_eq, ← mul_assoc (2 * cexp _), mul_assoc 2 (cexp _) (cexp _),
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

end JacobiTheta₁

/-! ### Bilateral sine series and Jacobi triple product for $\theta_1$ -/

section ProductExpansion

private lemma theta₁_sin_term_eq_jtp_pair (q z : ℂ) (j : ℤ) :
    (-1 : ℂ) ^ j * q ^ (j * (j + 1) / 2) * Complex.sin ((2 * (j : ℂ) + 1) * z) =
      (I / 2 * cexp (-I * z)) *
        (((-1 : ℂ) ^ (-j) * q ^ ((-j) * (-j - 1) / 2) * cexp (2 * I * z) ^ (-j)) +
          ((-1 : ℂ) ^ (j + 1) * q ^ ((j + 1) * (j + 1 - 1) / 2) *
            cexp (2 * I * z) ^ (j + 1))) := by
  have h1 : (-1 : ℂ) ^ (-j) = (-1 : ℂ) ^ j := by
    rw [zpow_neg, inv_eq_iff_eq_inv]
    obtain ⟨m, hm | hm⟩ := Int.even_or_odd' j
    · subst hm; rw [zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, inv_one]
    · subst hm; rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
        one_zpow, one_mul, zpow_one, inv_neg, inv_one]
  have h2 : (-j) * (-j - 1) / 2 = j * (j + 1) / 2 := by congr 1; ring
  have h3 : (j + 1) * (j + 1 - 1) / 2 = j * (j + 1) / 2 := by congr 1; ring
  have hw1 : cexp (-I * z) * cexp (2 * I * z) ^ (-j) = cexp (-((2 * (j : ℂ) + 1) * z) * I) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hw2 : cexp (-I * z) * cexp (2 * I * z) ^ (j + 1) =
      cexp (((2 * (j : ℂ) + 1) * z) * I) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, h2, h3, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, Complex.sin]
  linear_combination (I / 2 * (-1 : ℂ) ^ j * q ^ (j * (j + 1) / 2)) * (-hw1 + hw2)

private lemma summable_theta₁_sin_int {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable fun j : ℤ ↦
      (-1 : ℂ) ^ j * q ^ (j * (j + 1) / 2) * Complex.sin ((2 * (j : ℂ) + 1) * z) := by
  have hjtp := (QCalculus.summable_norm_jacobi_triple_product hq
    (Complex.exp_ne_zero (2 * I * z))).of_norm
  have hneg : Summable fun j : ℤ ↦
      (-1 : ℂ) ^ (-j) * q ^ ((-j) * (-j - 1) / 2) * cexp (2 * I * z) ^ (-j) :=
    hjtp.comp_injective neg_injective
  have hshift : Summable fun j : ℤ ↦
      (-1 : ℂ) ^ (j + 1) * q ^ ((j + 1) * (j + 1 - 1) / 2) * cexp (2 * I * z) ^ (j + 1) :=
    hjtp.comp_injective (add_left_injective 1)
  exact ((hneg.add hshift).mul_left (I / 2 * cexp (-I * z))).congr fun j ↦
    (theta₁_sin_term_eq_jtp_pair q z j).symm

/-- Bilateral symmetry doubling the one-sided triangular sine series for $\lVert q \rVert < 1$. -/
theorem tsum_bilateral_theta₁_sin {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    2 * (∑' j : ℕ, (-1 : ℂ) ^ j * q ^ (j * (j + 1) / 2) * Complex.sin ((2 * j + 1 : ℂ) * z)) =
      ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (j + 1) / 2) * Complex.sin ((2 * (j : ℂ) + 1) * z) := by
  let f : ℤ → ℂ := fun j ↦
    (-1 : ℂ) ^ j * q ^ (j * (j + 1) / 2) * Complex.sin ((2 * (j : ℂ) + 1) * z)
  have hs : Summable f := summable_theta₁_sin_int hq z
  have hpos : ∀ k : ℕ, f (k : ℤ) =
      (-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2) * Complex.sin ((2 * k + 1 : ℂ) * z) := fun k ↦ by
    dsimp only [f]; rw [zpow_natCast, tri_natCast_int, zpow_natCast, Int.cast_natCast]
  have hneg : ∀ k : ℕ, f (-(k + 1 : ℤ)) =
      (-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2) * Complex.sin ((2 * k + 1 : ℂ) * z) := fun k ↦ by
    let m : ℤ := -(k + 1 : ℤ)
    change (-1 : ℂ) ^ m * q ^ (m * (m + 1) / 2) * Complex.sin ((2 * (m : ℂ) + 1) * z) = _
    have hpow : (-1 : ℂ) ^ m = -((-1 : ℂ) ^ k) := by
      dsimp only [m]
      rw [show -(k + 1 : ℤ) = -(k : ℤ) - 1 by omega, zpow_sub₀ (by norm_num), zpow_neg,
        zpow_natCast, zpow_one, div_neg, div_one, ← inv_pow, inv_neg, inv_one]
    have harg : (2 * (m : ℂ) + 1) * z = -((2 * k + 1 : ℂ) * z) := by
      dsimp only [m]; push_cast; ring
    rw [hpow, show m * (m + 1) / 2 = ((k * (k + 1) / 2 : ℕ) : ℤ) from tri_neg_succ_int k,
      zpow_natCast, harg, Complex.sin_neg]; ring
  have hpair : HasSum (fun k : ℕ ↦ f (k : ℤ) + f (-(k + 1 : ℤ))) (∑' j : ℤ, f j) :=
    hs.hasSum.nat_add_neg_add_one
  have hnat : Summable fun k : ℕ ↦
      (-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2) * Complex.sin ((2 * k + 1 : ℂ) * z) :=
    (hs.comp_injective Nat.cast_injective).congr hpos
  change 2 * _ = ∑' j : ℤ, f j
  rw [← ((hnat.hasSum.add hnat.hasSum).congr_fun fun k ↦
      (congrArg₂ (· + ·) (hpos k) (hneg k))).unique hpair, two_mul]

/-- Jacobi triple product evaluation of the bilateral triangular sine series for
$\lVert q \rVert < 1$. -/
theorem tsum_theta₁_sin_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    (∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (j + 1) / 2) * Complex.sin ((2 * (j : ℂ) + 1) * z)) =
      2 * Complex.sin z * TauCeti.qPochhammerInf q q *
        TauCeti.qPochhammerInf (q * cexp (2 * I * z)) q *
        TauCeti.qPochhammerInf (q * cexp (-2 * I * z)) q := by
  have hw : cexp (2 * I * z) ≠ 0 := Complex.exp_ne_zero _
  have hjtp := QCalculus.hasSum_jacobi_triple_product hq hw
  have hneg : HasSum (fun j : ℤ ↦
      (-1 : ℂ) ^ (-j) * q ^ ((-j) * (-j - 1) / 2) * cexp (2 * I * z) ^ (-j))
      (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (cexp (2 * I * z)) q *
        TauCeti.qPochhammerInf (q / cexp (2 * I * z)) q) :=
    (Equiv.neg ℤ).hasSum_iff.mpr hjtp
  have hshift : HasSum (fun j : ℤ ↦
      (-1 : ℂ) ^ (j + 1) * q ^ ((j + 1) * (j + 1 - 1) / 2) * cexp (2 * I * z) ^ (j + 1))
      (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (cexp (2 * I * z)) q *
        TauCeti.qPochhammerInf (q / cexp (2 * I * z)) q) :=
    (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr hjtp
  have hcomb := (((hneg.add hshift).mul_left (I / 2 * cexp (-I * z))).congr_fun
    (theta₁_sin_term_eq_jtp_pair q z)).tsum_eq
  rw [hcomb, show q / cexp (2 * I * z) = q * cexp (-2 * I * z) by
      rw [div_eq_mul_inv, ← Complex.exp_neg]; ring_nf,
    TauCeti.qPochhammerInf_eq_mul_shift hq (cexp (2 * I * z)), mul_comm (cexp (2 * I * z)) q]
  have hsin : I * cexp (-I * z) * (1 - cexp (2 * I * z)) = 2 * Complex.sin z := by
    rw [mul_sub, mul_one, mul_assoc I, ← Complex.exp_add,
      show -I * z + 2 * I * z = z * I by ring, show -I * z = -z * I by ring, Complex.sin]
    ring
  linear_combination (TauCeti.qPochhammerInf q q *
    TauCeti.qPochhammerInf (q * cexp (2 * I * z)) q *
    TauCeti.qPochhammerInf (q * cexp (-2 * I * z)) q) * hsin

/-- Symmetric infinite $q$-Pochhammer product representation of `jacobiTheta₁` on
$\mathrm{Im}(\tau) > 0$. -/
theorem jacobiTheta₁_eq_sin_qPochhammerInf {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₁ z τ = 2 * cexp (2 * π * I * τ / 8) * Complex.sin z *
      TauCeti.qPochhammerInf (qParam τ) (qParam τ) *
      TauCeti.qPochhammerInf (qParam τ * cexp (2 * I * z)) (qParam τ) *
      TauCeti.qPochhammerInf (qParam τ * cexp (-2 * I * z)) (qParam τ) := by
  have hq := qParam_pos_im hτ
  rw [jacobiTheta₁_eq_qParam hτ z, show 2 * cexp (2 * π * I * τ / 8) *
        (∑' j : ℕ, (-1 : ℂ) ^ j * qParam τ ^ (j * (j + 1) / 2) *
          Complex.sin ((2 * j + 1 : ℂ) * z)) =
      cexp (2 * π * I * τ / 8) *
        (2 * ∑' j : ℕ, (-1 : ℂ) ^ j * qParam τ ^ (j * (j + 1) / 2) *
          Complex.sin ((2 * j + 1 : ℂ) * z)) by ring,
    tsum_bilateral_theta₁_sin hq z, tsum_theta₁_sin_eq_qPochhammerInf hq z]
  ring

/-- Asymmetric infinite $q$-Pochhammer product representation of `jacobiTheta₁` on
$\mathrm{Im}(\tau) > 0$. -/
theorem jacobiTheta₁_eq_exp_qPochhammerInf {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₁ z τ = I * cexp (2 * π * I * τ / 8) * cexp (-I * z) *
      TauCeti.qPochhammerInf (qParam τ) (qParam τ) *
      TauCeti.qPochhammerInf (cexp (2 * I * z)) (qParam τ) *
      TauCeti.qPochhammerInf (qParam τ * cexp (-2 * I * z)) (qParam τ) := by
  rw [jacobiTheta₁_eq_sin_qPochhammerInf hτ z,
    TauCeti.qPochhammerInf_eq_mul_shift (qParam_pos_im hτ) (cexp (2 * I * z)),
    mul_comm (cexp (2 * I * z)) (qParam τ)]
  have hsin : I * cexp (-I * z) * (1 - cexp (2 * I * z)) = 2 * Complex.sin z := by
    rw [mul_sub, mul_one, mul_assoc I, ← Complex.exp_add,
      show -I * z + 2 * I * z = z * I by ring, show -I * z = -z * I by ring, Complex.sin]
    ring
  linear_combination -(cexp (2 * π * I * τ / 8) * TauCeti.qPochhammerInf (qParam τ) (qParam τ) *
    TauCeti.qPochhammerInf (qParam τ * cexp (2 * I * z)) (qParam τ) *
    TauCeti.qPochhammerInf (qParam τ * cexp (-2 * I * z)) (qParam τ)) * hsin

end ProductExpansion

/-! ### Eighth-period evaluations, cyclotomic factorization, and $\Gamma_1, \Gamma_2, \Gamma_3$ -/

section EighthEvaluations

/-- Product representation of $\theta_1(\pi / 8 \mid \tau)$ for $\mathrm{Im}(\tau) > 0$. -/
theorem jacobiTheta₁_pi_div_eight {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₁ (π / 8) τ = 2 * cexp (2 * π * I * τ / 8) * Complex.sin (π / 8) *
      TauCeti.qPochhammerInf (qParam τ) (qParam τ) *
      TauCeti.qPochhammerInf (qParam τ * cexp (2 * π * I / 8)) (qParam τ) *
      TauCeti.qPochhammerInf (qParam τ * cexp (-2 * π * I / 8)) (qParam τ) := by
  rw [jacobiTheta₁_eq_sin_qPochhammerInf hτ (π / 8),
    show (2 : ℂ) * I * (π / 8) = 2 * π * I / 8 by ring,
    show (-2 : ℂ) * I * (π / 8) = -2 * π * I / 8 by ring]

/-- Product representation of $\theta_1(2\pi / 8 \mid \tau)$ for $\mathrm{Im}(\tau) > 0$. -/
theorem jacobiTheta₁_two_pi_div_eight {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₁ (2 * π / 8) τ = 2 * cexp (2 * π * I * τ / 8) * Complex.sin (2 * π / 8) *
      TauCeti.qPochhammerInf (qParam τ) (qParam τ) *
      TauCeti.qPochhammerInf (qParam τ * cexp (4 * π * I / 8)) (qParam τ) *
      TauCeti.qPochhammerInf (qParam τ * cexp (-4 * π * I / 8)) (qParam τ) := by
  rw [jacobiTheta₁_eq_sin_qPochhammerInf hτ (2 * π / 8),
    show (2 : ℂ) * I * (2 * π / 8) = 4 * π * I / 8 by ring,
    show (-2 : ℂ) * I * (2 * π / 8) = -4 * π * I / 8 by ring]

/-- Product representation of $\theta_1(3\pi / 8 \mid \tau)$ for $\mathrm{Im}(\tau) > 0$. -/
theorem jacobiTheta₁_three_pi_div_eight {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₁ (3 * π / 8) τ = 2 * cexp (2 * π * I * τ / 8) * Complex.sin (3 * π / 8) *
      TauCeti.qPochhammerInf (qParam τ) (qParam τ) *
      TauCeti.qPochhammerInf (qParam τ * cexp (6 * π * I / 8)) (qParam τ) *
      TauCeti.qPochhammerInf (qParam τ * cexp (-6 * π * I / 8)) (qParam τ) := by
  rw [jacobiTheta₁_eq_sin_qPochhammerInf hτ (3 * π / 8),
    show (2 : ℂ) * I * (3 * π / 8) = 6 * π * I / 8 by ring,
    show (-2 : ℂ) * I * (3 * π / 8) = -6 * π * I / 8 by ring]

/-- Real trigonometric product identity
$\sin(\pi/8) \sin(2\pi/8) \sin(3\pi/8) = 1/4$. -/
theorem sin_pi_div_eight_mul_two_mul_three :
    Real.sin (π / 8) * Real.sin (2 * π / 8) * Real.sin (3 * π / 8) = 1 / 4 := by
  have hcos : Real.sin (3 * π / 8) = Real.cos (π / 8) := by
    rw [show (3 * π / 8 : ℝ) = π / 2 - π / 8 by ring, Real.sin_pi_div_two_sub]
  have h2 : 2 * (Real.sin (π / 8) * Real.cos (π / 8)) = Real.sqrt 2 / 2 := by
    rw [← mul_assoc, ← Real.sin_two_mul, show (2 * (π / 8) : ℝ) = π / 4 by ring,
      Real.sin_pi_div_four]
  rw [hcos, show (2 * π / 8 : ℝ) = π / 4 by ring, Real.sin_pi_div_four,
    show Real.sin (π / 8) * (Real.sqrt 2 / 2) * Real.cos (π / 8) =
      (2 * (Real.sin (π / 8) * Real.cos (π / 8))) * (Real.sqrt 2 / 4) by ring, h2]
  nlinarith [Real.sq_sqrt zero_le_two]

/-- Complex trigonometric product identity
$\sin(\pi/8) \sin(2\pi/8) \sin(3\pi/8) = 1/4$. -/
theorem complex_sin_pi_div_eight_mul_two_mul_three :
    Complex.sin (π / 8) * Complex.sin (2 * π / 8) * Complex.sin (3 * π / 8) = 1 / 4 := by
  have h := congrArg (fun x : ℝ ↦ (x : ℂ)) sin_pi_div_eight_mul_two_mul_three
  push_cast at h
  simpa only [Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    using h

private lemma conj_factor_pair (y : ℂ) (θ : ℝ) :
    (1 - y * cexp ((θ : ℂ) * I)) * (1 - y * cexp (-((θ : ℂ) * I))) =
      1 - 2 * (Real.cos θ : ℂ) * y + y ^ 2 := by
  have hmul : cexp ((θ : ℂ) * I) * cexp (-((θ : ℂ) * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hadd : cexp ((θ : ℂ) * I) + cexp (-((θ : ℂ) * I)) = 2 * (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, show -((θ : ℂ) * I) = -(θ : ℂ) * I by ring]; ring
  calc (1 - y * cexp ((θ : ℂ) * I)) * (1 - y * cexp (-((θ : ℂ) * I)))
      = 1 - (cexp ((θ : ℂ) * I) + cexp (-((θ : ℂ) * I))) * y +
          (cexp ((θ : ℂ) * I) * cexp (-((θ : ℂ) * I))) * y ^ 2 := by ring
    _ = 1 - 2 * (Real.cos θ : ℂ) * y + y ^ 2 := by rw [hadd, hmul]; ring

/-- Factorization of $1 - y^8$ over the eighth roots of unity. -/
theorem eight_roots_unity_factorization (y : ℂ) :
    (1 - y) * (1 - y * cexp (8 * π * I / 8)) * (1 - y * cexp (2 * π * I / 8)) *
      (1 - y * cexp (-2 * π * I / 8)) * (1 - y * cexp (4 * π * I / 8)) *
      (1 - y * cexp (-4 * π * I / 8)) * (1 - y * cexp (6 * π * I / 8)) *
      (1 - y * cexp (-6 * π * I / 8)) = 1 - y ^ 8 := by
  have h8 : cexp (8 * π * I / 8) = -1 := by
    rw [show (8 * π * I / 8 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]
  have hp1 : (1 - y * cexp (2 * π * I / 8)) * (1 - y * cexp (-2 * π * I / 8)) =
      1 - (Real.sqrt 2 : ℂ) * y + y ^ 2 := by
    have h := conj_factor_pair y (π / 4)
    rw [show ((π / 4 : ℝ) : ℂ) * I = 2 * π * I / 8 by push_cast; ring,
      show -(2 * π * I / 8 : ℂ) = -2 * π * I / 8 by ring, Real.cos_pi_div_four] at h
    rw [h]; push_cast; ring
  have hp2 : (1 - y * cexp (4 * π * I / 8)) * (1 - y * cexp (-4 * π * I / 8)) = 1 + y ^ 2 := by
    have h := conj_factor_pair y (π / 2)
    rw [show ((π / 2 : ℝ) : ℂ) * I = 4 * π * I / 8 by push_cast; ring,
      show -(4 * π * I / 8 : ℂ) = -4 * π * I / 8 by ring, Real.cos_pi_div_two] at h
    rw [h]; push_cast; ring
  have hp3 : (1 - y * cexp (6 * π * I / 8)) * (1 - y * cexp (-6 * π * I / 8)) =
      1 + (Real.sqrt 2 : ℂ) * y + y ^ 2 := by
    have h := conj_factor_pair y (3 * π / 4)
    have hc : Real.cos (3 * π / 4) = -(Real.sqrt 2 / 2) := by
      rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
    rw [show ((3 * π / 4 : ℝ) : ℂ) * I = 6 * π * I / 8 by push_cast; ring,
      show -(6 * π * I / 8 : ℂ) = -6 * π * I / 8 by ring, hc] at h
    rw [h]; push_cast; ring
  have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  rw [h8, mul_assoc ((1 - y) * (1 - y * -1)), hp1,
    mul_assoc (((1 - y) * (1 - y * -1)) * (1 - (Real.sqrt 2 : ℂ) * y + y ^ 2)), hp2,
    mul_assoc ((((1 - y) * (1 - y * -1)) * (1 - (Real.sqrt 2 : ℂ) * y + y ^ 2)) * (1 + y ^ 2)),
    hp3]
  linear_combination (y ^ 6 - y ^ 2) * hsq

/-- Product identity
$\theta_1(\pi/8 \mid \tau) \theta_1(2\pi/8 \mid \tau) \theta_1(3\pi/8 \mid \tau) =
2 \eta(\tau)^3 \eta(8\tau) / \eta(2\tau)$ for $\mathrm{Im}(\tau) > 0$. -/
theorem jacobiTheta₁_prod_eight_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₁ (π / 8) τ * jacobiTheta₁ (2 * π / 8) τ * jacobiTheta₁ (3 * π / 8) τ =
      2 * _root_.ModularForm.eta τ ^ 3 * _root_.ModularForm.eta (8 * τ) /
        _root_.ModularForm.eta (2 * τ) := by
  let q : ℂ := qParam τ
  have hq : ‖q‖ < 1 := qParam_pos_im hτ
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one_of_pos hq (by norm_num)
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos two_pos hτ
  have h8τ : 0 < (8 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 8) hτ
  have he4 : cexp (4 * π * I / 8) = I := by
    rw [show (4 * π * I / 8 : ℂ) = π / 2 * I by ring, Complex.exp_pi_div_two_mul_I]
  have hem4 : cexp (-4 * π * I / 8) = -I := by
    rw [show (-4 * π * I / 8 : ℂ) = -(π / 2 * I) by ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I]
  have he6 : cexp (6 * π * I / 8) = -cexp (-2 * π * I / 8) := by
    rw [show (6 * π * I / 8 : ℂ) = -2 * π * I / 8 + π * I by ring, Complex.exp_add,
      Complex.exp_pi_mul_I, mul_neg_one]
  have hem6 : cexp (-6 * π * I / 8) = -cexp (2 * π * I / 8) := by
    rw [show (-6 * π * I / 8 : ℂ) = 2 * π * I / 8 - π * I by ring, Complex.exp_sub,
      Complex.exp_pi_mul_I, div_neg, div_one]
  have hpair1 : TauCeti.qPochhammerInf (q * cexp (2 * π * I / 8)) q *
      TauCeti.qPochhammerInf (q * cexp (-6 * π * I / 8)) q =
      TauCeti.qPochhammerInf (q ^ 2 * I) (q ^ 2) := by
    rw [hem6, mul_neg, ← QCalculus.qPochhammerInf_sq_eq_mul_neg _ hq, mul_pow,
      ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (2 * π * I / 8) = 4 * π * I / 8 by push_cast; ring, he4]
  have hpair2 : TauCeti.qPochhammerInf (q * cexp (-2 * π * I / 8)) q *
      TauCeti.qPochhammerInf (q * cexp (6 * π * I / 8)) q =
      TauCeti.qPochhammerInf (-(q ^ 2 * I)) (q ^ 2) := by
    rw [he6, mul_neg, ← QCalculus.qPochhammerInf_sq_eq_mul_neg _ hq, mul_pow,
      ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (-2 * π * I / 8) = -4 * π * I / 8 by push_cast; ring, hem4, mul_neg]
  have hpair3 : TauCeti.qPochhammerInf (q * cexp (4 * π * I / 8)) q *
      TauCeti.qPochhammerInf (q * cexp (-4 * π * I / 8)) q =
      TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) := by
    rw [he4, hem4, mul_neg, ← QCalculus.qPochhammerInf_sq_eq_mul_neg _ hq, mul_pow, I_sq,
      mul_neg_one]
  have hpair4 : TauCeti.qPochhammerInf (q ^ 2 * I) (q ^ 2) *
      TauCeti.qPochhammerInf (-(q ^ 2 * I)) (q ^ 2) =
      TauCeti.qPochhammerInf (-(q ^ 4)) (q ^ 4) := by
    rw [← QCalculus.qPochhammerInf_sq_eq_mul_neg _ hq2, mul_pow, I_sq]; ring_nf
  have hq8 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
      (TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) * TauCeti.qPochhammerInf (-(q ^ 4)) (q ^ 4)) =
      TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) := by
    rw [← mul_assoc, ← QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq2,
      show (q ^ 2) ^ 2 = q ^ 4 by ring, ← QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 4) hq4,
      show (q ^ 4) ^ 2 = q ^ 8 by ring]
  have hqp2 : cexp (2 * π * I * (2 * τ)) = q ^ 2 := by
    dsimp only [q]; rw [qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hqp8 : cexp (2 * π * I * (8 * τ)) = q ^ 8 := by
    dsimp only [q]; rw [qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [jacobiTheta₁_pi_div_eight hτ, jacobiTheta₁_two_pi_div_eight hτ,
    jacobiTheta₁_three_pi_div_eight hτ, eq_div_iff (eta_ne_zero_of_im_pos h2τ),
    eta_eq_qPochhammerInf hτ, eta_eq_qPochhammerInf h2τ, eta_eq_qPochhammerInf h8τ,
    hqp2, hqp8, ← qParam_def]
  have hprod6 : TauCeti.qPochhammerInf (q * cexp (2 * π * I / 8)) q *
      TauCeti.qPochhammerInf (q * cexp (-2 * π * I / 8)) q *
      TauCeti.qPochhammerInf (q * cexp (4 * π * I / 8)) q *
      TauCeti.qPochhammerInf (q * cexp (-4 * π * I / 8)) q *
      TauCeti.qPochhammerInf (q * cexp (6 * π * I / 8)) q *
      TauCeti.qPochhammerInf (q * cexp (-6 * π * I / 8)) q *
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) = TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) := by
    calc _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          ((TauCeti.qPochhammerInf (q * cexp (4 * π * I / 8)) q *
              TauCeti.qPochhammerInf (q * cexp (-4 * π * I / 8)) q) *
            ((TauCeti.qPochhammerInf (q * cexp (2 * π * I / 8)) q *
                TauCeti.qPochhammerInf (q * cexp (-6 * π * I / 8)) q) *
              (TauCeti.qPochhammerInf (q * cexp (-2 * π * I / 8)) q *
                TauCeti.qPochhammerInf (q * cexp (6 * π * I / 8)) q))) := by ring
      _ = TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) := by rw [hpair1, hpair2, hpair3, hpair4, hq8]
  have hexp : cexp (2 * π * I * τ / 8) ^ 3 * cexp (2 * π * I * (2 * τ) / 24) =
      cexp (2 * π * I * τ / 24) ^ 3 * cexp (2 * π * I * (8 * τ) / 24) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc _ = 8 * (Complex.sin (π / 8) * Complex.sin (2 * π / 8) * Complex.sin (3 * π / 8)) *
        (cexp (2 * π * I * τ / 8) ^ 3 * cexp (2 * π * I * (2 * τ) / 24)) *
        TauCeti.qPochhammerInf q q ^ 3 *
        (TauCeti.qPochhammerInf (q * cexp (2 * π * I / 8)) q *
          TauCeti.qPochhammerInf (q * cexp (-2 * π * I / 8)) q *
          TauCeti.qPochhammerInf (q * cexp (4 * π * I / 8)) q *
          TauCeti.qPochhammerInf (q * cexp (-4 * π * I / 8)) q *
          TauCeti.qPochhammerInf (q * cexp (6 * π * I / 8)) q *
          TauCeti.qPochhammerInf (q * cexp (-6 * π * I / 8)) q *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by dsimp only [q]; ring
    _ = 2 * (cexp (2 * π * I * τ / 24) * TauCeti.qPochhammerInf q q) ^ 3 *
        (cexp (2 * π * I * (8 * τ) / 24) * TauCeti.qPochhammerInf (q ^ 8) (q ^ 8)) := by
      rw [complex_sin_pi_div_eight_mul_two_mul_three, hexp, hprod6]; ring

/-- Algebraic coefficient $\beta_1 = -\sqrt{2}$. -/
noncomputable def beta₁ : ℂ := -(Real.sqrt 2 : ℂ)
/-- Defining value of `beta₁`. -/
theorem beta₁_def : beta₁ = -(Real.sqrt 2 : ℂ) := by rfl
/-- Cosine representation $\beta_1 = -2 \cos(2\pi / 8)$. -/
theorem beta₁_eq_neg_two_cos : beta₁ = -2 * Complex.cos (2 * π / 8) := by
  rw [beta₁_def, show (2 * π / 8 : ℂ) = ((π / 4 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, Real.cos_pi_div_four]; push_cast; ring

/-- Algebraic coefficient $\beta_2 = 0$. -/
def beta₂ : ℂ := 0
/-- Defining value of `beta₂`. -/
theorem beta₂_def : beta₂ = 0 := by rfl
/-- Cosine representation $\beta_2 = -2 \cos(4\pi / 8)$. -/
theorem beta₂_eq_neg_two_cos : beta₂ = -2 * Complex.cos (4 * π / 8) := by
  rw [beta₂_def, show (4 * π / 8 : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, Real.cos_pi_div_two]; simp

/-- Algebraic coefficient $\beta_3 = \sqrt{2}$. -/
noncomputable def beta₃ : ℂ := (Real.sqrt 2 : ℂ)
/-- Defining value of `beta₃`. -/
theorem beta₃_def : beta₃ = (Real.sqrt 2 : ℂ) := by rfl
/-- Cosine representation $\beta_3 = -2 \cos(6\pi / 8)$. -/
theorem beta₃_eq_neg_two_cos : beta₃ = -2 * Complex.cos (6 * π / 8) := by
  have hc : Real.cos (3 * π / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  rw [beta₃_def, show (6 * π / 8 : ℂ) = ((3 * π / 4 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, hc]; push_cast; ring

/-- Infinite quadratic product $\prod_{n = 1}^\infty (1 + \beta q^n + q^{2n})$. -/
noncomputable def gammaProd (β q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 + β * q ^ (n + 1) + q ^ (2 * (n + 1)))
/-- Defining infinite product for `gammaProd`. -/
theorem gammaProd_def (β q : ℂ) :
    gammaProd β q = ∏' n : ℕ, (1 + β * q ^ (n + 1) + q ^ (2 * (n + 1))) := by rfl
@[simp] theorem gammaProd_zero_right (β : ℂ) : gammaProd β 0 = 1 := by
  simp [gammaProd_def]

/-- First octic infinite product $\Gamma_1(q) = \prod_{n = 1}^\infty (1 + \beta_1 q^n + q^{2n})$.
-/
noncomputable def gamma₁ (q : ℂ) : ℂ := gammaProd beta₁ q
/-- Defining relation for `gamma₁`. -/
theorem gamma₁_def (q : ℂ) : gamma₁ q = gammaProd beta₁ q := by rfl
@[simp] theorem gamma₁_zero : gamma₁ 0 = 1 := by simp [gamma₁_def]

/-- Second octic infinite product $\Gamma_2(q) = \prod_{n = 1}^\infty (1 + \beta_2 q^n + q^{2n})$.
-/
noncomputable def gamma₂ (q : ℂ) : ℂ := gammaProd beta₂ q
/-- Defining relation for `gamma₂`. -/
theorem gamma₂_def (q : ℂ) : gamma₂ q = gammaProd beta₂ q := by rfl
@[simp] theorem gamma₂_zero : gamma₂ 0 = 1 := by simp [gamma₂_def]

/-- Third octic infinite product $\Gamma_3(q) = \prod_{n = 1}^\infty (1 + \beta_3 q^n + q^{2n})$.
-/
noncomputable def gamma₃ (q : ℂ) : ℂ := gammaProd beta₃ q
/-- Defining relation for `gamma₃`. -/
theorem gamma₃_def (q : ℂ) : gamma₃ q = gammaProd beta₃ q := by rfl
@[simp] theorem gamma₃_zero : gamma₃ 0 = 1 := by simp [gamma₃_def]

/-- Factorization of `gammaProd (-2 * Complex.cos θ) q` into conjugate $q$-Pochhammer symbols for
$\lVert q \rVert < 1$. -/
theorem gammaProd_neg_two_cos {q : ℂ} (hq : ‖q‖ < 1) (θ : ℂ) :
    gammaProd (-2 * Complex.cos θ) q =
      TauCeti.qPochhammerInf (q * cexp (I * θ)) q *
        TauCeti.qPochhammerInf (q * cexp (-I * θ)) q := by
  have hm1 : Multipliable fun n : ℕ ↦ 1 - q ^ n * (q * cexp (I * θ)) :=
    (TauCeti.multipliable_one_sub_pow_mul hq (cexp (I * θ))).congr fun n ↦ by rw [pow_succ]; ring
  have hm2 : Multipliable fun n : ℕ ↦ 1 - q ^ n * (q * cexp (-I * θ)) :=
    (TauCeti.multipliable_one_sub_pow_mul hq (cexp (-I * θ))).congr fun n ↦ by rw [pow_succ]; ring
  have hterm : ∀ n : ℕ, 1 + (-2 * Complex.cos θ) * q ^ (n + 1) + q ^ (2 * (n + 1)) =
      (1 - q ^ n * (q * cexp (I * θ))) * (1 - q ^ n * (q * cexp (-I * θ))) := fun n ↦ by
    have hexp : cexp (I * θ) * cexp (-I * θ) = 1 := by
      rw [← Complex.exp_add, show I * θ + -I * θ = 0 by ring, Complex.exp_zero]
    have hcos : cexp (I * θ) + cexp (-I * θ) = 2 * Complex.cos θ := by
      rw [Complex.cos, mul_comm I θ, show -I * θ = -θ * I by ring]; ring
    rw [pow_succ, pow_mul' q 2 (n + 1), sq (q ^ (n + 1))]
    linear_combination -((q ^ n * q) * (q ^ n * q)) * hexp + (q ^ n * q) * hcos
  rw [qPochhammerInf_eq_tprod_pow_mul hq, qPochhammerInf_eq_tprod_pow_mul hq, gammaProd_def,
    ← ((hm1.hasProd.mul hm2.hasProd).congr_fun hterm).tprod_eq]

/-- Identification $\Gamma_2(q) = (-q^2; q^2)_\infty$ on the open unit disc $\lVert q \rVert < 1$.
-/
theorem gamma₂_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    gamma₂ q = TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) := by
  rw [gamma₂_def, beta₂_eq_neg_two_cos, gammaProd_neg_two_cos hq,
    show I * (4 * π / 8) = π / 2 * I by ring,
    show -I * (4 * π / 8) = -(π / 2 * I) by ring, Complex.exp_pi_div_two_mul_I,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I, mul_neg,
    ← QCalculus.qPochhammerInf_sq_eq_mul_neg _ hq, mul_pow, I_sq, mul_neg_one]

/-- Eta-quotient formula $\Gamma_2(q(\tau)) = e^{-2 \pi i \tau / 12} \eta(4\tau) / \eta(2\tau)$
for $\mathrm{Im}(\tau) > 0$. -/
theorem gamma₂_qParam_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    gamma₂ (qParam τ) = cexp (-2 * π * I * τ / 12) *
      (_root_.ModularForm.eta (4 * τ) / _root_.ModularForm.eta (2 * τ)) := by
  rw [gamma₂_eq_qPochhammerInf (qParam_pos_im hτ), qParam_def, qPochhammerInf_neg_sq_eq_eta hτ,
    show -(2 * π * I * τ / 12) = -2 * π * I * τ / 12 by ring]

/-- Nonvanishing of `gamma₂ q` on $\lVert q \rVert < 1$. -/
theorem gamma₂_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : gamma₂ q ≠ 0 := by
  rw [gamma₂_eq_qPochhammerInf hq]
  exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_of_pos hq two_ne_zero)
    (by rw [norm_neg]; exact norm_pow_lt_one_of_pos hq two_ne_zero)

private lemma gammaProd_cos_two_z_eq_jacobiTheta₁_div_eta {τ z : ℂ} (hτ : 0 < τ.im)
    (hsin : Complex.sin z ≠ 0) :
    gammaProd (-2 * Complex.cos (2 * z)) (qParam τ) = cexp (-2 * π * I * τ / 12) *
      (jacobiTheta₁ z τ / (2 * _root_.ModularForm.eta τ * Complex.sin z)) := by
  rw [gammaProd_neg_two_cos (qParam_pos_im hτ), mul_div_assoc',
    eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero (eta_ne_zero_of_im_pos hτ)) hsin),
    jacobiTheta₁_eq_sin_qPochhammerInf hτ z, eta_eq_qPochhammerInf hτ, ← qParam_def,
    show I * (2 * z) = 2 * I * z by ring, show -I * (2 * z) = -2 * I * z by ring]
  have hexp : cexp (-2 * π * I * τ / 12) * cexp (2 * π * I * τ / 8) =
      cexp (2 * π * I * τ / 24) := by rw [← Complex.exp_add]; congr 1; ring
  linear_combination -(2 * Complex.sin z * TauCeti.qPochhammerInf (qParam τ) (qParam τ) *
    TauCeti.qPochhammerInf (qParam τ * cexp (2 * I * z)) (qParam τ) *
    TauCeti.qPochhammerInf (qParam τ * cexp (-2 * I * z)) (qParam τ)) * hexp

/-- Expression of $\Gamma_1(q(\tau))$ via $\theta_1(\pi / 8 \mid \tau)$ and $\eta(\tau)$ on
$\mathrm{Im}(\tau) > 0$. -/
theorem gamma₁_eq_jacobiTheta₁_div_eta {τ : ℂ} (hτ : 0 < τ.im) :
    gamma₁ (qParam τ) = cexp (-2 * π * I * τ / 12) *
      (jacobiTheta₁ (π / 8) τ / (2 * _root_.ModularForm.eta τ * Complex.sin (π / 8))) := by
  have hs : Complex.sin (π / 8) ≠ 0 := fun h ↦ by
    have hp := complex_sin_pi_div_eight_mul_two_mul_three; rw [h] at hp; norm_num at hp
  rw [gamma₁_def, beta₁_eq_neg_two_cos, show (2 * π / 8 : ℂ) = 2 * (π / 8) by ring]
  exact gammaProd_cos_two_z_eq_jacobiTheta₁_div_eta hτ hs

/-- Expression of $\Gamma_2(q(\tau))$ via $\theta_1(2\pi / 8 \mid \tau)$ and $\eta(\tau)$ on
$\mathrm{Im}(\tau) > 0$. -/
theorem gamma₂_eq_jacobiTheta₁_div_eta {τ : ℂ} (hτ : 0 < τ.im) :
    gamma₂ (qParam τ) = cexp (-2 * π * I * τ / 12) *
      (jacobiTheta₁ (2 * π / 8) τ /
        (2 * _root_.ModularForm.eta τ * Complex.sin (2 * π / 8))) := by
  have hs : Complex.sin (2 * π / 8) ≠ 0 := fun h ↦ by
    have hp := complex_sin_pi_div_eight_mul_two_mul_three; rw [h] at hp; norm_num at hp
  rw [gamma₂_def, beta₂_eq_neg_two_cos, show (4 * π / 8 : ℂ) = 2 * (2 * π / 8) by ring]
  exact gammaProd_cos_two_z_eq_jacobiTheta₁_div_eta hτ hs

/-- Expression of $\Gamma_3(q(\tau))$ via $\theta_1(3\pi / 8 \mid \tau)$ and $\eta(\tau)$ on
$\mathrm{Im}(\tau) > 0$. -/
theorem gamma₃_eq_jacobiTheta₁_div_eta {τ : ℂ} (hτ : 0 < τ.im) :
    gamma₃ (qParam τ) = cexp (-2 * π * I * τ / 12) *
      (jacobiTheta₁ (3 * π / 8) τ /
        (2 * _root_.ModularForm.eta τ * Complex.sin (3 * π / 8))) := by
  have hs : Complex.sin (3 * π / 8) ≠ 0 := fun h ↦ by
    have hp := complex_sin_pi_div_eight_mul_two_mul_three; rw [h] at hp; norm_num at hp
  rw [gamma₃_def, beta₃_eq_neg_two_cos, show (6 * π / 8 : ℂ) = 2 * (3 * π / 8) by ring]
  exact gammaProd_cos_two_z_eq_jacobiTheta₁_div_eta hτ hs

/-- Triple product identity
$\Gamma_1(q(\tau)) \Gamma_2(q(\tau)) \Gamma_3(q(\tau)) = e^{-2 \pi i \tau / 4}
\eta(8\tau) / \eta(2\tau)$ for $\mathrm{Im}(\tau) > 0$. -/
theorem gamma₁_mul_gamma₂_mul_gamma₃ {τ : ℂ} (hτ : 0 < τ.im) :
    gamma₁ (qParam τ) * gamma₂ (qParam τ) * gamma₃ (qParam τ) =
      cexp (-2 * π * I * τ / 4) *
        (_root_.ModularForm.eta (8 * τ) / _root_.ModularForm.eta (2 * τ)) := by
  have hexp : cexp (-2 * π * I * τ / 12) ^ 3 = cexp (-2 * π * I * τ / 4) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [gamma₁_eq_jacobiTheta₁_div_eta hτ, gamma₂_eq_jacobiTheta₁_div_eta hτ,
    gamma₃_eq_jacobiTheta₁_div_eta hτ]
  calc _ = cexp (-2 * π * I * τ / 12) ^ 3 *
        ((jacobiTheta₁ (π / 8) τ * jacobiTheta₁ (2 * π / 8) τ * jacobiTheta₁ (3 * π / 8) τ) /
          (8 * _root_.ModularForm.eta τ ^ 3 *
            (Complex.sin (π / 8) * Complex.sin (2 * π / 8) * Complex.sin (3 * π / 8)))) := by ring
    _ = cexp (-2 * π * I * τ / 4) *
        (_root_.ModularForm.eta (8 * τ) / _root_.ModularForm.eta (2 * τ)) := by
      rw [hexp, jacobiTheta₁_prod_eight_eq_eta hτ, complex_sin_pi_div_eight_mul_two_mul_three]
      congr 1
      rw [div_div, show _root_.ModularForm.eta (2 * τ) *
            (8 * _root_.ModularForm.eta τ ^ 3 * (1 / 4 : ℂ)) =
          2 * _root_.ModularForm.eta τ ^ 3 * _root_.ModularForm.eta (2 * τ) by ring,
        mul_div_mul_left _ _
          (mul_ne_zero two_ne_zero (pow_ne_zero 3 (eta_ne_zero_of_im_pos hτ)))]

end EighthEvaluations

/-! ### Holomorphic fractional powers on the upper half-plane and imaginary-axis `cpow` bridges -/

section HolomorphicPowers

/-- Principal-branch logarithmic $q$-Pochhammer series
$\sum_{n = 0}^\infty \log(1 - a q^n)$. -/
noncomputable def logQPochhammerInf (a q : ℂ) : ℂ :=
  ∑' n : ℕ, Complex.log (1 - a * q ^ n)
/-- Defining series for `logQPochhammerInf`. -/
theorem logQPochhammerInf_def (a q : ℂ) :
    logQPochhammerInf a q = ∑' n : ℕ, Complex.log (1 - a * q ^ n) := by rfl
@[simp] theorem logQPochhammerInf_zero_left (q : ℂ) : logQPochhammerInf 0 q = 0 := by
  rw [logQPochhammerInf_def]; simp only [zero_mul, sub_zero, Complex.log_one, tsum_zero]

/-- Summability of `logQPochhammerInf a q` when $\lVert q \rVert < 1$. -/
theorem summable_logQPochhammerInf (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ Complex.log (1 - a * q ^ n) := by
  have hg : Summable fun n : ℕ ↦ -(a * q ^ n) :=
    (((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖).of_norm_bounded
      fun n ↦ by rw [norm_neg, norm_mul, norm_pow])
  exact (Complex.summable_log_one_add_of_summable hg).congr fun n ↦ by rw [sub_eq_add_neg]

/-- Exponential identity $\exp(\mathrm{logQPochhammerInf}(a, q)) = (a; q)_\infty$ for
$\lVert a \rVert < 1$ and $\lVert q \rVert < 1$. -/
theorem cexp_logQPochhammerInf {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    cexp (logQPochhammerInf a q) = TauCeti.qPochhammerInf a q := by
  have hne : ∀ n : ℕ, 1 - a * q ^ n ≠ 0 := fun n h ↦ by
    have hlt : ‖a * q ^ n‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha
    have h1 : (1 : ℂ) = a * q ^ n := sub_eq_zero.mp h
    rw [← h1, norm_one] at hlt; exact lt_irrefl 1 hlt
  rw [logQPochhammerInf_def, Complex.cexp_tsum_eq_tprod hne (summable_logQPochhammerInf a hq),
    qPochhammerInf_eq_tprod_pow_mul hq]
  exact tprod_congr fun n ↦ by rw [mul_comm]

private lemma tsum_even_add_odd_complex {f : ℕ → ℂ} (hf : Summable f) :
    (∑' n : ℕ, f n) = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) :=
  (tsum_even_add_odd
    ((hf.comp_injective (mul_right_injective₀ two_ne_zero)).congr fun _ ↦ rfl)
    ((hf.comp_injective (i := fun k ↦ 2 * k + 1) fun _ _ h ↦ by dsimp only at h; omega).congr
      fun _ ↦ rfl)).symm

/-- Even-odd index splitting of `logQPochhammerInf` for $\lVert q \rVert < 1$. -/
theorem logQPochhammerInf_eq_add_even_odd (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    logQPochhammerInf a q =
      logQPochhammerInf a (q ^ 2) + logQPochhammerInf (a * q) (q ^ 2) := by
  rw [logQPochhammerInf_def, logQPochhammerInf_def, logQPochhammerInf_def]
  refine (tsum_even_add_odd_complex (summable_logQPochhammerInf a hq)).trans
    (congrArg₂ (· + ·) ?_ ?_)
  · exact tsum_congr fun k ↦ congrArg Complex.log (by rw [pow_mul])
  · exact tsum_congr fun k ↦ congrArg Complex.log (by rw [pow_add, pow_one, pow_mul]; ring)

/-- Conjugate-sign pairing of `logQPochhammerInf` on the open unit disc $\lVert u \rVert < 1$,
$\lVert q \rVert < 1$. -/
theorem logQPochhammerInf_sq_eq_add_neg {u q : ℂ} (hu : ‖u‖ < 1) (hq : ‖q‖ < 1) :
    logQPochhammerInf (u ^ 2) (q ^ 2) =
      logQPochhammerInf u q + logQPochhammerInf (-u) q := by
  rw [logQPochhammerInf_def, logQPochhammerInf_def, logQPochhammerInf_def]
  refine (tsum_congr fun n ↦ ?_).trans
    ((summable_logQPochhammerInf u hq).tsum_add (summable_logQPochhammerInf (-u) hq))
  let z : ℂ := u * q ^ n
  have hz : ‖z‖ < 1 := by
    dsimp only [z]; rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg u) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hu
  have hre1 : 0 < (1 - z).re := by
    rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm z]
  have hre2 : 0 < (1 + z).re := by
    rw [Complex.add_re, Complex.one_re]; linarith [abs_le.mp (Complex.abs_re_le_norm z)]
  have ha1 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre1)
  have ha2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre2)
  rw [abs_lt] at ha1 ha2
  have h10 : 1 - z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre1; exact lt_irrefl 0 hre1
  have h20 : 1 + z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre2; exact lt_irrefl 0 hre2
  have hmul := (Complex.log_mul_eq_add_log_iff h10 h20).mpr ⟨by linarith, by linarith⟩
  rw [show 1 - u ^ 2 * (q ^ 2) ^ n = (1 - z) * (1 + z) by dsimp only [z]; ring,
    show 1 - -u * q ^ n = 1 + z by dsimp only [z]; ring, hmul]

private lemma logQPochhammerInf_ofReal_eq {a q : ℝ} (ha : |a| < 1) (hq : |q| < 1) :
    ∃ S : ℝ, logQPochhammerInf (a : ℂ) (q : ℂ) = (S : ℂ) ∧
      TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) = ((Real.exp S : ℝ) : ℂ) := by
  have hac : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ha
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have hlog : logQPochhammerInf (a : ℂ) (q : ℂ) =
      ((∑' n : ℕ, Real.log (1 - a * q ^ n) : ℝ) : ℂ) := by
    rw [logQPochhammerInf_def, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    have hlt : |a * q ^ n| < 1 := by
      rw [abs_mul, abs_pow]
      exact (mul_le_of_le_one_right (abs_nonneg a) (pow_le_one₀ (abs_nonneg q) hq.le)).trans_lt ha
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.ofReal_log (by linarith [(abs_lt.mp hlt).2])]
  exact ⟨_, hlog, by rw [← cexp_logQPochhammerInf hac hqc, hlog, Complex.ofReal_exp]⟩

/-- Canonical holomorphic power $\eta(\tau)^\alpha = e^{2 \pi i \alpha \tau / 24}
\exp(\alpha \, \mathrm{logQPochhammerInf}(q(\tau), q(\tau)))$ on $\mathrm{Im}(\tau) > 0$. -/
noncomputable def etaHolPow (α τ : ℂ) : ℂ :=
  cexp (2 * π * I * α * τ / 24 + α * logQPochhammerInf (qParam τ) (qParam τ))
/-- Defining formula for `etaHolPow`. -/
theorem etaHolPow_def (α τ : ℂ) :
    etaHolPow α τ =
      cexp (2 * π * I * α * τ / 24 + α * logQPochhammerInf (qParam τ) (qParam τ)) := by rfl
/-- Nonvanishing of `etaHolPow α τ`. -/
theorem etaHolPow_ne_zero (α τ : ℂ) : etaHolPow α τ ≠ 0 := Complex.exp_ne_zero _
/-- Exponentiation law `(etaHolPow α τ) ^ n = etaHolPow (n * α) τ` for $n \in \mathbb{N}$. -/
theorem etaHolPow_pow (α τ : ℂ) (n : ℕ) : etaHolPow α τ ^ n = etaHolPow (n * α) τ := by
  rw [etaHolPow_def, etaHolPow_def, ← Complex.exp_nat_mul]; congr 1; ring
/-- Unit-exponent identification `etaHolPow 1 τ = ModularForm.eta τ` for $\mathrm{Im}(\tau) > 0$.
-/
theorem etaHolPow_one {τ : ℂ} (hτ : 0 < τ.im) : etaHolPow 1 τ = _root_.ModularForm.eta τ := by
  rw [etaHolPow_def, mul_one, one_mul, Complex.exp_add,
    cexp_logQPochhammerInf (qParam_pos_im hτ) (qParam_pos_im hτ), eta_eq_qPochhammerInf hτ,
    ← qParam_def]
/-- Square of `etaHolPow (1 / 2) τ` equals `ModularForm.eta τ` on $\mathrm{Im}(\tau) > 0$. -/
theorem etaHolPow_half_sq {τ : ℂ} (hτ : 0 < τ.im) :
    etaHolPow (1 / 2) τ ^ 2 = _root_.ModularForm.eta τ := by
  rw [etaHolPow_pow, show (2 : ℕ) * (1 / 2 : ℂ) = 1 by norm_num, etaHolPow_one hτ]
/-- Fourth power of `etaHolPow (1 / 4) τ` equals `ModularForm.eta τ` on $\mathrm{Im}(\tau) > 0$. -/
theorem etaHolPow_quarter_pow_four {τ : ℂ} (hτ : 0 < τ.im) :
    etaHolPow (1 / 4) τ ^ 4 = _root_.ModularForm.eta τ := by
  rw [etaHolPow_pow, show (4 : ℕ) * (1 / 4 : ℂ) = 1 by norm_num, etaHolPow_one hτ]
/-- Fourth power of `etaHolPow (3 / 4) τ` equals `ModularForm.eta τ ^ 3` on
$\mathrm{Im}(\tau) > 0$. -/
theorem etaHolPow_three_quarters_pow_four {τ : ℂ} (hτ : 0 < τ.im) :
    etaHolPow (3 / 4) τ ^ 4 = _root_.ModularForm.eta τ ^ 3 := by
  rw [etaHolPow_pow, show (4 : ℕ) * (3 / 4 : ℂ) = (3 : ℕ) * (1 : ℂ) by norm_num,
    ← etaHolPow_pow 1 τ 3, etaHolPow_one hτ]

/-- Canonical holomorphic square root of $\mathfrak{H}(q(\tau))$ on the upper half-plane
$\mathrm{Im}(\tau) > 0$. -/
noncomputable def ramanujanHSqrt (τ : ℂ) : ℂ :=
  cexp (π * I * τ / 2 + (1 / 2 : ℂ) *
    (logQPochhammerInf (qParam τ) (qParam τ ^ 8) +
      logQPochhammerInf (qParam τ ^ 7) (qParam τ ^ 8) -
      logQPochhammerInf (qParam τ ^ 3) (qParam τ ^ 8) -
      logQPochhammerInf (qParam τ ^ 5) (qParam τ ^ 8)))
/-- Defining formula for `ramanujanHSqrt`. -/
theorem ramanujanHSqrt_def (τ : ℂ) :
    ramanujanHSqrt τ = cexp (π * I * τ / 2 + (1 / 2 : ℂ) *
      (logQPochhammerInf (qParam τ) (qParam τ ^ 8) +
        logQPochhammerInf (qParam τ ^ 7) (qParam τ ^ 8) -
        logQPochhammerInf (qParam τ ^ 3) (qParam τ ^ 8) -
        logQPochhammerInf (qParam τ ^ 5) (qParam τ ^ 8))) := by rfl
/-- Nonvanishing of `ramanujanHSqrt τ`. -/
theorem ramanujanHSqrt_ne_zero (τ : ℂ) : ramanujanHSqrt τ ≠ 0 := Complex.exp_ne_zero _

/-- Square identity `(ramanujanHSqrt τ) ^ 2 = ramanujanH_sq (cexp (π * I * τ))` for
$\mathrm{Im}(\tau) > 0$. -/
theorem ramanujanHSqrt_sq {τ : ℂ} (hτ : 0 < τ.im) :
    ramanujanHSqrt τ ^ 2 = ramanujanH_sq (cexp (π * I * τ)) := by
  let q : ℂ := qParam τ
  have hq : ‖q‖ < 1 := qParam_pos_im hτ
  have hq3 := norm_pow_lt_one_of_pos hq (n := 3) (by norm_num)
  have hq5 := norm_pow_lt_one_of_pos hq (n := 5) (by norm_num)
  have hq7 := norm_pow_lt_one_of_pos hq (n := 7) (by norm_num)
  have hq8 := norm_pow_lt_one_of_pos hq (n := 8) (by norm_num)
  have hs2 : cexp (π * I * τ) ^ 2 = q := by
    dsimp only [q]; rw [qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [ramanujanHSqrt_def, ← Complex.exp_nat_mul,
    show (2 : ℕ) * (π * I * τ / 2 + (1 / 2 : ℂ) *
        (logQPochhammerInf q (q ^ 8) + logQPochhammerInf (q ^ 7) (q ^ 8) -
          logQPochhammerInf (q ^ 3) (q ^ 8) - logQPochhammerInf (q ^ 5) (q ^ 8))) =
      π * I * τ + (logQPochhammerInf q (q ^ 8) + logQPochhammerInf (q ^ 7) (q ^ 8)) -
        (logQPochhammerInf (q ^ 3) (q ^ 8) + logQPochhammerInf (q ^ 5) (q ^ 8)) by
      push_cast; ring,
    Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    cexp_logQPochhammerInf hq hq8, cexp_logQPochhammerInf hq7 hq8,
    cexp_logQPochhammerInf hq3 hq8, cexp_logQPochhammerInf hq5 hq8,
    ramanujanH_sq_def,
    show cexp (π * I * τ) ^ 14 = q ^ 7 by rw [show 14 = 2 * 7 by rfl, pow_mul, hs2],
    show cexp (π * I * τ) ^ 6 = q ^ 3 by rw [show 6 = 2 * 3 by rfl, pow_mul, hs2],
    show cexp (π * I * τ) ^ 10 = q ^ 5 by rw [show 10 = 2 * 5 by rfl, pow_mul, hs2], hs2,
    ramanujanF_eq_qPochhammerInf (by rwa [neg_mul_neg, show q * q ^ 7 = q ^ 8 by ring]),
    ramanujanF_eq_qPochhammerInf (by rwa [neg_mul_neg, show q ^ 3 * q ^ 5 = q ^ 8 by ring]),
    show -q * -(q ^ 7) = q ^ 8 by ring, show -(q ^ 3) * -(q ^ 5) = q ^ 8 by ring]
  simp only [neg_neg]
  field_simp [TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 hq3,
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 hq5,
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 hq8]

/-- Square identity `(ramanujanHSqrt τ) ^ 2 = ramanujanH (qParam τ)` whenever
`qParam τ ^ (1 / 2 : ℂ) = cexp (π * I * τ)`. -/
theorem ramanujanHSqrt_sq_eq_ramanujanH {τ : ℂ} (hτ : 0 < τ.im)
    (hs : qParam τ ^ (1 / 2 : ℂ) = cexp (π * I * τ)) :
    ramanujanHSqrt τ ^ 2 = ramanujanH (qParam τ) := by
  rw [ramanujanHSqrt_sq hτ, ramanujanH_eq_ramanujanH_sq_cpow, hs]

/-- Canonical holomorphic fourth root of $\mathfrak{I}(q(\tau))$ on the upper half-plane
$\mathrm{Im}(\tau) > 0$. -/
noncomputable def ramanujanIFourthRoot (τ : ℂ) : ℂ :=
  cexp ((1 / 4 : ℂ) *
    (logQPochhammerInf (-(qParam τ ^ 2)) (qParam τ ^ 2) -
      logQPochhammerInf (-qParam τ) (qParam τ ^ 2)))
/-- Defining formula for `ramanujanIFourthRoot`. -/
theorem ramanujanIFourthRoot_def (τ : ℂ) :
    ramanujanIFourthRoot τ = cexp ((1 / 4 : ℂ) *
      (logQPochhammerInf (-(qParam τ ^ 2)) (qParam τ ^ 2) -
        logQPochhammerInf (-qParam τ) (qParam τ ^ 2))) := by rfl
/-- Nonvanishing of `ramanujanIFourthRoot τ`. -/
theorem ramanujanIFourthRoot_ne_zero (τ : ℂ) : ramanujanIFourthRoot τ ≠ 0 :=
  Complex.exp_ne_zero _

/-- Fourth-power identity `(ramanujanIFourthRoot τ) ^ 4 = ramanujanI (qParam τ)` for
$\mathrm{Im}(\tau) > 0$. -/
theorem ramanujanIFourthRoot_pow_four {τ : ℂ} (hτ : 0 < τ.im) :
    ramanujanIFourthRoot τ ^ 4 = ramanujanI (qParam τ) := by
  let q : ℂ := qParam τ
  have hq : ‖q‖ < 1 := qParam_pos_im hτ
  have hq2 := norm_pow_lt_one_of_pos hq two_ne_zero
  rw [ramanujanIFourthRoot_def, ← Complex.exp_nat_mul,
    show (4 : ℕ) * ((1 / 4 : ℂ) *
        (logQPochhammerInf (-(q ^ 2)) (q ^ 2) - logQPochhammerInf (-q) (q ^ 2))) =
      logQPochhammerInf (-(q ^ 2)) (q ^ 2) - logQPochhammerInf (-q) (q ^ 2) by push_cast; ring,
    Complex.exp_sub, cexp_logQPochhammerInf (by rwa [norm_neg]) hq2,
    cexp_logQPochhammerInf (by rwa [norm_neg]) hq2, ramanujanI_eq_qPochhammerInf hq]

private lemma qParam_imag_eq_ofReal_exp (t : ℝ) :
    qParam (I * (t : ℂ)) = ((Real.exp (-2 * π * t) : ℝ) : ℂ) := by
  rw [qParam_def, Complex.ofReal_exp]; congr 1
  rw [show 2 * π * I * (I * (t : ℂ)) = (2 * π * t : ℂ) * I ^ 2 by ring, I_sq]; push_cast; ring

private lemma abs_exp_neg_two_pi_lt_one {t : ℝ} (ht : 0 < t) :
    |Real.exp (-2 * π * t)| < 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]

/-- On the imaginary axis $\tau = i t$, `qParam (I * t) ^ α` equals $e^{2 \pi i \alpha (i t)}$. -/
theorem qParam_imag_cpow (t : ℝ) (α : ℂ) :
    qParam (I * (t : ℂ)) ^ α = cexp (2 * π * I * α * (I * (t : ℂ))) := by
  rw [qParam_imag_eq_ofReal_exp, TauCeti.ofReal_exp_cpow]; congr 1
  rw [show 2 * π * I * α * (I * (t : ℂ)) = (2 * π * t : ℂ) * α * I ^ 2 by ring, I_sq]
  push_cast; ring

/-- On the imaginary axis $\tau = i t$, $e^{-3 \pi i (i t) / 16} = q(i t)^{-3/32}$. -/
theorem cexp_neg_three_sixteenth_imag_eq_cpow (t : ℝ) :
    cexp (-3 * π * I * (I * (t : ℂ)) / 16) = qParam (I * (t : ℂ)) ^ (-3 / 32 : ℂ) := by
  rw [qParam_imag_cpow]; congr 1; ring

/-- On the imaginary axis $\tau = i t$, $e^{\pi i (i t)} = q(i t)^{1/2}$. -/
theorem cexp_half_imag_eq_cpow (t : ℝ) :
    cexp (π * I * (I * (t : ℂ))) = qParam (I * (t : ℂ)) ^ (1 / 2 : ℂ) := by
  rw [qParam_imag_cpow]; congr 1; ring

/-- On the positive imaginary axis $\tau = i t$ ($t > 0$), `etaHolPow α (I * t)` coincides with
literal `Complex.cpow` of `ModularForm.eta (I * t)`. -/
theorem etaHolPow_imag_eq_cpow {t : ℝ} (ht : 0 < t) (α : ℂ) :
    etaHolPow α (I * (t : ℂ)) = _root_.ModularForm.eta (I * (t : ℂ)) ^ α := by
  have hτ : 0 < (I * (t : ℂ)).im := by simp [ht]
  have hqr := abs_exp_neg_two_pi_lt_one ht
  obtain ⟨S, hS_log, hS_qp⟩ := logQPochhammerInf_ofReal_eq hqr hqr
  rw [← qParam_imag_eq_ofReal_exp t] at hS_log hS_qp
  have heta : _root_.ModularForm.eta (I * (t : ℂ)) =
      ((Real.exp (-2 * π * t / 24 + S) : ℝ) : ℂ) := by
    rw [eta_eq_qPochhammerInf hτ, ← qParam_def, hS_qp, Real.exp_add, Complex.ofReal_mul]
    refine congrArg (· * _) ?_; rw [Complex.ofReal_exp]; refine congrArg cexp ?_
    rw [show 2 * π * I * (I * (t : ℂ)) / 24 = (2 * π * t / 24 : ℂ) * I ^ 2 by ring, I_sq]
    push_cast; ring
  rw [heta, TauCeti.ofReal_exp_cpow, etaHolPow_def, hS_log]; congr 1
  rw [show 2 * π * I * α * (I * (t : ℂ)) / 24 = (2 * π * t / 24 : ℂ) * α * I ^ 2 by ring, I_sq]
  push_cast; ring

/-- On the positive imaginary axis $\tau = i t$ ($t > 0$) and real exponent $r \in \mathbb{R}$,
`etaHolPow r (I * t)` is a strictly positive real number. -/
theorem etaHolPow_imag_re_pos_and_im_zero {t : ℝ} (ht : 0 < t) (r : ℝ) :
    0 < (etaHolPow (r : ℂ) (I * (t : ℂ))).re ∧ (etaHolPow (r : ℂ) (I * (t : ℂ))).im = 0 := by
  have hqr := abs_exp_neg_two_pi_lt_one ht
  obtain ⟨S, hS_log, _⟩ := logQPochhammerInf_ofReal_eq hqr hqr
  rw [← qParam_imag_eq_ofReal_exp t] at hS_log
  have hval : etaHolPow (r : ℂ) (I * (t : ℂ)) =
      ((Real.exp (r * (-2 * π * t / 24 + S)) : ℝ) : ℂ) := by
    rw [etaHolPow_def, hS_log, Complex.ofReal_exp]; congr 1
    rw [show 2 * π * I * (r : ℂ) * (I * (t : ℂ)) / 24 =
      (2 * π * r * t / 24 : ℂ) * I ^ 2 by ring, I_sq]; push_cast; ring
  rw [hval, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨Real.exp_pos _, rfl⟩

private lemma ramanujanHSqrt_imag_exists_real_exp {t : ℝ} (ht : 0 < t) :
    ∃ R : ℝ, ramanujanHSqrt (I * (t : ℂ)) = ((Real.exp R : ℝ) : ℂ) := by
  let qr : ℝ := Real.exp (-2 * π * t)
  have hqr : |qr| < 1 := abs_exp_neg_two_pi_lt_one ht
  have hqr_pow : ∀ {m : ℕ}, m ≠ 0 → |qr ^ m| < 1 := fun {m} hm ↦ by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg qr) hqr hm
  obtain ⟨S1, hS1, _⟩ := logQPochhammerInf_ofReal_eq hqr (hqr_pow (m := 8) (by norm_num))
  obtain ⟨S7, hS7, _⟩ :=
    logQPochhammerInf_ofReal_eq (hqr_pow (m := 7) (by norm_num)) (hqr_pow (m := 8) (by norm_num))
  obtain ⟨S3, hS3, _⟩ :=
    logQPochhammerInf_ofReal_eq (hqr_pow (m := 3) (by norm_num)) (hqr_pow (m := 8) (by norm_num))
  obtain ⟨S5, hS5, _⟩ :=
    logQPochhammerInf_ofReal_eq (hqr_pow (m := 5) (by norm_num)) (hqr_pow (m := 8) (by norm_num))
  refine ⟨-π * t / 2 + (S1 + S7 - S3 - S5) / 2, ?_⟩
  rw [ramanujanHSqrt_def, qParam_imag_eq_ofReal_exp t]; simp only [← Complex.ofReal_pow]
  rw [hS1, hS7, hS3, hS5, Complex.ofReal_exp]; congr 1
  rw [show π * I * (I * (t : ℂ)) / 2 = (π * t / 2 : ℂ) * I ^ 2 by ring, I_sq]; push_cast; ring

/-- On the positive imaginary axis $\tau = i t$ ($t > 0$), `ramanujanHSqrt (I * t)` coincides with
literal `Complex.cpow` at $1/2$ of `ramanujanH (qParam (I * t))`. -/
theorem ramanujanHSqrt_imag_eq_cpow {t : ℝ} (ht : 0 < t) :
    ramanujanHSqrt (I * (t : ℂ)) = ramanujanH (qParam (I * (t : ℂ))) ^ (1 / 2 : ℂ) := by
  obtain ⟨R, hsqrt⟩ := ramanujanHSqrt_imag_exists_real_exp ht
  have hH : ramanujanH (qParam (I * (t : ℂ))) = ((Real.exp (2 * R) : ℝ) : ℂ) := by
    rw [← ramanujanHSqrt_sq_eq_ramanujanH (by simp [ht]) (cexp_half_imag_eq_cpow t).symm, hsqrt,
      ← Complex.ofReal_pow, ← Real.exp_nat_mul]; push_cast; rfl
  rw [hsqrt, hH, TauCeti.ofReal_exp_cpow, Complex.ofReal_exp]; congr 1; push_cast; ring

/-- On the positive imaginary axis $\tau = i t$ ($t > 0$), `ramanujanHSqrt (I * t)` is a strictly
positive real number. -/
theorem ramanujanHSqrt_imag_re_pos_and_im_zero {t : ℝ} (ht : 0 < t) :
    0 < (ramanujanHSqrt (I * (t : ℂ))).re ∧ (ramanujanHSqrt (I * (t : ℂ))).im = 0 := by
  obtain ⟨R, hsqrt⟩ := ramanujanHSqrt_imag_exists_real_exp ht
  rw [hsqrt, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨Real.exp_pos R, rfl⟩

private lemma ramanujanIFourthRoot_imag_exists_real_exp {t : ℝ} (ht : 0 < t) :
    ∃ R : ℝ, ramanujanIFourthRoot (I * (t : ℂ)) = ((Real.exp R : ℝ) : ℂ) := by
  let qr : ℝ := Real.exp (-2 * π * t)
  have hqr : |qr| < 1 := abs_exp_neg_two_pi_lt_one ht
  have hqr2 : |qr ^ 2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg qr) hqr two_ne_zero
  obtain ⟨S2, hS2, _⟩ := logQPochhammerInf_ofReal_eq (a := -(qr ^ 2)) (by rwa [abs_neg]) hqr2
  obtain ⟨S1, hS1, _⟩ := logQPochhammerInf_ofReal_eq (a := -qr) (by rwa [abs_neg]) hqr2
  refine ⟨(S2 - S1) / 4, ?_⟩
  rw [ramanujanIFourthRoot_def, qParam_imag_eq_ofReal_exp t]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_neg]
  rw [hS2, hS1, Complex.ofReal_exp]; congr 1; push_cast; ring

/-- On the positive imaginary axis $\tau = i t$ ($t > 0$), `ramanujanIFourthRoot (I * t)` coincides
with literal `Complex.cpow` at $1/4$ of `ramanujanI (qParam (I * t))`. -/
theorem ramanujanIFourthRoot_imag_eq_cpow {t : ℝ} (ht : 0 < t) :
    ramanujanIFourthRoot (I * (t : ℂ)) = ramanujanI (qParam (I * (t : ℂ))) ^ (1 / 4 : ℂ) := by
  obtain ⟨R, hroot⟩ := ramanujanIFourthRoot_imag_exists_real_exp ht
  have hI : ramanujanI (qParam (I * (t : ℂ))) = ((Real.exp (4 * R) : ℝ) : ℂ) := by
    rw [← ramanujanIFourthRoot_pow_four (by simp [ht]), hroot, ← Complex.ofReal_pow,
      ← Real.exp_nat_mul]; push_cast; rfl
  rw [hroot, hI, TauCeti.ofReal_exp_cpow, Complex.ofReal_exp]; congr 1; push_cast; ring

/-- On the positive imaginary axis $\tau = i t$ ($t > 0$), `ramanujanIFourthRoot (I * t)` is a
strictly positive real number. -/
theorem ramanujanIFourthRoot_imag_re_pos_and_im_zero {t : ℝ} (ht : 0 < t) :
    0 < (ramanujanIFourthRoot (I * (t : ℂ))).re ∧ (ramanujanIFourthRoot (I * (t : ℂ))).im = 0 := by
  obtain ⟨R, hroot⟩ := ramanujanIFourthRoot_imag_exists_real_exp ht
  rw [hroot, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨Real.exp_pos R, rfl⟩

end HolomorphicPowers

end Papers.arxiv_2603_29284
