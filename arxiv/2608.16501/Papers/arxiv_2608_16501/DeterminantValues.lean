module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, "Symmetry-Fixed Holonomies
   and Spectral Isolation in Two-Cycle Photonic Geometries A Square Parent Manifold for a Qubit
   and a Hexagonal Qutrit Manifold", arXiv:2608.16501 (v1), https://arxiv.org/abs/2608.16501,
   DOI: https://doi.org/10.3390/quantum8030088. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16501.DeterminantResponse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Prod

/-!
# Exact Determinant Values at Symmetry-Fixed Deep Holes and Non-Isotropy at $\tau = 2\mathrm{i}$

This module formalizes the remaining results of Section 3.2 of Michel
Planat's paper *Symmetry-Fixed Holonomies and Spectral Isolation in Two-Cycle Photonic Geometries:
A Square Parent Manifold for a Qubit and a Hexagonal Qutrit Manifold* (`arXiv:2608.16501v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2608_16501.norm_jacobiTheta1_div_eta_squareModulus_half`,
  `Papers.arxiv_2608_16501.zetaDet_squareModulus_half`:
  **Proposition 3.4**:
  $|\vartheta_1((1 - \mathrm{i})/2 \mid \mathrm{i}) / \eta(\mathrm{i})|^2 = 2 e^{\pi/2}$ and
  $D_{\mathrm{i}}(1/2, 1/2) = 2$.
- `Papers.arxiv_2608_16501.norm_jacobiTheta1_div_eta_hexModulus_deepHole`,
  `Papers.arxiv_2608_16501.zetaDet_hexModulus_deepHoles`:
  **Proposition 3.5**:
  $|\vartheta_1((2 - \rho)/3 \mid \rho) / \eta(\rho)|^2 = \sqrt{3}\,e^{\pi\sqrt{3}/9}$ and
  $D_\rho(1/3, 2/3) = D_\rho(2/3, 1/3) = \sqrt{3}$.
- `Papers.arxiv_2608_16501.zetaDet_hexModulus_threeTorsion_equal`,
  `Papers.arxiv_2608_16501.zetaDet_hexModulus_threeTorsion_prod`,
  `Papers.arxiv_2608_16501.zetaDet_hexModulus_zero_third_pow_six`:
  **Remark 3.6**:
  equality of $D_\rho$ across the six non-deep-hole nonzero $3$-torsion points, their common
  sixth power $D_\rho(0, 1/3)^6 = 3$, and the full $3$-torsion product
  $\prod_{P \in E_\rho[3] \setminus \{0\}} D_\rho(P) = 9$.
-/

public section

open Complex Real Filter Topology UpperHalfPlane Matrix
open scoped Real

namespace Papers.arxiv_2608_16501

/-! ### 1. Bridge Between $\vartheta_1(\zeta \mid \tau) / \eta(\tau)$ and $q$-Theta Products -/

private lemma jacobiTheta1_div_eta_eq_qTheta (ζ : ℂ) (τ : ℍ) :
    jacobiTheta1 ζ τ / ModularForm.eta (τ : ℂ) =
      -Complex.I * Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 6 + ζ)) *
        TauCeti.qTheta (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)))
          (Complex.exp (-2 * Real.pi * Complex.I * ζ)) := by
  let q := Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))
  let w := Complex.exp (2 * Real.pi * Complex.I * ζ)
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hmA : Multipliable (fun k : ℕ ↦ 1 - q ^ (k + 1)) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hmB := TauCeti.multipliable_one_sub_pow_mul hq w
  have hmC := TauCeti.multipliable_one_sub_pow_mul hq w⁻¹
  have hprod_ne : (∏' k : ℕ, (1 - q ^ (k + 1))) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_ne_zero hq
  have hexp_ne : Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
  have hw_inv : Complex.exp (-2 * Real.pi * Complex.I * ζ) = w⁻¹ := by
    simp only [w, ← Complex.exp_neg]; congr 1; ring
  have hsplit : (∏' k : ℕ,
      (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ))) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
          2 * Real.pi * Complex.I * ζ)) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) -
          2 * Real.pi * Complex.I * ζ))) =
      (∏' k : ℕ, (1 - q ^ (k + 1))) *
        ∏' k : ℕ, (1 - q ^ (k + 1) * w⁻¹) * (1 - q ^ (k + 1) * w) := by
    have hterm : (fun k : ℕ ↦
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ))) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
            2 * Real.pi * Complex.I * ζ)) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) -
            2 * Real.pi * Complex.I * ζ))) =
        fun k : ℕ ↦ (1 - q ^ (k + 1)) * ((1 - q ^ (k + 1) * w⁻¹) * (1 - q ^ (k + 1) * w)) := by
      ext k
      have h1 : Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ)) = q ^ (k + 1) := by
        simp only [q, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have h2 : Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
          2 * Real.pi * Complex.I * ζ) = q ^ (k + 1) * w := by rw [Complex.exp_add, h1]
      have h3 : Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) -
          2 * Real.pi * Complex.I * ζ) = q ^ (k + 1) * w⁻¹ := by
        rw [sub_eq_add_neg, Complex.exp_add, h1, ← hw_inv]; congr 2; ring
      rw [h1, h2, h3]; ring
    rw [hterm, hmA.tprod_mul (hmC.mul hmB)]
  rw [jacobiTheta1_eq_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod, hsplit,
    TauCeti.qTheta_def, hw_inv, inv_inv]
  change (-Complex.I * Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)) * (1 - w⁻¹) *
      ((∏' k : ℕ, (1 - q ^ (k + 1))) *
        ∏' k : ℕ, (1 - q ^ (k + 1) * w⁻¹) * (1 - q ^ (k + 1) * w))) /
    (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 24) * ∏' k : ℕ, (1 - q ^ (k + 1))) =
    -Complex.I * Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 6 + ζ)) *
      ((1 - w⁻¹) * ∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹) * (1 - q ^ (n + 1) * w))
  have hexp_split : Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)) =
      Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 6 + ζ)) *
        Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 24) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp_split]
  field_simp [hprod_ne, hexp_ne]

private lemma norm_eta_add_int (z : ℂ) (n : ℤ) :
    ‖ModularForm.eta (z + (n : ℂ))‖ = ‖ModularForm.eta z‖ := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod]
  have hexp_q : Complex.exp (2 * Real.pi * Complex.I * (z + (n : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * z) := by
    rw [show 2 * Real.pi * Complex.I * (z + (n : ℂ)) =
      2 * Real.pi * Complex.I * z + (n : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hexp_q]
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  congr 2; simp [Complex.mul_re]

private lemma norm_eta_neg_one_div_sq {z : ℂ} (hz : 0 < z.im) :
    ‖ModularForm.eta (-1 / z)‖ ^ 2 = ‖z‖ * ‖ModularForm.eta z‖ ^ 2 := by
  have h := congrArg (fun c : ℂ ↦ ‖c‖) (TauCeti.ModularForm.eta_neg_one_div_sq hz)
  simpa [norm_pow, norm_mul] using h

/-! ### 2. Square Determinant Value (`prop:square-value`) -/

/-- **Proposition 3.4 (, theta-eta ratio)**: At $\tau = \mathrm{i}$ and
$(u, v) = (1/2, 1/2)$,
$$|\vartheta_1((1 - \mathrm{i})/2 \mid \mathrm{i}) / \eta(\mathrm{i})|^2 = 2 e^{\pi/2}.$$ -/
theorem norm_jacobiTheta1_div_eta_squareModulus_half :
    ‖jacobiTheta1 (holonomyZeta squareModulus (1 / 2) (1 / 2)) squareModulus /
      ModularForm.eta (squareModulus : ℂ)‖ ^ 2 = 2 * Real.exp (Real.pi / 2) := by
  let s : ℂ := Complex.exp (-Real.pi)
  have hs_norm : ‖s‖ = Real.exp (-Real.pi) := by simp [s, Complex.norm_exp]
  have hs_lt : ‖s‖ < 1 := by rw [hs_norm, Real.exp_lt_one_iff]; linarith [Real.pi_pos]
  have hneg_s_lt : ‖-s‖ < 1 := by simpa using hs_lt
  have hpiI_sq : Complex.exp (Real.pi * Complex.I * (squareModulus : ℂ)) = s := by
    simp only [s, squareModulus_def]; congr 1
    calc Real.pi * Complex.I * Complex.I
      _ = Real.pi * (Complex.I * Complex.I) := by ring
      _ = -Real.pi := by rw [Complex.I_mul_I]; ring
  have hq_sq : Complex.exp (2 * Real.pi * Complex.I * (squareModulus : ℂ)) = (-s) ^ 2 := by
    rw [neg_sq]; simp only [s, squareModulus_def, ← Complex.exp_nat_mul]; congr 1
    calc 2 * Real.pi * Complex.I * Complex.I
      _ = 2 * Real.pi * (Complex.I * Complex.I) := by ring
      _ = (2 : ℕ) * -Real.pi := by rw [Complex.I_mul_I]; push_cast; ring
  have hw_inv :
      Complex.exp (-2 * Real.pi * Complex.I * holonomyZeta squareModulus (1 / 2) (1 / 2)) = -s := by
    simp only [s, holonomyZeta_def, squareModulus_def]
    have harg : -2 * Real.pi * Complex.I * ((1 / 2 : ℝ) - (1 / 2 : ℝ) * Complex.I) =
        -Real.pi - Real.pi * Complex.I := by
      push_cast
      calc -2 * (Real.pi : ℂ) * Complex.I * (1 / 2 - 1 / 2 * Complex.I)
        _ = -(Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * (Complex.I * Complex.I) := by ring
        _ = -Real.pi - Real.pi * Complex.I := by rw [Complex.I_mul_I]; ring
    rw [harg, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  have hqTheta_val :
      TauCeti.qTheta ((-s) ^ 2) (-s) = (∏' n : ℕ, (1 + s ^ (2 * n + 1))) ^ 2 := by
    rw [TauCeti.qTheta_sq_self hneg_s_lt]; congr 1
    exact tprod_congr (TauCeti.one_sub_neg_pow_odd s)
  let τ₀ : ℂ := ((squareModulus : ℂ) + 1) / 2
  have hτ₀_im : 0 < τ₀.im := by simp [τ₀, squareModulus_def]
  have hη_half := TauCeti.ModularForm.eta_add_one_div_two
    (τ := (squareModulus : ℂ)) squareModulus.2
  rw [hpiI_sq] at hη_half
  have hη_half_norm :
      ‖ModularForm.eta τ₀‖ ^ 2 =
        Real.exp (Real.pi / 12) * ‖ModularForm.eta (squareModulus : ℂ)‖ ^ 2 *
          ‖∏' n : ℕ, (1 + s ^ (2 * n + 1))‖ ^ 2 := by
    change ‖ModularForm.eta (((squareModulus : ℂ) + 1) / 2)‖ ^ 2 = _
    rw [hη_half]
    simp only [norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
    have hre1 : (2 : ℕ) * (Real.pi * Complex.I / 24).re = 0 := by simp
    have hre2 : (2 : ℕ) * (-(Real.pi * Complex.I * (squareModulus : ℂ) / 24)).re =
        Real.pi / 12 := by
      simp only [squareModulus_def, Nat.cast_ofNat]
      have harg : -(Real.pi * Complex.I * Complex.I / 24) = (Real.pi / 24 : ℝ) := by
        push_cast
        calc -((Real.pi : ℂ) * Complex.I * Complex.I / 24)
          _ = -((Real.pi : ℂ) * (Complex.I * Complex.I) / 24) := by ring
          _ = (Real.pi : ℂ) / 24 := by rw [Complex.I_mul_I]; ring
      rw [harg, Complex.ofReal_re]; ring
    rw [hre1, hre2, Real.exp_zero, one_mul]
  have hneg_inv_τ₀ : -1 / τ₀ = (squareModulus : ℂ) + ((-1 : ℤ) : ℂ) := by
    have hprod : ((squareModulus : ℂ) + ((-1 : ℤ) : ℂ)) * τ₀ = -1 := by
      simp only [τ₀, squareModulus_def, Int.cast_neg, Int.cast_one]
      calc (Complex.I + -1) * ((Complex.I + 1) / 2)
        _ = (Complex.I * Complex.I - 1) / 2 := by ring
        _ = -1 := by rw [Complex.I_mul_I]; norm_num
    have hτ₀_ne : τ₀ ≠ 0 := by
      intro h; have him := congrArg Complex.im h; simp [τ₀, squareModulus_def] at him
    exact div_eq_of_eq_mul hτ₀_ne hprod.symm
  have hη_S := norm_eta_neg_one_div_sq hτ₀_im
  rw [hneg_inv_τ₀, norm_eta_add_int] at hη_S
  have hτ₀_norm_sq : ‖τ₀‖ ^ 2 = 1 / 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [τ₀, squareModulus_def, Complex.normSq_apply]; norm_num
  have hη_ne : ‖ModularForm.eta (squareModulus : ℂ)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (ModularForm.eta_ne_zero squareModulus.2))
  have hprod_sq :
      Real.exp (Real.pi / 12) * ‖∏' n : ℕ, (1 + s ^ (2 * n + 1))‖ ^ 2 = Real.sqrt 2 := by
    have h1 : ‖ModularForm.eta (squareModulus : ℂ)‖ ^ 2 *
        (Real.exp (Real.pi / 12) * ‖∏' n : ℕ, (1 + s ^ (2 * n + 1))‖ ^ 2 * ‖τ₀‖) =
        ‖ModularForm.eta (squareModulus : ℂ)‖ ^ 2 * 1 := by
      calc ‖ModularForm.eta (squareModulus : ℂ)‖ ^ 2 *
            (Real.exp (Real.pi / 12) * ‖∏' n : ℕ, (1 + s ^ (2 * n + 1))‖ ^ 2 * ‖τ₀‖)
        _ = ‖τ₀‖ * (Real.exp (Real.pi / 12) * ‖ModularForm.eta (squareModulus : ℂ)‖ ^ 2 *
              ‖∏' n : ℕ, (1 + s ^ (2 * n + 1))‖ ^ 2) := by ring
        _ = ‖τ₀‖ * ‖ModularForm.eta τ₀‖ ^ 2 := by rw [hη_half_norm]
        _ = ‖ModularForm.eta (squareModulus : ℂ)‖ ^ 2 * 1 := by rw [← hη_S, mul_one]
    have h2 : Real.exp (Real.pi / 12) * ‖∏' n : ℕ, (1 + s ^ (2 * n + 1))‖ ^ 2 * ‖τ₀‖ = 1 :=
      mul_left_cancel₀ hη_ne h1
    have h3 : (Real.exp (Real.pi / 12) * ‖∏' n : ℕ, (1 + s ^ (2 * n + 1))‖ ^ 2) ^ 2 = 2 := by
      have hsq2 := congrArg (fun x : ℝ ↦ x ^ 2) h2
      simp only [mul_pow, one_pow, hτ₀_norm_sq] at hsq2; linarith
    have hnonneg : 0 ≤ Real.exp (Real.pi / 12) * ‖∏' n : ℕ, (1 + s ^ (2 * n + 1))‖ ^ 2 := by
      positivity
    rw [← Real.sqrt_sq hnonneg, h3]
  have hprod_fourth :
      Real.exp (Real.pi / 6) * ‖∏' n : ℕ, (1 + s ^ (2 * n + 1))‖ ^ 4 = 2 := by
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hprod_sq
    rw [Real.sq_sqrt (by norm_num)] at hsq
    calc Real.exp (Real.pi / 6) * ‖∏' n : ℕ, (1 + s ^ (2 * n + 1))‖ ^ 4
      _ = Real.exp ((2 : ℕ) * (Real.pi / 12)) * (‖∏' n : ℕ, (1 + s ^ (2 * n + 1))‖ ^ 2) ^ 2 := by
          rw [← pow_mul]; congr 2; push_cast; ring
      _ = (Real.exp (Real.pi / 12) * ‖∏' n : ℕ, (1 + s ^ (2 * n + 1))‖ ^ 2) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]
      _ = 2 := hsq
  rw [jacobiTheta1_div_eta_eq_qTheta, hq_sq, hw_inv, hqTheta_val]
  simp only [norm_mul, norm_neg, norm_I, one_mul, norm_pow, Complex.norm_exp]
  have hpre_re :
      (2 : ℕ) *
        (Complex.I * Real.pi *
          ((squareModulus : ℂ) / 6 + holonomyZeta squareModulus (1 / 2) (1 / 2))).re =
        2 * Real.pi / 3 := by
    simp only [holonomyZeta_def, squareModulus_def, Nat.cast_ofNat]
    have harg : Complex.I * Real.pi *
        (Complex.I / 6 + ((1 / 2 : ℝ) - (1 / 2 : ℝ) * Complex.I)) =
        (Real.pi / 3 : ℝ) + (Real.pi / 2 : ℝ) * Complex.I := by
      push_cast
      calc Complex.I * (Real.pi : ℂ) * (Complex.I / 6 + (1 / 2 - 1 / 2 * Complex.I))
        _ = -((Real.pi : ℂ) / 3) * (Complex.I * Complex.I) + (Real.pi : ℂ) / 2 * Complex.I := by
            ring
        _ = (Real.pi : ℂ) / 3 + (Real.pi : ℂ) / 2 * Complex.I := by rw [Complex.I_mul_I]; ring
    rw [harg, add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [mul_pow, ← Real.exp_nat_mul, hpre_re]
  calc Real.exp (2 * Real.pi / 3) * (‖∏' n : ℕ, (1 + s ^ (2 * n + 1))‖ ^ 2) ^ 2
    _ = Real.exp (Real.pi / 2) *
          (Real.exp (Real.pi / 6) * ‖∏' n : ℕ, (1 + s ^ (2 * n + 1))‖ ^ 4) := by
        rw [← pow_mul, ← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = Real.exp (Real.pi / 2) * 2 := by rw [hprod_fourth]
    _ = 2 * Real.exp (Real.pi / 2) := mul_comm _ _

/-- **Proposition 3.4**: At the square deep hole $\tau = \mathrm{i}$,
$(u, v) = (1/2, 1/2)$, the normalized zeta determinant equals $D_{\mathrm{i}}(1/2, 1/2) = 2$. -/
theorem zetaDet_squareModulus_half : zetaDet squareModulus (1 / 2) (1 / 2) = 2 := by
  rw [zetaDet_def, norm_jacobiTheta1_div_eta_squareModulus_half]
  simp only [holonomyZeta_im, squareModulus_im]
  have hexp : Real.exp (-2 * Real.pi * (-(1 / 2) * 1) ^ 2 / 1) * Real.exp (Real.pi / 2) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
  calc Real.exp (-2 * Real.pi * (-(1 / 2) * 1) ^ 2 / 1) * (2 * Real.exp (Real.pi / 2))
    _ = 2 * (Real.exp (-2 * Real.pi * (-(1 / 2) * 1) ^ 2 / 1) * Real.exp (Real.pi / 2)) := by ring
    _ = 2 := by rw [hexp, mul_one]

/-! ### 3. Hexagonal Determinant Value (`prop:hex-value`) -/

/-- **Proposition 3.5 (, theta-eta ratio)**: At $\tau = \rho$ and
$(u, v) = (1/3, 2/3)$,
$$|\vartheta_1((2 - \rho)/3 \mid \rho) / \eta(\rho)|^2 = \sqrt{3}\,e^{\pi\sqrt{3}/9}.$$ -/
theorem norm_jacobiTheta1_div_eta_hexModulus_deepHole :
    ‖jacobiTheta1 (holonomyZeta hexModulus (1 / 3) (2 / 3)) hexModulus /
      ModularForm.eta (hexModulus : ℂ)‖ ^ 2 =
      Real.sqrt 3 * Real.exp (Real.pi * Real.sqrt 3 / 9) := by
  let α : ℂ := Complex.exp (-2 * Real.pi * Complex.I * holonomyZeta hexModulus (1 / 3) (2 / 3))
  have hζ_val : holonomyZeta hexModulus (1 / 3) (2 / 3) =
      1 / 2 - Complex.I * (Real.sqrt 3 / 6) := by
    apply Complex.ext
    · simp only [holonomyZeta_re, UpperHalfPlane.coe_re, hexModulus_re]; simp; norm_num
    · simp only [holonomyZeta_im, hexModulus_im]; simp; ring
  have hα_norm : ‖α‖ = Real.exp (-Real.pi * Real.sqrt 3 / 3) := by
    simp only [α, Complex.norm_exp, hζ_val]; congr 1; simp; ring
  have hα_lt : ‖α‖ < 1 := by
    rw [hα_norm, Real.exp_lt_one_iff]
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith [Real.pi_pos]
  have hq_cube : Complex.exp (2 * Real.pi * Complex.I * (hexModulus : ℂ)) = α ^ 3 := by
    simp only [α, ← Complex.exp_nat_mul]
    have harg : 2 * Real.pi * Complex.I * (hexModulus : ℂ) =
        (3 : ℕ) * (-2 * Real.pi * Complex.I * holonomyZeta hexModulus (1 / 3) (2 / 3)) +
          (2 : ℤ) * (2 * Real.pi * Complex.I) := by
      apply Complex.ext <;>
        (simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hexModulus_re, hexModulus_im]; ring)
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let τ₁ : ℂ := 1 / 2 + Complex.I * (Real.sqrt 3 / 6)
  have hτ₁_im : 0 < τ₁.im := by simp [τ₁]
  have hτ₁_exp : Complex.exp (2 * Real.pi * Complex.I * τ₁) = α := by
    simp only [α]
    have harg : 2 * Real.pi * Complex.I * τ₁ =
        -2 * Real.pi * Complex.I * holonomyZeta hexModulus (1 / 3) (2 / 3) +
          (1 : ℤ) * (2 * Real.pi * Complex.I) := by
      apply Complex.ext <;> (simp [τ₁]; ring)
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hneg_inv_τ₁ : -1 / τ₁ = (hexModulus : ℂ) + ((-2 : ℤ) : ℂ) := by
    have hτ₁_ne : τ₁ ≠ 0 := by
      intro h; have him := congrArg Complex.im h; simp at him; linarith
    field_simp [hτ₁_ne]
    apply Complex.ext
    · simp [τ₁, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hexModulus_re, hexModulus_im]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · simp [τ₁, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hexModulus_re, hexModulus_im]; ring
  have hη_S := norm_eta_neg_one_div_sq hτ₁_im
  rw [hneg_inv_τ₁, norm_eta_add_int] at hη_S
  have hτ₁_norm_sq : ‖τ₁‖ ^ 2 = 1 / 3 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [τ₁, Complex.normSq_apply]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hη_τ₁_sq :
      ‖ModularForm.eta τ₁‖ ^ 2 = Real.sqrt 3 * ‖ModularForm.eta (hexModulus : ℂ)‖ ^ 2 := by
    have hτ₁_sqrt : ‖τ₁‖ * Real.sqrt 3 = 1 := by
      have hsq : (‖τ₁‖ * Real.sqrt 3) ^ 2 = 1 := by
        rw [mul_pow, hτ₁_norm_sq, Real.sq_sqrt (by norm_num)]; norm_num
      have hnonneg : 0 ≤ ‖τ₁‖ * Real.sqrt 3 := by positivity
      rw [← Real.sqrt_sq hnonneg, hsq, Real.sqrt_one]
    calc ‖ModularForm.eta τ₁‖ ^ 2
      _ = (‖τ₁‖ * Real.sqrt 3) * ‖ModularForm.eta τ₁‖ ^ 2 := by rw [hτ₁_sqrt, one_mul]
      _ = Real.sqrt 3 * (‖τ₁‖ * ‖ModularForm.eta τ₁‖ ^ 2) := by ring
      _ = Real.sqrt 3 * ‖ModularForm.eta (hexModulus : ℂ)‖ ^ 2 := by rw [← hη_S]
  have hqTheta_rel := congrArg (fun c : ℂ ↦ ‖c‖ ^ 2) (TauCeti.qTheta_pow_three_self_mul hα_lt)
  simp only [norm_mul, mul_pow] at hqTheta_rel
  have hη_hex_rel :
      ‖ModularForm.eta (hexModulus : ℂ)‖ ^ 2 =
        Real.exp (-Real.pi * Real.sqrt 3 / 12) * ‖∏' n : ℕ, (1 - (α ^ 3) ^ (n + 1))‖ ^ 2 := by
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, hq_cube]
    simp only [norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 2; simp [UpperHalfPlane.coe_im, hexModulus_im]; ring
  have hη_τ₁_rel :
      ‖ModularForm.eta τ₁‖ ^ 2 =
        Real.exp (-Real.pi * Real.sqrt 3 / 36) * ‖∏' n : ℕ, (1 - α ^ (n + 1))‖ ^ 2 := by
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, hτ₁_exp]
    simp only [norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 2; simp [τ₁]; ring
  have hα3_lt : ‖α ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hα_lt three_ne_zero
  have hprod_cube_ne : ‖∏' n : ℕ, (1 - (α ^ 3) ^ (n + 1))‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (TauCeti.tprod_one_sub_pow_ne_zero hα3_lt))
  have hqTheta_norm :
      ‖TauCeti.qTheta (α ^ 3) α‖ ^ 2 = Real.sqrt 3 * Real.exp (-Real.pi * Real.sqrt 3 / 18) := by
    have h1 :
        Real.exp (-Real.pi * Real.sqrt 3 / 36) * ‖∏' n : ℕ, (1 - α ^ (n + 1))‖ ^ 2 =
          Real.sqrt 3 * (Real.exp (-Real.pi * Real.sqrt 3 / 12) *
            ‖∏' n : ℕ, (1 - (α ^ 3) ^ (n + 1))‖ ^ 2) := by
      rw [← hη_τ₁_rel, ← hη_hex_rel, hη_τ₁_sq]
    rw [← hqTheta_rel] at h1
    have h3 : Real.exp (-Real.pi * Real.sqrt 3 / 36) * ‖TauCeti.qTheta (α ^ 3) α‖ ^ 2 =
        Real.sqrt 3 * Real.exp (-Real.pi * Real.sqrt 3 / 12) :=
      mul_left_cancel₀ hprod_cube_ne (by linarith :
        ‖∏' n : ℕ, (1 - (α ^ 3) ^ (n + 1))‖ ^ 2 *
          (Real.exp (-Real.pi * Real.sqrt 3 / 36) * ‖TauCeti.qTheta (α ^ 3) α‖ ^ 2) =
        ‖∏' n : ℕ, (1 - (α ^ 3) ^ (n + 1))‖ ^ 2 *
          (Real.sqrt 3 * Real.exp (-Real.pi * Real.sqrt 3 / 12)))
    calc ‖TauCeti.qTheta (α ^ 3) α‖ ^ 2
      _ = Real.exp (Real.pi * Real.sqrt 3 / 36) *
            (Real.exp (-Real.pi * Real.sqrt 3 / 36) * ‖TauCeti.qTheta (α ^ 3) α‖ ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add,
            show Real.pi * Real.sqrt 3 / 36 + -Real.pi * Real.sqrt 3 / 36 = 0 by ring,
            Real.exp_zero, one_mul]
      _ = Real.exp (Real.pi * Real.sqrt 3 / 36) *
            (Real.sqrt 3 * Real.exp (-Real.pi * Real.sqrt 3 / 12)) := by rw [h3]
      _ = Real.sqrt 3 * Real.exp (-Real.pi * Real.sqrt 3 / 18) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [jacobiTheta1_div_eta_eq_qTheta, hq_cube]
  change ‖-Complex.I * Complex.exp (Complex.I * Real.pi *
      ((hexModulus : ℂ) / 6 + holonomyZeta hexModulus (1 / 3) (2 / 3))) *
    TauCeti.qTheta (α ^ 3) α‖ ^ 2 = _
  simp only [norm_mul, norm_neg, norm_I, one_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
  have hpre_re : (2 : ℕ) * (Complex.I * Real.pi *
      ((hexModulus : ℂ) / 6 + holonomyZeta hexModulus (1 / 3) (2 / 3))).re =
      Real.pi * Real.sqrt 3 / 6 := by
    simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hexModulus_re, hexModulus_im]; ring
  rw [hpre_re, hqTheta_norm, mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- **Proposition 3.5**: At either hexagonal deep hole
$(1/3, 2/3)$ or $(2/3, 1/3)$ for $\tau = \rho$, the normalized zeta determinant equals
$$D_\rho(1/3, 2/3) = D_\rho(2/3, 1/3) = \sqrt{3}.$$ -/
theorem zetaDet_hexModulus_deepHoles :
    zetaDet hexModulus (1 / 3) (2 / 3) = Real.sqrt 3 ∧
      zetaDet hexModulus (2 / 3) (1 / 3) = Real.sqrt 3 := by
  have h1 : zetaDet hexModulus (1 / 3) (2 / 3) = Real.sqrt 3 := by
    rw [zetaDet_def, norm_jacobiTheta1_div_eta_hexModulus_deepHole]
    simp only [holonomyZeta_im, hexModulus_im]
    have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hexp :
        Real.exp (-2 * Real.pi * (-(1 / 3) * (Real.sqrt 3 / 2)) ^ 2 / (Real.sqrt 3 / 2)) *
          Real.exp (Real.pi * Real.sqrt 3 / 9) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero using 2; field_simp [hsqrt_ne]; nlinarith
    calc Real.exp (-2 * Real.pi * (-(1 / 3) * (Real.sqrt 3 / 2)) ^ 2 / (Real.sqrt 3 / 2)) *
          (Real.sqrt 3 * Real.exp (Real.pi * Real.sqrt 3 / 9))
      _ = Real.sqrt 3 *
            (Real.exp (-2 * Real.pi * (-(1 / 3) * (Real.sqrt 3 / 2)) ^ 2 / (Real.sqrt 3 / 2)) *
              Real.exp (Real.pi * Real.sqrt 3 / 9)) := by ring
      _ = Real.sqrt 3 := by rw [hexp, mul_one]
  have h2 : zetaDet hexModulus (2 / 3) (1 / 3) = Real.sqrt 3 := by
    have hshift := zetaDet_add_int hexModulus 1 1 (-1 / 3) (-2 / 3)
    have hneg := zetaDet_neg hexModulus (1 / 3) (2 / 3)
    norm_num at hshift hneg
    rw [hshift, hneg, h1]
  exact ⟨h1, h2⟩

/-! ### 4. Distribution Check on Hexagonal Three-Torsion (`rem:hex-value`) -/

/-- **Remark 3.6 (, orbit symmetry)**: The six non-deep-hole nonzero
$3$-torsion points on $\mathbb{R}^2/\mathbb{Z}^2$ all have the same value of $D_\rho$. -/
theorem zetaDet_hexModulus_threeTorsion_equal :
    zetaDet hexModulus 0 (2 / 3) = zetaDet hexModulus 0 (1 / 3) ∧
      zetaDet hexModulus (1 / 3) 0 = zetaDet hexModulus 0 (1 / 3) ∧
      zetaDet hexModulus (2 / 3) 0 = zetaDet hexModulus 0 (1 / 3) ∧
      zetaDet hexModulus (1 / 3) (1 / 3) = zetaDet hexModulus 0 (1 / 3) ∧
      zetaDet hexModulus (2 / 3) (2 / 3) = zetaDet hexModulus 0 (1 / 3) := by
  have h02 : zetaDet hexModulus 0 (2 / 3) = zetaDet hexModulus 0 (1 / 3) := by
    have h := zetaDet_add_int hexModulus 0 1 0 (-1 / 3)
    have hn := zetaDet_neg hexModulus 0 (1 / 3)
    norm_num at h hn
    linarith
  have h22 : zetaDet hexModulus (2 / 3) (2 / 3) = zetaDet hexModulus 0 (1 / 3) := by
    have hrot := zetaDet_rotMat3 ![0, 1 / 3]
    simp only [rotMat3_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one] at hrot
    have hsh := zetaDet_add_int hexModulus 1 1 (-1 / 3) (0 - 1 / 3)
    norm_num at hsh hrot
    linarith
  have h11 : zetaDet hexModulus (1 / 3) (1 / 3) = zetaDet hexModulus 0 (1 / 3) := by
    have hsh := zetaDet_add_int hexModulus 1 1 (-2 / 3) (-2 / 3)
    have hn := zetaDet_neg hexModulus (2 / 3) (2 / 3)
    norm_num at hsh
    linarith
  have h10 : zetaDet hexModulus (1 / 3) 0 = zetaDet hexModulus 0 (1 / 3) := by
    have hrot := zetaDet_rotMat3 ![2 / 3, 2 / 3]
    simp only [rotMat3_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one] at hrot
    have hsh := zetaDet_add_int hexModulus 1 0 (-2 / 3) (2 / 3 - 2 / 3)
    norm_num at hsh hrot
    linarith
  have h20 : zetaDet hexModulus (2 / 3) 0 = zetaDet hexModulus 0 (1 / 3) := by
    have hsh := zetaDet_add_int hexModulus 1 0 (-1 / 3) 0
    have hn := zetaDet_neg hexModulus (1 / 3) 0
    norm_num at hsh hn
    linarith
  exact ⟨h02, h10, h20, h11, h22⟩

private lemma cube_root_unity_identities :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    ω ^ 3 = 1 ∧ ω ^ 2 + ω + 1 = 0 ∧ (ω⁻¹) ^ 2 + ω⁻¹ + 1 = 0 ∧
      (1 - ω⁻¹) * (1 - ω⁻¹ ^ 2) = 3 := by
  intro ω
  have hω3 : ω ^ 3 = 1 := by
    simp only [ω, ← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hω_ne : ω ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    have hre_arg : (2 * Real.pi * Complex.I / 3).re = 0 := by simp
    have him_arg : (2 * Real.pi * Complex.I / 3).im = 2 * Real.pi / 3 := by simp
    rw [Complex.exp_im, hre_arg, him_arg, Real.exp_zero, one_mul, one_im] at him
    have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hcyc : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      calc (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
        _ = 0 := by rw [hω3, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
  have hω_ne0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hcyc_inv : (ω⁻¹) ^ 2 + ω⁻¹ + 1 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hω_ne0)
    calc ω ^ 2 * ((ω⁻¹) ^ 2 + ω⁻¹ + 1)
      _ = (ω * ω⁻¹) ^ 2 + ω * (ω * ω⁻¹) + ω ^ 2 := by ring
      _ = 1 + ω + ω ^ 2 := by rw [mul_inv_cancel₀ hω_ne0]; ring
      _ = ω ^ 2 * 0 := by rw [mul_zero]; linear_combination hcyc
  have hprod3 : (1 - ω⁻¹) * (1 - ω⁻¹ ^ 2) = 3 := by
    calc (1 - ω⁻¹) * (1 - ω⁻¹ ^ 2)
      _ = 1 - ω⁻¹ - (ω⁻¹) ^ 2 + ω⁻¹ * (ω⁻¹) ^ 2 := by ring
      _ = 1 - ((ω⁻¹) ^ 2 + ω⁻¹ + 1) + 1 + (ω ^ 3)⁻¹ := by rw [inv_pow]; ring
      _ = 3 := by rw [hcyc_inv, hω3, inv_one]; norm_num
  exact ⟨hω3, hcyc, hcyc_inv, hprod3⟩

private lemma norm_eta_and_three_mul_sq (τ : ℍ) :
    let q := Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))
    ‖ModularForm.eta (τ : ℂ)‖ ^ 2 =
      Real.exp (-Real.pi * τ.im / 6) * ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ^ 2 ∧
    ‖ModularForm.eta (3 * (τ : ℂ))‖ ^ 2 =
      Real.exp (-Real.pi * τ.im / 2) * ‖∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))‖ ^ 2 := by
  intro q
  have hq3 : Complex.exp (2 * Real.pi * Complex.I * (3 * (τ : ℂ))) = q ^ 3 := by
    simp only [q, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod]
    simp only [q, norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 2; simp [UpperHalfPlane.coe_im]; ring
  · rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, hq3]
    simp only [norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 2; simp [UpperHalfPlane.coe_im]; ring

private lemma qTheta_mul_cubeRoot_prod {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    TauCeti.qTheta q z * TauCeti.qTheta q (z * ω⁻¹) * TauCeti.qTheta q (z * ω⁻¹ ^ 2) =
      TauCeti.qTheta (q ^ 3) (z ^ 3) := by
  intro ω
  obtain ⟨hω3, hcyc, hcyc_inv, _⟩ := cube_root_unity_identities
  have hpoly1 (X : ℂ) : (1 - X) * (1 - X * ω⁻¹) * (1 - X * ω⁻¹ ^ 2) = 1 - X ^ 3 := by
    have hω3_inv : (ω ^ 3)⁻¹ = 1 := by rw [hω3, inv_one]
    calc (1 - X) * (1 - X * ω⁻¹) * (1 - X * ω⁻¹ ^ 2)
      _ = 1 - X * (1 + ω⁻¹ + (ω⁻¹) ^ 2) +
            X ^ 2 * ω⁻¹ * (1 + ω⁻¹ + (ω⁻¹) ^ 2) - X ^ 3 * (ω ^ 3)⁻¹ := by
          rw [inv_pow]; ring
      _ = 1 - X ^ 3 := by
          rw [hω3_inv]
          linear_combination (-X + X ^ 2 * ω⁻¹) * hcyc_inv
  have hpoly2 (X : ℂ) : (1 - X) * (1 - X * ω) * (1 - X * ω ^ 2) = 1 - X ^ 3 := by
    calc (1 - X) * (1 - X * ω) * (1 - X * ω ^ 2)
      _ = 1 - X * (1 + ω + ω ^ 2) + X ^ 2 * ω * (1 + ω + ω ^ 2) - X ^ 3 * ω ^ 3 := by ring
      _ = 1 - X ^ 3 := by linear_combination (-X + X ^ 2 * ω) * hcyc - X ^ 3 * hω3
  have hm0 : Multipliable (fun n : ℕ ↦ (1 - q ^ (n + 1) * z) * (1 - q ^ (n + 1) * z⁻¹)) :=
    (TauCeti.multipliable_one_sub_pow_mul hq z).mul (TauCeti.multipliable_one_sub_pow_mul hq z⁻¹)
  have hm1 : Multipliable
      (fun n : ℕ ↦ (1 - q ^ (n + 1) * (z * ω⁻¹)) * (1 - q ^ (n + 1) * (z * ω⁻¹)⁻¹)) :=
    (TauCeti.multipliable_one_sub_pow_mul hq _).mul (TauCeti.multipliable_one_sub_pow_mul hq _)
  have hm2 : Multipliable
      (fun n : ℕ ↦ (1 - q ^ (n + 1) * (z * ω⁻¹ ^ 2)) * (1 - q ^ (n + 1) * (z * ω⁻¹ ^ 2)⁻¹)) :=
    (TauCeti.multipliable_one_sub_pow_mul hq _).mul (TauCeti.multipliable_one_sub_pow_mul hq _)
  rw [TauCeti.qTheta_def, TauCeti.qTheta_def, TauCeti.qTheta_def, TauCeti.qTheta_def]
  have hlead : (1 - z) * (1 - z * ω⁻¹) * (1 - z * ω⁻¹ ^ 2) = 1 - z ^ 3 := hpoly1 z
  have hprod_eq :
      (∏' n : ℕ, (1 - q ^ (n + 1) * z) * (1 - q ^ (n + 1) * z⁻¹)) *
        (∏' n : ℕ, (1 - q ^ (n + 1) * (z * ω⁻¹)) * (1 - q ^ (n + 1) * (z * ω⁻¹)⁻¹)) *
        (∏' n : ℕ, (1 - q ^ (n + 1) * (z * ω⁻¹ ^ 2)) * (1 - q ^ (n + 1) * (z * ω⁻¹ ^ 2)⁻¹)) =
      ∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1) * z ^ 3) * (1 - (q ^ 3) ^ (n + 1) * (z ^ 3)⁻¹) := by
    rw [← hm0.tprod_mul hm1, ← (hm0.mul hm1).tprod_mul hm2]
    refine tprod_congr fun n ↦ ?_
    have hinv1 : (z * ω⁻¹)⁻¹ = z⁻¹ * ω := by rw [mul_inv, inv_inv]
    have hinv2 : (z * ω⁻¹ ^ 2)⁻¹ = z⁻¹ * ω ^ 2 := by rw [mul_inv, inv_pow, inv_inv]
    rw [hinv1, hinv2]
    calc (1 - q ^ (n + 1) * z) * (1 - q ^ (n + 1) * z⁻¹) *
          ((1 - q ^ (n + 1) * (z * ω⁻¹)) * (1 - q ^ (n + 1) * (z⁻¹ * ω))) *
          ((1 - q ^ (n + 1) * (z * ω⁻¹ ^ 2)) * (1 - q ^ (n + 1) * (z⁻¹ * ω ^ 2)))
      _ = ((1 - q ^ (n + 1) * z) * (1 - (q ^ (n + 1) * z) * ω⁻¹) *
            (1 - (q ^ (n + 1) * z) * ω⁻¹ ^ 2)) *
          ((1 - q ^ (n + 1) * z⁻¹) * (1 - (q ^ (n + 1) * z⁻¹) * ω) *
            (1 - (q ^ (n + 1) * z⁻¹) * ω ^ 2)) := by ring
      _ = (1 - (q ^ (n + 1) * z) ^ 3) * (1 - (q ^ (n + 1) * z⁻¹) ^ 3) := by
          rw [hpoly1, hpoly2]
      _ = (1 - (q ^ 3) ^ (n + 1) * z ^ 3) * (1 - (q ^ 3) ^ (n + 1) * (z ^ 3)⁻¹) := by
          rw [mul_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (n + 1) 3]
  calc (1 - z) * (∏' n : ℕ, (1 - q ^ (n + 1) * z) * (1 - q ^ (n + 1) * z⁻¹)) *
        ((1 - z * ω⁻¹) *
          ∏' n : ℕ, (1 - q ^ (n + 1) * (z * ω⁻¹)) * (1 - q ^ (n + 1) * (z * ω⁻¹)⁻¹)) *
        ((1 - z * ω⁻¹ ^ 2) *
          ∏' n : ℕ, (1 - q ^ (n + 1) * (z * ω⁻¹ ^ 2)) * (1 - q ^ (n + 1) * (z * ω⁻¹ ^ 2)⁻¹))
    _ = ((1 - z) * (1 - z * ω⁻¹) * (1 - z * ω⁻¹ ^ 2)) *
          ((∏' n : ℕ, (1 - q ^ (n + 1) * z) * (1 - q ^ (n + 1) * z⁻¹)) *
            (∏' n : ℕ, (1 - q ^ (n + 1) * (z * ω⁻¹)) * (1 - q ^ (n + 1) * (z * ω⁻¹)⁻¹)) *
            (∏' n : ℕ, (1 - q ^ (n + 1) * (z * ω⁻¹ ^ 2)) *
              (1 - q ^ (n + 1) * (z * ω⁻¹ ^ 2)⁻¹))) := by ring
    _ = (1 - z ^ 3) *
          ∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1) * z ^ 3) * (1 - (q ^ 3) ^ (n + 1) * (z ^ 3)⁻¹) := by
        rw [hlead, hprod_eq]

private lemma zetaDet_zero_third_prod (τ : ℍ) :
    zetaDet τ 0 (1 / 3) * zetaDet τ 0 (2 / 3) =
      9 * (‖ModularForm.eta (3 * (τ : ℂ))‖ / ‖ModularForm.eta (τ : ℂ)‖) ^ 4 := by
  let q := Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))
  let ω := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  obtain ⟨_, _, hcyc_inv, hprod3⟩ := cube_root_unity_identities
  have hcyc_inv2 : (ω⁻¹ ^ 2) ^ 2 + ω⁻¹ ^ 2 + 1 = 0 := by
    calc (ω⁻¹ ^ 2) ^ 2 + ω⁻¹ ^ 2 + 1
      _ = ((ω⁻¹) ^ 2 + ω⁻¹ + 1) * ((ω⁻¹) ^ 2 - ω⁻¹ + 1) := by ring
      _ = 0 := by rw [hcyc_inv, zero_mul]
  have hw1 : Complex.exp (-2 * Real.pi * Complex.I * holonomyZeta τ 0 (1 / 3)) = ω⁻¹ := by
    simp only [ω, holonomyZeta_def, ofReal_zero, zero_mul, sub_zero, ← Complex.exp_neg]
    congr 1; push_cast; ring
  have hw2 : Complex.exp (-2 * Real.pi * Complex.I * holonomyZeta τ 0 (2 / 3)) = ω⁻¹ ^ 2 := by
    simp only [ω, holonomyZeta_def, ofReal_zero, zero_mul, sub_zero, ← Complex.exp_neg,
      ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hrel1 := TauCeti.qTheta_mul_tprod_of_sq_add_add_one_eq_zero hq hcyc_inv
  have hrel2 := TauCeti.qTheta_mul_tprod_of_sq_add_add_one_eq_zero hq hcyc_inv2
  have hprod_mul :
      (TauCeti.qTheta q ω⁻¹ * TauCeti.qTheta q (ω⁻¹ ^ 2)) *
        (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 =
        3 * (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) ^ 2 := by
    calc (TauCeti.qTheta q ω⁻¹ * TauCeti.qTheta q (ω⁻¹ ^ 2)) *
          (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2
      _ = (TauCeti.qTheta q ω⁻¹ * ∏' n : ℕ, (1 - q ^ (n + 1))) *
            (TauCeti.qTheta q (ω⁻¹ ^ 2) * ∏' n : ℕ, (1 - q ^ (n + 1))) := by ring
      _ = ((1 - ω⁻¹) * ∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) *
            ((1 - ω⁻¹ ^ 2) * ∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) := by rw [hrel1, hrel2]
      _ = ((1 - ω⁻¹) * (1 - ω⁻¹ ^ 2)) * (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) ^ 2 := by ring
      _ = 3 * (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) ^ 2 := by rw [hprod3]
  obtain ⟨hη1, hη3⟩ := norm_eta_and_three_mul_sq τ
  have hnorm_prod := congrArg (fun c : ℂ ↦ ‖c‖ ^ 2) hprod_mul
  simp only [norm_mul, norm_pow, mul_pow, Complex.norm_ofNat, inv_pow] at hnorm_prod
  norm_num at hnorm_prod
  have hη1_ne : ‖ModularForm.eta (τ : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (ModularForm.eta_ne_zero τ.2)
  have hprod1_ne : ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (TauCeti.tprod_one_sub_pow_ne_zero hq)
  have hratio_tprod :
      (‖∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))‖ / ‖∏' n : ℕ, (1 - q ^ (n + 1))‖) ^ 4 =
        Real.exp (2 * Real.pi * τ.im / 3) *
          (‖ModularForm.eta (3 * (τ : ℂ))‖ / ‖ModularForm.eta (τ : ℂ)‖) ^ 4 := by
    apply mul_right_cancel₀ (pow_ne_zero 4 hprod1_ne)
    apply mul_right_cancel₀ (pow_ne_zero 4 hη1_ne)
    have hη1_4 : ‖ModularForm.eta (τ : ℂ)‖ ^ 4 =
        Real.exp (-Real.pi * τ.im / 3) * ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ^ 4 := by
      calc ‖ModularForm.eta (τ : ℂ)‖ ^ 4
        _ = (‖ModularForm.eta (τ : ℂ)‖ ^ 2) ^ 2 := by ring
        _ = Real.exp (-Real.pi * τ.im / 3) * ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ^ 4 := by
            rw [hη1, mul_pow, ← Real.exp_nat_mul, ← pow_mul]; congr 2; push_cast; ring
    have hη3_4 : ‖ModularForm.eta (3 * (τ : ℂ))‖ ^ 4 =
        Real.exp (-Real.pi * τ.im) * ‖∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))‖ ^ 4 := by
      calc ‖ModularForm.eta (3 * (τ : ℂ))‖ ^ 4
        _ = (‖ModularForm.eta (3 * (τ : ℂ))‖ ^ 2) ^ 2 := by ring
        _ = Real.exp (-Real.pi * τ.im) * ‖∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))‖ ^ 4 := by
            rw [hη3, mul_pow, ← Real.exp_nat_mul, ← pow_mul]; congr 2; push_cast; ring
    have hreassoc :
        Real.exp (2 * Real.pi * τ.im / 3) *
            (‖ModularForm.eta (3 * (τ : ℂ))‖ ^ 4 / ‖ModularForm.eta (τ : ℂ)‖ ^ 4) *
            ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ^ 4 *
            ‖ModularForm.eta (τ : ℂ)‖ ^ 4 =
          Real.exp (2 * Real.pi * τ.im / 3) *
            ((‖ModularForm.eta (3 * (τ : ℂ))‖ ^ 4 / ‖ModularForm.eta (τ : ℂ)‖ ^ 4 *
              ‖ModularForm.eta (τ : ℂ)‖ ^ 4) *
              ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ^ 4) := by ring
    rw [div_pow, div_pow, div_mul_cancel₀ _ (pow_ne_zero 4 hprod1_ne), hreassoc,
      div_mul_cancel₀ _ (pow_ne_zero 4 hη1_ne), hη1_4, hη3_4]
    calc ‖∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))‖ ^ 4 *
          (Real.exp (-Real.pi * τ.im / 3) * ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ^ 4)
      _ = Real.exp (-Real.pi * τ.im / 3) *
            ‖∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))‖ ^ 4 * ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ^ 4 := by ring
      _ = (Real.exp (2 * Real.pi * τ.im / 3) * Real.exp (-Real.pi * τ.im)) *
            ‖∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))‖ ^ 4 * ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ^ 4 := by
          congr 2; rw [← Real.exp_add]; congr 1; ring
      _ = _ := by ring
  have hqTheta_ratio :
      ‖TauCeti.qTheta q ω⁻¹‖ ^ 2 * ‖TauCeti.qTheta q (ω⁻¹ ^ 2)‖ ^ 2 =
        9 * Real.exp (2 * Real.pi * τ.im / 3) *
          (‖ModularForm.eta (3 * (τ : ℂ))‖ / ‖ModularForm.eta (τ : ℂ)‖) ^ 4 := by
    have hnorm_prod' :
        ‖TauCeti.qTheta q ω⁻¹‖ ^ 2 * ‖TauCeti.qTheta q (ω⁻¹ ^ 2)‖ ^ 2 *
          ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ^ 4 =
          9 * ‖∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))‖ ^ 4 := by
      calc ‖TauCeti.qTheta q ω⁻¹‖ ^ 2 * ‖TauCeti.qTheta q (ω⁻¹ ^ 2)‖ ^ 2 *
            ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ^ 4
        _ = ‖TauCeti.qTheta q ω⁻¹‖ ^ 2 * ‖TauCeti.qTheta q (ω ^ 2)⁻¹‖ ^ 2 *
              (‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ^ 2) ^ 2 := by rw [inv_pow]; ring
        _ = 9 * (‖∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))‖ ^ 2) ^ 2 := hnorm_prod
        _ = 9 * ‖∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))‖ ^ 4 := by ring
    have h1 : ‖TauCeti.qTheta q ω⁻¹‖ ^ 2 * ‖TauCeti.qTheta q (ω⁻¹ ^ 2)‖ ^ 2 =
        9 * (‖∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))‖ / ‖∏' n : ℕ, (1 - q ^ (n + 1))‖) ^ 4 := by
      apply mul_right_cancel₀ (pow_ne_zero 4 hprod1_ne)
      rw [hnorm_prod', div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 4 hprod1_ne)]
    rw [h1, hratio_tprod]; ring
  rw [zetaDet_def, zetaDet_def, jacobiTheta1_div_eta_eq_qTheta, jacobiTheta1_div_eta_eq_qTheta,
    hw1, hw2]
  simp only [holonomyZeta_im, neg_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_div, Real.exp_zero, one_mul, norm_mul, norm_neg, norm_I, mul_pow,
    Complex.norm_exp, ← Real.exp_nat_mul]
  have hpre1 :
      (2 : ℕ) * (Complex.I * Real.pi * ((τ : ℂ) / 6 + holonomyZeta τ 0 (1 / 3))).re =
        -Real.pi * τ.im / 3 := by
    simp [holonomyZeta_def, UpperHalfPlane.coe_im]; ring
  have hpre2 :
      (2 : ℕ) * (Complex.I * Real.pi * ((τ : ℂ) / 6 + holonomyZeta τ 0 (2 / 3))).re =
        -Real.pi * τ.im / 3 := by
    simp [holonomyZeta_def, UpperHalfPlane.coe_im]; ring
  rw [hpre1, hpre2]
  calc Real.exp (-Real.pi * τ.im / 3) * ‖TauCeti.qTheta q ω⁻¹‖ ^ 2 *
        (Real.exp (-Real.pi * τ.im / 3) * ‖TauCeti.qTheta q (ω⁻¹ ^ 2)‖ ^ 2)
    _ = (Real.exp (-Real.pi * τ.im / 3) * Real.exp (-Real.pi * τ.im / 3)) *
          (‖TauCeti.qTheta q ω⁻¹‖ ^ 2 * ‖TauCeti.qTheta q (ω⁻¹ ^ 2)‖ ^ 2) := by ring
    _ = Real.exp (-2 * Real.pi * τ.im / 3) *
          (‖TauCeti.qTheta q ω⁻¹‖ ^ 2 * ‖TauCeti.qTheta q (ω⁻¹ ^ 2)‖ ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring
    _ = 9 * (Real.exp (-2 * Real.pi * τ.im / 3) * Real.exp (2 * Real.pi * τ.im / 3)) *
          (‖ModularForm.eta (3 * (τ : ℂ))‖ / ‖ModularForm.eta (τ : ℂ)‖) ^ 4 := by
        rw [hqTheta_ratio]; ring
    _ = 9 * (‖ModularForm.eta (3 * (τ : ℂ))‖ / ‖ModularForm.eta (τ : ℂ)‖) ^ 4 := by
        rw [← Real.exp_add]
        have h0 : -2 * Real.pi * τ.im / 3 + 2 * Real.pi * τ.im / 3 = 0 := by ring
        rw [h0, Real.exp_zero, mul_one]

private lemma zetaDet_third_row_prod (τ : ℍ) :
    zetaDet τ (1 / 3) 0 * zetaDet τ (1 / 3) (1 / 3) * zetaDet τ (1 / 3) (2 / 3) =
      (‖ModularForm.eta (τ : ℂ)‖ / ‖ModularForm.eta (3 * (τ : ℂ))‖) ^ 2 := by
  let q := Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))
  let z := Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 3)
  let ω := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hz_cube : z ^ 3 = q := by
    simp only [z, q, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hw0 : Complex.exp (-2 * Real.pi * Complex.I * holonomyZeta τ (1 / 3) 0) = z := by
    simp only [z, holonomyZeta_def]; congr 1; push_cast; ring
  have hw1 : Complex.exp (-2 * Real.pi * Complex.I * holonomyZeta τ (1 / 3) (1 / 3)) = z * ω⁻¹ := by
    simp only [z, ω, holonomyZeta_def, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hw2 :
      Complex.exp (-2 * Real.pi * Complex.I * holonomyZeta τ (1 / 3) (2 / 3)) = z * ω⁻¹ ^ 2 := by
    simp only [z, ω, holonomyZeta_def, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hcube_prod := qTheta_mul_cubeRoot_prod hq z
  dsimp only at hcube_prod
  change TauCeti.qTheta q z * TauCeti.qTheta q (z * ω⁻¹) * TauCeti.qTheta q (z * ω⁻¹ ^ 2) =
    TauCeti.qTheta (q ^ 3) (z ^ 3) at hcube_prod
  rw [hz_cube] at hcube_prod
  have hqTheta_rel := TauCeti.qTheta_pow_three_self_mul hq
  rw [← hcube_prod] at hqTheta_rel
  have hnorm_rel := congrArg (fun c : ℂ ↦ ‖c‖ ^ 2) hqTheta_rel
  simp only [norm_mul, mul_pow] at hnorm_rel
  obtain ⟨hη1, hη3⟩ := norm_eta_and_three_mul_sq τ
  have hη3_ne : ‖ModularForm.eta (3 * (τ : ℂ))‖ ^ 2 ≠ 0 := by
    have h3im : 0 < (3 * (τ : ℂ)).im := by simp [τ.im_pos]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (ModularForm.eta_ne_zero h3im))
  have hpre_re (v : ℝ) :
      (2 : ℕ) * (Complex.I * Real.pi * ((τ : ℂ) / 6 + holonomyZeta τ (1 / 3) v)).re =
        Real.pi * τ.im / 3 := by
    simp [holonomyZeta_def, UpperHalfPlane.coe_im]; ring
  have hgauss :
      -2 * Real.pi * (holonomyZeta τ (1 / 3) 0).im ^ 2 / τ.im = -2 * Real.pi * τ.im / 9 ∧
      -2 * Real.pi * (holonomyZeta τ (1 / 3) (1 / 3)).im ^ 2 / τ.im = -2 * Real.pi * τ.im / 9 ∧
      -2 * Real.pi * (holonomyZeta τ (1 / 3) (2 / 3)).im ^ 2 / τ.im = -2 * Real.pi * τ.im / 9 := by
    have hy : τ.im ≠ 0 := τ.im_pos.ne'
    simp only [holonomyZeta_im]
    refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hy]; ring)
  rw [zetaDet_def, zetaDet_def, zetaDet_def,
    jacobiTheta1_div_eta_eq_qTheta, jacobiTheta1_div_eta_eq_qTheta, jacobiTheta1_div_eta_eq_qTheta,
    hw0, hw1, hw2, hgauss.1, hgauss.2.1, hgauss.2.2]
  simp only [norm_mul, norm_neg, norm_I, one_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul,
    hpre_re]
  apply mul_right_cancel₀ hη3_ne
  calc Real.exp (-2 * Real.pi * τ.im / 9) *
          (Real.exp (Real.pi * τ.im / 3) * ‖TauCeti.qTheta q z‖ ^ 2) *
        (Real.exp (-2 * Real.pi * τ.im / 9) *
          (Real.exp (Real.pi * τ.im / 3) * ‖TauCeti.qTheta q (z * ω⁻¹)‖ ^ 2)) *
        (Real.exp (-2 * Real.pi * τ.im / 9) *
          (Real.exp (Real.pi * τ.im / 3) * ‖TauCeti.qTheta q (z * ω⁻¹ ^ 2)‖ ^ 2)) *
        ‖ModularForm.eta (3 * (τ : ℂ))‖ ^ 2
    _ = (Real.exp (-2 * Real.pi * τ.im / 9) * Real.exp (-2 * Real.pi * τ.im / 9) *
          Real.exp (-2 * Real.pi * τ.im / 9) * Real.exp (Real.pi * τ.im / 3) *
          Real.exp (Real.pi * τ.im / 3) * Real.exp (Real.pi * τ.im / 3) *
          Real.exp (-Real.pi * τ.im / 2)) *
        (‖TauCeti.qTheta q z‖ ^ 2 * ‖TauCeti.qTheta q (z * ω⁻¹)‖ ^ 2 *
          ‖TauCeti.qTheta q (z * ω⁻¹ ^ 2)‖ ^ 2 * ‖∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))‖ ^ 2) := by
        rw [hη3]; ring
    _ = Real.exp (-Real.pi * τ.im / 6) * ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ^ 2 := by
        rw [hnorm_rel, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
    _ = ‖ModularForm.eta (τ : ℂ)‖ ^ 2 := hη1.symm
    _ = (‖ModularForm.eta (τ : ℂ)‖ / ‖ModularForm.eta (3 * (τ : ℂ))‖) ^ 2 *
          ‖ModularForm.eta (3 * (τ : ℂ))‖ ^ 2 := by
        rw [div_pow, div_mul_cancel₀ _ hη3_ne]

private lemma zetaDet_two_thirds_row_prod (τ : ℍ) :
    zetaDet τ (2 / 3) 0 * zetaDet τ (2 / 3) (1 / 3) * zetaDet τ (2 / 3) (2 / 3) =
      (‖ModularForm.eta (τ : ℂ)‖ / ‖ModularForm.eta (3 * (τ : ℂ))‖) ^ 2 := by
  have h0 : zetaDet τ (2 / 3) 0 = zetaDet τ (1 / 3) 0 := by
    have hsh := zetaDet_add_int τ 1 0 (-1 / 3) 0
    have hn := zetaDet_neg τ (1 / 3) 0
    norm_num at hsh hn; linarith
  have h1 : zetaDet τ (2 / 3) (1 / 3) = zetaDet τ (1 / 3) (2 / 3) := by
    have hsh := zetaDet_add_int τ 1 1 (-1 / 3) (-2 / 3)
    have hn := zetaDet_neg τ (1 / 3) (2 / 3)
    norm_num at hsh hn; linarith
  have h2 : zetaDet τ (2 / 3) (2 / 3) = zetaDet τ (1 / 3) (1 / 3) := by
    have hsh := zetaDet_add_int τ 1 1 (-1 / 3) (-1 / 3)
    have hn := zetaDet_neg τ (1 / 3) (1 / 3)
    norm_num at hsh hn; linarith
  rw [h0, h1, h2, ← zetaDet_third_row_prod τ]; ring

private lemma threeTorsion_prod_expand :
    (∏ p ∈ (Finset.univ.erase (0 : Fin 3 × Fin 3)),
      zetaDet hexModulus ((p.1.val : ℝ) / 3) ((p.2.val : ℝ) / 3)) =
      zetaDet hexModulus 0 (1 / 3) * (zetaDet hexModulus 0 (2 / 3) *
        (zetaDet hexModulus (1 / 3) 0 * (zetaDet hexModulus (1 / 3) (1 / 3) *
          (zetaDet hexModulus (1 / 3) (2 / 3) * (zetaDet hexModulus (2 / 3) 0 *
            (zetaDet hexModulus (2 / 3) (1 / 3) * zetaDet hexModulus (2 / 3) (2 / 3))))))) := by
  have herase :
      Finset.univ.erase (0 : Fin 3 × Fin 3) =
        ({(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} :
          Finset (Fin 3 × Fin 3)) := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
  rw [herase]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff,
    Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one, OfNat.zero_ne_ofNat,
    one_ne_zero, OfNat.one_ne_ofNat, Nat.reduceEqDiff, and_self, or_self, not_false_eq_true,
    Finset.prod_insert, Finset.prod_singleton, and_false, false_and]
  norm_num

/-- **Remark 3.6 (, three-torsion product)**: The product of $D_\rho$ over
the eight nonzero $3$-torsion points of $\mathbb{R}^2/\mathbb{Z}^2$ equals $9$:
$$\prod_{P \in E_\rho[3] \setminus \{0\}} D_\rho(P) = 9.$$ -/
theorem zetaDet_hexModulus_threeTorsion_prod :
    ∏ p ∈ (Finset.univ.erase (0 : Fin 3 × Fin 3)),
      zetaDet hexModulus ((p.1.val : ℝ) / 3) ((p.2.val : ℝ) / 3) = 9 := by
  rw [threeTorsion_prod_expand]
  have hrow0 := zetaDet_zero_third_prod hexModulus
  have hrow1 := zetaDet_third_row_prod hexModulus
  have hrow2 := zetaDet_two_thirds_row_prod hexModulus
  have hη1_ne : ‖ModularForm.eta (hexModulus : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (ModularForm.eta_ne_zero hexModulus.2)
  have hη3_ne : ‖ModularForm.eta (3 * (hexModulus : ℂ))‖ ≠ 0 := by
    have h3im : 0 < (3 * (hexModulus : ℂ)).im := by simp
    exact norm_ne_zero_iff.mpr (ModularForm.eta_ne_zero h3im)
  calc zetaDet hexModulus 0 (1 / 3) * (zetaDet hexModulus 0 (2 / 3) *
        (zetaDet hexModulus (1 / 3) 0 * (zetaDet hexModulus (1 / 3) (1 / 3) *
          (zetaDet hexModulus (1 / 3) (2 / 3) * (zetaDet hexModulus (2 / 3) 0 *
            (zetaDet hexModulus (2 / 3) (1 / 3) * zetaDet hexModulus (2 / 3) (2 / 3)))))))
    _ = (zetaDet hexModulus 0 (1 / 3) * zetaDet hexModulus 0 (2 / 3)) *
          (zetaDet hexModulus (1 / 3) 0 * zetaDet hexModulus (1 / 3) (1 / 3) *
            zetaDet hexModulus (1 / 3) (2 / 3)) *
          (zetaDet hexModulus (2 / 3) 0 * zetaDet hexModulus (2 / 3) (1 / 3) *
            zetaDet hexModulus (2 / 3) (2 / 3)) := by ring
    _ = (9 * (‖ModularForm.eta (3 * (hexModulus : ℂ))‖ /
            ‖ModularForm.eta (hexModulus : ℂ)‖) ^ 4) *
          (‖ModularForm.eta (hexModulus : ℂ)‖ /
            ‖ModularForm.eta (3 * (hexModulus : ℂ))‖) ^ 2 *
          (‖ModularForm.eta (hexModulus : ℂ)‖ /
            ‖ModularForm.eta (3 * (hexModulus : ℂ))‖) ^ 2 := by
        rw [hrow0, hrow1, hrow2]
    _ = 9 := by
        field_simp [hη1_ne, hη3_ne]

/-- **Remark 3.6 (, common non-deep-hole value)**: Each of the six
non-deep-hole nonzero $3$-torsion points has sixth power $D_\rho(0, 1/3)^6 = 3$. -/
theorem zetaDet_hexModulus_zero_third_pow_six :
    zetaDet hexModulus 0 (1 / 3) ^ 6 = 3 := by
  have hprod := zetaDet_hexModulus_threeTorsion_prod
  rw [threeTorsion_prod_expand] at hprod
  obtain ⟨h02, h10, h20, h11, h22⟩ := zetaDet_hexModulus_threeTorsion_equal
  obtain ⟨hd1, hd2⟩ := zetaDet_hexModulus_deepHoles
  rw [h02, h10, h20, h11, h22, hd1, hd2] at hprod
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : 3 * zetaDet hexModulus 0 (1 / 3) ^ 6 = 9 := by
    calc 3 * zetaDet hexModulus 0 (1 / 3) ^ 6
      _ = Real.sqrt 3 ^ 2 * zetaDet hexModulus 0 (1 / 3) ^ 6 := by rw [hsq]
      _ = zetaDet hexModulus 0 (1 / 3) * (zetaDet hexModulus 0 (1 / 3) *
            (zetaDet hexModulus 0 (1 / 3) * (zetaDet hexModulus 0 (1 / 3) *
              (Real.sqrt 3 * (zetaDet hexModulus 0 (1 / 3) *
                (Real.sqrt 3 * zetaDet hexModulus 0 (1 / 3))))))) := by ring
      _ = 9 := hprod
  linarith

end Papers.arxiv_2608_16501
