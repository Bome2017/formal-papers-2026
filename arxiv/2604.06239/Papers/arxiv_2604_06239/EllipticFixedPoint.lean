module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "The Domb Ap'ery-limit and a
   proof of the Ramanujan Machine conjecture Z2", arXiv:2604.06239,
   https://arxiv.org/abs/2604.06239. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06239.AtkinLehner

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Periodic
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Elliptic Fixed Point $\tau_*$, $W$-Invariant Geodesic, Ramification, and $A'(\tau_*)$

Formalizes the order-$2$ elliptic fixed point $\tau_* = \frac{1}{2} + \frac{i}{2\sqrt{3}}$, the
$W$-invariant geodesic $\tau(y) = \frac{1}{2} + \frac{iy}{2\sqrt{3}}$ ($y > 0$), the evaluation
$\xi(\tau_*) = \frac{1}{16}$, ramification of $\xi$ of order $2$ at $\tau_*$, strict geodesic
bounds $0 < \xi(\tau(y)) < \frac{1}{16}$ for $y \ne 1$, and the fixed-point derivative identity
$A'(\tau_*) = 2i\sqrt{3}\,A(\tau_*)$ from Sections 4, 5, and 6 of Alex Shvets's paper *"The Domb
Apéry-limit and a proof of the Ramanujan Machine conjecture Z2"* (`arXiv:2604.06239`) under
standard Lean axioms.

## Main declarations

- `dombTauStar`, `dombGeodesic`, `quad_dombTauStar`, `eq_dombTauStar_of_quad`,
  `quad_dombGeodesic`, `six_mul_dombTauStar_sub_three`, `dombW_smul_dombGeodesic`,
  `dombW_smul_dombTauStar`, `hasStrictDerivAt_dombW_smul_dombTauStar`.
- `qParam_one_dombGeodesic`, `dombXi_dombGeodesic_im`, `dombXi_dombGeodesic_re_pos`,
  `dombA_dombGeodesic_im`, `dombA_dombGeodesic_re_pos`, `dombA_dombTauStar_im`,
  `dombA_dombTauStar_re_pos`.
- `normalizedDerivOfComplex_dombXi_dombTauStar`, `deriv_dombXi_dombTauStar`, `dombD0_dombTauStar`,
  `dombXi_dombTauStar`, `iterate_two_normalizedDerivOfComplex_dombXi_dombTauStar`,
  `iterate_two_normalizedDerivOfComplex_dombXi_dombTauStar_ne_zero`,
  `iteratedDeriv_two_dombXi_dombTauStar`, `iteratedDeriv_two_dombXi_dombTauStar_ne_zero`.
- `dombXi_dombGeodesic_re_le`, `dombXi_dombGeodesic_re_lt`, `dombXi_dombGeodesic_mem_ball`,
  `dombXi_dombGeodesic_mem_ball_of_lt_one`.
- `deriv_dombA_dombTauStar`, `normalizedDerivOfComplex_dombA_dombTauStar`.

## Source correspondence

- `domb_apery_lim.tex`, `\eqref{eq:tau-star}`,
  `\eqref{eq:tau-star-quad}`, and `\eqref{eq:tau-y}`:
  `dombTauStar`, `quad_dombTauStar`, `eq_dombTauStar_of_quad`, `dombW_smul_dombTauStar`,
  `dombGeodesic`, `quad_dombGeodesic`, `dombW_smul_dombGeodesic`.
- `domb_apery_lim.tex`, `\eqref{eq:xi-at-taustar}` and
  `\eqref{eq:ramification}`:
  `dombXi_dombTauStar`, `deriv_dombXi_dombTauStar`, `iteratedDeriv_two_dombXi_dombTauStar`,
  `iteratedDeriv_two_dombXi_dombTauStar_ne_zero`.
- `domb_apery_lim.tex`, `\label{lem:A-derivative}` and
  `\eqref{eq:A-derivative}`:
  `deriv_dombA_dombTauStar`, `normalizedDerivOfComplex_dombA_dombTauStar`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2604_06239

open UpperHalfPlane hiding I
open Complex Real Filter ModularForm Derivative TauCeti
open scoped Manifold ModularForm Topology

local notation "𝕢" => Function.Periodic.qParam

/-! ### 1. The Elliptic Fixed Point $\tau_*$ and the $W$-Invariant Geodesic $\tau(y)$ -/

section FixedPointAndGeodesic

/-- The order-$2$ elliptic fixed point $\tau_* = \frac{1}{2} + \frac{i}{2\sqrt{3}} \in \mathbb{H}$
of $W$. -/
def dombTauStar : ℍ :=
  ⟨1 / 2 + Complex.I / ((2 * Real.sqrt 3 : ℝ) : ℂ), by
    have him : (1 / 2 + Complex.I / ((2 * Real.sqrt 3 : ℝ) : ℂ)).im = 1 / (2 * Real.sqrt 3) := by
      rw [Complex.add_im, Complex.div_ofReal_im]; norm_num
    rw [him]; positivity⟩

/-- Complex coordinate of `dombTauStar`. -/
theorem coe_dombTauStar :
    (dombTauStar : ℂ) = 1 / 2 + Complex.I / ((2 * Real.sqrt 3 : ℝ) : ℂ) := by rfl

/-- The $W$-invariant vertical geodesic $\tau(y) = \frac{1}{2} + \frac{iy}{2\sqrt{3}} \in
\mathbb{H}$ for $y > 0$. -/
def dombGeodesic (y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨1 / 2 + Complex.I * (y : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ), by
    have him : (1 / 2 + Complex.I * (y : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ)).im =
        y / (2 * Real.sqrt 3) := by
      rw [Complex.add_im, Complex.div_ofReal_im]; simp
    rw [him]; positivity⟩

/-- Complex coordinate of `dombGeodesic`. -/
theorem coe_dombGeodesic (y : ℝ) (hy : 0 < y) :
    (dombGeodesic y hy : ℂ) = 1 / 2 + Complex.I * (y : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ) := by rfl

@[simp] theorem dombGeodesic_one : dombGeodesic 1 one_pos = dombTauStar := by
  ext; simp [coe_dombGeodesic, coe_dombTauStar]

@[simp] theorem dombGeodesic_re (y : ℝ) (hy : 0 < y) : (dombGeodesic y hy).re = 1 / 2 := by
  change (1 / 2 + Complex.I * (y : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ)).re = 1 / 2
  rw [Complex.add_re, Complex.div_ofReal_re]; simp

@[simp] theorem dombGeodesic_im (y : ℝ) (hy : 0 < y) :
    (dombGeodesic y hy).im = y / (2 * Real.sqrt 3) := by
  change (1 / 2 + Complex.I * (y : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ)).im = y / (2 * Real.sqrt 3)
  rw [Complex.add_im, Complex.div_ofReal_im]; simp

@[simp] theorem dombTauStar_re : dombTauStar.re = 1 / 2 := by
  rw [← dombGeodesic_one]; exact dombGeodesic_re 1 one_pos

@[simp] theorem dombTauStar_im : dombTauStar.im = 1 / (2 * Real.sqrt 3) := by
  rw [← dombGeodesic_one]; exact dombGeodesic_im 1 one_pos

private lemma sqrt3_sq_complex : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)

private lemma sqrt3_ne_zero_complex : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

/-- Quadratic evaluation along the geodesic: $3\tau(y)^2 - 3\tau(y) + 1 = \frac{1 - y^2}{4}$. -/
theorem quad_dombGeodesic (y : ℝ) (hy : 0 < y) :
    3 * (dombGeodesic y hy : ℂ) ^ 2 - 3 * (dombGeodesic y hy : ℂ) + 1 =
      ((1 - y ^ 2) / 4 : ℂ) := by
  rw [coe_dombGeodesic]; push_cast
  field_simp [sqrt3_ne_zero_complex]; ring_nf; rw [Complex.I_sq, sqrt3_sq_complex]; ring

/-- Quadratic equation $3\tau_*^2 - 3\tau_* + 1 = 0$ satisfied by `dombTauStar`. -/
theorem quad_dombTauStar : 3 * (dombTauStar : ℂ) ^ 2 - 3 * (dombTauStar : ℂ) + 1 = 0 := by
  rw [← dombGeodesic_one, quad_dombGeodesic 1 one_pos]; norm_num

/-- Linear identity $6\tau_* - 3 = i\sqrt{3}$. -/
theorem six_mul_dombTauStar_sub_three :
    6 * (dombTauStar : ℂ) - 3 = Complex.I * Real.sqrt 3 := by
  rw [coe_dombTauStar]; push_cast
  field_simp [sqrt3_ne_zero_complex]; ring_nf; rw [sqrt3_sq_complex]; ring

/-- `dombTauStar` is the unique point in $\mathbb{H}$ satisfying $3\tau^2 - 3\tau + 1 = 0$. -/
theorem eq_dombTauStar_of_quad {τ : ℍ} (hquad : 3 * (τ : ℂ) ^ 2 - 3 * (τ : ℂ) + 1 = 0) :
    τ = dombTauStar := by
  have hsq : (6 * (τ : ℂ) - 3) ^ 2 = (Complex.I * Real.sqrt 3) ^ 2 := by
    calc (6 * (τ : ℂ) - 3) ^ 2 = 12 * (3 * (τ : ℂ) ^ 2 - 3 * (τ : ℂ) + 1) - 3 := by ring
      _ = -3 := by rw [hquad]; ring
      _ = Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 := by
          rw [Complex.I_sq, sqrt3_sq_complex]; ring
      _ = (Complex.I * Real.sqrt 3) ^ 2 := by ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · ext
    have h1 := six_mul_dombTauStar_sub_three
    linear_combination (hpos - h1) / 6
  · exfalso
    have him := congrArg Complex.im hneg
    simp only [Complex.sub_im, Complex.mul_im, Complex.im_ofNat, Complex.re_ofNat, zero_mul,
      add_zero, sub_zero, Complex.neg_im, Complex.I_re, Complex.I_im, one_mul,
      Complex.ofReal_re] at him
    have hτ_pos : 0 < (τ : ℂ).im := τ.im_pos
    have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith

/-- Evaluation `denom dombW dombTauStar = i * √3`. -/
theorem denom_dombW_dombTauStar : denom dombW (dombTauStar : ℂ) = Complex.I * Real.sqrt 3 := by
  rw [denom_dombW, six_mul_dombTauStar_sub_three]

/-- Evaluation `denom dombW (dombGeodesic y hy) = i * √3 * y`. -/
theorem denom_dombW_dombGeodesic (y : ℝ) (hy : 0 < y) :
    denom dombW (dombGeodesic y hy : ℂ) = Complex.I * Real.sqrt 3 * y := by
  rw [denom_dombW, coe_dombGeodesic]; push_cast
  field_simp [sqrt3_ne_zero_complex]; ring_nf; rw [sqrt3_sq_complex]; ring

/-- Action of `dombW` on the geodesic: $W(\tau(y)) = \tau(1 / y)$ for all $y > 0$. -/
theorem dombW_smul_dombGeodesic (y : ℝ) (hy : 0 < y) :
    dombW • dombGeodesic y hy = dombGeodesic (1 / y) (one_div_pos.mpr hy) := by
  ext; rw [coe_dombW_smul]
  have hden : 6 * (dombGeodesic y hy : ℂ) - 3 = Complex.I * Real.sqrt 3 * y := by
    rw [← denom_dombW, denom_dombW_dombGeodesic]
  rw [hden, coe_dombGeodesic, coe_dombGeodesic]; push_cast
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  field_simp [sqrt3_ne_zero_complex, hyc, Complex.I_ne_zero]
  ring_nf; rw [Complex.I_sq, sqrt3_sq_complex]; ring

/-- Fixed-point property $W(\tau_*) = \tau_*$. -/
@[simp] theorem dombW_smul_dombTauStar : dombW • dombTauStar = dombTauStar := by
  rw [← dombGeodesic_one, dombW_smul_dombGeodesic 1 one_pos]; simp

private lemma tprod_one_sub_ofReal_pos {t : ℝ} (ht : |t| < 1) :
    (∏' n : ℕ, (1 - (t : ℂ) ^ (n + 1))).im = 0 ∧
      0 < (∏' n : ℕ, (1 - (t : ℂ) ^ (n + 1))).re := by
  have htc : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ht
  have hm := ModularForm.multipliable_one_sub_pow htc
  have hne : ∏' n : ℕ, (1 - (t : ℂ) ^ (n + 1)) ≠ 0 := by
    refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ ↦ -(t : ℂ) ^ (n + 1)) ?_ ?_
    · intro n h0
      have hlt : ‖(t : ℂ) ^ (n + 1)‖ < 1 := by
        simpa [norm_pow] using pow_lt_one₀ (norm_nonneg (t : ℂ)) htc (Nat.succ_ne_zero n)
      rw [show (t : ℂ) ^ (n + 1) = 1 by linear_combination -h0, norm_one] at hlt
      exact lt_irrefl 1 hlt
    · simpa [norm_neg, summable_nat_add_iff 1] using
        summable_geometric_of_lt_one (norm_nonneg (t : ℂ)) htc
  have hp : Tendsto (fun s : Finset ℕ ↦ ∏ n ∈ s, (1 - (t : ℂ) ^ (n + 1))) atTop
      (𝓝 (∏' n : ℕ, (1 - (t : ℂ) ^ (n + 1)))) := hm.hasProd
  have him : (∏' n : ℕ, (1 - (t : ℂ) ^ (n + 1))).im = 0 := by
    have ht1 : Tendsto (fun s : Finset ℕ ↦ (∏ n ∈ s, (1 - (t : ℂ) ^ (n + 1))).im) atTop
        (𝓝 (∏' n : ℕ, (1 - (t : ℂ) ^ (n + 1))).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hp
    have ht0 : Tendsto (fun s : Finset ℕ ↦ (∏ n ∈ s, (1 - (t : ℂ) ^ (n + 1))).im) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun s ↦ by
        have hprod : ∏ n ∈ s, (1 - (t : ℂ) ^ (n + 1)) =
            ((∏ n ∈ s, (1 - t ^ (n + 1)) : ℝ) : ℂ) := by push_cast; rfl
        rw [hprod, Complex.ofReal_im]
    exact tendsto_nhds_unique ht1 ht0
  have hre_nonneg : 0 ≤ (∏' n : ℕ, (1 - (t : ℂ) ^ (n + 1))).re := by
    refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hp)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    have hprod : ∏ n ∈ s, (1 - (t : ℂ) ^ (n + 1)) =
        ((∏ n ∈ s, (1 - t ^ (n + 1)) : ℝ) : ℂ) := by push_cast; rfl
    dsimp only [Function.comp_apply]; rw [hprod, Complex.ofReal_re]
    refine Finset.prod_nonneg fun n _ ↦ ?_
    have hpow : |t ^ (n + 1)| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg t) ht (Nat.succ_ne_zero n)
    linarith [(abs_lt.mp hpow).2]
  exact ⟨him, lt_of_le_of_ne hre_nonneg (fun h0 ↦ hne (Complex.ext h0.symm him))⟩

/-- Evaluation of $q(\tau(y)) = e^{2\pi i \tau(y)} = -\exp(-\pi y / \sqrt{3})$ along the
geodesic. -/
theorem qParam_one_dombGeodesic (y : ℝ) (hy : 0 < y) :
    𝕢 1 (dombGeodesic y hy : ℂ) = (-Real.exp (-Real.pi * y / Real.sqrt 3) : ℝ) := by
  simp only [Function.Periodic.qParam, coe_dombGeodesic, Complex.ofReal_one, div_one]
  have hexp : 2 * ↑Real.pi * Complex.I * (1 / 2 + Complex.I * (y : ℂ) /
      ((2 * Real.sqrt 3 : ℝ) : ℂ)) = ↑Real.pi * Complex.I + ↑(-Real.pi * y / Real.sqrt 3) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_neg, Complex.ofReal_exp]; ring

private lemma eta_nat_mul_dombGeodesic (d : ℕ) (hd : 0 < d) (y : ℝ) (hy : 0 < y) :
    ∃ r : ℝ, 0 < r ∧ η ((d : ℂ) * (dombGeodesic y hy : ℂ)) =
      𝕢 24 ((d : ℂ) * (dombGeodesic y hy : ℂ)) * (r : ℂ) := by
  let q : ℝ := -Real.exp (-Real.pi * y / Real.sqrt 3)
  have hqd : |q ^ d| < 1 := by
    rw [abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]
    refine pow_lt_one₀ (Real.exp_pos _).le ?_ hd.ne'
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hy)
      (Real.sqrt_pos_of_pos (by norm_num))
  obtain ⟨him, hre⟩ := tprod_one_sub_ofReal_pos hqd
  have hq_eq : 𝕢 1 ((d : ℂ) * (dombGeodesic y hy : ℂ)) = ((q ^ d : ℝ) : ℂ) := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [show 2 * ↑Real.pi * Complex.I * ((d : ℂ) * (dombGeodesic y hy : ℂ)) =
        (d : ℕ) * (2 * ↑Real.pi * Complex.I * (dombGeodesic y hy : ℂ)) by ring,
      Complex.exp_nat_mul]
    have hq1 : Complex.exp (2 * ↑Real.pi * Complex.I * (dombGeodesic y hy : ℂ)) = (q : ℂ) := by
      simpa [Function.Periodic.qParam, q] using qParam_one_dombGeodesic y hy
    rw [hq1]; push_cast; rfl
  have hprod_eq : (∏' n : ℕ, (1 - ModularForm.eta_q n ((d : ℂ) * (dombGeodesic y hy : ℂ)))) =
      ((∏' n : ℕ, (1 - ((q ^ d : ℝ) : ℂ) ^ (n + 1))).re : ℂ) := by
    have hterm : (fun n : ℕ ↦ 1 - ModularForm.eta_q n ((d : ℂ) * (dombGeodesic y hy : ℂ))) =
        (fun n : ℕ ↦ 1 - ((q ^ d : ℝ) : ℂ) ^ (n + 1)) := funext fun n ↦ by
      rw [ModularForm.eta_q, hq_eq]
    rw [hterm]; exact Complex.ext rfl him
  exact ⟨_, hre, by rw [ModularForm.eta, hprod_eq]⟩

private lemma dombXi_dombGeodesic_real (y : ℝ) (hy : 0 < y) :
    (dombXi (dombGeodesic y hy)).im = 0 ∧ 0 < (dombXi (dombGeodesic y hy)).re := by
  obtain ⟨r1, hr1_pos, hr1⟩ := eta_nat_mul_dombGeodesic 1 (by decide) y hy
  obtain ⟨r2, hr2_pos, hr2⟩ := eta_nat_mul_dombGeodesic 2 (by decide) y hy
  obtain ⟨r3, hr3_pos, hr3⟩ := eta_nat_mul_dombGeodesic 3 (by decide) y hy
  obtain ⟨r6, hr6_pos, hr6⟩ := eta_nat_mul_dombGeodesic 6 (by decide) y hy
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hr1 hr2 hr3 hr6
  have hq : (𝕢 24 (2 * (dombGeodesic y hy : ℂ)) ^ 6 * 𝕢 24 (6 * (dombGeodesic y hy : ℂ)) ^ 6) /
      (𝕢 24 (dombGeodesic y hy : ℂ) ^ 6 * 𝕢 24 (3 * (dombGeodesic y hy : ℂ)) ^ 6) =
      𝕢 1 (dombGeodesic y hy : ℂ) := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_sub]; congr 1; push_cast; ring
  have hd1 : 𝕢 24 (dombGeodesic y hy : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hd3 : 𝕢 24 (3 * (dombGeodesic y hy : ℂ)) ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [dombXi_apply, hr1, hr2, hr3, hr6]
  have hsimp : -((𝕢 24 (2 * (dombGeodesic y hy : ℂ)) * (r2 : ℂ)) ^ 6 *
      (𝕢 24 (6 * (dombGeodesic y hy : ℂ)) * (r6 : ℂ)) ^ 6) /
      ((𝕢 24 (dombGeodesic y hy : ℂ) * (r1 : ℂ)) ^ 6 *
      (𝕢 24 (3 * (dombGeodesic y hy : ℂ)) * (r3 : ℂ)) ^ 6) =
      ((-𝕢 1 (dombGeodesic y hy : ℂ) * (r2 : ℂ) ^ 6 * (r6 : ℂ) ^ 6) /
      ((r1 : ℂ) ^ 6 * (r3 : ℂ) ^ 6)) := by rw [← hq]; field_simp [hd1, hd3]
  rw [hsimp, qParam_one_dombGeodesic y hy]; norm_cast; rw [neg_neg]; exact ⟨rfl, by positivity⟩

/-- $\xi(\tau(y))$ is real-valued for all $y > 0$. -/
theorem dombXi_dombGeodesic_im (y : ℝ) (hy : 0 < y) : (dombXi (dombGeodesic y hy)).im = 0 :=
  (dombXi_dombGeodesic_real y hy).1

/-- $\xi(\tau(y))$ has strictly positive real part for all $y > 0$. -/
theorem dombXi_dombGeodesic_re_pos (y : ℝ) (hy : 0 < y) :
    0 < (dombXi (dombGeodesic y hy)).re :=
  (dombXi_dombGeodesic_real y hy).2

private lemma dombA_dombGeodesic_real (y : ℝ) (hy : 0 < y) :
    (dombA (dombGeodesic y hy)).im = 0 ∧ 0 < (dombA (dombGeodesic y hy)).re := by
  obtain ⟨r1, hr1_pos, hr1⟩ := eta_nat_mul_dombGeodesic 1 (by decide) y hy
  obtain ⟨r2, hr2_pos, hr2⟩ := eta_nat_mul_dombGeodesic 2 (by decide) y hy
  obtain ⟨r3, hr3_pos, hr3⟩ := eta_nat_mul_dombGeodesic 3 (by decide) y hy
  obtain ⟨r6, hr6_pos, hr6⟩ := eta_nat_mul_dombGeodesic 6 (by decide) y hy
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hr1 hr2 hr3 hr6
  have hq : 𝕢 24 (dombGeodesic y hy : ℂ) ^ 4 * 𝕢 24 (3 * (dombGeodesic y hy : ℂ)) ^ 4 =
      𝕢 24 (2 * (dombGeodesic y hy : ℂ)) ^ 2 * 𝕢 24 (6 * (dombGeodesic y hy : ℂ)) ^ 2 := by
    apply eq_of_div_eq_one
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_sub, ← Complex.exp_zero]; congr 1; push_cast; ring
  have hd2 : 𝕢 24 (2 * (dombGeodesic y hy : ℂ)) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hd6 : 𝕢 24 (6 * (dombGeodesic y hy : ℂ)) ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [dombA_apply, hr1, hr2, hr3, hr6]
  have hsimp : ((𝕢 24 (dombGeodesic y hy : ℂ) * (r1 : ℂ)) ^ 4 *
      (𝕢 24 (3 * (dombGeodesic y hy : ℂ)) * (r3 : ℂ)) ^ 4) /
      ((𝕢 24 (2 * (dombGeodesic y hy : ℂ)) * (r2 : ℂ)) ^ 2 *
      (𝕢 24 (6 * (dombGeodesic y hy : ℂ)) * (r6 : ℂ)) ^ 2) =
      ((r1 : ℂ) ^ 4 * (r3 : ℂ) ^ 4) / ((r2 : ℂ) ^ 2 * (r6 : ℂ) ^ 2) := by
    have hc := mul_ne_zero (pow_ne_zero 2 hd2) (pow_ne_zero 2 hd6)
    calc _ = ((𝕢 24 (dombGeodesic y hy : ℂ) ^ 4 * 𝕢 24 (3 * (dombGeodesic y hy : ℂ)) ^ 4) *
            ((r1 : ℂ) ^ 4 * (r3 : ℂ) ^ 4)) /
            ((𝕢 24 (2 * (dombGeodesic y hy : ℂ)) ^ 2 * 𝕢 24 (6 * (dombGeodesic y hy : ℂ)) ^ 2) *
            ((r2 : ℂ) ^ 2 * (r6 : ℂ) ^ 2)) := by ring
      _ = _ := by rw [hq, mul_div_mul_left _ _ hc]
  rw [hsimp]; norm_cast; exact ⟨rfl, by positivity⟩

/-- $A(\tau(y))$ is real-valued for all $y > 0$. -/
theorem dombA_dombGeodesic_im (y : ℝ) (hy : 0 < y) : (dombA (dombGeodesic y hy)).im = 0 :=
  (dombA_dombGeodesic_real y hy).1

/-- $A(\tau(y))$ has strictly positive real part for all $y > 0$. -/
theorem dombA_dombGeodesic_re_pos (y : ℝ) (hy : 0 < y) :
    0 < (dombA (dombGeodesic y hy)).re :=
  (dombA_dombGeodesic_real y hy).2

/-- $A(\tau_*)$ has zero imaginary part. -/
theorem dombA_dombTauStar_im : (dombA dombTauStar).im = 0 := by
  rw [← dombGeodesic_one]; exact dombA_dombGeodesic_im 1 one_pos

/-- $A(\tau_*)$ has strictly positive real part. -/
theorem dombA_dombTauStar_re_pos : 0 < (dombA dombTauStar).re := by
  rw [← dombGeodesic_one]; exact dombA_dombGeodesic_re_pos 1 one_pos

private noncomputable def geodPath (y : ℝ) : ℂ :=
  1 / 2 + Complex.I * (y : ℂ) / ((2 * Real.sqrt 3 : ℝ) : ℂ)

private lemma hasDerivAt_geodPath (y : ℝ) :
    HasDerivAt geodPath (Complex.I / ((2 * Real.sqrt 3 : ℝ) : ℂ)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
  have h2 := ((h1.const_mul (Complex.I / ((2 * Real.sqrt 3 : ℝ) : ℂ))).const_add (1 / 2 : ℂ))
  refine (h2.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv (by ring)
  dsimp only [geodPath]; ring

private lemma hasDerivAt_comp_geodPath {f : ℍ → ℂ} (hf : MDiff f) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ (f ∘ ofComplex) (geodPath t))
      (-(Real.pi / Real.sqrt 3) * D f (dombGeodesic y hy)) y := by
  have hf_at : HasDerivAt (f ∘ ofComplex) (deriv (f ∘ ofComplex) (dombGeodesic y hy : ℂ))
      (geodPath y) :=
    (UpperHalfPlane.mdifferentiableAt_iff.mp (hf (dombGeodesic y hy))).hasDerivAt
  refine (hf_at.scomp y (hasDerivAt_geodPath y)).congr_deriv ?_
  rw [normalizedDerivOfComplex, smul_eq_mul]
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  push_cast; field_simp [h2piI, sqrt3_ne_zero_complex]; ring_nf; rw [Complex.I_sq]; ring

private lemma hasDerivAt_re_comp_geodPath {f : ℍ → ℂ} (hf : MDiff f) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ ((f ∘ ofComplex) (geodPath t)).re)
      (-(Real.pi / Real.sqrt 3) * (D f (dombGeodesic y hy)).re) y := by
  simpa [Function.comp_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using
    (Complex.reCLM.hasFDerivAt.comp y (hasDerivAt_comp_geodPath hf hy).hasFDerivAt).hasDerivAt

private lemma hasDerivAt_im_comp_geodPath {f : ℍ → ℂ} (hf : MDiff f) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ ((f ∘ ofComplex) (geodPath t)).im)
      (-(Real.pi / Real.sqrt 3) * (D f (dombGeodesic y hy)).im) y := by
  simpa [Function.comp_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using
    (Complex.imCLM.hasFDerivAt.comp y (hasDerivAt_comp_geodPath hf hy).hasFDerivAt).hasDerivAt

private lemma im_normalizedDerivOfComplex_geod_eq_zero {f : ℍ → ℂ} (hf : MDiff f)
    (him : ∀ y : ℝ, (hy : 0 < y) → (f (dombGeodesic y hy)).im = 0)
    {y : ℝ} (hy : 0 < y) : (D f (dombGeodesic y hy)).im = 0 := by
  have hev_im : (fun t : ℝ ↦ ((f ∘ ofComplex) (geodPath t)).im) =ᶠ[𝓝 y] 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    have hof : ofComplex (geodPath t) = dombGeodesic t ht := ofComplex_apply (dombGeodesic t ht)
    simp only [Function.comp_apply, hof, Pi.zero_apply]; exact him t ht
  have him_eq : -(Real.pi / Real.sqrt 3) * (D f (dombGeodesic y hy)).im = 0 := by
    rw [← (hasDerivAt_im_comp_geodPath hf hy).deriv, hev_im.deriv_eq]; simp
  exact (mul_eq_zero.mp him_eq).resolve_left
    (neg_ne_zero.mpr (div_ne_zero Real.pi_ne_zero (by positivity)))

private noncomputable def xiGeod (y : ℝ) : ℝ :=
  if hy : 0 < y then (dombXi (dombGeodesic y hy)).re else 0

private noncomputable def dxiGeod (y : ℝ) : ℝ :=
  if hy : 0 < y then -(Real.pi / Real.sqrt 3) * (D dombXi (dombGeodesic y hy)).re else 0

private lemma xiGeod_of_pos {y : ℝ} (hy : 0 < y) :
    xiGeod y = (dombXi (dombGeodesic y hy)).re := by simp [xiGeod, hy]

private lemma dxiGeod_of_pos {y : ℝ} (hy : 0 < y) :
    dxiGeod y = -(Real.pi / Real.sqrt 3) * (D dombXi (dombGeodesic y hy)).re := by
  simp [dxiGeod, hy]

private lemma hasDerivAt_xiGeod {y : ℝ} (hy : 0 < y) : HasDerivAt xiGeod (dxiGeod y) y := by
  have hev : xiGeod =ᶠ[𝓝 y] fun t : ℝ ↦ ((dombXi ∘ ofComplex) (geodPath t)).re := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    have hof : ofComplex (geodPath t) = dombGeodesic t ht := ofComplex_apply (dombGeodesic t ht)
    simp only [Function.comp_apply, hof, xiGeod_of_pos ht]
  rw [dxiGeod_of_pos hy]
  exact (hasDerivAt_re_comp_geodPath mdifferentiable_dombXi hy).congr_of_eventuallyEq hev

private lemma xiGeod_continuousOn : ContinuousOn xiGeod (Set.Ioi 0) :=
  fun _ hy ↦ (hasDerivAt_xiGeod hy).continuousAt.continuousWithinAt

private lemma xiGeod_not_mem_Ioo {y : ℝ} (hy : 0 < y) :
    xiGeod y ∉ Set.Ioo (1 / 16 : ℝ) (1 / 4) := by
  have hsq := normalizedDerivOfComplex_dombXi_div_sq (dombGeodesic y hy)
  have hd_im := im_normalizedDerivOfComplex_geod_eq_zero mdifferentiable_dombXi
    dombXi_dombGeodesic_im hy
  set xr := (dombXi (dombGeodesic y hy)).re
  set ar := (dombA (dombGeodesic y hy)).re
  set dr := (D dombXi (dombGeodesic y hy)).re
  have hxc : dombXi (dombGeodesic y hy) = (xr : ℂ) :=
    Complex.ext rfl (dombXi_dombGeodesic_im y hy)
  have hac : dombA (dombGeodesic y hy) = (ar : ℂ) :=
    Complex.ext rfl (dombA_dombGeodesic_im y hy)
  have hdc : D dombXi (dombGeodesic y hy) = (dr : ℂ) := Complex.ext rfl hd_im
  rw [hxc, hac, hdc] at hsq
  have hreal : (dr / xr) ^ 2 = ar ^ 2 * (1 - 4 * xr) * (1 - 16 * xr) := by
    simpa [Complex.ofReal_re] using by exact_mod_cast congrArg Complex.re hsq
  have hnonneg : 0 ≤ (1 - 4 * xr) * (1 - 16 * xr) :=
    nonneg_of_mul_nonneg_right (by rw [← mul_assoc, ← hreal]; exact sq_nonneg _)
      (sq_pos_of_pos (dombA_dombGeodesic_re_pos y hy))
  rw [xiGeod_of_pos hy]; rintro ⟨h1, h2⟩; nlinarith

/-- Upper bound $\mathrm{Re}\,\xi(\tau(y)) \le \frac{1}{16}$ along the geodesic for all
$y > 0$. -/
theorem dombXi_dombGeodesic_re_le (y : ℝ) (hy : 0 < y) :
    (dombXi (dombGeodesic y hy)).re ≤ 1 / 16 := by
  rw [← xiGeod_of_pos hy]
  have hlim : Tendsto xiGeod atTop (𝓝 0) := by
    have hgeod : Tendsto (fun t : ℝ ↦ if ht : 0 < t then dombGeodesic t ht else dombTauStar)
        atTop atImInfty := by
      rw [UpperHalfPlane.atImInfty, tendsto_comap_iff, tendsto_atTop_atTop]
      intro M; refine ⟨max 1 (2 * Real.sqrt 3 * M), fun t ht ↦ ?_⟩
      have ht0 : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) ht)
      simp only [Function.comp_apply, ht0, ↓reduceDIte, dombGeodesic_im]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith [le_trans (le_max_right 1 _) ht])
    refine ((Complex.continuous_re.continuousAt.tendsto.comp
      tendsto_dombXi_atImInfty).comp hgeod).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht; simp [ht, xiGeod_of_pos ht]
  obtain ⟨Y, hY_lt, hyY⟩ := ((hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))).and
    (Filter.eventually_gt_atTop y)).exists
  by_contra hgt; push Not at hgt
  have hge : 1 / 4 ≤ xiGeod y := by
    by_contra hlt4; exact xiGeod_not_mem_Ioo hy ⟨hgt, not_le.mp hlt4⟩
  obtain ⟨z, hzIcc, hz_eq⟩ := intermediate_value_Icc' hyY.le
    (xiGeod_continuousOn.mono fun t ht ↦ hy.trans_le ht.1)
    (⟨by linarith, by linarith⟩ : (1 / 8 : ℝ) ∈ Set.Icc (xiGeod Y) (xiGeod y))
  exact xiGeod_not_mem_Ioo (hy.trans_le hzIcc.1) (by rw [hz_eq]; norm_num)

/-- Complex derivative $W'(\tau_*) = -1$ of the Möbius action of `dombW` at `dombTauStar`. -/
theorem hasStrictDerivAt_dombW_smul_dombTauStar :
    HasStrictDerivAt (fun w : ℂ ↦ ((dombW • ofComplex w : ℍ) : ℂ)) (-1 : ℂ)
      (dombTauStar : ℂ) := by
  have hsm := UpperHalfPlane.hasStrictDerivAt_smul dombW_det_pos dombTauStar
  have hval : (dombW.val.det : ℂ) / denom dombW (dombTauStar : ℂ) ^ 2 = (-1 : ℂ) := by
    rw [dombW_det, denom_dombW_dombTauStar]
    have hsq : (Complex.I * Real.sqrt 3) ^ 2 = -3 := by
      calc (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 =
            Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 := by ring
        _ = (-1) * 3 := by rw [Complex.I_sq, sqrt3_sq_complex]
        _ = -3 := by ring
    rw [hsq]; norm_num
  rwa [hval] at hsm

/-- Normalized derivative $D\xi(\tau_*) = 0$ at the elliptic fixed point. -/
@[simp] theorem normalizedDerivOfComplex_dombXi_dombTauStar : D dombXi dombTauStar = 0 := by
  have hcomp : (fun w : ℂ ↦ (dombXi ∘ ofComplex) ↑(dombW • ofComplex w)) =ᶠ[𝓝 (dombTauStar : ℂ)]
      (dombXi ∘ ofComplex) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds dombTauStar.im_pos] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply,
      dombXi_dombW_smul]
  have hxi_at : HasDerivAt (dombXi ∘ ofComplex) (deriv (dombXi ∘ ofComplex) (dombTauStar : ℂ))
      (dombTauStar : ℂ) :=
    (UpperHalfPlane.mdifferentiableAt_iff.mp (mdifferentiable_dombXi dombTauStar)).hasDerivAt
  have hxi_at' : HasDerivAt (dombXi ∘ ofComplex) (deriv (dombXi ∘ ofComplex) (dombTauStar : ℂ))
      ↑(dombW • ofComplex (dombTauStar : ℂ)) := by
    simpa [ofComplex_apply, dombW_smul_dombTauStar] using hxi_at
  have hchain : HasDerivAt (fun w : ℂ ↦ (dombXi ∘ ofComplex) ↑(dombW • ofComplex w))
      (deriv (dombXi ∘ ofComplex) (dombTauStar : ℂ) * (-1)) (dombTauStar : ℂ) :=
    hxi_at'.comp (dombTauStar : ℂ) hasStrictDerivAt_dombW_smul_dombTauStar.hasDerivAt
  have heq : deriv (dombXi ∘ ofComplex) (dombTauStar : ℂ) * (-1) =
      deriv (dombXi ∘ ofComplex) (dombTauStar : ℂ) := by rw [← hchain.deriv, hcomp.deriv_eq]
  have hd0 : deriv (dombXi ∘ ofComplex) (dombTauStar : ℂ) = 0 := by linear_combination -heq / 2
  rw [normalizedDerivOfComplex, hd0, mul_zero]

/-- Coordinate derivative $\xi'(\tau_*) = 0$ at the elliptic fixed point. -/
@[simp] theorem deriv_dombXi_dombTauStar : deriv (dombXi ∘ ofComplex) (dombTauStar : ℂ) = 0 := by
  have h := normalizedDerivOfComplex_dombXi_dombTauStar
  rw [normalizedDerivOfComplex] at h
  exact (mul_eq_zero.mp h).resolve_left
    (inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]))

/-- Vanishing of `dombD0` at `dombTauStar`: $D_0(\tau_*) = 0$. -/
@[simp] theorem dombD0_dombTauStar : dombD0 dombTauStar = 0 := by
  have h := normalizedDerivOfComplex_dombXi dombTauStar
  rw [normalizedDerivOfComplex_dombXi_dombTauStar] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (dombXi_ne_zero dombTauStar)

/-- Evaluation $\xi(\tau_*) = \frac{1}{16}$ at the elliptic fixed point. -/
theorem dombXi_dombTauStar : dombXi dombTauStar = 1 / 16 := by
  have hsq := normalizedDerivOfComplex_dombXi_div_sq dombTauStar
  rw [normalizedDerivOfComplex_dombXi_dombTauStar, zero_div, zero_pow two_ne_zero] at hsq
  have hprod : (1 - 4 * dombXi dombTauStar) * (1 - 16 * dombXi dombTauStar) = 0 := by
    rcases mul_eq_zero.mp hsq.symm with h1 | h2
    · exact mul_eq_zero.mpr (Or.inl ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2
        (dombA_ne_zero dombTauStar))))
    · exact mul_eq_zero.mpr (Or.inr h2)
  rcases mul_eq_zero.mp hprod with h4 | h16
  · exfalso
    have hre : (dombXi dombTauStar).re = 1 / 4 := by
      have : dombXi dombTauStar = 1 / 4 := by linear_combination -h4 / 4
      rw [this]; norm_num
    have hle := dombXi_dombGeodesic_re_le 1 one_pos
    rw [dombGeodesic_one, hre] at hle; norm_num at hle
  · linear_combination -h16 / 16

/-- Second normalized derivative $D^2\xi(\tau_*) = -\frac{3}{128} A(\tau_*)^2$. -/
theorem iterate_two_normalizedDerivOfComplex_dombXi_dombTauStar :
    D^[2] dombXi dombTauStar = -(3 / 128 : ℂ) * dombA dombTauStar ^ 2 := by
  have hD : D dombXi = ⇑dombD0 * dombXi := funext normalizedDerivOfComplex_dombXi
  rw [Function.iterate_succ_apply', Function.iterate_one, hD,
    normalizedDerivOfComplex_mul (⇑dombD0) dombXi dombD0.holo' mdifferentiable_dombXi,
    Pi.add_apply, Pi.mul_apply, Pi.mul_apply, normalizedDerivOfComplex_dombD0,
    dombD0_dombTauStar, dombXi_dombTauStar, normalizedDerivOfComplex_dombXi_dombTauStar]; ring

/-- Nonvanishing $D^2\xi(\tau_*) \ne 0$ (ramification index $2$). -/
theorem iterate_two_normalizedDerivOfComplex_dombXi_dombTauStar_ne_zero :
    D^[2] dombXi dombTauStar ≠ 0 := by
  rw [iterate_two_normalizedDerivOfComplex_dombXi_dombTauStar]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (dombA_ne_zero dombTauStar))

/-- Second coordinate derivative $\xi''(\tau_*) = \frac{3\pi^2}{32} A(\tau_*)^2$. -/
theorem iteratedDeriv_two_dombXi_dombTauStar :
    iteratedDeriv 2 (dombXi ∘ ofComplex) (dombTauStar : ℂ) =
      (3 * (Real.pi : ℂ) ^ 2 / 32) * dombA dombTauStar ^ 2 := by
  have h := iterate_normalizedDerivOfComplex_eq_iteratedDeriv mdifferentiable_dombXi 2 dombTauStar
  rw [iterate_two_normalizedDerivOfComplex_dombXi_dombTauStar] at h
  have hc : ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ 2) ≠ 0 :=
    pow_ne_zero 2 (inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]))
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -4 * (Real.pi : ℂ) ^ 2 := by
    calc (2 * (Real.pi : ℂ) * Complex.I) ^ 2 = 4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = -4 * (Real.pi : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  have hc' : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ 2 *
      ((3 * (Real.pi : ℂ) ^ 2 / 32) * dombA dombTauStar ^ 2) =
      -(3 / 128 : ℂ) * dombA dombTauStar ^ 2 := by
    rw [inv_pow, h2]; field_simp [Real.pi_ne_zero]; ring
  exact mul_left_cancel₀ hc (h.symm.trans hc'.symm)

/-- Nonvanishing $\xi''(\tau_*) \ne 0$, confirming ramification index $2$ at $\tau_*$. -/
theorem iteratedDeriv_two_dombXi_dombTauStar_ne_zero :
    iteratedDeriv 2 (dombXi ∘ ofComplex) (dombTauStar : ℂ) ≠ 0 := by
  rw [iteratedDeriv_two_dombXi_dombTauStar]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) (by norm_num))
    (pow_ne_zero 2 (dombA_ne_zero dombTauStar))

private lemma hasDerivAt_dxiGeod_one :
    HasDerivAt dxiGeod ((Real.pi ^ 2 / 3) * (D^[2] dombXi dombTauStar).re) 1 := by
  have hd2 := hasDerivAt_re_comp_geodPath
    (normalizedDerivOfComplex_mdifferentiable mdifferentiable_dombXi) one_pos
  have hev : dxiGeod =ᶠ[𝓝 1]
      fun t : ℝ ↦ -(Real.pi / Real.sqrt 3) * ((D dombXi ∘ ofComplex) (geodPath t)).re := by
    filter_upwards [isOpen_Ioi.mem_nhds one_pos] with t ht
    have hof : ofComplex (geodPath t) = dombGeodesic t ht := ofComplex_apply (dombGeodesic t ht)
    simp only [Function.comp_apply, hof, dxiGeod_of_pos ht]
  refine (hd2.const_mul (-(Real.pi / Real.sqrt 3))).congr_of_eventuallyEq hev |>.congr_deriv ?_
  rw [dombGeodesic_one]
  change -(Real.pi / Real.sqrt 3) * (-(Real.pi / Real.sqrt 3) * (D (D dombXi) dombTauStar).re) =
    Real.pi ^ 2 / 3 * (D (D dombXi) dombTauStar).re
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; ring_nf; rw [hsq]

/-- Strict inequality $\mathrm{Re}\,\xi(\tau(y)) < \frac{1}{16}$ for all $y > 1$. -/
theorem dombXi_dombGeodesic_re_lt {y : ℝ} (hy : 1 < y) :
    (dombXi (dombGeodesic y (by positivity))).re < 1 / 16 := by
  have hy0 : 0 < y := by positivity
  rw [← xiGeod_of_pos hy0]
  refine lt_of_le_of_ne (by rw [xiGeod_of_pos hy0]; exact dombXi_dombGeodesic_re_le y hy0) ?_
  intro heq
  have hd1 : dxiGeod 1 = 0 := by
    rw [dxiGeod_of_pos one_pos, dombGeodesic_one, normalizedDerivOfComplex_dombXi_dombTauStar]; simp
  have hdd_neg : (Real.pi ^ 2 / 3) * (D^[2] dombXi dombTauStar).re < 0 := by
    set ar : ℝ := (dombA dombTauStar).re
    have hA : dombA dombTauStar = (ar : ℂ) := Complex.ext rfl dombA_dombTauStar_im
    have hD2 : (D^[2] dombXi dombTauStar).re = -(3 / 128 : ℝ) * ar ^ 2 := by
      have hre := congrArg Complex.re iterate_two_normalizedDerivOfComplex_dombXi_dombTauStar
      rw [hA] at hre
      have hcast : -(3 / 128 : ℂ) * (ar : ℂ) ^ 2 = ((-(3 / 128 : ℝ) * ar ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re] at hre
      exact hre
    rw [hD2]
    exact mul_neg_of_pos_of_neg (div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num))
      (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos dombA_dombTauStar_re_pos))
  have hev_neg : ∀ᶠ t in 𝓝[>] (1 : ℝ), dxiGeod t < 0 := by
    have ht : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ • (dxiGeod (1 + h) - dxiGeod 1) < 0 :=
      hasDerivAt_dxiGeod_one.tendsto_slope_zero_right (Iio_mem_nhds hdd_neg)
    have hev_sub : ∀ᶠ h in 𝓝[>] (0 : ℝ), dxiGeod (1 + h) < 0 := by
      filter_upwards [ht, (self_mem_nhdsWithin : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h)] with h hs hh
      rw [hd1, sub_zero, smul_eq_mul] at hs
      exact (mul_neg_iff.mp hs).elim (·.2) (fun h2 ↦ absurd (inv_pos.mpr hh) (by linarith))
    have hmap : Tendsto (fun t : ℝ ↦ t - 1) (𝓝[>] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
          (by simp), eventually_nhdsWithin_of_forall fun _ (ht : 1 < _) ↦ sub_pos.mpr ht⟩
    exact (hmap.eventually hev_sub).mono fun t ht ↦ by simpa [add_sub_cancel] using ht
  obtain ⟨b, hb1, hb_neg⟩ := (nhdsGT_basis 1).eventually_iff.mp hev_neg
  let y₁ := min b ((1 + y) / 2)
  have hy₁_gt : 1 < y₁ := lt_min hb1 (by linarith)
  have hy₁_lt : y₁ < y := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨c, hcIoo, hc_eq⟩ := exists_hasDerivAt_eq_slope xiGeod dxiGeod hy₁_gt
    (xiGeod_continuousOn.mono fun t ht ↦ lt_of_lt_of_le one_pos ht.1)
    fun t ht ↦ hasDerivAt_xiGeod (lt_trans one_pos ht.1)
  have hc_neg : dxiGeod c < 0 := hb_neg ⟨hcIoo.1, hcIoo.2.trans_le (min_le_left _ _)⟩
  have hy₁_lt_val : xiGeod y₁ < 1 / 16 := by
    have h1 : xiGeod 1 = 1 / 16 := by
      rw [xiGeod_of_pos one_pos, dombGeodesic_one, dombXi_dombTauStar]; norm_num
    rw [hc_eq] at hc_neg
    have hnum : xiGeod y₁ - xiGeod 1 < 0 :=
      (div_neg_iff.mp hc_neg).elim (fun h ↦ absurd (sub_pos.mpr hy₁_gt) (by linarith)) (·.1)
    linarith
  obtain ⟨ym, hym_mem, hym_min⟩ := isCompact_Icc.exists_isMinOn ⟨1, by linarith, hy.le⟩
    (xiGeod_continuousOn.mono fun t ht ↦ lt_of_lt_of_le one_pos ht.1)
  have hym_le : xiGeod ym ≤ xiGeod y₁ := hym_min ⟨hy₁_gt.le, hy₁_lt.le⟩
  have hym_ne1 : ym ≠ 1 := by
    rintro rfl
    rw [xiGeod_of_pos one_pos, dombGeodesic_one, dombXi_dombTauStar] at hym_le
    norm_num at hym_le; linarith
  have hym_ney : ym ≠ y := by rintro rfl; linarith
  have hym_Ioo : ym ∈ Set.Ioo 1 y :=
    ⟨lt_of_le_of_ne hym_mem.1 hym_ne1.symm, lt_of_le_of_ne hym_mem.2 hym_ney⟩
  have hym_pos : 0 < ym := lt_trans one_pos hym_Ioo.1
  have hderiv_ym : dxiGeod ym = 0 :=
    (hym_min.isLocalMin (Icc_mem_nhds hym_Ioo.1 hym_Ioo.2)).hasDerivAt_eq_zero
      (hasDerivAt_xiGeod hym_pos)
  have hD_re : (D dombXi (dombGeodesic ym hym_pos)).re = 0 := by
    rw [dxiGeod_of_pos hym_pos] at hderiv_ym
    exact (mul_eq_zero.mp hderiv_ym).resolve_left
      (neg_ne_zero.mpr (div_ne_zero Real.pi_ne_zero (by positivity)))
  have hD_zero : D dombXi (dombGeodesic ym hym_pos) = 0 :=
    Complex.ext hD_re (im_normalizedDerivOfComplex_geod_eq_zero mdifferentiable_dombXi
      dombXi_dombGeodesic_im hym_pos)
  have hsq := normalizedDerivOfComplex_dombXi_div_sq (dombGeodesic ym hym_pos)
  rw [hD_zero, zero_div, zero_pow two_ne_zero] at hsq
  have hprod : (1 - 4 * dombXi (dombGeodesic ym hym_pos)) *
      (1 - 16 * dombXi (dombGeodesic ym hym_pos)) = 0 := by
    rcases mul_eq_zero.mp hsq.symm with h1 | h2
    · exact mul_eq_zero.mpr (Or.inl ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2
        (dombA_ne_zero (dombGeodesic ym hym_pos)))))
    · exact mul_eq_zero.mpr (Or.inr h2)
  have hre_pos : 0 < (dombXi (dombGeodesic ym hym_pos)).re := dombXi_dombGeodesic_re_pos ym hym_pos
  have hre_lt : (dombXi (dombGeodesic ym hym_pos)).re < 1 / 16 := by
    rw [← xiGeod_of_pos hym_pos]; exact hym_le.trans_lt hy₁_lt_val
  rcases mul_eq_zero.mp hprod with h4 | h16
  · have : dombXi (dombGeodesic ym hym_pos) = 1 / 4 := by linear_combination -h4 / 4
    have hre4 : (dombXi (dombGeodesic ym hym_pos)).re = 1 / 4 := by rw [this]; norm_num
    linarith
  · have : dombXi (dombGeodesic ym hym_pos) = 1 / 16 := by linear_combination -h16 / 16
    have hre16 : (dombXi (dombGeodesic ym hym_pos)).re = 1 / 16 := by rw [this]; norm_num
    linarith

/-- For $y > 1$, $\xi(\tau(y))$ lies in the open disk `Metric.ball 0 (1 / 16)`. -/
theorem dombXi_dombGeodesic_mem_ball {y : ℝ} (hy : 1 < y) :
    dombXi (dombGeodesic y (by positivity)) ∈ Metric.ball (0 : ℂ) (1 / 16) := by
  have hy0 : 0 < y := by positivity
  have hreal : dombXi (dombGeodesic y hy0) = ((dombXi (dombGeodesic y hy0)).re : ℂ) :=
    Complex.ext rfl (dombXi_dombGeodesic_im y hy0)
  rw [Metric.mem_ball, dist_zero_right, hreal, Complex.norm_real,
    Real.norm_of_nonneg (dombXi_dombGeodesic_re_pos y hy0).le]
  exact dombXi_dombGeodesic_re_lt hy

/-- For $0 < y < 1$, $\xi(\tau(y))$ also lies in `Metric.ball 0 (1 / 16)`. -/
theorem dombXi_dombGeodesic_mem_ball_of_lt_one {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    dombXi (dombGeodesic y hy0) ∈ Metric.ball (0 : ℂ) (1 / 16) := by
  have hW : dombXi (dombGeodesic y hy0) = dombXi (dombGeodesic (1 / y) (one_div_pos.mpr hy0)) := by
    rw [← dombW_smul_dombGeodesic y hy0, dombXi_dombW_smul]
  rw [hW]; exact dombXi_dombGeodesic_mem_ball (one_lt_one_div hy0 hy1)

/-- Coordinate derivative $A'(\tau_*) = 2i\sqrt{3}\,A(\tau_*)$ at the elliptic fixed point. -/
theorem deriv_dombA_dombTauStar :
    deriv (dombA ∘ ofComplex) (dombTauStar : ℂ) =
      2 * Complex.I * Real.sqrt 3 * dombA dombTauStar := by
  have hev_lhs : (fun w : ℂ ↦ (dombA ∘ ofComplex) ↑(dombW • ofComplex w)) =ᶠ[𝓝 (dombTauStar : ℂ)]
      fun w : ℂ ↦ -((6 * w - 3) ^ 2 / 3) * (dombA ∘ ofComplex) w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds dombTauStar.im_pos] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply]
    exact dombA_dombW_smul ⟨w, hw⟩
  have hA_at : HasDerivAt (dombA ∘ ofComplex) (deriv (dombA ∘ ofComplex) (dombTauStar : ℂ))
      (dombTauStar : ℂ) :=
    (UpperHalfPlane.mdifferentiableAt_iff.mp (mdifferentiable_dombA dombTauStar)).hasDerivAt
  have hA_at' : HasDerivAt (dombA ∘ ofComplex) (deriv (dombA ∘ ofComplex) (dombTauStar : ℂ))
      ↑(dombW • ofComplex (dombTauStar : ℂ)) := by
    simpa [ofComplex_apply, dombW_smul_dombTauStar] using hA_at
  have hlhs : HasDerivAt (fun w : ℂ ↦ (dombA ∘ ofComplex) ↑(dombW • ofComplex w))
      (-deriv (dombA ∘ ofComplex) (dombTauStar : ℂ)) (dombTauStar : ℂ) :=
    (hA_at'.comp (dombTauStar : ℂ)
      hasStrictDerivAt_dombW_smul_dombTauStar.hasDerivAt).congr_deriv (by ring)
  have hpoly : HasDerivAt (fun w : ℂ ↦ -((6 * w - 3) ^ 2 / 3))
      (-4 * (6 * (dombTauStar : ℂ) - 3)) (dombTauStar : ℂ) := by
    have hlin : HasDerivAt (fun w : ℂ ↦ 6 * w - 3) 6 (dombTauStar : ℂ) := by
      simpa using ((hasDerivAt_id (dombTauStar : ℂ)).const_mul 6).sub_const 3
    convert ((hlin.pow 2).div_const 3).neg using 1; ring
  have hval : -((6 * (dombTauStar : ℂ) - 3) ^ 2 / 3) = 1 := by
    rw [six_mul_dombTauStar_sub_three]
    have hsq : (Complex.I * Real.sqrt 3) ^ 2 = -3 := by
      calc (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 =
            Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 := by ring
        _ = -3 := by rw [Complex.I_sq, sqrt3_sq_complex]; ring
    rw [hsq]; norm_num
  have hrhs := hpoly.fun_mul hA_at
  have heq : -deriv (dombA ∘ ofComplex) (dombTauStar : ℂ) =
      (-4 * (6 * (dombTauStar : ℂ) - 3)) * dombA dombTauStar +
        1 * deriv (dombA ∘ ofComplex) (dombTauStar : ℂ) := by
    rw [← hlhs.deriv, hev_lhs.deriv_eq, hrhs.deriv, hval]; simp [ofComplex_apply]
  rw [six_mul_dombTauStar_sub_three] at heq; linear_combination -heq / 2

/-- Normalized derivative $DA(\tau_*) = \frac{\sqrt{3}}{\pi} A(\tau_*)$ at `dombTauStar`. -/
theorem normalizedDerivOfComplex_dombA_dombTauStar :
    D dombA dombTauStar = ((Real.sqrt 3 / Real.pi : ℝ) : ℂ) * dombA dombTauStar := by
  rw [normalizedDerivOfComplex, deriv_dombA_dombTauStar]
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  push_cast; field_simp [h2piI]

end FixedPointAndGeodesic

end Papers.arxiv_2604_06239

end
