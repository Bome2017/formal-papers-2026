module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Vinet, Alexei Zhedanov, "Morse momentum
   wavefunctions and rational functions", arXiv:2606.24401 (v1),
   https://arxiv.org/abs/2606.24401. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24401.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.MeixnerPollaczekZeros
public import PaperLib.Analysis.SpecialFunctions.VerticalGammaProduct

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Relation with Meixner--Pollaczek Polynomials and Zeros of Morse Wavefunctions

This module formalizes Section 6 of Vinet and Zhedanov ("Relation with Meixner--Pollaczek
polynomials and zeros"), proved under standard Lean axioms:

1. Hypergeometric reversal transformation `(6.1)` (`ordinaryHypergeometric_neg_natCast_inv`).
2. Rational factorization `(6.2)-(6.3)` (`morseRationalR_eq_factor_mul_morsePolyV`),
   agreement with the Sun--Dong momentum wavefunction (`morseMomPsi_eq_morseMomPsiSD`), and exact
   degree (`natDegree_morsePolyVPoly`).
3. Identification `(6.4)-(6.7)` of the pole-free polynomial $V_n(p)$ with shifted
   Meixner--Pollaczek polynomials `Polynomial.meixnerPollaczek (g - n) (π / 2) n`
   (`morsePolyV_eq_eval_meixnerPollaczek`, `morsePolyVPoly_eq_C_mul_meixnerPollaczek_comp`).
4. Theorem `thm:zeros`: for $1/2 \le g$ and $n \le \lfloor g - 1/2 \rfloor$, `morsePolyVPoly` is
   separable with $n$ simple zeros `morseZero g n k` lying on $\mathrm{Im}\, p = -1/2$, no
   real zeros, exact characterization of the zeros of `morseMomPsi` on the non-pole half-plane
   $\mathrm{Im}\, p < g - n - 1/2$ (and general pole-free locus), nonvanishing on
   $\mathbb{R}$ for $n < g - 1/2$, and analytic simplicity (`deriv ≠ 0`) of every zero of
   `morseMomPsi`.
5. Remark: concrete non-constant-parameter witnesses at $g = 5/2$ and $g = 7/2$ showing that the
   sequence $V_0, V_1, \dots, V_N$ does not satisfy a single fixed-parameter Meixner--Pollaczek
   three-term recurrence.
-/

public section

namespace Papers.arxiv_2606_24401

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology

/-! ### 1. Hypergeometric Reversal Transformation (6.1) -/

private lemma ascPochhammer_eval_ne_zero_of_forall {n : ℕ} {a : ℂ}
    (ha : ∀ k < n, a + (k : ℂ) ≠ 0) : (ascPochhammer ℂ n).eval a ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, h0⟩
  exact ha k hk (by linear_combination h0)

private lemma ascPochhammer_eval_one_sub_sub_nat_mul_complex {k n : ℕ} (hk : k ≤ n) (u : ℂ) :
    (ascPochhammer ℂ k).eval (1 - u - (n : ℂ)) * (ascPochhammer ℂ (n - k)).eval u =
      (-1 : ℂ) ^ k * (ascPochhammer ℂ n).eval u := by
  have href := ascPochhammer_eval_neg_eq_descPochhammer ℂ
    (-(1 - (u + ((n - k : ℕ) : ℂ)) - (k : ℂ))) k
  rw [neg_neg, descPochhammer_eval_eq_ascPochhammer] at href
  have harg : 1 - (u + ((n - k : ℕ) : ℂ)) - (k : ℂ) = 1 - u - (n : ℂ) := by
    rw [Nat.cast_sub hk]; ring
  rw [harg] at href
  have harg2 : -(1 - u - (n : ℂ)) - (k : ℂ) + 1 = u + ((n - k : ℕ) : ℂ) := by
    rw [Nat.cast_sub hk]; ring
  rw [harg2] at href
  have hmul := congrArg (eval u) (ascPochhammer_mul ℂ (n - k) k)
  rw [Nat.sub_add_cancel hk, eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at hmul
  rw [href]
  linear_combination (-1 : ℂ) ^ k * hmul

/-- Hypergeometric reversal transformation for terminating ${}_2\mathrm{F}_1(-n, \beta;
\gamma; z)$:
$${}_2\mathrm{F}_1(-n, \beta; \gamma; z) = \frac{(\beta)_n}{(\gamma)_n}(-z)^n
  {}_2\mathrm{F}_1(-n, 1 - \gamma - n; 1 - \beta - n; z^{-1}).$$ -/
theorem ordinaryHypergeometric_neg_natCast_inv (n : ℕ) (β γ z : ℂ) (hz : z ≠ 0)
    (hγ : ∀ k < n, γ + (k : ℂ) ≠ 0) (hβ : ∀ k < n, β + (k : ℂ) ≠ 0) :
    ordinaryHypergeometric (-(n : ℂ)) β γ z =
      (ascPochhammer ℂ n).eval β / (ascPochhammer ℂ n).eval γ * (-z) ^ n *
        ordinaryHypergeometric (-(n : ℂ)) (1 - γ - (n : ℂ)) (1 - β - (n : ℂ)) z⁻¹ := by
  have hβn : (ascPochhammer ℂ n).eval β ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hβ
  have hγn : (ascPochhammer ℂ n).eval γ ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hγ
  rw [Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose, mul_sum]
  rw [← sum_range_reflect (fun k ↦ (-1 : ℂ) ^ k * (n.choose k : ℂ) *
    ((ascPochhammer ℂ k).eval β / (ascPochhammer ℂ k).eval γ) * z ^ k) (n + 1)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm hkn]
  have hβ_rel := ascPochhammer_eval_one_sub_sub_nat_mul_complex hkn β
  have hγ_rel := ascPochhammer_eval_one_sub_sub_nat_mul_complex hkn γ
  have hβ1 : (ascPochhammer ℂ k).eval (1 - β - (n : ℂ)) ≠ 0 :=
    left_ne_zero_of_mul (hβ_rel.symm ▸ mul_ne_zero (pow_ne_zero k (by norm_num)) hβn)
  have hγ1 : (ascPochhammer ℂ k).eval (1 - γ - (n : ℂ)) ≠ 0 :=
    left_ne_zero_of_mul (hγ_rel.symm ▸ mul_ne_zero (pow_ne_zero k (by norm_num)) hγn)
  have hβ_nk : (ascPochhammer ℂ (n - k)).eval β =
      (-1 : ℂ) ^ k * (ascPochhammer ℂ n).eval β /
        (ascPochhammer ℂ k).eval (1 - β - (n : ℂ)) :=
    eq_div_of_mul_eq hβ1 (by linear_combination hβ_rel)
  have hγ_nk : (ascPochhammer ℂ (n - k)).eval γ =
      (-1 : ℂ) ^ k * (ascPochhammer ℂ n).eval γ /
        (ascPochhammer ℂ k).eval (1 - γ - (n : ℂ)) :=
    eq_div_of_mul_eq hγ1 (by linear_combination hγ_rel)
  have hz_pow : z ^ (n - k) = z ^ n * (z⁻¹) ^ k := by
    have hpow : z ^ n = z ^ (n - k) * z ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [inv_pow]
    field_simp [pow_ne_zero k hz]
    exact hpow.symm
  have hsign : (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ k := by
    have hadd : (-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ k = (-1 : ℂ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    linear_combination (-1 : ℂ) ^ k * hadd - (-1 : ℂ) ^ (n - k) * hsq
  rw [hβ_nk, hγ_nk, hz_pow, hsign, neg_eq_neg_one_mul, mul_pow]
  field_simp [hγn, hβ1, pow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0)]
  ring

/-! ### 2. Rational Factorization (6.2)-(6.3) and Sun--Dong Agreement -/

private lemma ascPochhammer_add_one_sub_two_ne_zero_of_two_sub_two {g : ℂ} {n : ℕ}
    (hg : ∀ k < n, 2 * g - 2 * (n : ℂ) + (k : ℂ) ≠ 0) :
    ∀ k < n, ((n : ℂ) + 1 - 2 * g) + (k : ℂ) ≠ 0 := by
  intro k hk h0
  have hj : n - 1 - k < n := by omega
  apply hg (n - 1 - k) hj
  have hcast : ((n - 1 - k : ℕ) : ℂ) = (n : ℂ) - 1 - (k : ℂ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  linear_combination -h0

/-- Rational factorization away from the rational poles and parameter zeros:
$R_n(p) = (-1/2)^n \frac{(n + 1 - 2g)_n}{(3/2 - g - \mathrm{i} p)_n} V_n(p)$. -/
theorem morseRationalR_eq_factor_mul_morsePolyV (g : ℂ) (n : ℕ) (p : ℂ)
    (hp : ∀ k < n, 3 / 2 - g - Complex.I * p + (k : ℂ) ≠ 0)
    (hg : ∀ k < n, 2 * g - 2 * (n : ℂ) + (k : ℂ) ≠ 0) :
    morseRationalR g n p =
      (-1 / 2 : ℂ) ^ n * (ascPochhammer ℂ n).eval ((n : ℂ) + 1 - 2 * g) /
        (ascPochhammer ℂ n).eval (3 / 2 - g - Complex.I * p) * morsePolyV g n p := by
  have hβ := ascPochhammer_add_one_sub_two_ne_zero_of_two_sub_two hg
  have hrev := ordinaryHypergeometric_neg_natCast_inv n ((n : ℂ) + 1 - 2 * g)
    (3 / 2 - g - Complex.I * p) (1 / 2 : ℂ) (by norm_num) hp hβ
  rw [morseRationalR_apply, morsePolyV_apply]
  have harg1 : (-Complex.I * p - g + 3 / 2 : ℂ) = 3 / 2 - g - Complex.I * p := by ring
  have harg2 : 1 - (3 / 2 - g - Complex.I * p) - (n : ℂ) =
      g - (n : ℂ) + Complex.I * p - 1 / 2 := by ring
  have harg3 : 1 - ((n : ℂ) + 1 - 2 * g) - (n : ℂ) = 2 * g - 2 * (n : ℂ) := by ring
  have hinv : (1 / 2 : ℂ)⁻¹ = 2 := by norm_num
  have hneg : -(1 / 2 : ℂ) = (-1 / 2 : ℂ) := by norm_num
  rw [harg1, hrev, harg2, harg3, hinv, hneg]
  ring

/-- Agreement between `morseMomPsi` and the Sun--Dong wavefunction `morseMomPsiSD` via
`Complex.Gamma_div_ascPochhammer_one_sub`:
$\Psi_n(p) = \Psi_n^{\mathrm{SD}}(p)$ with $K_n = \kappa_n (1/2)^n (n + 1 - 2g)_n$. -/
theorem morseMomPsi_eq_morseMomPsiSD (g κ_n : ℂ) (n : ℕ) (p : ℂ)
    (hp : ∀ k < n, 3 / 2 - g - Complex.I * p + (k : ℂ) ≠ 0)
    (hg : ∀ k < n, 2 * g - 2 * (n : ℂ) + (k : ℂ) ≠ 0) :
    morseMomPsi g κ_n n p =
      morseMomPsiSD g
        (κ_n * (1 / 2 : ℂ) ^ n * (ascPochhammer ℂ n).eval ((n : ℂ) + 1 - 2 * g)) n p := by
  have hk : ∀ j < n, g - 1 / 2 + Complex.I * p - ((j + 1 : ℕ) : ℂ) ≠ 0 := by
    intro j hj h0
    apply hp j hj
    push_cast at h0
    linear_combination -h0
  have hGamma := Complex.Gamma_div_ascPochhammer_one_sub (a := g - 1 / 2) (z := Complex.I * p) hk
  rw [show 1 - (g - 1 / 2) - Complex.I * p = 3 / 2 - g - Complex.I * p by ring,
    show g - 1 / 2 - (n : ℂ) + Complex.I * p = g - (n : ℂ) - 1 / 2 + Complex.I * p by ring]
    at hGamma
  rw [morseMomPsi_apply, morseGroundMomPsi_apply,
    morseRationalR_eq_factor_mul_morsePolyV g n p hp hg, morseMomPsiSD_eq_mul_morsePolyV]
  have hpows : (-1 / 2 : ℂ) ^ n * (-1 : ℂ) ^ n = (1 / 2 : ℂ) ^ n := by
    rw [← mul_pow]; congr 1; norm_num
  calc
    κ_n * (g ^ (-Complex.I * p) * Complex.Gamma (g - 1 / 2 + Complex.I * p)) *
        ((-1 / 2 : ℂ) ^ n * (ascPochhammer ℂ n).eval ((n : ℂ) + 1 - 2 * g) /
          (ascPochhammer ℂ n).eval (3 / 2 - g - Complex.I * p) * morsePolyV g n p)
        = κ_n * (ascPochhammer ℂ n).eval ((n : ℂ) + 1 - 2 * g) * (-1 / 2 : ℂ) ^ n *
            (Complex.Gamma (g - 1 / 2 + Complex.I * p) /
              (ascPochhammer ℂ n).eval (3 / 2 - g - Complex.I * p)) *
            g ^ (-Complex.I * p) * morsePolyV g n p := by ring
    _ = κ_n * (1 / 2 : ℂ) ^ n * (ascPochhammer ℂ n).eval ((n : ℂ) + 1 - 2 * g) *
          Complex.Gamma (g - (n : ℂ) - 1 / 2 + Complex.I * p) *
          g ^ (-Complex.I * p) * morsePolyV g n p := by
        rw [hGamma]
        linear_combination (κ_n * (ascPochhammer ℂ n).eval ((n : ℂ) + 1 - 2 * g) *
          Complex.Gamma (g - (n : ℂ) - 1 / 2 + Complex.I * p) *
          g ^ (-Complex.I * p) * morsePolyV g n p) * hpows

/-! ### 3. Meixner--Pollaczek Identification (6.4)-(6.7) -/

private lemma exp_I_mul_nat_mul_pi_div_two (n : ℕ) :
    Complex.exp (Complex.I * (n : ℂ) * ((Real.pi : ℂ) / 2)) = Complex.I ^ n := by
  have h1 : Complex.exp ((((Real.pi : ℂ) / 2) * Complex.I)) = Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  rw [show Complex.I * (n : ℂ) * ((Real.pi : ℂ) / 2) =
      (n : ℂ) * (((Real.pi : ℂ) / 2) * Complex.I) by ring,
    Complex.exp_nat_mul, h1]

private lemma one_sub_exp_neg_two_mul_I_pi_div_two :
    1 - Complex.exp (-2 * Complex.I * ((Real.pi : ℂ) / 2)) = 2 := by
  rw [show -2 * Complex.I * ((Real.pi : ℂ) / 2) = -((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- Identification of $V_n(p)$ with the shifted Meixner--Pollaczek polynomial
$P_n^{(g - n)}(p + \mathrm{i}/2; \pi/2)$ whenever $(2g - 2n)_n \ne 0$. -/
theorem morsePolyV_eq_eval_meixnerPollaczek (g : ℂ) (n : ℕ) (p : ℂ)
    (hg : ∀ k < n, 2 * g - 2 * (n : ℂ) + (k : ℂ) ≠ 0) :
    morsePolyV g n p =
      ((n ! : ℂ) / ((ascPochhammer ℂ n).eval (2 * g - 2 * (n : ℂ)) * Complex.I ^ n)) *
        (meixnerPollaczek (g - (n : ℂ)) ((Real.pi : ℂ) / 2) n).eval
          (p + Complex.I / 2) := by
  have hlam : ∀ k < n, 2 * (g - (n : ℂ)) + (k : ℂ) ≠ 0 := fun k hk h0 ↦
    hg k hk (by linear_combination h0)
  have hev := eval_meixnerPollaczek_eq_ordinaryHypergeometric (g - (n : ℂ)) ((Real.pi : ℂ) / 2)
    (p + Complex.I / 2) n hlam
  have hparam1 : g - (n : ℂ) + Complex.I * (p + Complex.I / 2) =
      g - (n : ℂ) + Complex.I * p - 1 / 2 := by
    linear_combination (1 / 2 : ℂ) * Complex.I_sq
  have hparam2 : 2 * (g - (n : ℂ)) = 2 * g - 2 * (n : ℂ) := by ring
  rw [hparam1, hparam2, exp_I_mul_nat_mul_pi_div_two, one_sub_exp_neg_two_mul_I_pi_div_two,
    ← morsePolyV_apply] at hev
  set P := (ascPochhammer ℂ n).eval (2 * g - 2 * (n : ℂ))
  have hpoch : P ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hg
  have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hIn : Complex.I ^ n ≠ 0 := pow_ne_zero n Complex.I_ne_zero
  rw [hev]
  field_simp [hpoch, hfac, hIn]

/-- Polynomial identity in $\mathbb{C}[X]$ identifying `morsePolyVPoly g n` as a nonzero scalar
multiple of `(meixnerPollaczek (g - n) (π / 2) n).comp (X + C (I / 2))`. -/
theorem morsePolyVPoly_eq_C_mul_meixnerPollaczek_comp (g : ℂ) (n : ℕ)
    (hg : ∀ k < n, 2 * g - 2 * (n : ℂ) + (k : ℂ) ≠ 0) :
    morsePolyVPoly g n =
      C ((n ! : ℂ) / ((ascPochhammer ℂ n).eval (2 * g - 2 * (n : ℂ)) * Complex.I ^ n)) *
        (meixnerPollaczek (g - (n : ℂ)) ((Real.pi : ℂ) / 2) n).comp
          (X + C (Complex.I / 2)) := by
  refine Polynomial.funext fun p ↦ ?_
  rw [eval_morsePolyVPoly, morsePolyV_eq_eval_meixnerPollaczek g n p hg, eval_mul, eval_C,
    eval_comp, eval_add, eval_X, eval_C]

/-- Exact degree of the polynomial factor `morsePolyVPoly g n`: when
$\forall k < n, 2g - 2n + k \ne 0$, `(morsePolyVPoly g n).natDegree = n`. -/
theorem natDegree_morsePolyVPoly (g : ℂ) (n : ℕ)
    (hg : ∀ k < n, 2 * g - 2 * (n : ℂ) + (k : ℂ) ≠ 0) :
    (morsePolyVPoly g n).natDegree = n := by
  rw [morsePolyVPoly_eq_C_mul_meixnerPollaczek_comp g n hg]
  have hpoch : (ascPochhammer ℂ n).eval (2 * g - 2 * (n : ℂ)) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall hg
  have hc : ((n ! : ℂ) /
      ((ascPochhammer ℂ n).eval (2 * g - 2 * (n : ℂ)) * Complex.I ^ n)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
      (mul_ne_zero hpoch (pow_ne_zero n Complex.I_ne_zero))
  have hsin : Complex.sin ((Real.pi : ℂ) / 2) ≠ 0 := by
    rw [Complex.sin_pi_div_two]
    exact one_ne_zero
  rw [natDegree_C_mul hc, natDegree_comp, natDegree_meixnerPollaczek (g - (n : ℂ)) hsin n,
    natDegree_X_add_C, mul_one]

/-! ### 4. Zeros of $V_n(p)$ and $\Psi_n(p)$ (Theorem `thm:zeros`) -/

private lemma boundState_two_sub_two_ne_zero_complex {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) (k : ℕ) :
    2 * (g : ℂ) - 2 * (n : ℂ) + (k : ℂ) ≠ 0 := by
  have hsub := half_le_sub_of_le_morseBoundCount hg hn
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := k.cast_nonneg
  have hpos : (0 : ℝ) < 2 * g - 2 * (n : ℝ) + (k : ℝ) := by linarith
  exact_mod_cast hpos.ne'

private lemma boundState_sub_add_one_ne_zero_complex {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) {k : ℕ} (hk : k < n) :
    ((n : ℂ) + 1 - 2 * (g : ℂ)) + (k : ℂ) ≠ 0 := by
  have hsub := half_le_sub_of_le_morseBoundCount hg hn
  have hkn : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
  have hneg : (n : ℝ) + 1 - 2 * g + (k : ℝ) < 0 := by linarith
  exact_mod_cast hneg.ne

private lemma boundState_half_sub_lt {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) : (0 : ℝ) < g - (n : ℝ) := by
  linarith [half_le_sub_of_le_morseBoundCount hg hn]

private lemma sin_pi_div_two_ne_zero : Real.sin (Real.pi / 2) ≠ 0 := by
  rw [Real.sin_pi_div_two]
  exact one_ne_zero

/-- For $1/2 \le g$ and $n \le \lfloor g - 1/2 \rfloor$, `morsePolyVPoly (g : ℂ) n` is separable
over $\mathbb{C}$. -/
theorem separable_morsePolyVPoly {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) : (morsePolyVPoly (g : ℂ) n).Separable := by
  have h2g : ∀ k < n, 2 * (g : ℂ) - 2 * (n : ℂ) + (k : ℂ) ≠ 0 :=
    fun k _ ↦ boundState_two_sub_two_ne_zero_complex hg hn k
  rw [morsePolyVPoly_eq_C_mul_meixnerPollaczek_comp (g : ℂ) n h2g]
  have hpoch : (ascPochhammer ℂ n).eval (2 * (g : ℂ) - 2 * (n : ℂ)) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall h2g
  have hc : ((n ! : ℂ) /
      ((ascPochhammer ℂ n).eval (2 * (g : ℂ) - 2 * (n : ℂ)) * Complex.I ^ n)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
      (mul_ne_zero hpoch (pow_ne_zero n Complex.I_ne_zero))
  have hmp_sep : (meixnerPollaczek ((g : ℂ) - (n : ℂ)) ((Real.pi : ℂ) / 2) n).Separable := by
    have hlam := boundState_half_sub_lt hg hn
    simpa [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_ofNat]
      using separable_meixnerPollaczek hlam sin_pi_div_two_ne_zero n
  exact Separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
    (hmp_sep.comp_X_add_C (Complex.I / 2))

/-- For $1/2 \le g$ and $n \le \lfloor g - 1/2 \rfloor$, all roots of `morsePolyVPoly (g : ℂ) n`
are simple (`Nodup`). -/
theorem nodup_roots_morsePolyVPoly {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) : (morsePolyVPoly (g : ℂ) n).roots.Nodup :=
  Polynomial.nodup_roots (separable_morsePolyVPoly hg hn)

/-- For $1/2 \le g$ and $n \le \lfloor g - 1/2 \rfloor$, every zero of $V_n(p)$ lies on the
horizontal line $\mathrm{Im}\, p = -1/2$. -/
theorem im_eq_neg_half_of_morsePolyV_eq_zero {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) {p : ℂ} (hp : morsePolyV (g : ℂ) n p = 0) :
    p.im = -1 / 2 := by
  have h2g : ∀ k < n, 2 * (g : ℂ) - 2 * (n : ℂ) + (k : ℂ) ≠ 0 :=
    fun k _ ↦ boundState_two_sub_two_ne_zero_complex hg hn k
  rw [morsePolyV_eq_eval_meixnerPollaczek (g : ℂ) n p h2g] at hp
  have hpoch : (ascPochhammer ℂ n).eval (2 * (g : ℂ) - 2 * (n : ℂ)) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall h2g
  have hc : ((n ! : ℂ) /
      ((ascPochhammer ℂ n).eval (2 * (g : ℂ) - 2 * (n : ℂ)) * Complex.I ^ n)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
      (mul_ne_zero hpoch (pow_ne_zero n Complex.I_ne_zero))
  have hev : (meixnerPollaczek (((g - (n : ℝ) : ℝ) : ℂ))
      (((Real.pi / 2 : ℝ) : ℂ)) n).eval (p + Complex.I / 2) = 0 := by
    simpa [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_ofNat]
      using (mul_eq_zero.mp hp).resolve_left hc
  have him := im_eq_zero_of_eval_meixnerPollaczek_eq_zero (boundState_half_sub_lt hg hn)
    sin_pi_div_two_ne_zero n hev
  simp only [Complex.add_im, Complex.div_ofNat_im, Complex.I_im] at him
  linarith

/-- For $1/2 \le g$ and $n \le \lfloor g - 1/2 \rfloor$, $V_n(p) \ne 0$ for all real
$p \in \mathbb{R}$. -/
theorem morsePolyV_ne_zero_of_real {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) (p : ℝ) : morsePolyV (g : ℂ) n (p : ℂ) ≠ 0 := by
  intro hp
  have him := im_eq_neg_half_of_morsePolyV_eq_zero hg hn hp
  rw [Complex.ofReal_im] at him
  norm_num at him

/-- The $k$-th ordered complex zero of $V_n(p)$ (and of $\Psi_n(p)$) for $k : \mathrm{Fin}\; n$,
obtained by shifting the real Meixner--Pollaczek zero by $-\mathrm{i}/2$. -/
@[nolint defsWithUnderscore]
def morseZero (g : ℝ) (n : ℕ) (k : Fin n) : ℂ :=
  (meixnerPollaczekZero (g - (n : ℝ)) (Real.pi / 2) n k : ℂ) - Complex.I / 2

/-- Function-level unfolding of `morseZero`. -/
theorem morseZero_def :
    morseZero = fun (g : ℝ) (n : ℕ) (k : Fin n) ↦
      (meixnerPollaczekZero (g - (n : ℝ)) (Real.pi / 2) n k : ℂ) - Complex.I / 2 := by
  rfl

/-- Pointwise evaluation formula for `morseZero`. -/
@[simp]
theorem morseZero_apply (g : ℝ) (n : ℕ) (k : Fin n) :
    morseZero g n k =
      (meixnerPollaczekZero (g - (n : ℝ)) (Real.pi / 2) n k : ℂ) - Complex.I / 2 := by
  rfl

/-- Every zero `morseZero g n k` lies on the horizontal line $\mathrm{Im}\, p = -1/2$. -/
theorem morseZero_im (g : ℝ) (n : ℕ) (k : Fin n) : (morseZero g n k).im = -1 / 2 := by
  simp only [morseZero_apply, Complex.sub_im, Complex.ofReal_im, Complex.div_ofNat_im,
    Complex.I_im, zero_sub]
  norm_num

/-- For $1/2 \le g$ and $n \le \lfloor g - 1/2 \rfloor$, the real parts of `morseZero g n k` are
strictly increasing in `k : Fin n`. -/
theorem strictMono_re_morseZero {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) :
    StrictMono fun k : Fin n ↦ (morseZero g n k).re := by
  intro i j hij
  simp only [morseZero_apply, Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re,
    Complex.I_re, zero_div, sub_zero]
  exact strictMono_meixnerPollaczekZero (boundState_half_sub_lt hg hn)
    sin_pi_div_two_ne_zero n hij

/-- For $1/2 \le g$ and $n \le \lfloor g - 1/2 \rfloor$, `morseZero g n : Fin n → ℂ` is
injective. -/
theorem injective_morseZero {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ} (hn : n ≤ morseBoundCount g) :
    Function.Injective (morseZero g n) := by
  intro i j hij
  exact (strictMono_re_morseZero hg hn).injective (congrArg Complex.re hij)

/-- `morsePolyV (g : ℂ) n` vanishes at `morseZero g n k`. -/
theorem morsePolyV_morseZero {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ} (hn : n ≤ morseBoundCount g)
    (k : Fin n) : morsePolyV (g : ℂ) n (morseZero g n k) = 0 := by
  have h2g : ∀ j < n, 2 * (g : ℂ) - 2 * (n : ℂ) + (j : ℂ) ≠ 0 :=
    fun j _ ↦ boundState_two_sub_two_ne_zero_complex hg hn j
  rw [morsePolyV_eq_eval_meixnerPollaczek (g : ℂ) n (morseZero g n k) h2g, morseZero_apply,
    sub_add_cancel]
  have hev := eval_meixnerPollaczek_zero (boundState_half_sub_lt hg hn)
    sin_pi_div_two_ne_zero n k
  have hcast :
      (meixnerPollaczek ((g : ℂ) - (n : ℂ)) ((Real.pi : ℂ) / 2) n).eval
          (meixnerPollaczekZero (g - (n : ℝ)) (Real.pi / 2) n k : ℂ) = 0 := by
    simpa [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_ofNat]
      using hev
  rw [hcast, mul_zero]

/-- Each `morseZero g n k` is a root of `morsePolyVPoly (g : ℂ) n`. -/
theorem morseZero_mem_roots_morsePolyVPoly {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) (k : Fin n) :
    morseZero g n k ∈ (morsePolyVPoly (g : ℂ) n).roots := by
  rw [mem_roots (separable_morsePolyVPoly hg hn).ne_zero, IsRoot.def, eval_morsePolyVPoly]
  exact morsePolyV_morseZero hg hn k

private lemma image_morseZero_subset_roots_toFinset {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) :
    Finset.univ.image (morseZero g n) ⊆ (morsePolyVPoly (g : ℂ) n).roots.toFinset := by
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
  exact Multiset.mem_toFinset.mpr (morseZero_mem_roots_morsePolyVPoly hg hn k)

/-- For $1/2 \le g$ and $n \le \lfloor g - 1/2 \rfloor$, `morsePolyVPoly (g : ℂ) n` has $n$
complex roots counted with multiplicity. -/
theorem card_roots_morsePolyVPoly {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) : (morsePolyVPoly (g : ℂ) n).roots.card = n := by
  classical
  have h2g : ∀ j < n, 2 * (g : ℂ) - 2 * (n : ℂ) + (j : ℂ) ≠ 0 :=
    fun j _ ↦ boundState_two_sub_two_ne_zero_complex hg hn j
  have hScard : (Finset.univ.image (morseZero g n)).card = n := by
    rw [Finset.card_image_of_injective _ (injective_morseZero hg hn), Finset.card_fin]
  have h1 := Finset.card_le_card (image_morseZero_subset_roots_toFinset hg hn)
  rw [hScard] at h1
  have h2 := Multiset.toFinset_card_le (morsePolyVPoly (g : ℂ) n).roots
  have h3 : (morsePolyVPoly (g : ℂ) n).roots.card ≤ n :=
    (card_roots' (morsePolyVPoly (g : ℂ) n)).trans_eq (natDegree_morsePolyVPoly (g : ℂ) n h2g)
  omega

/-- Complete root characterization: for $1/2 \le g$ and $n \le \lfloor g - 1/2 \rfloor$,
$p \in \mathrm{roots}(V_n)$ iff $p = \mathrm{morseZero}\; g\; n\; k$ for some
$k : \mathrm{Fin}\; n$. -/
theorem mem_roots_morsePolyVPoly_iff_exists_morseZero {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) {p : ℂ} :
    p ∈ (morsePolyVPoly (g : ℂ) n).roots ↔ ∃ k : Fin n, morseZero g n k = p := by
  classical
  have hcard_le : (morsePolyVPoly (g : ℂ) n).roots.toFinset.card ≤
      (Finset.univ.image (morseZero g n)).card := by
    rw [Finset.card_image_of_injective _ (injective_morseZero hg hn), Finset.card_fin]
    exact (Multiset.toFinset_card_le _).trans (card_roots_morsePolyVPoly hg hn).le
  have hEq :=
    Finset.eq_of_subset_of_card_le (image_morseZero_subset_roots_toFinset hg hn) hcard_le
  rw [← Multiset.mem_toFinset, ← hEq, Finset.mem_image]
  simp

/-- Simplicity of the zeros of $V_n$: the complex derivative of `morsePolyV (g : ℂ) n` is
nonzero at every `morseZero g n k`. -/
theorem deriv_morsePolyV_morseZero_ne_zero {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) (k : Fin n) :
    deriv (fun q ↦ morsePolyV (g : ℂ) n q) (morseZero g n k) ≠ 0 := by
  have hfun : (fun q ↦ morsePolyV (g : ℂ) n q) = fun q ↦ (morsePolyVPoly (g : ℂ) n).eval q :=
    funext fun q ↦ (eval_morsePolyVPoly (g : ℂ) n q).symm
  rw [hfun, Polynomial.deriv]
  have hev : (morsePolyVPoly (g : ℂ) n).eval (morseZero g n k) = 0 := by
    rw [eval_morsePolyVPoly]
    exact morsePolyV_morseZero hg hn k
  exact (separable_morsePolyVPoly hg hn).eval₂_derivative_ne_zero (RingHom.id ℂ) hev

/-- General pole-free locus characterization: whenever $g \ne 0$, $\kappa_n \ne 0$,
$(3/2 - g - \mathrm{i} p)_n \ne 0$, $(2g - 2n)_n \ne 0$, and
$g - 1/2 + \mathrm{i} p \notin -\mathbb{N}$, $\Psi_n(p) = 0$ if and only if $V_n(p) = 0$. -/
theorem morseMomPsi_eq_zero_iff_of_pole_free {g κ_n : ℂ} (hg0 : g ≠ 0) (hκ : κ_n ≠ 0) {n : ℕ}
    {p : ℂ} (hp : (ascPochhammer ℂ n).eval (3 / 2 - g - Complex.I * p) ≠ 0)
    (h2g : ∀ k < n, 2 * g - 2 * (n : ℂ) + (k : ℂ) ≠ 0)
    (hΓ : ∀ m : ℕ, g - 1 / 2 + Complex.I * p ≠ -(m : ℂ)) :
    morseMomPsi g κ_n n p = 0 ↔ morsePolyV g n p = 0 := by
  have hp' : ∀ k < n, 3 / 2 - g - Complex.I * p + (k : ℂ) ≠ 0 := fun k hk h0 ↦
    hp (by rw [ascPochhammer_eval_eq_zero_iff]; exact ⟨k, hk, by linear_combination h0⟩)
  have hβn : (ascPochhammer ℂ n).eval ((n : ℂ) + 1 - 2 * g) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall
      (ascPochhammer_add_one_sub_two_ne_zero_of_two_sub_two h2g)
  have hcpow : g ^ (-Complex.I * p) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ hg0 h.1
  have hground : morseGroundMomPsi g p ≠ 0 := by
    rw [morseGroundMomPsi_apply]
    exact mul_ne_zero hcpow (Complex.Gamma_ne_zero hΓ)
  have hfac : (-1 / 2 : ℂ) ^ n * (ascPochhammer ℂ n).eval ((n : ℂ) + 1 - 2 * g) /
      (ascPochhammer ℂ n).eval (3 / 2 - g - Complex.I * p) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num)) hβn) hp
  rw [morseMomPsi_apply, morseRationalR_eq_factor_mul_morsePolyV g n p hp' h2g, mul_eq_zero,
    mul_eq_zero, mul_eq_zero]
  simp only [hκ, hground, hfac, false_or]

/-- General pole-free locus characterization in terms of polynomial roots of `morsePolyVPoly`. -/
theorem morseMomPsi_eq_zero_iff_mem_roots_of_pole_free {g κ_n : ℂ} (hg0 : g ≠ 0)
    (hκ : κ_n ≠ 0) {n : ℕ} {p : ℂ}
    (hp : (ascPochhammer ℂ n).eval (3 / 2 - g - Complex.I * p) ≠ 0)
    (h2g : ∀ k < n, 2 * g - 2 * (n : ℂ) + (k : ℂ) ≠ 0)
    (hΓ : ∀ m : ℕ, g - 1 / 2 + Complex.I * p ≠ -(m : ℂ)) :
    morseMomPsi g κ_n n p = 0 ↔ p ∈ (morsePolyVPoly g n).roots := by
  have hpoly_ne : morsePolyVPoly g n ≠ 0 := by
    have hdeg := natDegree_morsePolyVPoly g n h2g
    cases n with
    | zero =>
      intro h0
      have h1 := eval_morsePolyVPoly g 0 0
      rw [h0, eval_zero, morsePolyV_zero] at h1
      exact one_ne_zero h1.symm
    | succ m =>
      intro h0
      rw [h0, natDegree_zero] at hdeg
      exact Nat.succ_ne_zero m hdeg.symm
  rw [morseMomPsi_eq_zero_iff_of_pole_free hg0 hκ hp h2g hΓ, ← eval_morsePolyVPoly,
    ← IsRoot.def, ← mem_roots hpoly_ne]

private lemma re_three_halves_sub_add_nat (a : ℝ) (q : ℂ) (k : ℕ) :
    (3 / 2 - (a : ℂ) - Complex.I * q + (k : ℂ)).re = 3 / 2 - a + q.im + (k : ℝ) := by
  simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.natCast_re, zero_mul]
  norm_num

private lemma re_sub_half_add_I_mul (a : ℝ) (q : ℂ) :
    ((a : ℂ) - 1 / 2 + Complex.I * q).re = a - 1 / 2 - q.im := by
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re,
    Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul]
  ring

private lemma pole_free_of_im_lt {g : ℝ} {n : ℕ} (hn : n ≤ morseBoundCount g)
    {p : ℂ} (hp : p.im < g - (n : ℝ) - 1 / 2) :
    (ascPochhammer ℂ n).eval (3 / 2 - (g : ℂ) - Complex.I * p) ≠ 0 ∧
      (∀ k < n, 2 * (g : ℂ) - 2 * (n : ℂ) + (k : ℂ) ≠ 0) ∧
      (∀ m : ℕ, (g : ℂ) - 1 / 2 + Complex.I * p ≠ -(m : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, hk, h0⟩
    have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
    have hval : (3 / 2 - (g : ℂ) - Complex.I * p + (k : ℂ)).re = 0 := by
      have h0' : 3 / 2 - (g : ℂ) - Complex.I * p + (k : ℂ) = 0 := by linear_combination h0
      simpa using congrArg Complex.re h0'
    rw [re_three_halves_sub_add_nat] at hval
    linarith
  · intro k hk
    by_cases hhalf : 1 / 2 ≤ g
    · exact boundState_two_sub_two_ne_zero_complex hhalf hn k
    · rw [morseBoundCount_eq_zero_of_lt_half (lt_of_not_ge hhalf)] at hn
      omega
  · intro m h0
    have hre := congrArg Complex.re h0
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := n.cast_nonneg
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := m.cast_nonneg
    rw [re_sub_half_add_I_mul, Complex.neg_re, Complex.natCast_re] at hre
    linarith

/-- For $1/2 \le g$ and $n \le \lfloor g - 1/2 \rfloor$, `morseMomPsi (g : ℂ) κ_n n` vanishes at
`morseZero g n k`. -/
theorem morseMomPsi_morseZero {g : ℝ} (hg : 1 / 2 ≤ g) (κ_n : ℂ) {n : ℕ}
    (hn : n ≤ morseBoundCount g) (k : Fin n) :
    morseMomPsi (g : ℂ) κ_n n (morseZero g n k) = 0 := by
  have hp_im : (morseZero g n k).im < g - (n : ℝ) - 1 / 2 := by
    rw [morseZero_im]
    linarith [boundState_half_sub_lt hg hn]
  have hp_poles : ∀ j < n, 3 / 2 - (g : ℂ) - Complex.I * morseZero g n k + (j : ℂ) ≠ 0 := by
    intro j hj h0
    have hre := congrArg Complex.re h0
    have hj1 : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
    rw [re_three_halves_sub_add_nat, Complex.zero_re] at hre
    linarith
  have h2g : ∀ j < n, 2 * (g : ℂ) - 2 * (n : ℂ) + (j : ℂ) ≠ 0 :=
    fun j _ ↦ boundState_two_sub_two_ne_zero_complex hg hn j
  rw [morseMomPsi_apply, morseRationalR_eq_factor_mul_morsePolyV (g : ℂ) n (morseZero g n k)
      hp_poles h2g,
    morsePolyV_morseZero hg hn k, mul_zero, mul_zero]

/-- On the pole-free half-plane $\mathrm{Im}\, p < g - n - 1/2$ (with $g > 0$,
$\kappa_n \ne 0$, and $n \le \lfloor g - 1/2 \rfloor$), $\Psi_n(p) = 0$ iff $p$ is a root of
`morsePolyVPoly (g : ℂ) n`. -/
theorem morseMomPsi_eq_zero_iff {g : ℝ} (hg : 0 < g) {κ_n : ℂ} (hκ : κ_n ≠ 0) {n : ℕ}
    (hn : n ≤ morseBoundCount g) {p : ℂ} (hp : p.im < g - (n : ℝ) - 1 / 2) :
    morseMomPsi (g : ℂ) κ_n n p = 0 ↔ p ∈ (morsePolyVPoly (g : ℂ) n).roots := by
  have ⟨hp1, h2g, hΓ⟩ := pole_free_of_im_lt hn hp
  exact morseMomPsi_eq_zero_iff_mem_roots_of_pole_free (Complex.ofReal_ne_zero.mpr hg.ne')
    hκ hp1 h2g hΓ

/-- On the pole-free half-plane $\mathrm{Im}\, p < g - n - 1/2$ (with $g > 0$,
$\kappa_n \ne 0$, and $n \le \lfloor g - 1/2 \rfloor$), $\Psi_n(p) = 0$ iff
$p = \mathrm{morseZero}\; g\; n\; k$ for some $k : \mathrm{Fin}\; n$. -/
theorem morseMomPsi_eq_zero_iff_exists_morseZero {g : ℝ} (hg : 0 < g) {κ_n : ℂ}
    (hκ : κ_n ≠ 0) {n : ℕ} (hn : n ≤ morseBoundCount g) {p : ℂ}
    (hp : p.im < g - (n : ℝ) - 1 / 2) :
    morseMomPsi (g : ℂ) κ_n n p = 0 ↔ ∃ k : Fin n, morseZero g n k = p := by
  rw [morseMomPsi_eq_zero_iff hg hκ hn hp]
  by_cases hhalf : 1 / 2 ≤ g
  · exact mem_roots_morsePolyVPoly_iff_exists_morseZero hhalf hn
  · have hn0 : n = 0 := by
      have hbc := morseBoundCount_eq_zero_of_lt_half (lt_of_not_ge hhalf)
      omega
    subst hn0
    have hpoly0 : morsePolyVPoly (g : ℂ) 0 = 1 := by
      refine Polynomial.funext fun q ↦ ?_
      rw [eval_morsePolyVPoly, morsePolyV_zero, eval_one]
    rw [hpoly0, roots_one]
    simp

/-- Every zero of $\Psi_n(p)$ in the pole-free half-plane $\mathrm{Im}\, p < g - n - 1/2$
lies on the horizontal line $\mathrm{Im}\, p = -1/2$. -/
theorem im_eq_neg_half_of_morseMomPsi_eq_zero {g : ℝ} (hg : 0 < g) {κ_n : ℂ}
    (hκ : κ_n ≠ 0) {n : ℕ} (hn : n ≤ morseBoundCount g) {p : ℂ}
    (hp : p.im < g - (n : ℝ) - 1 / 2) (hzero : morseMomPsi (g : ℂ) κ_n n p = 0) :
    p.im = -1 / 2 := by
  obtain ⟨k, rfl⟩ := (morseMomPsi_eq_zero_iff_exists_morseZero hg hκ hn hp).mp hzero
  exact morseZero_im g n k

/-- For $n < g - 1/2$ and $\kappa_n \ne 0$, the momentum-space bound-state wavefunction
$\Psi_n(p)$ has no zeros on the real momentum axis $p \in \mathbb{R}$. -/
theorem morseMomPsi_ne_zero_real {g : ℝ} {n : ℕ} (hn : (n : ℝ) < g - 1 / 2)
    {κ_n : ℂ} (hκ : κ_n ≠ 0) (p : ℝ) : morseMomPsi (g : ℂ) κ_n n (p : ℂ) ≠ 0 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := n.cast_nonneg
  have hhalf : 1 / 2 ≤ g := by linarith
  have hg0 : 0 < g := by linarith
  have hn_le : n ≤ morseBoundCount g := (le_morseBoundCount_iff hhalf n).mpr hn.le
  have hp_im : (p : ℂ).im < g - (n : ℝ) - 1 / 2 := by rw [Complex.ofReal_im]; linarith
  intro hzero
  have him := im_eq_neg_half_of_morseMomPsi_eq_zero hg0 hκ hn_le hp_im hzero
  rw [Complex.ofReal_im] at him
  norm_num at him

/-- For all $1/2 \le g$, $n \le \lfloor g - 1/2 \rfloor$ (including the zero-energy threshold
$n = g - 1/2$), $\kappa_n \ne 0$, and every nonzero real momentum $p \in \mathbb{R} \setminus
\{0\}$, $\Psi_n(p) \ne 0$. -/
theorem morseMomPsi_ne_zero_real_of_ne_zero {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) {κ_n : ℂ} (hκ : κ_n ≠ 0) {p : ℝ} (hp : p ≠ 0) :
    morseMomPsi (g : ℂ) κ_n n (p : ℂ) ≠ 0 := by
  have hpoch : (ascPochhammer ℂ n).eval (3 / 2 - (g : ℂ) - Complex.I * (p : ℂ)) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, h0⟩
    have him := congrArg Complex.im (show 3 / 2 - (g : ℂ) - Complex.I * (p : ℂ) + (k : ℂ) = 0 by
      linear_combination h0)
    simp only [Complex.add_im, Complex.sub_im, Complex.div_ofNat_im, Complex.im_ofNat,
      Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re,
      Complex.natCast_im, zero_div, sub_zero, mul_zero, one_mul, add_zero, zero_sub,
      Complex.zero_im] at him
    exact hp (by linarith)
  have h2g : ∀ k < n, 2 * (g : ℂ) - 2 * (n : ℂ) + (k : ℂ) ≠ 0 :=
    fun k _ ↦ boundState_two_sub_two_ne_zero_complex hg hn k
  have hΓ : ∀ m : ℕ, (g : ℂ) - 1 / 2 + Complex.I * (p : ℂ) ≠ -(m : ℂ) := by
    intro m h0
    have him := congrArg Complex.im h0
    norm_num [Complex.add_im, Complex.sub_im, Complex.mul_im] at him
    exact hp him
  have hg0 : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [ne_eq, morseMomPsi_eq_zero_iff_of_pole_free hg0 hκ hpoch h2g hΓ]
  exact morsePolyV_ne_zero_of_real hg hn p

/-- Global pole-free zero characterization for $1/2 \le g$ and $n \le \lfloor g - 1/2 \rfloor$:
at any $p \in \mathbb{C}$ avoiding the Pochhammer and $\Gamma$ poles, $\Psi_n(p) = 0$ iff
$p = \mathrm{morseZero}\; g\; n\; k$ for some $k : \mathrm{Fin}\; n$. -/
theorem morseMomPsi_eq_zero_iff_exists_morseZero_of_pole_free {g : ℝ} (hg : 1 / 2 ≤ g)
    {κ_n : ℂ} (hκ : κ_n ≠ 0) {n : ℕ} (hn : n ≤ morseBoundCount g) {p : ℂ}
    (hp : (ascPochhammer ℂ n).eval (3 / 2 - (g : ℂ) - Complex.I * p) ≠ 0)
    (hΓ : ∀ m : ℕ, (g : ℂ) - 1 / 2 + Complex.I * p ≠ -(m : ℂ)) :
    morseMomPsi (g : ℂ) κ_n n p = 0 ↔ ∃ k : Fin n, morseZero g n k = p := by
  have hg0 : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h2g : ∀ k < n, 2 * (g : ℂ) - 2 * (n : ℂ) + (k : ℂ) ≠ 0 :=
    fun k _ ↦ boundState_two_sub_two_ne_zero_complex hg hn k
  rw [morseMomPsi_eq_zero_iff_mem_roots_of_pole_free hg0 hκ hp h2g hΓ,
    mem_roots_morsePolyVPoly_iff_exists_morseZero hg hn]

/-- Threshold witness at $g = 1/2, n = 0$: at $p = 0$, the ground-state factor $\Gamma(g - 1/2 +
\mathrm{i} p)$ hits its pole at $0$ (totalized to $0$ in Mathlib), so `morseMomPsi (1 / 2) κ₀ 0 0`
vanishes even though `morsePolyV (1 / 2) 0 0 = 1 ≠ 0`. -/
theorem morseMomPsi_half_zero_at_zero (κ₀ : ℂ) :
    morseMomPsi (1 / 2 : ℂ) κ₀ 0 0 = 0 := by
  simp [morseMomPsi_apply, morseGroundMomPsi_apply]

/-- Simplicity of the zeros of $\Psi_n(p)$: for $1/2 \le g$, $n \le \lfloor g - 1/2 \rfloor$, and
$\kappa_n \ne 0$, `deriv (morseMomPsi (g : ℂ) κ_n n) (morseZero g n k) ≠ 0`. -/
theorem deriv_morseMomPsi_morseZero_ne_zero {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) {κ_n : ℂ} (hκ : κ_n ≠ 0) (k : Fin n) :
    deriv (morseMomPsi (g : ℂ) κ_n n) (morseZero g n k) ≠ 0 := by
  let p₀ := morseZero g n k
  let K_n : ℂ := κ_n * (1 / 2 : ℂ) ^ n * (ascPochhammer ℂ n).eval ((n : ℂ) + 1 - 2 * (g : ℂ))
  let A : ℂ → ℂ := fun q ↦
    K_n * Complex.Gamma ((g : ℂ) - (n : ℂ) - 1 / 2 + Complex.I * q) * (g : ℂ) ^ (-Complex.I * q)
  let P : ℂ → ℂ := fun q ↦ (morsePolyVPoly (g : ℂ) n).eval q
  have hp₀_mem : p₀ ∈ {q : ℂ | q.im < g - (n : ℝ) - 1 / 2} := by
    change (morseZero g n k).im < g - (n : ℝ) - 1 / 2
    rw [morseZero_im]
    linarith [boundState_half_sub_lt hg hn]
  have h2g : ∀ j < n, 2 * (g : ℂ) - 2 * (n : ℂ) + (j : ℂ) ≠ 0 :=
    fun j _ ↦ boundState_two_sub_two_ne_zero_complex hg hn j
  have hev : morseMomPsi (g : ℂ) κ_n n =ᶠ[𝓝 p₀] fun q ↦ A q * P q := by
    filter_upwards [(isOpen_Iio.preimage Complex.continuous_im).mem_nhds hp₀_mem] with q hq
    have hqp : ∀ j < n, 3 / 2 - (g : ℂ) - Complex.I * q + (j : ℂ) ≠ 0 := by
      intro j hj h0
      have hre := congrArg Complex.re h0
      have hj1 : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
      rw [re_three_halves_sub_add_nat, Complex.zero_re] at hre
      change q.im < g - (n : ℝ) - 1 / 2 at hq
      linarith
    rw [morseMomPsi_eq_morseMomPsiSD (g : ℂ) κ_n n q hqp h2g, morseMomPsiSD_eq_mul_morsePolyV,
      ← eval_morsePolyVPoly]
  have hg_ne : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hγ_re : 0 < ((g : ℂ) - (n : ℂ) - 1 / 2 + Complex.I * p₀).re := by
    rw [show (g : ℂ) - (n : ℂ) - 1 / 2 + Complex.I * p₀ =
        ((g - (n : ℝ) : ℝ) : ℂ) - 1 / 2 + Complex.I * p₀ by push_cast; ring,
      re_sub_half_add_I_mul]
    have hp₀_im : p₀.im = -1 / 2 := morseZero_im g n k
    linarith [boundState_half_sub_lt hg hn]
  have hγ_ne : ∀ m : ℕ, (g : ℂ) - (n : ℂ) - 1 / 2 + Complex.I * p₀ ≠ -(m : ℂ) := by
    intro m h0
    have hre := congrArg Complex.re h0
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := m.cast_nonneg
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith
  have hdiff_Gamma := (Complex.differentiableAt_Gamma _ hγ_ne).comp p₀
    ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
  have hdiff_cpow : DifferentiableAt ℂ (fun q : ℂ ↦ (g : ℂ) ^ (-Complex.I * q)) p₀ :=
    ((differentiableAt_const _).mul differentiableAt_id).const_cpow (.inl hg_ne)
  have hdiff_A : DifferentiableAt ℂ A p₀ :=
    ((differentiableAt_const K_n).mul hdiff_Gamma).mul hdiff_cpow
  have hderiv_mul := hdiff_A.hasDerivAt.mul ((morsePolyVPoly (g : ℂ) n).hasDerivAt p₀)
  have hP0 : (morsePolyVPoly (g : ℂ) n).eval p₀ = 0 := by
    dsimp only [p₀]
    rw [eval_morsePolyVPoly]
    exact morsePolyV_morseZero hg hn k
  have hderiv_psi : HasDerivAt (morseMomPsi (g : ℂ) κ_n n)
      (A p₀ * (morsePolyVPoly (g : ℂ) n).derivative.eval p₀) p₀ := by
    rw [hP0, mul_zero, zero_add] at hderiv_mul
    exact hderiv_mul.congr_of_eventuallyEq hev
  rw [hderiv_psi.deriv]
  have hβ_ne : (ascPochhammer ℂ n).eval ((n : ℂ) + 1 - 2 * (g : ℂ)) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j hj ↦
      boundState_sub_add_one_ne_zero_complex hg hn hj
  have hK_ne : K_n ≠ 0 := mul_ne_zero (mul_ne_zero hκ (pow_ne_zero n (by norm_num))) hβ_ne
  have hcpow_ne : (g : ℂ) ^ (-Complex.I * p₀) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ hg_ne h.1
  have hA_ne : A p₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hK_ne (Complex.Gamma_ne_zero_of_re_pos hγ_re)) hcpow_ne
  exact mul_ne_zero hA_ne
    ((separable_morsePolyVPoly hg hn).eval₂_derivative_ne_zero (RingHom.id ℂ) hP0)

/-- Every zero of $\Psi_n$ in the pole-free half-plane $\mathrm{Im}\, p < g - n - 1/2$ is
simple (`deriv ≠ 0`). -/
theorem deriv_morseMomPsi_ne_zero_of_eq_zero {g : ℝ} (hg : 0 < g) {κ_n : ℂ} (hκ : κ_n ≠ 0)
    {n : ℕ} (hn : n ≤ morseBoundCount g) {p : ℂ} (hp : p.im < g - (n : ℝ) - 1 / 2)
    (hzero : morseMomPsi (g : ℂ) κ_n n p = 0) :
    deriv (morseMomPsi (g : ℂ) κ_n n) p ≠ 0 := by
  obtain ⟨k, rfl⟩ := (morseMomPsi_eq_zero_iff_exists_morseZero hg hκ hn hp).mp hzero
  have hhalf : 1 / 2 ≤ g := by
    by_contra hlt
    have hbc := morseBoundCount_eq_zero_of_lt_half (lt_of_not_ge hlt)
    have hn0 : n = 0 := by omega
    subst hn0
    exact Fin.elim0 k
  exact deriv_morseMomPsi_morseZero_ne_zero hhalf hn hκ k

/-! ### 5. Remark: Failure of a Fixed-Parameter Meixner--Pollaczek Three-Term Recurrence -/

/-- Explicit evaluation of `morsePolyVPoly (5 / 2) 0 = 1`. -/
theorem morsePolyVPoly_five_halves_zero : morsePolyVPoly (5 / 2 : ℂ) 0 = 1 := by
  refine Polynomial.funext fun p ↦ ?_
  rw [eval_morsePolyVPoly, morsePolyV_zero, eval_one]

/-- Explicit evaluation of `morsePolyVPoly (5 / 2) 1 = C (1 / 3) - C (2 / 3 * I) * X`. -/
theorem morsePolyVPoly_five_halves_one :
    morsePolyVPoly (5 / 2 : ℂ) 1 = C (1 / 3 : ℂ) - C (2 / 3 * Complex.I) * X := by
  have h2g : ∀ k : ℕ, k < 1 → 2 * (5 / 2 : ℂ) - 2 * ((1 : ℕ) : ℂ) + (k : ℂ) ≠ 0 := by
    intro k hk
    interval_cases k
    norm_num
  rw [morsePolyVPoly_eq_C_mul_meixnerPollaczek_comp (5 / 2 : ℂ) 1 h2g,
    meixnerPollaczek_one, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  refine Polynomial.funext fun p ↦ ?_
  simp only [Nat.factorial_one, Nat.cast_one, ascPochhammer_one, eval_mul, eval_C, eval_comp,
    eval_add, eval_X, eval_sub, mul_zero, zero_add, mul_one, pow_one]
  rw [show (2 * (5 / 2 : ℂ) - 2) * Complex.I = 3 * Complex.I by ring]
  field_simp [Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Explicit evaluation of `morsePolyVPoly (5 / 2) 2 = 1 - C (2 * I) * X - C 2 * X ^ 2`. -/
theorem morsePolyVPoly_five_halves_two :
    morsePolyVPoly (5 / 2 : ℂ) 2 = 1 - C (2 * Complex.I) * X - C 2 * X ^ 2 := by
  have h2g : ∀ k : ℕ, k < 2 → 2 * (5 / 2 : ℂ) - 2 * ((2 : ℕ) : ℂ) + (k : ℂ) ≠ 0 := by
    intro k hk; interval_cases k <;> norm_num
  rw [morsePolyVPoly_eq_C_mul_meixnerPollaczek_comp (5 / 2 : ℂ) 2 h2g,
    meixnerPollaczek_two, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  refine Polynomial.funext fun p ↦ ?_
  have hpoch : (ascPochhammer ℂ 2).eval (2 * (5 / 2 : ℂ) - 2 * ((2 : ℕ) : ℂ)) = 2 := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; norm_num
  rw [hpoch, Complex.I_sq]
  simp only [Nat.cast_ofNat, Nat.factorial_two, eval_mul, eval_C, eval_comp, eval_add, eval_X,
    eval_sub, eval_pow, eval_one, mul_zero, zero_mul, one_pow, mul_one]
  linear_combination (-1 / 2 : ℂ) * Complex.I_sq

private lemma five_halves_rec_forces {s t lam : ℂ}
    (h : C 2 * (1 - C (2 * Complex.I) * X - C 2 * X ^ 2) -
      C 2 * (C s * X + C t) * (C (1 / 3 : ℂ) - C (2 / 3 * Complex.I) * X) + C (2 * lam) * 1 = 0) :
    s = -3 * Complex.I ∧ t = 3 / 2 ∧ lam = -1 / 2 := by
  have h0 := congrArg (eval 0) h
  have h1 := congrArg (eval 1) h
  have hm1 := congrArg (eval (-1)) h
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_zero]
    at h0 h1 hm1
  have hs : s = -3 * Complex.I := by
    linear_combination -(3 / 8 : ℂ) * Complex.I * (h1 + hm1 - 2 * h0) + s * Complex.I_sq
  have ht : t = 3 / 2 := by
    rw [hs] at h1 hm1
    linear_combination -(3 / 8 : ℂ) * Complex.I * (h1 - hm1) + (t - 3 / 2) * Complex.I_sq
  have hlam : lam = -1 / 2 := by
    rw [ht] at h0
    linear_combination (1 / 2 : ℂ) * h0
  exact ⟨hs, ht, hlam⟩

/-- At $g = 5 / 2$ (where $0, 1, 2 \le N = \lfloor 5/2 - 1/2 \rfloor = 2$), the polynomials
$V_0, V_1, V_2$ do not satisfy the fixed-parameter Meixner--Pollaczek three-term recurrence
`meixnerPollaczek_add_two` for any fixed parameters `lam phi : ℂ` (at either `X` or the shifted
variable `X + C (I / 2)`). -/
theorem morsePolyVPoly_five_halves_not_meixnerPollaczek_add_two (lam phi : ℂ) :
    (C ((0 : ℂ) + 2) * morsePolyVPoly (5 / 2 : ℂ) 2 -
        C 2 * (C (Complex.sin phi) * (X + C (Complex.I / 2)) +
          C (((0 : ℂ) + 1 + lam) * Complex.cos phi)) * morsePolyVPoly (5 / 2 : ℂ) 1 +
        C ((0 : ℂ) + 2 * lam) * morsePolyVPoly (5 / 2 : ℂ) 0 ≠ 0) ∧
      (C ((0 : ℂ) + 2) * morsePolyVPoly (5 / 2 : ℂ) 2 -
        C 2 * (C (Complex.sin phi) * X +
          C (((0 : ℂ) + 1 + lam) * Complex.cos phi)) * morsePolyVPoly (5 / 2 : ℂ) 1 +
        C ((0 : ℂ) + 2 * lam) * morsePolyVPoly (5 / 2 : ℂ) 0 ≠ 0) := by
  rw [morsePolyVPoly_five_halves_zero, morsePolyVPoly_five_halves_one,
    morsePolyVPoly_five_halves_two]
  simp only [zero_add]
  constructor <;> intro h
  · have h' : C 2 * (1 - C (2 * Complex.I) * X - C 2 * X ^ 2) -
        C 2 * (C (Complex.sin phi) * X +
          C (Complex.sin phi * (Complex.I / 2) + (1 + lam) * Complex.cos phi)) *
          (C (1 / 3 : ℂ) - C (2 / 3 * Complex.I) * X) + C (2 * lam) * 1 = 0 := by
      rw [← h]; simp only [map_add, map_mul, map_ofNat]; ring
    obtain ⟨hsin, ht, hlam⟩ := five_halves_rec_forces h'
    have hcos0 : Complex.cos phi = 0 := by
      rw [hsin, hlam] at ht
      linear_combination 2 * ht + 3 * Complex.I_sq
    have hid := Complex.cos_sq_add_sin_sq phi
    rw [hcos0, hsin, show (0 : ℂ) ^ 2 + (-3 * Complex.I) ^ 2 = 9 * Complex.I ^ 2 by ring,
      Complex.I_sq] at hid
    norm_num at hid
  · obtain ⟨hsin, ht, hlam⟩ := five_halves_rec_forces h
    have hcos3 : Complex.cos phi = 3 := by
      rw [hlam] at ht; linear_combination 2 * ht
    have hid := Complex.cos_sq_add_sin_sq phi
    rw [hcos3, hsin, show (3 : ℂ) ^ 2 + (-3 * Complex.I) ^ 2 = 9 + 9 * Complex.I ^ 2 by ring,
      Complex.I_sq] at hid
    norm_num at hid

/-- Parameter-shift obstruction at $g = 5 / 2$: any scalar match of `morsePolyVPoly (5 / 2) 2`
with `(meixnerPollaczek lam (π / 2) 2).comp (X + C (I / 2))` uniquely forces `lam = 1 / 2`,
whereas `morsePolyVPoly (5 / 2) 1` has `λ = g - 1 = 3 / 2`. -/
theorem morsePolyVPoly_five_halves_unique_lam {lam c : ℂ}
    (h2 : morsePolyVPoly (5 / 2 : ℂ) 2 =
      C c * (meixnerPollaczek lam ((Real.pi : ℂ) / 2) 2).comp (X + C (Complex.I / 2))) :
    lam = 1 / 2 := by
  have hev0 := congrArg (eval (-Complex.I / 2)) h2
  have hev1 := congrArg (eval (1 - Complex.I / 2)) h2
  rw [morsePolyVPoly_five_halves_two, meixnerPollaczek_two, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two] at hev0 hev1
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow, eval_comp, eval_add]
    at hev0 hev1
  ring_nf at hev0 hev1
  rw [Complex.I_sq] at hev0 hev1
  have hc : c = -1 := by linear_combination (1 / 2 : ℂ) * (hev0 - hev1)
  rw [hc] at hev0
  linear_combination -hev0

private lemma eval_meixnerPollaczek_pi_div_two_three (lam z : ℂ) :
    (meixnerPollaczek lam ((Real.pi : ℂ) / 2) 3).eval z =
      4 / 3 * z ^ 3 - (2 * lam + 2 / 3) * z := by
  have ha := eval_meixnerPollaczek_add_two lam ((Real.pi : ℂ) / 2) z 1
  rw [meixnerPollaczek_two, meixnerPollaczek_one, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two] at ha
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at ha
  linear_combination (1 / 3 : ℂ) * ha

/-- Non-constant-$\lambda$ impossibility witness at $g = 7 / 2$ (where $N = 3$): there is no
fixed parameter `lam : ℂ` and scalar normalization sequence `c : ℕ → ℂ` for which
$V_0, V_1, V_2, V_3$ all coincide with scalar multiples of
`(meixnerPollaczek lam (π / 2) n).comp (X + C (I / 2))`. -/
theorem morsePolyVPoly_seven_halves_no_fixed_lam (lam : ℂ) (c : ℕ → ℂ) :
    ¬ (∀ n ≤ 3, morsePolyVPoly (7 / 2 : ℂ) n =
        C (c n) * (meixnerPollaczek lam ((Real.pi : ℂ) / 2) n).comp
          (X + C (Complex.I / 2))) := by
  intro hall
  have h2 := hall 2 (by decide)
  have h3 := hall 3 (by decide)
  have h2g2 : ∀ k : ℕ, k < 2 → 2 * (7 / 2 : ℂ) - 2 * ((2 : ℕ) : ℂ) + (k : ℂ) ≠ 0 := by
    intro k hk; interval_cases k <;> norm_num
  have h2g3 : ∀ k : ℕ, k < 3 → 2 * (7 / 2 : ℂ) - 2 * ((3 : ℕ) : ℂ) + (k : ℂ) ≠ 0 := by
    intro k hk; interval_cases k <;> norm_num
  rw [morsePolyVPoly_eq_C_mul_meixnerPollaczek_comp (7 / 2 : ℂ) 2 h2g2] at h2
  rw [morsePolyVPoly_eq_C_mul_meixnerPollaczek_comp (7 / 2 : ℂ) 3 h2g3] at h3
  have hc2 := congrArg (eval (-Complex.I / 2)) h2
  have hc2' := congrArg (eval (1 - Complex.I / 2)) h2
  rw [meixnerPollaczek_two, meixnerPollaczek_two, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two] at hc2 hc2'
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_pow] at hc2 hc2'
  have hlam2 : lam = 3 / 2 := by
    have hdiff : ((2 ! : ℂ) / ((ascPochhammer ℂ 2).eval (2 * (7 / 2 : ℂ) - 2 * ((2 : ℕ) : ℂ)) *
        Complex.I ^ 2)) = -1 / 6 := by
      rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X, Complex.I_sq]; norm_num
    rw [show (7 / 2 : ℂ) - ((2 : ℕ) : ℂ) = 3 / 2 by norm_num, hdiff] at hc2 hc2'
    have hc_val : c 2 = -1 / 6 := by linear_combination (1 / 2 : ℂ) * (hc2 - hc2')
    rw [hc_val] at hc2
    linear_combination -6 * hc2
  subst hlam2
  have hev3_1 := congrArg (eval (1 - Complex.I / 2)) h3
  have hev3_2 := congrArg (eval (2 - Complex.I / 2)) h3
  have hdiff3 :
      ((3 ! : ℂ) / ((ascPochhammer ℂ 3).eval (2 * (7 / 2 : ℂ) - 2 * ((3 : ℕ) : ℂ)) *
        Complex.I ^ 3)) = Complex.I := by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_one, eval_X,
      show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    norm_num
    field_simp [Complex.I_ne_zero]
    exact Complex.I_sq.symm
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X] at hev3_1 hev3_2
  rw [show (7 / 2 : ℂ) - ((3 : ℕ) : ℂ) = 1 / 2 by norm_num, hdiff3,
    eval_meixnerPollaczek_pi_div_two_three, eval_meixnerPollaczek_pi_div_two_three]
    at hev3_1 hev3_2
  have hI0 : (144 : ℂ) * Complex.I = 0 := by linear_combination 30 * hev3_1 + 21 * hev3_2
  exact Complex.I_ne_zero ((mul_eq_zero.mp hI0).resolve_left (by norm_num))

end

end Papers.arxiv_2606_24401
