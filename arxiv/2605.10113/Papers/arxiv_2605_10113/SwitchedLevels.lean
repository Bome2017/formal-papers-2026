module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Motzkin paths with two
   variants of level steps on odd levels -- a kernel method approach", arXiv:2605.10113,
   https://arxiv.org/abs/2605.10113. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10113.KernelMethod
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic
import PaperLib.RingTheory.PowerSeries.DFinite
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Switched Even/Odd Variants of Motzkin Paths

Formalization of Section 3 ("Switching the roles of even resp. odd levels") of Helmut Prodinger,
*Motzkin paths with two variants of level steps on odd levels --- a kernel method approach*
(`arXiv:2605.10113`).

## Main declarations

- `two_mul_one_sub_two_mul_X_mul_X_sq_mul_topWalkSeries_two_one`,
  `topWalkSeries_two_one_zero_laurent`: closed-form generating function
  `f₀(z) = (1 - 3z + 2z^2 - W) / (2(1 - 2z)z^2)` for even-variant Motzkin paths.
- `bivarTopLaurent_two_one_mul_good_factors`, `bivarTopLaurent_two_one_eq`,
  `topWalkSeries_two_one_even_laurent`, `botWalkSeries_two_one_odd_laurent`,
  `main_theorem_evenVariant`: cancelled bivariate generating function `F(u)`, geometric series
  representation, and level formulas `f_{2k} = (1 + s₁^2) / ((1 - 2z) s₁^{2k+2})` and
  `g_{2k+1} = 1 / (z s₁^{2k+2})`.
- `topWalkSeries_two_one_algebraic_eq`, `topWalkSeries_two_one_ode_first`,
  `topWalkSeries_two_one_ode_hom`, `topWalkSeries_two_one_isDFinite`,
  `topWalkSeries_two_one_recurrence`, `topWalkSeries_two_one_init`: quadratic algebraic equation,
  first-order inhomogeneous and second-order homogeneous differential equations, D-finiteness,
  four-term holonomic recurrence, and exact initial coefficients `1, 2, 5, 13, 35, 97, 276, 804,
  2391`.

## Source correspondence

- `A176677-neu.tex` (`arXiv:2605.10113v2`), Section 3.
-/

public section

namespace Papers.arxiv_2605_10113

open scoped PowerSeries LaurentSeries

private lemma natCast_laurent_ne_zero' (K : Type*) [Field K] [CharZero K] (n : ℕ) (hn : n ≠ 0) :
    (n : K⸨X⸩) ≠ 0 := by
  have h : (n : K⸨X⸩) = (((n : K⟦X⟧)) : K⸨X⸩) := by simp
  rw [h]
  intro h0
  have h1 : (n : K⟦X⟧) = 0 := HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
  have h2 : (n : K) = 0 := by simpa using congrArg PowerSeries.constantCoeff h1
  exact hn (Nat.cast_eq_zero.mp h2)

private lemma one_sub_two_laurentX_ne_zero (K : Type*) [Field K] : 1 - 2 * laurentX K ≠ 0 := by
  have h : (1 - 2 * laurentX K : K⸨X⸩) = (((1 - 2 * PowerSeries.X : K⟦X⟧)) : K⸨X⸩) := by
    simp only [map_sub, map_one, map_mul, map_ofNat, laurentX_eq]
  rw [h]
  intro h0
  have h1 : (1 - 2 * PowerSeries.X : K⟦X⟧) = 0 :=
    HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
  have h2 := congrArg PowerSeries.constantCoeff h1
  simp at h2

private lemma one_sub_two_X_ne_zero (K : Type*) [Field K] :
    (1 - 2 * PowerSeries.X : K⟦X⟧) ≠ 0 := by
  intro h
  have h0 := congrArg PowerSeries.constantCoeff h
  simp at h0

private lemma four_X_ne_zero (K : Type*) [Field K] [CharZero K] :
    (4 * PowerSeries.X : K⟦X⟧) ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  norm_num [PowerSeries.coeff_X] at h1

private lemma powerSeries_C_ne_zero' {R : Type*} [Ring R] {a : R} (ha : a ≠ 0) :
    PowerSeries.C a ≠ 0 :=
  fun h ↦ ha (by simpa using congrArg PowerSeries.constantCoeff h)

private lemma four_ne_zero_ps (K : Type*) [Field K] [CharZero K] : (4 : K⟦X⟧) ≠ 0 := by
  rw [← map_ofNat PowerSeries.C 4]
  exact powerSeries_C_ne_zero' (by norm_num)

/-! ### Closed forms for `(wTop, wBot) = (2, 1)` -/

/-- Cleared closed-form identity for `f₀(z)` in the switched `(wTop, wBot) = (2, 1)` case:
`2(1 - 2z)z^2 f₀(z) = 1 - 3z + 2z^2 - W` in `K⟦X⟧`. -/
theorem two_mul_one_sub_two_mul_X_mul_X_sq_mul_topWalkSeries_two_one
    (K : Type*) [Field K] [CharZero K] :
    2 * (1 - 2 * PowerSeries.X) * PowerSeries.X ^ 2 * topWalkSeries K 2 1 0 =
      1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 - kernelRadical K := by
  have h1 := one_sub_mul_topWalkSeries_zero (K := K) (wTop := 2) (wBot := 1) rfl rfl
  have hsq := two_mul_X_sq_mul_kernelSmallRoot_sq K
  push_cast at h1
  linear_combination 2 * PowerSeries.X ^ 2 * h1 + hsq

private lemma two_mul_one_sub_two_laurentX_mul_sq_mul_f0 (K : Type*) [Field K] [CharZero K] :
    (2 : K⸨X⸩) * (1 - 2 * laurentX K) * laurentX K ^ 2 * (topWalkSeries K 2 1 0 : K⸨X⸩) =
      1 - 3 * laurentX K + 2 * laurentX K ^ 2 - (kernelRadical K : K⸨X⸩) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K)
    (two_mul_one_sub_two_mul_X_mul_X_sq_mul_topWalkSeries_two_one K)
  simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, laurentX_eq] at h
  exact h

/-- Closed-form expression `f₀(z) = (1 - 3z + 2z^2 - W) / (2(1 - 2z)z^2)` in `K⸨X⸩`
(`arXiv:2605.10113`, Section 3). -/
theorem topWalkSeries_two_one_zero_laurent (K : Type*) [Field K] [CharZero K] :
    (topWalkSeries K 2 1 0 : K⸨X⸩) =
      (1 - 3 * laurentX K + 2 * laurentX K ^ 2 - (kernelRadical K : K⸨X⸩)) /
        (2 * (1 - 2 * laurentX K) * laurentX K ^ 2) := by
  have hz : laurentX K ≠ 0 := laurentX_ne_zero K
  have h2 : (2 : K⸨X⸩) ≠ 0 := natCast_laurent_ne_zero' K 2 (by decide)
  have h12z : 1 - 2 * laurentX K ≠ 0 := one_sub_two_laurentX_ne_zero K
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero h2 h12z) (pow_ne_zero 2 hz))]
  linear_combination two_mul_one_sub_two_laurentX_mul_sq_mul_f0 K

private lemma bad_factors_ne_zero' (K : Type*) [Field K] [CharZero K] :
    (PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
      (PowerSeries.X - PowerSeries.C (kernelRoot₄ K)) ≠ 0 := by
  intro h
  have h0 := congrArg PowerSeries.constantCoeff h
  simp only [map_mul, map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
    zero_sub, map_zero, mul_eq_zero, neg_eq_zero] at h0
  rcases h0 with h3 | h4
  · exact kernelRoot₃_ne_zero K h3
  · rw [kernelRoot₄_eq, neg_eq_zero] at h4
    exact kernelRoot₃_ne_zero K h4

/-- Cancelled denominator identity for `F(u)` when `(wTop, wBot) = (2, 1)`:
`(u - s₁)(u - s₂) F(u) = -(1 + s₁^2) / (1 - 2z)`. -/
theorem bivarTopLaurent_two_one_mul_good_factors (K : Type*) [Field K] [CharZero K] :
    (PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₂ K)) *
        bivarTopLaurent K 2 1 =
      -PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K)) := by
  have hz : laurentX K ≠ 0 := laurentX_ne_zero K
  have h2 : (2 : K⸨X⸩) ≠ 0 := natCast_laurent_ne_zero' K 2 (by decide)
  have h12z : 1 - 2 * laurentX K ≠ 0 := one_sub_two_laurentX_ne_zero K
  have hf0_cl := two_mul_one_sub_two_laurentX_mul_sq_mul_f0 K
  have hs1_cl : (2 : K⸨X⸩) * laurentX K ^ 2 * kernelRoot₁ K ^ 2 =
      1 - 3 * laurentX K + (kernelRadical K : K⸨X⸩) := by
    rw [kernelRoot₁_sq]
    exact mul_div_cancel₀ _ (mul_ne_zero h2 (pow_ne_zero 2 hz))
  have hnum_cl :
      (2 : K⸨X⸩) * (1 - 2 * laurentX K) *
        (laurentX K - 1 + laurentX K ^ 2 * (topWalkSeries K 2 1 0 : K⸨X⸩)) =
      -(2 * laurentX K ^ 2 * (1 + kernelRoot₁ K ^ 2)) := by
    linear_combination hf0_cl + hs1_cl
  have hnum_eq :
      laurentX K - 1 + laurentX K ^ 2 * (topWalkSeries K 2 1 0 : K⸨X⸩) =
        -(laurentX K ^ 2 * ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K))) := by
    have hdiv : laurentX K - 1 + laurentX K ^ 2 * (topWalkSeries K 2 1 0 : K⸨X⸩) =
        (-(laurentX K ^ 2 * (1 + kernelRoot₁ K ^ 2))) / (1 - 2 * laurentX K) := by
      rw [eq_div_iff h12z]
      exact mul_left_cancel₀ h2 (by linear_combination hnum_cl)
    rw [hdiv, neg_div, mul_div_assoc]
  have htop := congrArg (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K))
    (bivarDenom_mul_bivarTopSeries K 2 1)
  rw [map_mul, bivarDenom_two_one] at htop
  simp only [map_sub, map_mul, map_add, PowerSeries.map_C, PowerSeries.map_X, map_pow,
    map_one, Nat.cast_one, one_mul, laurentX_eq] at htop
  have htop' :
      (PowerSeries.C (laurentX K ^ 2) + PowerSeries.C (laurentX K ^ 2) * PowerSeries.X ^ 4 -
          PowerSeries.X ^ 2 + PowerSeries.C (3 * laurentX K) * PowerSeries.X ^ 2) *
          bivarTopLaurent K 2 1 =
        PowerSeries.C (laurentX K ^ 2 * (topWalkSeries K 2 1 0 : K⸨X⸩)) *
            (PowerSeries.X ^ 2 + 1) -
          PowerSeries.C (1 - laurentX K) * PowerSeries.X ^ 2 := by
    have hl : PowerSeries.C (laurentX K ^ 2) + PowerSeries.C (laurentX K ^ 2) * PowerSeries.X ^ 4 -
        PowerSeries.X ^ 2 + PowerSeries.C (3 * laurentX K) * PowerSeries.X ^ 2 =
        PowerSeries.C (laurentX K) ^ 2 + PowerSeries.C (laurentX K) ^ 2 * PowerSeries.X ^ 4 -
          PowerSeries.X ^ 2 + PowerSeries.C 3 * PowerSeries.C (laurentX K) * PowerSeries.X ^ 2 := by
      simp only [map_pow, map_mul, map_ofNat]
    have hr : PowerSeries.C (laurentX K ^ 2 * (topWalkSeries K 2 1 0 : K⸨X⸩)) *
          (PowerSeries.X ^ 2 + 1) -
        PowerSeries.C (1 - laurentX K) * PowerSeries.X ^ 2 =
        PowerSeries.C (laurentX K) ^ 2 * PowerSeries.C (topWalkSeries K 2 1 0 : K⸨X⸩) *
            (PowerSeries.X ^ 2 + 1) -
          (1 - PowerSeries.C (laurentX K)) * PowerSeries.X ^ 2 := by
      simp only [map_mul, map_pow, map_sub, map_one]
    have htop2 := htop
    rw [← bivarTopLaurent_def] at htop2
    have h3' : (HahnSeries.ofPowerSeries ℤ K) 3 = (3 : K⸨X⸩) :=
      map_ofNat (HahnSeries.ofPowerSeries ℤ K) 3
    rw [h3'] at htop2
    rw [hl, hr, htop2]
  rw [kernelDenom_factorization_series] at htop'
  have hrhs_L :
      PowerSeries.C (laurentX K ^ 2 * (topWalkSeries K 2 1 0 : K⸨X⸩)) * (PowerSeries.X ^ 2 + 1) -
        PowerSeries.C (1 - laurentX K) * PowerSeries.X ^ 2 =
      -(PowerSeries.C (laurentX K ^ 2) *
        PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K)) *
        ((PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
          (PowerSeries.X - PowerSeries.C (kernelRoot₄ K)))) := by
    have h34 : (PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₄ K)) =
        PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₃ K ^ 2) := by
      rw [kernelRoot₄_eq, map_neg, map_pow]; ring
    have hcoeff_bot :
        laurentX K ^ 2 * ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K)) * kernelRoot₃ K ^ 2 =
          laurentX K ^ 2 * (topWalkSeries K 2 1 0 : K⸨X⸩) := by
      have hs13 : kernelRoot₁ K ^ 2 * kernelRoot₃ K ^ 2 = 1 := by
        rw [← mul_pow, kernelRoot₁_mul_kernelRoot₃, one_pow]
      have h0_L : (1 - 2 * laurentX K) * (topWalkSeries K 2 1 0 : K⸨X⸩) =
          1 + kernelRoot₃ K ^ 2 := by
        have h := congrArg (HahnSeries.ofPowerSeries ℤ K)
          (one_sub_mul_topWalkSeries_zero (K := K) (wTop := 2) (wBot := 1) rfl rfl)
        rw [kernelRoot₃_eq]
        simp only [map_mul, map_sub, map_add, map_pow, map_one, laurentX_eq] at h
        rw [Nat.cast_ofNat, map_ofNat] at h
        exact h
      calc
        laurentX K ^ 2 * ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K)) * kernelRoot₃ K ^ 2
            = laurentX K ^ 2 * ((kernelRoot₃ K ^ 2 + kernelRoot₁ K ^ 2 * kernelRoot₃ K ^ 2) /
                (1 - 2 * laurentX K)) := by ring
        _ = laurentX K ^ 2 * ((1 + kernelRoot₃ K ^ 2) / (1 - 2 * laurentX K)) := by
              rw [hs13, add_comm]
        _ = laurentX K ^ 2 * (((1 - 2 * laurentX K) * (topWalkSeries K 2 1 0 : K⸨X⸩)) /
                (1 - 2 * laurentX K)) := by rw [← h0_L]
        _ = laurentX K ^ 2 * (topWalkSeries K 2 1 0 : K⸨X⸩) := by
              rw [mul_div_cancel_left₀ _ h12z]
    have hnum_C :
        PowerSeries.C (laurentX K ^ 2 * (topWalkSeries K 2 1 0 : K⸨X⸩)) -
          PowerSeries.C (1 - laurentX K) =
        -(PowerSeries.C (laurentX K ^ 2) *
          PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K))) := by
      rw [← map_sub, ← map_mul, ← map_neg]
      congr 1
      linear_combination hnum_eq
    rw [h34]
    calc
      PowerSeries.C (laurentX K ^ 2 * (topWalkSeries K 2 1 0 : K⸨X⸩)) * (PowerSeries.X ^ 2 + 1) -
          PowerSeries.C (1 - laurentX K) * PowerSeries.X ^ 2
          = (PowerSeries.C (laurentX K ^ 2 * (topWalkSeries K 2 1 0 : K⸨X⸩)) -
              PowerSeries.C (1 - laurentX K)) * PowerSeries.X ^ 2 +
            PowerSeries.C (laurentX K ^ 2 * (topWalkSeries K 2 1 0 : K⸨X⸩)) := by ring
      _ = -(PowerSeries.C (laurentX K ^ 2) *
              PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K))) *
                PowerSeries.X ^ 2 +
            PowerSeries.C (laurentX K ^ 2 * ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K)) *
              kernelRoot₃ K ^ 2) := by rw [hnum_C, hcoeff_bot]
      _ = -(PowerSeries.C (laurentX K ^ 2) *
              PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K))) *
                PowerSeries.X ^ 2 +
            (PowerSeries.C (laurentX K ^ 2) *
              PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K))) *
              PowerSeries.C (kernelRoot₃ K ^ 2) := by simp only [map_mul]
      _ = -(PowerSeries.C (laurentX K ^ 2) *
              PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K)) *
              (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₃ K ^ 2))) := by ring
  rw [hrhs_L] at htop'
  have hfac_z : PowerSeries.C (laurentX K ^ 2) *
      (((PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₄ K))) *
      ((PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₂ K)) *
        bivarTopLaurent K 2 1 +
        PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K)))) = 0 := by
    calc
      PowerSeries.C (laurentX K ^ 2) *
          (((PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
            (PowerSeries.X - PowerSeries.C (kernelRoot₄ K))) *
          ((PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
            (PowerSeries.X - PowerSeries.C (kernelRoot₂ K)) *
            bivarTopLaurent K 2 1 +
            PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K))))
          = (PowerSeries.C (laurentX K ^ 2) *
              (PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
              (PowerSeries.X - PowerSeries.C (kernelRoot₂ K)) *
              (PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
              (PowerSeries.X - PowerSeries.C (kernelRoot₄ K)) *
              bivarTopLaurent K 2 1) +
            PowerSeries.C (laurentX K ^ 2) *
              PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K)) *
              ((PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
                (PowerSeries.X - PowerSeries.C (kernelRoot₄ K))) := by ring
      _ = 0 := by rw [htop']; ring
  have hfac :
      ((PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₄ K))) *
      ((PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₂ K)) *
        bivarTopLaurent K 2 1 +
        PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K))) = 0 :=
    (mul_eq_zero.mp hfac_z).resolve_left (powerSeries_C_ne_zero' (pow_ne_zero 2 hz))
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (bad_factors_ne_zero' K))

/-- Geometric series representation of `F(u)` when `(wTop, wBot) = (2, 1)` in `(K⸨X⸩)⟦X⟧`:
`F(u) = ((1 + s₁^2) / ((1 - 2z) s₁^2)) / (1 - u^2 / s₁^2)`. -/
theorem bivarTopLaurent_two_one_eq (K : Type*) [Field K] [CharZero K] :
    bivarTopLaurent K 2 1 =
      PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / ((1 - 2 * laurentX K) * kernelRoot₁ K ^ 2)) *
        evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹) := by
  have hs1' : kernelRoot₁ K ≠ 0 := kernelRoot₁_ne_zero K
  have hs1 : kernelRoot₁ K ^ 2 ≠ 0 := pow_ne_zero 2 hs1'
  have htop := bivarTopLaurent_two_one_mul_good_factors K
  rw [sub_kernelRoot₁_mul_sub_kernelRoot₂] at htop
  have h1 : (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
      (PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / ((1 - 2 * laurentX K) * kernelRoot₁ K ^ 2)) *
        evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹)) =
      -PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K)) := by
    have hgeom := one_sub_C_mul_X_sq_mul_evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹)
    have h1' : (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
        PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / ((1 - 2 * laurentX K) * kernelRoot₁ K ^ 2)) =
        -PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K)) *
          (1 - PowerSeries.C ((kernelRoot₁ K ^ 2)⁻¹) * PowerSeries.X ^ 2) := by
      have hc : (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
          PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / ((1 - 2 * laurentX K) * kernelRoot₁ K ^ 2)) =
          PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / ((1 - 2 * laurentX K) * kernelRoot₁ K ^ 2)) *
            PowerSeries.X ^ 2 -
          PowerSeries.C (kernelRoot₁ K ^ 2 *
            ((1 + kernelRoot₁ K ^ 2) / ((1 - 2 * laurentX K) * kernelRoot₁ K ^ 2))) := by
        rw [map_mul]; ring
      have hc1 : kernelRoot₁ K ^ 2 *
          ((1 + kernelRoot₁ K ^ 2) / ((1 - 2 * laurentX K) * kernelRoot₁ K ^ 2)) =
          (1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K) := by
        calc
          kernelRoot₁ K ^ 2 *
              ((1 + kernelRoot₁ K ^ 2) / ((1 - 2 * laurentX K) * kernelRoot₁ K ^ 2))
              = ((1 + kernelRoot₁ K ^ 2) * kernelRoot₁ K ^ 2) /
                  ((1 - 2 * laurentX K) * kernelRoot₁ K ^ 2) := by ring
          _ = (1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K) := mul_div_mul_right _ _ hs1
      have hc2 : ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K)) * (kernelRoot₁ K ^ 2)⁻¹ =
          (1 + kernelRoot₁ K ^ 2) / ((1 - 2 * laurentX K) * kernelRoot₁ K ^ 2) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
      rw [hc, hc1, ← hc2, map_mul]
      ring
    calc
      (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
          (PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / ((1 - 2 * laurentX K) * kernelRoot₁ K ^ 2)) *
            evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹))
          = ((PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
              PowerSeries.C ((1 + kernelRoot₁ K ^ 2) /
                ((1 - 2 * laurentX K) * kernelRoot₁ K ^ 2))) *
              evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹) := by ring
      _ = -PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K)) *
            ((1 - PowerSeries.C ((kernelRoot₁ K ^ 2)⁻¹) * PowerSeries.X ^ 2) *
              evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹)) := by rw [h1', mul_assoc]
      _ = -PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - 2 * laurentX K)) := by rw [hgeom, mul_one]
  have hdiff : (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
      (bivarTopLaurent K 2 1 -
        PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / ((1 - 2 * laurentX K) * kernelRoot₁ K ^ 2)) *
          evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹)) = 0 := by
    rw [mul_sub, htop, h1, sub_self]
  have hunit : PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2) ≠ 0 := by
    intro h
    have h0 := congrArg PowerSeries.constantCoeff h
    simp [hs1] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hunit)

/-- Even-level generating function formula (`arXiv:2605.10113`, Section 3):
`f_{2k}(z) = (1 + s₁^2) / ((1 - 2z) s₁^{2k+2})` in `K⸨X⸩`. -/
theorem topWalkSeries_two_one_even_laurent (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    (topWalkSeries K 2 1 (2 * k) : K⸨X⸩) =
      (1 + kernelRoot₁ K ^ 2) / ((1 - 2 * laurentX K) * kernelRoot₁ K ^ (2 * k + 2)) := by
  have hcoeff := congrArg (PowerSeries.coeff (2 * k)) (bivarTopLaurent_two_one_eq K)
  rw [coeff_bivarTopLaurent, PowerSeries.coeff_C_mul, coeff_evenPowSeries] at hcoeff
  have hev : Even (2 * k) := ⟨k, by ring⟩
  have hdiv : (2 * k) / 2 = k := by omega
  simp only [hev, ↓reduceIte, hdiv] at hcoeff
  rw [hcoeff, inv_pow, ← pow_mul, ← div_eq_mul_inv, div_div, mul_assoc (1 - 2 * laurentX K),
    ← pow_add, add_comm 2 (2 * k)]

/-- Odd-level generating function formula (`arXiv:2605.10113`, Section 3):
`g_{2k+1}(z) = 1 / (z s₁^{2k+2})` in `K⸨X⸩` (unchanged from Section 1). -/
theorem botWalkSeries_two_one_odd_laurent (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    (botWalkSeries K 2 1 (2 * k + 1) : K⸨X⸩) =
      1 / (laurentX K * kernelRoot₁ K ^ (2 * k + 2)) :=
  botWalkSeries_odd_laurent K rfl rfl k

/-- Combined Section 3 theorem (`arXiv:2605.10113`): closed-form generating functions for
even-variant Motzkin paths (level `0`, level `2k`, and level `2k + 1`). -/
theorem main_theorem_evenVariant (K : Type*) [Field K] [CharZero K] :
    ((topWalkSeries K 2 1 0 : K⸨X⸩) =
        (1 - 3 * laurentX K + 2 * laurentX K ^ 2 - (kernelRadical K : K⸨X⸩)) /
          (2 * (1 - 2 * laurentX K) * laurentX K ^ 2)) ∧
    (∀ k : ℕ, (topWalkSeries K 2 1 (2 * k) : K⸨X⸩) =
        (1 + kernelRoot₁ K ^ 2) / ((1 - 2 * laurentX K) * kernelRoot₁ K ^ (2 * k + 2))) ∧
    (∀ k : ℕ, (botWalkSeries K 2 1 (2 * k + 1) : K⸨X⸩) =
        1 / (laurentX K * kernelRoot₁ K ^ (2 * k + 2))) :=
  ⟨topWalkSeries_two_one_zero_laurent K, topWalkSeries_two_one_even_laurent K,
    botWalkSeries_two_one_odd_laurent K⟩

/-! ### Algebraic equation, differential equations, D-finiteness, and recurrence for `(2, 1)` -/

/-- Quadratic algebraic equation satisfied by `y = topWalkSeries K 2 1 0`:
`(1 - 2z) z^2 y^2 - (1 - 3z + 2z^2) y + (1 - z) = 0`. -/
theorem topWalkSeries_two_one_algebraic_eq (K : Type*) [Field K] [CharZero K] :
    let y : K⟦X⟧ := topWalkSeries K 2 1 0
    (PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3) * y ^ 2 -
        (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * y +
      (1 - PowerSeries.X) = 0 := by
  intro y
  have hcl := two_mul_one_sub_two_mul_X_mul_X_sq_mul_topWalkSeries_two_one K
  have hW := kernelRadical_sq K
  rw [kernelDiscriminant_eq] at hW
  set S : K⟦X⟧ :=
    1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 -
      2 * (1 - 2 * PowerSeries.X) * PowerSeries.X ^ 2 * y
  have hS : S = kernelRadical K := by simp only [S, y]; linear_combination -hcl
  have hmul : (4 : K⟦X⟧) * (1 - 2 * PowerSeries.X) * PowerSeries.X ^ 2 *
      ((PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3) * y ^ 2 -
        (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * y + (1 - PowerSeries.X)) = 0 := by
    have hS2 : S ^ 2 = (1 - 3 * PowerSeries.X) ^ 2 - 4 * PowerSeries.X ^ 4 := by rw [hS, hW]
    simp only [S] at hS2
    linear_combination hS2
  have h4x : (4 : K⟦X⟧) * (1 - 2 * PowerSeries.X) * PowerSeries.X ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (four_ne_zero_ps K) (one_sub_two_X_ne_zero K))
      (pow_ne_zero 2 PowerSeries.X_ne_zero)
  exact (mul_eq_zero.mp hmul).resolve_left h4x

private lemma deriv_C_mul_X_pow' (K : Type*) [Field K] (c : K) (k : ℕ) :
    d⁄dX (PowerSeries.C c * PowerSeries.X ^ (k + 1)) =
      PowerSeries.C (c * ((k + 1 : ℕ) : K)) * PowerSeries.X ^ k := by
  rw [(d⁄dX).leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
    PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one,
    Nat.add_sub_cancel, smul_eq_mul, map_mul, map_natCast]
  ring

private lemma deriv_mul_eq {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    d⁄dX (f * g) = f * d⁄dX g + g * d⁄dX f := by
  rw [(d⁄dX).leibniz, smul_eq_mul, smul_eq_mul, add_comm]

private lemma coeff_nat_mul_X_pow {R : Type*} [CommRing R] (c : R) (k : ℕ) (f : R⟦X⟧) (m : ℕ)
    (hkm : k ≤ m) :
    PowerSeries.coeff m (PowerSeries.C c * (PowerSeries.X ^ k * f)) =
      c * PowerSeries.coeff (m - k) f := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left hkm]

private lemma coeff_nat_mul_X_pow_lt {R : Type*} [CommRing R] (c : R) (k : ℕ) (f : R⟦X⟧) (m : ℕ)
    (hkm : m < k) :
    PowerSeries.coeff m (PowerSeries.C c * (PowerSeries.X ^ k * f)) = 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_right (not_le.mpr hkm), mul_zero]

/-- First-order inhomogeneous differential equation satisfied by `y = topWalkSeries K 2 1 0`:
`(2 - 5z + 3z^2) + (-2 + 11z - 17z^2 + 2z^3 + 4z^4) y + (4z^5 - 9z^3 + 6z^2 - z) y' = 0`. -/
theorem topWalkSeries_two_one_ode_first (K : Type*) [Field K] [CharZero K] :
    let y : K⟦X⟧ := topWalkSeries K 2 1 0
    (2 - 5 * PowerSeries.X + 3 * PowerSeries.X ^ 2) +
        (-2 + 11 * PowerSeries.X - 17 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 +
          4 * PowerSeries.X ^ 4) * y +
        (4 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 -
          PowerSeries.X) * d⁄dX y = 0 := by
  intro y
  have hcl := two_mul_one_sub_two_mul_X_mul_X_sq_mul_topWalkSeries_two_one K
  have hW := kernelRadical_sq K
  rw [kernelDiscriminant_eq] at hW
  set S : K⟦X⟧ :=
    1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 -
      2 * (1 - 2 * PowerSeries.X) * PowerSeries.X ^ 2 * y
  have hS : S = kernelRadical K := by simp only [S, y]; linear_combination -hcl
  have hS2 : S ^ 2 = (1 - 3 * PowerSeries.X) ^ 2 - 4 * PowerSeries.X ^ 4 := by rw [hS, hW]
  have hdS2 := congrArg (d⁄dX) hS2
  have hd_lhs : d⁄dX (S ^ 2) = 2 * S * d⁄dX S := by
    rw [PowerSeries.derivative_pow, show (2 - 1 : ℕ) = 1 from rfl, pow_one]; ring
  have hd_3 : d⁄dX (3 * PowerSeries.X : K⟦X⟧) = 3 := by
    have h : (3 : K⟦X⟧) * PowerSeries.X = PowerSeries.C (3 : K) * PowerSeries.X ^ (0 + 1) := by
      simp [map_ofNat]
    rw [h, deriv_C_mul_X_pow' K 3 0]; simp [map_ofNat]
  have hd_4_4 : d⁄dX (4 * PowerSeries.X ^ 4 : K⟦X⟧) = 16 * PowerSeries.X ^ 3 := by
    have h : (4 : K⟦X⟧) * PowerSeries.X ^ 4 =
        PowerSeries.C (4 : K) * PowerSeries.X ^ (3 + 1) := by
      simp [map_ofNat]
    rw [h, deriv_C_mul_X_pow' K 4 3]; norm_num [map_ofNat]
  have hd_rhs : d⁄dX ((1 - 3 * PowerSeries.X : K⟦X⟧) ^ 2 - 4 * PowerSeries.X ^ 4) =
      (-6 : K⟦X⟧) + 18 * PowerSeries.X - 16 * PowerSeries.X ^ 3 := by
    rw [map_sub, PowerSeries.derivative_pow, map_sub, PowerSeries.derivative_one, zero_sub,
      hd_3, hd_4_4]
    simp only [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    ring
  rw [hd_lhs, hd_rhs] at hdS2
  have hdS_eq : d⁄dX S = (-3 + 4 * PowerSeries.X) -
      (4 * PowerSeries.X - 12 * PowerSeries.X ^ 2) * y -
      (2 * PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3) * d⁄dX y := by
    have hS' : S = 1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 -
        (2 * PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3) * y := by
      simp only [S]; ring
    have hd_2 : d⁄dX (2 * PowerSeries.X ^ 2 : K⟦X⟧) = 4 * PowerSeries.X := by
      have h : (2 : K⟦X⟧) * PowerSeries.X ^ 2 =
          PowerSeries.C (2 : K) * PowerSeries.X ^ (1 + 1) := by
        simp [map_ofNat]
      rw [h, deriv_C_mul_X_pow' K 2 1]; norm_num [map_ofNat]
    have hd_4_3 : d⁄dX (4 * PowerSeries.X ^ 3 : K⟦X⟧) = 12 * PowerSeries.X ^ 2 := by
      have h : (4 : K⟦X⟧) * PowerSeries.X ^ 3 =
          PowerSeries.C (4 : K) * PowerSeries.X ^ (2 + 1) := by
        simp [map_ofNat]
      rw [h, deriv_C_mul_X_pow' K 4 2]; norm_num [map_ofNat]
    rw [hS', map_sub, map_add, map_sub, PowerSeries.derivative_one, zero_sub,
      hd_3, hd_2, deriv_mul_eq _ y, map_sub, hd_2, hd_4_3]
    ring
  have hS_sq_mul : 2 * ((1 - 3 * PowerSeries.X) ^ 2 - 4 * PowerSeries.X ^ 4) * d⁄dX S =
      (-6 + 18 * PowerSeries.X - 16 * PowerSeries.X ^ 3) * S := by
    calc
      2 * ((1 - 3 * PowerSeries.X) ^ 2 - 4 * PowerSeries.X ^ 4) * d⁄dX S
          = S * (2 * S * d⁄dX S) := by rw [← hS2]; ring
      _ = S * (-6 + 18 * PowerSeries.X - 16 * PowerSeries.X ^ 3) := by rw [hdS2]
      _ = (-6 + 18 * PowerSeries.X - 16 * PowerSeries.X ^ 3) * S := by ring
  rw [hdS_eq] at hS_sq_mul
  have hmul : (4 * PowerSeries.X : K⟦X⟧) * (1 - 2 * PowerSeries.X) *
      ((2 - 5 * PowerSeries.X + 3 * PowerSeries.X ^ 2) +
        (-2 + 11 * PowerSeries.X - 17 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 +
          4 * PowerSeries.X ^ 4) * y +
        (4 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 -
          PowerSeries.X) * d⁄dX y) = 0 := by
    linear_combination hS_sq_mul
  exact (mul_eq_zero.mp hmul).resolve_left
    (mul_ne_zero (four_X_ne_zero K) (one_sub_two_X_ne_zero K))

/-- Second-order homogeneous linear ODE satisfied by `y = topWalkSeries K 2 1 0`. -/
theorem topWalkSeries_two_one_ode_hom (K : Type*) [Field K] [CharZero K] :
    let y : K⟦X⟧ := topWalkSeries K 2 1 0
    2 * (12 * PowerSeries.X ^ 5 - 27 * PowerSeries.X ^ 4 + 6 * PowerSeries.X ^ 3 +
        32 * PowerSeries.X ^ 2 - 28 * PowerSeries.X + 6) * y +
      2 * (PowerSeries.X - 1) * (24 * PowerSeries.X ^ 5 - 23 * PowerSeries.X ^ 4 -
        43 * PowerSeries.X ^ 3 + 63 * PowerSeries.X ^ 2 - 25 * PowerSeries.X + 3) * d⁄dX y +
      PowerSeries.X * (PowerSeries.X - 1) ^ 2 * (2 * PowerSeries.X - 1) *
        (3 * PowerSeries.X - 2) * (2 * PowerSeries.X ^ 2 + 3 * PowerSeries.X - 1) *
        (d⁄dX)^[2] y = 0 := by
  intro y
  have hode := topWalkSeries_two_one_ode_first K
  dsimp only at hode
  have hd_ode := congrArg (d⁄dX) hode
  rw [map_zero] at hd_ode
  have hd2 : d⁄dX (d⁄dX y) = (d⁄dX)^[2] y := rfl
  have hd_p0 : d⁄dX (2 - 5 * PowerSeries.X + 3 * PowerSeries.X ^ 2 : K⟦X⟧) =
      -5 + 6 * PowerSeries.X := by
    have hexp : (2 - 5 * PowerSeries.X + 3 * PowerSeries.X ^ 2 : K⟦X⟧) =
        PowerSeries.C (2 : K) - PowerSeries.C (5 : K) * PowerSeries.X ^ (0 + 1) +
          PowerSeries.C (3 : K) * PowerSeries.X ^ (1 + 1) := by
      simp [map_ofNat]
    rw [hexp, map_add, map_sub, PowerSeries.derivative_C, deriv_C_mul_X_pow' K 5 0,
      deriv_C_mul_X_pow' K 3 1]
    norm_num [map_ofNat]
  have hd_p1 : d⁄dX (-2 + 11 * PowerSeries.X - 17 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 +
      4 * PowerSeries.X ^ 4 : K⟦X⟧) =
      11 - 34 * PowerSeries.X + 6 * PowerSeries.X ^ 2 + 16 * PowerSeries.X ^ 3 := by
    have hexp : (-2 + 11 * PowerSeries.X - 17 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 +
        4 * PowerSeries.X ^ 4 : K⟦X⟧) =
        -PowerSeries.C (2 : K) + PowerSeries.C (11 : K) * PowerSeries.X ^ (0 + 1) -
          PowerSeries.C (17 : K) * PowerSeries.X ^ (1 + 1) +
          PowerSeries.C (2 : K) * PowerSeries.X ^ (2 + 1) +
          PowerSeries.C (4 : K) * PowerSeries.X ^ (3 + 1) := by
      simp [map_ofNat]
    rw [hexp, map_add, map_add, map_sub, map_add, map_neg, PowerSeries.derivative_C,
      deriv_C_mul_X_pow' K 11 0, deriv_C_mul_X_pow' K 17 1, deriv_C_mul_X_pow' K 2 2,
      deriv_C_mul_X_pow' K 4 3]
    norm_num [map_ofNat]
  have hd_p2 : d⁄dX (4 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 -
      PowerSeries.X : K⟦X⟧) =
      20 * PowerSeries.X ^ 4 - 27 * PowerSeries.X ^ 2 + 12 * PowerSeries.X - 1 := by
    have hexp : (4 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 -
        PowerSeries.X : K⟦X⟧) =
        PowerSeries.C (4 : K) * PowerSeries.X ^ (4 + 1) -
          PowerSeries.C (9 : K) * PowerSeries.X ^ (2 + 1) +
          PowerSeries.C (6 : K) * PowerSeries.X ^ (1 + 1) - PowerSeries.X := by
      simp [map_ofNat]
    rw [hexp, map_sub, map_add, map_sub, PowerSeries.derivative_X, deriv_C_mul_X_pow' K 4 4,
      deriv_C_mul_X_pow' K 9 2, deriv_C_mul_X_pow' K 6 1]
    norm_num [map_ofNat]
  have hcomb :
      (2 - 5 * PowerSeries.X + 3 * PowerSeries.X ^ 2) * d⁄dX
        ((2 - 5 * PowerSeries.X + 3 * PowerSeries.X ^ 2) +
          (-2 + 11 * PowerSeries.X - 17 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 +
            4 * PowerSeries.X ^ 4) * y +
          (4 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 -
            PowerSeries.X) * d⁄dX y) -
      (-5 + 6 * PowerSeries.X) *
        ((2 - 5 * PowerSeries.X + 3 * PowerSeries.X ^ 2) +
          (-2 + 11 * PowerSeries.X - 17 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 +
            4 * PowerSeries.X ^ 4) * y +
          (4 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 -
            PowerSeries.X) * d⁄dX y) = 0 := by
    rw [hd_ode, hode, mul_zero, mul_zero, sub_zero]
  rw [map_add, map_add, deriv_mul_eq, deriv_mul_eq, hd_p0, hd_p1, hd_p2, hd2] at hcomb
  linear_combination hcomb

/-- `topWalkSeries K 2 1 0` is D-finite (`PowerSeries.IsDFinite`) over `K`. -/
theorem topWalkSeries_two_one_isDFinite (K : Type*) [Field K] [CharZero K] :
    PowerSeries.IsDFinite K (topWalkSeries K 2 1 0) := by
  let p₀ : Polynomial K := 2 * (12 * Polynomial.X ^ 5 - 27 * Polynomial.X ^ 4 +
    6 * Polynomial.X ^ 3 + 32 * Polynomial.X ^ 2 - 28 * Polynomial.X + 6)
  let p₁ : Polynomial K := 2 * (Polynomial.X - 1) * (24 * Polynomial.X ^ 5 -
    23 * Polynomial.X ^ 4 - 43 * Polynomial.X ^ 3 + 63 * Polynomial.X ^ 2 -
    25 * Polynomial.X + 3)
  let p₂ : Polynomial K := Polynomial.X * (Polynomial.X - 1) ^ 2 * (2 * Polynomial.X - 1) *
    (3 * Polynomial.X - 2) * (2 * Polynomial.X ^ 2 + 3 * Polynomial.X - 1)
  refine PowerSeries.isDFinite_def.mpr ⟨2, ![p₀, p₁, p₂], ?_, ?_⟩
  · change p₂ ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_) ?_) ?_
    · exact pow_ne_zero 2 (fun h ↦ by have := congrArg (Polynomial.eval 0) h; norm_num at this)
    · exact fun h ↦ by have := congrArg (Polynomial.eval 0) h; norm_num at this
    · exact fun h ↦ by have := congrArg (Polynomial.eval 0) h; norm_num at this
    · exact fun h ↦ by have := congrArg (Polynomial.eval 0) h; norm_num at this
  · rw [Fin.sum_univ_three]
    change p₀ • topWalkSeries K 2 1 0 + p₁ • d⁄dX (topWalkSeries K 2 1 0) +
      p₂ • (d⁄dX)^[2] (topWalkSeries K 2 1 0) = 0
    have hsmul : ∀ q : Polynomial K, ∀ f : K⟦X⟧,
        q • f = (q : K⟦X⟧) * f := fun q f ↦ by
      rw [Algebra.smul_def, PowerSeries.algebraMap_apply']
      simp only [Algebra.algebraMap_self, PowerSeries.map_id, id_eq]
    rw [hsmul, hsmul, hsmul]
    have hp₀ : (p₀ : K⟦X⟧) = 2 * (12 * PowerSeries.X ^ 5 - 27 * PowerSeries.X ^ 4 +
        6 * PowerSeries.X ^ 3 + 32 * PowerSeries.X ^ 2 - 28 * PowerSeries.X + 6) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      simp only [p₀, map_mul, map_add, map_sub, map_pow, map_ofNat,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    have hp₁ : (p₁ : K⟦X⟧) = 2 * (PowerSeries.X - 1) * (24 * PowerSeries.X ^ 5 -
        23 * PowerSeries.X ^ 4 - 43 * PowerSeries.X ^ 3 + 63 * PowerSeries.X ^ 2 -
        25 * PowerSeries.X + 3) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      simp only [p₁, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    have hp₂ : (p₂ : K⟦X⟧) = PowerSeries.X * (PowerSeries.X - 1) ^ 2 *
        (2 * PowerSeries.X - 1) * (3 * PowerSeries.X - 2) *
        (2 * PowerSeries.X ^ 2 + 3 * PowerSeries.X - 1) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      simp only [p₂, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    rw [hp₀, hp₁, hp₂]
    exact topWalkSeries_two_one_ode_hom K

/-- Four-term holonomic recurrence for `b(n) = coeff n (topWalkSeries K 2 1 0)`:
`4(n + 1)b(n) + 2b(n + 1) - (9n + 35)b(n + 2) + (6n + 29)b(n + 3) - (n + 6)b(n + 4) = 0`. -/
theorem topWalkSeries_two_one_recurrence (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    let b : ℕ → K := fun m ↦ PowerSeries.coeff m (topWalkSeries K 2 1 0)
    4 * ((n : K) + 1) * b n + 2 * b (n + 1) - (9 * (n : K) + 35) * b (n + 2) +
        (6 * (n : K) + 29) * b (n + 3) - ((n : K) + 6) * b (n + 4) = 0 := by
  intro b
  set y : K⟦X⟧ := topWalkSeries K 2 1 0
  have hode := congrArg (PowerSeries.coeff (n + 4)) (topWalkSeries_two_one_ode_first K)
  rw [map_zero, map_add, map_add] at hode
  have h1 : PowerSeries.coeff (n + 4)
      (2 - 5 * PowerSeries.X + 3 * PowerSeries.X ^ 2 : K⟦X⟧) = 0 := by
    have hpoly : (2 - 5 * PowerSeries.X + 3 * PowerSeries.X ^ 2 : K⟦X⟧) =
        PowerSeries.C (2 : K) * (PowerSeries.X ^ 0 * 1) -
          PowerSeries.C (5 : K) * (PowerSeries.X ^ 1 * 1) +
          PowerSeries.C (3 : K) * (PowerSeries.X ^ 2 * 1) := by
      simp [map_ofNat]
    rw [hpoly, map_add, map_sub, coeff_nat_mul_X_pow 2 0 _ _ (by omega),
      coeff_nat_mul_X_pow 5 1 _ _ (by omega), coeff_nat_mul_X_pow 3 2 _ _ (by omega)]
    have h0' : PowerSeries.coeff (n + 4 - 0) (1 : K⟦X⟧) = 0 := by
      rw [PowerSeries.coeff_one]; exact ite_eq_right (by omega)
    have h1' : PowerSeries.coeff (n + 4 - 1) (1 : K⟦X⟧) = 0 := by
      rw [PowerSeries.coeff_one]; exact ite_eq_right (by omega)
    have h2' : PowerSeries.coeff (n + 4 - 2) (1 : K⟦X⟧) = 0 := by
      rw [PowerSeries.coeff_one]; exact ite_eq_right (by omega)
    rw [h0', h1', h2']; ring
  have h2 : PowerSeries.coeff (n + 4)
      ((-2 + 11 * PowerSeries.X - 17 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 +
        4 * PowerSeries.X ^ 4) * y) =
      -2 * b (n + 4) + 11 * b (n + 3) - 17 * b (n + 2) + 2 * b (n + 1) + 4 * b n := by
    have hexp : (-2 + 11 * PowerSeries.X - 17 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 +
        4 * PowerSeries.X ^ 4) * y =
        -(PowerSeries.C (2 : K) * (PowerSeries.X ^ 0 * y)) +
          PowerSeries.C (11 : K) * (PowerSeries.X ^ 1 * y) -
          PowerSeries.C (17 : K) * (PowerSeries.X ^ 2 * y) +
          PowerSeries.C (2 : K) * (PowerSeries.X ^ 3 * y) +
          PowerSeries.C (4 : K) * (PowerSeries.X ^ 4 * y) := by
      simp [map_ofNat]; ring
    rw [hexp, map_add, map_add, map_sub, map_add, map_neg,
      coeff_nat_mul_X_pow 2 0 _ _ (by omega), coeff_nat_mul_X_pow 11 1 _ _ (by omega),
      coeff_nat_mul_X_pow 17 2 _ _ (by omega), coeff_nat_mul_X_pow 2 3 _ _ (by omega),
      coeff_nat_mul_X_pow 4 4 _ _ (by omega),
      show n + 4 - 0 = n + 4 by omega, show n + 4 - 1 = n + 3 by omega,
      show n + 4 - 2 = n + 2 by omega, show n + 4 - 3 = n + 1 by omega,
      show n + 4 - 4 = n by omega]
    norm_num [b, y]
  have h3 : PowerSeries.coeff (n + 4)
      ((4 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 -
        PowerSeries.X) * d⁄dX y) =
      4 * (n : K) * b n - 9 * ((n : K) + 2) * b (n + 2) + 6 * ((n : K) + 3) * b (n + 3) -
        ((n : K) + 4) * b (n + 4) := by
    have hexp : (4 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 2 -
        PowerSeries.X) * d⁄dX y =
        PowerSeries.C (4 : K) * (PowerSeries.X ^ 5 * d⁄dX y) -
          PowerSeries.C (9 : K) * (PowerSeries.X ^ 3 * d⁄dX y) +
          PowerSeries.C (6 : K) * (PowerSeries.X ^ 2 * d⁄dX y) - PowerSeries.X ^ 1 * d⁄dX y := by
      simp [map_ofNat]; ring
    rw [hexp, map_sub, map_add, map_sub, coeff_nat_mul_X_pow 9 3 _ _ (by omega),
      coeff_nat_mul_X_pow 6 2 _ _ (by omega), PowerSeries.coeff_X_pow_mul']
    rw [ite_eq_left (by omega : 1 ≤ n + 4), show n + 4 - 3 = n + 1 by omega,
      show n + 4 - 2 = n + 2 by omega, show n + 4 - 1 = n + 3 by omega]
    by_cases hn0 : n = 0
    · subst hn0
      rw [coeff_nat_mul_X_pow_lt 4 5 _ _ (by omega)]
      simp only [PowerSeries.coeff_derivative, Nat.cast_zero, mul_zero, zero_mul, zero_sub]
      norm_num [b, y]; ring
    · rw [coeff_nat_mul_X_pow 4 5 _ _ (by omega), show n + 4 - 5 = n - 1 by omega]
      simp only [PowerSeries.coeff_derivative, show n - 1 + 1 = n by omega]
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn0), Nat.cast_one]
      simp only [Nat.cast_add, Nat.cast_ofNat, b, y]
      ring
  rw [h1, zero_add, h2, h3] at hode
  linear_combination hode

/-- Exact initial walk counts `b(0)..b(3) = 1, 2, 5, 13` for `EvenVariantMotzkinPath` returning to
height `0`. -/
theorem topWalkSeries_two_one_init (K : Type*) [Semiring K] :
    PowerSeries.coeff 0 (topWalkSeries K 2 1 0) = 1 ∧
    PowerSeries.coeff 1 (topWalkSeries K 2 1 0) = 2 ∧
    PowerSeries.coeff 2 (topWalkSeries K 2 1 0) = 5 ∧
    PowerSeries.coeff 3 (topWalkSeries K 2 1 0) = 13 := by
  simp only [coeff_topWalkSeries]
  have h0 : Fintype.card (TwoLayerWalk 2 1 0 (0, .even) (0, .even)) = 1 := by decide
  have h1 : Fintype.card (TwoLayerWalk 2 1 1 (0, .even) (0, .even)) = 2 := by decide
  have h2 : Fintype.card (TwoLayerWalk 2 1 2 (0, .even) (0, .even)) = 5 := by decide
  have h3 : Fintype.card (TwoLayerWalk 2 1 3 (0, .even) (0, .even)) = 13 := by decide
  simp [h0, h1, h2, h3]

/-- Exact Section 3 generating-function Taylor coefficients (`A176677-neu.tex`, Section 3):
`f₀(z) = 1 + 2z + 5z^2 + 13z^3 + 35z^4 + 97z^5 + 276z^6 + 804z^7 + 2391z^8 + ⋯`. -/
theorem topWalkSeries_two_one_coeffs (K : Type*) [Field K] [CharZero K] :
    PowerSeries.coeff 0 (topWalkSeries K 2 1 0) = 1 ∧
    PowerSeries.coeff 1 (topWalkSeries K 2 1 0) = 2 ∧
    PowerSeries.coeff 2 (topWalkSeries K 2 1 0) = 5 ∧
    PowerSeries.coeff 3 (topWalkSeries K 2 1 0) = 13 ∧
    PowerSeries.coeff 4 (topWalkSeries K 2 1 0) = 35 ∧
    PowerSeries.coeff 5 (topWalkSeries K 2 1 0) = 97 ∧
    PowerSeries.coeff 6 (topWalkSeries K 2 1 0) = 276 ∧
    PowerSeries.coeff 7 (topWalkSeries K 2 1 0) = 804 ∧
    PowerSeries.coeff 8 (topWalkSeries K 2 1 0) = 2391 := by
  obtain ⟨b0, b1, b2, b3⟩ := topWalkSeries_two_one_init K
  have r0 := topWalkSeries_two_one_recurrence K 0
  have r1 := topWalkSeries_two_one_recurrence K 1
  have r2 := topWalkSeries_two_one_recurrence K 2
  have r3 := topWalkSeries_two_one_recurrence K 3
  have r4 := topWalkSeries_two_one_recurrence K 4
  dsimp only at r0 r1 r2 r3 r4
  rw [b0, b1, b2, b3] at r0
  have b4 : PowerSeries.coeff 4 (topWalkSeries K 2 1 0) = 35 :=
    mul_left_cancel₀ (by norm_num : (6 : K) ≠ 0)
      (by simp only [Nat.cast_zero] at r0; linear_combination -r0)
  rw [b1, b2, b3, b4] at r1
  have b5 : PowerSeries.coeff 5 (topWalkSeries K 2 1 0) = 97 :=
    mul_left_cancel₀ (by norm_num : (7 : K) ≠ 0)
      (by simp only [Nat.cast_one] at r1; linear_combination -r1)
  rw [b2, b3, b4, b5] at r2
  have b6 : PowerSeries.coeff 6 (topWalkSeries K 2 1 0) = 276 :=
    mul_left_cancel₀ (by norm_num : (8 : K) ≠ 0)
      (by simp only [Nat.cast_ofNat] at r2; linear_combination -r2)
  rw [b3, b4, b5, b6] at r3
  have b7 : PowerSeries.coeff 7 (topWalkSeries K 2 1 0) = 804 :=
    mul_left_cancel₀ (by norm_num : (9 : K) ≠ 0)
      (by simp only [Nat.cast_ofNat] at r3; linear_combination -r3)
  rw [b4, b5, b6, b7] at r4
  have b8 : PowerSeries.coeff 8 (topWalkSeries K 2 1 0) = 2391 :=
    mul_left_cancel₀ (by norm_num : (10 : K) ≠ 0)
      (by simp only [Nat.cast_ofNat] at r4; linear_combination -r4)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩

end Papers.arxiv_2605_10113
