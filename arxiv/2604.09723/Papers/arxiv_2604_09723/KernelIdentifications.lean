module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Order-3 pi-formulas,
   Apery-like kernels, and Clausen functoriality for Conservative Matrix Fields",
   arXiv:2604.09723, https://arxiv.org/abs/2604.09723. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2604_09723.SquareGauge

/-!
# Identification of the Three Printed Order-3 Kernels (`A036917`, Domb `A002895`, Catalan)

This module formalizes Sections 4.1 and 4.2 of Alex Shvets,
*Order-3 $\pi$-formulas, Apéry-like kernels, and Clausen functoriality for Conservative Matrix
Fields* (`arXiv:2604.09723`):

1. **Formal Clausen pullback identity**:
   `clausen_formal_identity` proves
   ${}_3F_2(\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}; 1, 1; 4 X (1 - X)) =
   {}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; 1; X)^2$ in $\mathbb{Q}\llbracket X\rrbracket$ via the
   formal power-series chain rule for `psTheta` and coefficient uniqueness of the order-3
   Chaundy–Vidūnas Euler ODE.
2. **First $\pi$-kernel and sequence `A036917`**:
   `a036917_eq_coeff_gauss_sq`, `a036917_recurrence`, `a036917_clausen_pullback`, and
   `first_pi_kernel_eq_a036917_rescaled`.
3. **Second $\pi$-kernel and Domb numbers `A002895`**:
   `dombNumber` and `second_pi_kernel_eq_domb_rescaled`.
4. **Catalan kernel from the Gauss-square family**:
   `catalan_gauss_square_recurrence`, `catalan_twist_satisfies_kernel_rec`,
   `catalan_kernel_eq_gauss_square_twist`, and `catalan_kernel_normalized`.

## Main declarations

- `clausen_formal_identity`.
- `a036917_eq_coeff_gauss_sq`, `a036917_recurrence`, `a036917_clausen_pullback`,
  `first_pi_kernel_eq_a036917_rescaled`.
- `dombNumber`, `second_pi_kernel_eq_domb_rescaled`.
- `catalan_gauss_square_recurrence`, `catalan_twist_satisfies_kernel_rec`,
  `catalan_kernel_eq_gauss_square_twist`, `catalan_kernel_normalized`.

## Source correspondence

- `\label{eq:clausen-pullback}`: `clausen_formal_identity`.
- `\label{thm:A036917kernel}`: `a036917_eq_coeff_gauss_sq`, `a036917_recurrence`,
  `a036917_clausen_pullback`, `first_pi_kernel_eq_a036917_rescaled`.
- `\label{thm:domb}`:
  `dombNumber`, `second_pi_kernel_eq_domb_rescaled`.
- `\label{thm:catalan-square}`:
  `catalan_gauss_square_recurrence`, `catalan_twist_satisfies_kernel_rec`,
  `catalan_kernel_eq_gauss_square_twist`, `catalan_kernel_normalized`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09723

noncomputable section

open Finset Polynomial
open scoped PowerSeries

/-! ### 1. Formal Clausen Pullback Identity -/

section ClausenPullback

/-- Helper: `psTheta` vanishes on numeral constants in `PowerSeries R`. -/
private theorem psTheta_ofNat {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    psTheta (OfNat.ofNat n : PowerSeries R) = 0 := by
  have h : (OfNat.ofNat n : PowerSeries R) = PowerSeries.C (OfNat.ofNat n : R) := rfl
  rw [h, psTheta_C]

/-- Formal power-series chain rule for `PowerSeries.derivative`: if `u` admits substitution
(`PowerSeries.HasSubst u`), then `(F.subst u)' = (F'.subst u) * u'`. -/
theorem derivative_subst {R : Type*} [CommRing R] {u : PowerSeries R}
    (hu : PowerSeries.HasSubst u) (F : PowerSeries R) :
    d⁄dX (PowerSeries.subst u F) = PowerSeries.subst u (d⁄dX F) * d⁄dX u := by
  ext n
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hu.eventually_coeff_pow_eq_zero (n + 1))
  let P : PowerSeries R := ∑ d ∈ range (N + 1), PowerSeries.C (PowerSeries.coeff d F) * u ^ d
  have hP_subst : ∀ k ≤ n + 1,
      PowerSeries.coeff k (PowerSeries.subst u F) = PowerSeries.coeff k P := by
    intro k hk
    rw [PowerSeries.coeff_subst' hu, map_sum,
      finsum_eq_sum_of_support_subset (s := range (N + 1))]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [PowerSeries.coeff_C_mul, smul_eq_mul]
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hlt
      have hdN : N ≤ d := by omega
      simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd
      exact hd (by rw [hN d hdN k hk, mul_zero])
  have hP_deriv : d⁄dX P =
      (∑ d ∈ range N, PowerSeries.C (PowerSeries.coeff d (d⁄dX F)) * u ^ d) * d⁄dX u := by
    have hterm : ∀ d : ℕ, d⁄dX (PowerSeries.C (PowerSeries.coeff d F) * u ^ d) =
        PowerSeries.C (PowerSeries.coeff d F) * (d • u ^ (d - 1) * d⁄dX u) := fun d ↦ by
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero, PowerSeries.derivative_pow, nsmul_eq_mul]
    simp only [P, map_sum, hterm]
    rw [Finset.sum_range_succ', zero_smul, zero_mul, mul_zero, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Nat.add_sub_cancel, nsmul_eq_mul, PowerSeries.coeff_derivative, map_mul,
      ← map_natCast PowerSeries.C, Nat.cast_add, Nat.cast_one]
    ring
  have hQ_subst : ∀ k ≤ n, PowerSeries.coeff k (PowerSeries.subst u (d⁄dX F)) =
      PowerSeries.coeff k
        (∑ d ∈ range N, PowerSeries.C (PowerSeries.coeff d (d⁄dX F)) * u ^ d) := by
    intro k hk
    have hk1 : k ≤ n + 1 := by omega
    rw [PowerSeries.coeff_subst' hu, map_sum,
      finsum_eq_sum_of_support_subset (s := range N)]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [PowerSeries.coeff_C_mul, smul_eq_mul]
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hlt
      have hdN : N ≤ d := by omega
      simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd
      exact hd (by rw [hN d hdN k hk1, mul_zero])
  have hLHS :
      PowerSeries.coeff n (d⁄dX (PowerSeries.subst u F)) = PowerSeries.coeff n (d⁄dX P) := by
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, hP_subst (n + 1) le_rfl]
  rw [hLHS, hP_deriv, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have ha : ab.1 ≤ n := by
    have := Finset.mem_antidiagonal.mp hab
    omega
  rw [hQ_subst ab.1 ha]

/-- Euler-operator substitution identity $u \, \theta_X(\mathrm{subst}(u, F)) =
(\theta_X u) \, \mathrm{subst}(u, \theta_T F)$ without division. -/
theorem mul_psTheta_subst {R : Type*} [CommRing R] {u : PowerSeries R}
    (hu : PowerSeries.HasSubst u) (F : PowerSeries R) :
    u * psTheta (PowerSeries.subst u F) = psTheta u * PowerSeries.subst u (psTheta F) := by
  have hsubstX : PowerSeries.subst u (PowerSeries.X * d⁄dX F) =
      u * PowerSeries.subst u (d⁄dX F) := by
    rw [PowerSeries.subst_mul (ha := hu), PowerSeries.subst_X hu]
  rw [psTheta_def, psTheta_def, derivative_subst hu, psTheta_def, hsubstX]
  ring

/-- Cancellation of `4 * PowerSeries.X` in $\mathbb{Q}\llbracket X\rrbracket$. -/
private theorem four_X_mul_cancel {f g : PowerSeries ℚ}
    (h : 4 * PowerSeries.X * f = 4 * PowerSeries.X * g) : f = g := by
  ext n
  have hcoeff := congrArg (PowerSeries.coeff (n + 1)) h
  rw [mul_assoc, mul_assoc] at hcoeff
  simp only [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul] at hcoeff
  linarith

/-- For $u = 4 X (1 - X)$, $\theta_X(\mathrm{subst}(u, F))$ satisfies
$(1 - X)\,\theta_X(\mathrm{subst}(u, F)) = (1 - 2 X)\,\mathrm{subst}(u, \theta_T F)$. -/
private theorem one_sub_X_mul_psTheta_subst_clausen (F : PowerSeries ℚ) :
    let u : PowerSeries ℚ := 4 * PowerSeries.X * (1 - PowerSeries.X)
    (1 - PowerSeries.X) * psTheta (PowerSeries.subst u F) =
      (1 - 2 * PowerSeries.X) * PowerSeries.subst u (psTheta F) := by
  intro u
  have hu : PowerSeries.HasSubst u :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  have hθu : psTheta u = 4 * PowerSeries.X * (1 - 2 * PowerSeries.X) := by
    dsimp only [u]
    rw [psTheta_mul, psTheta_mul, psTheta_ofNat, psTheta_X, map_sub, psTheta_one, psTheta_X]
    ring
  have h := mul_psTheta_subst hu F
  rw [hθu] at h
  apply four_X_mul_cancel
  calc 4 * PowerSeries.X * ((1 - PowerSeries.X) * psTheta (PowerSeries.subst u F))
      = u * psTheta (PowerSeries.subst u F) := by dsimp only [u]; ring
    _ = 4 * PowerSeries.X * (1 - 2 * PowerSeries.X) * PowerSeries.subst u (psTheta F) := h
    _ = 4 * PowerSeries.X * ((1 - 2 * PowerSeries.X) * PowerSeries.subst u (psTheta F)) := by ring

/-- Formal order-3 hypergeometric ODE for $H = {}_3F_2(\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2};
1, 1; T)$: $8 \theta^3 H = T (2\theta + 1)^3 H$. -/
theorem hypergeometric3F2_half_ode :
    let H : PowerSeries ℚ := formalHypergeometric3F2 ![1 / 2, 1 / 2, 1 / 2] ![1, 1]
    8 * psTheta (psTheta (psTheta H)) =
      PowerSeries.X * evalPsTheta ((2 * X + 1) ^ 3) H := by
  intro H
  ext n
  cases n with
  | zero =>
    simp [coeff_psTheta]
  | succ m =>
    have h1 : PowerSeries.coeff (m + 1) (8 * psTheta (psTheta (psTheta H))) =
        8 * ((m : ℚ) + 1) ^ 3 *
          Hypergeometric.generalizedCoeff
            (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℚ) ![1, 1] 1 (m + 1) := by
      simp only [H, PowerSeries.coeff_ofNat_mul, coeff_psTheta, coeff_formalHypergeometric3F2,
        Nat.cast_add, Nat.cast_one]
      ring
    have h2 : PowerSeries.coeff (m + 1) (PowerSeries.X * evalPsTheta ((2 * X + 1) ^ 3) H) =
        (2 * (m : ℚ) + 1) ^ 3 *
          Hypergeometric.generalizedCoeff (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℚ) ![1, 1] 1 m := by
      simp only [H, PowerSeries.coeff_succ_X_mul, coeff_evalPsTheta, coeff_formalHypergeometric3F2,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
    rw [h1, h2]
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hfac : (((m + 1).factorial : ℕ) : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hpoch1 : ∀ x : ℚ, (ascPochhammer ℚ (m + 1)).eval x =
        (ascPochhammer ℚ m).eval x * (x + (m : ℚ)) := fun x ↦ ascPochhammer_succ_eval m x
    simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one, hfac, hpoch1]
    field_simp [hm1, hfac_ne]
    ring

/-- **Formal Clausen identity**:
in $\mathbb{Q}\llbracket X\rrbracket$,
${}_3F_2(\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}; 1, 1; 4 X (1 - X)) =
{}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; 1; X)^2$. -/
theorem clausen_formal_identity :
    PowerSeries.subst (4 * PowerSeries.X * (1 - PowerSeries.X))
        (formalHypergeometric3F2 (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℚ) (![1, 1] : Fin 2 → ℚ)) =
      (formalHypergeometric2F1 (1 / 2 : ℚ) (1 / 2 : ℚ) 1) ^ 2 := by
  let u : PowerSeries ℚ := 4 * PowerSeries.X * (1 - PowerSeries.X)
  let H : PowerSeries ℚ :=
    formalHypergeometric3F2 (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℚ) (![1, 1] : Fin 2 → ℚ)
  let G : PowerSeries ℚ := PowerSeries.subst u H
  let g : PowerSeries ℚ := (formalHypergeometric2F1 (1 / 2 : ℚ) (1 / 2 : ℚ) 1) ^ 2
  have hu : PowerSeries.HasSubst u :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  have hstep := one_sub_X_mul_psTheta_subst_clausen
  -- Express `(1 - 2X) * subst u (θ H)`, `(1 - 2X)^3 * subst u (θ² H)`, and
  -- `(1 - 2X)^5 * subst u (θ³ H)` in terms of `G`, `θ G`, `θ² G`, `θ³ G`.
  have hs1 : (1 - 2 * PowerSeries.X) * PowerSeries.subst u (psTheta H) =
      (1 - PowerSeries.X) * psTheta G := (hstep H).symm
  have hs2 : (1 - 2 * PowerSeries.X) ^ 3 * PowerSeries.subst u (psTheta (psTheta H)) =
      (1 - PowerSeries.X) ^ 2 * (1 - 2 * PowerSeries.X) * psTheta (psTheta G) +
        PowerSeries.X * (1 - PowerSeries.X) * psTheta G := by
    have hd2x : psTheta (1 - 2 * PowerSeries.X : PowerSeries ℚ) = -2 * PowerSeries.X := by
      ext n
      rcases n with _ | _ | k <;> simp [PowerSeries.coeff_X]
    have hd1x : psTheta (1 - PowerSeries.X : PowerSeries ℚ) = -PowerSeries.X := by
      ext n
      rcases n with _ | _ | k <;> simp
    have h1 := congrArg psTheta hs1
    rw [psTheta_mul, psTheta_mul, hd2x, hd1x] at h1
    have h2 := hstep (psTheta H)
    have hmul := congrArg ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * ·) h1
    have hsub2 := congrArg ((1 - 2 * PowerSeries.X) ^ 2 * ·) h2
    have hsub1 := congrArg (2 * PowerSeries.X * (1 - PowerSeries.X) * ·) hs1
    dsimp only [u] at hmul hsub2 hsub1 ⊢
    linear_combination hmul - hsub2 + hsub1
  have hs3 : (1 - 2 * PowerSeries.X) ^ 5 * PowerSeries.subst u (psTheta (psTheta (psTheta H))) =
      (1 - PowerSeries.X) ^ 3 * (1 - 2 * PowerSeries.X) ^ 2 * psTheta (psTheta (psTheta G)) +
        3 * PowerSeries.X * (1 - PowerSeries.X) ^ 2 * (1 - 2 * PowerSeries.X) *
          psTheta (psTheta G) +
        PowerSeries.X * (1 - PowerSeries.X) * (1 + 2 * PowerSeries.X - 2 * PowerSeries.X ^ 2) *
          psTheta G := by
    have hθx2 : psTheta (PowerSeries.X ^ 2 : PowerSeries ℚ) = 2 * PowerSeries.X ^ 2 := by
      ext n
      rcases n with _ | _ | _ | k <;> simp
    have hθx3 : psTheta (PowerSeries.X ^ 3 : PowerSeries ℚ) = 3 * PowerSeries.X ^ 3 := by
      ext n
      rcases n with _ | _ | _ | _ | k <;> simp
    have hd2x3 : psTheta ((1 - 2 * PowerSeries.X : PowerSeries ℚ) ^ 3) =
        -6 * PowerSeries.X * (1 - 2 * PowerSeries.X) ^ 2 := by
      have hexp : ((1 - 2 * PowerSeries.X : PowerSeries ℚ) ^ 3) =
          1 - 6 * PowerSeries.X + 12 * PowerSeries.X ^ 2 - 8 * PowerSeries.X ^ 3 := by ring
      have hc6 : (6 : PowerSeries ℚ) = PowerSeries.C 6 := rfl
      have hc12 : (12 : PowerSeries ℚ) = PowerSeries.C 12 := rfl
      have hc8 : (8 : PowerSeries ℚ) = PowerSeries.C 8 := rfl
      rw [hexp, hc6, hc12, hc8]
      simp only [map_add, map_sub, psTheta_one, psTheta_mul, psTheta_C, psTheta_X, hθx2, hθx3]
      rw [← hc6, ← hc12, ← hc8]
      ring
    have hd1x22x : psTheta ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2 * (1 - 2 * PowerSeries.X)) =
        -2 * PowerSeries.X * (1 - PowerSeries.X) * (2 - 3 * PowerSeries.X) := by
      have hexp : ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2 * (1 - 2 * PowerSeries.X)) =
          1 - 4 * PowerSeries.X + 5 * PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3 := by ring
      have hc4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := rfl
      have hc5 : (5 : PowerSeries ℚ) = PowerSeries.C 5 := rfl
      have hc2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
      rw [hexp, hc4, hc5, hc2]
      simp only [map_add, map_sub, psTheta_one, psTheta_mul, psTheta_C, psTheta_X, hθx2, hθx3]
      rw [← hc4, ← hc5, ← hc2]
      ring
    have hdx1x : psTheta (PowerSeries.X * (1 - PowerSeries.X) : PowerSeries ℚ) =
        PowerSeries.X * (1 - 2 * PowerSeries.X) := by
      have hexp : (PowerSeries.X * (1 - PowerSeries.X) : PowerSeries ℚ) =
          PowerSeries.X - PowerSeries.X ^ 2 := by ring
      rw [hexp]
      simp only [map_sub, psTheta_X, hθx2]
      ring
    have h1 := congrArg psTheta hs2
    simp only [psTheta_mul, map_add, hd2x3, hd1x22x, hdx1x] at h1
    have h2 := hstep (psTheta (psTheta H))
    have hmul := congrArg ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * ·) h1
    have hsub3 := congrArg ((1 - 2 * PowerSeries.X) ^ 4 * ·) h2
    have hsub2 := congrArg (6 * PowerSeries.X * (1 - PowerSeries.X) * ·) hs2
    dsimp only [u] at hmul hsub3 hsub2 ⊢
    linear_combination hmul - hsub3 + hsub2
  -- Substitute `T ↦ u` into `8 * θ³ H = T * (2θ + 1)³ H` and multiply by `(1 - 2X)^5`
  have hH_ode : 8 * psTheta (psTheta (psTheta H)) =
      PowerSeries.X * evalPsTheta ((2 * Polynomial.X + 1) ^ 3) H := by
    simpa [H] using hypergeometric3F2_half_ode
  have hpoly : (2 * Polynomial.X + 1 : ℚ[X]) ^ 3 =
      8 * Polynomial.X ^ 3 + 12 * Polynomial.X ^ 2 + 6 * Polynomial.X + 1 := by ring
  have hc8 : (8 : ℚ[X]) = Polynomial.C 8 := rfl
  have hc12 : (12 : ℚ[X]) = Polynomial.C 12 := rfl
  have hc6 : (6 : ℚ[X]) = Polynomial.C 6 := rfl
  rw [hpoly, hc8, hc12, hc6] at hH_ode
  simp only [evalPsTheta_add, evalPsTheta_C_mul, evalPsTheta_X_pow, evalPsTheta_X, evalPsTheta_one,
    Function.iterate_succ_apply', Function.iterate_zero_apply] at hH_ode
  have h8 : (8 : PowerSeries ℚ) = PowerSeries.C 8 := rfl
  have hG_sub := congrArg (PowerSeries.subst u) hH_ode
  rw [h8, PowerSeries.subst_mul (ha := hu), PowerSeries.subst_C,
    PowerSeries.subst_mul (ha := hu), PowerSeries.subst_X hu,
    PowerSeries.subst_add hu, PowerSeries.subst_add hu, PowerSeries.subst_add hu,
    PowerSeries.subst_mul (ha := hu), PowerSeries.subst_mul (ha := hu),
    PowerSeries.subst_mul (ha := hu),
    PowerSeries.subst_C, PowerSeries.subst_C, PowerSeries.subst_C] at hG_sub
  have hmul5 := congrArg ((1 - 2 * PowerSeries.X) ^ 5 * ·) hG_sub
  have hscaled : 4 * (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) ^ 4 *
      (2 * psTheta (psTheta (psTheta G)) -
        PowerSeries.X * (4 * psTheta (psTheta (psTheta G)) +
          6 * psTheta (psTheta G) + 4 * psTheta G + G) +
        PowerSeries.X ^ 2 * (2 * psTheta (psTheta (psTheta G)) +
          6 * psTheta (psTheta G) + 6 * psTheta G + 2 * G)) = 0 := by
    have hG_alg : 4 * (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) ^ 4 *
        (2 * psTheta (psTheta (psTheta G)) -
          PowerSeries.X * (4 * psTheta (psTheta (psTheta G)) +
            6 * psTheta (psTheta G) + 4 * psTheta G + G) +
          PowerSeries.X ^ 2 * (2 * psTheta (psTheta (psTheta G)) +
            6 * psTheta (psTheta G) + 6 * psTheta G + 2 * G)) =
        8 * ((1 - 2 * PowerSeries.X) ^ 5 * PowerSeries.subst u (psTheta (psTheta (psTheta H)))) -
          u * (8 *
              ((1 - 2 * PowerSeries.X) ^ 5 * PowerSeries.subst u (psTheta (psTheta (psTheta H)))) +
            12 * (1 - 2 * PowerSeries.X) ^ 2 *
              ((1 - 2 * PowerSeries.X) ^ 3 * PowerSeries.subst u (psTheta (psTheta H))) +
            6 * (1 - 2 * PowerSeries.X) ^ 4 *
              ((1 - 2 * PowerSeries.X) * PowerSeries.subst u (psTheta H)) +
            (1 - 2 * PowerSeries.X) ^ 5 * G) := by
      rw [hs1, hs2, hs3]
      dsimp only [u, G]
      ring
    have h8' : MvPowerSeries.C (8 : ℚ) = (8 : PowerSeries ℚ) := rfl
    have h12' : MvPowerSeries.C (12 : ℚ) = (12 : PowerSeries ℚ) := rfl
    have h6' : MvPowerSeries.C (6 : ℚ) = (6 : PowerSeries ℚ) := rfl
    rw [h8', h12', h6'] at hmul5
    have hmul5' : 8 *
          ((1 - 2 * PowerSeries.X) ^ 5 * PowerSeries.subst u (psTheta (psTheta (psTheta H)))) -
        u * (8 *
            ((1 - 2 * PowerSeries.X) ^ 5 * PowerSeries.subst u (psTheta (psTheta (psTheta H)))) +
          12 * (1 - 2 * PowerSeries.X) ^ 2 *
            ((1 - 2 * PowerSeries.X) ^ 3 * PowerSeries.subst u (psTheta (psTheta H))) +
          6 * (1 - 2 * PowerSeries.X) ^ 4 *
            ((1 - 2 * PowerSeries.X) * PowerSeries.subst u (psTheta H)) +
          (1 - 2 * PowerSeries.X) ^ 5 * G) = 0 := by
      dsimp only [G]
      linear_combination hmul5
    exact hG_alg.trans hmul5'
  have hcancel1 : ∀ Y : PowerSeries ℚ, (1 - 2 * PowerSeries.X) * Y = 0 → Y = 0 := by
    intro Y hY
    ext n
    induction n with
    | zero =>
      have h0 := congrArg (PowerSeries.coeff 0) hY
      rw [sub_mul, map_sub, one_mul, mul_assoc, PowerSeries.coeff_ofNat_mul,
        PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, map_zero] at h0
      exact h0
    | succ m ih =>
      have hm := congrArg (PowerSeries.coeff (m + 1)) hY
      rw [sub_mul, map_sub, one_mul, mul_assoc, PowerSeries.coeff_ofNat_mul,
        PowerSeries.coeff_succ_X_mul, ih, map_zero, mul_zero, sub_zero, map_zero] at hm
      exact hm
  have hcancel1m : ∀ Y : PowerSeries ℚ, (1 - PowerSeries.X) * Y = 0 → Y = 0 := by
    intro Y hY
    ext n
    induction n with
    | zero =>
      have h0 := congrArg (PowerSeries.coeff 0) hY
      rw [sub_mul, map_sub, one_mul, PowerSeries.coeff_zero_X_mul, sub_zero, map_zero] at h0
      exact h0
    | succ m ih =>
      have hm := congrArg (PowerSeries.coeff (m + 1)) hY
      rw [sub_mul, map_sub, one_mul, PowerSeries.coeff_succ_X_mul, ih, map_zero, sub_zero,
        map_zero] at hm
      exact hm
  have hG_ode : 2 * psTheta (psTheta (psTheta G)) -
      PowerSeries.X * (4 * psTheta (psTheta (psTheta G)) +
        6 * psTheta (psTheta G) + 4 * psTheta G + G) +
      PowerSeries.X ^ 2 * (2 * psTheta (psTheta (psTheta G)) +
        6 * psTheta (psTheta G) + 6 * psTheta G + 2 * G) = 0 := by
    set E := 2 * psTheta (psTheta (psTheta G)) -
      PowerSeries.X * (4 * psTheta (psTheta (psTheta G)) +
        6 * psTheta (psTheta G) + 4 * psTheta G + G) +
      PowerSeries.X ^ 2 * (2 * psTheta (psTheta (psTheta G)) +
        6 * psTheta (psTheta G) + 6 * psTheta G + 2 * G)
    have h4E : 4 * ((1 - PowerSeries.X) * ((1 - 2 * PowerSeries.X) * ((1 - 2 * PowerSeries.X) *
        ((1 - 2 * PowerSeries.X) * ((1 - 2 * PowerSeries.X) * E))))) = 0 := by
      linear_combination hscaled
    have h1E : (1 - PowerSeries.X) * ((1 - 2 * PowerSeries.X) * ((1 - 2 * PowerSeries.X) *
        ((1 - 2 * PowerSeries.X) * ((1 - 2 * PowerSeries.X) * E)))) = 0 := by
      ext m
      have hm := congrArg (PowerSeries.coeff m) h4E
      rw [PowerSeries.coeff_ofNat_mul, map_zero] at hm
      simp only [map_zero] at hm ⊢
      linarith
    exact hcancel1 _ (hcancel1 _ (hcancel1 _ (hcancel1 _ (hcancel1m _ h1E))))
  -- Compare `G` and `g = ₂F₁(1/2, 1/2; 1; X)^2`, which satisfy the exact same order-3 ODE
  have hG0 : PowerSeries.constantCoeff G = 1 := by
    dsimp only [G, H]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' hu,
      finsum_eq_single _ 0]
    · simp
    · intro d hd
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · exact absurd rfl hd
      · simp [u, zero_pow (Nat.ne_of_gt hdpos)]
  have hmain : ∀ n : ℕ, PowerSeries.coeff n G = PowerSeries.coeff n g := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
          constantCoeff_formalHypergeometric2F1, one_pow]
      · have hc := congrArg (PowerSeries.coeff 1) hG_ode
        have hX2 : PowerSeries.coeff 1
            (PowerSeries.X ^ 2 * (2 * psTheta (psTheta (psTheta G)) +
              6 * psTheta (psTheta G) + 6 * psTheta G + 2 * G)) = 0 := by
          rw [PowerSeries.coeff_X_pow_mul']
          simp
        simp only [map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul,
          hX2, coeff_psTheta, PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0,
          Nat.cast_one, Nat.cast_zero, map_zero] at hc
        have hG1 : PowerSeries.coeff 1 G = 1 / 2 := by linear_combination (1 / 2 : ℚ) * hc
        have hg1 : PowerSeries.coeff 1 g = 1 / 2 := by
          dsimp only [g]
          rw [sq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
          simp [ordinaryHypergeometricCoefficient]
          ring
        exact hG1.trans hg1.symm
      · rw [show k + 1 + 1 = k + 2 by omega]
        have hG_rec : 2 * ((k : ℚ) + 2) ^ 3 * PowerSeries.coeff (k + 2) G =
            ((2 * (k : ℚ) + 3) * (2 * (k : ℚ) ^ 2 + 6 * (k : ℚ) + 5)) *
              PowerSeries.coeff (k + 1) G -
            2 * ((k : ℚ) + 1) ^ 3 * PowerSeries.coeff k G := by
          have hc := congrArg (PowerSeries.coeff (k + 2)) hG_ode
          have h2le : 2 ≤ k + 2 := by omega
          simp only [map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_X_pow_mul', h2le, ↓reduceIte, coeff_psTheta,
            show k + 2 - 2 = k by omega, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_zero] at hc
          linear_combination hc
        have hg_rec : 2 * ((k : ℚ) + 2) ^ 3 * PowerSeries.coeff (k + 2) g =
            ((2 * (k : ℚ) + 3) * (2 * (k : ℚ) ^ 2 + 6 * (k : ℚ) + 5)) *
              PowerSeries.coeff (k + 1) g -
            2 * ((k : ℚ) + 1) ^ 3 * PowerSeries.coeff k g := by
          have hrec : 2 * ((k + 2 : ℕ) : ℚ) ^ 3 * PowerSeries.coeff (k + 2) g -
              (2 * ((k + 2 : ℕ) : ℚ) - 1) *
                (2 * ((k + 2 : ℕ) : ℚ) ^ 2 - 2 * ((k + 2 : ℕ) : ℚ) + 1) *
                PowerSeries.coeff (k + 2 - 1) g +
              2 * (((k + 2 : ℕ) : ℚ) - 1) ^ 3 * PowerSeries.coeff (k + 2 - 2) g = 0 :=
            pi_gauss_square_coeff_recurrence (k + 2) (by omega)
          simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
            Nat.cast_add, Nat.cast_ofNat] at hrec
          linear_combination hrec
        have ih1 : PowerSeries.coeff (k + 1) G = PowerSeries.coeff (k + 1) g :=
          ih (k + 1) (by omega)
        have ih0 : PowerSeries.coeff k G = PowerSeries.coeff k g := ih k (by omega)
        have hlead : 2 * ((k : ℚ) + 2) ^ 3 ≠ 0 := by positivity
        rw [ih1, ih0] at hG_rec
        exact mul_left_cancel₀ hlead (hG_rec.trans hg_rec.symm)
  ext n
  exact hmain n

end ClausenPullback

/-! ### 2. First $\pi$-Kernel and Sequence `A036917` -/

section FirstKernelA036917

/-- **Theorem 4.1(a), generating-function convolution**:
$F(16 x)^2 = \sum_{n \ge 0} A_n x^n$, where $F(z) = {}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; 1; z)$ and
$A_n = \mathrm{a036917}(n) = \sum_{k=0}^n \binom{2k}{k}^2 \binom{2n - 2k}{n - k}^2$. -/
theorem a036917_eq_coeff_gauss_sq :
    PowerSeries.subst (16 * PowerSeries.X)
        ((formalHypergeometric2F1 (1 / 2 : ℚ) (1 / 2 : ℚ) 1) ^ 2) =
      PowerSeries.mk fun n ↦ (a036917 n : ℚ) := by
  ext n
  have h16_eq : (16 * PowerSeries.X : PowerSeries ℚ) = PowerSeries.C 16 * PowerSeries.X := rfl
  have h16 : PowerSeries.HasSubst (16 * PowerSeries.X : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.coeff_subst' h16, PowerSeries.coeff_mk, finsum_eq_single _ n]
  · rw [h16_eq, mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self,
      smul_eq_mul, mul_one, mul_comm _ ((16 : ℚ) ^ n)]
    exact pi_gauss_square_scaled_eq_a036917 n
  · intro d hd
    rw [h16_eq, mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      smul_eq_mul, ite_eq_right (Ne.symm hd), mul_zero, mul_zero]

/-- **Theorem 4.1(a), standard recurrence**:
for all $n \ge 1$,
$n^3 A_n = 8(2n - 1)(2n^2 - 2n + 1) A_{n - 1} - 256(n - 1)^3 A_{n - 2}$. -/
theorem a036917_recurrence (n : ℕ) (hn : 1 ≤ n) :
    (n : ℚ) ^ 3 * (a036917 n : ℚ) =
      8 * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) ^ 2 - 2 * (n : ℚ) + 1) * (a036917 (n - 1) : ℚ) -
        256 * ((n : ℚ) - 1) ^ 3 * (a036917 (n - 2) : ℚ) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp [a036917_one, a036917_zero]; ring
  · have hg := pi_gauss_square_coeff_recurrence n hn2
    have h0 := pi_gauss_square_scaled_eq_a036917 n
    have h1 := pi_gauss_square_scaled_eq_a036917 (n - 1)
    have h2 := pi_gauss_square_scaled_eq_a036917 (n - 2)
    have hpow1 : (16 : ℚ) ^ n = 16 * (16 : ℚ) ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hpow2 : (16 : ℚ) ^ n = 256 * (16 : ℚ) ^ (n - 2) := by
      have : n = (n - 2) + 2 := by omega
      rw [this, pow_add, mul_comm]; norm_num
    have hmul := congrArg ((16 : ℚ) ^ n * ·) hg
    simp only [mul_zero] at hmul
    rw [← h0]
    have hterm1 : (16 : ℚ) ^ n *
        PowerSeries.coeff (n - 1) ((formalHypergeometric2F1 (1 / 2) (1 / 2) 1) ^ 2) =
        16 * (a036917 (n - 1) : ℚ) := by rw [hpow1, mul_assoc, h1]
    have hterm2 : (16 : ℚ) ^ n *
        PowerSeries.coeff (n - 2) ((formalHypergeometric2F1 (1 / 2) (1 / 2) 1) ^ 2) =
        256 * (a036917 (n - 2) : ℚ) := by rw [hpow2, mul_assoc, h2]
    linear_combination (1 / 2 : ℚ) * hmul +
      ((2 * (n : ℚ) - 1) * (2 * (n : ℚ) ^ 2 - 2 * (n : ℚ) + 1) / 2) * hterm1 -
      ((n : ℚ) - 1) ^ 3 * hterm2

/-- **Theorem 4.1(b), Clausen pullback representation**:
$\sum_{n \ge 0} A_n x^n = {}_3F_2(\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}; 1, 1; 64 x (1 - 16 x))$
in $\mathbb{Q}\llbracket X\rrbracket$. -/
theorem a036917_clausen_pullback :
    PowerSeries.mk (fun n ↦ (a036917 n : ℚ)) =
      PowerSeries.subst (64 * PowerSeries.X * (1 - 16 * PowerSeries.X) : PowerSeries ℚ)
        (formalHypergeometric3F2 (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℚ) (![1, 1] : Fin 2 → ℚ)) := by
  have h16_subst : PowerSeries.HasSubst (16 * PowerSeries.X : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hu : PowerSeries.HasSubst (4 * PowerSeries.X * (1 - PowerSeries.X) : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have h4 : (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) := rfl
  have h1 : (1 : PowerSeries ℚ) = PowerSeries.C (1 : ℚ) := rfl
  rw [← a036917_eq_coeff_gauss_sq, ← clausen_formal_identity,
    PowerSeries.subst_comp_subst_apply hu h16_subst]
  refine congrArg (fun v : PowerSeries ℚ ↦ PowerSeries.subst v
    (formalHypergeometric3F2 (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℚ) (![1, 1] : Fin 2 → ℚ))) ?_
  have h4' : MvPowerSeries.C (4 : ℚ) = (4 : PowerSeries ℚ) := rfl
  have h1' : MvPowerSeries.C (1 : ℚ) = (1 : PowerSeries ℚ) := rfl
  rw [h4, h1, PowerSeries.subst_mul, PowerSeries.subst_mul,
    PowerSeries.subst_C, PowerSeries.subst_X h16_subst,
    PowerSeries.subst_sub h16_subst, PowerSeries.subst_C,
    PowerSeries.subst_X h16_subst, h4', h1', ← h1]
  · ring
  · exact h16_subst
  · exact h16_subst

private theorem firstPiKernelOp_eq :
    firstPiKernelOp = order2OreOp ((X + 1) ^ 4) (-X * (2 * X + 3) * (2 * X ^ 2 + 6 * X + 5))
      (4 * X * (X + 1) * (X + 2) ^ 2) := rfl

/-- **Theorem 4.1(c), kernel identification**:
for $c_n = \frac{n A_n}{32^n}$, $(c_n)$ is annihilated by $L_2^{(1)}$ (`firstPiKernelOp`) and
satisfies $(n + 1)^4 c_n - n(2n + 3)(2n^2 + 6n + 5) c_{n + 1} + 4n(n + 1)(n + 2)^2 c_{n + 2} = 0$
for all $n \in \mathbb{N}$. -/
theorem first_pi_kernel_eq_a036917_rescaled :
    let c : ℕ → ℚ := fun n ↦ (n : ℚ) * (a036917 n : ℚ) / (32 : ℚ) ^ n
    ratShiftAction firstPiKernelOp c = 0 ∧
      ∀ n : ℕ, ((n : ℚ) + 1) ^ 4 * c n -
        (n : ℚ) * (2 * (n : ℚ) + 3) * (2 * (n : ℚ) ^ 2 + 6 * (n : ℚ) + 5) * c (n + 1) +
        4 * (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 * c (n + 2) = 0 := by
  intro c
  have hker : ratShiftAction firstPiKernelOp c = 0 :=
    first_pi_formula_from_ambient_gauss_cmf.1
  refine ⟨hker, fun n ↦ ?_⟩
  have h0 := congrFun hker n
  simp only [firstPiKernelOp_eq, order2OreOp_def, ratShiftAction_add, Pi.add_apply, Pi.zero_apply,
    ratShiftAction_mul, ratShiftAction_C, ratShiftAction_S, ratShiftAction_S_pow,
    map_add, map_mul, map_pow, map_neg, map_ofNat, map_one, Polynomial.aeval_X] at h0
  linear_combination h0

end FirstKernelA036917

/-! ### 3. Second $\pi$-Kernel and Domb Numbers `A002895` -/

section SecondKernelDomb

/-- The Domb numbers $D_n = \sum_{k=0}^n \binom{n}{k}^2 \binom{2k}{k} \binom{2n - 2k}{n - k}$
(OEIS `A002895`). -/
def dombNumber (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), (Nat.choose n k) ^ 2 * Nat.centralBinom k * Nat.centralBinom (n - k)

/-- Definitional expansion of `dombNumber`. -/
theorem dombNumber_def (n : ℕ) :
    dombNumber n =
      ∑ k ∈ range (n + 1), (Nat.choose n k) ^ 2 * Nat.centralBinom k * Nat.centralBinom (n - k) :=
  rfl

private theorem secondPiKernelOp_eq :
    secondPiKernelOp = order2OreOp ((X + 1) ^ 3 * (3 * X + 4) * (3 * X + 7))
      ((2 * X + 3) * (3 * X + 1) * (3 * X + 7) * (5 * X ^ 2 + 15 * X + 12))
      (16 * (X + 2) ^ 3 * (3 * X + 1) * (3 * X + 4)) := rfl

/-- **Theorem 4.2**:
for any sequence $(c_n)$ over a $\mathbb{Q}$-algebra field $K$ of characteristic zero, the
rescaling $u_n = \frac{(-32)^n}{3n + 1} c_n$ transforms the second printed $\pi$-kernel
annihilation $L_2^{(2)}(c) = 0$ into the Domb recurrence
$(n + 1)^3 u_{n + 1} = 2(2n + 1)(5n^2 + 5n + 2) u_n - 64 n^3 u_{n - 1}$ for all $n \ge 1$. -/
theorem second_pi_kernel_eq_domb_rescaled {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (c : ℕ → K) :
    let u : ℕ → K := fun n ↦ ((-32 : K) ^ n / (3 * (n : K) + 1)) * c n
    ratShiftAction secondPiKernelOp c = 0 ↔
      ∀ n : ℕ, 1 ≤ n →
        ((n : K) + 1) ^ 3 * u (n + 1) =
          2 * (2 * (n : K) + 1) * (5 * (n : K) ^ 2 + 5 * (n : K) + 2) * u n -
            64 * (n : K) ^ 3 * u (n - 1) := by
  intro u
  have hstep : ∀ m : ℕ,
      ratShiftAction secondPiKernelOp c m = 0 ↔
        ((m : K) + 2) ^ 3 * u (m + 2) =
          2 * (2 * (m : K) + 3) * (5 * (m : K) ^ 2 + 15 * (m : K) + 12) * u (m + 1) -
            64 * ((m : K) + 1) ^ 3 * u m := by
    intro m
    have hd1 : (3 * (m : K) + 1) ≠ 0 := by exact_mod_cast (by omega : 3 * m + 1 ≠ 0)
    have hd2 : (3 * (m : K) + 4) ≠ 0 := by exact_mod_cast (by omega : 3 * m + 4 ≠ 0)
    have hd3 : (3 * (m : K) + 7) ≠ 0 := by exact_mod_cast (by omega : 3 * m + 7 ≠ 0)
    have hp_ne : (-32 : K) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hc0 : c m = ((3 * (m : K) + 1) / (-32 : K) ^ m) * u m := by
      dsimp only [u]; field_simp [hd1, hp_ne]
    have hu1 : u (m + 1) = ((-32 : K) ^ m * (-32) / (3 * (m : K) + 4)) * c (m + 1) := by
      dsimp only [u]
      rw [pow_succ', Nat.cast_add, Nat.cast_one]
      congr 1; ring
    have hc1 : c (m + 1) = ((3 * (m : K) + 4) / ((-32 : K) ^ m * (-32))) * u (m + 1) := by
      rw [hu1]; field_simp [hd2, hp_ne]
    have hu2 : u (m + 2) = ((-32 : K) ^ m * 1024 / (3 * (m : K) + 7)) * c (m + 2) := by
      have hp2 : (-32 : K) ^ (m + 2) = (-32 : K) ^ m * 1024 := by rw [pow_add]; norm_num
      dsimp only [u]
      rw [hp2, Nat.cast_add, Nat.cast_ofNat]
      congr 1; ring
    have hc2 : c (m + 2) = ((3 * (m : K) + 7) / ((-32 : K) ^ m * 1024)) * u (m + 2) := by
      rw [hu2]; field_simp [hd3, hp_ne]
    simp only [secondPiKernelOp_eq, order2OreOp_def, ratShiftAction_add, Pi.add_apply,
      ratShiftAction_mul, ratShiftAction_C, ratShiftAction_S, ratShiftAction_S_pow,
      map_add, map_mul, map_pow, map_ofNat, map_one, Polynomial.aeval_X]
    rw [hc0, hc1, hc2]
    have h_alg :
        (((m : K) + 1) ^ 3 * (3 * (m : K) + 4) * (3 * (m : K) + 7)) *
            (((3 * (m : K) + 1) / (-32 : K) ^ m) * u m) +
          ((2 * (m : K) + 3) * (3 * (m : K) + 1) * (3 * (m : K) + 7) *
            (5 * (m : K) ^ 2 + 15 * (m : K) + 12)) *
            (((3 * (m : K) + 4) / ((-32 : K) ^ m * (-32))) * u (m + 1)) +
          (16 * ((m : K) + 2) ^ 3 * (3 * (m : K) + 1) * (3 * (m : K) + 4)) *
            (((3 * (m : K) + 7) / ((-32 : K) ^ m * 1024)) * u (m + 2)) =
        ((3 * (m : K) + 1) * (3 * (m : K) + 4) * (3 * (m : K) + 7) / (64 * (-32 : K) ^ m)) *
          (((m : K) + 2) ^ 3 * u (m + 2) -
            (2 * (2 * (m : K) + 3) * (5 * (m : K) ^ 2 + 15 * (m : K) + 12) * u (m + 1) -
              64 * ((m : K) + 1) ^ 3 * u m)) := by
      field_simp [hp_ne]; ring
    have hfac_ne : (3 * (m : K) + 1) * (3 * (m : K) + 4) * (3 * (m : K) + 7) /
        (64 * (-32 : K) ^ m) ≠ 0 := by
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2) hd3) (mul_ne_zero (by norm_num) hp_ne)
    rw [h_alg]
    constructor
    · intro h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hfac_ne)
    · intro hrec
      rw [hrec, sub_self, mul_zero]
  constructor
  · intro hker n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 1 m, Nat.add_sub_cancel]
    have hm := (hstep m).mp (congrFun hker m)
    push_cast at hm ⊢
    linear_combination hm
  · intro hdomb
    ext m
    rw [Pi.zero_apply, hstep m]
    have hm := hdomb (m + 1) (by omega)
    rw [Nat.add_sub_cancel] at hm
    push_cast at hm ⊢
    linear_combination hm

end SecondKernelDomb

/-! ### 4. Catalan Kernel from the Gauss-Square Family -/

section CatalanKernel

private theorem chaundyVidunasPoly_eq {R : Type*} [CommRing R] (a b c : R) :
    chaundyVidunasPoly a b c =
      C 4 * X ^ 3 + C (6 * (a + b + c - 1)) * X ^ 2 +
        C (2 * (4 * a * b + 4 * a * c + 4 * b * c - 3 * a - 3 * b - c + 1)) * X +
        C (4 * a * b * (2 * c - 1)) := rfl

/-- **Theorem 4.3, Gauss-square recurrence at $(\tfrac{1}{2}, 1, \tfrac{3}{2})$**:
for $g_n = [X^n]\,{}_2F_1(\tfrac{1}{2}, 1; \tfrac{3}{2}; X)^2$,
$n(n + 1)(2n + 1) g_n - 4 n^3 g_{n - 1} + n(n - 1)(2n - 1) g_{n - 2} = 0$ for all $n \ge 2$. -/
theorem catalan_gauss_square_recurrence {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n) :
    let g : ℕ → K := fun m ↦
      PowerSeries.coeff m ((formalHypergeometric2F1 (1 / 2 : K) 1 (3 / 2 : K)) ^ 2)
    (n : K) * ((n : K) + 1) * (2 * (n : K) + 1) * g n -
      4 * (n : K) ^ 3 * g (n - 1) +
      (n : K) * ((n : K) - 1) * (2 * (n : K) - 1) * g (n - 2) = 0 := by
  intro g
  have hc : ∀ m : ℕ, (3 / 2 : K) + (m : K) ≠ 0 := by
    intro m
    have h2m : (2 * (m : K) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 3 ≠ 0)
    intro h0
    apply h2m
    linear_combination 2 * h0
  have hrec := gauss_square_coeff_recurrence (1 / 2 : K) 1 (3 / 2 : K) hc n hn
  simp only [chaundyVidunasPoly_eq, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at hrec
  change 2 * (n : K) * ((n : K) + 3 / 2 - 1) * ((n : K) + 2 * (3 / 2) - 2) * g n -
    (4 * ((n : K) - 1) ^ 3 + 6 * (1 / 2 + 1 + 3 / 2 - 1) * ((n : K) - 1) ^ 2 +
      2 * (4 * (1 / 2) * 1 + 4 * (1 / 2) * (3 / 2) + 4 * 1 * (3 / 2) -
        3 * (1 / 2) - 3 * 1 - 3 / 2 + 1) * ((n : K) - 1) +
      4 * (1 / 2) * 1 * (2 * (3 / 2) - 1)) * g (n - 1) +
    2 * ((n : K) + 1 / 2 + 1 - 2) * ((n : K) + 2 * (1 / 2) - 2) *
      ((n : K) + 2 * 1 - 2) * g (n - 2) = 0 at hrec
  change (n : K) * ((n : K) + 1) * (2 * (n : K) + 1) * g n -
    4 * (n : K) ^ 3 * g (n - 1) +
    (n : K) * ((n : K) - 1) * (2 * (n : K) - 1) * g (n - 2) = 0
  linear_combination hrec

/-- Helper: the hypergeometric twist $t_n = \frac{(n + 1)!}{(2n + 1)!!}$ satisfies
$(2n + 3) t_{n + 1} = (n + 2) t_n$. -/
private theorem catalanTwist_step {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    let t : ℕ → K := fun m ↦ ((m + 1).factorial : K) / ((2 * m + 1).doubleFactorial : K)
    (2 * (n : K) + 3) * t (n + 1) = ((n : K) + 2) * t n := by
  intro t
  have h1 : ((n + 2).factorial : K) = ((n : K) + 2) * ((n + 1).factorial : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    set x := ((n + 1).factorial : K)
    push_cast
    ring
  have h2 : ((2 * (n + 1) + 1).doubleFactorial : K) =
      (2 * (n : K) + 3) * ((2 * n + 1).doubleFactorial : K) := by
    have heq : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    rw [heq, Nat.doubleFactorial_add_two, Nat.cast_mul]
    set x := ((2 * n + 1).doubleFactorial : K)
    push_cast
    ring
  have hd_ne : ((2 * n + 1).doubleFactorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.doubleFactorial_pos _))
  have h23_ne : (2 * (n : K) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 3 ≠ 0)
  dsimp only [t]
  rw [h1, h2]
  field_simp [hd_ne, h23_ne]

/-- **Theorem 4.3, forward direction**:
for any constant $\kappa : K$, the twisted sequence
$c_n = \kappa \frac{(n + 1)!}{(2n + 1)!!} g_n$ with
$g_n = [X^n]\,{}_2F_1(\tfrac{1}{2}, 1; \tfrac{3}{2}; X)^2$ is annihilated by the Catalan kernel
operator $L_2^{(G)}$ (`catalanKernelOp`). -/
theorem catalan_twist_satisfies_kernel_rec {K : Type*} [Field K] [CharZero K] (κ : K) :
    let g : ℕ → K := fun m ↦
      PowerSeries.coeff m ((formalHypergeometric2F1 (1 / 2 : K) 1 (3 / 2 : K)) ^ 2)
    let c : ℕ → K := fun m ↦
      κ * (((m + 1).factorial : K) / ((2 * m + 1).doubleFactorial : K)) * g m
    ratShiftAction catalanKernelOp c = 0 := by
  intro g c
  let t : ℕ → K := fun m ↦ ((m + 1).factorial : K) / ((2 * m + 1).doubleFactorial : K)
  ext n
  rw [Pi.zero_apply, catalan_kernel_recurrence_iff]
  have hg := catalan_gauss_square_recurrence (K := K) (n + 2) (by omega)
  change ((n + 2 : ℕ) : K) * (((n + 2 : ℕ) : K) + 1) * (2 * ((n + 2 : ℕ) : K) + 1) * g (n + 2) -
    4 * ((n + 2 : ℕ) : K) ^ 3 * g (n + 2 - 1) +
    ((n + 2 : ℕ) : K) * (((n + 2 : ℕ) : K) - 1) * (2 * ((n + 2 : ℕ) : K) - 1) *
      g (n + 2 - 2) = 0 at hg
  simp only [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
    Nat.cast_add, Nat.cast_ofNat] at hg
  set tn := t n
  set tn1 := t (n + 1)
  set tn2 := t (n + 2)
  have ht1 : (2 * (n : K) + 3) * tn1 = ((n : K) + 2) * tn := catalanTwist_step (K := K) n
  have ht2 : (2 * (n : K) + 5) * tn2 = ((n : K) + 3) * tn1 := by
    have h : (2 * ((n + 1 : ℕ) : K) + 3) * tn2 = (((n + 1 : ℕ) : K) + 2) * tn1 :=
      catalanTwist_step (K := K) (n + 1)
    push_cast at h
    linear_combination h
  change (2 * (n : K) + 5) ^ 2 * (κ * tn2 * g (n + 2)) -
    4 * ((n : K) + 2) ^ 2 * (κ * tn1 * g (n + 1)) +
    ((n : K) + 1) * ((n : K) + 2) * (κ * tn * g n) = 0
  have hn2 : ((n : K) + 2) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  apply mul_left_cancel₀ hn2
  rw [mul_zero]
  linear_combination κ * tn1 * hg -
    κ * ((n : K) + 1) * ((n : K) + 2) * g n * ht1 +
    κ * ((n : K) + 2) * (2 * (n : K) + 5) * g (n + 2) * ht2

/-- **Theorem 4.3, uniqueness and normalization**:
if $(c_n)$ is annihilated by $L_2^{(G)}$ (`catalanKernelOp`) and matches the initial ratio
$9 c_1 = 4 c_0$ (in particular, when $c_0 = \tfrac{1}{2}$ and $c_1 = \tfrac{2}{9}$), then
$c_n = c_0 \frac{(n + 1)!}{(2n + 1)!!} g_n$ for all $n \in \mathbb{N}$. -/
theorem catalan_kernel_eq_gauss_square_twist {K : Type*} [Field K] [CharZero K]
    (c : ℕ → K) (hker : ratShiftAction catalanKernelOp c = 0) (hinit : 9 * c 1 = 4 * c 0) :
    let g : ℕ → K := fun m ↦
      PowerSeries.coeff m ((formalHypergeometric2F1 (1 / 2 : K) 1 (3 / 2 : K)) ^ 2)
    ∀ n : ℕ, c n = c 0 * (((n + 1).factorial : K) / ((2 * n + 1).doubleFactorial : K)) * g n := by
  intro g
  let d : ℕ → K := fun m ↦
    c 0 * (((m + 1).factorial : K) / ((2 * m + 1).doubleFactorial : K)) * g m
  have hd_ker : ratShiftAction catalanKernelOp d = 0 := catalan_twist_satisfies_kernel_rec (c 0)
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      constantCoeff_formalHypergeometric2F1, one_pow]
  have hg1 : g 1 = 2 / 3 := by
    dsimp only [g]
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
    simp [ordinaryHypergeometricCoefficient]
    ring
  intro n
  change c n = d n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [d, hg0]
    · have hd1 : d 1 = (4 / 9 : K) * c 0 := by
        dsimp only [d]; rw [hg1]; norm_num [Nat.factorial, Nat.doubleFactorial]; ring
      rw [hd1]; linear_combination (1 / 9 : K) * hinit
    · have hc_rec := (catalan_kernel_recurrence_iff c m).mp (congrFun hker m)
      have hd_rec := (catalan_kernel_recurrence_iff d m).mp (congrFun hd_ker m)
      have ihm : c m = d m := ih m (by omega)
      have ihm1 : c (m + 1) = d (m + 1) := ih (m + 1) (by omega)
      have hlead : (2 * (m : K) + 5) ^ 2 ≠ 0 := by
        have h1 : (2 * (m : K) + 5) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 5 ≠ 0)
        exact pow_ne_zero 2 h1
      rw [ihm, ihm1] at hc_rec
      exact mul_left_cancel₀ hlead (by linear_combination hc_rec - hd_rec)

/-- **Theorem 4.3, printed normalization**:
with $c_0 = \tfrac{1}{2}$ and $c_1 = \tfrac{2}{9}$,
$c_n = \frac{(n + 1)!}{2 (2n + 1)!!} g_n$ for all $n \in \mathbb{N}$. -/
theorem catalan_kernel_normalized {K : Type*} [Field K] [CharZero K]
    (c : ℕ → K) (hker : ratShiftAction catalanKernelOp c = 0)
    (hc0 : c 0 = 1 / 2) (hc1 : c 1 = 2 / 9) :
    let g : ℕ → K := fun m ↦
      PowerSeries.coeff m ((formalHypergeometric2F1 (1 / 2 : K) 1 (3 / 2 : K)) ^ 2)
    ∀ n : ℕ, c n = (((n + 1).factorial : K) / (2 * ((2 * n + 1).doubleFactorial : K))) * g n := by
  intro g n
  have h := catalan_kernel_eq_gauss_square_twist c hker (by rw [hc0, hc1]; ring) n
  dsimp only [g] at h ⊢
  rw [h, hc0]
  ring

end CatalanKernel

end
end Papers.arxiv_2604_09723
