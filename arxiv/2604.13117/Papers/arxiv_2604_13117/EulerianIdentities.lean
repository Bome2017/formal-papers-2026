module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Structure and
   Zero Asymptotics of Differential Operators Associated with Ξ_n and Λ_n", arXiv:2604.13117
   (v1), https://arxiv.org/abs/2604.13117v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13117.Operators
public import Papers.arxiv_2604_13117.IteratedSequences
public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Eulerian Polynomials, Punctured-Disk Nonvanishing, and Exact Square-Coordinate Identities

This module formalizes the Type A and Type B Eulerian polynomial identities, exponential
generating functions, strict root-negativity, punctured-disk nonvanishing on
$D^* = \{w \in \mathbb{C} : |w| < 1\} \setminus (-1, 0]$, and exact closed identities for
$\widetilde{\Xi}_n(s^2)$, $\widetilde{\Lambda}_n(s^2)$, $R_n^\Xi(s^2)$, and $R_n^\Lambda(s^2)$
from Section 9 (`article4.tex`, lines 1738–1865) of Luc Ramsès Talla Waffo's preprint
*Structure and Zero Asymptotics of Differential Operators Associated with $\Xi_n$ and $\Lambda_n$*
(`arXiv:2604.13117v1`).

## Main declarations

* **Type A & Type B Eulerian polynomials & EGFs (`article4.tex`, lines 1738–1850)**:
  - `eulerianAPoly`, `eulerianAPoly_zero`, `eulerianAPoly_one`, `eulerianAPoly_succ`,
    `map_eulerianAPoly`, `monic_eulerianAPoly`, `natDegree_eulerianAPoly`.
  - `eulerianBPoly`, `eulerianBPoly_zero`, `eulerianBPoly_succ`, `map_eulerianBPoly`,
    `monic_eulerianBPoly`, `natDegree_eulerianBPoly`.
  - `iteratedDeriv_eulerianAPoly_egf`, `iteratedDeriv_eulerianBPoly_egf`,
    `hasSum_eulerianAPoly_egf`, `hasSum_eulerianBPoly_egf`.
* **Root negativity & nonvanishing on $D^*$ (`article4.tex`, lines 1850–1860)**:
  - `splits_eulerianAPoly`, `roots_eulerianAPoly_neg`, `splits_eulerianBPoly`,
    `roots_eulerianBPoly_neg`.
  - `eulerianAPoly_ne_zero_of_not_neg`, `eulerianBPoly_ne_zero_of_not_neg`,
    `eulerianAPoly_ne_zero_of_norm_lt_one`, `eulerianBPoly_ne_zero_of_norm_lt_one`.
* **Exact square-coordinate identities (`article4.tex`, lines 1760–1815)**:
  - `uMobius`, `uMobius_def`, `eval_sq_xiTilde`, `eval_sq_lambdaTilde`,
    `ratioXi_eq_eulerianB`, `ratioLambda_eq_eulerianA`.

## Source correspondence

* Section 9 (`article4.tex`, lines 1738–1865): `eulerianAPoly`, `eulerianBPoly`,
  `hasSum_eulerianAPoly_egf`, `hasSum_eulerianBPoly_egf`, `roots_eulerianAPoly_neg`,
  `roots_eulerianBPoly_neg`, `eulerianAPoly_ne_zero_of_norm_lt_one`,
  `eulerianBPoly_ne_zero_of_norm_lt_one`, `eval_sq_xiTilde`, `eval_sq_lambdaTilde`,
  `ratioXi_eq_eulerianB`, `ratioLambda_eq_eulerianA`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Polynomial Set
open scoped Topology

namespace Papers.arxiv_2604_13117

private lemma two_pow_sub_one_pos (k : ℕ) (hk : 1 ≤ k) : (0 : ℝ) < 2 ^ k - 1 :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))

/-! ### Section 9: Type A and Type B Eulerian polynomials and generating functions -/

section EulerianPolynomials

/-- Type A Eulerian polynomial $A_m(X)$ (`A_0 = 1`, and $A_m = p_m$ for $m \ge 1$). -/
noncomputable def eulerianAPoly (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 1 | m + 1 => Polynomial.hirzebruchEulerianPoly R (m + 1)
@[simp, grind =] theorem eulerianAPoly_zero (R : Type*) [CommRing R] : eulerianAPoly R 0 = 1 := rfl
theorem eulerianAPoly_of_pos (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    eulerianAPoly R m = Polynomial.hirzebruchEulerianPoly R m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; rfl
@[simp, grind =] theorem eulerianAPoly_one (R : Type*) [CommRing R] : eulerianAPoly R 1 = 1 := by
  rw [eulerianAPoly_of_pos R le_rfl, Polynomial.hirzebruchEulerianPoly_one]
theorem eulerianAPoly_succ (R : Type*) [CommRing R] (m : ℕ) : eulerianAPoly R (m + 1) =
      (1 + C (m : R) * X) * eulerianAPoly R m + X * (1 - X) * derivative (eulerianAPoly R m) := by
  cases m with
  | zero => simp
  | succ k =>
    rw [eulerianAPoly_of_pos R (by omega), eulerianAPoly_of_pos R (by omega)]
    exact Polynomial.hirzebruchEulerianPoly_succ R (Nat.succ_pos k)
theorem map_eulerianAPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    (eulerianAPoly R m).map f = eulerianAPoly S m := by
  cases m with
  | zero => simp
  | succ k =>
    rw [eulerianAPoly_of_pos R (Nat.succ_pos k), eulerianAPoly_of_pos S (Nat.succ_pos k)]
    exact Polynomial.map_hirzebruchEulerianPoly f (k + 1)
theorem monic_eulerianAPoly (R : Type*) [CommRing R] (m : ℕ) : (eulerianAPoly R m).Monic := by
  cases m with
  | zero => simp
  | succ k =>
    rw [eulerianAPoly_of_pos R (Nat.succ_pos k)]
    exact Polynomial.monic_hirzebruchEulerianPoly R (Nat.succ_pos k)
theorem natDegree_eulerianAPoly (R : Type*) [CommRing R] [Nontrivial R] (m : ℕ) :
    (eulerianAPoly R m).natDegree = m - 1 := by
  cases m with
  | zero => simp
  | succ k =>
    rw [eulerianAPoly_of_pos R (Nat.succ_pos k)]
    exact Polynomial.natDegree_hirzebruchEulerianPoly R (Nat.succ_pos k)

/-- Type B Eulerian polynomial $B_m(X)$ defined recursively by $B_0(X) = 1$ and
$B_{m+1}(X) = (1 + (2m + 1) X) B_m(X) + 2 X (1 - X) B_m'(X)$. -/
noncomputable def eulerianBPoly (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 1
  | m + 1 =>
      (1 + C ((2 * m + 1 : ℕ) : R) * X) * eulerianBPoly R m +
      2 • X * (1 - X) * derivative (eulerianBPoly R m)
@[simp, grind =] theorem eulerianBPoly_zero (R : Type*) [CommRing R] : eulerianBPoly R 0 = 1 := rfl
@[simp, grind =] theorem eulerianBPoly_succ (R : Type*) [CommRing R] (m : ℕ) :
    eulerianBPoly R (m + 1) = (1 + C ((2 * m + 1 : ℕ) : R) * X) * eulerianBPoly R m +
        2 • X * (1 - X) * derivative (eulerianBPoly R m) := rfl
theorem map_eulerianBPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    (eulerianBPoly R m).map f = eulerianBPoly S m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2R : (2 • X : R[X]) = C 2 * X := by ext; simp
    have h2S : (2 • X : S[X]) = C 2 * X := by ext; simp
    have hnat : ∀ k : ℕ, Polynomial.map f (k : R[X]) = (k : S[X]) := fun k ↦ by
      induction k with | zero => simp | succ k ihk => simp [ihk]
    have htwo : Polynomial.map f (2 : R[X]) = (2 : S[X]) := by simp
    rw [eulerianBPoly_succ, eulerianBPoly_succ, h2R, h2S]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, map_natCast, map_ofNat, ← derivative_map, ih, hnat, htwo]
private lemma monic_and_natDegree_eulerianBPoly (R : Type*) [CommRing R] [Nontrivial R] (m : ℕ) :
    (eulerianBPoly R m).Monic ∧ (eulerianBPoly R m).natDegree = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hm_monic, hm_deg⟩ := ih
    have h2 : (2 • X : R[X]) = C 2 * X := by ext; simp
    have hm_m : (eulerianBPoly R m).coeff m = 1 := by
      simpa [hm_deg] using hm_monic.coeff_natDegree
    have hdeg_le : (eulerianBPoly R (m + 1)).natDegree ≤ m + 1 := by
      rw [eulerianBPoly_succ]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · have h1 : (1 + C ((2 * m + 1 : ℕ) : R) * X).natDegree ≤ 1 :=
          (natDegree_add_le (1 : R[X]) _).trans
            (max_le (by simp) ((natDegree_C_mul_le _ X).trans natDegree_X_le))
        exact (natDegree_mul_le (p := 1 + C ((2 * m + 1 : ℕ) : R) * X)
          (q := eulerianBPoly R m)).trans (by linarith [h1, hm_deg])
      · have h2d : (derivative (eulerianBPoly R m)).natDegree ≤ m - 1 :=
          (natDegree_derivative_le (eulerianBPoly R m)).trans (by omega)
        rcases m with _ | k
        · have hP0 : eulerianBPoly R 0 = C ((eulerianBPoly R 0).coeff 0) :=
            eq_C_of_natDegree_eq_zero (by omega)
          rw [hP0, derivative_C]; simp
        · have h1 : (2 • X * (1 - X) : R[X]).natDegree ≤ 2 := by
            rw [h2]; exact natDegree_mul_le.trans (Nat.add_le_add
              ((natDegree_C_mul_le 2 X).trans natDegree_X_le)
              ((natDegree_sub_le 1 X).trans (max_le (by simp) natDegree_X_le)))
          exact (natDegree_mul_le (p := 2 • X * (1 - X))
            (q := derivative (eulerianBPoly R (k + 1)))).trans (by omega)
    have hcoeff : (eulerianBPoly R (m + 1)).coeff (m + 1) = 1 := by
      rw [eulerianBPoly_succ, coeff_add, add_mul, one_mul, coeff_add]
      have hc0 : (eulerianBPoly R m).coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hc1 : (C ((2 * m + 1 : ℕ) : R) * X * eulerianBPoly R m).coeff (m + 1) =
          ((2 * m + 1 : ℕ) : R) := by
        rw [mul_assoc, coeff_C_mul, coeff_X_mul, hm_m, mul_one]
      have hc2 : (2 • X * (1 - X) * derivative (eulerianBPoly R m)).coeff (m + 1) =
          -((2 * m : ℕ) : R) := by
        cases hm0 : m with
        | zero =>
          subst hm0
          have hP0 : eulerianBPoly R 0 = C ((eulerianBPoly R 0).coeff 0) :=
            eq_C_of_natDegree_eq_zero (by omega)
          rw [hP0, derivative_C]; simp
        | succ k =>
          subst hm0
          have hexp : (2 • X * (1 - X) * derivative (eulerianBPoly R (k + 1)) : R[X]) =
              C 2 * (X ^ 1 * derivative (eulerianBPoly R (k + 1))) -
                C 2 * (X ^ 2 * derivative (eulerianBPoly R (k + 1))) := by
            rw [h2, pow_one]; ring
          rw [hexp, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul',
            ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_sub_cancel,
            show k + 1 + 1 - 2 = k by omega, coeff_derivative,
            show (eulerianBPoly R (k + 1)).coeff (k + 1 + 1) * _ = 0 by rw [hc0, zero_mul],
            mul_zero, zero_sub, coeff_derivative, hm_m, one_mul]
          push_cast; ring
      rw [hc0, zero_add, hc1, hc2]; push_cast; ring
    have hdeg : (eulerianBPoly R (m + 1)).natDegree = m + 1 :=
      natDegree_eq_of_le_of_coeff_ne_zero hdeg_le (by rw [hcoeff]; exact one_ne_zero)
    exact ⟨by rw [Monic, leadingCoeff, hdeg, hcoeff], hdeg⟩
theorem monic_eulerianBPoly (R : Type*) [CommRing R] (m : ℕ) : (eulerianBPoly R m).Monic := by
  nontriviality R; exact (monic_and_natDegree_eulerianBPoly R m).1
theorem natDegree_eulerianBPoly (R : Type*) [CommRing R] [Nontrivial R] (m : ℕ) :
    (eulerianBPoly R m).natDegree = m :=
  (monic_and_natDegree_eulerianBPoly R m).2
private lemma iteratedDeriv_eulerian_egf_step (w : ℂ) (k : ℕ) (hk : 1 ≤ k) (P : ℕ → ℂ[X])
    (hP : ∀ m, P (m + 1) =
      (1 + C ((k * m + (k - 1) : ℕ) : ℂ) * X) * P m + C (k : ℂ) * X * (1 - X) * derivative (P m))
    (m : ℕ) {t : ℂ} (ht : 1 - w * Complex.exp ((k : ℂ) * t) ≠ 0) :
    HasDerivAt (fun s : ℂ ↦ Complex.exp s * (P m).eval (w * Complex.exp ((k : ℂ) * s)) /
        (1 - w * Complex.exp ((k : ℂ) * s)) ^ (m + 1))
      (Complex.exp t * (P (m + 1)).eval (w * Complex.exp ((k : ℂ) * t)) /
        (1 - w * Complex.exp ((k : ℂ) * t)) ^ (m + 2))
      t := by
  set u : ℂ → ℂ := fun s ↦ w * Complex.exp ((k : ℂ) * s)
  have hk_d : HasDerivAt (fun s : ℂ ↦ (k : ℂ) * s) (k : ℂ) t := by
    simpa using (hasDerivAt_id' t).const_mul (k : ℂ)
  have hu_deriv : HasDerivAt u ((k : ℂ) * u t) t :=
    (((Complex.hasDerivAt_exp ((k : ℂ) * t)).comp t hk_d).const_mul w).congr_deriv
      (by simp [u]; ring)
  have hnum_deriv : HasDerivAt (fun s : ℂ ↦ Complex.exp s * (P m).eval (u s))
      (Complex.exp t * (P m).eval (u t) +
        Complex.exp t * ((derivative (P m)).eval (u t) * ((k : ℂ) * u t))) t :=
    (Complex.hasDerivAt_exp t).fun_mul (((P m).hasDerivAt (u t)).comp t hu_deriv)
  have h1u : HasDerivAt (fun s : ℂ ↦ 1 - u s) (-((k : ℂ) * u t)) t :=
    ((hasDerivAt_const t (1 : ℂ)).sub hu_deriv).congr_deriv (by ring)
  have hden_deriv : HasDerivAt (fun s : ℂ ↦ (1 - u s) ^ (m + 1))
      (-(((m + 1 : ℕ) : ℂ) * (1 - u t) ^ m * ((k : ℂ) * u t))) t :=
    (h1u.pow (m + 1)).congr_deriv (by rw [Nat.add_sub_cancel]; ring)
  have hut : 1 - u t ≠ 0 := ht
  refine (hnum_deriv.div hden_deriv (pow_ne_zero (m + 1) hut)).congr_deriv ?_
  dsimp only [u]; rw [hP m]; simp only [eval_add, eval_mul, eval_one, eval_C, eval_X, eval_sub]
  rw [← pow_mul, show (m + 1) * 2 = m + (m + 2) by omega, pow_add]
  have hk1 : ((k * m + (k - 1) : ℕ) : ℂ) = (k : ℂ) * (m : ℂ) + (k : ℂ) - 1 := by
    have hle : 1 ≤ k * m + k := le_add_of_le_right hk
    rw [show k * m + (k - 1) = k * m + k - 1 by omega, Nat.cast_sub hle]; push_cast; ring
  rw [hk1]; push_cast; field_simp [ht, pow_ne_zero m ht]; ring
private lemma iteratedDeriv_eulerian_egf_aux (w : ℂ) (hw : w ≠ 1) (k : ℕ) (hk : 1 ≤ k)
    (P : ℕ → ℂ[X]) (hP0 : P 0 = 1)
    (hP : ∀ m, P (m + 1) =
      (1 + C ((k * m + (k - 1) : ℕ) : ℂ) * X) * P m + C (k : ℂ) * X * (1 - X) * derivative (P m))
    (m : ℕ) :
    iteratedDeriv m (fun t : ℂ ↦ (1 - w) * Complex.exp t / (1 - w * Complex.exp ((k : ℂ) * t)))
      0 = (P m).eval w / (1 - w) ^ m := by
  let Φ : ℕ → ℂ → ℂ := fun j t ↦ Complex.exp t * (P j).eval (w * Complex.exp ((k : ℂ) * t)) /
      (1 - w * Complex.exp ((k : ℂ) * t)) ^ (j + 1)
  have hU_open : IsOpen {t : ℂ | 1 - w * Complex.exp ((k : ℂ) * t) ≠ 0} :=
    isOpen_ne.preimage (continuous_const.sub (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul continuous_id))))
  have h0U : (0 : ℂ) ∈ {t : ℂ | 1 - w * Complex.exp ((k : ℂ) * t) ≠ 0} := by
    simp [sub_ne_zero, hw.symm]
  have hstep : ∀ j : ℕ, iteratedDeriv m (Φ j) 0 = Φ (j + m) 0 := by
    induction m with
    | zero => intro j; simp [Φ]
    | succ m ih =>
      intro j; rw [iteratedDeriv_succ']
      have hev : deriv (Φ j) =ᶠ[𝓝 (0 : ℂ)] Φ (j + 1) := by
        filter_upwards [hU_open.mem_nhds h0U] with t ht
        exact (iteratedDeriv_eulerian_egf_step w k hk P hP j ht).deriv
      rw [hev.iteratedDeriv_eq, ih (j + 1), show j + 1 + m = j + (m + 1) by omega]
  have hΦ0 : (fun t : ℂ ↦ (1 - w) * Complex.exp t / (1 - w * Complex.exp ((k : ℂ) * t))) =
      fun t : ℂ ↦ (1 - w) * Φ 0 t := by ext t; simp [Φ, hP0]; ring
  rw [hΦ0, iteratedDeriv_const_mul_field, hstep 0, zero_add]
  simp only [Φ, mul_zero, Complex.exp_zero, mul_one, pow_succ]
  field_simp [sub_ne_zero.mpr hw.symm]

/-- Exponential generating function derivative identity for Type A Eulerian polynomials. -/
theorem iteratedDeriv_eulerianAPoly_egf {w : ℂ} (hw : w ≠ 1) (m : ℕ) :
    iteratedDeriv m (fun t : ℂ ↦ (1 - w) * Complex.exp t / (1 - w * Complex.exp t)) 0 =
      (eulerianAPoly ℂ m).eval w / (1 - w) ^ m := by
  simpa using iteratedDeriv_eulerian_egf_aux w hw 1 le_rfl (eulerianAPoly ℂ)
    (eulerianAPoly_zero ℂ) (fun j ↦ by simpa using eulerianAPoly_succ ℂ j) m

/-- Exponential generating function derivative identity for Type B Eulerian polynomials. -/
theorem iteratedDeriv_eulerianBPoly_egf {w : ℂ} (hw : w ≠ 1) (m : ℕ) :
    iteratedDeriv m (fun t : ℂ ↦ (1 - w) * Complex.exp t / (1 - w * Complex.exp (2 * t))) 0 =
      (eulerianBPoly ℂ m).eval w / (1 - w) ^ m := by
  have h2 : (2 • X : ℂ[X]) = C ((2 : ℕ) : ℂ) * X := by ext; simp
  simpa using iteratedDeriv_eulerian_egf_aux w hw 2 (by norm_num) (eulerianBPoly ℂ)
    (eulerianBPoly_zero ℂ) (fun j ↦ by rw [eulerianBPoly_succ ℂ j, h2]) m
private lemma norm_mul_exp_lt_one {w : ℂ} (k : ℕ) (hk : 1 ≤ k) {t : ℂ}
    (ht : ‖t‖ < if w = 0 then 1 else -Real.log ‖w‖ / k) :
    1 - w * Complex.exp ((k : ℂ) * t) ≠ 0 := by
  rw [sub_ne_zero]
  intro h1
  have hnorm : ‖w * Complex.exp ((k : ℂ) * t)‖ = 1 := by rw [← h1, norm_one]
  by_cases hw0 : w = 0
  · simp [hw0] at hnorm
  · simp only [hw0, ↓reduceIte] at ht
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hle : ‖w * Complex.exp ((k : ℂ) * t)‖ ≤ ‖w‖ * Real.exp (k * ‖t‖) := by
      rw [norm_mul, Complex.norm_exp]; gcongr
      calc ((k : ℂ) * t).re ≤ ‖(k : ℂ) * t‖ := Complex.re_le_norm _
        _ = k * ‖t‖ := by simp
    have hexp : Real.exp (k * ‖t‖) < Real.exp (-Real.log ‖w‖) :=
      Real.exp_lt_exp.mpr ((lt_div_iff₀' (Nat.cast_pos.mpr hk)).mp ht)
    have hlt : ‖w‖ * Real.exp (k * ‖t‖) < 1 := by
      calc ‖w‖ * Real.exp (k * ‖t‖)
          < ‖w‖ * Real.exp (-Real.log ‖w‖) := mul_lt_mul_of_pos_left hexp hw_pos
        _ = 1 := by rw [Real.exp_neg, Real.exp_log hw_pos, mul_inv_cancel₀ hw_pos.ne']
    linarith

/-- Convergent exponential generating series for Type A Eulerian polynomials on `{‖w‖ < 1}`. -/
theorem hasSum_eulerianAPoly_egf {w : ℂ} (hw : ‖w‖ < 1) {t : ℂ}
    (ht : ‖t‖ < if w = 0 then 1 else -Real.log ‖w‖) :
    HasSum (fun m : ℕ ↦ ((eulerianAPoly ℂ m).eval w / (1 - w) ^ m) * (t ^ m / m.factorial))
      ((1 - w) * Complex.exp t / (1 - w * Complex.exp t)) := by
  have hw1 : w ≠ 1 := by rintro rfl; simp at hw
  let R : ℝ := if w = 0 then 1 else -Real.log ‖w‖
  have hdiff : DifferentiableOn ℂ
      (fun s : ℂ ↦ (1 - w) * Complex.exp s / (1 - w * Complex.exp s)) (Metric.ball 0 R) := by
    intro s hs
    have hne : 1 - w * Complex.exp ((1 : ℕ) * s) ≠ 0 :=
      norm_mul_exp_lt_one 1 le_rfl (by simpa [R] using hs)
    rw [Nat.cast_one, one_mul] at hne
    exact ((Complex.differentiable_exp.differentiableAt.const_mul (1 - w)).div
      ((Complex.differentiable_exp.differentiableAt.const_mul w).const_sub 1)
      hne).differentiableWithinAt
  have hsum := Complex.hasSum_taylorSeries_on_ball hdiff (by simpa [R] using ht)
  convert hsum using 1; ext m
  rw [iteratedDeriv_eulerianAPoly_egf hw1 m, sub_zero, smul_eq_mul, smul_eq_mul]; ring

/-- Convergent exponential generating series for Type B Eulerian polynomials on `{‖w‖ < 1}`. -/
theorem hasSum_eulerianBPoly_egf {w : ℂ} (hw : ‖w‖ < 1) {t : ℂ}
    (ht : ‖t‖ < if w = 0 then 1 else -Real.log ‖w‖ / 2) :
    HasSum (fun m : ℕ ↦ ((eulerianBPoly ℂ m).eval w / (1 - w) ^ m) * (t ^ m / m.factorial))
      ((1 - w) * Complex.exp t / (1 - w * Complex.exp (2 * t))) := by
  have hw1 : w ≠ 1 := by rintro rfl; simp at hw
  let R : ℝ := if w = 0 then 1 else -Real.log ‖w‖ / 2
  have hdiff : DifferentiableOn ℂ
      (fun s : ℂ ↦ (1 - w) * Complex.exp s / (1 - w * Complex.exp (2 * s))) (Metric.ball 0 R) := by
    intro s hs
    have h2s : DifferentiableAt ℂ (fun u : ℂ ↦ (2 : ℂ) * u) s :=
      differentiable_id.const_mul (2 : ℂ) |>.differentiableAt
    have hne : 1 - w * Complex.exp ((2 : ℂ) * s) ≠ 0 :=
      norm_mul_exp_lt_one 2 (by norm_num) (by simpa [R] using hs)
    exact ((Complex.differentiable_exp.differentiableAt.const_mul (1 - w)).div
      (((Complex.differentiable_exp.differentiableAt.comp s h2s).const_mul w).const_sub 1)
      hne).differentiableWithinAt
  have hsum := Complex.hasSum_taylorSeries_on_ball hdiff (by simpa [R] using ht)
  convert hsum using 1; ext m
  rw [iteratedDeriv_eulerianBPoly_egf hw1 m, sub_zero, smul_eq_mul, smul_eq_mul]; ring

end EulerianPolynomials

/-! ### Section 9: Negative real roots and punctured-disk nonvanishing -/

section EulerianRoots

private lemma neg_div_one_sub_strictAnti : StrictAntiOn (fun t : ℝ ↦ -t / (1 - t)) (Iio 1) := by
  intro a ha b hb hab; rw [div_lt_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)]
  have hdiff : -a * (1 - b) - -b * (1 - a) = b - a := by ring
  rw [← sub_pos, hdiff]; exact sub_pos.mpr hab
private lemma neg_div_one_sub_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : -t / (1 - t) < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos ht0) (sub_pos.mpr ht1)
private lemma neg_r_div_one_sub_mem_Ioo {r : ℝ} (hr : r < 0) :
    0 < -r / (1 - r) ∧ -r / (1 - r) < 1 :=
  ⟨div_pos (neg_pos.mpr hr) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
private lemma neg_div_one_sub_cancel {r : ℝ} (hr : r < 0) :
    -(-r / (1 - r)) / (1 - -r / (1 - r)) = r := by
  have hr1 : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hr.trans zero_lt_one))
  field_simp [hr1]; ring
private lemma endpoint_strictMono {k : ℕ} (φ : ℝ → ℝ)
    (hφ_mem : ∀ y ∈ Set.Ioo (0 : ℝ) 1, φ y ∈ Set.Ioo 0 1)
    (hφ_mono : StrictMonoOn φ (Set.Ioo 0 1)) (r : Fin k → ℝ) (hr_mono : StrictMono r)
    (hr_neg : ∀ i, r i < 0) :
    StrictMono (fun j : Fin (k + 2) ↦ if h0 : j.val = 0 then 0 else if hk : j.val = k + 1 then 1
      else φ (-r ⟨k - j.val, by omega⟩ / (1 - r ⟨k - j.val, by omega⟩))) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hab' : a < b := hab
  dsimp only
  split_ifs with ha0 ha1 hb0 hb1 hb0 hb1
  · omega
  · norm_num
  · exact (hφ_mem _ (neg_r_div_one_sub_mem_Ioo (hr_neg _))).1
  · omega
  · omega
  · omega
  · omega
  · exact (hφ_mem _ (neg_r_div_one_sub_mem_Ioo (hr_neg _))).2
  · exact hφ_mono (neg_r_div_one_sub_mem_Ioo (hr_neg _)) (neg_r_div_one_sub_mem_Ioo (hr_neg _))
      (neg_div_one_sub_strictAnti ((hr_neg _).trans zero_lt_one) ((hr_neg _).trans zero_lt_one)
        (hr_mono (by simp; omega)))
private lemma rolle_interlace_points {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc (t 0) (t ⟨n, Nat.lt_succ_self n⟩)))
    (hg_zero : ∀ j : Fin (n + 1), g (t j) = 0) :
    ∃ τ : Fin n → ℝ, StrictMono τ ∧
      (∀ j : Fin n, τ j ∈ Set.Ioo (t 0) (t ⟨n, Nat.lt_succ_self n⟩)) ∧
      ∀ j : Fin n, deriv g (τ j) = 0 := by
  have hex : ∀ j : Fin n, ∃ c ∈ Set.Ioo (t j.castSucc) (t j.succ), deriv g c = 0 := fun j ↦
    exists_deriv_eq_zero (ht j.castSucc_lt_succ) (hg_cont.mono fun x hx ↦
      ⟨(ht.monotone (Fin.zero_le _)).trans hx.1, hx.2.trans (ht.monotone (Fin.le_last _))⟩)
      ((hg_zero _).trans (hg_zero _).symm)
  choose τ hτ_mem hτ_deriv using hex
  exact ⟨τ, fun i j hij ↦
    (hτ_mem i).2.trans_le ((ht.monotone (hij : i.succ ≤ j.castSucc)).trans (hτ_mem j).1.le),
    fun j ↦ ⟨(ht.monotone (Fin.zero_le _)).trans_lt (hτ_mem j).1,
      (hτ_mem j).2.trans_le (ht.monotone (Fin.le_last _))⟩, hτ_deriv⟩
private lemma splits_of_strictMono_neg_roots {P : ℝ[X]} (hP : P ≠ 0) (d : ℕ)
    (hdeg : P.natDegree = d) (r : Fin d → ℝ) (hr_mono : StrictMono r)
    (hr_neg : ∀ i, r i < 0) (hr_root : ∀ i, P.IsRoot (r i)) :
    P.Splits ∧ ∀ x ∈ P.roots, x < 0 := by
  let S : Finset ℝ := Finset.univ.image r
  have hS_card : S.card = d :=
    (Finset.card_image_of_injective Finset.univ hr_mono.injective).trans (Finset.card_fin d)
  have hsub : S.val ≤ P.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    exact (mem_roots hP).mpr (hr_root i)
  have hcard_le : P.roots.card ≤ S.val.card := by
    change P.roots.card ≤ S.card; rw [hS_card, ← hdeg]; exact card_roots' P
  have hroots_eq : S.val = P.roots := Multiset.eq_of_le_of_card_le hsub hcard_le
  refine ⟨splits_iff_card_roots.mpr (by rw [← hroots_eq]; exact hS_card.trans hdeg.symm),
    fun x hx ↦ ?_⟩
  rw [← hroots_eq] at hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
  exact hr_neg i
private lemma exists_neg_roots_eulerianAPoly (k : ℕ) :
    ∃ r : Fin k → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧
      ∀ i, (eulerianAPoly ℝ (k + 1)).IsRoot (r i) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨r, hr_mono, hr_neg, hr_root⟩ := ih
    let P := eulerianAPoly ℝ (k + 1)
    have hP_deg : P.natDegree ≤ k := by
      dsimp only [P]; rw [eulerianAPoly_of_pos ℝ (Nat.succ_le_succ (Nat.zero_le k))]
      exact Polynomial.natDegree_hirzebruchEulerianPoly_le ℝ (k + 1)
    have hP_lt : P.natDegree < k + 1 := by omega
    let f : ℝ[X] :=
      X * (1 - X) * ∑ j ∈ Finset.range (k + 1), C (P.coeff j) * (-X) ^ j * (1 - X) ^ (k - j)
    have hf_eval : ∀ t : ℝ, t ≠ 1 → f.eval t = t * (1 - t) ^ (k + 1) * P.eval (-t / (1 - t)) := by
      intro t ht1
      have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
      have hP_sum : P.eval (-t / (1 - t)) =
          ∑ j ∈ Finset.range (k + 1), P.coeff j * (-t / (1 - t)) ^ j := by
        conv_lhs => rw [P.as_sum_range_C_mul_X_pow' hP_lt]
        simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [hP_sum]; simp only [f, eval_mul, eval_sub, eval_one, eval_X, eval_C, eval_pow, eval_neg,
        eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : (1 - t) ^ (k + 1) = (1 - t) * (1 - t) ^ j * (1 - t) ^ (k - j) := by
        rw [← pow_succ', ← pow_add, show j + 1 + (k - j) = k + 1 by omega]
      rw [hpow, div_pow]; field_simp [h1t]
    let t : Fin (k + 2) → ℝ := fun j ↦ if h0 : j.val = 0 then 0 else if hk : j.val = k + 1 then 1
      else -r ⟨k - j.val, by omega⟩ / (1 - r ⟨k - j.val, by omega⟩)
    have ht_mono : StrictMono t :=
      endpoint_strictMono id (fun _ h ↦ h) (fun _ _ _ _ h ↦ h) r hr_mono hr_neg
    have hf_zero : ∀ j : Fin (k + 2), f.eval (t j) = 0 := by
      intro ⟨j, hj⟩; dsimp only [t]
      split_ifs with hj0 hj1
      · simp [f]
      · simp [f]
      · have hmem := neg_r_div_one_sub_mem_Ioo (hr_neg ⟨k - j, by
        omega⟩)
        rw [hf_eval _ hmem.2.ne, neg_div_one_sub_cancel (hr_neg _),
          (hr_root ⟨k - j, by omega⟩).eq_zero, mul_zero]
    obtain ⟨τ, hτ_mono, hτ_mem, hτ_deriv⟩ :=
      rolle_interlace_points t ht_mono
        (by fun_prop : Continuous fun x : ℝ ↦ f.eval x).continuousOn hf_zero
    have ht0 : t 0 = 0 := by simp [t]
    have ht1 : t ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 1 := by simp [t]
    rw [ht0, ht1] at hτ_mem
    have hderiv_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        deriv f.eval x = (1 - x) ^ (k + 1) * (eulerianAPoly ℝ (k + 2)).eval (-x / (1 - x)) := by
      intro x hx
      have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.2)
      have hev : f.eval =ᶠ[𝓝 x] fun s ↦ s * (1 - s) ^ (k + 1) * P.eval (-s / (1 - s)) := by
        filter_upwards [eventually_lt_nhds hx.2] with s hs; exact hf_eval s hs.ne
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
      have hu : HasDerivAt (fun s : ℝ ↦ -s / (1 - s)) (-1 / (1 - x) ^ 2) x :=
        ((hasDerivAt_id x).neg.div hsub hx1).congr_deriv
          (by change (-1 * (1 - x) - -x * -1) / (1 - x) ^ 2 = -1 / (1 - x) ^ 2; ring)
      have hP_d : HasDerivAt (fun s : ℝ ↦ P.eval (-s / (1 - s)))
          ((derivative P).eval (-x / (1 - x)) * (-1 / (1 - x) ^ 2)) x :=
        (P.hasDerivAt _).comp x hu
      have hpow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (k + 1))
          (-((k + 1 : ℕ) : ℝ) * (1 - x) ^ k) x :=
        (hsub.pow (k + 1)).congr_deriv (by rw [Nat.add_sub_cancel]; ring)
      have hpref : HasDerivAt (fun s : ℝ ↦ s * (1 - s) ^ (k + 1))
          ((1 - x) ^ (k + 1) - x * ((k + 1 : ℕ) : ℝ) * (1 - x) ^ k) x :=
        ((hasDerivAt_id x).fun_mul hpow).congr_deriv (by simp only [id_eq]; ring)
      rw [hev.deriv_eq, (hpref.fun_mul hP_d).deriv, eulerianAPoly_succ ℝ (k + 1)]
      simp only [eval_add, eval_mul, eval_one, eval_C, eval_X, eval_sub]
      rw [pow_succ (1 - x) k]; field_simp [hx1]; push_cast; ring
    refine ⟨fun j ↦ -τ ⟨k - j.val, by
      omega⟩ / (1 - τ ⟨k - j.val, by omega⟩),
      fun i j hij ↦ neg_div_one_sub_strictAnti (hτ_mem _).2 (hτ_mem _).2
        (hτ_mono (Fin.mk_lt_mk.mpr (by omega))),
      fun j ↦ neg_div_one_sub_mem_Ioo (hτ_mem _).1 (hτ_mem _).2, fun j ↦ ?_⟩
    let idx : Fin (k + 1) := ⟨k - j.val, by omega⟩
    have hd := hderiv_eq (τ idx) (hτ_mem idx); rw [hτ_deriv idx] at hd
    exact IsRoot.def.mpr ((mul_eq_zero.mp hd.symm).resolve_left
      (pow_ne_zero (k + 1) (sub_ne_zero.mpr (ne_of_gt (hτ_mem idx).2))))
theorem splits_eulerianAPoly (m : ℕ) : (eulerianAPoly ℝ m).Splits := by
  cases m with
  | zero => exact Splits.C 1
  | succ k =>
    obtain ⟨r, hr_mono, hr_neg, hr_root⟩ := exists_neg_roots_eulerianAPoly k
    exact (splits_of_strictMono_neg_roots (monic_eulerianAPoly ℝ (k + 1)).ne_zero k
      (by simpa using natDegree_eulerianAPoly ℝ (k + 1)) r hr_mono hr_neg hr_root).1
theorem roots_eulerianAPoly_neg (m : ℕ) : ∀ x ∈ (eulerianAPoly ℝ m).roots, x < 0 := by
  cases m with
  | zero => simp
  | succ k =>
    obtain ⟨r, hr_mono, hr_neg, hr_root⟩ := exists_neg_roots_eulerianAPoly k
    exact (splits_of_strictMono_neg_roots (monic_eulerianAPoly ℝ (k + 1)).ne_zero k
      (by simpa using natDegree_eulerianAPoly ℝ (k + 1)) r hr_mono hr_neg hr_root).2
private lemma exists_neg_roots_eulerianBPoly (m : ℕ) :
    ∃ r : Fin m → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧ ∀ i, (eulerianBPoly ℝ m).IsRoot (r i) := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨r, hr_mono, hr_neg, hr_root⟩ := ih
    let P := eulerianBPoly ℝ m
    have hP_deg : P.natDegree = m := natDegree_eulerianBPoly ℝ m
    have hP_lt : P.natDegree < m + 1 := by omega
    let Q : ℝ[X] :=
      ∑ j ∈ Finset.range (m + 1), C (P.coeff j) * (-X ^ 2) ^ j * (1 - X ^ 2) ^ (m - j)
    let g : ℝ → ℝ := fun s ↦ s * Real.sqrt (1 - s ^ 2) * Q.eval s
    have hQ_eval : ∀ s : ℝ, s ^ 2 ≠ 1 →
        Q.eval s = (1 - s ^ 2) ^ m * P.eval (-s ^ 2 / (1 - s ^ 2)) := by
      intro s hs1
      have h1s : 1 - s ^ 2 ≠ 0 := sub_ne_zero.mpr hs1.symm
      have hP_sum : P.eval (-s ^ 2 / (1 - s ^ 2)) =
          ∑ j ∈ Finset.range (m + 1), P.coeff j * (-s ^ 2 / (1 - s ^ 2)) ^ j := by
        conv_lhs => rw [P.as_sum_range_C_mul_X_pow' hP_lt]
        simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [hP_sum]
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_neg, eval_X, eval_sub,
        eval_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : (1 - s ^ 2) ^ m = (1 - s ^ 2) ^ j * (1 - s ^ 2) ^ (m - j) := by
        rw [← pow_add, show j + (m - j) = m by omega]
      rw [hpow, div_pow]; field_simp [h1s]
    let s : Fin (m + 2) → ℝ := fun j ↦ if h0 : j.val = 0 then 0 else if hm1 : j.val = m + 1 then 1
      else Real.sqrt (-r ⟨m - j.val, by omega⟩ / (1 - r ⟨m - j.val, by omega⟩))
    have hs_mono : StrictMono s := endpoint_strictMono Real.sqrt
        (fun y hy ↦ ⟨Real.sqrt_pos.mpr hy.1,
          by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hy.1.le hy.2⟩)
        (fun _ ha _ _ hab ↦ Real.sqrt_lt_sqrt ha.1.le hab) r hr_mono hr_neg
    have hg_zero : ∀ j : Fin (m + 2), g (s j) = 0 := by
      intro ⟨j, hj⟩; dsimp only [g, s]
      split_ifs with hj0 hj1
      · simp
      · simp
      · have hmem := neg_r_div_one_sub_mem_Ioo (hr_neg ⟨m - j, by
        omega⟩)
        have hsq := Real.sq_sqrt hmem.1.le
        rw [hQ_eval _ (by rw [hsq]; exact hmem.2.ne), hsq, neg_div_one_sub_cancel (hr_neg _),
          (hr_root ⟨m - j, by omega⟩).eq_zero, mul_zero, mul_zero]
    have hg_cont : Continuous g := by dsimp only [g]; fun_prop
    obtain ⟨σ, hσ_mono, hσ_mem, hσ_deriv⟩ :=
      rolle_interlace_points s hs_mono hg_cont.continuousOn hg_zero
    have hs0_eq : s 0 = 0 := by simp [s]
    have hs1_eq : s ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = 1 := by simp [s]
    rw [hs0_eq, hs1_eq] at hσ_mem
    have hderiv_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        deriv g x = Real.sqrt (1 - x ^ 2) * (1 - x ^ 2) ^ m *
          (eulerianBPoly ℝ (m + 1)).eval (-x ^ 2 / (1 - x ^ 2)) := by
      intro x hx
      have h1x_pos : 0 < 1 - x ^ 2 := sub_pos.mpr (by nlinarith [hx.1, hx.2])
      have hev : g =ᶠ[𝓝 x] fun u ↦
          u * Real.sqrt (1 - u ^ 2) * (1 - u ^ 2) ^ m * P.eval (-u ^ 2 / (1 - u ^ 2)) := by
        filter_upwards [eventually_gt_nhds hx.1, eventually_lt_nhds hx.2] with u hu0 hu1
        simp only [g, hQ_eval u (by nlinarith)]; ring
      have hx2_d : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x :=
        (hasDerivAt_pow 2 x).congr_deriv (by simp)
      have h1u_d : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * x) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub hx2_d).congr_deriv (by ring)
      have hu_d : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / (1 - u ^ 2)) (-2 * x / (1 - x ^ 2) ^ 2) x :=
        (hx2_d.neg.div h1u_d h1x_pos.ne').congr_deriv (by simp; ring)
      have hP_d : HasDerivAt (fun u : ℝ ↦ P.eval (-u ^ 2 / (1 - u ^ 2)))
          ((derivative P).eval (-x ^ 2 / (1 - x ^ 2)) * (-2 * x / (1 - x ^ 2) ^ 2)) x :=
        (P.hasDerivAt _).comp x hu_d
      have hpow_d : HasDerivAt (fun u : ℝ ↦ (1 - u ^ 2) ^ m)
          ((m : ℝ) * (1 - x ^ 2) ^ (m - 1) * (-2 * x)) x := (h1u_d.pow m).congr_deriv (by ring)
      have h123 : HasDerivAt (fun u : ℝ ↦ u * Real.sqrt (1 - u ^ 2) * (1 - u ^ 2) ^ m)
          ((Real.sqrt (1 - x ^ 2) + x * ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2)))) *
            (1 - x ^ 2) ^ m +
            (x * Real.sqrt (1 - x ^ 2)) * ((m : ℝ) * (1 - x ^ 2) ^ (m - 1) * (-2 * x))) x :=
        (((hasDerivAt_id' x).fun_mul (h1u_d.sqrt h1x_pos.ne')).fun_mul hpow_d).congr_deriv
          (by ring)
      rw [hev.deriv_eq, (h123.fun_mul hP_d).deriv, eulerianBPoly_succ ℝ m]
      simp only [eval_add, eval_mul, eval_one, eval_C, eval_X, eval_sub, eval_natCast, nsmul_eq_mul]
      have hsq_rt : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x_pos.le
      have hrt_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr h1x_pos
      cases m with
      | zero =>
        simp only [CharP.cast_eq_zero, mul_zero, zero_mul, add_zero, Nat.zero_sub, pow_zero]
        rw [mul_one]; field_simp [hrt_ne, h1x_pos.ne']; rw [hsq_rt]; ring
      | succ k =>
        rw [Nat.add_sub_cancel]
        field_simp [hrt_ne, h1x_pos.ne', pow_ne_zero (k + 1) h1x_pos.ne', pow_ne_zero k h1x_pos.ne']
        rw [hsq_rt, pow_succ (1 - x ^ 2) k]; push_cast; ring
    have hsq1 : ∀ j : Fin (m + 1), (σ j) ^ 2 < 1 := fun j ↦
      by nlinarith [mul_pos (sub_pos.mpr (hσ_mem j).2) (by linarith [(hσ_mem j).1] : 0 < 1 + σ j)]
    refine ⟨fun j ↦ -(σ ⟨m - j.val, by
      omega⟩) ^ 2 / (1 - (σ ⟨m - j.val, by omega⟩) ^ 2),
      fun i j hij ↦ neg_div_one_sub_strictAnti (hsq1 _) (hsq1 _)
        (sq_lt_sq' (by linarith [(hσ_mem ⟨m - j.val, by
          omega⟩).1,
          (hσ_mem ⟨m - i.val, by omega⟩).1]) (hσ_mono (Fin.mk_lt_mk.mpr (by omega)))),
      fun j ↦ neg_div_one_sub_mem_Ioo (sq_pos_of_pos (hσ_mem _).1) (hsq1 _), fun j ↦ ?_⟩
    let idx : Fin (m + 1) := ⟨m - j.val, by omega⟩
    have hd := hderiv_eq (σ idx) (hσ_mem idx); rw [hσ_deriv idx] at hd
    have h1σ : 0 < 1 - (σ idx) ^ 2 := sub_pos.mpr (hsq1 idx)
    exact IsRoot.def.mpr ((mul_eq_zero.mp hd.symm).resolve_left
      (mul_ne_zero (Real.sqrt_ne_zero'.mpr h1σ) (pow_ne_zero m h1σ.ne')))
theorem splits_eulerianBPoly (m : ℕ) : (eulerianBPoly ℝ m).Splits := by
  obtain ⟨r, hr_mono, hr_neg, hr_root⟩ := exists_neg_roots_eulerianBPoly m
  exact (splits_of_strictMono_neg_roots (monic_eulerianBPoly ℝ m).ne_zero m
    (natDegree_eulerianBPoly ℝ m) r hr_mono hr_neg hr_root).1
theorem roots_eulerianBPoly_neg (m : ℕ) : ∀ x ∈ (eulerianBPoly ℝ m).roots, x < 0 := by
  obtain ⟨r, hr_mono, hr_neg, hr_root⟩ := exists_neg_roots_eulerianBPoly m
  exact (splits_of_strictMono_neg_roots (monic_eulerianBPoly ℝ m).ne_zero m
    (natDegree_eulerianBPoly ℝ m) r hr_mono hr_neg hr_root).2
private lemma complex_eval_ne_zero_of_splits_neg {P : ℝ[X]} (hP : P ≠ 0) (hsplit : P.Splits)
    (hneg : ∀ r ∈ P.roots, r < 0) {w : ℂ} (hw : ∀ r : ℝ, r < 0 → w ≠ (r : ℂ)) :
    (P.map (algebraMap ℝ ℂ)).eval w ≠ 0 := by
  conv_lhs => rw [hsplit.eq_prod_roots]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
    Multiset.map_map, Function.comp_def, Polynomial.map_sub, Polynomial.map_X,
    eval_mul, eval_C, eval_multiset_prod, eval_sub, eval_X]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP))
    (Multiset.prod_ne_zero fun h0 ↦ ?_)
  obtain ⟨r, hr, hsub0⟩ := Multiset.mem_map.mp h0
  exact hw r (hneg r hr) (sub_eq_zero.mp hsub0)
theorem eulerianAPoly_ne_zero_of_not_neg (m : ℕ) {w : ℂ} (hw : ∀ r : ℝ, r < 0 → w ≠ (r : ℂ)) :
    (eulerianAPoly ℂ m).eval w ≠ 0 := by
  rw [← map_eulerianAPoly (algebraMap ℝ ℂ) m]
  exact complex_eval_ne_zero_of_splits_neg (monic_eulerianAPoly ℝ m).ne_zero
    (splits_eulerianAPoly m) (roots_eulerianAPoly_neg m) hw
theorem eulerianBPoly_ne_zero_of_not_neg (m : ℕ) {w : ℂ} (hw : ∀ r : ℝ, r < 0 → w ≠ (r : ℂ)) :
    (eulerianBPoly ℂ m).eval w ≠ 0 := by
  rw [← map_eulerianBPoly (algebraMap ℝ ℂ) m]
  exact complex_eval_ne_zero_of_splits_neg (monic_eulerianBPoly ℝ m).ne_zero
    (splits_eulerianBPoly m) (roots_eulerianBPoly_neg m) hw

/-- Nonvanishing of Type A Eulerian polynomials on the punctured unit disk
$D^* = \{w \in \mathbb{C} : |w| < 1\} \setminus (-1, 0]$ (`article4.tex`, line 1856). -/
theorem eulerianAPoly_ne_zero_of_norm_lt_one (m : ℕ) {w : ℂ} (hw : ‖w‖ < 1)
    (hcut : ∀ r : ℝ, r ∈ Set.Ioc (-1 : ℝ) 0 → w ≠ (r : ℂ)) :
    (eulerianAPoly ℂ m).eval w ≠ 0 := by
  refine eulerianAPoly_ne_zero_of_not_neg m fun r hr ↦ ?_
  by_cases hr1 : -1 < r
  · exact hcut r ⟨hr1, hr.le⟩
  · rintro rfl; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr] at hw; linarith

/-- Nonvanishing of Type B Eulerian polynomials on the punctured unit disk
$D^* = \{w \in \mathbb{C} : |w| < 1\} \setminus (-1, 0]$ (`article4.tex`, line 1856). -/
theorem eulerianBPoly_ne_zero_of_norm_lt_one (m : ℕ) {w : ℂ} (hw : ‖w‖ < 1)
    (hcut : ∀ r : ℝ, r ∈ Set.Ioc (-1 : ℝ) 0 → w ≠ (r : ℂ)) :
    (eulerianBPoly ℂ m).eval w ≠ 0 := by
  refine eulerianBPoly_ne_zero_of_not_neg m fun r hr ↦ ?_
  by_cases hr1 : -1 < r
  · exact hcut r ⟨hr1, hr.le⟩
  · rintro rfl; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr] at hw; linarith

end EulerianRoots

/-! ### Section 9: Closed identities for $\widetilde{\Xi}_n(s^2)$ & $\widetilde{\Lambda}_n(s^2)$ -/

section ClosedIdentitiesSq

/-- Cayley–Möbius parameter $u(s) = \frac{s - 1}{s + 1}$ (`article4.tex`, line 1749). -/
noncomputable def uMobius (s : ℂ) : ℂ := (s - 1) / (s + 1)
theorem uMobius_def (s : ℂ) : uMobius s = (s - 1) / (s + 1) := rfl
private noncomputable def evalSqOdd (m : ℕ) (P : ℂ[X]) (s : ℂ) : ℂ :=
  ((1 + s) ^ m / s) * P.eval (uMobius s)
private noncomputable def evalSqEven (m : ℕ) (Q : ℂ[X]) (s : ℂ) : ℂ :=
  (1 + s) ^ m * Q.eval (uMobius s)
private lemma hasDerivAt_uMobius {s : ℂ} (hs1 : s + 1 ≠ 0) :
    HasDerivAt uMobius (2 / (s + 1) ^ 2) s := by
  have hu : uMobius = fun t : ℂ ↦ (t - 1) / (t + 1) := funext uMobius_def
  rw [hu]
  exact (((hasDerivAt_id' s).sub_const 1).div ((hasDerivAt_id' s).add_const 1) hs1).congr_deriv
    (by ring)
private lemma deriv_eval_sq (f : ℂ[X]) (G : ℂ → ℂ) (G' : ℂ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (hf : ∀ x : ℂ, x ≠ 0 → x + 1 ≠ 0 → f.eval (x ^ 2) = G x) (hG : HasDerivAt G G' s) :
    (derivative f).eval (s ^ 2) = G' / (2 * s) := by
  let U : Set ℂ := {x : ℂ | x ≠ 0 ∧ x + 1 ≠ 0}
  have hU : IsOpen U := isOpen_ne.inter (isOpen_ne.preimage (continuous_id.add continuous_const))
  have hev : (f.eval ∘ fun x : ℂ ↦ x ^ 2) =ᶠ[𝓝 s] G := by
    filter_upwards [hU.mem_nhds ⟨hs0, hs1⟩] with x hx; exact hf x hx.1 hx.2
  have hsq : HasDerivAt (fun x : ℂ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  have hF : HasDerivAt (f.eval ∘ fun x : ℂ ↦ x ^ 2) ((derivative f).eval (s ^ 2) * (2 * s)) s :=
    (f.hasDerivAt (s ^ 2)).comp s hsq
  have huniq := hF.unique (hG.congr_of_eventuallyEq hev)
  rw [← huniq]; field_simp [hs0]
private lemma hasDerivAt_evalSqOdd (m : ℕ) (P : ℂ[X]) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    HasDerivAt (evalSqOdd m P)
      ((((m : ℂ) * (1 + s) ^ (m - 1) * s - (1 + s) ^ m) / s ^ 2) * P.eval (uMobius s) +
        ((1 + s) ^ m / s) * ((derivative P).eval (uMobius s) * (2 / (s + 1) ^ 2))) s := by
  have h1 : HasDerivAt (fun t : ℂ ↦ 1 + t) 1 s :=
    ((hasDerivAt_const s (1 : ℂ)).add (hasDerivAt_id s)).congr_deriv (zero_add 1)
  have hpow : HasDerivAt (fun t : ℂ ↦ (1 + t) ^ m) ((m : ℂ) * (1 + s) ^ (m - 1)) s :=
    (h1.pow m).congr_deriv (mul_one _)
  have hφ : HasDerivAt (fun t : ℂ ↦ (1 + t) ^ m / t)
      (((m : ℂ) * (1 + s) ^ (m - 1) * s - (1 + s) ^ m) / s ^ 2) s :=
    (hpow.div (hasDerivAt_id s) hs0).congr_deriv (by simp only [id_eq, mul_one])
  exact hφ.fun_mul ((P.hasDerivAt (uMobius s)).comp s (hasDerivAt_uMobius hs1))
private lemma hasDerivAt_evalSqEven (m : ℕ) (Q : ℂ[X]) {s : ℂ} (hs1 : s + 1 ≠ 0) :
    HasDerivAt (evalSqEven m Q) ((m : ℂ) * (1 + s) ^ (m - 1) * Q.eval (uMobius s) +
        (1 + s) ^ m * ((derivative Q).eval (uMobius s) * (2 / (s + 1) ^ 2))) s := by
  have h1 : HasDerivAt (fun t : ℂ ↦ 1 + t) 1 s :=
    ((hasDerivAt_const s (1 : ℂ)).add (hasDerivAt_id s)).congr_deriv (zero_add 1)
  have hψ : HasDerivAt (fun t : ℂ ↦ (1 + t) ^ m) ((m : ℂ) * (1 + s) ^ (m - 1)) s :=
    (h1.pow m).congr_deriv (mul_one _)
  exact hψ.fun_mul ((Q.hasDerivAt (uMobius s)).comp s (hasDerivAt_uMobius hs1))
private lemma bOp_one_eval_sq (m : ℕ) (P f : ℂ[X])
    (hf : ∀ x : ℂ, x ≠ 0 → x + 1 ≠ 0 → f.eval (x ^ 2) = evalSqOdd m P x)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    (bOp ℂ 1 f).eval (s ^ 2) = (1 / 2 : ℂ) * evalSqEven (m + 1)
        ((1 + C ((2 * m + 1 : ℕ) : ℂ) * X) * P + 2 • X * (1 - X) * derivative P) s := by
  have h2 : (2 • X : ℂ[X]) = C 2 * X := by ext; simp
  rw [eval_bOp, hf s hs0 hs1,
    deriv_eval_sq f (evalSqOdd m P) _ hs0 hs1 hf (hasDerivAt_evalSqOdd m P hs0 hs1), h2]
  cases m with
  | zero =>
    simp only [evalSqEven, evalSqOdd, uMobius_def, eval_add, eval_mul, eval_one, eval_C, eval_X,
      eval_sub, mul_zero, zero_add, Nat.cast_zero, Nat.cast_one, Nat.zero_sub, pow_zero, pow_one,
      zero_mul, one_mul, mul_one]
    field_simp [hs0, hs1]; ring
  | succ k =>
    simp only [evalSqEven, evalSqOdd, uMobius_def, eval_add, eval_mul, eval_one, eval_C, eval_X,
      eval_sub, Nat.add_sub_cancel]
    rw [show (1 + s) ^ (k + 1 + 1) = (1 + s) ^ k * (1 + s) ^ 2 by ring, pow_succ (1 + s) k]
    push_cast; field_simp [hs0, hs1]; ring
private lemma aOp_one_eval_sq (m : ℕ) (Q h : ℂ[X])
    (hh : ∀ x : ℂ, x ≠ 0 → x + 1 ≠ 0 → h.eval (x ^ 2) = evalSqEven (m + 1) Q x)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    (aOp ℂ 1 h).eval (s ^ 2) = (1 / 2 : ℂ) * evalSqOdd (m + 2)
        ((1 + C ((2 * m + 3 : ℕ) : ℂ) * X) * Q + 2 • X * (1 - X) * derivative Q) s := by
  have h2 : (2 • X : ℂ[X]) = C 2 * X := by ext; simp
  rw [eval_aOp, hh s hs0 hs1,
    deriv_eval_sq h (evalSqEven (m + 1) Q) _ hs0 hs1 hh (hasDerivAt_evalSqEven (m + 1) Q hs1), h2]
  simp only [evalSqOdd, evalSqEven, uMobius_def, eval_add, eval_mul, eval_one, eval_C, eval_X,
    eval_sub, Nat.add_sub_cancel]
  rw [show (1 + s) ^ (m + 2) = (1 + s) ^ m * (1 + s) ^ 2 by ring, pow_succ (1 + s) m]
  push_cast; field_simp [hs0, hs1]; ring
private lemma bOp_two_eval_sq (m : ℕ) (P g : ℂ[X])
    (hg : ∀ x : ℂ, x ≠ 0 → x + 1 ≠ 0 → g.eval (x ^ 2) = evalSqOdd m P x)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    (bOp ℂ 2 g).eval (s ^ 2) = evalSqEven (m + 1)
        ((1 + C ((m + 1 : ℕ) : ℂ) * X) * P + X * (1 - X) * derivative P) s := by
  rw [eval_bOp, hg s hs0 hs1,
    deriv_eval_sq g (evalSqOdd m P) _ hs0 hs1 hg (hasDerivAt_evalSqOdd m P hs0 hs1)]
  simp only [evalSqEven, evalSqOdd, uMobius_def, eval_add, eval_mul, eval_one, eval_C, eval_X,
    eval_sub]
  cases m with
  | zero => simp; field_simp [hs0, hs1]; ring
  | succ k =>
    rw [Nat.add_sub_cancel, show (1 + s) ^ (k + 1 + 1) = (1 + s) ^ k * (1 + s) ^ 2 by
      ring,
      pow_succ (1 + s) k]
    field_simp [hs0, hs1]; push_cast; ring
private lemma aOp_two_eval_sq (m : ℕ) (Q h : ℂ[X])
    (hh : ∀ x : ℂ, x ≠ 0 → x + 1 ≠ 0 → h.eval (x ^ 2) = evalSqEven (m + 1) Q x)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    (aOp ℂ 2 h).eval (s ^ 2) = evalSqOdd (m + 2)
        ((1 + C ((m + 2 : ℕ) : ℂ) * X) * Q + X * (1 - X) * derivative Q) s := by
  rw [eval_aOp, hh s hs0 hs1,
    deriv_eval_sq h (evalSqEven (m + 1) Q) _ hs0 hs1 hh (hasDerivAt_evalSqEven (m + 1) Q hs1)]
  simp only [evalSqOdd, evalSqEven, uMobius_def, eval_add, eval_mul, eval_one, eval_C, eval_X,
    eval_sub, Nat.add_sub_cancel]
  rw [show (1 + s) ^ (m + 2) = (1 + s) ^ m * (1 + s) ^ 2 by ring, pow_succ (1 + s) m]
  field_simp [hs0, hs1]; push_cast; ring

/-- **Exact Type B Eulerian identity for $\widetilde{\Xi}_n(s^2)$** (`article4.tex`, line 1801). -/
theorem eval_sq_xiTilde {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    ((xiTilde n).map (algebraMap ℝ ℂ)).eval (s ^ 2) =
      ((-1 : ℂ) ^ (n + 1) / (2 ^ (4 * n - 1) * ((2 * n - 1).factorial : ℂ))) *
        ((1 + s) ^ (2 * n - 1) / s) *
        (eulerianBPoly ℂ (2 * n - 1)).eval (uMobius s) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; clear hn
  induction k generalizing s with
  | zero =>
    have hB1 : eulerianBPoly ℂ 1 = 1 + X := by rw [eulerianBPoly_succ, eulerianBPoly_zero]; simp
    simp only [Nat.zero_add, xiTilde_one, Polynomial.map_C, eval_C, pow_two, mul_one,
      Nat.reduceSub, Nat.factorial_one, Nat.cast_one, pow_one, hB1, eval_add, eval_one, eval_X,
      uMobius_def]
    field_simp [hs0, hs1]; norm_num; ring
  | succ k ih =>
    have hmap : (xiTilde (k + 2)).map (algebraMap ℝ ℂ) =
        C ((aNorm (k + 1) : ℝ) : ℂ) * dXi ℂ ((xiTilde (k + 1)).map (algebraMap ℝ ℂ)) := by
      rw [xiTilde_succ (Nat.succ_pos k), Polynomial.map_mul, Polynomial.map_C, map_dXi]; rfl
    set Ck : ℂ := (-1 : ℂ) ^ (k + 2) / (2 ^ (4 * k + 3) * ((2 * k + 1).factorial : ℂ))
    have hf : ∀ x : ℂ, x ≠ 0 → x + 1 ≠ 0 → ((xiTilde (k + 1)).map (algebraMap ℝ ℂ)).eval (x ^ 2) =
          evalSqOdd (2 * k + 1) (C Ck * eulerianBPoly ℂ (2 * k + 1)) x := by
      intro x hx0 hx1
      have ihx := ih hx0 hx1
      simp only [evalSqOdd, eval_mul, eval_C, Ck]; rw [show 2 * (k + 1) - 1 = 2 * k + 1 by
        omega,
        show 4 * (k + 1) - 1 = 4 * k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at ihx
      rw [ihx]; ring
    set Q := (1 + C ((2 * (2 * k + 1) + 1 : ℕ) : ℂ) * X) * (C Ck * eulerianBPoly ℂ (2 * k + 1)) +
      2 • X * (1 - X) * derivative (C Ck * eulerianBPoly ℂ (2 * k + 1))
    have hh : ∀ x : ℂ, x ≠ 0 → x + 1 ≠ 0 →
        ((2 : ℂ) • bOp ℂ 1 ((xiTilde (k + 1)).map (algebraMap ℝ ℂ))).eval (x ^ 2) =
          evalSqEven (2 * k + 2) Q x :=
      fun x hx0 hx1 ↦ by simp [bOp_one_eval_sq (2 * k + 1) _ _ hf hx0 hx1, Q]
    have ha := aOp_one_eval_sq (2 * k + 1) Q
      ((2 : ℂ) • bOp ℂ 1 ((xiTilde (k + 1)).map (algebraMap ℝ ℂ))) hh hs0 hs1
    rw [(aOp ℂ 1).map_smul, eval_smul, smul_eq_mul] at ha
    have hrec1 : Q = C Ck * eulerianBPoly ℂ (2 * k + 2) := by
      dsimp only [Q]; rw [derivative_C_mul, eulerianBPoly_succ ℂ (2 * k + 1)]; ring
    have hrec2 : (1 + C ((2 * (2 * k + 1) + 3 : ℕ) : ℂ) * X) *
          (C Ck * eulerianBPoly ℂ (2 * k + 2)) +
        2 • X * (1 - X) * derivative (C Ck * eulerianBPoly ℂ (2 * k + 2)) =
        C Ck * eulerianBPoly ℂ (2 * k + 3) := by
      rw [derivative_C_mul, show 2 * (2 * k + 1) + 3 = 2 * (2 * k + 2) + 1 by
        omega,
        eulerianBPoly_succ ℂ (2 * k + 2)]; ring
    rw [hrec1, hrec2] at ha; simp only [evalSqOdd, eval_mul, eval_C, Ck] at ha
    rw [hmap, eval_mul, eval_C, dXi_eq_aOp_comp_bOp, LinearMap.comp_apply]
    have hd : ((aOp ℂ 1) ((bOp ℂ 1) ((xiTilde (k + 1)).map (algebraMap ℝ ℂ)))).eval (s ^ 2) =
        (1 / 4 : ℂ) * ((1 + s) ^ (2 * k + 3) / s) *
          (((-1 : ℂ) ^ (k + 2) / (2 ^ (4 * k + 3) * ((2 * k + 1).factorial : ℂ))) *
            (eulerianBPoly ℂ (2 * k + 3)).eval (uMobius s)) := by
      linear_combination (1 / 2 : ℂ) * ha
    rw [hd, aNorm_def, show 2 * (k + 2) - 1 = 2 * k + 3 by
      omega,
      show 4 * (k + 2) - 1 = 4 * k + 7 by omega, show k + 2 + 1 = k + 3 by omega]
    have hfac : ((2 * k + 3).factorial : ℂ) =
        ((2 * k + 1).factorial : ℂ) * ((2 * k + 2 : ℕ) : ℂ) * ((2 * k + 3 : ℕ) : ℂ) := by
      rw [Nat.factorial_succ (2 * k + 2), Nat.factorial_succ (2 * k + 1)]; push_cast; ring
    have hpow2 : (2 : ℂ) ^ (4 * k + 7) = (2 : ℂ) ^ (4 * k + 3) * 16 := by
      rw [show 4 * k + 7 = (4 * k + 3) + 4 by omega, pow_add]; norm_num
    rw [hfac, hpow2]
    have hk_ne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
    have h2k3_ne : (2 * ((k : ℂ) + 1) + 1) ≠ 0 := by
      exact_mod_cast (by omega : 2 * (k + 1) + 1 ≠ 0)
    have hfac_ne : ((2 * k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have h2k2_ne : ((2 * k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2k3_nat_ne : ((2 * k + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hs0, hs1, hk_ne, h2k3_ne, hfac_ne, h2k2_ne, h2k3_nat_ne]; ring

/-- **Exact Type A Eulerian identity for $\widetilde{\Lambda}_n(s^2)$**
(`article4.tex`, line 1809). -/
theorem eval_sq_lambdaTilde {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    ((lambdaTilde n).map (algebraMap ℝ ℂ)).eval (s ^ 2) =
      ((-1 : ℂ) ^ (n + 1) / ((2 ^ (2 * n + 1) - 1 : ℂ) * ((2 * n).factorial : ℂ))) *
        ((1 + s) ^ (2 * n - 1) / s) *
        (eulerianAPoly ℂ (2 * n)).eval (uMobius s) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; clear hn
  induction k generalizing s with
  | zero =>
    have hA2 : eulerianAPoly ℂ 2 = X + 1 := by
      rw [eulerianAPoly_of_pos ℂ (by omega), Polynomial.hirzebruchEulerianPoly_two]
    simp only [Nat.zero_add, lambdaTilde_one, Polynomial.map_C, eval_C, pow_two, mul_one,
      Nat.reduceSub, pow_one, Nat.factorial_two, Nat.cast_ofNat, hA2, eval_add, eval_X, eval_one,
      uMobius_def]
    field_simp [hs0, hs1]; norm_num; ring
  | succ k ih =>
    have hmap : (lambdaTilde (k + 2)).map (algebraMap ℝ ℂ) =
        C ((bNorm (k + 1) : ℝ) : ℂ) * dLambda ℂ ((lambdaTilde (k + 1)).map (algebraMap ℝ ℂ)) := by
      rw [lambdaTilde_succ (Nat.succ_pos k), Polynomial.map_mul, Polynomial.map_C, map_dLambda]; rfl
    set Ck : ℂ := (-1 : ℂ) ^ (k + 2) / ((2 ^ (2 * k + 3) - 1 : ℂ) * ((2 * k + 2).factorial : ℂ))
    have hg : ∀ x : ℂ, x ≠ 0 → x + 1 ≠ 0 →
        ((lambdaTilde (k + 1)).map (algebraMap ℝ ℂ)).eval (x ^ 2) =
          evalSqOdd (2 * k + 1) (C Ck * eulerianAPoly ℂ (2 * k + 2)) x := by
      intro x hx0 hx1
      have ihx := ih hx0 hx1
      simp only [evalSqOdd, eval_mul, eval_C, Ck]
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by
        omega, show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
        show 2 * (k + 1) = 2 * k + 2 by omega, show k + 1 + 1 = k + 2 by omega] at ihx
      rw [ihx]; ring
    have hd := aOp_two_eval_sq (2 * k + 1) _
      (bOp ℂ 2 ((lambdaTilde (k + 1)).map (algebraMap ℝ ℂ)))
      (fun x hx0 hx1 ↦ bOp_two_eval_sq (2 * k + 1) _ _ hg hx0 hx1) hs0 hs1
    have hrec1 : (1 + C ((2 * k + 1 + 1 : ℕ) : ℂ) * X) * (C Ck * eulerianAPoly ℂ (2 * k + 2)) +
        X * (1 - X) * derivative (C Ck * eulerianAPoly ℂ (2 * k + 2)) =
        C Ck * eulerianAPoly ℂ (2 * k + 3) := by
      rw [derivative_C_mul, eulerianAPoly_succ ℂ (2 * k + 2)]; ring
    have hrec2 : (1 + C ((2 * k + 1 + 2 : ℕ) : ℂ) * X) * (C Ck * eulerianAPoly ℂ (2 * k + 3)) +
        X * (1 - X) * derivative (C Ck * eulerianAPoly ℂ (2 * k + 3)) =
        C Ck * eulerianAPoly ℂ (2 * k + 4) := by
      rw [derivative_C_mul, eulerianAPoly_succ ℂ (2 * k + 3)]; ring
    rw [hrec1, hrec2] at hd; simp only [evalSqOdd, eval_mul, eval_C, Ck] at hd
    rw [hmap, eval_mul, eval_C, dLambda_eq_aOp_comp_bOp, LinearMap.comp_apply, hd, bNorm_def,
      show 2 * (k + 1) + 1 = 2 * k + 3 by omega, show 2 * (k + 1) + 3 = 2 * k + 5 by omega,
      show 2 * (k + 2) - 1 = 2 * k + 3 by omega, show 2 * (k + 2) + 1 = 2 * k + 5 by omega,
      show 2 * (k + 2) = 2 * k + 4 by omega, show k + 2 + 1 = k + 3 by omega]
    have hfac : ((2 * k + 4).factorial : ℂ) =
        ((2 * k + 2).factorial : ℂ) * ((2 * k + 3 : ℕ) : ℂ) * ((2 * k + 4 : ℕ) : ℂ) := by
      rw [Nat.factorial_succ (2 * k + 3), Nat.factorial_succ (2 * k + 2)]; push_cast; ring
    have h2k4_eq : ((2 * k + 4 : ℕ) : ℂ) = 2 * ((k : ℂ) + 2) := by push_cast; ring
    have h2k1_eq : (2 * ((k : ℂ) + 1) + 1) = 2 * (k : ℂ) + 3 := by ring
    have h2k2_eq : (2 * ((k : ℂ) + 1) + 2) = 2 * ((k : ℂ) + 2) := by ring
    rw [hfac, h2k4_eq]
    have hpow3 : ((2 : ℂ) ^ (2 * k + 3) - 1) ≠ 0 := by
      exact_mod_cast (two_pow_sub_one_pos (2 * k + 3) (by omega)).ne'
    have hpow5 : ((2 : ℂ) ^ (2 * k + 5) - 1) ≠ 0 := by
      exact_mod_cast (two_pow_sub_one_pos (2 * k + 5) (by omega)).ne'
    have hfac_ne : ((2 * k + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have h2k3_ne : ((2 * k + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk2_ne : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
    push_cast; rw [h2k1_eq, h2k2_eq]
    field_simp [hs0, hs1, hpow3, hpow5, hfac_ne, h2k3_ne, hk2_ne]; ring

/-- Quotient identity for $R_n^\Xi(s^2)$ (`\label{lem:ratio-asymptotics}`, line 1760). -/
theorem ratioXi_eq_eulerianB {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (hB : (eulerianBPoly ℂ (2 * n - 1)).eval (uMobius s) ≠ 0) :
    ratioXi n (s ^ 2) = -((1 + s) ^ 2 / (16 * (2 * (n : ℂ)) * (2 * (n : ℂ) + 1))) *
        ((eulerianBPoly ℂ (2 * n + 1)).eval (uMobius s) /
          (eulerianBPoly ℂ (2 * n - 1)).eval (uMobius s)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; clear hn
  rw [ratioXi_def, eval_sq_xiTilde (by omega : 1 ≤ m + 2) hs0 hs1,
    eval_sq_xiTilde (Nat.succ_pos m) hs0 hs1]
  rw [show 2 * (m + 2) - 1 = 2 * m + 3 by
    omega, show 4 * (m + 2) - 1 = 4 * m + 7 by omega,
    show m + 2 + 1 = m + 3 by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show 4 * (m + 1) - 1 = 4 * m + 3 by omega, show m + 1 + 1 = m + 2 by omega,
    show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at *
  have h1 : (-1 : ℂ) ^ (m + 3) = -((-1 : ℂ) ^ (m + 2)) := by
    rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]; ring
  have h2 : (2 : ℂ) ^ (4 * m + 7) = (2 : ℂ) ^ (4 * m + 3) * 16 := by
    rw [show 4 * m + 7 = (4 * m + 3) + 4 by omega, pow_add]; norm_num
  have h3 : ((2 * m + 3).factorial : ℂ) =
      ((2 * m + 1).factorial : ℂ) * (2 * (m : ℂ) + 2) * (2 * (m : ℂ) + 3) := by
    rw [show 2 * m + 3 = (2 * m + 2) + 1 by
      omega, Nat.factorial_succ,
      Nat.factorial_succ]; push_cast; ring
  have hpow_s : (1 + s) ^ (2 * m + 3) = (1 + s) ^ (2 * m + 1) * (1 + s) ^ 2 := by
    rw [show 2 * m + 3 = (2 * m + 1) + 2 by omega, pow_add]
  have hs1' : (1 : ℂ) + s ≠ 0 := by rw [add_comm]; exact hs1
  rw [h1, h2, h3, hpow_s]; push_cast
  set s1 : ℂ := (-1 : ℂ) ^ (m + 2)
  set p2 : ℂ := (2 : ℂ) ^ (4 * m + 3)
  set fac : ℂ := ((2 * m + 1).factorial : ℂ)
  set ps : ℂ := (1 + s) ^ (2 * m + 1)
  have hs1_ne : s1 ≠ 0 := by dsimp [s1]; exact pow_ne_zero _ (by norm_num)
  have hp2_ne : p2 ≠ 0 := by dsimp [p2]; exact pow_ne_zero _ (by norm_num)
  have hfac_ne : fac ≠ 0 := by dsimp [fac]; exact Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hps_ne : ps ≠ 0 := by dsimp [ps]; exact pow_ne_zero _ hs1'
  have hm2_ne : (2 * (m : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 2 ≠ 0)
  have hm3_ne : (2 * (m : ℂ) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 3 ≠ 0)
  field_simp [hs0, hs1', hB, hs1_ne, hp2_ne, hfac_ne, hps_ne, hm2_ne, hm3_ne]
  rw [show (2 * ((m : ℂ) + 1) + 1) = 2 * (m : ℂ) + 3 by ring, mul_div_cancel_left₀ _ hm3_ne]

/-- Quotient identity for $R_n^\Lambda(s^2)$ (`\label{lem:ratio-asymptotics}`, line 1767). -/
theorem ratioLambda_eq_eulerianA {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (hA : (eulerianAPoly ℂ (2 * n)).eval (uMobius s) ≠ 0) :
    ratioLambda n (s ^ 2) = -(((2 ^ (2 * n + 1) - 1 : ℂ) * (1 + s) ^ 2) /
        ((2 ^ (2 * n + 3) - 1 : ℂ) * (2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))) *
        ((eulerianAPoly ℂ (2 * n + 2)).eval (uMobius s) /
          (eulerianAPoly ℂ (2 * n)).eval (uMobius s)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; clear hn
  rw [ratioLambda_def, eval_sq_lambdaTilde (by omega : 1 ≤ m + 2) hs0 hs1,
    eval_sq_lambdaTilde (Nat.succ_pos m) hs0 hs1]
  rw [show 2 * (m + 2) - 1 = 2 * m + 3 by
    omega, show 2 * (m + 2) + 1 = 2 * m + 5 by omega,
    show 2 * (m + 2) = 2 * m + 4 by omega, show m + 2 + 1 = m + 3 by omega,
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) + 1 = 2 * m + 3 by omega,
    show 2 * (m + 1) = 2 * m + 2 by omega, show m + 1 + 1 = m + 2 by omega] at *
  have h1 : (-1 : ℂ) ^ (m + 3) = -((-1 : ℂ) ^ (m + 2)) := by
    rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]; ring
  have h3 : ((2 * m + 4).factorial : ℂ) =
      ((2 * m + 2).factorial : ℂ) * (2 * (m : ℂ) + 3) * (2 * (m : ℂ) + 4) := by
    rw [show 2 * m + 4 = (2 * m + 3) + 1 by
      omega, Nat.factorial_succ,
      Nat.factorial_succ]; push_cast; ring
  have hpow_s : (1 + s) ^ (2 * m + 3) = (1 + s) ^ (2 * m + 1) * (1 + s) ^ 2 := by
    rw [show 2 * m + 3 = (2 * m + 1) + 2 by omega, pow_add]
  have hs1' : (1 : ℂ) + s ≠ 0 := by rw [add_comm]; exact hs1
  rw [h1, h3, hpow_s]; push_cast
  set s1 : ℂ := (-1 : ℂ) ^ (m + 2)
  set p3 : ℂ := (2 : ℂ) ^ (2 * m + 3) - 1
  set p5 : ℂ := (2 : ℂ) ^ (2 * m + 5) - 1
  set fac : ℂ := ((2 * m + 2).factorial : ℂ)
  set ps : ℂ := (1 + s) ^ (2 * m + 1)
  have hs1_ne : s1 ≠ 0 := by dsimp [s1]; exact pow_ne_zero _ (by norm_num)
  have hp3_ne : p3 ≠ 0 := by
    dsimp [p3]; exact_mod_cast (two_pow_sub_one_pos (2 * m + 3) (by omega)).ne'
  have hp5_ne : p5 ≠ 0 := by
    dsimp [p5]; exact_mod_cast (two_pow_sub_one_pos (2 * m + 5) (by omega)).ne'
  have hfac_ne : fac ≠ 0 := by dsimp [fac]; exact Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hps_ne : ps ≠ 0 := by dsimp [ps]; exact pow_ne_zero _ hs1'
  have hm3_ne : (2 * (m : ℂ) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 3 ≠ 0)
  have hm2_ne : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have h2m1_eq : (2 * ((m : ℂ) + 1) + 1) = 2 * (m : ℂ) + 3 := by ring
  have h2m2_eq : (2 * ((m : ℂ) + 1) + 2) = 2 * ((m : ℂ) + 2) := by ring
  rw [show (2 * (m : ℂ) + 4) = 2 * ((m : ℂ) + 2) by ring, h2m1_eq, h2m2_eq]
  field_simp [hs0, hs1', hA, hs1_ne, hp3_ne, hp5_ne, hfac_ne, hps_ne, hm3_ne, hm2_ne]

end ClosedIdentitiesSq

end Papers.arxiv_2604_13117
