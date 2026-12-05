module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dynamical symmetries of
   the Calogero-Coulomb model", arXiv:2603.21325 (v2), https://arxiv.org/abs/2603.21325, DOI:
   https://doi.org/10.1016/j.nuclphysb.2026.117522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Laguerre Rodrigues Formula and Ladder Identities

Formalizes the Rodrigues formula for the generalized Laguerre polynomials $L_k^{(a)}(\rho)$ and
the three second-order differential ladder identities (`\eqref{K+L}`--`\eqref{K1L}` in
Section 5.2 of `arXiv:2603.21325v2`) used to verify the $so(1,2)$ raising, lowering, and
Cartan actions on the Calogero--Coulomb stationary wave functions.

## Main declarations

- `genLaguerre_eq_rodrigues`: Rodrigues formula
  `(k!⁻¹ * ρ^(-α) * exp ρ) * iteratedDeriv k (fun t ↦ exp (-t) * t^(k + α)) ρ = L_k^{(α)}(ρ)`.
- `genLaguerre_lowering_poly`, `genLaguerre_raising_poly`: First-order polynomial ladder
  identities connecting `L_k^{(a)}` and `L_{k-1}^{(a)}`.
- `genLaguerre_K1L_poly`, `genLaguerre_KmL_poly`, `genLaguerre_KpL_poly`: Polynomial differential
  identities corresponding to `\eqref{K1L}`, `\eqref{K-L}`, and `\eqref{K+L}`.
- `genLaguerre_K1L_eval`, `genLaguerre_KmL_eval`, `genLaguerre_KpL_eval`: Real smooth
  derivative evaluations of `\eqref{K1L}`, `\eqref{K-L}`, and `\eqref{K+L}`.

## Source correspondence

- `dynCoul-archiv-final.tex` (`arXiv:2603.21325v2`), Section 5.2 (`\eqref{K+L}`--`\eqref{K1L}`,
  lines 1274--1286).

## Formalization notes

None in Section 5.2 Laguerre identities.
-/

namespace Papers.arxiv_2603_21325

public section

open Polynomial
open scoped Nat Topology

/-! ### Rodrigues Formula -/

private lemma hasDerivAt_rodrigues_step (α : ℝ) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt
      (fun t : ℝ ↦ (k ! : ℝ) * (t ^ (α + 1) * Real.exp (-t) *
        (genLaguerre ℝ (α + 1) k).eval t))
      (((k + 1)! : ℝ) * ρ ^ α * Real.exp (-ρ) * (genLaguerre ℝ α (k + 1)).eval ρ) ρ := by
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (α + 1)) ((α + 1) * ρ ^ α) ρ := by
    have h := Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hρ.ne')
    simpa [add_sub_cancel_right] using h
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-ρ)) ρ := by
    simpa using (hasDerivAt_id ρ).neg.exp
  have hd_poly : HasDerivAt (fun t : ℝ ↦ (genLaguerre ℝ (α + 1) k).eval t)
      ((genLaguerre ℝ (α + 1) k).derivative.eval ρ) ρ :=
    (genLaguerre ℝ (α + 1) k).hasDerivAt ρ
  have hprod := ((hd_pow.mul hd_exp).mul hd_poly).const_mul (k ! : ℝ)
  refine hprod.congr_deriv ?_
  have hpow : ρ ^ (α + 1) = ρ * ρ ^ α := by
    rw [Real.rpow_add hρ, Real.rpow_one, mul_comm]
  have hlad := congrArg (eval ρ) (X_mul_derivative_genLaguerre_add_mul ℝ α k)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X] at hlad
  dsimp only [Pi.mul_apply]
  rw [hpow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  linear_combination (k ! : ℝ) * ρ ^ α * Real.exp (-ρ) * hlad

private lemma iteratedDeriv_rodrigues_aux (k : ℕ) :
    ∀ (α : ℝ) {ρ : ℝ}, 0 < ρ →
      iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t) * t ^ ((k : ℝ) + α)) ρ =
        (k ! : ℝ) * ρ ^ α * Real.exp (-ρ) * (genLaguerre ℝ α k).eval ρ := by
  induction k with
  | zero =>
    intro α ρ _
    simp only [iteratedDeriv_zero, Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
      one_mul, genLaguerre_zero, eval_one, mul_one]
    ring
  | succ k ih =>
    intro α ρ hρ
    have hfun : (fun t : ℝ ↦ Real.exp (-t) * t ^ (((k + 1 : ℕ) : ℝ) + α)) =
        fun t : ℝ ↦ Real.exp (-t) * t ^ ((k : ℝ) + (α + 1)) := by
      ext t
      congr 2
      push_cast
      ring
    rw [hfun, iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t) * t ^ ((k : ℝ) + (α + 1))) =ᶠ[𝓝 ρ]
        fun t : ℝ ↦ (k ! : ℝ) * (t ^ (α + 1) * Real.exp (-t) *
          (genLaguerre ℝ (α + 1) k).eval t) := by
      filter_upwards [Ioi_mem_nhds hρ] with t ht
      rw [ih (α + 1) ht]
      ring
    rw [hev.deriv_eq, (hasDerivAt_rodrigues_step α k hρ).deriv]

/-- Rodrigues formula for the generalized Laguerre polynomials (`dynCoul-archiv-final.tex:1285`). -/
theorem genLaguerre_eq_rodrigues (α : ℝ) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ((k ! : ℝ)⁻¹ * ρ ^ (-α) * Real.exp ρ) *
        iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t) * t ^ (k + α)) ρ =
      (genLaguerre ℝ α k).eval ρ := by
  rw [iteratedDeriv_rodrigues_aux k α hρ]
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hrpow : ρ ^ (-α) * ρ ^ α = 1 := by
    rw [← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero]
  have hexp : Real.exp ρ * Real.exp (-ρ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc ((k ! : ℝ)⁻¹ * ρ ^ (-α) * Real.exp ρ) *
        ((k ! : ℝ) * ρ ^ α * Real.exp (-ρ) * (genLaguerre ℝ α k).eval ρ)
      = ((k ! : ℝ)⁻¹ * (k ! : ℝ)) * (ρ ^ (-α) * ρ ^ α) * (Real.exp ρ * Real.exp (-ρ)) *
          (genLaguerre ℝ α k).eval ρ := by ring
    _ = (genLaguerre ℝ α k).eval ρ := by rw [inv_mul_cancel₀ hfac, hrpow, hexp]; ring

/-! ### Polynomial Ladder Identities and Differential Equations -/

private lemma ring_choose_succ_mul (K : Type*) [Field K] [CharZero K] (x : K) (j : ℕ) :
    ((j : K) + 1) * Ring.choose x (j + 1) = (x - j) * Ring.choose x j := by
  have h := Ring.choose_smul_choose x (show j ≤ j + 1 from Nat.le_succ j)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at h
  linear_combination h

private lemma ring_choose_add_one_succ (K : Type*) [Field K] [CharZero K] (x : K) (j : ℕ) :
    ((j : K) + 1) * Ring.choose (x + 1) (j + 1) = (x + 1) * Ring.choose x j := by
  rw [Ring.choose_succ_succ, mul_add, ring_choose_succ_mul]
  ring

/-- Lowering ladder identity in `K[X]`:
`X * (L_k^{(a)})' - C k * L_k^{(a)} + C (a + k) * L_{k-1}^{(a)} = 0` for `k ≥ 1`. -/
theorem genLaguerre_lowering_poly (K : Type*) [Field K] [CharZero K] (a : K) {k : ℕ}
    (hk : 1 ≤ k) :
    X * (genLaguerre K a k).derivative - C (k : K) * genLaguerre K a k +
        C (a + (k : K)) * genLaguerre K a (k - 1) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  ext r
  rw [coeff_zero, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul]
  cases r with
  | zero =>
    simp only [coeff_X_mul_zero, zero_sub, coeff_genLaguerre, Nat.zero_le, ↓reduceIte,
      Nat.sub_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
    have h := ring_choose_add_one_succ K (a + m) m
    push_cast at h ⊢
    rw [← add_assoc]
    linear_combination -h
  | succ s =>
    rw [coeff_X_mul]
    simp only [coeff_derivative, coeff_genLaguerre]
    by_cases hs : s + 1 ≤ m
    · have hs1 : s + 1 ≤ m + 1 := by omega
      rw [ite_eq_left hs1, ite_eq_left hs]
      have hsub : m + 1 - (s + 1) = (m - (s + 1)) + 1 := by omega
      have hch := ring_choose_add_one_succ K (a + m) (m - (s + 1))
      have hcast : ((m - (s + 1) : ℕ) : K) + 1 = (m : K) + 1 - ((s : K) + 1) := by
        rw [Nat.cast_sub hs]; push_cast; ring
      have hfac : (((s + 1)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [← hsub, hcast] at hch
      rw [show a + ((m + 1 : ℕ) : K) = a + m + 1 by push_cast; ring]
      rw [show m + 1 - (s + 1) = m - s by omega] at hch ⊢
      push_cast
      field_simp
      linear_combination -(-1 : K) ^ (s + 1) * hch
    · by_cases hsm : s + 1 = m + 1
      · have hs_eq : s = m := by omega
        subst hs_eq
        rw [ite_eq_left le_rfl, ite_eq_right hs, Nat.sub_self, Ring.choose_zero_right, mul_one,
          mul_zero, add_zero]
        push_cast
        ring
      · have hs1 : ¬ s + 1 ≤ m + 1 := by omega
        rw [ite_eq_right hs1, ite_eq_right hs]
        ring

/-- Raising ladder identity in `K[X]`:
`X * (L_{k-1}^{(a)})' + (C (a + k) - X) * L_{k-1}^{(a)} - C k * L_k^{(a)} = 0` for `k ≥ 1`. -/
theorem genLaguerre_raising_poly (K : Type*) [Field K] [CharZero K] (a : K) {k : ℕ}
    (hk : 1 ≤ k) :
    X * (genLaguerre K a (k - 1)).derivative +
        (C (a + (k : K)) - X) * genLaguerre K a (k - 1) -
        C (k : K) * genLaguerre K a k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  ext r
  rw [coeff_zero, coeff_sub, coeff_add, sub_mul, coeff_sub, coeff_C_mul, coeff_C_mul]
  cases r with
  | zero =>
    simp only [coeff_X_mul_zero, zero_add, sub_zero, coeff_genLaguerre, Nat.zero_le, ↓reduceIte,
      Nat.sub_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
    have h := ring_choose_add_one_succ K (a + m) m
    push_cast at h ⊢
    rw [← add_assoc]
    linear_combination -h
  | succ s =>
    rw [coeff_X_mul, coeff_X_mul]
    simp only [coeff_derivative, coeff_genLaguerre]
    by_cases hs : s + 1 ≤ m
    · have hs_le : s ≤ m := by omega
      have hs1 : s + 1 ≤ m + 1 := by omega
      rw [ite_eq_left hs, ite_eq_left hs_le, ite_eq_left hs1]
      have hsub : m - s = (m - (s + 1)) + 1 := by omega
      have hsub1 : m + 1 - (s + 1) = (m - (s + 1)) + 1 := by omega
      have hpas : Ring.choose (a + m + 1) ((m - (s + 1)) + 1) =
          Ring.choose (a + m) (m - (s + 1)) + Ring.choose (a + m) ((m - (s + 1)) + 1) :=
        Ring.choose_succ_succ (a + m) (m - (s + 1))
      have hmul := ring_choose_succ_mul K (a + m) (m - (s + 1))
      have hcast : ((m - (s + 1) : ℕ) : K) + 1 = (m : K) - s := by
        rw [Nat.cast_sub hs]; push_cast; ring
      have hcast2 : a + (m : K) - ((m - (s + 1) : ℕ) : K) = a + s + 1 := by
        rw [Nat.cast_sub hs]; push_cast; ring
      rw [hcast, hcast2] at hmul
      rw [← hsub] at hpas hmul
      rw [show a + ((m + 1 : ℕ) : K) = a + m + 1 by push_cast; ring, hsub1, ← hsub, hpas,
        pow_succ (-1 : K) s, Nat.factorial_succ]
      have hs_ne : (s : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
      have hfac : (s ! : K) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
      push_cast
      field_simp
      linear_combination (-1 : K) ^ s * hmul
    · by_cases hsm : s + 1 = m + 1
      · have hs_eq : s = m := by omega
        subst hs_eq
        rw [ite_eq_right hs, ite_eq_left le_rfl, ite_eq_left le_rfl, pow_succ (-1 : K) s,
          Nat.factorial_succ]
        simp only [Nat.sub_self, Ring.choose_zero_right, mul_one]
        have hm_ne : (s : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
        have hfac : (s ! : K) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
        push_cast
        field_simp
        ring
      · have hsm_not : ¬ s ≤ m := by omega
        have hs1 : ¬ s + 1 ≤ m + 1 := by omega
        rw [ite_eq_right hs, ite_eq_right hsm_not, ite_eq_right hs1]
        ring

/-- Associated Laguerre differential equation `\eqref{K1L}` (`dynCoul-archiv-final.tex:1280`). -/
theorem genLaguerre_K1L_poly (K : Type*) [Field K] [CharZero K] (a : K) (k : ℕ) :
    X * (genLaguerre K a k).derivative.derivative -
        (X - C (a + 1)) * (genLaguerre K a k).derivative +
        C (k : K) * genLaguerre K a k = 0 := by
  linear_combination genLaguerre_ode K a k

/-- Associated Laguerre shift identity `\eqref{K-L}` (`dynCoul-archiv-final.tex:1277`). -/
theorem genLaguerre_KmL_poly (K : Type*) [Field K] [CharZero K] (a : K) {k : ℕ} (hk : 1 ≤ k) :
    X * (genLaguerre K a k).derivative.derivative +
        C (a + 1) * (genLaguerre K a k).derivative +
        C (a + (k : K)) * genLaguerre K a (k - 1) = 0 := by
  have hode := genLaguerre_ode K a k
  have hlow := genLaguerre_lowering_poly K a hk
  linear_combination hode + hlow

/-- Associated Laguerre shift identity `\eqref{K+L}` (`dynCoul-archiv-final.tex:1274`). -/
theorem genLaguerre_KpL_poly (K : Type*) [Field K] [CharZero K] (a : K) {k : ℕ} (hk : 1 ≤ k) :
    X * (genLaguerre K a (k - 1)).derivative.derivative -
        (C 2 * X - C (a + 1)) * (genLaguerre K a (k - 1)).derivative +
        (X - C (a + 1)) * genLaguerre K a (k - 1) +
        C (k : K) * genLaguerre K a k = 0 := by
  have hode := genLaguerre_ode K a (k - 1)
  have hraise := genLaguerre_raising_poly K a hk
  have hcast : ((k - 1 : ℕ) : K) = (k : K) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hcast] at hode
  simp only [map_add, map_sub, map_one, map_ofNat] at hode hraise ⊢
  linear_combination hode - hraise

/-! ### Real Smooth Derivative Evaluations -/

/-- First derivative evaluation of `genLaguerre ℝ a k`. -/
theorem genLaguerre_deriv_eval (a ρ : ℝ) (k : ℕ) :
    deriv (fun t : ℝ ↦ (genLaguerre ℝ a k).eval t) ρ = (genLaguerre ℝ a k).derivative.eval ρ :=
  ((genLaguerre ℝ a k).hasDerivAt ρ).deriv

/-- Second derivative evaluation of `genLaguerre ℝ a k`. -/
theorem genLaguerre_second_deriv_eval (a ρ : ℝ) (k : ℕ) :
    deriv (deriv (fun t : ℝ ↦ (genLaguerre ℝ a k).eval t)) ρ =
      (genLaguerre ℝ a k).derivative.derivative.eval ρ := by
  have hfun : deriv (fun t : ℝ ↦ (genLaguerre ℝ a k).eval t) =
      fun t : ℝ ↦ (genLaguerre ℝ a k).derivative.eval t := by
    ext t
    exact genLaguerre_deriv_eval a t k
  rw [hfun]
  exact ((genLaguerre ℝ a k).derivative.hasDerivAt ρ).deriv

/-- Real evaluation form of `\eqref{K1L}` (`dynCoul-archiv-final.tex:1280`). -/
theorem genLaguerre_K1L_eval (a ρ : ℝ) (k : ℕ) :
    ρ * deriv (deriv (fun t : ℝ ↦ (genLaguerre ℝ a k).eval t)) ρ -
        (ρ - a - 1) * deriv (fun t : ℝ ↦ (genLaguerre ℝ a k).eval t) ρ +
        (k : ℝ) * (genLaguerre ℝ a k).eval ρ = 0 := by
  have h := congrArg (eval ρ) (genLaguerre_K1L_poly ℝ a k)
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_zero] at h
  rw [genLaguerre_deriv_eval, genLaguerre_second_deriv_eval]
  linear_combination h

/-- Real evaluation form of `\eqref{K-L}` (`dynCoul-archiv-final.tex:1277`). -/
theorem genLaguerre_KmL_eval (a ρ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ρ * deriv (deriv (fun t : ℝ ↦ (genLaguerre ℝ a k).eval t)) ρ +
        (a + 1) * deriv (fun t : ℝ ↦ (genLaguerre ℝ a k).eval t) ρ +
        (a + (k : ℝ)) * (genLaguerre ℝ a (k - 1)).eval ρ = 0 := by
  have h := congrArg (eval ρ) (genLaguerre_KmL_poly ℝ a hk)
  simp only [eval_add, eval_mul, eval_X, eval_C, eval_zero] at h
  rw [genLaguerre_deriv_eval, genLaguerre_second_deriv_eval]
  exact h

/-- Real evaluation form of `\eqref{K+L}` (`dynCoul-archiv-final.tex:1274`). -/
theorem genLaguerre_KpL_eval (a ρ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ρ * deriv (deriv (fun t : ℝ ↦ (genLaguerre ℝ a (k - 1)).eval t)) ρ -
        (2 * ρ - a - 1) * deriv (fun t : ℝ ↦ (genLaguerre ℝ a (k - 1)).eval t) ρ +
        (ρ - a - 1) * (genLaguerre ℝ a (k - 1)).eval ρ +
        (k : ℝ) * (genLaguerre ℝ a k).eval ρ = 0 := by
  have h := congrArg (eval ρ) (genLaguerre_KpL_poly ℝ a hk)
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_zero] at h
  rw [genLaguerre_deriv_eval, genLaguerre_second_deriv_eval]
  linear_combination h

end

end Papers.arxiv_2603_21325
