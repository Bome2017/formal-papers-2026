module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Hallberg Szabadváry, "Betting on
   Moments: Legendre Jumper Martingales for Online Exchangeability Testing", arXiv:2606.20859
   (v2), https://arxiv.org/abs/2606.20859. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Wigner3j

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Triple Legendre Integrals and Parity-Zero Wigner $3j$ Bridge

Provides the direct bridge from triple Legendre integrals
$\frac{1}{2} \int_{-1}^1 P_{\ell_1}(x) P_{\ell_2}(x) P_{\ell_3}(x)\,dx$ to
`(SphericalHarmonic.wigner3j ℓ₁ ℓ₂ ℓ₃ 0 0 0) ^ 2` inside `namespace Papers.«arxiv-2606.20859»`
using `Legendre`, `Orthogonality`, and `Wigner3j` from `PaperLib`.
-/

public section
noncomputable section
open scoped Real Topology
namespace Papers.arxiv_2606_20859
open SphericalHarmonic

/-! ### 1. Neumann–Adams closed form and Bonnet recurrence -/

private def centralBinomReal (b : ℤ) : ℝ :=
  if b < 0 then 0 else ((2 * b.toNat).factorial : ℝ) / ((b.toNat.factorial : ℝ) ^ 2)

private lemma centralBinomReal_of_neg {b : ℤ} (hb : b < 0) : centralBinomReal b = 0 := by
  simp [centralBinomReal, hb]

private lemma centralBinomReal_natCast (k : ℕ) :
    centralBinomReal (k : ℤ) = ((2 * k).factorial : ℝ) / ((k.factorial : ℝ) ^ 2) := by
  simp [centralBinomReal]

private lemma centralBinomReal_step (b : ℤ) :
    (b : ℝ) * centralBinomReal b = 2 * (2 * (b : ℝ) - 1) * centralBinomReal (b - 1) := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [centralBinomReal_of_neg hb, centralBinomReal_of_neg (by omega), mul_zero, mul_zero]
  · simp [centralBinomReal_of_neg]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = (k : ℤ) + 1 := ⟨b.toNat - 1, by omega⟩
    rw [show ((k : ℤ) + 1) - 1 = (k : ℤ) by ring, show ((k : ℤ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by
        push_cast; rfl, centralBinomReal_natCast, centralBinomReal_natCast,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ k]
    push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      (by positivity : ((k : ℝ) + 1) ≠ 0)]; ring

/-- Neumann–Adams closed-form value for the triple Legendre integral
$\int_{-1}^1 P_{\ell_1}(x) P_{\ell_2}(x) P_{\ell_3}(x)\,dx$. -/
@[expose] def neumannAdamsVal (ℓ₁ ℓ₂ ℓ₃ : ℕ) : ℝ :=
  if IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ∧ Even (ℓ₁ + ℓ₂ + ℓ₃) then
    let g := (ℓ₁ + ℓ₂ + ℓ₃) / 2
    2 * ((((2 * g - 2 * ℓ₁).factorial * (2 * g - 2 * ℓ₂).factorial *
        (2 * g - 2 * ℓ₃).factorial : ℕ) : ℝ) / ((2 * g + 1).factorial : ℝ)) *
      ((g.factorial : ℝ) / (((g - ℓ₁).factorial * (g - ℓ₂).factorial *
        (g - ℓ₃).factorial : ℕ) : ℝ)) ^ 2
  else 0

/-- Definitional expansion of `neumannAdamsVal`. -/
theorem neumannAdamsVal_def (ℓ₁ ℓ₂ ℓ₃ : ℕ) :
    neumannAdamsVal ℓ₁ ℓ₂ ℓ₃ =
      if IsTriangleTriple ℓ₁ ℓ₂ ℓ₃ ∧ Even (ℓ₁ + ℓ₂ + ℓ₃) then
        let g := (ℓ₁ + ℓ₂ + ℓ₃) / 2
        2 * ((((2 * g - 2 * ℓ₁).factorial * (2 * g - 2 * ℓ₂).factorial *
            (2 * g - 2 * ℓ₃).factorial : ℕ) : ℝ) / ((2 * g + 1).factorial : ℝ)) *
          ((g.factorial : ℝ) / (((g - ℓ₁).factorial * (g - ℓ₂).factorial *
            (g - ℓ₃).factorial : ℕ) : ℝ)) ^ 2
      else 0 := rfl

/-- Vanishing of `neumannAdamsVal` outside the triangle selection rule. -/
@[simp] theorem neumannAdamsVal_eq_zero_of_not_isTriangleTriple {ℓ₁ ℓ₂ ℓ₃ : ℕ}
    (h : ¬ IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) : neumannAdamsVal ℓ₁ ℓ₂ ℓ₃ = 0 := by
  simp [neumannAdamsVal_def, h]

/-- Vanishing of `neumannAdamsVal` when `ℓ₁ + ℓ₂ + ℓ₃` is odd. -/
@[simp] theorem neumannAdamsVal_eq_zero_of_odd {ℓ₁ ℓ₂ ℓ₃ : ℕ}
    (hodd : Odd (ℓ₁ + ℓ₂ + ℓ₃)) : neumannAdamsVal ℓ₁ ℓ₂ ℓ₃ = 0 := by
  simp [neumannAdamsVal_def, Nat.not_even_iff_odd.mpr hodd]

private lemma neumannAdamsVal_eq_centralBinom {ℓ₁ ℓ₂ ℓ₃ g : ℕ} (hg : ℓ₁ + ℓ₂ + ℓ₃ = 2 * g) :
    neumannAdamsVal ℓ₁ ℓ₂ ℓ₃ =
      (2 * (g.factorial : ℝ) ^ 2 / ((2 * g + 1).factorial : ℝ)) *
        (centralBinomReal ((g : ℤ) - ℓ₁) * centralBinomReal ((g : ℤ) - ℓ₂) *
          centralBinomReal ((g : ℤ) - ℓ₃)) := by
  by_cases hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃
  · have htri := isTriangleTriple_iff_le_add.mp hΔ
    rw [neumannAdamsVal, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hΔ, ⟨g, by omega⟩⟩ h]
    dsimp only
    have hsub : (g : ℤ) - ℓ₁ = ((g - ℓ₁ : ℕ) : ℤ) ∧ (g : ℤ) - ℓ₂ = ((g - ℓ₂ : ℕ) : ℤ) ∧
        (g : ℤ) - ℓ₃ = ((g - ℓ₃ : ℕ) : ℤ) ∧ 2 * (g - ℓ₁) = 2 * g - 2 * ℓ₁ ∧
        2 * (g - ℓ₂) = 2 * g - 2 * ℓ₂ ∧ 2 * (g - ℓ₃) = 2 * g - 2 * ℓ₃ := by omega
    rw [show (ℓ₁ + ℓ₂ + ℓ₃) / 2 = g by omega, hsub.1, hsub.2.1, hsub.2.2.1,
      centralBinomReal_natCast, centralBinomReal_natCast, centralBinomReal_natCast,
      hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2]
    have hfnz (u : ℕ) : (u.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
    push_cast; field_simp [hfnz (g - ℓ₁), hfnz (g - ℓ₂), hfnz (g - ℓ₃), hfnz (2 * g + 1)]
  · rw [neumannAdamsVal, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hΔ]
    have hlt : g < ℓ₁ ∨ g < ℓ₂ ∨ g < ℓ₃ := by rw [isTriangleTriple_iff_le_add] at hΔ; omega
    rcases hlt with h1 | h2 | h3
    · rw [centralBinomReal_of_neg (show (g : ℤ) - ℓ₁ < 0 by omega)]; ring
    · rw [centralBinomReal_of_neg (show (g : ℤ) - ℓ₂ < 0 by omega)]; ring
    · rw [centralBinomReal_of_neg (show (g : ℤ) - ℓ₃ < 0 by omega)]; ring

private lemma choose_pair_real (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℝ) * ((n + k).choose n : ℝ) =
      ((n + k).factorial : ℝ) / ((k.factorial : ℝ) ^ 2 * ((n - k).factorial : ℝ)) := by
  have h1 := congr_arg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_factorial_mul_factorial hk)
  have h2 := congr_arg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_factorial_mul_factorial
    (by omega : n ≤ n + k))
  rw [show n + k - n = k by omega] at h2; push_cast at h1 h2; rw [eq_div_iff (by positivity)]
  linear_combination ((n + k).choose n : ℝ) * (k.factorial : ℝ) * h1 + h2

private lemma shiftedLegendre_recurrence_real (m j : ℕ) :
    ((m : ℝ) + 1) * ((m.choose (j + 1) : ℝ) * ((m + (j + 1)).choose m : ℝ)) +
        ((m : ℝ) + 2) * (((m + 2).choose (j + 1) : ℝ) *
          ((m + 2 + (j + 1)).choose (m + 2) : ℝ)) =
      (2 * (m : ℝ) + 3) * (((m + 1).choose (j + 1) : ℝ) *
          ((m + 1 + (j + 1)).choose (m + 1) : ℝ) +
        2 * (((m + 1).choose j : ℝ) * ((m + 1 + j).choose (m + 1) : ℝ))) := by
  have hf (u : ℕ) : (u.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
  rcases lt_trichotomy j m with hjm | rfl | hjm
  · rw [choose_pair_real m (j + 1) (by omega), choose_pair_real (m + 2) (j + 1) (by omega),
      choose_pair_real (m + 1) (j + 1) (by omega), choose_pair_real (m + 1) j (by omega)]
    set u := m - (j + 1); set v := m + (j + 1)
    have hi : m + 2 - (j + 1) = u + 2 ∧ m + 1 - (j + 1) = u + 1 ∧ m + 1 - j = u + 2 ∧
        m + 2 + (j + 1) = v + 2 ∧ m + 1 + (j + 1) = v + 1 ∧ m + 1 + j = v := by dsimp [u, v]; omega
    rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2, Nat.factorial_succ (u + 1),
      Nat.factorial_succ u, Nat.factorial_succ j, Nat.factorial_succ (v + 1), Nat.factorial_succ v]
    push_cast
    rw [show (m : ℝ) = u + j + 1 by exact_mod_cast (by dsimp [u]; omega : m = u + j + 1),
      show (v : ℝ) = u + 2 * j + 2 by exact_mod_cast (by dsimp [u, v]; omega : v = u + 2 * j + 2)]
    field_simp [hf u, hf j, hf v]; ring
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j), Nat.cast_zero, zero_mul, mul_zero,
      zero_add, choose_pair_real (j + 2) (j + 1) (by omega),
      choose_pair_real (j + 1) (j + 1) le_rfl, choose_pair_real (j + 1) j (by omega)]
    have hi : j + 2 - (j + 1) = 1 ∧ j + 1 - (j + 1) = 0 ∧ j + 1 - j = 1 ∧ j + 2 + (j + 1) =
        (2 * j + 2) + 1 ∧ j + 1 + (j + 1) = (2 * j + 1) + 1 ∧ j + 1 + j = 2 * j + 1 := by omega
    rw [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_succ (2 * j + 2), Nat.factorial_succ (2 * j + 1),
      Nat.factorial_succ j]; push_cast; field_simp [hf j, hf (2 * j + 1)]; ring
  · rcases eq_or_lt_of_le (show m + 1 ≤ j by omega) with rfl | hgt
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < m + 2),
        Nat.choose_eq_zero_of_lt (by omega : m + 1 < m + 2),
        choose_pair_real (m + 2) (m + 2) le_rfl, choose_pair_real (m + 1) (m + 1) le_rfl,
        Nat.sub_self, Nat.sub_self, Nat.factorial_zero]
      have hi : m + 2 + (m + 1 + 1) = (2 * m + 3) + 1 ∧ m + 1 + (m + 1) = 2 * m + 2 ∧
          2 * m + 3 = (2 * m + 2) + 1 := by omega
      rw [hi.1, hi.2.1, hi.2.2, Nat.factorial_succ (2 * m + 3), Nat.factorial_succ (2 * m + 2),
        Nat.factorial_succ (m + 1)]; push_cast; field_simp [hf (m + 1), hf (2 * m + 2)]; ring
    · simp [Nat.choose_eq_zero_of_lt (by omega : m < j + 1), Nat.choose_eq_zero_of_lt
        (by omega : m + 2 < j + 1), Nat.choose_eq_zero_of_lt (by omega : m + 1 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : m + 1 < j)]

private lemma legendre_bonnet_eval (n : ℕ) (x : ℝ) :
    ((n : ℝ) + 1) * (Polynomial.legendre (n + 1)).eval x +
        (n : ℝ) * (Polynomial.legendre (n - 1)).eval x =
      (2 * (n : ℝ) + 1) * x * (Polynomial.legendre n).eval x := by
  rcases n with _ | m
  · simp
  · have hpoly : Polynomial.C ((m + 2 : ℕ) : ℤ) * Polynomial.shiftedLegendre (m + 2) -
        Polynomial.C ((2 * m + 3 : ℕ) : ℤ) * (1 - 2 * Polynomial.X) *
          Polynomial.shiftedLegendre (m + 1) +
        Polynomial.C ((m + 1 : ℕ) : ℤ) * Polynomial.shiftedLegendre m = 0 := by
      ext k
      have hX (q : Polynomial ℤ) : (Polynomial.X * q).coeff k = if 1 ≤ k then q.coeff (k - 1)
          else 0 := by rw [← pow_one (Polynomial.X : Polynomial ℤ), Polynomial.coeff_X_pow_mul']
      simp only [sub_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_ofNat_mul, hX, Polynomial.coeff_zero]
      rcases k with _ | j
      · simp [Polynomial.coeff_shiftedLegendre]; ring
      · simp only [show 1 ≤ j + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
          Polynomial.coeff_shiftedLegendre]
        have hid : ((m + 1 : ℤ) * ((m.choose (j + 1) : ℤ) * ((m + (j + 1)).choose m : ℤ)) +
            (m + 2 : ℤ) * (((m + 2).choose (j + 1) : ℤ) *
              ((m + 2 + (j + 1)).choose (m + 2) : ℤ)) =
            (2 * (m : ℤ) + 3) * (((m + 1).choose (j + 1) : ℤ) *
              ((m + 1 + (j + 1)).choose (m + 1) : ℤ) +
              2 * (((m + 1).choose j : ℤ) * ((m + 1 + j).choose (m + 1) : ℤ)))) := by
          exact_mod_cast shiftedLegendre_recurrence_real m j
        push_cast; rw [pow_succ (-1 : ℤ) j]; linear_combination -((-1 : ℤ) ^ j * hid)
    have h := congr_arg (Polynomial.aeval ((1 - x) / 2)) hpoly
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_natCast, Polynomial.aeval_X,
      map_zero, ← Polynomial.legendre_eval] at h
    rw [show 1 - 2 * ((1 - x) / 2) = x by ring] at h; push_cast at h ⊢; linear_combination h

private lemma centralBinom_bonnet_step (a₁ a₂ a₃ : ℤ) :
    let g : ℝ := (a₁ : ℝ) + a₂ + a₃; let n : ℝ := (a₂ : ℝ) + a₃ - 1; let l₃ : ℝ := (a₁ : ℝ) + a₂
    g * ((n + 1) * (2 * l₃ + 1) *
          (centralBinomReal a₁ * centralBinomReal a₂ * centralBinomReal a₃) -
        (l₃ + 1) * (2 * n + 1) *
          (centralBinomReal (a₁ + 1) * centralBinomReal a₂ * centralBinomReal (a₃ - 1))) =
      2 * (2 * g + 1) * (l₃ * (2 * n + 1) *
          (centralBinomReal a₁ * centralBinomReal (a₂ - 1) * centralBinomReal a₃) -
        n * (2 * l₃ + 1) *
          (centralBinomReal (a₁ + 1) * centralBinomReal (a₂ - 1) * centralBinomReal (a₃ - 1))) := by
  intro g n l₃; have hs1 := centralBinomReal_step (a₁ + 1)
  have hs2 := centralBinomReal_step a₂; have hs3 := centralBinomReal_step a₃
  rw [show a₁ + 1 - 1 = a₁ by ring, Int.cast_add, Int.cast_one] at hs1
  set K₁ := centralBinomReal a₁; set K₁p := centralBinomReal (a₁ + 1)
  set K₂ := centralBinomReal a₂; set K₂m := centralBinomReal (a₂ - 1)
  set K₃ := centralBinomReal a₃; set K₃m := centralBinomReal (a₃ - 1)
  let q₁ : ℝ := 8 * n * ((a₁ : ℝ) + 1) + 4 * n * (2 * a₂ - 1) + 4 * n * (2 * n + 1) -
    2 * (2 * n + 1) * (2 * a₂ - 1)
  let q₃ : ℝ := 2 * (2 * l₃ + 1) * (2 * a₂ - 1) - 4 * l₃ * (2 * l₃ + 1) -
    4 * l₃ * (2 * a₂ - 1) - 8 * l₃ * a₃
  dsimp only [g, n, l₃, q₁, q₃] at hs1 hs2 hs3 ⊢
  linear_combination
    (-((a₁ : ℝ) + a₂ + a₃) * (2 * ((a₂ : ℝ) + a₃ - 1) + 1) * K₂ * K₃m + q₁ * K₂m * K₃m) * hs1 +
    (((a₁ : ℝ) + a₂ + a₃) * (2 * ((a₁ : ℝ) + a₂) + 1) * K₁ * K₃ -
      ((a₁ : ℝ) + a₂ + a₃) * (2 * ((a₂ : ℝ) + a₃ - 1) + 1) * K₁p * K₃m +
      8 * ((a₁ : ℝ) + a₂ + a₃) * ((a₃ : ℝ) - a₁ - 1) * K₁ * K₃m) * hs2 +
    (((a₁ : ℝ) + a₂ + a₃) * (2 * ((a₁ : ℝ) + a₂) + 1) * K₁ * K₂ + q₃ * K₁ * K₂m) * hs3

private lemma neumannAdamsVal_bonnet (n ℓ₂ ℓ₃ : ℕ) :
    ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * neumannAdamsVal (n + 1) ℓ₂ ℓ₃ +
        (n : ℝ) / (2 * (n : ℝ) + 1) * neumannAdamsVal (n - 1) ℓ₂ ℓ₃ =
      ((ℓ₃ : ℝ) + 1) / (2 * (ℓ₃ : ℝ) + 1) * neumannAdamsVal n ℓ₂ (ℓ₃ + 1) +
        (ℓ₃ : ℝ) / (2 * (ℓ₃ : ℝ) + 1) * neumannAdamsVal n ℓ₂ (ℓ₃ - 1) := by
  rcases Nat.even_or_odd (n + 1 + ℓ₂ + ℓ₃) with ⟨g, hg⟩ | hodd
  · obtain ⟨g', rfl⟩ : ∃ g' : ℕ, g = g' + 1 := ⟨g - 1, by omega⟩
    have ht2 : (n : ℝ) * neumannAdamsVal (n - 1) ℓ₂ ℓ₃ = (n : ℝ) * ((2 * (g'.factorial : ℝ) ^ 2 /
        ((2 * g' + 1).factorial : ℝ)) * (centralBinomReal ((g' : ℤ) + 2 - ((n + 1 : ℕ) : ℤ)) *
          centralBinomReal ((g' : ℤ) - ℓ₂) * centralBinomReal ((g' : ℤ) - ℓ₃))) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
      · rw [neumannAdamsVal_eq_centralBinom (ℓ₁ := n - 1) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃) (g := g')
          (by omega), show (g' : ℤ) + 2 - ((n + 1 : ℕ) : ℤ) = (g' : ℤ) - ((n - 1 : ℕ) : ℤ) by omega]
    have ht4 : (ℓ₃ : ℝ) * neumannAdamsVal n ℓ₂ (ℓ₃ - 1) = (ℓ₃ : ℝ) * ((2 * (g'.factorial : ℝ) ^ 2 /
        ((2 * g' + 1).factorial : ℝ)) * (centralBinomReal ((g' : ℤ) + 1 - ((n + 1 : ℕ) : ℤ)) *
          centralBinomReal ((g' : ℤ) - ℓ₂) * centralBinomReal ((g' : ℤ) + 1 - ℓ₃))) := by
      rcases Nat.eq_zero_or_pos ℓ₃ with rfl | hℓ₃; · simp
      · rw [neumannAdamsVal_eq_centralBinom (ℓ₁ := n) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃ - 1) (g := g')
          (by omega), show (g' : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) = (g' : ℤ) - n by omega,
          show (g' : ℤ) + 1 - ℓ₃ = (g' : ℤ) - ((ℓ₃ - 1 : ℕ) : ℤ) by omega]
    set a₁ : ℤ := ((g' + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)
    set a₂ : ℤ := ((g' + 1 : ℕ) : ℤ) - ℓ₂; set a₃ : ℤ := ((g' + 1 : ℕ) : ℤ) - ℓ₃
    have hstep := centralBinom_bonnet_step a₁ a₂ a₃; dsimp only at hstep
    have hc : (a₁ : ℝ) + a₂ + a₃ = g' + 1 ∧ (a₂ : ℝ) + a₃ - 1 = n ∧ (a₁ : ℝ) + a₂ = ℓ₃ :=
      ⟨by exact_mod_cast (by dsimp [a₁, a₂, a₃]; omega : a₁ + a₂ + a₃ = (g' : ℤ) + 1),
       by exact_mod_cast (by dsimp [a₂, a₃]; omega : a₂ + a₃ - 1 = (n : ℤ)),
       by exact_mod_cast (by dsimp [a₁, a₂]; omega : a₁ + a₂ = (ℓ₃ : ℤ))⟩
    rw [hc.1, hc.2.1, hc.2.2] at hstep
    set P₀ := 2 * (g'.factorial : ℝ) ^ 2 / ((2 * g' + 1).factorial : ℝ)
    have hpref' : 2 * (2 * ((g' : ℝ) + 1) + 1) * (2 * (((g' + 1).factorial : ℝ) ^ 2) /
        ((2 * (g' + 1) + 1).factorial : ℝ)) = ((g' : ℝ) + 1) * P₀ := by
      dsimp only [P₀]; rw [Nat.factorial_succ, show 2 * (g' + 1) + 1 = (2 * g' + 1) + 2 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * g' + 1))]; ring
    have hi : ((g' + 1 : ℕ) : ℤ) - n = a₁ + 1 ∧ ((g' + 1 : ℕ) : ℤ) - ((ℓ₃ + 1 : ℕ) : ℤ) = a₃ - 1 ∧
        (g' : ℤ) + 2 - ((n + 1 : ℕ) : ℤ) = a₁ + 1 ∧ (g' : ℤ) - ℓ₂ = a₂ - 1 ∧
        (g' : ℤ) - ℓ₃ = a₃ - 1 ∧ (g' : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) = a₁ ∧
        (g' : ℤ) + 1 - ℓ₃ = a₃ := by dsimp [a₁, a₂, a₃]; omega
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      ← add_div, div_eq_div_iff (by positivity) (by positivity),
      neumannAdamsVal_eq_centralBinom (ℓ₁ := n + 1) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃) (g := g' + 1) (by omega),
      neumannAdamsVal_eq_centralBinom (ℓ₁ := n) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃ + 1) (g := g' + 1) (by omega),
      ht2, ht4, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2]
    exact mul_left_cancel₀ (by positivity : 2 * (2 * ((g' : ℝ) + 1) + 1) ≠ 0) (by
      linear_combination (((n : ℝ) + 1) * (2 * ℓ₃ + 1) * (centralBinomReal a₁ *
          centralBinomReal a₂ * centralBinomReal a₃) - ((ℓ₃ : ℝ) + 1) * (2 * n + 1) *
          (centralBinomReal (a₁ + 1) * centralBinomReal a₂ * centralBinomReal (a₃ - 1))) *
        hpref' + P₀ * hstep)
  · have ho3 : Odd (n + ℓ₂ + (ℓ₃ + 1)) := by rwa [show n + ℓ₂ + (ℓ₃ + 1) = n + 1 + ℓ₂ + ℓ₃ by omega]
    have z2 : (n : ℝ) / (2 * (n : ℝ) + 1) * neumannAdamsVal (n - 1) ℓ₂ ℓ₃ = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
      · rcases hodd with ⟨k, hk⟩
        simp [neumannAdamsVal_eq_zero_of_odd (⟨k - 1, by omega⟩ : Odd (n - 1 + ℓ₂ + ℓ₃))]
    have z4 : (ℓ₃ : ℝ) / (2 * (ℓ₃ : ℝ) + 1) * neumannAdamsVal n ℓ₂ (ℓ₃ - 1) = 0 := by
      rcases Nat.eq_zero_or_pos ℓ₃ with rfl | hℓ₃; · simp
      · rcases hodd with ⟨k, hk⟩
        simp [neumannAdamsVal_eq_zero_of_odd (⟨k - 1, by omega⟩ : Odd (n + ℓ₂ + (ℓ₃ - 1)))]
    rw [neumannAdamsVal_eq_zero_of_odd hodd, neumannAdamsVal_eq_zero_of_odd ho3, z2, z4]; ring

private lemma continuous_poly_eval (p : Polynomial ℝ) : Continuous fun x ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

/-- **Neumann–Adams Triple Legendre Integral Theorem**:
$\int_{-1}^1 P_{\ell_1}(x) P_{\ell_2}(x) P_{\ell_3}(x)\,dx =
  \mathrm{neumannAdamsVal}(\ell_1, \ell_2, \ell_3)$. -/
theorem integral_three_legendre_eq (ℓ₁ ℓ₂ ℓ₃ : ℕ) :
    ∫ x in (-1 : ℝ)..1, (Polynomial.legendre ℓ₁).eval x * (Polynomial.legendre ℓ₂).eval x *
        (Polynomial.legendre ℓ₃).eval x =
      neumannAdamsVal ℓ₁ ℓ₂ ℓ₃ := by
  induction ℓ₁ using Nat.strong_induction_on generalizing ℓ₂ ℓ₃ with
  | ind k ih =>
    rcases k with _ | n
    · simp only [Polynomial.legendre_zero, Polynomial.eval_one, one_mul]
      rw [show (fun x ↦ (Polynomial.legendre ℓ₂).eval x * (Polynomial.legendre ℓ₃).eval x) =
          fun x ↦ Real.assocLegendre ℓ₂ 0 x * Real.assocLegendre ℓ₃ 0 x by ext x; simp]
      by_cases h23 : ℓ₂ = ℓ₃
      · subst h23
        rw [integral_assocLegendre_mul_assocLegendre_self (by simp), neumannAdamsVal,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨by simp, ⟨ℓ₂, by omega⟩⟩ h]
        dsimp only; simp only [zero_add, show (ℓ₂ + ℓ₂) / 2 = ℓ₂ by omega, mul_zero,
          Nat.sub_zero, Nat.sub_self, Nat.factorial_zero, mul_one, add_zero, sub_zero,
          Int.toNat_natCast, show ((2 * ℓ₂ + 1).factorial : ℝ) = (2 * (ℓ₂ : ℝ) + 1) *
            ((2 * ℓ₂).factorial : ℝ) by rw [Nat.factorial_succ]; push_cast; ring]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ₂),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * ℓ₂))]
      · rw [integral_assocLegendre_mul_assocLegendre_eq_zero_of_ne 0 h23, neumannAdamsVal,
          ite_eq_right_iff.mpr fun h ↦ absurd ((isTriangleTriple_zero_left ℓ₂ ℓ₃).mp h.1) h23]
    · let I (a b c : ℕ) : ℝ := ∫ x in (-1 : ℝ)..1,
          (Polynomial.legendre a).eval x * (Polynomial.legendre b).eval x *
            (Polynomial.legendre c).eval x
      have hcont (a b c : ℕ) : IntervalIntegrable (fun x : ℝ ↦ (Polynomial.legendre a).eval x *
          (Polynomial.legendre b).eval x * (Polynomial.legendre c).eval x)
          MeasureTheory.volume (-1) 1 :=
        (((continuous_poly_eval (Polynomial.legendre a)).mul (continuous_poly_eval _)).mul
          (continuous_poly_eval _)).intervalIntegrable _ _
      have hrec : ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * I (n + 1) ℓ₂ ℓ₃ +
            (n : ℝ) / (2 * (n : ℝ) + 1) * I (n - 1) ℓ₂ ℓ₃ =
          ((ℓ₃ : ℝ) + 1) / (2 * (ℓ₃ : ℝ) + 1) * I n ℓ₂ (ℓ₃ + 1) +
            (ℓ₃ : ℝ) / (2 * (ℓ₃ : ℝ) + 1) * I n ℓ₂ (ℓ₃ - 1) := by
        dsimp only [I]
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((hcont _ _ _).const_mul _) ((hcont _ _ _).const_mul _),
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((hcont _ _ _).const_mul _) ((hcont _ _ _).const_mul _)]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have hbon (m : ℕ) : ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) *
            (Polynomial.legendre (m + 1)).eval x + (m : ℝ) / (2 * (m : ℝ) + 1) *
              (Polynomial.legendre (m - 1)).eval x = x * (Polynomial.legendre m).eval x := by
          have hb := legendre_bonnet_eval m x
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff (by positivity)]
          linarith
        linear_combination (Polynomial.legendre ℓ₂).eval x * (Polynomial.legendre ℓ₃).eval x *
          hbon n - (Polynomial.legendre n).eval x * (Polynomial.legendre ℓ₂).eval x * hbon ℓ₃
      dsimp only [I] at hrec
      rw [ih (n - 1) (by omega) ℓ₂ ℓ₃, ih n (by omega) ℓ₂ (ℓ₃ + 1),
        ih n (by omega) ℓ₂ (ℓ₃ - 1)] at hrec
      have hcf := neumannAdamsVal_bonnet n ℓ₂ ℓ₃
      exact mul_left_cancel₀ (by positivity : ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) ≠ 0)
        (by linarith [hrec, hcf])

/-! ### 2. Polar triple integral ladder and corner evaluation -/

private def polarFactor (n : ℕ) (m : ℤ) (φ : ℝ) : ℝ :=
  normFactor n m * Real.assocLegendre n m (Real.cos φ)

private lemma continuous_polarFactor (n : ℕ) (m : ℤ) : Continuous (polarFactor n m) := by
  rw [show polarFactor n m = fun φ ↦ (sphericalHarmonic n m 0 φ).re by
    ext φ; simp [polarFactor, sphericalHarmonic_def]]
  exact Complex.continuous_re.comp (continuous_sphericalHarmonic_phi n m 0)

private lemma polarFactor_neg_order (n : ℕ) (m : ℤ) (φ : ℝ) :
    polarFactor n (-m) φ = (-1 : ℝ) ^ m * polarFactor n m φ := by
  have h := congr_arg Complex.re (star_sphericalHarmonic_neg n m 0 φ)
  have h0 (k : ℤ) : (sphericalHarmonic n k 0 φ).re = polarFactor n k φ := by
    simp [sphericalHarmonic_def, polarFactor]
  have hstar : (star (sphericalHarmonic n (-m) 0 φ)).re = (sphericalHarmonic n (-m) 0 φ).re :=
    Complex.conj_re _
  rw [hstar, h0, show ((-1 : ℂ) ^ m * sphericalHarmonic n m 0 φ).re =
      (-1 : ℝ) ^ m * (sphericalHarmonic n m 0 φ).re by
    rw [show (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero], h0] at h
  exact h

private lemma hasDerivAt_polarFactor {n : ℕ} {m : ℤ} (hm : -(n : ℤ) ≤ m) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 π) :
    HasDerivAt (polarFactor n m) ((m : ℝ) * (Real.cos φ / Real.sin φ) * polarFactor n m φ +
      ladderRaiseCoeff n m * polarFactor n (m + 1) φ) φ := by
  have h := hasDerivAt_sphericalHarmonicRe_phi hm 0 hφ
  rw [show (fun t ↦ sphericalHarmonicRe n m 0 t) = polarFactor n m by
    ext t; simp [sphericalHarmonicRe_eq, polarFactor]] at h
  refine h.congr_deriv ?_
  simp only [sphericalHarmonicRe_eq, sphericalHarmonicIm_eq, polarFactor, ladderRaiseCoeff_def,
    mul_zero, Real.cos_zero, Real.sin_zero, mul_one, one_mul, add_zero]

private def polarTripleIntegral (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ) : ℝ :=
  2 * π * ∫ φ in (0 : ℝ)..π,
    polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ m₂ φ * polarFactor ℓ₃ m₃ φ * Real.sin φ

private lemma polarTripleIntegral_eq_zero_of_out (ℓ₁ ℓ₂ ℓ₃ : ℕ) (m₁ m₂ m₃ : ℤ)
    (h : (ℓ₁ : ℤ) < |m₁| ∨ (ℓ₂ : ℤ) < |m₂| ∨ (ℓ₃ : ℤ) < |m₃|) :
    polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ = 0 := by
  rcases h with h1 | h2 | h3 <;>
    simp [polarTripleIntegral, polarFactor, normFactor_def, not_le.mpr ‹_›]

private lemma polarTripleIntegral_neg (ℓ₁ ℓ₂ ℓ₃ : ℕ) {m₁ m₂ m₃ : ℤ} (hsum : m₁ + m₂ + m₃ = 0) :
    polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ (-m₁) (-m₂) (-m₃) =
      polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ := by
  dsimp only [polarTripleIntegral]; congr 1; refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [polarFactor_neg_order, polarFactor_neg_order, polarFactor_neg_order]
  have hpow : (-1 : ℝ) ^ m₁ * (-1 : ℝ) ^ m₂ * (-1 : ℝ) ^ m₃ = 1 := by
    rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), hsum, zpow_zero]
  linear_combination polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ m₂ φ * polarFactor ℓ₃ m₃ φ *
    Real.sin φ * hpow

private lemma polarTripleIntegral_raising {ℓ₁ ℓ₂ ℓ₃ : ℕ} {m₁ m₂ m₃ : ℤ}
    (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) (hm₃ : |m₃| ≤ (ℓ₃ : ℤ))
    (hsum : m₁ + m₂ + m₃ = -1) :
    ladderRaiseCoeff ℓ₁ m₁ * polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ (m₁ + 1) m₂ m₃ +
      ladderRaiseCoeff ℓ₂ m₂ * polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ (m₂ + 1) m₃ +
      ladderRaiseCoeff ℓ₃ m₃ * polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ m₂ (m₃ + 1) = 0 := by
  let G : ℝ → ℝ := fun φ ↦
    Real.sin φ * polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ m₂ φ * polarFactor ℓ₃ m₃ φ
  let term : ℝ → ℤ → ℤ → ℤ → ℝ → ℝ := fun r a b c φ ↦
    r * (polarFactor ℓ₁ a φ * polarFactor ℓ₂ b φ * polarFactor ℓ₃ c φ * Real.sin φ)
  let G' : ℝ → ℝ := fun φ ↦ term (ladderRaiseCoeff ℓ₁ m₁) (m₁ + 1) m₂ m₃ φ +
    term (ladderRaiseCoeff ℓ₂ m₂) m₁ (m₂ + 1) m₃ φ + term (ladderRaiseCoeff ℓ₃ m₃) m₁ m₂ (m₃ + 1) φ
  have hi (r : ℝ) (a b c : ℤ) : IntervalIntegrable (term r a b c) MeasureTheory.volume 0 π :=
    (continuous_const.mul ((((continuous_polarFactor ℓ₁ a).mul (continuous_polarFactor ℓ₂ b)).mul
      (continuous_polarFactor ℓ₃ c)).mul Real.continuous_sin)).intervalIntegrable _ _
  have hG : Continuous G := (((Real.continuous_sin.mul (continuous_polarFactor ℓ₁ m₁)).mul
    (continuous_polarFactor ℓ₂ m₂)).mul (continuous_polarFactor ℓ₃ m₃))
  have hderiv : ∀ φ ∈ Set.Ioo (0 : ℝ) π, HasDerivAt G (G' φ) φ := by
    intro φ hφ
    refine (((Real.hasDerivAt_sin φ).mul (hasDerivAt_polarFactor (abs_le.mp hm₁).1 hφ)).mul
      (hasDerivAt_polarFactor (abs_le.mp hm₂).1 hφ)).mul
      (hasDerivAt_polarFactor (abs_le.mp hm₃).1 hφ) |>.congr_deriv ?_
    dsimp only [G', term, Pi.mul_apply]
    have hsumR : (1 : ℝ) + m₁ + m₂ + m₃ = 0 := by exact_mod_cast (by omega : 1 + m₁ + m₂ + m₃ = 0)
    field_simp [(Real.sin_pos_of_mem_Ioo hφ).ne']
    linear_combination Real.cos φ * polarFactor ℓ₁ m₁ φ * polarFactor ℓ₂ m₂ φ *
      polarFactor ℓ₃ m₃ φ * hsumR
  have h12 : IntervalIntegrable (fun φ ↦ term (ladderRaiseCoeff ℓ₁ m₁) (m₁ + 1) m₂ m₃ φ +
      term (ladderRaiseCoeff ℓ₂ m₂) m₁ (m₂ + 1) m₃ φ) MeasureTheory.volume 0 π :=
    (hi _ _ _ _).add (hi _ _ _ _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
    hG.continuousOn hderiv (h12.add (hi _ _ _ _))
  rw [show G π = 0 by simp [G], show G 0 = 0 by simp [G], sub_self,
    show ∫ φ in (0 : ℝ)..π, G' φ =
        (∫ φ in (0 : ℝ)..π, term (ladderRaiseCoeff ℓ₁ m₁) (m₁ + 1) m₂ m₃ φ) +
        (∫ φ in (0 : ℝ)..π, term (ladderRaiseCoeff ℓ₂ m₂) m₁ (m₂ + 1) m₃ φ) +
        (∫ φ in (0 : ℝ)..π, term (ladderRaiseCoeff ℓ₃ m₃) m₁ m₂ (m₃ + 1) φ) by
      rw [← intervalIntegral.integral_add (hi _ _ _ _) (hi _ _ _ _),
        ← intervalIntegral.integral_add h12 (hi _ _ _ _)]] at hftc
  simp only [term, intervalIntegral.integral_const_mul] at hftc
  dsimp only [polarTripleIntegral]; linear_combination 2 * π * hftc

private lemma polarTripleIntegral_lowering {ℓ₁ ℓ₂ ℓ₃ : ℕ} {m₁ m₂ m₃ : ℤ}
    (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) (hm₃ : |m₃| ≤ (ℓ₃ : ℤ))
    (hsum : m₁ + m₂ + m₃ = 1) :
    ladderLowerCoeff ℓ₁ m₁ * polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ (m₁ - 1) m₂ m₃ +
      ladderLowerCoeff ℓ₂ m₂ * polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ (m₂ - 1) m₃ +
      ladderLowerCoeff ℓ₃ m₃ * polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ m₂ (m₃ - 1) = 0 := by
  have hr := polarTripleIntegral_raising (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃) (m₁ := -m₁)
    (m₂ := -m₂) (m₃ := -m₃) (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith)
  rwa [ladderRaiseCoeff_neg, ladderRaiseCoeff_neg, ladderRaiseCoeff_neg,
    show -m₁ + 1 = -(m₁ - 1) by ring, show -m₂ + 1 = -(m₂ - 1) by ring,
    show -m₃ + 1 = -(m₃ - 1) by ring, polarTripleIntegral_neg ℓ₁ ℓ₂ ℓ₃ (by linarith),
    polarTripleIntegral_neg ℓ₁ ℓ₂ ℓ₃ (by linarith),
    polarTripleIntegral_neg ℓ₁ ℓ₂ ℓ₃ (by linarith)] at hr

private def rodriguesMoment (N m k : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ N *
    ((Polynomial.derivative^[k]) (Polynomial.legendre m)).eval x

private lemma rodriguesMoment_recurrence (N m k : ℕ) :
    ((N : ℝ) - (k : ℝ)) * rodriguesMoment (N + 1) m (k + 2) =
      -((N : ℝ) + 1) * ((m : ℝ) - (k : ℝ)) * ((m : ℝ) + (k : ℝ) + 1) * rodriguesMoment N m k := by
  let p1 := (Polynomial.derivative^[k + 1]) (Polynomial.legendre m)
  let p2 := (Polynomial.derivative^[k + 2]) (Polynomial.legendre m)
  let p0 := (Polynomial.derivative^[k]) (Polynomial.legendre m)
  let w : ℝ → ℝ := fun x ↦ (1 - x ^ 2) ^ (N + 1) * p1.eval x
  have h1s (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (N + 1))
      (((N + 1 : ℕ) : ℝ) * (1 - x ^ 2) ^ N * (-2 * x)) x := by
    have hb : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
      refine ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv ?_; simp
    refine ((hasDerivAt_pow (N + 1) (1 - x ^ 2)).comp x hb).congr_deriv ?_; simp
  have hw_deriv (x : ℝ) : HasDerivAt w ((1 - x ^ 2) ^ (N + 1) * p2.eval x -
      2 * ((N : ℝ) + 1) * x * (1 - x ^ 2) ^ N * p1.eval x) x := by
    have hp1 : HasDerivAt (fun t ↦ p1.eval t) (p2.eval x) x := by
      simpa [p1, p2, ← Function.iterate_succ_apply' Polynomial.derivative] using p1.hasDerivAt x
    refine ((h1s x).mul hp1).congr_deriv ?_; push_cast; ring
  have hcp (a : ℕ) (p : Polynomial ℝ) : Continuous fun x : ℝ ↦ (1 - x ^ 2) ^ a * p.eval x :=
    ((continuous_const.sub (continuous_id.pow 2)).pow a).mul (continuous_poly_eval p)
  have hc1 := hcp (N + 1) p2; have hc0 := (hcp N p0).const_mul (((m : ℝ) - k) * (m + k + 1))
  have hc2 : Continuous fun x : ℝ ↦ 2 * ((N : ℝ) + 1) * x * (1 - x ^ 2) ^ N * p1.eval x :=
    (((continuous_const.mul continuous_id).mul
      ((continuous_const.sub (continuous_id.pow 2)).pow N)).mul (continuous_poly_eval p1))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (fun x _ ↦ hw_deriv x) ((hc1.sub hc2).intervalIntegrable _ _)
  rw [show w 1 = 0 by simp [w], show w (-1) = 0 by simp [w], sub_self,
    intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)] at hftc
  have hode_int : ∫ x in (-1 : ℝ)..1, (((k : ℝ) + 1) * (2 * ((N : ℝ) + 1) * x *
      (1 - x ^ 2) ^ N * p1.eval x)) = ((N : ℝ) + 1) * (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (N + 1) *
      p2.eval x) + ((N : ℝ) + 1) * (((m : ℝ) - k) * (m + k + 1) * ∫ x in (-1 : ℝ)..1,
      (1 - x ^ 2) ^ N * p0.eval x) := by
    rw [← intervalIntegral.integral_const_mul ((N : ℝ) + 1),
      ← intervalIntegral.integral_const_mul (((m : ℝ) - k) * (m + k + 1)),
      ← intervalIntegral.integral_const_mul ((N : ℝ) + 1), ← intervalIntegral.integral_add
        (hc1.const_mul _ |>.intervalIntegrable _ _) (hc0.const_mul _ |>.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hode := Polynomial.iterate_derivative_legendre_eval_ode m k x
    dsimp only [p0, p1, p2]; rw [pow_succ (1 - x ^ 2) N]
    linear_combination -((N : ℝ) + 1) * (1 - x ^ 2) ^ N * hode
  rw [intervalIntegral.integral_const_mul] at hode_int
  dsimp only [rodriguesMoment, p0, p2] at hftc hode_int ⊢
  linear_combination -((k : ℝ) + 1) * hftc - hode_int

private lemma iterate_derivative_legendre_top (n : ℕ) :
    (Polynomial.derivative^[n]) (Polynomial.legendre n) =
      Polynomial.C (((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ))) := by
  have hdeg : ((Polynomial.derivative^[n]) (Polynomial.legendre n)).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (by
      have h := Polynomial.natDegree_iterate_derivative (Polynomial.legendre n) n
      rwa [Polynomial.natDegree_legendre, Nat.sub_self] at h)
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.coeff_iterate_derivative, zero_add]
  have hmap_deg : ((Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ)).natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℝ)),
      Polynomial.natDegree_shiftedLegendre]
  let q : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
  have hlin : q = Polynomial.C (-1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ) := by
    dsimp [q]; rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Polynomial.C_neg]; ring
  have hq_deg : q.natDegree = 1 := by
    rw [hlin, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (by norm_num)]
  have hq_lc : q.leadingCoeff = -1 / 2 := by
    rw [Polynomial.leadingCoeff, hq_deg, hlin, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C]; norm_num
  have hlc : (Polynomial.legendre n).coeff n = ((2 * n).choose n : ℝ) / (2 : ℝ) ^ n := by
    rw [show (Polynomial.legendre n).coeff n = (Polynomial.legendre n).leadingCoeff by
        rw [Polynomial.leadingCoeff, Polynomial.natDegree_legendre], Polynomial.legendre_def,
      Polynomial.leadingCoeff_comp (by rw [hq_deg]; exact Nat.one_ne_zero), hmap_deg, hq_lc,
      Polynomial.leadingCoeff, hmap_deg, Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre]
    simp only [Nat.choose_self, show n + n = 2 * n by omega, Nat.cast_one, mul_one, map_mul,
      map_pow, map_neg, map_one, map_natCast]
    rw [mul_comm ((-1 : ℝ) ^ n), mul_assoc, show (-1 : ℝ) ^ n * (-1 / 2 : ℝ) ^ n =
      (1 / 2 : ℝ) ^ n by rw [← mul_pow]; congr 1; ring, one_div, inv_pow, div_eq_mul_inv]
  rw [hlc, Nat.descFactorial_self, nsmul_eq_mul]
  have hch := congr_arg (Nat.cast : ℕ → ℝ)
    (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n))
  rw [show 2 * n - n = n by omega] at hch; push_cast at hch
  congr 1; rw [← hch]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

private lemma integral_one_sub_sq_pow_eq (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n =
      (2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 2 / ((2 * n + 1).factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.factorial]; norm_num
  · have horth := integral_assocLegendre_mul_assocLegendre_self (n := n) (m := (n : ℤ)) (by simp)
    rw [show ((n : ℤ) + (n : ℤ)).toNat = 2 * n by omega, show ((n : ℤ) - (n : ℤ)).toNat = 0 by
      omega, Nat.factorial_zero, Nat.cast_one, div_one] at horth
    let C : ℝ := (((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ))) ^ 2
    have hcongr : ∫ x in (-1 : ℝ)..1, Real.assocLegendre n (n : ℤ) x *
        Real.assocLegendre n (n : ℤ) x = C * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      rw [Real.assocLegendre_natCast, iterate_derivative_legendre_top n, Polynomial.eval_C]
      have hrpow : (1 - x ^ 2) ^ ((n : ℝ) / 2) * (1 - x ^ 2) ^ ((n : ℝ) / 2) = (1 - x ^ 2) ^ n := by
        rw [← Real.rpow_add' hnn (by positivity : (n : ℝ) / 2 + (n : ℝ) / 2 ≠ 0),
          show (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) by ring, Real.rpow_natCast]
      have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      dsimp only [C]; linear_combination C * ((1 - x ^ 2) ^ ((n : ℝ) / 2) *
        (1 - x ^ 2) ^ ((n : ℝ) / 2) * hsign + hrpow)
    rw [hcongr] at horth; apply mul_left_cancel₀ (by dsimp [C]; positivity : C ≠ 0)
    rw [horth, show ((2 * n + 1).factorial : ℝ) = (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) by
        rw [Nat.factorial_succ]; push_cast; ring,
      show (2 : ℝ) ^ (2 * n + 1) = 2 * ((2 : ℝ) ^ n) ^ 2 by
        rw [pow_succ, mul_comm 2 n, pow_mul, mul_comm]]
    dsimp [C]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

private lemma rodriguesMoment_corner_closed_form (m a₂ r : ℕ) (hr : 2 * r ≤ m) :
    rodriguesMoment (m - r + a₂) m (m - 2 * r) =
      (-1 : ℝ) ^ r * (2 : ℝ) ^ (m + 2 * a₂ + 1) *
        (((m - r + a₂).factorial * (a₂ + r).factorial * (m + a₂).factorial *
          (2 * m - 2 * r).factorial : ℕ) : ℝ) /
        (((m - r).factorial * a₂.factorial * r.factorial *
          (2 * (m + a₂) + 1).factorial : ℕ) : ℝ) := by
  have hfnz (u : ℕ) : (u.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
  induction r with
  | zero =>
    simp only [mul_zero, Nat.sub_zero, add_zero, pow_zero, one_mul, Nat.factorial_zero]
    rw [rodriguesMoment, iterate_derivative_legendre_top m]
    simp only [Polynomial.eval_C, mul_comm _ (((2 * m).factorial : ℝ) / _),
      intervalIntegral.integral_const_mul, integral_one_sub_sq_pow_eq (m + a₂)]
    rw [show 2 * (m + a₂) + 1 = m + (m + 2 * a₂ + 1) by omega, pow_add (2 : ℝ) m]
    push_cast; field_simp [hfnz m, hfnz a₂, hfnz (2 * (m + a₂) + 1)]
  | succ s ih =>
    have ihs := ih (by omega); set N' := m - (s + 1) + a₂; set k' := m - 2 * (s + 1)
    have hrec := rodriguesMoment_recurrence N' m k'
    have hkN : (N' : ℝ) - k' = ((a₂ + s + 1 : ℕ) : ℝ) ∧ (N' : ℝ) + 1 = ((m - s + a₂ : ℕ) : ℝ) ∧
        (m : ℝ) - k' = 2 * ((s + 1 : ℕ) : ℝ) ∧ (m : ℝ) + k' + 1 = ((2 * m - 2 * s - 1 : ℕ) : ℝ) :=
      ⟨by exact_mod_cast (by dsimp [N', k']; omega : (N' : ℤ) - k' = (a₂ + s + 1 : ℕ)),
       by exact_mod_cast (by dsimp [N']; omega : (N' : ℤ) + 1 = (m - s + a₂ : ℕ)),
       by exact_mod_cast (by dsimp [k']; omega : (m : ℤ) - k' = 2 * ((s + 1 : ℕ) : ℤ)),
       by exact_mod_cast (by dsimp [k']; omega : (m : ℤ) + k' + 1 = (2 * m - 2 * s - 1 : ℕ))⟩
    rw [show N' + 1 = m - s + a₂ by dsimp [N']; omega,
      show k' + 2 = m - 2 * s by dsimp [k']; omega,
      ihs, hkN.1, hkN.2.1, hkN.2.2.1, hkN.2.2.2] at hrec
    have hfac (a b : ℕ) (h : b = a + 1) : (b.factorial : ℝ) = (b : ℝ) * (a.factorial : ℝ) := by
      subst h; rw [Nat.factorial_succ]; push_cast; ring
    have hf4 : ((2 * m - 2 * s).factorial : ℝ) = 2 * ((m - s : ℕ) : ℝ) *
        ((2 * m - 2 * s - 1 : ℕ) : ℝ) * ((2 * m - 2 * (s + 1)).factorial : ℝ) := by
      exact_mod_cast (by
        set u := 2 * m - 2 * (s + 1)
        have h1 : 2 * m - 2 * s = (u + 1) + 1 ∧ (2 * m - 2 * s - 1) + 1 = 2 * (m - s) ∧
            u + 1 = 2 * m - 2 * s - 1 := by dsimp [u]; omega
        conv_lhs => rw [h1.1, Nat.factorial_succ (u + 1), Nat.factorial_succ u, h1.2.2, h1.2.1]
        ring : (2 * m - 2 * s).factorial =
          2 * (m - s) * (2 * m - 2 * s - 1) * (2 * m - 2 * (s + 1)).factorial)
    have hnz : ((m - s + a₂ : ℕ) : ℝ) ≠ 0 ∧ ((2 * m - 2 * s - 1 : ℕ) : ℝ) ≠ 0 ∧
        ((m - s : ℕ) : ℝ) ≠ 0 := ⟨by exact_mod_cast (by omega : m - s + a₂ ≠ 0),
      by exact_mod_cast (by omega : 2 * m - 2 * s - 1 ≠ 0),
      by exact_mod_cast (by omega : m - s ≠ 0)⟩
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hnz.1)
      (mul_ne_zero two_ne_zero (by positivity : ((s + 1 : ℕ) : ℝ) ≠ 0))) hnz.2.1)
    rw [← hrec, pow_succ (-1 : ℝ) s]; push_cast
    rw [hfac (m - (s + 1) + a₂) (m - s + a₂) (by omega), hfac (a₂ + s) (a₂ + (s + 1)) (by omega),
      hfac (m - (s + 1)) (m - s) (by omega), hf4, hfac s (s + 1) rfl,
      show N' = m - (s + 1) + a₂ from rfl,
      show ((m - s + a₂ : ℕ) : ℝ) = ((m - s : ℕ) : ℝ) + a₂ by push_cast; ring,
      show ((a₂ + (s + 1) : ℕ) : ℝ) = a₂ + s + 1 by push_cast; ring,
      show ((s + 1 : ℕ) : ℝ) = s + 1 by push_cast; ring]
    field_simp [hnz.2.1, hnz.2.2, hfnz (m - s), hfnz a₂, hfnz s, hfnz (m - (s + 1)), hfnz (s + 1),
      hfnz (2 * (m + a₂) + 1)]

private def wignerZeroFormula (ℓ₁ ℓ₂ ℓ₃ g : ℕ) : ℝ :=
  (-1 : ℝ) ^ g * Real.sqrt ((((2 * g - 2 * ℓ₁).factorial * (2 * g - 2 * ℓ₂).factorial *
      (2 * g - 2 * ℓ₃).factorial : ℕ) : ℝ) / ((2 * g + 1).factorial : ℝ)) *
    ((g.factorial : ℝ) / (((g - ℓ₁).factorial * (g - ℓ₂).factorial *
      (g - ℓ₃).factorial : ℕ) : ℝ))

private lemma wignerZeroFormula_ne_zero {ℓ₁ ℓ₂ ℓ₃ g : ℕ} : wignerZeroFormula ℓ₁ ℓ₂ ℓ₃ g ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Real.sqrt_pos.mpr
    (div_pos (Nat.cast_pos.mpr (by positivity)) (Nat.cast_pos.mpr (by positivity)))).ne')
    (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (by positivity)))

private lemma wignerZeroFormula_sq {ℓ₁ ℓ₂ ℓ₃ g : ℕ} (hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃)
    (hg : ℓ₁ + ℓ₂ + ℓ₃ = 2 * g) :
    2 * wignerZeroFormula ℓ₁ ℓ₂ ℓ₃ g ^ 2 = neumannAdamsVal ℓ₁ ℓ₂ ℓ₃ := by
  rw [neumannAdamsVal, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hΔ, ⟨g, by omega⟩⟩ h]
  dsimp only [wignerZeroFormula]
  rw [show (ℓ₁ + ℓ₂ + ℓ₃) / 2 = g by omega, mul_pow, mul_pow,
    show ((-1 : ℝ) ^ g) ^ 2 = 1 by rw [← pow_mul, mul_comm]; norm_num, one_mul,
    Real.sq_sqrt (by positivity)]; ring

private lemma integral_cos_mul_sin_eq {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ φ in (0 : ℝ)..π, g (Real.cos φ) * Real.sin φ = ∫ x in (-1 : ℝ)..1, g x := by
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := π)
    (f := Real.cos) (f' := fun φ ↦ -Real.sin φ) (g := g)
    (fun φ _ ↦ Real.hasDerivAt_cos φ) Real.continuous_sin.neg.continuousOn hg.continuousOn
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  have hneg : ∫ φ in (0 : ℝ)..π, (g ∘ Real.cos) φ * -Real.sin φ =
      -(∫ φ in (0 : ℝ)..π, g (Real.cos φ) * Real.sin φ) := by
    simp_rw [Function.comp_apply, mul_neg, intervalIntegral.integral_neg]
  linarith [hsub, hneg]

private lemma polarTripleIntegral_corner_rodrigues {ℓ₁ ℓ₂ ℓ₃ : ℕ} (hle : ℓ₁ ≤ ℓ₃) :
    let k := ℓ₃ - ℓ₁
    polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ (ℓ₁ : ℤ) (k : ℤ) (-(ℓ₃ : ℤ)) =
      2 * π * (normFactor ℓ₁ (ℓ₁ : ℤ) * normFactor ℓ₂ (k : ℤ) * normFactor ℓ₃ (-(ℓ₃ : ℤ)) *
        ((-1 : ℝ) ^ (ℓ₁ + k) * (((2 * ℓ₁).factorial : ℝ) / ((2 : ℝ) ^ (ℓ₁ + ℓ₃) *
          (ℓ₁.factorial : ℝ) * (ℓ₃.factorial : ℝ)))) * rodriguesMoment ℓ₃ ℓ₂ k) := by
  intro k; let p2k := (Polynomial.derivative^[k]) (Polynomial.legendre ℓ₂)
  let c0 : ℝ := (-1 : ℝ) ^ (ℓ₁ + k) * (((2 * ℓ₁).factorial : ℝ) /
    ((2 : ℝ) ^ (ℓ₁ + ℓ₃) * (ℓ₁.factorial : ℝ) * (ℓ₃.factorial : ℝ)))
  let g_int : ℝ → ℝ := fun x ↦ c0 * ((1 - x ^ 2) ^ ℓ₃ * p2k.eval x)
  have hg_cont : Continuous g_int := continuous_const.mul
    (((continuous_const.sub (continuous_id.pow 2)).pow ℓ₃).mul (continuous_poly_eval p2k))
  have hpt (φ : ℝ) (hφ : φ ∈ Set.uIcc (0 : ℝ) π) :
      polarFactor ℓ₁ (ℓ₁ : ℤ) φ * polarFactor ℓ₂ (k : ℤ) φ *
        polarFactor ℓ₃ (-(ℓ₃ : ℤ)) φ * Real.sin φ =
      normFactor ℓ₁ (ℓ₁ : ℤ) * normFactor ℓ₂ (k : ℤ) * normFactor ℓ₃ (-(ℓ₃ : ℤ)) *
        (g_int (Real.cos φ) * Real.sin φ) := by
    rw [Set.uIcc_of_le Real.pi_pos.le] at hφ; dsimp only [polarFactor, g_int, c0, p2k]
    rw [Real.assocLegendre_cos ℓ₁ (ℓ₁ : ℤ) hφ, Real.assocLegendre_cos ℓ₂ (k : ℤ) hφ,
      Real.assocLegendre_cos ℓ₃ (-(ℓ₃ : ℤ)) hφ]
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast, Int.natAbs_neg]
    rcases Nat.eq_zero_or_pos ℓ₃ with rfl | _
    · have hk0 : k = 0 := by dsimp [k]; omega
      have hℓ10 : ℓ₁ = 0 := by omega
      subst hℓ10; rw [hk0]; simp; ring
    · simp only [show ¬(0 : ℤ) ≤ -(ℓ₃ : ℤ) by omega, ↓reduceIte, Nat.sub_self,
        Nat.factorial_zero, Nat.cast_one, show ℓ₃ + ℓ₃ = 2 * ℓ₃ by omega]
      rw [iterate_derivative_legendre_top ℓ₁, iterate_derivative_legendre_top ℓ₃, Polynomial.eval_C,
        Polynomial.eval_C, pow_add (-1 : ℝ) ℓ₁ k, pow_add (2 : ℝ) ℓ₁ ℓ₃]
      have hsin_pow : Real.sin φ ^ ℓ₁ * Real.sin φ ^ k * Real.sin φ ^ ℓ₃ =
          (1 - Real.cos φ ^ 2) ^ ℓ₃ := by
        rw [show 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ],
          ← pow_mul, ← pow_add, ← pow_add, show ℓ₁ + k + ℓ₃ = 2 * ℓ₃ by dsimp [k]; omega]
      rw [← hsin_pow]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * ℓ₃)),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ₁),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ₃)]
  rw [polarTripleIntegral, intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
    integral_cos_mul_sin_eq hg_cont]
  dsimp only [g_int, c0, rodriguesMoment, p2k]; rw [intervalIntegral.integral_const_mul]; ring

private lemma polarTripleIntegral_corner_eq {ℓ₁ ℓ₂ ℓ₃ g : ℕ}
    (hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) (hle : ℓ₁ ≤ ℓ₃) (hg : ℓ₁ + ℓ₂ + ℓ₃ = 2 * g) :
    polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ (ℓ₁ : ℤ) ((ℓ₃ : ℤ) - (ℓ₁ : ℤ)) (-(ℓ₃ : ℤ)) =
      Real.sqrt (((2 * (ℓ₁ : ℝ) + 1) * (2 * (ℓ₂ : ℝ) + 1) * (2 * (ℓ₃ : ℝ) + 1)) / (4 * π)) *
        wignerZeroFormula ℓ₁ ℓ₂ ℓ₃ g *
        wigner3j ℓ₁ ℓ₂ ℓ₃ (ℓ₁ : ℤ) ((ℓ₃ : ℤ) - (ℓ₁ : ℤ)) (-(ℓ₃ : ℤ)) := by
  have htri := isTriangleTriple_iff_le_add.mp hΔ
  set k : ℕ := ℓ₃ - ℓ₁; set a₁ : ℕ := g - ℓ₁; set a₂ : ℕ := g - ℓ₂; set a₃ : ℕ := g - ℓ₃
  have hkZ : ((ℓ₃ : ℤ) - (ℓ₁ : ℤ)) = (k : ℤ) := by dsimp [k]; omega
  have hs1 : ℓ₂ - a₃ + a₂ = ℓ₃ ∧ ℓ₂ - 2 * a₃ = k ∧ a₂ + a₃ = ℓ₁ ∧ ℓ₂ + a₂ = g ∧
      2 * ℓ₂ - 2 * a₃ = 2 * a₁ ∧ ℓ₂ - a₃ = a₁ ∧ ℓ₂ + 2 * a₂ + 1 = ℓ₁ + ℓ₃ + 1 := by
    dsimp [k, a₁, a₂, a₃]; omega
  have hrm : rodriguesMoment ℓ₃ ℓ₂ k = (-1 : ℝ) ^ a₃ * (2 : ℝ) ^ (ℓ₁ + ℓ₃ + 1) *
        (((ℓ₃.factorial * ℓ₁.factorial * g.factorial * (2 * a₁).factorial : ℕ) : ℝ)) /
        (((a₁.factorial * a₂.factorial * a₃.factorial * (2 * g + 1).factorial : ℕ) : ℝ)) := by
    have hcf := rodriguesMoment_corner_closed_form ℓ₂ a₂ a₃ (by dsimp [a₃]; omega)
    rwa [hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1,
      hs1.2.2.2.2.2.2] at hcf
  rw [hkZ, show (k : ℤ) = ((ℓ₃ - ℓ₁ : ℕ) : ℤ) from rfl, polarTripleIntegral_corner_rodrigues hle,
    show (ℓ₃ - ℓ₁ : ℕ) = k from rfl, hrm, ← hkZ, wigner3j_corner hΔ, hkZ,
    normFactor_of_abs_le (by simp), normFactor_of_abs_le (by rw [abs_le]; dsimp [k]; omega),
    normFactor_of_abs_le (by simp)]
  dsimp only [wignerZeroFormula]
  have hs2 : ((ℓ₁ : ℤ) - (ℓ₁ : ℤ)).toNat = 0 ∧ ((ℓ₁ : ℤ) + (ℓ₁ : ℤ)).toNat = 2 * ℓ₁ ∧
      ((ℓ₂ : ℤ) - (k : ℤ)).toNat = 2 * a₃ ∧ ((ℓ₂ : ℤ) + (k : ℤ)).toNat = 2 * a₁ ∧
      ((ℓ₃ : ℤ) - -(ℓ₃ : ℤ)).toNat = 2 * ℓ₃ ∧ ((ℓ₃ : ℤ) + -(ℓ₃ : ℤ)).toNat = 0 ∧
      ℓ₁ + ℓ₃ - ℓ₂ = 2 * a₂ ∧ ℓ₁ + ℓ₂ + ℓ₃ + 1 = 2 * g + 1 ∧ 2 * g - 2 * ℓ₁ = 2 * a₁ ∧
      2 * g - 2 * ℓ₂ = 2 * a₂ ∧ 2 * g - 2 * ℓ₃ = 2 * a₃ := by dsimp [k, a₁, a₂, a₃]; omega
  rw [show (-1 : ℝ) ^ ((ℓ₁ : ℤ) - (ℓ₂ : ℤ) + (ℓ₃ : ℤ)) = 1 by
      rw [show (ℓ₁ : ℤ) - (ℓ₂ : ℤ) + (ℓ₃ : ℤ) = 2 * (a₂ : ℤ) by dsimp [a₂]; omega, zpow_mul]
      norm_num, one_mul, hs2.1, hs2.2.1, hs2.2.2.1, hs2.2.2.2.1, hs2.2.2.2.2.1, hs2.2.2.2.2.2.1,
    hs2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.2.1,
    hs2.2.2.2.2.2.2.2.2.2.2]
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
  set L : ℝ := 2 * π * (Real.sqrt ((2 * (ℓ₁ : ℝ) + 1) / (4 * π * ((2 * ℓ₁).factorial : ℝ))) *
    Real.sqrt (((2 * (ℓ₂ : ℝ) + 1) * ((2 * a₃).factorial : ℝ)) /
      (4 * π * ((2 * a₁).factorial : ℝ))) *
    Real.sqrt (((2 * (ℓ₃ : ℝ) + 1) * ((2 * ℓ₃).factorial : ℝ)) / (4 * π)) *
    (((2 * ℓ₁).factorial : ℝ) / ((2 : ℝ) ^ (ℓ₁ + ℓ₃) * (ℓ₁.factorial : ℝ) * (ℓ₃.factorial : ℝ))) *
    ((2 : ℝ) ^ (ℓ₁ + ℓ₃ + 1) * (((ℓ₃.factorial * ℓ₁.factorial * g.factorial *
      (2 * a₁).factorial : ℕ) : ℝ)) /
      (((a₁.factorial * a₂.factorial * a₃.factorial * (2 * g + 1).factorial : ℕ) : ℝ))))
  set R : ℝ := Real.sqrt (((2 * (ℓ₁ : ℝ) + 1) * (2 * (ℓ₂ : ℝ) + 1) *
      (2 * (ℓ₃ : ℝ) + 1)) / (4 * π)) *
    (Real.sqrt ((((2 * a₁).factorial * (2 * a₂).factorial * (2 * a₃).factorial : ℕ) : ℝ) /
      ((2 * g + 1).factorial : ℝ)) * ((g.factorial : ℝ) / (((g - ℓ₁).factorial *
      (g - ℓ₂).factorial * (g - ℓ₃).factorial : ℕ) : ℝ))) *
    Real.sqrt ((((2 * ℓ₁).factorial * (2 * ℓ₃).factorial : ℕ) : ℝ) /
      (((2 * g + 1).factorial * (2 * a₂).factorial : ℕ) : ℝ))
  have hfnz (u : ℕ) : (u.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
  have hLR : L = R := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    dsimp only [L, R, a₁, a₂, a₃]; simp only [mul_pow, div_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      pow_succ (2 : ℝ) (ℓ₁ + ℓ₃)]
    push_cast
    field_simp [Real.pi_ne_zero, hfnz ℓ₁, hfnz ℓ₃, hfnz (g - ℓ₁), hfnz (g - ℓ₂), hfnz (g - ℓ₃),
      hfnz (2 * ℓ₁), hfnz (2 * (g - ℓ₁)), hfnz (2 * (g - ℓ₂)), hfnz (2 * g + 1)]; ring
  have hpow : (-1 : ℝ) ^ (ℓ₁ + k) * (-1 : ℝ) ^ a₃ = (-1 : ℝ) ^ g := by
    rw [← pow_add, show ℓ₁ + k + a₃ = g by dsimp [k, a₃]; omega]
  calc _ = ((-1 : ℝ) ^ (ℓ₁ + k) * (-1 : ℝ) ^ a₃) * L := by dsimp only [L]; ring
    _ = (-1 : ℝ) ^ g * R := by rw [hpow, hLR]
    _ = _ := by dsimp only [R]; ring

private lemma polarTripleIntegral_eq_wignerZeroFormula {ℓ₁ ℓ₂ ℓ₃ g : ℕ}
    (hΔ : IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) (hle : ℓ₁ ≤ ℓ₃) (hg : ℓ₁ + ℓ₂ + ℓ₃ = 2 * g)
    {m₁ m₂ m₃ : ℤ} (hsum : m₁ + m₂ + m₃ = 0) :
    polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ =
      Real.sqrt (((2 * (ℓ₁ : ℝ) + 1) * (2 * (ℓ₂ : ℝ) + 1) * (2 * (ℓ₃ : ℝ) + 1)) / (4 * π)) *
        wignerZeroFormula ℓ₁ ℓ₂ ℓ₃ g * wigner3j ℓ₁ ℓ₂ ℓ₃ m₁ m₂ m₃ := by
  set c := Real.sqrt (((2 * (ℓ₁ : ℝ) + 1) * (2 * (ℓ₂ : ℝ) + 1) * (2 * (ℓ₃ : ℝ) + 1)) / (4 * π)) *
    wignerZeroFormula ℓ₁ ℓ₂ ℓ₃ g
  let diff : ℤ → ℤ → ℤ → ℝ := fun u v w ↦
    polarTripleIntegral ℓ₁ ℓ₂ ℓ₃ u v w - c * wigner3j ℓ₁ ℓ₂ ℓ₃ u v w
  have hd0 : diff m₁ m₂ m₃ = 0 := by
    refine eq_zero_of_ladder_and_corner (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃) ?_ ?_ ?_ ?_ m₁ m₂ m₃ hsum
    · intro u v w hout; dsimp only [diff]
      rw [polarTripleIntegral_eq_zero_of_out ℓ₁ ℓ₂ ℓ₃ u v w hout]
      rcases hout with h1 | h2 | h3
      · simp [wigner3j_eq_zero_of_abs_gt_first h1]
      · simp [wigner3j_eq_zero_of_abs_gt_second u h2]
      · simp [wigner3j_eq_zero_of_abs_gt_third u v h3]
    · intro u v w hu hv hw hs; dsimp only [diff]
      linear_combination polarTripleIntegral_raising hu hv hw hs - c * wigner3j_raising hu hv hw hs
    · intro u v w hu hv hw hs; dsimp only [diff]
      linear_combination polarTripleIntegral_lowering hu hv hw hs -
        c * wigner3j_lowering hu hv hw hs
    · dsimp only [diff, c]; rw [polarTripleIntegral_corner_eq hΔ hle hg, sub_self]
  dsimp only [diff] at hd0; linarith

/-- Racah's closed-form formula for the parity-zero Wigner $3j$ symbol
`SphericalHarmonic.wigner3j ℓ₁ ℓ₂ ℓ₃ 0 0 0` when `IsTriangleTriple ℓ₁ ℓ₂ ℓ₃` and
`ℓ₁ + ℓ₂ + ℓ₃ = 2 * g`. -/
theorem wigner3j_zero_closed_form_eq {ℓ₁ ℓ₂ ℓ₃ g : ℕ}
    (hΔ : SphericalHarmonic.IsTriangleTriple ℓ₁ ℓ₂ ℓ₃) (hg : ℓ₁ + ℓ₂ + ℓ₃ = 2 * g) :
    SphericalHarmonic.wigner3j ℓ₁ ℓ₂ ℓ₃ 0 0 0 =
      (-1 : ℝ) ^ g *
        Real.sqrt ((((2 * g - 2 * ℓ₁).factorial * (2 * g - 2 * ℓ₂).factorial *
          (2 * g - 2 * ℓ₃).factorial : ℕ) : ℝ) / ((2 * g + 1).factorial : ℝ)) *
        ((g.factorial : ℝ) /
          (((g - ℓ₁).factorial * (g - ℓ₂).factorial * (g - ℓ₃).factorial : ℕ) : ℝ)) := by
  suffices haux : ∀ a b c : ℕ, IsTriangleTriple a b c → a ≤ c → a + b + c = 2 * g →
      wigner3j a b c 0 0 0 = wignerZeroFormula a b c g by
    rcases le_total ℓ₁ ℓ₃ with hle | hge
    · exact haux ℓ₁ ℓ₂ ℓ₃ hΔ hle hg
    · rw [wigner3j_swap13, hg, show (-1 : ℝ) ^ (2 * g) = 1 by rw [pow_mul]; norm_num, one_mul,
        haux ℓ₃ ℓ₂ ℓ₁ hΔ.swap13 hge (by omega)]
      dsimp only [wignerZeroFormula]; congr 2; · congr 2; push_cast; ring
      · congr 1; ring
  intro a b c hΔ' hle hg'
  have hrel := polarTripleIntegral_eq_wignerZeroFormula hΔ' hle hg' (m₁ := 0) (m₂ := 0) (m₃ := 0)
    (by ring)
  set S3 := Real.sqrt (((2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) * (2 * (c : ℝ) + 1)) / (4 * π))
  have hS3_pos : 0 < S3 := Real.sqrt_pos.mpr (by positivity)
  have hpolar0 : polarTripleIntegral a b c 0 0 0 = S3 * wignerZeroFormula a b c g ^ 2 := by
    let P3 : ℝ → ℝ := fun x ↦ (Polynomial.legendre a).eval x *
      (Polynomial.legendre b).eval x * (Polynomial.legendre c).eval x
    have hP3_cont : Continuous P3 := (((continuous_poly_eval (Polynomial.legendre a)).mul
      (continuous_poly_eval (Polynomial.legendre b))).mul (continuous_poly_eval _))
    have hpt (φ : ℝ) : polarFactor a 0 φ * polarFactor b 0 φ * polarFactor c 0 φ * Real.sin φ =
        (normFactor a 0 * normFactor b 0 * normFactor c 0) * (P3 (Real.cos φ) * Real.sin φ) := by
      dsimp [polarFactor, P3]; simp; ring
    have hnf0 : normFactor a 0 * normFactor b 0 * normFactor c 0 = S3 / (4 * π) := by
      refine (sq_eq_sq₀ (mul_nonneg (mul_nonneg (normFactor_nonneg _ _) (normFactor_nonneg _ _))
        (normFactor_nonneg _ _)) (div_nonneg hS3_pos.le (by positivity))).mp ?_
      rw [normFactor_zero_right, normFactor_zero_right, normFactor_zero_right, mul_pow, mul_pow,
        div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), show S3 ^ 2 = ((2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1) *
          (2 * (c : ℝ) + 1)) / (4 * π) by dsimp only [S3]; rw [Real.sq_sqrt (by positivity)]]
      field_simp [Real.pi_ne_zero]
    rw [polarTripleIntegral]
    simp_rw [hpt, intervalIntegral.integral_const_mul, integral_cos_mul_sin_eq hP3_cont, hnf0]
    dsimp only [P3]; rw [integral_three_legendre_eq, ← wignerZeroFormula_sq hΔ' hg']
    field_simp [Real.pi_ne_zero]; ring
  rw [hpolar0] at hrel
  exact mul_left_cancel₀ (mul_ne_zero hS3_pos.ne' wignerZeroFormula_ne_zero) (by linarith)

/-- Direct bridge from the half-triple Legendre integral to the squared parity-zero Wigner
$3j$ symbol `(SphericalHarmonic.wigner3j ℓ₁ ℓ₂ ℓ₃ 0 0 0) ^ 2`. -/
theorem half_integral_three_legendre_eq_wigner3j_sq (ℓ₁ ℓ₂ ℓ₃ : ℕ) :
    (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, (Polynomial.legendre ℓ₁).eval x *
        (Polynomial.legendre ℓ₂).eval x * (Polynomial.legendre ℓ₃).eval x) =
      (SphericalHarmonic.wigner3j ℓ₁ ℓ₂ ℓ₃ 0 0 0) ^ 2 := by
  rw [integral_three_legendre_eq]
  by_cases hΔ : SphericalHarmonic.IsTriangleTriple ℓ₁ ℓ₂ ℓ₃
  · rcases Nat.even_or_odd (ℓ₁ + ℓ₂ + ℓ₃) with ⟨g, hg⟩ | hodd
    · rw [wigner3j_zero_closed_form_eq hΔ (by omega : ℓ₁ + ℓ₂ + ℓ₃ = 2 * g), neumannAdamsVal_def,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hΔ, ⟨g, by omega⟩⟩ h]
      dsimp only; rw [show (ℓ₁ + ℓ₂ + ℓ₃) / 2 = g by omega, mul_pow, mul_pow, ← pow_mul,
        mul_comm g 2, pow_mul, neg_one_sq, one_pow, one_mul, Real.sq_sqrt (by positivity)]; ring
    · rw [neumannAdamsVal_eq_zero_of_odd hodd, SphericalHarmonic.wigner3j_zero_of_odd hodd]; ring
  · rw [neumannAdamsVal_eq_zero_of_not_isTriangleTriple hΔ]; simp [hΔ]

end Papers.arxiv_2606_20859
