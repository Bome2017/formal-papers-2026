module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Liu, "Two Legendre-symbol determinants
   of Sun and Bernoulli numbers", arXiv:2609.23684, https://arxiv.org/abs/2609.23684. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli
public import PaperLib.NumberTheory.Supercongruence.PadicCongruence
public import Mathlib.Data.Matrix.Basic

import PaperLib.NumberTheory.BernoulliPolynomial.DilcherConvolution
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Congruences for the $2 \times 2$ Stirling Matrices Modulo $p$ via Bernoulli Numbers

This module formalizes the $2 \times 2$ unsigned Stirling matrices $A_p^+$ and $A_p^-$ attached to
an odd prime $p > 3$ and proves their entrywise congruences modulo $p$ in terms of classical
Bernoulli numbers $B_k$ and half-evaluations $B_k(1/2)$ of Bernoulli polynomials, in Lean with
standard axioms:

1. **Integer-indexed unsigned Stirling numbers and matrices $A_p^{\pm}$**: defines
   `stirlingFirstInt`, `stirlingMatrixPlus`, and `stirlingMatrixMinus`, together with the target
   $2 \times 2$ Bernoulli matrices `bernoulliMatrixPlus` and `bernoulliMatrixMinus`.
2. **Half-evaluation identity and $p$-integrality**: proves the classical evaluation
   $B_m(1/2) = (2^{1-m} - 1) B_m$ (`bernoulli_eval_one_half`), deduces $p$-integrality of $B_k$
   for $k \le (p - 1)/2 + 1$ from the von Staudt–Clausen theorem
   (`isModIntegral_bernoulli_of_le_half_succ`), and establishes $p$-integrality of all entries of
   `stirlingMatrixPlus`, `stirlingMatrixMinus`, `bernoulliMatrixPlus`, and `bernoulliMatrixMinus`.
3. **Generating-series proof of the $A_p^{\pm}$ congruences**: proves the identity relating
   unsigned Stirling numbers of the first kind to higher-order Bernoulli numbers
   (`stirlingFirst_eq_signed_choose_mul_higherOrderBernoulli`), expresses each entry of $A_p^{\pm}$
   via formal power series and the Euler operator $\theta = X \frac{\mathrm{d}}{\mathrm{d}X}$,
   reduces high powers modulo $(p, X^{n+2})$, and extracts the resulting Bernoulli congruences in
   $\mathbb{Q}$ (`stirlingMatrixPlus_qModEq`, `stirlingMatrixMinus_qModEq`) and over `ZMod p`
   (`stirlingMatrixPlus_map_zmod`, `stirlingMatrixMinus_map_zmod`).

## Main declarations

* `Papers.arxiv_2609_23684.stirlingFirstInt`,
  `Papers.arxiv_2609_23684.stirlingMatrixPlus`,
  `Papers.arxiv_2609_23684.stirlingMatrixMinus`
* `Papers.arxiv_2609_23684.bernoulliMatrixPlus`,
  `Papers.arxiv_2609_23684.bernoulliMatrixMinus`
* `Papers.arxiv_2609_23684.bernoulli_eval_one_half`,
  `Papers.arxiv_2609_23684.stirlingFirst_eq_signed_choose_mul_higherOrderBernoulli`
* `Papers.arxiv_2609_23684.isModIntegral_bernoulli_of_le_half_succ`,
  `Papers.arxiv_2609_23684.isModIntegral_stirlingMatrixPlus`,
  `Papers.arxiv_2609_23684.isModIntegral_stirlingMatrixMinus`,
  `Papers.arxiv_2609_23684.isModIntegral_bernoulliMatrixPlus`,
  `Papers.arxiv_2609_23684.isModIntegral_bernoulliMatrixMinus`

## Source correspondence

* `article.tex`, `\label{cor:sun-det-stirling}` (definitions of
  integer-indexed unsigned Stirling numbers and matrices $A_p^{\pm}$, lines 412–451):
  `stirlingFirstInt`, `stirlingMatrixPlus`, `stirlingMatrixMinus`.
* `article.tex`, `\label{eq:stirling-B-higher}` (line 582):
  `stirlingFirst_eq_signed_choose_mul_higherOrderBernoulli`.
* `article.tex`, `\label{lem:entries-Apm}` (lines 516–848):
  `bernoulliMatrixPlus`, `bernoulliMatrixMinus`, `isModIntegral_bernoulli_of_le_half_succ`,
  `isModIntegral_stirlingMatrixPlus`, `isModIntegral_stirlingMatrixMinus`,
  `isModIntegral_bernoulliMatrixPlus`, `isModIntegral_bernoulliMatrixMinus`.
* `article.tex`, half-evaluation identity $B_m(1/2) = (2^{1-m}-1)B_m$
  (line 891): `bernoulli_eval_one_half`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_23684

open Finset
open scoped Polynomial PowerSeries

/-! ### 1. Integer-Indexed Unsigned Stirling Numbers and $2 \times 2$ Matrices -/

/-- Unsigned Stirling number of the first kind $\genfrac{[}{]}{0pt}{}{m}{k}$ extended to integer
column indices $k \in \mathbb{Z}$ by zero for $k < 0$ (and vanishing automatically for $k > m$). -/
def stirlingFirstInt (m : ℕ) (k : ℤ) : ℕ :=
  if k < 0 then 0 else m.stirlingFirst k.toNat

/-- Definitional unfolding of `stirlingFirstInt`. -/
theorem stirlingFirstInt_def (m : ℕ) (k : ℤ) :
    stirlingFirstInt m k = if k < 0 then 0 else m.stirlingFirst k.toNat :=
  rfl

@[simp, grind =]
theorem stirlingFirstInt_natCast (m k : ℕ) :
    stirlingFirstInt m (k : ℤ) = m.stirlingFirst k := by
  rw [stirlingFirstInt_def, ite_eq_right (not_lt.mpr (Int.natCast_nonneg k)), Int.toNat_natCast]

@[simp, grind =]
theorem stirlingFirstInt_of_neg {m : ℕ} {k : ℤ} (hk : k < 0) :
    stirlingFirstInt m k = 0 :=
  ite_eq_left hk

@[simp, grind =]
theorem stirlingFirstInt_of_gt {m : ℕ} {k : ℤ} (hk : (m : ℤ) < k) :
    stirlingFirstInt m k = 0 := by
  have hk0 : ¬ k < 0 := by omega
  rw [stirlingFirstInt_def, ite_eq_right hk0]
  exact Nat.stirlingFirst_eq_zero_of_lt (by omega)

theorem stirlingFirstInt_succ_of_nonpos {m : ℕ} {k : ℤ} (hk : k ≤ 0) :
    stirlingFirstInt (m + 1) k = 0 := by
  rcases lt_or_eq_of_le hk with hlt | rfl
  · exact stirlingFirstInt_of_neg hlt
  · simp [stirlingFirstInt_def]

/-- The $2 \times 2$ rational unsigned Stirling matrix $A_p^+$ attached to $p \in \mathbb{N}$ with
$n = \lfloor (p - 1) / 2 \rfloor$, indexed on `Fin 2` (so $0$-based indices $(i, j)$ correspond to
$1$-based $(i + 1, j + 1)$). -/
def stirlingMatrixPlus (p : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let n := (p - 1) / 2
  Matrix.of fun (i j : Fin 2) ↦ ∑ r ∈ Finset.range (n + 2),
    ((stirlingFirstInt (n + 1) ((n : ℤ) - (r : ℤ) + (i : ℤ) + 1) : ℚ) *
      (stirlingFirstInt (n + 1) ((r : ℤ) - (j : ℤ) + 1) : ℚ)) / ((n + 1).choose r : ℚ)

/-- Definitional unfolding of `stirlingMatrixPlus`. -/
theorem stirlingMatrixPlus_def (p : ℕ) :
    stirlingMatrixPlus p =
      let n := (p - 1) / 2
      Matrix.of fun (i j : Fin 2) ↦ ∑ r ∈ Finset.range (n + 2),
        ((stirlingFirstInt (n + 1) ((n : ℤ) - (r : ℤ) + (i : ℤ) + 1) : ℚ) *
          (stirlingFirstInt (n + 1) ((r : ℤ) - (j : ℤ) + 1) : ℚ)) / ((n + 1).choose r : ℚ) :=
  rfl

@[simp, grind =]
theorem stirlingMatrixPlus_apply (p : ℕ) (i j : Fin 2) :
    stirlingMatrixPlus p i j =
      ∑ r ∈ Finset.range ((p - 1) / 2 + 2),
        ((stirlingFirstInt ((p - 1) / 2 + 1)
            ((((p - 1) / 2 : ℕ) : ℤ) - (r : ℤ) + (i : ℤ) + 1) : ℚ) *
          (stirlingFirstInt ((p - 1) / 2 + 1) ((r : ℤ) - (j : ℤ) + 1) : ℚ)) /
          ((((p - 1) / 2 + 1).choose r : ℕ) : ℚ) :=
  rfl

/-- The $2 \times 2$ rational signed-sum Stirling matrix $A_p^-$ attached to $p \in \mathbb{N}$
with $n = \lfloor (p - 1) / 2 \rfloor$, indexed on `Fin 2`. -/
def stirlingMatrixMinus (p : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let n := (p - 1) / 2
  Matrix.of fun (i j : Fin 2) ↦ ∑ r ∈ Finset.range (n + 2),
    ((-1 : ℚ) ^ ((r : ℤ) - (i : ℤ)) *
      (stirlingFirstInt (n + 1) ((n : ℤ) - (r : ℤ) + (i : ℤ) + 1) : ℚ) *
      (stirlingFirstInt (n + 1) ((r : ℤ) - (j : ℤ) + 1) : ℚ)) / ((n + 1).choose r : ℚ)

/-- Definitional unfolding of `stirlingMatrixMinus`. -/
theorem stirlingMatrixMinus_def (p : ℕ) :
    stirlingMatrixMinus p =
      let n := (p - 1) / 2
      Matrix.of fun (i j : Fin 2) ↦ ∑ r ∈ Finset.range (n + 2),
        ((-1 : ℚ) ^ ((r : ℤ) - (i : ℤ)) *
          (stirlingFirstInt (n + 1) ((n : ℤ) - (r : ℤ) + (i : ℤ) + 1) : ℚ) *
          (stirlingFirstInt (n + 1) ((r : ℤ) - (j : ℤ) + 1) : ℚ)) / ((n + 1).choose r : ℚ) :=
  rfl

@[simp, grind =]
theorem stirlingMatrixMinus_apply (p : ℕ) (i j : Fin 2) :
    stirlingMatrixMinus p i j =
      ∑ r ∈ Finset.range ((p - 1) / 2 + 2),
        ((-1 : ℚ) ^ ((r : ℤ) - (i : ℤ)) *
          (stirlingFirstInt ((p - 1) / 2 + 1)
            ((((p - 1) / 2 : ℕ) : ℤ) - (r : ℤ) + (i : ℤ) + 1) : ℚ) *
          (stirlingFirstInt ((p - 1) / 2 + 1) ((r : ℤ) - (j : ℤ) + 1) : ℚ)) /
          ((((p - 1) / 2 + 1).choose r : ℕ) : ℚ) :=
  rfl

/-- Target $2 \times 2$ Bernoulli-number matrix congruent to $A_p^+$ modulo $p$ at
$n = (p - 1) / 2$. -/
noncomputable def bernoulliMatrixPlus (n : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (3 / 2 : ℚ) * _root_.bernoulli n
    | ⟨0, _⟩, ⟨1, _⟩ => (3 / 8 : ℚ) * (_root_.bernoulli (n + 1) - _root_.bernoulli n)
    | ⟨1, _⟩, ⟨0, _⟩ => (-1 : ℚ) ^ n * _root_.bernoulli (n - 1)
    | ⟨1, _⟩, ⟨1, _⟩ => (3 / 2 : ℚ) * _root_.bernoulli n

/-- Definitional unfolding of `bernoulliMatrixPlus`. -/
theorem bernoulliMatrixPlus_def (n : ℕ) :
    bernoulliMatrixPlus n =
      Matrix.of fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (3 / 2 : ℚ) * _root_.bernoulli n
        | ⟨0, _⟩, ⟨1, _⟩ => (3 / 8 : ℚ) * (_root_.bernoulli (n + 1) - _root_.bernoulli n)
        | ⟨1, _⟩, ⟨0, _⟩ => (-1 : ℚ) ^ n * _root_.bernoulli (n - 1)
        | ⟨1, _⟩, ⟨1, _⟩ => (3 / 2 : ℚ) * _root_.bernoulli n :=
  rfl

@[simp, grind =]
theorem bernoulliMatrixPlus_zero_zero (n : ℕ) :
    bernoulliMatrixPlus n 0 0 = (3 / 2 : ℚ) * _root_.bernoulli n := rfl

@[simp, grind =]
theorem bernoulliMatrixPlus_zero_one (n : ℕ) :
    bernoulliMatrixPlus n 0 1 = (3 / 8 : ℚ) * (_root_.bernoulli (n + 1) - _root_.bernoulli n) := rfl

@[simp, grind =]
theorem bernoulliMatrixPlus_one_zero (n : ℕ) :
    bernoulliMatrixPlus n 1 0 = (-1 : ℚ) ^ n * _root_.bernoulli (n - 1) := rfl

@[simp, grind =]
theorem bernoulliMatrixPlus_one_one (n : ℕ) :
    bernoulliMatrixPlus n 1 1 = (3 / 2 : ℚ) * _root_.bernoulli n := rfl

/-- Target $2 \times 2$ matrix of Bernoulli polynomial values at $1/2$ congruent to $A_p^-$
modulo $p$ at $n = (p - 1) / 2$. -/
noncomputable def bernoulliMatrixMinus (n : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let bHalf := fun k : ℕ ↦ (Polynomial.bernoulli k).eval (1 / 2 : ℚ)
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (3 / 2 : ℚ) * bHalf n - (1 / 4 : ℚ) * bHalf (n - 1)
    | ⟨0, _⟩, ⟨1, _⟩ => (1 / 32 : ℚ) * bHalf (n - 1) + (3 / 8 : ℚ) * bHalf (n + 1)
    | ⟨1, _⟩, ⟨0, _⟩ => -bHalf (n - 1)
    | ⟨1, _⟩, ⟨1, _⟩ => (3 / 2 : ℚ) * bHalf n + (1 / 4 : ℚ) * bHalf (n - 1)

/-- Definitional unfolding of `bernoulliMatrixMinus`. -/
theorem bernoulliMatrixMinus_def (n : ℕ) :
    bernoulliMatrixMinus n =
      let bHalf := fun k : ℕ ↦ (Polynomial.bernoulli k).eval (1 / 2 : ℚ)
      Matrix.of fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (3 / 2 : ℚ) * bHalf n - (1 / 4 : ℚ) * bHalf (n - 1)
        | ⟨0, _⟩, ⟨1, _⟩ => (1 / 32 : ℚ) * bHalf (n - 1) + (3 / 8 : ℚ) * bHalf (n + 1)
        | ⟨1, _⟩, ⟨0, _⟩ => -bHalf (n - 1)
        | ⟨1, _⟩, ⟨1, _⟩ => (3 / 2 : ℚ) * bHalf n + (1 / 4 : ℚ) * bHalf (n - 1) :=
  rfl

@[simp, grind =]
theorem bernoulliMatrixMinus_zero_zero (n : ℕ) :
    bernoulliMatrixMinus n 0 0 =
      (3 / 2 : ℚ) * (Polynomial.bernoulli n).eval (1 / 2 : ℚ) -
        (1 / 4 : ℚ) * (Polynomial.bernoulli (n - 1)).eval (1 / 2 : ℚ) := rfl

@[simp, grind =]
theorem bernoulliMatrixMinus_zero_one (n : ℕ) :
    bernoulliMatrixMinus n 0 1 =
      (1 / 32 : ℚ) * (Polynomial.bernoulli (n - 1)).eval (1 / 2 : ℚ) +
        (3 / 8 : ℚ) * (Polynomial.bernoulli (n + 1)).eval (1 / 2 : ℚ) := rfl

@[simp, grind =]
theorem bernoulliMatrixMinus_one_zero (n : ℕ) :
    bernoulliMatrixMinus n 1 0 = -(Polynomial.bernoulli (n - 1)).eval (1 / 2 : ℚ) := rfl

@[simp, grind =]
theorem bernoulliMatrixMinus_one_one (n : ℕ) :
    bernoulliMatrixMinus n 1 1 =
      (3 / 2 : ℚ) * (Polynomial.bernoulli n).eval (1 / 2 : ℚ) +
        (1 / 4 : ℚ) * (Polynomial.bernoulli (n - 1)).eval (1 / 2 : ℚ) := rfl

/-! ### 2. Half-Evaluation Identity and $p$-Integrality -/

/-- Classical evaluation of the $m$-th Bernoulli polynomial at $1/2$:
$B_m(1/2) = (2^{1 - m} - 1) B_m$ for every $m \in \mathbb{N}$. -/
theorem bernoulli_eval_one_half (m : ℕ) :
    (Polynomial.bernoulli m).eval (1 / 2 : ℚ) =
      ((2 : ℚ) ^ (1 - (m : ℤ)) - 1) * _root_.bernoulli m := by
  let F : ℚ⟦X⟧ := bernoulliPowerSeries ℚ
  let F2 : ℚ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℚ) F
  let E2 : ℚ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)
  have hE : E2 * E2 = PowerSeries.exp ℚ := by
    have h := PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) (1 / 2 : ℚ) (1 / 2 : ℚ)
    norm_num at h
    simpa [E2, PowerSeries.rescale_one] using h
  have hF : F * (E2 * E2 - 1) = PowerSeries.X := hE ▸ bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hC2 : (2 : ℚ⟦X⟧) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat (PowerSeries.C (R := ℚ)) 2, ← map_mul]; norm_num
  have hF2 : 2 * F2 * (E2 - 1) = PowerSeries.X := by
    have hr := congrArg (PowerSeries.rescale (1 / 2 : ℚ)) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
    rw [map_mul, map_sub, map_one, PowerSeries.rescale_X] at hr
    change F2 * (E2 - 1) = PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X at hr
    linear_combination 2 * hr + PowerSeries.X * hC2
  have hps : PowerSeries.bernoulliPoly (1 / 2 : ℚ) = 2 * F2 - F := by
    rw [PowerSeries.bernoulliPoly_eq_mul_exp]
    change F * E2 = 2 * F2 - F
    rw [← PowerSeries.X_mul_inj]
    linear_combination -(E2 + 1) * F * hF2 + 2 * F2 * hF
  have hc := congrArg (fun S : ℚ⟦X⟧ ↦ (m.factorial : ℚ) * PowerSeries.coeff m S) hps
  have hmfac : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp only [PowerSeries.coeff_bernoulliPoly, Algebra.algebraMap_self, RingHom.id_apply,
    Polynomial.aeval_def, Polynomial.eval₂_id, map_sub] at hc
  have hc2 : PowerSeries.coeff m (2 * F2) =
      2 * ((1 / 2 : ℚ) ^ m * (_root_.bernoulli m / (m.factorial : ℚ))) := by
    change PowerSeries.coeff m (PowerSeries.C (2 : ℚ) * F2) = _
    dsimp only [F2, F]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, bernoulliPowerSeries,
      PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
  have hcF : PowerSeries.coeff m F = _root_.bernoulli m / (m.factorial : ℚ) := by
    dsimp only [F]
    rw [bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hc2, hcF] at hc
  have hpow : (2 : ℚ) * (1 / 2 : ℚ) ^ m = (2 : ℚ) ^ (1 - (m : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_one, zpow_neg, zpow_natCast, one_div, inv_pow]
  have hL : (m.factorial : ℚ) * (1 / (m.factorial : ℚ) *
      (Polynomial.bernoulli m).eval (1 / 2 : ℚ)) =
      (Polynomial.bernoulli m).eval (1 / 2 : ℚ) := by field_simp [hmfac]
  rw [hL] at hc
  rw [hc, ← hpow]
  field_simp [hmfac]

/-- By the von Staudt–Clausen theorem, for every prime $p > 3$ and every
$k \le (p - 1) / 2 + 1$, the Bernoulli number $B_k$ is $p$-integral. -/
theorem isModIntegral_bernoulli_of_le_half_succ {p k : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hk : k ≤ (p - 1) / 2 + 1) :
    Rat.IsModIntegral p (_root_.bernoulli k) := by
  have hpPrime : p.Prime := Fact.out
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  rcases eq_or_ne k 1 with rfl | hk1
  · rw [_root_.bernoulli_one, show (-1 / 2 : ℚ) = (-1 : ℤ) / (2 : ℕ) by norm_num]
    exact (Rat.isModIntegral_intCast p (-1)).div_natCast two_ne_zero
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := hpPrime.eq_one_or_self_of_dvd 2 hd; omega)
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
  · have hmPos : 0 < m := by omega
    have h2mLt : m + m < p - 1 := by omega
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
    rw [two_mul] at hz
    have hEq : _root_.bernoulli (m + m) = (z : ℚ) -
        ∑ q ∈ (Finset.range (2 * m + 2)).filter (fun q ↦ q.Prime ∧ (q - 1) ∣ 2 * m),
          (1 : ℚ) / (q : ℚ) := by rw [two_mul]; linarith
    rw [hEq]
    refine (Rat.isModIntegral_intCast p z).sub (Rat.isModIntegral_sum _ _ fun q hq ↦ ?_)
    obtain ⟨_, hqPrime, hqDvd⟩ := Finset.mem_filter.mp hq
    have hqp : q ≠ p := by
      rintro rfl
      have hle := Nat.le_of_dvd (by omega) hqDvd
      omega
    exact (Rat.isModIntegral_one p).div_natCast hqPrime.ne_zero
      ((Nat.coprime_primes hqPrime hpPrime).mpr hqp)
  · rw [_root_.bernoulli_eq_zero_of_odd hodd (by omega)]
    exact Rat.isModIntegral_zero p

theorem isModIntegral_two_zpow {p : ℕ} [Fact p.Prime] (hp : 3 < p) (z : ℤ) :
    Rat.IsModIntegral p ((2 : ℚ) ^ z) := by
  have hpPrime : p.Prime := Fact.out
  have h2cop : (2 : ℕ).Coprime p := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦ by
    have := hpPrime.eq_one_or_self_of_dvd 2 hd; omega
  cases z with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact (Rat.isModIntegral_natCast p 2).pow m
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow]
    exact (Rat.isModIntegral_inv_of_coprime (by norm_num : (2 : ℚ) ≠ 0)
      (by simpa using h2cop)).pow (m + 1)

theorem isModIntegral_neg_one_zpow (M : ℕ) (z : ℤ) :
    Rat.IsModIntegral M ((-1 : ℚ) ^ z) := by
  cases z with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact (Rat.isModIntegral_intCast M (-1)).pow m
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, show (-1 : ℚ)⁻¹ = -1 by norm_num]
    exact (Rat.isModIntegral_intCast M (-1)).pow (m + 1)

theorem isModIntegral_bernoulli_eval_one_half {p k : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hk : k ≤ (p - 1) / 2 + 1) :
    Rat.IsModIntegral p ((Polynomial.bernoulli k).eval (1 / 2 : ℚ)) := by
  rw [bernoulli_eval_one_half]
  exact ((isModIntegral_two_zpow hp _).sub (Rat.isModIntegral_one p)).mul
    (isModIntegral_bernoulli_of_le_half_succ hp hk)

theorem coprime_factorial_of_lt_prime {p m : ℕ} [Fact p.Prime] (hm : m < p) :
    m.factorial.Coprime p := by
  have hpPrime : p.Prime := Fact.out
  refine (hpPrime.coprime_iff_not_dvd.mpr fun hd ↦ ?_).symm
  have hle := hpPrime.dvd_factorial.mp hd
  omega

/-- Every entry of `stirlingMatrixPlus p` is $p$-integral for every prime $p > 3$. -/
theorem isModIntegral_stirlingMatrixPlus {p : ℕ} [Fact p.Prime] (hp : 3 < p) (i j : Fin 2) :
    Rat.IsModIntegral p (stirlingMatrixPlus p i j) := by
  rw [stirlingMatrixPlus_apply]
  refine Rat.isModIntegral_sum _ _ fun r hr ↦ ?_
  have hrle : r ≤ (p - 1) / 2 + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  exact ((Rat.isModIntegral_natCast p _).mul (Rat.isModIntegral_natCast p _)).div_natCast
    (Nat.choose_pos hrle).ne' ((Fact.out : p.Prime).coprime_choose_of_lt (by omega) hrle).symm

/-- Every entry of `stirlingMatrixMinus p` is $p$-integral for every prime $p > 3$. -/
theorem isModIntegral_stirlingMatrixMinus {p : ℕ} [Fact p.Prime] (hp : 3 < p) (i j : Fin 2) :
    Rat.IsModIntegral p (stirlingMatrixMinus p i j) := by
  rw [stirlingMatrixMinus_apply]
  refine Rat.isModIntegral_sum _ _ fun r hr ↦ ?_
  have hrle : r ≤ (p - 1) / 2 + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  exact (((isModIntegral_neg_one_zpow p _).mul (Rat.isModIntegral_natCast p _)).mul
    (Rat.isModIntegral_natCast p _)).div_natCast
    (Nat.choose_pos hrle).ne' ((Fact.out : p.Prime).coprime_choose_of_lt (by omega) hrle).symm

theorem isModIntegral_const_div_two_pow {p : ℕ} [Fact p.Prime] (hp : 3 < p) (a : ℤ) (e : ℕ) :
    Rat.IsModIntegral p ((a : ℚ) / (2 : ℚ) ^ e) := by
  rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
  exact (Rat.isModIntegral_intCast p a).mul (isModIntegral_two_zpow hp _)

/-- Every entry of `bernoulliMatrixPlus ((p - 1) / 2)` is $p$-integral for every prime $p > 3$. -/
theorem isModIntegral_bernoulliMatrixPlus {p : ℕ} [Fact p.Prime] (hp : 3 < p) (i j : Fin 2) :
    Rat.IsModIntegral p (bernoulliMatrixPlus ((p - 1) / 2) i j) := by
  set n := (p - 1) / 2
  have hb_sub := isModIntegral_bernoulli_of_le_half_succ hp (by omega : n - 1 ≤ n + 1)
  have hb_n := isModIntegral_bernoulli_of_le_half_succ hp (by omega : n ≤ n + 1)
  have hb_succ := isModIntegral_bernoulli_of_le_half_succ hp (le_refl (n + 1))
  have hc32 : Rat.IsModIntegral p (3 / 2 : ℚ) := by
    rw [show (3 / 2 : ℚ) = (3 : ℤ) / (2 : ℚ) ^ 1 by norm_num]
    exact isModIntegral_const_div_two_pow hp 3 1
  have hc38 : Rat.IsModIntegral p (3 / 8 : ℚ) := by
    rw [show (3 / 8 : ℚ) = (3 : ℤ) / (2 : ℚ) ^ 3 by norm_num]
    exact isModIntegral_const_div_two_pow hp 3 3
  fin_cases i <;> fin_cases j
  · exact hc32.mul hb_n
  · exact hc38.mul (hb_succ.sub hb_n)
  · exact ((Rat.isModIntegral_intCast p (-1)).pow n).mul hb_sub
  · exact hc32.mul hb_n

/-- Every entry of `bernoulliMatrixMinus ((p - 1) / 2)` is $p$-integral for every prime $p > 3$. -/
theorem isModIntegral_bernoulliMatrixMinus {p : ℕ} [Fact p.Prime] (hp : 3 < p) (i j : Fin 2) :
    Rat.IsModIntegral p (bernoulliMatrixMinus ((p - 1) / 2) i j) := by
  set n := (p - 1) / 2
  have hb_sub := isModIntegral_bernoulli_eval_one_half hp (by omega : n - 1 ≤ n + 1)
  have hb_n := isModIntegral_bernoulli_eval_one_half hp (by omega : n ≤ n + 1)
  have hb_succ := isModIntegral_bernoulli_eval_one_half hp (le_refl (n + 1))
  have hc32 : Rat.IsModIntegral p (3 / 2 : ℚ) := by
    rw [show (3 / 2 : ℚ) = (3 : ℤ) / (2 : ℚ) ^ 1 by norm_num]
    exact isModIntegral_const_div_two_pow hp 3 1
  have hc14 : Rat.IsModIntegral p (1 / 4 : ℚ) := by
    rw [show (1 / 4 : ℚ) = (1 : ℤ) / (2 : ℚ) ^ 2 by norm_num]
    exact isModIntegral_const_div_two_pow hp 1 2
  have hc132 : Rat.IsModIntegral p (1 / 32 : ℚ) := by
    rw [show (1 / 32 : ℚ) = (1 : ℤ) / (2 : ℚ) ^ 5 by norm_num]
    exact isModIntegral_const_div_two_pow hp 1 5
  have hc38 : Rat.IsModIntegral p (3 / 8 : ℚ) := by
    rw [show (3 / 8 : ℚ) = (3 : ℤ) / (2 : ℚ) ^ 3 by norm_num]
    exact isModIntegral_const_div_two_pow hp 3 3
  fin_cases i <;> fin_cases j
  · exact (hc32.mul hb_n).sub (hc14.mul hb_sub)
  · exact (hc132.mul hb_sub).add (hc38.mul hb_succ)
  · exact hb_sub.neg
  · exact (hc32.mul hb_n).add (hc14.mul hb_sub)

/-! ### 3. Stirling–Higher-Order Bernoulli Identity and Power-Series Calculus -/

/-- Exact relation between unsigned Stirling numbers of the first kind and higher-order Bernoulli
numbers: for $0 \le r \le n$,
$\genfrac{[}{]}{0pt}{}{n + 1}{n - r + 1} = (-1)^r \binom{n}{r} B_r^{(n + 1)}$. -/
theorem stirlingFirst_eq_signed_choose_mul_higherOrderBernoulli {n r : ℕ} (hr : r ≤ n) :
    ((n + 1).stirlingFirst (n - r + 1) : ℚ) =
      (-1 : ℚ) ^ r * (n.choose r : ℚ) * higherOrderBernoulli (n + 1) r := by
  let G : ℚ⟦X⟧ := d⁄dX (PowerSeries.stirlingFirstPow ℚ (n - r + 1))
  have hsubst : PowerSeries.subst (PowerSeries.exp ℚ - 1) G * PowerSeries.exp ℚ =
      (1 / ((n - r).factorial : ℚ)) • (PowerSeries.X : ℚ⟦X⟧) ^ (n - r) := by
    have hode := congrArg (PowerSeries.subst (PowerSeries.exp ℚ - 1))
      (PowerSeries.one_add_X_mul_derivative_stirlingFirstPow_succ (R := ℚ) (n - r))
    rw [PowerSeries.subst_mul PowerSeries.HasSubst.exp_sub_one,
      PowerSeries.subst_add PowerSeries.HasSubst.exp_sub_one,
      ← PowerSeries.coe_substAlgHom PowerSeries.HasSubst.exp_sub_one, map_one,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X PowerSeries.HasSubst.exp_sub_one,
      PowerSeries.subst_stirlingFirstPow_exp_sub_one] at hode
    simpa [G, add_sub_cancel, mul_comm (PowerSeries.exp ℚ)] using hode
  have hlag := PowerSeries.coeff_eq_coeff_subst_exp_sub_one_mul G n
  rw [hsubst, smul_mul_assoc, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.sub_le n r), Nat.sub_sub_self hr,
    ← higherOrderBernoulli_div_factorial] at hlag
  have hcoeffG : PowerSeries.coeff n G =
      (-1 : ℚ) ^ r * ((n + 1).stirlingFirst (n - r + 1) : ℚ) / (n.factorial : ℚ) := by
    dsimp only [G]
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_stirlingFirstPow, Algebra.algebraMap_self,
      RingHom.id_apply, Nat.signedStirlingFirst_def, show n + 1 - (n - r + 1) = r by omega,
      Nat.factorial_succ]
    have hnfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hnfac, hn1]
  rw [hcoeffG] at hlag
  have hnfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrfac : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hnrfac : ((n - r).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
  have hch : (n.choose r : ℚ) * (r.factorial : ℚ) * ((n - r).factorial : ℚ) =
      (n.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial hr
  have hsign : (-1 : ℚ) ^ r * (-1 : ℚ) ^ r = 1 := by rw [← mul_pow]; norm_num
  calc ((n + 1).stirlingFirst (n - r + 1) : ℚ)
      = (-1 : ℚ) ^ r * (n.factorial : ℚ) *
          ((-1 : ℚ) ^ r * ((n + 1).stirlingFirst (n - r + 1) : ℚ) / (n.factorial : ℚ)) := by
        field_simp [hnfac]
        linear_combination ((n + 1).stirlingFirst (n - r + 1) : ℚ) * hsign.symm
    _ = (-1 : ℚ) ^ r * (n.factorial : ℚ) *
          (1 / ((n - r).factorial : ℚ) *
            (higherOrderBernoulli (n + 1) r / (r.factorial : ℚ))) := by rw [hlag]
    _ = (-1 : ℚ) ^ r * (n.choose r : ℚ) * higherOrderBernoulli (n + 1) r := by
        rw [← hch]; field_simp [hrfac, hnrfac]

/-- Euler differential operator $\theta(f) = X \frac{\mathrm{d}f}{\mathrm{d}X}$ on formal power
series over $\mathbb{Q}$. -/
noncomputable def eulerOp (f : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.X * d⁄dX f

/-- Definitional unfolding of `eulerOp`. -/
theorem eulerOp_def (f : ℚ⟦X⟧) : eulerOp f = PowerSeries.X * d⁄dX f := rfl

theorem coeff_eulerOp (f : ℚ⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (eulerOp f) = (k : ℚ) * PowerSeries.coeff k f := by
  cases k with
  | zero => simp [eulerOp]
  | succ k =>
    rw [eulerOp, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

@[simp]
theorem eulerOp_one : eulerOp 1 = 0 := by
  ext k; cases k <;> simp [coeff_eulerOp]

@[simp]
theorem eulerOp_C (a : ℚ) : eulerOp (PowerSeries.C a) = 0 := by
  ext k; cases k <;> simp [coeff_eulerOp]

theorem eulerOp_add (f g : ℚ⟦X⟧) : eulerOp (f + g) = eulerOp f + eulerOp g := by
  ext k; simp [coeff_eulerOp, mul_add]

theorem eulerOp_sub (f g : ℚ⟦X⟧) : eulerOp (f - g) = eulerOp f - eulerOp g := by
  ext k; simp [coeff_eulerOp, mul_sub]

theorem eulerOp_C_mul (a : ℚ) (f : ℚ⟦X⟧) :
    eulerOp (PowerSeries.C a * f) = PowerSeries.C a * eulerOp f := by
  ext k; simp [coeff_eulerOp]; ring

theorem eulerOp_mul (f g : ℚ⟦X⟧) : eulerOp (f * g) = eulerOp f * g + f * eulerOp g := by
  dsimp only [eulerOp]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem eulerOp_pow (f : ℚ⟦X⟧) (m : ℕ) :
    eulerOp (f ^ m) = (m : ℚ⟦X⟧) * f ^ (m - 1) * eulerOp f := by
  dsimp only [eulerOp]; rw [PowerSeries.derivative_pow]; ring

theorem eulerOp_X : eulerOp PowerSeries.X = PowerSeries.X := by
  ext k; simp [coeff_eulerOp, PowerSeries.coeff_X]; split_ifs with hk <;> simp [hk]

theorem eulerOp_rescale (a : ℚ) (f : ℚ⟦X⟧) :
    eulerOp (PowerSeries.rescale a f) = PowerSeries.rescale a (eulerOp f) := by
  ext k; simp only [coeff_eulerOp, PowerSeries.coeff_rescale]; ring

theorem eulerOp_rescale_exp (a : ℚ) :
    eulerOp (PowerSeries.rescale a (PowerSeries.exp ℚ)) =
      PowerSeries.C a * PowerSeries.X * PowerSeries.rescale a (PowerSeries.exp ℚ) := by
  ext k
  cases k with
  | zero => simp [coeff_eulerOp]
  | succ k =>
    rw [coeff_eulerOp, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      PowerSeries.coeff_exp, Nat.factorial_succ]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hkfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hkfac, hk1]; rw [pow_succ']

/-- Sign-reversed Bernoulli generating series $F_{-1}(X) = F(-X) = \frac{-X}{\exp(-X) - 1}$ in
$\mathbb{Q}\llbracket X\rrbracket$. -/
noncomputable def bernoulliNeg : ℚ⟦X⟧ :=
  PowerSeries.rescale (-1 : ℚ) (bernoulliPowerSeries ℚ)

/-- Definitional unfolding of `bernoulliNeg`. -/
theorem bernoulliNeg_def : bernoulliNeg = PowerSeries.rescale (-1 : ℚ) (bernoulliPowerSeries ℚ) :=
  rfl

theorem rescale_neg_one_bernoulliNeg :
    PowerSeries.rescale (-1 : ℚ) bernoulliNeg = bernoulliPowerSeries ℚ := by
  rw [bernoulliNeg_def, PowerSeries.rescale_rescale, neg_mul_neg, one_mul,
    PowerSeries.rescale_one, RingHom.id_apply]

theorem bernoulliNeg_eq_mul_exp :
    bernoulliNeg = bernoulliPowerSeries ℚ * PowerSeries.exp ℚ := by
  let F := bernoulliPowerSeries ℚ
  let G := PowerSeries.rescale (-1 : ℚ) F
  let E := PowerSeries.exp ℚ
  have hres := congrArg (PowerSeries.rescale (-1 : ℚ)) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, map_neg, map_one] at hres
  have hexp_inv : E * PowerSeries.rescale (-1 : ℚ) E = 1 := by
    have h1 := PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) (1 : ℚ) (-1 : ℚ)
    simpa [E, PowerSeries.rescale_one, PowerSeries.rescale_zero] using h1
  have hmul : G * (E - 1) = PowerSeries.X * E := by
    linear_combination -E * hres + G * hexp_inv
  change G = F * E
  rw [← PowerSeries.X_mul_inj]
  linear_combination F * hmul - G * bernoulliPowerSeries_mul_exp_sub_one ℚ

theorem bernoulliNeg_eq_add_X : bernoulliNeg = bernoulliPowerSeries ℚ + PowerSeries.X := by
  rw [bernoulliNeg_eq_mul_exp]
  linear_combination bernoulliPowerSeries_mul_exp_sub_one ℚ

theorem eulerOp_bernoulliPowerSeries :
    eulerOp (bernoulliPowerSeries ℚ) = bernoulliPowerSeries ℚ * (1 - bernoulliNeg) := by
  have hsq := PowerSeries.bernoulliPowerSeries_sq ℚ
  rw [bernoulliNeg_eq_add_X]
  dsimp only [eulerOp]
  linear_combination hsq

theorem eulerOp_bernoulliNeg :
    eulerOp bernoulliNeg = bernoulliNeg * (1 - bernoulliPowerSeries ℚ) := by
  conv_lhs => unfold bernoulliNeg
  rw [eulerOp_rescale, eulerOp_bernoulliPowerSeries, map_mul, map_sub, map_one]
  dsimp only [bernoulliNeg]
  rw [PowerSeries.rescale_rescale, neg_mul_neg, one_mul, PowerSeries.rescale_one, RingHom.id_apply]

theorem eulerOp_rescale_bernoulli {ε : ℚ} (hε : ε = 1 ∨ ε = -1) :
    eulerOp (PowerSeries.rescale (-ε) (bernoulliPowerSeries ℚ)) =
      PowerSeries.rescale (-ε) (bernoulliPowerSeries ℚ) *
        (1 - PowerSeries.rescale ε (bernoulliPowerSeries ℚ)) := by
  rcases hε with rfl | rfl
  · rw [PowerSeries.rescale_one, RingHom.id_apply]
    exact eulerOp_bernoulliNeg
  · rw [neg_neg, PowerSeries.rescale_one, RingHom.id_apply]
    exact eulerOp_bernoulliPowerSeries

theorem coeff_rescale_bernoulli_pow (a : ℚ) (m r : ℕ) :
    PowerSeries.coeff r (PowerSeries.rescale a (bernoulliPowerSeries ℚ) ^ m) =
      a ^ r * higherOrderBernoulli m r / (r.factorial : ℚ) := by
  rw [← map_pow, PowerSeries.coeff_rescale, ← higherOrderBernoulli_div_factorial, mul_div_assoc]

/-! ### 4. Truncated Power-Series Congruences Modulo $(p, X^{n + 2})$ -/

/-- A formal power series $f \in \mathbb{Q}\llbracket X\rrbracket$ has $p$-integral coefficients
up to degree $N$ (strictly below $N$). -/
def psIntUpTo (p N : ℕ) (f : ℚ⟦X⟧) : Prop :=
  ∀ k < N, Rat.IsModIntegral p (PowerSeries.coeff k f)

/-- Congruence modulo $(p, X^N)$ between two formal power series
$f, g \in \mathbb{Q}\llbracket X\rrbracket$, meaning all coefficients at degree $k < N$ satisfy
`Rat.QModEq p`. -/
def psModEqUpTo (p N : ℕ) (f g : ℚ⟦X⟧) : Prop :=
  ∀ k < N, Rat.QModEq p (PowerSeries.coeff k f) (PowerSeries.coeff k g)

theorem psIntUpTo_one (p N : ℕ) : psIntUpTo p N 1 := fun k _ ↦ by
  rw [PowerSeries.coeff_one]
  split_ifs <;> [exact Rat.isModIntegral_one p; exact Rat.isModIntegral_zero p]

theorem psIntUpTo_C {p N : ℕ} {c : ℚ} (hc : Rat.IsModIntegral p c) :
    psIntUpTo p N (PowerSeries.C c) := fun k _ ↦ by
  rw [PowerSeries.coeff_C]
  split_ifs <;> [exact hc; exact Rat.isModIntegral_zero p]

theorem psIntUpTo_sub {p N : ℕ} {f g : ℚ⟦X⟧} (hf : psIntUpTo p N f)
    (hg : psIntUpTo p N g) : psIntUpTo p N (f - g) := fun k hk ↦ by
  rw [map_sub]; exact (hf k hk).sub (hg k hk)

theorem psIntUpTo_mul {p N : ℕ} {f g : ℚ⟦X⟧} (hf : psIntUpTo p N f)
    (hg : psIntUpTo p N g) : psIntUpTo p N (f * g) := fun k hk ↦ by
  rw [PowerSeries.coeff_mul]
  refine Rat.isModIntegral_sum _ _ fun x hx ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hx
  exact (hf x.1 (by omega)).mul (hg x.2 (by omega))

theorem psIntUpTo_pow {p N : ℕ} {f : ℚ⟦X⟧} (hf : psIntUpTo p N f) (m : ℕ) :
    psIntUpTo p N (f ^ m) := by
  induction m with
  | zero => exact psIntUpTo_one p N
  | succ m ih => rw [pow_succ]; exact psIntUpTo_mul ih hf

theorem psModEqUpTo_mul_left {p N : ℕ} {f g₁ g₂ : ℚ⟦X⟧} (hf : psIntUpTo p N f)
    (h : psModEqUpTo p N g₁ g₂) : psModEqUpTo p N (f * g₁) (f * g₂) := fun k hk ↦ by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Rat.QModEq.sum _ fun x hx ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hx
  exact (h x.2 (by omega)).mul_left (hf x.1 (by omega))

theorem psModEqUpTo_mul {p N : ℕ} {f₁ f₂ g₁ g₂ : ℚ⟦X⟧} (hf₁ : psIntUpTo p N f₁)
    (hg₂ : psIntUpTo p N g₂) (h₁ : psModEqUpTo p N f₁ f₂) (h₂ : psModEqUpTo p N g₁ g₂) :
    psModEqUpTo p N (f₁ * g₁) (f₂ * g₂) := fun k hk ↦
  (psModEqUpTo_mul_left hf₁ h₂ k hk).trans (by
    rw [mul_comm f₁ g₂, mul_comm f₂ g₂]
    exact psModEqUpTo_mul_left hg₂ h₁ k hk)

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {V : ℚ⟦X⟧}
    (hV : PowerSeries.constantCoeff V = 0) {k j : ℕ} (hkj : k < j) :
    PowerSeries.coeff k (V ^ j) = 0 := by
  induction j generalizing k with
  | zero => omega
  | succ j ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hx
    rcases eq_or_ne x.1 0 with hx0 | hx0
    · rw [hx0, PowerSeries.coeff_zero_eq_constantCoeff, hV, zero_mul]
    · rw [ih (by omega), mul_zero]

theorem psModEqUpTo_pow_prime {p N : ℕ} [Fact p.Prime] (hNp : N ≤ p) {U : ℚ⟦X⟧}
    (hU0 : PowerSeries.constantCoeff U = 1) (hUint : psIntUpTo p N U) :
    psModEqUpTo p N (U ^ p) 1 := by
  let V : ℚ⟦X⟧ := U - 1
  have hV0 : PowerSeries.constantCoeff V = 0 := by simp [V, hU0]
  have hVint : psIntUpTo p N V := psIntUpTo_sub hUint (psIntUpTo_one p N)
  have hUV : U = V + 1 := by simp [V]
  intro k hk
  rw [hUV, add_pow, map_sum, Finset.sum_range_succ' _ p]
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  have hsum0 : Rat.QModEq p
      (∑ m ∈ Finset.range p,
        PowerSeries.coeff k (V ^ (m + 1) * 1 ^ (p - (m + 1)) * (p.choose (m + 1) : ℚ⟦X⟧)))
      0 := by
    refine Rat.QModEq.sum (Finset.range p) (g := fun _ ↦ 0) (fun m hm ↦ ?_) |>.trans (by simp)
    have hmp : m < p := Finset.mem_range.mp hm
    have hterm : PowerSeries.coeff k
        (V ^ (m + 1) * 1 ^ (p - (m + 1)) * (p.choose (m + 1) : ℚ⟦X⟧)) =
        ((p.choose (m + 1) : ℕ) : ℚ) * PowerSeries.coeff k (V ^ (m + 1)) := by
      rw [one_pow, mul_one, mul_comm (V ^ (m + 1)),
        ← map_natCast (PowerSeries.C (R := ℚ)), PowerSeries.coeff_C_mul]
    rw [hterm]
    rcases eq_or_lt_of_le (by omega : m + 1 ≤ p) with heq | hlt
    · rw [heq, coeff_pow_eq_zero_of_constantCoeff_zero hV0 (by omega), mul_zero]
    · have hdvd : p ∣ p.choose (m + 1) :=
        (Fact.out : p.Prime).dvd_choose_self (Nat.succ_ne_zero m) hlt
      have hch0 : Rat.QModEq p ((p.choose (m + 1) : ℕ) : ℚ) 0 := by
        change Rat.QModEq p (((p.choose (m + 1) : ℕ) : ℤ) : ℚ) ((0 : ℤ) : ℚ)
        rw [Rat.qModEq_intCast_iff, Int.modEq_zero_iff_dvd]
        exact Int.natCast_dvd_natCast.mpr hdvd
      simpa using hch0.mul_right (psIntUpTo_pow hVint (m + 1) k hk)
  simpa using hsum0.add (Rat.QModEq.refl p (PowerSeries.coeff k 1))

theorem psIntUpTo_bernoulliPowerSeries {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    psIntUpTo p ((p - 1) / 2 + 2) (bernoulliPowerSeries ℚ) := fun k hk ↦ by
  rw [bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
  exact (isModIntegral_bernoulli_of_le_half_succ hp (by omega)).div_natCast
    (Nat.factorial_ne_zero k) (coprime_factorial_of_lt_prime (by omega))

theorem psIntUpTo_bernoulliNeg {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    psIntUpTo p ((p - 1) / 2 + 2) bernoulliNeg := fun k hk ↦ by
  dsimp only [bernoulliNeg]
  rw [PowerSeries.coeff_rescale]
  exact ((Rat.isModIntegral_intCast p (-1)).pow k).mul (psIntUpTo_bernoulliPowerSeries hp k hk)

theorem psIntUpTo_rescale_exp {p : ℕ} [Fact p.Prime] {a : ℚ}
    (ha : Rat.IsModIntegral p a) {N : ℕ} (hNp : N ≤ p) :
    psIntUpTo p N (PowerSeries.rescale a (PowerSeries.exp ℚ)) := fun k hk ↦ by
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self,
    RingHom.id_apply, mul_one_div]
  exact (ha.pow k).div_natCast (Nat.factorial_ne_zero k) (coprime_factorial_of_lt_prime (by omega))

theorem prime_gt_three_two_mul_half_add_one {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    2 * ((p - 1) / 2) + 1 = p ∧ 2 ≤ (p - 1) / 2 := by
  have hp4 : p ≠ 4 := fun h ↦ absurd (h ▸ (Fact.out : p.Prime)) (by decide)
  obtain ⟨t, ht⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  omega

theorem psModEqUpTo_bernoulliPowerSeries_pow {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    let n := (p - 1) / 2
    psModEqUpTo p (n + 2) (bernoulliPowerSeries ℚ ^ (2 * n + 2)) (bernoulliPowerSeries ℚ) := by
  dsimp only
  set n := (p - 1) / 2
  obtain ⟨h2n1, _⟩ := prime_gt_three_two_mul_half_add_one hp
  have hpow : bernoulliPowerSeries ℚ ^ (2 * n + 2) =
      bernoulliPowerSeries ℚ * bernoulliPowerSeries ℚ ^ p := by
    rw [show 2 * n + 2 = p + 1 by omega, pow_succ']
  have hF0 : PowerSeries.constantCoeff (bernoulliPowerSeries ℚ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, bernoulliPowerSeries, PowerSeries.coeff_mk]
    simp
  have hmod := psModEqUpTo_mul_left (psIntUpTo_bernoulliPowerSeries hp)
    (psModEqUpTo_pow_prime (by omega : n + 2 ≤ p) hF0 (psIntUpTo_bernoulliPowerSeries hp))
  rwa [← hpow, mul_one] at hmod

theorem psModEqUpTo_bernoulliNeg_pow {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    let n := (p - 1) / 2
    psModEqUpTo p (n + 2) ((bernoulliNeg * bernoulliNeg) ^ (n + 1)) bernoulliNeg := by
  dsimp only
  set n := (p - 1) / 2
  obtain ⟨h2n1, _⟩ := prime_gt_three_two_mul_half_add_one hp
  have hpow : (bernoulliNeg * bernoulliNeg) ^ (n + 1) = bernoulliNeg * bernoulliNeg ^ p := by
    rw [← sq, ← pow_mul, show 2 * (n + 1) = p + 1 by omega, pow_succ']
  have hG0 : PowerSeries.constantCoeff bernoulliNeg = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    dsimp only [bernoulliNeg]
    rw [PowerSeries.coeff_rescale, pow_zero, one_mul, bernoulliPowerSeries, PowerSeries.coeff_mk]
    simp
  have hmod := psModEqUpTo_mul_left (psIntUpTo_bernoulliNeg hp)
    (psModEqUpTo_pow_prime (by omega : n + 2 ≤ p) hG0 (psIntUpTo_bernoulliNeg hp))
  rwa [← hpow, mul_one] at hmod

theorem qModEq_half_sub_one {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    Rat.QModEq p (((p - 1) / 2 : ℕ) : ℚ) (-1 / 2 : ℚ) := by
  obtain ⟨h2n1, _⟩ := prime_gt_three_two_mul_half_add_one hp
  have h2cop : (2 : ℕ).Coprime p := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦ by
    have := (Fact.out : p.Prime).eq_one_or_self_of_dvd 2 hd; omega
  have hEq : (((p - 1) / 2 : ℕ) : ℚ) - (-1 / 2 : ℚ) = ((p : ℤ) : ℚ) / (2 : ℕ) := by
    have hQ : 2 * (((p - 1) / 2 : ℕ) : ℚ) + 1 = (p : ℚ) := by exact_mod_cast h2n1
    push_cast; linarith
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div two_ne_zero h2cop hEq
  exact ⟨hPair.1, hPair.2 (dvd_refl _)⟩

theorem qModEq_inv_half_add_one {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    Rat.QModEq p (1 / ((((p - 1) / 2 : ℕ) : ℚ) + 1)) (2 : ℚ) := by
  set n := (p - 1) / 2
  obtain ⟨h2n1, _⟩ := prime_gt_three_two_mul_half_add_one hp
  have hn1_cop : (n + 1).Coprime p :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega).symm
  have hn1_ne : (((n + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have hEq : 1 / ((n : ℚ) + 1) - (2 : ℚ) = (-(p : ℤ) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
    have hQ : 2 * (n : ℚ) + 1 = (p : ℚ) := by exact_mod_cast h2n1
    push_cast at hn1_ne ⊢; field_simp [hn1_ne]; linarith
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div (Nat.succ_ne_zero n) hn1_cop hEq
  exact ⟨hPair.1, hPair.2 (dvd_neg.mpr (dvd_refl _))⟩

theorem psModEqUpTo_bernoulliPair_pow {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    let n := (p - 1) / 2
    psModEqUpTo p (n + 2)
      ((bernoulliPowerSeries ℚ * bernoulliNeg) ^ (n + 1))
      (PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ)) := by
  dsimp only
  set n := (p - 1) / 2
  have hpair : (bernoulliPowerSeries ℚ * bernoulliNeg) ^ (n + 1) =
      bernoulliPowerSeries ℚ ^ (2 * n + 2) *
        PowerSeries.rescale ((n : ℚ) + 1) (PowerSeries.exp ℚ) := by
    rw [bernoulliNeg_eq_mul_exp, mul_pow, mul_pow, ← mul_assoc, ← pow_add,
      show (n + 1) + (n + 1) = 2 * n + 2 by omega, PowerSeries.exp_pow_eq_rescale_exp,
      Nat.cast_add, Nat.cast_one]
  have hH : PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ) =
      bernoulliPowerSeries ℚ * PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) := by
    rw [PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp, pow_one]
  have hn1_mod : Rat.QModEq p ((n : ℚ) + 1) (1 / 2 : ℚ) := by
    simpa [show (-1 / 2 : ℚ) + 1 = 1 / 2 by norm_num] using
      (qModEq_half_sub_one hp).add (Rat.QModEq.refl p 1)
  have hn1_int : Rat.IsModIntegral p ((n : ℚ) + 1) :=
    (Rat.isModIntegral_natCast p n).add (Rat.isModIntegral_one p)
  have hhalf_int : Rat.IsModIntegral p (1 / 2 : ℚ) := by
    rw [show (1 / 2 : ℚ) = (1 : ℤ) / (2 : ℚ) ^ 1 by norm_num]
    exact isModIntegral_const_div_two_pow hp 1 1
  have hexp_mod : psModEqUpTo p (n + 2)
      (PowerSeries.rescale ((n : ℚ) + 1) (PowerSeries.exp ℚ))
      (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)) := fun k hk ↦ by
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply]
    have hfac_int : Rat.IsModIntegral p (1 / (k.factorial : ℚ)) :=
      (Rat.isModIntegral_one p).div_natCast (Nat.factorial_ne_zero k)
        (coprime_factorial_of_lt_prime (by omega))
    exact (hn1_mod.pow hn1_int k).mul_right hfac_int
  rw [hpair, hH]
  exact psModEqUpTo_mul
    (psIntUpTo_pow (psIntUpTo_bernoulliPowerSeries hp) (2 * n + 2))
    (psIntUpTo_rescale_exp hhalf_int (by omega))
    (psModEqUpTo_bernoulliPowerSeries_pow hp)
    hexp_mod

end Papers.arxiv_2609_23684
