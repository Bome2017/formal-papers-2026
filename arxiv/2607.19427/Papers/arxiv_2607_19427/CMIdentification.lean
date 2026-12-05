module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Integral magneticity of the
   level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction", arXiv:2607.19427,
   https://arxiv.org/abs/2607.19427. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19427.CMLipschitz
public import Papers.arxiv_2607_19427.CMRational
public import Papers.arxiv_2607_19427.Dictionary
public import Papers.arxiv_2607_19427.Rademacher
public import Papers.arxiv_2607_19427.VectorForms

import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
import Mathlib.Algebra.Field.GeomSum

/-!
# Full CM Identifications, Theta-Lift Coefficient Formula, and Odd-Prime Magneticity

Formalization of Theorem 5.3 (`thm:CM-identification`), Proposition 6.1 (`prop:lift-formula`),
and Corollary 6.2 (`cor:odd`) of Alex Shvets, *Integral magneticity of the level-two K3 packet:
CM theta lifts and a 2-isogeny trace contraction* (`arXiv:2607.19427v1`), proved under standard
Lean axioms:

1. Direct Ramanujan-sum reindexing proof of the specialized theta-lift coefficient formula
   `prop_lift_formula_of_rademacher`, specialized to `F_{-8, 0}` (`prop_lift_formula_F8`) and
   `F_{-4, 2}` (`prop_lift_formula_F4`).
2. First-coefficient evaluations `F8Coeff_one : F8Coeff 1 = -320` and
   `F4Coeff_one : F4Coeff 1 = 32`.
3. Unconditional CM identifications `F_{-8, 0} = -64 C₆ₐ` (`F8Form_eq_neg_sixtyFour_C6aFun`,
   `F8Coeff_eq_neg_sixtyFour_c6aCoeff`) and `F_{-4, 2} = 32 C₆_b` (`F4Form_eq_thirtyTwo_C6bFun`,
   `F4Coeff_eq_thirtyTwo_c6bCoeff`).
4. Odd-prime magneticity `c₆ₐ(n) / n² ∈ ℤ[1/2]` and `c₆_b(n) / n² ∈ ℤ[1/2]` for all `n ≥ 1`
   (`odd_prime_magneticity_c6a`, `odd_prime_magneticity_c6b`).

## Source correspondence

* Section 5, Theorem 5.3 (`\label{thm:CM-identification}`, `\label{eq:CM-identification}`,
  `\label{eq:F-first-from-P}`, `\label{eq:F-first}`): `F8Coeff_one`, `F4Coeff_one`,
  `F8Form_eq_neg_sixtyFour_C6aFun`, `F8Coeff_eq_neg_sixtyFour_c6aCoeff`,
  `F4Form_eq_thirtyTwo_C6bFun`, `F4Coeff_eq_thirtyTwo_c6bCoeff`.
* Section 6, Proposition 6.1 (`\label{prop:lift-formula}`, `\label{eq:F8-coeff}`,
  `\label{eq:F4-coeff}`): `prop_lift_formula_of_rademacher`, `prop_lift_formula_F8`,
  `prop_lift_formula_F4`.
* Section 6, Corollary 6.2 (`\label{cor:odd}`, `\label{eq:odd}`): `odd_prime_magneticity_c6a`,
  `odd_prime_magneticity_c6b`.
-/

namespace Papers.arxiv_2607_19427

open Complex Filter Finset
open UpperHalfPlane hiding I
open PaperLib

public section

/-! ### 1. Ramanujan-Sum Congruence and Geometric-Sum Helpers -/

private def cmLiftM (m₀ : ℕ) (r₀ : ZMod 4) (l : ℕ) : ℕ :=
  ((((r₀.val : ℤ) + 4 * (l : ℤ)) ^ 2 + (m₀ : ℤ)) / 8).toNat

private lemma eight_mul_cmLiftM {m₀ : ℕ} {r₀ : ZMod 4} (hm₀_sum : m₀ + r₀.val ^ 2 = 8)
    (l : ℕ) :
    8 * (cmLiftM m₀ r₀ l : ℤ) = ((r₀.val : ℤ) + 4 * (l : ℤ)) ^ 2 + (m₀ : ℤ) := by
  have hm0 : (m₀ : ℤ) + (r₀.val : ℤ) ^ 2 = 8 := by exact_mod_cast hm₀_sum
  have hdiv : ((r₀.val : ℤ) + 4 * (l : ℤ)) ^ 2 + (m₀ : ℤ) =
      8 * (1 + (r₀.val : ℤ) * (l : ℤ) + 2 * (l : ℤ) ^ 2) := by linear_combination hm0
  have hnonneg : 0 ≤ (((r₀.val : ℤ) + 4 * (l : ℤ)) ^ 2 + (m₀ : ℤ)) / 8 := by
    rw [hdiv]; positivity
  dsimp only [cmLiftM]; rw [Int.toNat_of_nonneg hnonneg]; omega

private lemma ramanujanSum_eq_of_zmod_eq {c M₁ M₂ : ℕ} (_hc : 1 ≤ c)
    (hmod : (M₁ : ZMod c) = (M₂ : ZMod c)) :
    Nat.ramanujanSum c M₁ = Nat.ramanujanSum c M₂ := by
  have hdiv : ∀ d : ℕ, d ∣ c → (d ∣ M₁ ↔ d ∣ M₂) := fun d hd ↦ by
    obtain ⟨k, hk⟩ : (c : ℤ) ∣ (M₁ : ℤ) - (M₂ : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hmod]
    have hdZ : (d : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.mpr hd
    have hdiff : (d : ℤ) ∣ (M₁ : ℤ) - (M₂ : ℤ) := hdZ.trans ⟨k, hk⟩
    constructor
    · intro h1
      exact Int.natCast_dvd_natCast.mp (by
        simpa using dvd_sub (Int.natCast_dvd_natCast.mpr h1) hdiff)
    · intro h2
      exact Int.natCast_dvd_natCast.mp (by
        simpa using dvd_add hdiff (Int.natCast_dvd_natCast.mpr h2))
  have hgcd : c.gcd M₁ = c.gcd M₂ := Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left c M₁)
      ((hdiv (c.gcd M₁) (Nat.gcd_dvd_left c M₁)).mp (Nat.gcd_dvd_right c M₁)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left c M₂)
      ((hdiv (c.gcd M₂) (Nat.gcd_dvd_left c M₂)).mpr (Nat.gcd_dvd_right c M₂)))
  simp only [Nat.ramanujanSum_def, hgcd]

private lemma cmLiftM_modEq_add_mul {m₀ : ℕ} {r₀ : ZMod 4} (hm₀_sum : m₀ + r₀.val ^ 2 = 8)
    {c : ℕ} (_hc : 1 ≤ c) (u j : ℕ) :
    (cmLiftM m₀ r₀ (u + c * j) : ZMod c) = (cmLiftM m₀ r₀ u : ZMod c) := by
  rw [← sub_eq_zero, ← Int.cast_natCast (R := ZMod c), ← Int.cast_natCast (R := ZMod c),
    ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h8 : 8 * ((cmLiftM m₀ r₀ (u + c * j) : ℤ) - (cmLiftM m₀ r₀ u : ℤ)) =
      8 * ((c : ℤ) * ((j : ℤ) * ((r₀.val : ℤ) + 4 * (u : ℤ) + 2 * (c : ℤ) * (j : ℤ)))) := by
    rw [mul_sub, eight_mul_cmLiftM hm₀_sum, eight_mul_cmLiftM hm₀_sum]
    push_cast; ring
  have hsub : (cmLiftM m₀ r₀ (u + c * j) : ℤ) - (cmLiftM m₀ r₀ u : ℤ) =
      (c : ℤ) * ((j : ℤ) * ((r₀.val : ℤ) + 4 * (u : ℤ) + 2 * (c : ℤ) * (j : ℤ))) :=
    mul_left_cancel₀ (by decide : (8 : ℤ) ≠ 0) h8
  exact ⟨_, hsub⟩

private lemma ramanujanSum_cmLiftM_add_mul {m₀ : ℕ} {r₀ : ZMod 4} (hm₀_sum : m₀ + r₀.val ^ 2 = 8)
    {c : ℕ} (hc : 1 ≤ c) (u j : ℕ) :
    Nat.ramanujanSum c (cmLiftM m₀ r₀ (u + c * j)) = Nat.ramanujanSum c (cmLiftM m₀ r₀ u) :=
  ramanujanSum_eq_of_zmod_eq hc (cmLiftM_modEq_add_mul hm₀_sum hc u j)

private lemma ramanujanSum_reflect_sum {m₀ s c : ℕ} (hc : 1 ≤ c) {r₀ : ZMod 4}
    (hm₀_sum : m₀ + r₀.val ^ 2 = 8) (hr₀_neg : -r₀ = r₀) :
    ∑ u ∈ Finset.range c,
        Complex.exp ((Real.pi : ℂ) * Complex.I * (s : ℂ) * ((r₀.val : ℂ) + 4 * (u : ℂ)) /
          (2 * (c : ℂ))) *
        (Nat.ramanujanSum c (cmLiftM m₀ r₀ u) : ℂ) =
      ∑ u ∈ Finset.range c,
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) * ((r₀.val : ℂ) + 4 * (u : ℂ)) /
          (2 * (c : ℂ))) *
        (Nat.ramanujanSum c (cmLiftM m₀ r₀ u) : ℂ) := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr₀_cases : r₀ = 0 ∨ r₀ = 2 := (by decide : ∀ r : ZMod 4, -r = r → r = 0 ∨ r = 2) r₀ hr₀_neg
  rcases hr₀_cases with rfl | rfl
  · let φ : ℕ → ℕ := fun u ↦ if u = 0 then 0 else c - u
    have hφ_mem : ∀ u ∈ Finset.range c, φ u ∈ Finset.range c := fun u hu ↦ by
      rw [Finset.mem_range] at hu ⊢; dsimp [φ]; split_ifs <;> omega
    have hφ_inv : ∀ u ∈ Finset.range c, φ (φ u) = u := fun u hu ↦ by
      rw [Finset.mem_range] at hu; dsimp [φ]; split_ifs <;> omega
    refine Finset.sum_nbij φ hφ_mem
      (fun a ha b hb hab ↦ by rw [← hφ_inv a ha, ← hφ_inv b hb, hab])
      (fun b hb ↦ ⟨φ b, hφ_mem b hb, hφ_inv b hb⟩) fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    by_cases hu0 : u = 0
    · subst hu0; simp [φ]
    · have huc : u ≤ c := hu.le
      have hφu : φ u = c - u := by simp [φ, hu0]
      have hexp : (Real.pi : ℂ) * Complex.I * (s : ℂ) *
          (((0 : ZMod 4).val : ℂ) + 4 * (u : ℂ)) / (2 * (c : ℂ)) =
          -(Real.pi : ℂ) * Complex.I * (s : ℂ) *
            (((0 : ZMod 4).val : ℂ) + 4 * ((c - u : ℕ) : ℂ)) / (2 * (c : ℂ)) +
            ((s : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [Nat.cast_sub huc, show (0 : ZMod 4).val = 0 by decide]
        push_cast; field_simp [hcC]; ring
      have hmod : (cmLiftM m₀ 0 (c - u) : ZMod c) = (cmLiftM m₀ 0 u : ZMod c) := by
        rw [← sub_eq_zero, ← Int.cast_natCast (R := ZMod c),
          ← Int.cast_natCast (R := ZMod c), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
        have h8 : 8 * ((cmLiftM m₀ 0 (c - u) : ℤ) - (cmLiftM m₀ 0 u : ℤ)) =
            8 * ((c : ℤ) * (2 * (c : ℤ) - 4 * (u : ℤ))) := by
          rw [mul_sub, eight_mul_cmLiftM hm₀_sum, eight_mul_cmLiftM hm₀_sum, Nat.cast_sub huc]
          simp only [ZMod.val_zero, Nat.cast_zero, zero_add]; ring
        exact ⟨2 * (c : ℤ) - 4 * (u : ℤ), mul_left_cancel₀ (by decide : (8 : ℤ) ≠ 0) h8⟩
      rw [hφu, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        ramanujanSum_eq_of_zmod_eq hc hmod]
  · let φ : ℕ → ℕ := fun u ↦ c - 1 - u
    have hφ_mem : ∀ u ∈ Finset.range c, φ u ∈ Finset.range c := fun u hu ↦ by
      rw [Finset.mem_range] at hu ⊢; dsimp [φ]; omega
    have hφ_inv : ∀ u ∈ Finset.range c, φ (φ u) = u := fun u hu ↦ by
      rw [Finset.mem_range] at hu; dsimp [φ]; omega
    refine Finset.sum_nbij φ hφ_mem
      (fun a ha b hb hab ↦ by rw [← hφ_inv a ha, ← hφ_inv b hb, hab])
      (fun b hb ↦ ⟨φ b, hφ_mem b hb, hφ_inv b hb⟩) fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    have huc : u ≤ c - 1 := by omega
    have hc1 : 1 ≤ c := hc
    have hexp : (Real.pi : ℂ) * Complex.I * (s : ℂ) *
        (((2 : ZMod 4).val : ℂ) + 4 * (u : ℂ)) / (2 * (c : ℂ)) =
        -(Real.pi : ℂ) * Complex.I * (s : ℂ) *
          (((2 : ZMod 4).val : ℂ) + 4 * ((c - 1 - u : ℕ) : ℂ)) / (2 * (c : ℂ)) +
          ((s : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [Nat.cast_sub huc, Nat.cast_sub hc1, show (2 : ZMod 4).val = 2 by decide]
      push_cast; field_simp [hcC]; ring
    have hmod : (cmLiftM m₀ 2 (c - 1 - u) : ZMod c) = (cmLiftM m₀ 2 u : ZMod c) := by
      rw [← sub_eq_zero, ← Int.cast_natCast (R := ZMod c),
        ← Int.cast_natCast (R := ZMod c), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h8 : 8 * ((cmLiftM m₀ 2 (c - 1 - u) : ℤ) - (cmLiftM m₀ 2 u : ℤ)) =
          8 * ((c : ℤ) * (2 * (c : ℤ) - 2 - 4 * (u : ℤ))) := by
        rw [mul_sub, eight_mul_cmLiftM hm₀_sum, eight_mul_cmLiftM hm₀_sum, Nat.cast_sub huc,
          Nat.cast_sub hc1]
        simp only [show (2 : ZMod 4).val = 2 by decide]; ring
      exact ⟨2 * (c : ℤ) - 2 - 4 * (u : ℤ), mul_left_cancel₀ (by decide : (8 : ℤ) ≠ 0) h8⟩
    change _ = Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) *
        (((2 : ZMod 4).val : ℂ) + 4 * ((c - 1 - u : ℕ) : ℂ)) / (2 * (c : ℂ))) *
      (Nat.ramanujanSum c (cmLiftM m₀ 2 (c - 1 - u)) : ℂ)
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      ramanujanSum_eq_of_zmod_eq hc hmod]

private lemma sum_range_exp_two_pi_I_div {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∑ j ∈ Finset.range m,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (j : ℂ) / (m : ℂ)) =
      if m ∣ n then (m : ℂ) else 0 := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ))
  have hterm : ∀ j : ℕ, Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (j : ℂ) / (m : ℂ)) = (ζ ^ n) ^ j := fun j ↦ by
    dsimp [ζ]; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm]
  have hpow : ζ ^ n = 1 ↔ m ∣ n := Complex.exp_two_pi_I_div_pow_eq_one_iff hm n
  by_cases hmn : m ∣ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmn h, hpow.mpr hmn]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmn, geom_sum_eq (hpow.not.mpr hmn), ← pow_mul,
      mul_comm n m, pow_mul, (Complex.exp_two_pi_I_div_pow_eq_one_iff hm m).mpr dvd_rfl, one_pow,
      sub_self, zero_div]

/-! ### 2. Specialized Theta-Lift Coefficient Formula (Proposition 6.1) -/

private lemma cmInnerSum_eq_sum_divisors {m₀ : ℕ} {r₀ : ZMod 4} (hm₀_sum : m₀ + r₀.val ^ 2 = 8)
    (hr₀_neg : -r₀ = r₀) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    cmInnerSum (-(m₀ : ℤ)) r₀ n k =
      ∑ m ∈ n.divisors with m ∣ k,
        (1 / ((k / m : ℕ) : ℂ)) * ∑ u ∈ Finset.range (k / m),
          Complex.exp (-(Real.pi : ℂ) * Complex.I * ((n / m : ℕ) : ℂ) *
              ((r₀.val : ℂ) + 4 * (u : ℂ)) / (2 * ((k / m : ℕ) : ℂ))) *
            (Nat.ramanujanSum (k / m) (cmLiftM m₀ r₀ u) : ℂ) := by
  have hk0 : k ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hdvd_iff : ∀ l : ℕ,
      (8 * (k : ℤ)) ∣ (((r₀.val : ℤ) + 4 * (l : ℤ)) ^ 2 - (-(m₀ : ℤ))) ↔
        k ∣ cmLiftM m₀ r₀ l := fun l ↦ by
    rw [sub_neg_eq_add, ← eight_mul_cmLiftM hm₀_sum l,
      Int.mul_dvd_mul_iff_left (by decide : (8 : ℤ) ≠ 0), Int.natCast_dvd_natCast]
  rw [cmInnerSum_def, Finset.sum_filter]
  have h_ind : ∀ l : ℕ, (if (8 * (k : ℤ)) ∣ (((r₀.val : ℤ) + 4 * (l : ℤ)) ^ 2 - (-(m₀ : ℤ)))
      then Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) *
        ((r₀.val : ℂ) + 4 * (l : ℂ)) / (2 * (k : ℂ))) else 0) =
      ∑ c ∈ k.divisors, (1 / (k : ℂ)) *
        (Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) *
          ((r₀.val : ℂ) + 4 * (l : ℂ)) / (2 * (k : ℂ))) *
          (Nat.ramanujanSum c (cmLiftM m₀ r₀ l) : ℂ)) := fun l ↦ by
    have hram : (if k ∣ cmLiftM m₀ r₀ l then (k : ℂ) else 0) =
        ∑ c ∈ k.divisors, (Nat.ramanujanSum c (cmLiftM m₀ r₀ l) : ℂ) := by
      have h := congrArg (Int.cast : ℤ → ℂ) (Nat.sum_divisors_ramanujanSum hk0 (cmLiftM m₀ r₀ l))
      push_cast at h; exact h.symm
    simp only [hdvd_iff l]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← hram]
    split_ifs <;> [field_simp [hkC]; simp]
  simp_rw [h_ind]
  rw [Finset.sum_comm]
  have hc_term : ∀ c ∈ k.divisors,
      (∑ l ∈ Finset.range k, (1 / (k : ℂ)) *
        (Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) *
          ((r₀.val : ℂ) + 4 * (l : ℂ)) / (2 * (k : ℂ))) *
          (Nat.ramanujanSum c (cmLiftM m₀ r₀ l) : ℂ))) =
      if (k / c) ∣ n then
        (1 / (c : ℂ)) * ∑ u ∈ Finset.range c,
          Complex.exp (-(Real.pi : ℂ) * Complex.I * ((n / (k / c) : ℕ) : ℂ) *
              ((r₀.val : ℂ) + 4 * (u : ℂ)) / (2 * (c : ℂ))) *
            (Nat.ramanujanSum c (cmLiftM m₀ r₀ u) : ℂ)
      else 0 := fun c hc ↦ by
    have hcd : c ∣ k := Nat.dvd_of_mem_divisors hc
    have hc1 : 1 ≤ c := Nat.pos_of_dvd_of_pos hcd hk
    let m : ℕ := k / c
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hk hcd) hc1
    have hkm : c * m = k := Nat.mul_div_cancel' hcd
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_eq : (k : ℂ) = (c : ℂ) * (m : ℂ) := by exact_mod_cast hkm.symm
    rw [← Finset.mul_sum]
    have hsplit : ∑ l ∈ Finset.range k,
          Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) *
            ((r₀.val : ℂ) + 4 * (l : ℂ)) / (2 * (k : ℂ))) *
            (Nat.ramanujanSum c (cmLiftM m₀ r₀ l) : ℂ) =
        ∑ u ∈ Finset.range c, ∑ j ∈ Finset.range m,
          Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) *
            ((r₀.val : ℂ) + 4 * ((u + c * j : ℕ) : ℂ)) / (2 * (k : ℂ))) *
            (Nat.ramanujanSum c (cmLiftM m₀ r₀ (u + c * j)) : ℂ) := by
      rw [← hkm, ← Finset.sum_product']
      refine Finset.sum_nbij (fun x ↦ (x % c, x / c))
        (fun x hx ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hc1),
          Finset.mem_range.mpr (by
            rw [Finset.mem_range] at hx; rw [mul_comm] at hx
            exact (Nat.div_lt_iff_lt_mul hc1).mpr hx)⟩)
        (fun a _ b _ hab ↦ by
          have h1 : a % c = b % c := congrArg Prod.fst hab
          have h2 : a / c = b / c := congrArg Prod.snd hab
          rw [← Nat.mod_add_div a c, ← Nat.mod_add_div b c, h1, h2])
        (fun ⟨u, j⟩ hp ↦ by
          obtain ⟨hu, hj⟩ := Finset.mem_product.mp hp
          rw [Finset.mem_range] at hu hj
          refine ⟨u + c * j, Finset.mem_range.mpr (by nlinarith), ?_⟩
          ext <;> dsimp only
          · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
          · rw [Nat.add_mul_div_left _ _ hc1, Nat.div_eq_of_lt hu, zero_add])
        (fun x _ ↦ by dsimp only; rw [Nat.mod_add_div])
    rw [hsplit]
    have hinner : ∀ u : ℕ, ∑ j ∈ Finset.range m,
          Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) *
            ((r₀.val : ℂ) + 4 * ((u + c * j : ℕ) : ℂ)) / (2 * (k : ℂ))) *
            (Nat.ramanujanSum c (cmLiftM m₀ r₀ (u + c * j)) : ℂ) =
        (if m ∣ n then (m : ℂ) else 0) *
          (Complex.exp ((Real.pi : ℂ) * Complex.I * ((n / m : ℕ) : ℂ) *
            ((r₀.val : ℂ) + 4 * (u : ℂ)) / (2 * (c : ℂ))) *
            (Nat.ramanujanSum c (cmLiftM m₀ r₀ u) : ℂ)) := fun u ↦ by
      have hterm : ∀ j : ℕ,
          Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) *
            ((r₀.val : ℂ) + 4 * ((u + c * j : ℕ) : ℂ)) / (2 * (k : ℂ))) *
            (Nat.ramanujanSum c (cmLiftM m₀ r₀ (u + c * j)) : ℂ) =
          (Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) *
            ((r₀.val : ℂ) + 4 * (u : ℂ)) / (2 * (k : ℂ))) *
            (Nat.ramanujanSum c (cmLiftM m₀ r₀ u) : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (j : ℂ) / (m : ℂ)) := fun j ↦ by
        rw [ramanujanSum_cmLiftM_add_mul hm₀_sum hc1 u j]
        have hexp : (Real.pi : ℂ) * Complex.I * (n : ℂ) *
            ((r₀.val : ℂ) + 4 * ((u + c * j : ℕ) : ℂ)) / (2 * (k : ℂ)) =
            (Real.pi : ℂ) * Complex.I * (n : ℂ) *
              ((r₀.val : ℂ) + 4 * (u : ℂ)) / (2 * (k : ℂ)) +
              2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (j : ℂ) / (m : ℂ) := by
          rw [hk_eq]; push_cast; field_simp [hcC, hmC]; ring
        rw [hexp, Complex.exp_add]; ring
      simp_rw [hterm, ← Finset.mul_sum, sum_range_exp_two_pi_I_div hm1 n]
      by_cases hmn : m ∣ n
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmn h]
        have hnk : (n : ℂ) / (k : ℂ) = ((n / m : ℕ) : ℂ) / (c : ℂ) := by
          rw [div_eq_div_iff hkC hcC, hk_eq]
          have hnm : (n / m) * m = n := Nat.div_mul_cancel hmn
          have hnmC : ((n / m : ℕ) : ℂ) * (m : ℂ) = (n : ℂ) := by exact_mod_cast hnm
          linear_combination -c * hnmC
        have hexp2 : (Real.pi : ℂ) * Complex.I * (n : ℂ) *
            ((r₀.val : ℂ) + 4 * (u : ℂ)) / (2 * (k : ℂ)) =
            (Real.pi : ℂ) * Complex.I * ((n / m : ℕ) : ℂ) *
              ((r₀.val : ℂ) + 4 * (u : ℂ)) / (2 * (c : ℂ)) := by
          calc (Real.pi : ℂ) * Complex.I * (n : ℂ) *
                ((r₀.val : ℂ) + 4 * (u : ℂ)) / (2 * (k : ℂ))
              = ((Real.pi : ℂ) * Complex.I * ((r₀.val : ℂ) + 4 * (u : ℂ)) / 2) *
                  ((n : ℂ) / (k : ℂ)) := by ring
            _ = ((Real.pi : ℂ) * Complex.I * ((r₀.val : ℂ) + 4 * (u : ℂ)) / 2) *
                  (((n / m : ℕ) : ℂ) / (c : ℂ)) := by rw [hnk]
            _ = _ := by ring
        rw [hexp2]; ring
      · simp [hmn]
    simp_rw [hinner, ← Finset.mul_sum]
    by_cases hmn : m ∣ n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmn h]
      change (1 / (k : ℂ)) * ((m : ℂ) * _) = if m ∣ n then _ else 0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmn h,
        ← ramanujanSum_reflect_sum hc1 hm₀_sum hr₀_neg, hk_eq]
      field_simp [hcC, hmC]; rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmn]
      change (1 / (k : ℂ)) * (0 * _) = if m ∣ n then _ else 0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmn]
      simp
  rw [Finset.sum_congr rfl hc_term]
  have hbij : ∑ c ∈ k.divisors,
        (if (k / c) ∣ n then
          (1 / (c : ℂ)) * ∑ u ∈ Finset.range c,
            Complex.exp (-(Real.pi : ℂ) * Complex.I * ((n / (k / c) : ℕ) : ℂ) *
                ((r₀.val : ℂ) + 4 * (u : ℂ)) / (2 * (c : ℂ))) *
              (Nat.ramanujanSum c (cmLiftM m₀ r₀ u) : ℂ)
        else 0) =
      ∑ m ∈ k.divisors,
        if m ∣ n then
          (1 / ((k / m : ℕ) : ℂ)) * ∑ u ∈ Finset.range (k / m),
            Complex.exp (-(Real.pi : ℂ) * Complex.I * ((n / m : ℕ) : ℂ) *
                ((r₀.val : ℂ) + 4 * (u : ℂ)) / (2 * ((k / m : ℕ) : ℂ))) *
              (Nat.ramanujanSum (k / m) (cmLiftM m₀ r₀ u) : ℂ)
        else 0 := by
    refine Finset.sum_nbij (fun c ↦ k / c)
      (fun c hc ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hc), hk0⟩)
      (fun a ha b hb hab ↦ by
        have ha' : a ∣ k := Nat.dvd_of_mem_divisors ha
        have hb' : b ∣ k := Nat.dvd_of_mem_divisors hb
        have ha2 : k / (k / a) = a := Nat.div_div_self ha' hk0
        have hb2 : k / (k / b) = b := Nat.div_div_self hb' hk0
        dsimp only at hab
        rw [← ha2, ← hb2, hab])
      (fun m hm ↦ by
        have hm' : m ∣ k := Nat.dvd_of_mem_divisors hm
        exact ⟨k / m, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm', hk0⟩,
          Nat.div_div_self hm' hk0⟩)
      (fun c hc ↦ by
        have hcd : c ∣ k := Nat.dvd_of_mem_divisors hc
        rw [Nat.div_div_self hcd hk0])
  rw [hbij, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m; simp only [Finset.mem_filter, Nat.mem_divisors, hk0, hn0, ne_eq, not_false_eq_true,
    and_true]
  tauto

/-- **Proposition 6.1 (General Rademacher Form)**: For any `m₀ > 0`, `r₀ : ZMod 4` with
`m₀ + r₀² = 8` and `-r₀ = r₀`, and rational coefficients `a(s², s)` satisfying the exact
Rademacher–Ramanujan expansion, `2 c_{F_{-m₀, r₀}}(n) = n² ∑_{s ∣ n} s³ a(s², s)` for `n ≥ 1`. -/
theorem prop_lift_formula_of_rademacher {m₀ : ℕ} (_hm₀_pos : 0 < m₀) {r₀ : ZMod 4}
    (hm₀_sum : m₀ + r₀.val ^ 2 = 8) (hr₀_neg : -r₀ = r₀)
    (a : ℤ → ZMod 4 → ℚ)
    (ha_rademacher : ∀ {s : ℕ}, 1 ≤ s →
      HasSum (fun c₀ : ℕ ↦ rademacherRamanujanTerm m₀ r₀ s (c₀ + 1))
        (a ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ))
    {n : ℕ} (hn : 1 ≤ n) :
    2 * cmFourierCoeff (-(m₀ : ℤ)) r₀ n =
      (n : ℂ) ^ 2 * ∑ s ∈ n.divisors, (s : ℂ) ^ 3 * (a ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ) := by
  have hn0 : n ≠ 0 := by omega
  have hL : HasSum (fun k₀ : ℕ ↦
      (-4 * (m₀ : ℂ) * (n : ℂ) ^ 2) * cmInnerSum (-(m₀ : ℤ)) r₀ n (k₀ + 1) *
        (besselFactor (Real.pi * (n : ℝ) * Real.sqrt (m₀ : ℝ) /
          (2 * ((k₀ : ℝ) + 1))) : ℂ))
      (2 * cmFourierCoeff (-(m₀ : ℤ)) r₀ n) := by
    have hnat : (-(m₀ : ℤ)).natAbs = m₀ := by simp
    have hs := (summable_cmFourierCoeff_series (-(m₀ : ℤ)) r₀ n).hasSum.mul_left
      (-4 * (m₀ : ℂ) * (n : ℂ) ^ 2)
    simp only [hnat] at hs
    have hcoeff : (-4 * (m₀ : ℂ) * (n : ℂ) ^ 2) *
        ∑' k : ℕ, cmInnerSum (-(m₀ : ℤ)) r₀ n (k + 1) *
          (besselFactor (Real.pi * (n : ℝ) * Real.sqrt (m₀ : ℝ) /
            (2 * ((k : ℝ) + 1))) : ℂ) =
        2 * cmFourierCoeff (-(m₀ : ℤ)) r₀ n := by
      rw [cmFourierCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn0, hnat]; ring
    rw [← hcoeff]
    exact hs.congr_fun fun k₀ ↦ by ring
  let Term : ℕ → ℕ → ℂ := fun s k ↦
    if (n / s) ∣ k then (n : ℂ) ^ 2 * (s : ℂ) ^ 3 * rademacherRamanujanTerm m₀ r₀ s (k / (n / s))
    else 0
  have hR_each : ∀ s ∈ n.divisors, HasSum (fun k₀ : ℕ ↦ Term s (k₀ + 1))
      ((n : ℂ) ^ 2 * (s : ℂ) ^ 3 * (a ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ)) := fun s hs ↦ by
    have hsd : s ∣ n := Nat.dvd_of_mem_divisors hs
    have hs1 : 1 ≤ s := Nat.pos_of_dvd_of_pos hsd hn
    let m : ℕ := n / s
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hn hsd) hs1
    have hbase : HasSum (fun c₀ : ℕ ↦ (n : ℂ) ^ 2 * (s : ℂ) ^ 3 *
        rademacherRamanujanTerm m₀ r₀ s (c₀ + 1))
        ((n : ℂ) ^ 2 * (s : ℂ) ^ 3 * (a ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ)) :=
      (ha_rademacher hs1).mul_left _
    let g : ℕ → ℕ := fun c₀ ↦ m * (c₀ + 1) - 1
    have hg_inj : Function.Injective g := fun c₁ c₂ heq ↦ by
      dsimp only [g] at heq
      have h1 : 1 ≤ m * (c₁ + 1) := Nat.mul_pos hm1 (Nat.succ_pos c₁)
      have h2 : 1 ≤ m * (c₂ + 1) := Nat.mul_pos hm1 (Nat.succ_pos c₂)
      have heq' : m * (c₁ + 1) = m * (c₂ + 1) := by omega
      exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left hm1 heq')
    rw [← hg_inj.hasSum_iff (f := fun k₀ ↦ Term s (k₀ + 1)) fun k₀ hk₀ ↦ ?_]
    · refine hbase.congr_fun fun c₀ ↦ ?_
      have hg1 : g c₀ + 1 = m * (c₀ + 1) := Nat.sub_add_cancel (Nat.mul_pos hm1 (Nat.succ_pos c₀))
      dsimp only [Function.comp_def, Term]
      rw [hg1, ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right m (c₀ + 1)) h,
        Nat.mul_div_cancel_left _ hm1]
    · dsimp only [Term]
      rw [ite_eq_right_iff]
      intro hd
      exfalso
      apply hk₀
      obtain ⟨c, hc⟩ := hd
      have hc1 : 1 ≤ c := by
        rcases eq_or_ne c 0 with rfl | hc0
        · simp at hc
        · omega
      refine ⟨c - 1, ?_⟩
      dsimp only [g]
      rw [Nat.sub_add_cancel hc1, ← hc, Nat.add_sub_cancel]
  have hR : HasSum (fun k₀ : ℕ ↦ ∑ s ∈ n.divisors, Term s (k₀ + 1))
      ((n : ℂ) ^ 2 * ∑ s ∈ n.divisors, (s : ℂ) ^ 3 * (a ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ)) := by
    rw [Finset.mul_sum]
    simpa only [← mul_assoc] using hasSum_sum hR_each
  have hTerm_eq : ∀ k₀ : ℕ,
      (-4 * (m₀ : ℂ) * (n : ℂ) ^ 2) * cmInnerSum (-(m₀ : ℤ)) r₀ n (k₀ + 1) *
        (besselFactor (Real.pi * (n : ℝ) * Real.sqrt (m₀ : ℝ) /
          (2 * ((k₀ : ℝ) + 1))) : ℂ) =
      ∑ s ∈ n.divisors, Term s (k₀ + 1) := fun k₀ ↦ by
    let k : ℕ := k₀ + 1
    have hk : 1 ≤ k := Nat.succ_pos k₀
    have hk_cast : (k : ℝ) = (k₀ : ℝ) + 1 := by push_cast [k]; rfl
    rw [← hk_cast, cmInnerSum_eq_sum_divisors hm₀_sum hr₀_neg hn hk, Finset.mul_sum,
      Finset.sum_mul]
    have hreidx : ∑ s ∈ n.divisors, Term s k =
        ∑ m ∈ n.divisors with m ∣ k,
          (n : ℂ) ^ 2 * ((n / m : ℕ) : ℂ) ^ 3 * rademacherRamanujanTerm m₀ r₀ (n / m) (k / m) := by
      rw [Finset.sum_filter]
      refine Finset.sum_nbij (fun s ↦ n / s)
        (fun s hs ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hs), hn0⟩)
        (fun a ha b hb hab ↦ by
          have ha' := Nat.dvd_of_mem_divisors ha
          have hb' := Nat.dvd_of_mem_divisors hb
          dsimp only at hab
          rw [← Nat.div_div_self ha' hn0, ← Nat.div_div_self hb' hn0, hab])
        (fun m hm ↦ by
          have hm' := Nat.dvd_of_mem_divisors hm
          exact ⟨n / m, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm', hn0⟩,
            Nat.div_div_self hm' hn0⟩)
        (fun s hs ↦ by
          have hs' := Nat.dvd_of_mem_divisors hs
          dsimp only [Term]
          rw [Nat.div_div_self hs' hn0])
    rw [hreidx]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hm_div, hmk⟩ := Finset.mem_filter.mp hm
    have hmn : m ∣ n := Nat.dvd_of_mem_divisors hm_div
    have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hmn hn
    let s : ℕ := n / m
    let c : ℕ := k / m
    have hs1 : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd hn hmn) hm1
    have hc1 : 1 ≤ c := Nat.div_pos (Nat.le_of_dvd hk hmk) hm1
    have hms : m * s = n := Nat.mul_div_cancel' hmn
    have hmc : m * c = k := Nat.mul_div_cancel' hmk
    have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsc_nk : (s : ℝ) / (c : ℝ) = (n : ℝ) / (k : ℝ) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      exact_mod_cast (by calc s * k = s * (m * c) := by rw [hmc]
        _ = (m * s) * c := by ring
        _ = n * c := by rw [hms])
    have hbessel : Real.pi * (s : ℝ) * Real.sqrt (m₀ : ℝ) / (2 * (c : ℝ)) =
        Real.pi * (n : ℝ) * Real.sqrt (m₀ : ℝ) / (2 * (k : ℝ)) := by
      calc Real.pi * (s : ℝ) * Real.sqrt (m₀ : ℝ) / (2 * (c : ℝ))
          = (Real.pi * Real.sqrt (m₀ : ℝ) / 2) * ((s : ℝ) / (c : ℝ)) := by ring
        _ = (Real.pi * Real.sqrt (m₀ : ℝ) / 2) * ((n : ℝ) / (k : ℝ)) := by rw [hsc_nk]
        _ = _ := by ring
    change (-4 * (m₀ : ℂ) * (n : ℂ) ^ 2) * ((1 / (c : ℂ)) *
        ∑ u ∈ Finset.range c,
          Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) * ((r₀.val : ℂ) + 4 * (u : ℂ)) /
              (2 * (c : ℂ))) *
            (Nat.ramanujanSum c (cmLiftM m₀ r₀ u) : ℂ)) *
        (besselFactor (Real.pi * (n : ℝ) * Real.sqrt (m₀ : ℝ) / (2 * (k : ℝ))) : ℂ) =
      (n : ℂ) ^ 2 * (s : ℂ) ^ 3 * rademacherRamanujanTerm m₀ r₀ s c
    rw [rademacherRamanujanTerm_def, ← hbessel]
    set S : ℂ := ∑ u ∈ Finset.range c,
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) * ((r₀.val : ℂ) + 4 * (u : ℂ)) /
          (2 * (c : ℂ))) *
        (Nat.ramanujanSum c (cmLiftM m₀ r₀ u) : ℂ)
    set Bes : ℂ := (besselFactor (Real.pi * (s : ℝ) * Real.sqrt (m₀ : ℝ) / (2 * (c : ℝ))) : ℂ)
    change (-4 * (m₀ : ℂ) * (n : ℂ) ^ 2) * ((1 / (c : ℂ)) * S) * Bes =
      (n : ℂ) ^ 2 * (s : ℂ) ^ 3 * ((-4 * (m₀ : ℂ) / ((s : ℂ) ^ 3 * (c : ℂ))) * S * Bes)
    field_simp [hsC, hcC]
  exact hL.unique (hR.congr_fun hTerm_eq)

/-- **Proposition 6.1a (`\label{prop:lift-formula}`, `\label{eq:F8-coeff}`)**:
`2 c_{F_{-8, 0}}(n) = n² ∑_{s ∣ n} s³ a₀(s², s)` for all `n ≥ 1`. -/
theorem prop_lift_formula_F8 {n : ℕ} (hn : 1 ≤ n) :
    2 * F8Coeff n =
      (n : ℂ) ^ 2 * ∑ s ∈ n.divisors, (s : ℂ) ^ 3 * (a0Coeff ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ) := by
  rw [F8Coeff_def]
  exact prop_lift_formula_of_rademacher (m₀ := 8) (r₀ := 0) (by decide) (by decide) (by decide)
    a0Coeff (fun hs ↦ hasSum_rademacher_a0Coeff hs) hn

/-- **Proposition 6.1b (`\label{prop:lift-formula}`, `\label{eq:F4-coeff}`)**:
`2 c_{F_{-4, 2}}(n) = n² ∑_{s ∣ n} s³ a₂(s², s)` for all `n ≥ 1`. -/
theorem prop_lift_formula_F4 {n : ℕ} (hn : 1 ≤ n) :
    2 * F4Coeff n =
      (n : ℂ) ^ 2 * ∑ s ∈ n.divisors, (s : ℂ) ^ 3 * (a2Coeff ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ) := by
  rw [F4Coeff_def]
  exact prop_lift_formula_of_rademacher (m₀ := 4) (r₀ := 2) (by decide) (by decide) (by decide)
    a2Coeff (fun hs ↦ hasSum_rademacher_a2Coeff hs) hn

/-! ### 3. First Coefficients and Full CM Identification (Theorem 5.3) -/

/-- First Fourier coefficient `\label{eq:F-first}`: `[q] F_{-8, 0} = -320`. -/
theorem F8Coeff_one : F8Coeff 1 = -320 := by
  have h := prop_lift_formula_F8 (n := 1) le_rfl
  simp only [Nat.cast_one, one_pow, one_mul, Nat.divisors_one, Finset.sum_singleton] at h
  rw [a0Coeff_one_one] at h
  push_cast at h
  linear_combination h / 2

/-- First Fourier coefficient `\label{eq:F-first}`: `[q] F_{-4, 2} = 32`. -/
theorem F4Coeff_one : F4Coeff 1 = 32 := by
  have h := prop_lift_formula_F4 (n := 1) le_rfl
  simp only [Nat.cast_one, one_pow, one_mul, Nat.divisors_one, Finset.sum_singleton] at h
  rw [a2Coeff_one_one] at h
  push_cast at h
  linear_combination h / 2

/-- **Theorem 5.3a (`\label{thm:CM-identification}`)**: `F_{-8, 0}(τ) = -64 C₆ₐ(τ)` away from
`u(τ) = 1`. -/
theorem F8Form_eq_neg_sixtyFour_C6aFun {τ : ℍ} (hτ : uFun τ ≠ 1) :
    F8Form τ = -64 * C6aFun τ :=
  F8Form_eq_neg_sixtyFour_C6aFun_of_first_coeff F8Coeff_one hτ

/-- **Theorem 5.3a (Fourier coefficients)**: `c_{F_{-8, 0}}(n) = -64 c₆ₐ(n)` for all `n ≥ 1`. -/
theorem F8Coeff_eq_neg_sixtyFour_c6aCoeff {n : ℕ} (hn : 1 ≤ n) :
    F8Coeff n = -64 * c6aCoeff n :=
  F8Coeff_eq_neg_sixtyFour_c6aCoeff_of_first_coeff F8Coeff_one hn

/-- **Theorem 5.3b (`\label{thm:CM-identification}`)**: `F_{-4, 2}(τ) = 32 C₆_b(τ)` away from
`u(τ) = -1`. -/
theorem F4Form_eq_thirtyTwo_C6bFun {τ : ℍ} (hτ : uFun τ ≠ -1) :
    F4Form τ = 32 * C6bFun τ := by
  rw [F4Form_eq_F4Coeff_one_mul_C6bFun hτ, F4Coeff_one]

/-- **Theorem 5.3b (Fourier coefficients)**: `c_{F_{-4, 2}}(n) = 32 c₆_b(n)` for all `n ≥ 1`. -/
theorem F4Coeff_eq_thirtyTwo_c6bCoeff {n : ℕ} (hn : 1 ≤ n) :
    F4Coeff n = 32 * c6bCoeff n := by
  rw [F4Coeff_eq_F4Coeff_one_mul_c6bCoeff hn, F4Coeff_one]

/-! ### 4. Odd-Prime Magneticity of `C₆ₐ` and `C₆_b` (Corollary 6.2) -/

private lemma isTwoIntegral_natCast (n : ℕ) : IsTwoIntegral (n : ℚ) :=
  ⟨0, n, by simp⟩

private lemma isTwoIntegral_add {x y : ℚ} (hx : IsTwoIntegral x) (hy : IsTwoIntegral y) :
    IsTwoIntegral (x + y) := by
  obtain ⟨k₁, z₁, rfl⟩ := hx
  obtain ⟨k₂, z₂, rfl⟩ := hy
  let M : ℕ := max k₁ k₂
  have h1 : k₁ ≤ M := le_max_left _ _
  have h2 : k₂ ≤ M := le_max_right _ _
  refine ⟨M, z₁ * 2 ^ (M - k₁) + z₂ * 2 ^ (M - k₂), ?_⟩
  have hpow1 : (2 : ℚ) ^ k₁ ≠ 0 := by positivity
  have hpow2 : (2 : ℚ) ^ k₂ ≠ 0 := by positivity
  have hpowM : (2 : ℚ) ^ M ≠ 0 := by positivity
  have hm1 : (2 : ℚ) ^ M = (2 : ℚ) ^ (M - k₁) * (2 : ℚ) ^ k₁ := by
    rw [← pow_add, Nat.sub_add_cancel h1]
  have hm2 : (2 : ℚ) ^ M = (2 : ℚ) ^ (M - k₂) * (2 : ℚ) ^ k₂ := by
    rw [← pow_add, Nat.sub_add_cancel h2]
  rw [div_add_div _ _ hpow1 hpow2, div_eq_div_iff (mul_ne_zero hpow1 hpow2) hpowM]
  push_cast
  calc ((z₁ : ℚ) * (2 : ℚ) ^ k₂ + (2 : ℚ) ^ k₁ * (z₂ : ℚ)) * (2 : ℚ) ^ M
      = (z₁ : ℚ) * (2 : ℚ) ^ M * (2 : ℚ) ^ k₂ + (z₂ : ℚ) * (2 : ℚ) ^ M * (2 : ℚ) ^ k₁ := by ring
    _ = ((z₁ : ℚ) * (2 : ℚ) ^ (M - k₁) + (z₂ : ℚ) * (2 : ℚ) ^ (M - k₂)) *
          ((2 : ℚ) ^ k₁ * (2 : ℚ) ^ k₂) := by
        linear_combination (z₁ : ℚ) * (2 : ℚ) ^ k₂ * hm1 + (z₂ : ℚ) * (2 : ℚ) ^ k₁ * hm2

private lemma isTwoIntegral_mul {x y : ℚ} (hx : IsTwoIntegral x) (hy : IsTwoIntegral y) :
    IsTwoIntegral (x * y) := by
  obtain ⟨k₁, z₁, rfl⟩ := hx
  obtain ⟨k₂, z₂, rfl⟩ := hy
  refine ⟨k₁ + k₂, z₁ * z₂, ?_⟩
  push_cast; rw [pow_add]; ring

private lemma isTwoIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsTwoIntegral (f i)) : IsTwoIntegral (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact isTwoIntegral_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isTwoIntegral_pow {x : ℚ} (hx : IsTwoIntegral x) (k : ℕ) :
    IsTwoIntegral (x ^ k) := by
  induction k with
  | zero => exact ⟨0, 1, by simp⟩
  | succ k ih => rw [pow_succ]; exact isTwoIntegral_mul ih hx

private lemma isTwoIntegral_div_two_pow {x : ℚ} (hx : IsTwoIntegral x) (m : ℕ) :
    IsTwoIntegral (x / (2 : ℚ) ^ m) := by
  obtain ⟨k, z, rfl⟩ := hx
  refine ⟨k + m, z, ?_⟩
  rw [pow_add, div_div]

private lemma isTwoIntegral_neg {x : ℚ} (hx : IsTwoIntegral x) : IsTwoIntegral (-x) := by
  obtain ⟨k, z, rfl⟩ := hx
  exact ⟨k, -z, by push_cast; ring⟩

/-- **Corollary 6.2a (`\label{cor:odd}`, `\label{eq:odd}`)**:
For every `n ≥ 1`, `c₆ₐ(n) / n² ∈ ℤ[1/2]`. -/
theorem odd_prime_magneticity_c6a {n : ℕ} (hn : 1 ≤ n) :
    IsTwoIntegral ((C6aSeriesInt.coeff n : ℚ) / (n : ℚ) ^ 2) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC := prop_lift_formula_F8 hn
  rw [F8Coeff_eq_neg_sixtyFour_c6aCoeff hn, c6aCoeff_eq_intCast] at hC
  have hratC : ((((-128 : ℚ) * ((C6aSeriesInt.coeff n : ℚ) / (n : ℚ) ^ 2) : ℚ) : ℂ)) =
      (((∑ s ∈ n.divisors, (s : ℚ) ^ 3 * a0Coeff ((s : ℤ) ^ 2) (s : ZMod 4) : ℚ) : ℂ)) := by
    push_cast
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (-128 : ℂ) * ((C6aSeriesInt.coeff n : ℂ) / (n : ℂ) ^ 2)
        = (2 * (-64 * (C6aSeriesInt.coeff n : ℂ))) / (n : ℂ) ^ 2 := by ring
      _ = ((n : ℂ) ^ 2 * ∑ s ∈ n.divisors, (s : ℂ) ^ 3 *
            (a0Coeff ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ)) / (n : ℂ) ^ 2 := by rw [hC]
      _ = _ := by field_simp [hnC]
  have hrat : (-128 : ℚ) * ((C6aSeriesInt.coeff n : ℚ) / (n : ℚ) ^ 2) =
      ∑ s ∈ n.divisors, (s : ℚ) ^ 3 * a0Coeff ((s : ℤ) ^ 2) (s : ZMod 4) :=
    Rat.cast_injective hratC
  have hsum_two : IsTwoIntegral
      (∑ s ∈ n.divisors, (s : ℚ) ^ 3 * a0Coeff ((s : ℤ) ^ 2) (s : ZMod 4)) :=
    isTwoIntegral_sum _ _ fun s _ ↦
      isTwoIntegral_mul (isTwoIntegral_pow (isTwoIntegral_natCast s) 3)
        (a0Coeff_two_integral _ _)
  rw [show (C6aSeriesInt.coeff n : ℚ) / (n : ℚ) ^ 2 =
      -(((∑ s ∈ n.divisors, (s : ℚ) ^ 3 * a0Coeff ((s : ℤ) ^ 2) (s : ZMod 4)) / (2 : ℚ) ^ 7)) by
    rw [← hrat]; norm_num; ring]
  exact isTwoIntegral_neg (isTwoIntegral_div_two_pow hsum_two 7)

/-- **Corollary 6.2b (`\label{cor:odd}`, `\label{eq:odd}`)**:
For every `n ≥ 1`, `c₆_b(n) / n² ∈ ℤ[1/2]`. -/
theorem odd_prime_magneticity_c6b {n : ℕ} (hn : 1 ≤ n) :
    IsTwoIntegral ((C6bSeriesInt.coeff n : ℚ) / (n : ℚ) ^ 2) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC := prop_lift_formula_F4 hn
  rw [F4Coeff_eq_thirtyTwo_c6bCoeff hn, c6bCoeff_eq_intCast] at hC
  have hratC : (((64 : ℚ) * ((C6bSeriesInt.coeff n : ℚ) / (n : ℚ) ^ 2) : ℚ) : ℂ) =
      (((∑ s ∈ n.divisors, (s : ℚ) ^ 3 * a2Coeff ((s : ℤ) ^ 2) (s : ZMod 4) : ℚ) : ℂ)) := by
    push_cast
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (64 : ℂ) * ((C6bSeriesInt.coeff n : ℂ) / (n : ℂ) ^ 2)
        = (2 * (32 * (C6bSeriesInt.coeff n : ℂ))) / (n : ℂ) ^ 2 := by ring
      _ = ((n : ℂ) ^ 2 * ∑ s ∈ n.divisors, (s : ℂ) ^ 3 *
            (a2Coeff ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ)) / (n : ℂ) ^ 2 := by rw [hC]
      _ = _ := by field_simp [hnC]
  have hrat : (64 : ℚ) * ((C6bSeriesInt.coeff n : ℚ) / (n : ℚ) ^ 2) =
      ∑ s ∈ n.divisors, (s : ℚ) ^ 3 * a2Coeff ((s : ℤ) ^ 2) (s : ZMod 4) :=
    Rat.cast_injective hratC
  have hsum_two : IsTwoIntegral
      (∑ s ∈ n.divisors, (s : ℚ) ^ 3 * a2Coeff ((s : ℤ) ^ 2) (s : ZMod 4)) :=
    isTwoIntegral_sum _ _ fun s _ ↦
      isTwoIntegral_mul (isTwoIntegral_pow (isTwoIntegral_natCast s) 3)
        (a2Coeff_two_integral _ _)
  rw [show (C6bSeriesInt.coeff n : ℚ) / (n : ℚ) ^ 2 =
      (∑ s ∈ n.divisors, (s : ℚ) ^ 3 * a2Coeff ((s : ℤ) ^ 2) (s : ZMod 4)) / (2 : ℚ) ^ 6 by
    rw [← hrat]; norm_num]
  exact isTwoIntegral_div_two_pow hsum_two 6

/-- No odd prime divides the reduced denominator of `c₆ₐ(n) / n²` for `n ≥ 1`. -/
theorem not_odd_prime_dvd_den_c6a {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ p ∣ ((C6aSeriesInt.coeff n : ℚ) / (n : ℚ) ^ 2).den :=
  (odd_prime_magneticity_c6a hn).not_prime_dvd_den hp hp2

/-- No odd prime divides the reduced denominator of `c₆_b(n) / n²` for `n ≥ 1`. -/
theorem not_odd_prime_dvd_den_c6b {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ p ∣ ((C6bSeriesInt.coeff n : ℚ) / (n : ℚ) ^ 2).den :=
  (odd_prime_magneticity_c6b hn).not_prime_dvd_den hp hp2

end

end Papers.arxiv_2607_19427
