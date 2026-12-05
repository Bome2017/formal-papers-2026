module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Harman, Dana Paquin, "The One-Power
   Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$", arXiv:2610.07214,
   https://arxiv.org/abs/2610.07214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07214.NumericsEuler
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Numerical Constants for Primes $p \equiv 7 \pmod{36}$

This module formalizes and certifies the Euler-product constants and inclusion--exclusion
densities appearing in Sections 2.2 and 4 of Shen Harman and Dana Paquin, *"The One-Power Erdős
Conjecture for Primes $p \equiv 7 \pmod{36}$"* (`arXiv:2610.07214`).

Every declaration in this module is proved in Lean with standard axioms (zero `megatheorem`,
zero `sorry`, zero `native_decide`, zero custom axioms).

## Main declarations

- Re-exported from `NumericsEuler`: `artinConstant`, `artinConstant_def`, `eFactor`, `eFactor_def`,
  `eFactor_zero`, `rhoFactor`, `rhoFactor_def`, `rhoFactor_zero`, `dFactor`, `dFactor_def`,
  `dFactor_zero`, `rhoZ4`, `rhoZ4_def`.
- `artinConstant_bounds`: Artin's constant
  $C_{\mathrm{Artin}} = \prod_q (1 - 1 / (q(q - 1))) = 0.3739558136 + O(10^{-9})$.
- `eFactor_bounds`: prime-argument Euler products
  $e_j = \prod_{q \ge 5} (1 - j / (q(q - 1)))$ ($1 \le j \le 5$ to $10^{-13}$).
- `rhoFactor_bounds`, `rhoFactor_four_pos`, `rhoFactor_five_bounds`, `rhoFactor_five_pos`,
  `rhoFactor_sixteen_pos`, `rhoFactor_sixteen_lt`: alternating inclusion--exclusion densities
  $\rho_r = \sum_{j=0}^r (-1)^j \binom{r}{j} e_j$, including $\rho_4 > 0$,
  $\rho_5 \approx 6.515093 \times 10^{-7}$, and $\rho_{16} = 4.2809 \times 10^{-27} +
  O(10^{-28})$ with $0 < \rho_{16} < 10^{-26}$.
- `dFactor_one_eq`, `dFactor_and_rhoZ4_bounds`, `rhoZ4_pos`: exact identity $d_1 = 9 / \pi^2$,
  numerical bounds on $d_1, \dots, d_4$, and $\rho_4^{\mathbb{Z}} = 1.2018874348 \times 10^{-5} +
  O(10^{-14}) > 0$.

## Source correspondence

- `Harman-Paquin-arXiv.tex`:
  - Section 2.2 (`thm:mirsky`): `artinConstant`, `artinConstant_bounds`.
  - Section 4 (`thm:singleform`, `thm:conditional`, `cor:infinitude`): `eFactor`, `rhoFactor`,
    `eFactor_bounds`, `rhoFactor_bounds`.
  - Section 4 (`thm:integer`): `dFactor`, `rhoZ4`, `dFactor_one_eq`, `dFactor_and_rhoZ4_bounds`.
  - Section 4 (`rem:cofinite`): `rhoFactor_bounds` (`rhoFactor 16` enclosure).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_07214

open NumericsCVZ

public section

/-- Exact closed form `d_1 = 9 / \pi^2` for the first integer-argument Euler product. -/
theorem dFactor_one_eq : dFactor 1 = 9 / Real.pi ^ 2 := by
  let f : ℕ → ℝ := fun p ↦ 1 - (p : ℝ)⁻¹ ^ 2
  have hpos2 : ∀ q : {q : Nat.Primes // 2 ≤ (q : ℕ)}, 0 < f (q : ℕ) := by
    intro q
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.1.2.two_le
    exact sub_pos.mpr (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
      (by omega))
  have hg2 : Summable (fun q : {q : Nat.Primes // 2 ≤ (q : ℕ)} ↦ (q : ℝ)⁻¹ ^ 2) :=
    summable_primeZetaTail le_rfl
  have hlog2 : Summable (fun q : {q : Nat.Primes // 2 ≤ (q : ℕ)} ↦ Real.log (f (q : ℕ))) := by
    simpa [f, sub_eq_add_neg] using Real.summable_log_one_add_of_summable hg2.neg
  have hiff5 : ∀ p : ℕ, p ∈ ([2, 3] : List ℕ) ↔ Nat.Prime p ∧ p < 5 := fun p ↦ by
    constructor
    · intro hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨Nat.prime_two, by omega⟩
      · exact ⟨Nat.prime_three, by omega⟩
    · rintro ⟨hp, hlt⟩
      have hp2 := hp.two_le
      have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
      rcases this with rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hp (by decide)
  have hsplit := tprod_primes_ge_eq_list_prod_mul_tprod (f := f) 2 5 (by omega) hpos2 hlog2
    [2, 3] (by decide) hiff5
  have hfilt : ([2, 3].filter (2 ≤ ·)) = [2, 3] := by decide
  rw [hfilt] at hsplit
  let e : {q : Nat.Primes // 2 ≤ (q : ℕ)} ≃ Nat.Primes :=
    { toFun := fun q ↦ q.1
      invFun := fun q ↦ ⟨q, q.2.two_le⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have heq_tprod :
      (∏' q : {q : Nat.Primes // 2 ≤ (q : ℕ)}, f (q : ℕ)) = ∏' q : Nat.Primes, f (q : ℕ) :=
    Equiv.tprod_eq e (fun q : Nat.Primes ↦ f (q : ℕ))
  have hfull : (∏' q : {q : Nat.Primes // 2 ≤ (q : ℕ)}, f (q : ℕ)) = (zetaReal 2)⁻¹ := by
    rw [heq_tprod, (hasProd_one_sub_inv_pow le_rfl).tprod_eq]
  have hd1 : (∏' q : {q : Nat.Primes // 5 ≤ (q : ℕ)}, f (q : ℕ)) = dFactor 1 := by
    rw [dFactor_def]; simp [f, one_div]
  have hpref : (([2, 3] : List ℕ).map f).prod = 2 / 3 := by norm_num [f]
  rw [hfull, zetaReal_two, hpref, hd1] at hsplit
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp at hsplit ⊢; linarith

/-! ### Certified Numerical Bounds -/

private lemma abs_sub_lt_of_approx {x : ℝ} {X : ℤ} {errNum : ℕ}
    (num den tolNum tolDen : ℕ) (hden : 0 < den) (htol : 0 < tolDen)
    (hx : |x - (X : ℝ) / scaleD| ≤ (errNum : ℝ) * (10 ^ 34 : ℝ)⁻¹)
    (hint : |X * (den : ℤ) - (num : ℤ) * scaleD| * (tolDen : ℤ) * 10 ^ 34 +
        (errNum : ℤ) * scaleD * (den : ℤ) * (tolDen : ℤ) <
      (tolNum : ℤ) * scaleD * (den : ℤ) * 10 ^ 34) :
    |x - (num : ℝ) / den| < (tolNum : ℝ) / tolDen := by
  have hD_pos : (0 : ℝ) < (scaleD : ℝ) := by norm_num [scaleD]
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have htol_pos : (0 : ℝ) < (tolDen : ℝ) := Nat.cast_pos.mpr htol
  have hint_r : |(X : ℝ) * den - num * scaleD| * tolDen * 10 ^ 34 +
      (errNum : ℝ) * scaleD * den * tolDen < (tolNum : ℝ) * scaleD * den * 10 ^ 34 := by
    exact_mod_cast hint
  have hcommon : (0 : ℝ) < (scaleD : ℝ) * den * tolDen * 10 ^ 34 := by positivity
  have hmid : |(X : ℝ) / scaleD - (num : ℝ) / den| + (errNum : ℝ) * (10 ^ 34 : ℝ)⁻¹ <
      (tolNum : ℝ) / tolDen := by
    rw [show (X : ℝ) / scaleD - (num : ℝ) / den =
        ((X : ℝ) * den - num * scaleD) / ((scaleD : ℝ) * den) by field_simp,
      abs_div, abs_of_pos (mul_pos hD_pos hden_pos)]
    rw [← sub_pos]
    have heq : (tolNum : ℝ) / tolDen - (|(X : ℝ) * den - num * scaleD| / ((scaleD : ℝ) * den) +
        (errNum : ℝ) * (10 ^ 34 : ℝ)⁻¹) =
        ((tolNum : ℝ) * scaleD * den * 10 ^ 34 -
          (|(X : ℝ) * den - num * scaleD| * tolDen * 10 ^ 34 +
            (errNum : ℝ) * scaleD * den * tolDen)) /
          ((scaleD : ℝ) * den * tolDen * 10 ^ 34) := by
      field_simp
    rw [heq]
    exact div_pos (sub_pos.mpr hint_r) hcommon
  have htri := abs_add_le (x - (X : ℝ) / scaleD) ((X : ℝ) / scaleD - (num : ℝ) / den)
  have hsub : x - (X : ℝ) / scaleD + ((X : ℝ) / scaleD - (num : ℝ) / den) =
      x - (num : ℝ) / den := by ring
  rw [hsub] at htri
  linarith

private lemma pos_of_approx {x : ℝ} {X : ℤ} {errNum : ℕ}
    (hx : |x - (X : ℝ) / scaleD| ≤ (errNum : ℝ) * (10 ^ 34 : ℝ)⁻¹)
    (hint : (errNum : ℤ) * scaleD < X * 10 ^ 34) : 0 < x := by
  have hD_pos : (0 : ℝ) < (scaleD : ℝ) := by norm_num [scaleD]
  have hint_r : (errNum : ℝ) * scaleD < (X : ℝ) * 10 ^ 34 := by exact_mod_cast hint
  have h1 : (errNum : ℝ) * (10 ^ 34 : ℝ)⁻¹ < (X : ℝ) / scaleD := by
    rw [← sub_pos]
    have heq : (X : ℝ) / scaleD - (errNum : ℝ) * (10 ^ 34 : ℝ)⁻¹ =
        ((X : ℝ) * 10 ^ 34 - (errNum : ℝ) * scaleD) / ((scaleD : ℝ) * 10 ^ 34) := by
      field_simp
    rw [heq]
    exact div_pos (sub_pos.mpr hint_r) (by positivity)
  linarith [(abs_le.mp hx).1]

private lemma lt_of_approx {x : ℝ} {X : ℤ} {errNum : ℕ} (num den : ℕ) (hden : 0 < den)
    (hx : |x - (X : ℝ) / scaleD| ≤ (errNum : ℝ) * (10 ^ 34 : ℝ)⁻¹)
    (hint : X * (den : ℤ) * 10 ^ 34 + (errNum : ℤ) * scaleD * (den : ℤ) <
      (num : ℤ) * scaleD * 10 ^ 34) :
    x < (num : ℝ) / den := by
  have hD_pos : (0 : ℝ) < (scaleD : ℝ) := by norm_num [scaleD]
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hint_r : (X : ℝ) * den * 10 ^ 34 + (errNum : ℝ) * scaleD * den <
      (num : ℝ) * scaleD * 10 ^ 34 := by exact_mod_cast hint
  have h1 : (X : ℝ) / scaleD + (errNum : ℝ) * (10 ^ 34 : ℝ)⁻¹ < (num : ℝ) / den := by
    rw [← sub_pos]
    have heq : (num : ℝ) / den - ((X : ℝ) / scaleD + (errNum : ℝ) * (10 ^ 34 : ℝ)⁻¹) =
        ((num : ℝ) * scaleD * 10 ^ 34 -
          ((X : ℝ) * den * 10 ^ 34 + (errNum : ℝ) * scaleD * den)) /
          ((scaleD : ℝ) * den * 10 ^ 34) := by
      field_simp
    rw [heq]
    exact div_pos (sub_pos.mpr hint_r) (by positivity)
  linarith [(abs_le.mp hx).2]

/-- Certified high-precision enclosure for Artin's constant `C_{\mathrm{Artin}}`:
`|C_{\mathrm{Artin}} - 0.3739558136| < 10^{-9}` and `0.3739558 < C_{\mathrm{Artin}} < 0.3739559`. -/
theorem artinConstant_bounds :
    |artinConstant - 0.3739558136| < 10 ^ (-9 : ℤ) ∧
      0.3739558 < artinConstant ∧ artinConstant < 0.3739559 := by
  have ha : |artinConstant - (artinValLit : ℝ) / scaleD| ≤ ((8 : ℕ) : ℝ) * (10 ^ 34 : ℝ)⁻¹ := by
    simpa using artinConstant_approx
  refine ⟨?_, ?_, ?_⟩
  · have h := abs_sub_lt_of_approx (3739558136) (10 ^ 10) 1 (10 ^ 9)
      (by positivity) (by positivity) ha (by decide)
    norm_num at h ⊢; exact h
  · have h := abs_sub_lt_of_approx 37395585 (10 ^ 8) 5 (10 ^ 8)
      (by positivity) (by positivity) ha (by decide)
    norm_num at h ⊢
    linarith [(abs_lt.mp h).1]
  · have h := lt_of_approx 3739559 (10 ^ 7) (by positivity) ha (by decide)
    norm_num at h ⊢; exact h

private lemma eFactor_bound_aux (j : ℕ) (hj : j ≤ 16) (num den tolNum tolDen : ℕ)
    (hden : 0 < den) (htol : 0 < tolDen)
    (hint : |(eVals16Lit[j]?.getD 0) * (den : ℤ) - (num : ℤ) * scaleD| *
          (tolDen : ℤ) * 10 ^ 34 +
        (8 : ℤ) * scaleD * (den : ℤ) * (tolDen : ℤ) <
      (tolNum : ℤ) * scaleD * (den : ℤ) * 10 ^ 34) :
    |eFactor j - (num : ℝ) / den| < (tolNum : ℝ) / tolDen :=
  abs_sub_lt_of_approx (X := eVals16Lit[j]?.getD 0) (errNum := 8) num den tolNum tolDen
    hden htol (by rw [Nat.cast_ofNat]; exact eFactor_approx hj) hint

private lemma dFactor_bound_aux (j : ℕ) (hj1 : 1 ≤ j) (hj4 : j ≤ 4)
    (num den tolNum tolDen : ℕ) (hden : 0 < den) (htol : 0 < tolDen)
    (hint : |(dVals4Lit[j]?.getD 0) * (den : ℤ) - (num : ℤ) * scaleD| *
          (tolDen : ℤ) * 10 ^ 34 +
        (8 : ℤ) * scaleD * (den : ℤ) * (tolDen : ℤ) <
      (tolNum : ℤ) * scaleD * (den : ℤ) * 10 ^ 34) :
    |dFactor j - (num : ℝ) / den| < (tolNum : ℝ) / tolDen :=
  abs_sub_lt_of_approx (X := dVals4Lit[j]?.getD 0) (errNum := 8) num den tolNum tolDen
    hden htol (by rw [Nat.cast_ofNat]; exact dFactor_approx hj1 hj4) hint

/-- Certified `13`-digit approximations to the prime-argument Euler products
`e_1, e_2, e_3, e_4, e_5`. -/
theorem eFactor_bounds :
    |eFactor 1 - 0.8974939526861| < 10 ^ (-13 : ℤ) ∧
      |eFactor 2 - 0.8026605189250| < 10 ^ (-13 : ℤ) ∧
      |eFactor 3 - 0.7150711323123| < 10 ^ (-13 : ℤ) ∧
      |eFactor 4 - 0.6343158637609| < 10 ^ (-13 : ℤ) ∧
      |eFactor 5 - 0.5600027699917| < 10 ^ (-13 : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := eFactor_bound_aux 1 (by omega) 8974939526861 (10 ^ 13) 1 (10 ^ 13)
      (by positivity) (by positivity) (by decide)
    norm_num at h ⊢; exact h
  · have h := eFactor_bound_aux 2 (by omega) 8026605189250 (10 ^ 13) 1 (10 ^ 13)
      (by positivity) (by positivity) (by decide)
    norm_num at h ⊢; exact h
  · have h := eFactor_bound_aux 3 (by omega) 7150711323123 (10 ^ 13) 1 (10 ^ 13)
      (by positivity) (by positivity) (by decide)
    norm_num at h ⊢; exact h
  · have h := eFactor_bound_aux 4 (by omega) 6343158637609 (10 ^ 13) 1 (10 ^ 13)
      (by positivity) (by positivity) (by decide)
    norm_num at h ⊢; exact h
  · have h := eFactor_bound_aux 5 (by omega) 5600027699917 (10 ^ 13) 1 (10 ^ 13)
      (by positivity) (by positivity) (by decide)
    norm_num at h ⊢; exact h

/-- Certified numerical approximations and positivity bounds for `\rho_1, \rho_2, \rho_3, \rho_4`
and `\rho_{16}`. -/
theorem rhoFactor_bounds :
    |rhoFactor 1 - 0.1025060473139| < 10 ^ (-13 : ℤ) ∧
      |rhoFactor 2 - 0.0076726135528| < 10 ^ (-13 : ℤ) ∧
      |rhoFactor 3 - 0.0004285664043| < 10 ^ (-13 : ℤ) ∧
      |rhoFactor 4 - 1.8637317202e-5| < 10 ^ (-14 : ℤ) ∧
      0 < rhoFactor 4 ∧
      |rhoFactor 16 - 4.2809e-27| < 10 ^ (-28 : ℤ) ∧
      0 < rhoFactor 16 ∧ rhoFactor 16 < 10 ^ (-26 : ℤ) := by
  have hr1 : |rhoFactor 1 - (rhoZ1Lit : ℝ) / scaleD| ≤ ((16 : ℕ) : ℝ) * (10 ^ 34 : ℝ)⁻¹ := by
    rw [← rhoZ1_eq]; have h := rhoFactor_approx (r := 1) (by omega); norm_num at h ⊢; exact h
  have hr2 : |rhoFactor 2 - (rhoZ2Lit : ℝ) / scaleD| ≤ ((32 : ℕ) : ℝ) * (10 ^ 34 : ℝ)⁻¹ := by
    rw [← rhoZ2_eq]; have h := rhoFactor_approx (r := 2) (by omega); norm_num at h ⊢; exact h
  have hr3 : |rhoFactor 3 - (rhoZ3Lit : ℝ) / scaleD| ≤ ((64 : ℕ) : ℝ) * (10 ^ 34 : ℝ)⁻¹ := by
    rw [← rhoZ3_eq]; have h := rhoFactor_approx (r := 3) (by omega); norm_num at h ⊢; exact h
  have hr4 : |rhoFactor 4 - (rhoZ4Lit : ℝ) / scaleD| ≤ ((128 : ℕ) : ℝ) * (10 ^ 34 : ℝ)⁻¹ := by
    rw [← rhoZ4_eq]; have h := rhoFactor_approx (r := 4) (by omega); norm_num at h ⊢; exact h
  have hr16 : |rhoFactor 16 - (rhoZ16Lit : ℝ) / scaleD| ≤
      ((524288 : ℕ) : ℝ) * (10 ^ 34 : ℝ)⁻¹ := by
    rw [← rhoZ16_eq]; have h := rhoFactor_approx (r := 16) (by omega); norm_num at h ⊢; exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := abs_sub_lt_of_approx 1025060473139 (10 ^ 13) 1 (10 ^ 13)
      (by positivity) (by positivity) hr1 (by decide)
    norm_num at h ⊢; exact h
  · have h := abs_sub_lt_of_approx 76726135528 (10 ^ 13) 1 (10 ^ 13)
      (by positivity) (by positivity) hr2 (by decide)
    norm_num at h ⊢; exact h
  · have h := abs_sub_lt_of_approx 4285664043 (10 ^ 13) 1 (10 ^ 13)
      (by positivity) (by positivity) hr3 (by decide)
    norm_num at h ⊢; exact h
  · have h := abs_sub_lt_of_approx 18637317202 (10 ^ 15) 1 (10 ^ 14)
      (by positivity) (by positivity) hr4 (by decide)
    norm_num at h ⊢; exact h
  · exact pos_of_approx hr4 (by decide)
  · have h := abs_sub_lt_of_approx 42809 (10 ^ 31) 1 (10 ^ 28)
      (by positivity) (by positivity) hr16 (by decide)
    norm_num at h ⊢; exact h
  · exact pos_of_approx hr16 (by decide)
  · have h := lt_of_approx 1 (10 ^ 26) (by positivity) hr16 (by decide)
    norm_num at h ⊢; exact h

/-- Strict positivity of `\rho_4`. -/
theorem rhoFactor_four_pos : 0 < rhoFactor 4 := rhoFactor_bounds.2.2.2.2.1

/-- Strict positivity of `\rho_{16}`. -/
theorem rhoFactor_sixteen_pos : 0 < rhoFactor 16 := rhoFactor_bounds.2.2.2.2.2.2.1

/-- Upper bound `\rho_{16} < 10^{-26}` showing why `16` prime-argument forms suffice for the
cofinite-locus density comparison. -/
theorem rhoFactor_sixteen_lt : rhoFactor 16 < 10 ^ (-26 : ℤ) := rhoFactor_bounds.2.2.2.2.2.2.2

/-- Certified numerical approximations to `d_1, d_2, d_3, d_4` and `\rho_4^{\mathbb{Z}}`. -/
theorem dFactor_and_rhoZ4_bounds :
    |dFactor 1 - 0.9118906527810| < 10 ^ (-13 : ℤ) ∧
      |dFactor 2 - 0.8296305401295| < 10 ^ (-13 : ℤ) ∧
      |dFactor 3 - 0.7529218854349| < 10 ^ (-13 : ℤ) ∧
      |dFactor 4 - 0.6814789309610| < 10 ^ (-13 : ℤ) ∧
      |rhoZ4 - 1.2018874348e-5| < 10 ^ (-14 : ℤ) := by
  have hrz : |rhoZ4 - (rhoZ4IntLit : ℝ) / scaleD| ≤ ((128 : ℕ) : ℝ) * (10 ^ 34 : ℝ)⁻¹ := by
    rw [← rhoZ4Int_eq]; have h := rhoZ4_approx; norm_num at h ⊢; exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := dFactor_bound_aux 1 (by omega) (by omega) 9118906527810 (10 ^ 13) 1 (10 ^ 13)
      (by positivity) (by positivity) (by decide)
    norm_num at h ⊢; exact h
  · have h := dFactor_bound_aux 2 (by omega) (by omega) 8296305401295 (10 ^ 13) 1 (10 ^ 13)
      (by positivity) (by positivity) (by decide)
    norm_num at h ⊢; exact h
  · have h := dFactor_bound_aux 3 (by omega) (by omega) 7529218854349 (10 ^ 13) 1 (10 ^ 13)
      (by positivity) (by positivity) (by decide)
    norm_num at h ⊢; exact h
  · have h := dFactor_bound_aux 4 (by omega) (by omega) 6814789309610 (10 ^ 13) 1 (10 ^ 13)
      (by positivity) (by positivity) (by decide)
    norm_num at h ⊢; exact h
  · have h := abs_sub_lt_of_approx 12018874348 (10 ^ 15) 1 (10 ^ 14)
      (by positivity) (by positivity) hrz (by decide)
    norm_num at h ⊢; exact h

/-- Strict positivity of the integer-argument failure density `\rho_4^{\mathbb{Z}}`. -/
theorem rhoZ4_pos : 0 < rhoZ4 :=
  pos_of_approx (X := rhoZ4IntLit) (errNum := 128)
    (by rw [← rhoZ4Int_eq]; have h := rhoZ4_approx; norm_num at h ⊢; exact h) (by decide)

/-- Certified numerical approximation and strict positivity for `\rho_5` (`tab:exponents`),
derived directly from `eFactor_bounds` (`\rho_5 \approx 6.515093 \times 10^{-7}`). -/
theorem rhoFactor_five_bounds :
    |rhoFactor 5 - 6.515093e-7| < 10 ^ (-11 : ℤ) ∧ 0 < rhoFactor 5 := by
  have hrho : rhoFactor 5 =
      1 - 5 * eFactor 1 + 10 * eFactor 2 - 10 * eFactor 3 + 5 * eFactor 4 - eFactor 5 := by
    rw [rhoFactor_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [eFactor_zero]
    norm_num [Nat.choose]
    ring
  obtain ⟨h1, h2, h3, h4, h5⟩ := eFactor_bounds
  have hdiff : rhoFactor 5 - 6.515093e-7 =
      -5 * (eFactor 1 - 0.8974939526861) + 10 * (eFactor 2 - 0.8026605189250) -
        10 * (eFactor 3 - 0.7150711323123) + 5 * (eFactor 4 - 0.6343158637609) -
        (eFactor 5 - 0.5600027699917) := by
    rw [hrho]
    ring
  have htri1 : |rhoFactor 5 - 6.515093e-7| ≤
      5 * |eFactor 1 - 0.8974939526861| + 10 * |eFactor 2 - 0.8026605189250| +
        10 * |eFactor 3 - 0.7150711323123| + 5 * |eFactor 4 - 0.6343158637609| +
        |eFactor 5 - 0.5600027699917| := by
    rw [hdiff]
    calc |-5 * (eFactor 1 - 0.8974939526861) + 10 * (eFactor 2 - 0.8026605189250) -
            10 * (eFactor 3 - 0.7150711323123) + 5 * (eFactor 4 - 0.6343158637609) -
            (eFactor 5 - 0.5600027699917)|
        ≤ |-5 * (eFactor 1 - 0.8974939526861) + 10 * (eFactor 2 - 0.8026605189250) -
            10 * (eFactor 3 - 0.7150711323123) + 5 * (eFactor 4 - 0.6343158637609)| +
            |-(eFactor 5 - 0.5600027699917)| := by
          simpa only [sub_eq_add_neg] using
            abs_add_le (-5 * (eFactor 1 - 0.8974939526861) +
              10 * (eFactor 2 - 0.8026605189250) - 10 * (eFactor 3 - 0.7150711323123) +
              5 * (eFactor 4 - 0.6343158637609)) (-(eFactor 5 - 0.5600027699917))
      _ ≤ |-5 * (eFactor 1 - 0.8974939526861) + 10 * (eFactor 2 - 0.8026605189250) -
            10 * (eFactor 3 - 0.7150711323123)| + |5 * (eFactor 4 - 0.6343158637609)| +
            |eFactor 5 - 0.5600027699917| := by
          rw [abs_neg]
          gcongr
          exact abs_add_le _ _
      _ ≤ |-5 * (eFactor 1 - 0.8974939526861) + 10 * (eFactor 2 - 0.8026605189250)| +
            |-(10 * (eFactor 3 - 0.7150711323123))| + |5 * (eFactor 4 - 0.6343158637609)| +
            |eFactor 5 - 0.5600027699917| := by
          gcongr
          simpa only [sub_eq_add_neg] using
            abs_add_le (-5 * (eFactor 1 - 0.8974939526861) +
              10 * (eFactor 2 - 0.8026605189250)) (-(10 * (eFactor 3 - 0.7150711323123)))
      _ ≤ |-5 * (eFactor 1 - 0.8974939526861)| + |10 * (eFactor 2 - 0.8026605189250)| +
            |10 * (eFactor 3 - 0.7150711323123)| + |5 * (eFactor 4 - 0.6343158637609)| +
            |eFactor 5 - 0.5600027699917| := by
          rw [abs_neg]
          gcongr
          exact abs_add_le _ _
      _ = 5 * |eFactor 1 - 0.8974939526861| + 10 * |eFactor 2 - 0.8026605189250| +
            10 * |eFactor 3 - 0.7150711323123| + 5 * |eFactor 4 - 0.6343158637609| +
            |eFactor 5 - 0.5600027699917| := by
          simp only [abs_mul, abs_neg]
          norm_num
  have hlt : |rhoFactor 5 - 6.515093e-7| < 10 ^ (-11 : ℤ) := by
    norm_num at h1 h2 h3 h4 h5 ⊢
    linarith
  exact ⟨hlt, by norm_num at hlt; linarith [(abs_lt.mp hlt).1]⟩

/-- Strict positivity of `\rho_5`. -/
theorem rhoFactor_five_pos : 0 < rhoFactor 5 := rhoFactor_five_bounds.2

end

end Papers.arxiv_2610_07214
