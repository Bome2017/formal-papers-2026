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

public import Papers.arxiv_2610_07214.NumericsZeta
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euler Products and Fixed-Point Enclosures for `arXiv:2610.07214`

Internal definitions and high-precision fixed-point approximations for Artin's constant
`artinConstant`, prime-argument Euler products `eFactor`, alternating densities `rhoFactor`,
integer-argument Euler products `dFactor`, and `rhoZ4` (`arXiv:2610.07214`).
-/

namespace Papers.arxiv_2610_07214

open NumericsCVZ

public section

/-! ### Euler Product Definitions -/

/-- Artin's constant `C_{\mathrm{Artin}} = \prod_{q} (1 - 1 / (q (q - 1)))` over all primes `q`. -/
@[expose] noncomputable def artinConstant : ℝ :=
  ∏' q : Nat.Primes, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))

/-- Definitional unfolding of `artinConstant`. -/
theorem artinConstant_def :
    artinConstant = ∏' q : Nat.Primes, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))) := rfl

/-- Prime-argument Euler product factor `e_j = \prod_{q \ge 5} (1 - j / (q (q - 1)))`. -/
@[expose] noncomputable def eFactor (j : ℕ) : ℝ :=
  ∏' q : {q : Nat.Primes // 5 ≤ (q : ℕ)}, (1 - (j : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)))

/-- Definitional unfolding of `eFactor`. -/
theorem eFactor_def (j : ℕ) :
    eFactor j = ∏' q : {q : Nat.Primes // 5 ≤ (q : ℕ)},
      (1 - (j : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := rfl

@[simp, grind =]
theorem eFactor_zero : eFactor 0 = 1 := by simp [eFactor_def]

/-- Alternating inclusion-exclusion density `\rho_r = \sum_{j=0}^r (-1)^j \binom{r}{j} e_j` for
failure of the first `r` admissible exponents. -/
@[expose] noncomputable def rhoFactor (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * eFactor j

/-- Definitional unfolding of `rhoFactor`. -/
theorem rhoFactor_def (r : ℕ) :
    rhoFactor r = ∑ j ∈ Finset.range (r + 1),
      (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * eFactor j := rfl

@[simp, grind =]
theorem rhoFactor_zero : rhoFactor 0 = 1 := by simp [rhoFactor_def]

/-- Integer-argument Euler product factor `d_j = \prod_{q \ge 5} (1 - j / q^2)`. -/
@[expose] noncomputable def dFactor (j : ℕ) : ℝ :=
  ∏' q : {q : Nat.Primes // 5 ≤ (q : ℕ)}, (1 - (j : ℝ) / (q : ℝ) ^ 2)

/-- Definitional unfolding of `dFactor`. -/
theorem dFactor_def (j : ℕ) :
    dFactor j = ∏' q : {q : Nat.Primes // 5 ≤ (q : ℕ)}, (1 - (j : ℝ) / (q : ℝ) ^ 2) := rfl

@[simp, grind =]
theorem dFactor_zero : dFactor 0 = 1 := by simp [dFactor_def]

/-- Integer-argument complete failure density
`\rho_4^{\mathbb{Z}} = \sum_{j=0}^4 (-1)^j \binom{4}{j} d_j`. -/
@[expose] noncomputable def rhoZ4 : ℝ :=
  ∑ j ∈ Finset.range 5, (-1 : ℝ) ^ j * (Nat.choose 4 j : ℝ) * dFactor j

/-- Definitional unfolding of `rhoZ4`. -/
theorem rhoZ4_def :
    rhoZ4 = ∑ j ∈ Finset.range 5, (-1 : ℝ) ^ j * (Nat.choose 4 j : ℝ) * dFactor j := rfl

/-! ### Prefix Product, Exponential, and Tail Error Bounds -/

private lemma list_map_prod_nonneg_le_one (g : ℕ → ℝ) :
    ∀ l : List ℕ, (∀ p ∈ l, 0 ≤ g p ∧ g p ≤ 1) →
      0 ≤ (l.map g).prod ∧ (l.map g).prod ≤ 1
  | [], _ => by simp
  | a :: t, hl => by
    obtain ⟨ha0, ha1⟩ := hl a List.mem_cons_self
    obtain ⟨ht0, ht1⟩ := list_map_prod_nonneg_le_one g t
      fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg ha0 ht0,
      (mul_le_mul_of_nonneg_right ha1 ht0).trans (by simpa using ht1)⟩

private lemma prodEPrelimAux_bound {D : ℤ} (hD : 0 < D) (j minP : ℕ)
    (hj : j ≤ minP * (minP - 1)) :
    ∀ (l : List ℕ) (accReal : ℝ) (accInt : ℤ) (ε : ℝ),
      (∀ p ∈ l, 2 ≤ p) → 0 ≤ accInt → |accReal - (accInt : ℝ) / D| ≤ ε →
      0 ≤ prodEPrelimAux j minP l accInt ∧
      |accReal * ((l.filter (minP ≤ ·)).map (fun p : ℕ ↦
        1 - (j : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))).prod -
        (prodEPrelimAux j minP l accInt : ℝ) / D| ≤ ε + (l.length : ℝ) / D
  | [], accReal, accInt, ε, _, h0, herr => by
    have hnil : prodEPrelimAux j minP [] accInt = accInt := rfl
    rw [hnil]
    simpa using ⟨h0, herr⟩
  | p :: ps, accReal, accInt, ε, hp, h0, herr => by
    simp only [List.filter_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hp2 : 2 ≤ p := hp p List.mem_cons_self
    by_cases hmp : minP ≤ p
    · have hcons : prodEPrelimAux j minP (p :: ps) accInt =
          prodEPrelimAux j minP ps
            (accInt - (accInt * (j : ℤ)) / ((p * (p - 1) : ℕ) : ℤ)) := by
        change (if minP ≤ p then strictZ _ _ else _) = _
        rw [ite_eq_left hmp, strictZ_eq]
      rw [hcons]
      simp only [hmp, decide_true, ↓reduceIte, List.map_cons, List.prod_cons]
      have hpp1 : minP * (minP - 1) ≤ p * (p - 1) :=
        Nat.mul_le_mul hmp (Nat.sub_le_sub_right hmp 1)
      have hg : 0 < ((p * (p - 1) : ℕ) : ℤ) := by
        have : 1 ≤ p * (p - 1) := Nat.mul_pos (by omega) (by omega)
        exact_mod_cast this
      have hnumg : (j : ℤ) ≤ ((p * (p - 1) : ℕ) : ℤ) := by exact_mod_cast le_trans hj hpp1
      obtain ⟨h0', _, herr'⟩ := prodSubDiv_step hD hg (Int.natCast_nonneg j) hnumg h0 herr
      have hsub : (1 - ((j : ℤ) : ℝ) / (((p * (p - 1) : ℕ) : ℤ) : ℝ)) =
          1 - (j : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
      rw [hsub] at herr'
      obtain ⟨r0, rerr⟩ := prodEPrelimAux_bound hD j minP hj ps
        (accReal * (1 - (j : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))))
        (accInt - (accInt * (j : ℤ)) / ((p * (p - 1) : ℕ) : ℤ))
        (ε + 1 / D) (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) h0' (by simpa using herr')
      rw [mul_assoc] at rerr
      exact ⟨r0, le_trans rerr (le_of_eq (by ring))⟩
    · have hcons : prodEPrelimAux j minP (p :: ps) accInt =
          prodEPrelimAux j minP ps accInt := by
        change (if minP ≤ p then strictZ _ _ else _) = _
        rw [ite_eq_right hmp]
      rw [hcons, decide_eq_false hmp]
      obtain ⟨r0, rerr⟩ := prodEPrelimAux_bound hD j minP hj ps accReal accInt ε
        (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) h0 herr
      have hD_pos : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
      exact ⟨r0, le_trans rerr (by gcongr; linarith)⟩

private lemma prodDPrelimAux_bound {D : ℤ} (hD : 0 < D) (j : ℕ) (hj : j ≤ 4) :
    ∀ (l : List ℕ) (accReal : ℝ) (accInt : ℤ) (ε : ℝ),
      (∀ p ∈ l, 2 ≤ p) → 0 ≤ accInt → |accReal - (accInt : ℝ) / D| ≤ ε →
      0 ≤ prodDPrelimAux j 5 l accInt ∧
      |accReal * ((l.filter (5 ≤ ·)).map (fun p : ℕ ↦ 1 - (j : ℝ) / (p : ℝ) ^ 2)).prod -
        (prodDPrelimAux j 5 l accInt : ℝ) / D| ≤ ε + (l.length : ℝ) / D
  | [], accReal, accInt, ε, _, h0, herr => by
    have hnil : prodDPrelimAux j 5 [] accInt = accInt := rfl
    rw [hnil]
    simpa using ⟨h0, herr⟩
  | p :: ps, accReal, accInt, ε, hp, h0, herr => by
    simp only [List.filter_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hp2 : 2 ≤ p := hp p List.mem_cons_self
    by_cases hmp : 5 ≤ p
    · have hcons : prodDPrelimAux j 5 (p :: ps) accInt =
          prodDPrelimAux j 5 ps (accInt - (accInt * (j : ℤ)) / ((p * p : ℕ) : ℤ)) := by
        change (if 5 ≤ p then strictZ _ _ else _) = _
        rw [ite_eq_left hmp, strictZ_eq]
      rw [hcons]
      simp only [hmp, decide_true, ↓reduceIte, List.map_cons, List.prod_cons]
      have hg : 0 < ((p * p : ℕ) : ℤ) := by positivity
      have hnumg : (j : ℤ) ≤ ((p * p : ℕ) : ℤ) := by
        have : 25 ≤ p * p := Nat.mul_le_mul hmp hmp
        exact_mod_cast (by omega : j ≤ p * p)
      obtain ⟨h0', _, herr'⟩ := prodSubDiv_step hD hg (Int.natCast_nonneg j) hnumg h0 herr
      have hsub : (1 - ((j : ℤ) : ℝ) / (((p * p : ℕ) : ℤ) : ℝ)) = 1 - (j : ℝ) / (p : ℝ) ^ 2 := by
        simp [sq]
      rw [hsub] at herr'
      obtain ⟨r0, rerr⟩ := prodDPrelimAux_bound hD j hj ps
        (accReal * (1 - (j : ℝ) / (p : ℝ) ^ 2))
        (accInt - (accInt * (j : ℤ)) / ((p * p : ℕ) : ℤ))
        (ε + 1 / D) (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) h0' (by simpa using herr')
      rw [mul_assoc] at rerr
      exact ⟨r0, le_trans rerr (le_of_eq (by ring))⟩
    · have hcons : prodDPrelimAux j 5 (p :: ps) accInt = prodDPrelimAux j 5 ps accInt := by
        change (if 5 ≤ p then strictZ _ _ else _) = _
        rw [ite_eq_right hmp]
      rw [hcons, decide_eq_false hmp]
      obtain ⟨r0, rerr⟩ := prodDPrelimAux_bound hD j hj ps accReal accInt ε
        (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) h0 herr
      have hD_pos : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
      exact ⟨r0, le_trans rerr (by gcongr; linarith)⟩

private lemma abs_rexp_sub_fpPoly_exp_le {x : ℝ} {u : ℤ} {ε : ℝ}
    (_hε : 0 ≤ ε) (hx : |x| ≤ 2 / 5) (hu : |x - (u : ℝ) / scaleD| ≤ ε)
    (hy_top : (u : ℝ) / scaleD ≤ 1 / 20) (hε_le : ε ≤ 1 / 10) :
    |Real.exp x - (fpPoly scaleD (expCoeffZ scaleD) u 28 : ℝ) / scaleD| ≤
      (11 / 5 : ℝ) * ε + (1 / 2 : ℝ) ^ 28 * (29 / ((Nat.factorial 28 : ℝ) * 28)) +
        112 / (scaleD : ℝ) := by
  have hD_val : scaleD = (10 : ℤ) ^ 65 := rfl
  have hD_pos : (0 : ℝ) < (scaleD : ℝ) := by rw [hD_val]; norm_num
  have hD4 : 4 ≤ scaleD := by rw [hD_val]; norm_num
  set y : ℝ := (u : ℝ) / scaleD
  have hy_bd : |y| ≤ 1 / 2 := by
    have := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm] at this
    linarith
  have hexp_xy : |Real.exp x - Real.exp y| ≤ (11 / 5 : ℝ) * ε := by
    have hdiff : Real.exp x - Real.exp y = Real.exp y * (Real.exp (x - y) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    have hy_exp : Real.exp y ≤ 11 / 10 := by
      rcases le_total y 0 with hy0 | hy0
      · exact le_trans (Real.exp_le_one_iff.mpr hy0) (by norm_num)
      · have hb := Real.exp_bound (x := y) (by rw [abs_of_nonneg hy0]; linarith) zero_lt_one
        simp only [Finset.range_one, Finset.sum_singleton] at hb
        norm_num at hb
        rw [abs_of_nonneg hy0] at hb
        linarith [(abs_le.mp hb).2]
    have hxy_bd : |x - y| ≤ 1 := by linarith
    have hxy_exp := Real.exp_bound hxy_bd zero_lt_one
    simp only [Finset.range_one, Finset.sum_singleton] at hxy_exp
    norm_num at hxy_exp
    rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos y)]
    calc Real.exp y * |Real.exp (x - y) - 1|
        ≤ (11 / 10 : ℝ) * (|x - y| * 2) :=
          mul_le_mul hy_exp hxy_exp (abs_nonneg _) (by positivity)
      _ = (11 / 5 : ℝ) * |x - y| := by ring
      _ ≤ (11 / 5 : ℝ) * ε := by gcongr
  have hexp_tay : |Real.exp y - ∑ m ∈ Finset.range 28, y ^ m / (Nat.factorial m : ℝ)| ≤
      (1 / 2 : ℝ) ^ 28 * (29 / ((Nat.factorial 28 : ℝ) * 28)) := by
    have hb := Real.exp_bound (by linarith : |y| ≤ 1) (by omega : 0 < 28)
    have hpow : |y| ^ 28 ≤ (1 / 2 : ℝ) ^ 28 := pow_le_pow_left₀ (abs_nonneg y) hy_bd 28
    calc |Real.exp y - ∑ m ∈ Finset.range 28, y ^ m / (Nat.factorial m : ℝ)|
        ≤ |y| ^ 28 * ((Nat.succ 28 : ℝ) / ((Nat.factorial 28 : ℝ) * (28 : ℕ))) := hb
      _ ≤ (1 / 2 : ℝ) ^ 28 * ((Nat.succ 28 : ℝ) / ((Nat.factorial 28 : ℝ) * (28 : ℕ))) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (1 / 2 : ℝ) ^ 28 * (29 / ((Nat.factorial 28 : ℝ) * 28)) := by norm_num
  let C : ℕ → ℝ := fun m ↦ 1 / (Nat.factorial m : ℝ)
  have hc_err : ∀ k : ℕ, |(expCoeffZ scaleD k : ℝ) / scaleD - C k| ≤ 1 / scaleD := by
    intro k
    have hk_pos : 0 < (Nat.factorial k : ℤ) := Int.natCast_pos.mpr (Nat.factorial_pos k)
    have heq : (expCoeffZ scaleD k : ℝ) / scaleD - C k =
        (((scaleD / (Nat.factorial k : ℤ) : ℤ) : ℝ) -
          (scaleD : ℝ) / (Nat.factorial k : ℤ)) / scaleD := by
      simp only [expCoeffZ, C, Int.cast_natCast]; field_simp
    rw [heq, abs_div, abs_of_pos hD_pos, abs_sub_comm]
    exact div_le_div_of_nonneg_right
      (abs_div_sub_intCast_ediv_le scaleD (Nat.factorial k) hk_pos) hD_pos.le
  have hC_bd : ∀ k : ℕ, |C k| ≤ 1 := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    simp only [C, abs_div, abs_one, Nat.abs_cast]
    exact div_le_one_of_le₀ hk1 (Nat.cast_nonneg _)
  have hpoly := abs_fpPoly_sub_le hD4 hc_err hC_bd le_rfl (by simp [y]) hy_bd hy_bd 28
  have hsum_eq : ∑ k ∈ Finset.range 28, C k * y ^ k =
      ∑ m ∈ Finset.range 28, y ^ m / (Nat.factorial m : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ by simp [C, div_eq_mul_inv, mul_comm]
  rw [hsum_eq] at hpoly
  have htri1 := abs_add_le (Real.exp x - Real.exp y)
    (Real.exp y - ∑ m ∈ Finset.range 28, y ^ m / (Nat.factorial m : ℝ))
  have htri2 := abs_add_le
    (Real.exp x - ∑ m ∈ Finset.range 28, y ^ m / (Nat.factorial m : ℝ))
    ((∑ m ∈ Finset.range 28, y ^ m / (Nat.factorial m : ℝ)) -
      (fpPoly scaleD (expCoeffZ scaleD) u 28 : ℝ) / scaleD)
  rw [abs_sub_comm (∑ m ∈ Finset.range 28, y ^ m / (Nat.factorial m : ℝ)) _] at htri2
  norm_num at hpoly htri1 htri2 ⊢
  rw [show (28 : ℝ) * (4 / (scaleD : ℝ)) = 112 / (scaleD : ℝ) by ring] at hpoly
  linarith

open Polynomial in
private noncomputable def eLogFullPoly (j R : ℕ) : ℝ[X] :=
  ∑ r ∈ Finset.Icc 1 R,
    Polynomial.C (1 / (r : ℝ)) * (X ^ r - (X + Polynomial.C (j : ℝ) * X ^ 2) ^ r)

open Polynomial in
private lemma eLogFullPoly_natDegree_le (j R : ℕ) :
    (eLogFullPoly j R).natDegree ≤ 2 * R := by
  refine natDegree_finset_sum_le _ _ _ fun r hr ↦ ?_
  have hrR : r ≤ R := (Finset.mem_Icc.mp hr).2
  refine le_trans (natDegree_C_mul_le _ _) ?_
  refine le_trans (natDegree_sub_le _ _) (max_le (by simp; omega) ?_)
  have hdeg : (X + Polynomial.C (j : ℝ) * X ^ 2).natDegree ≤ 2 :=
    le_trans (natDegree_add_le _ _) (max_le (by simp) (le_trans (natDegree_C_mul_le _ _) (by simp)))
  exact le_trans natDegree_pow_le (by nlinarith)

open Polynomial in
private lemma eLogFullPoly_coeff_eq (j R n : ℕ) :
    (eLogFullPoly j R).coeff n =
      if n < 2 then 0
      else ∑ r ∈ Finset.Icc 1 R,
        if r < n ∧ n ≤ 2 * r then
          -((Nat.choose r (n - r) * j ^ (n - r) : ℕ) : ℝ) / (r : ℝ)
        else 0 := by
  simp only [eLogFullPoly, finset_sum_coeff]
  have hterm : ∀ r ∈ Finset.Icc 1 R,
      (Polynomial.C (1 / (r : ℝ)) * (X ^ r - (X + Polynomial.C (j : ℝ) * X ^ 2) ^ r)).coeff n =
      if r < n ∧ n ≤ 2 * r then
        -((Nat.choose r (n - r) * j ^ (n - r) : ℕ) : ℝ) / (r : ℝ)
      else 0 := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [coeff_C_mul]
    have hpow : X ^ r - (X + Polynomial.C (j : ℝ) * X ^ 2) ^ r =
        -∑ a ∈ Finset.range r,
          Polynomial.C ((Nat.choose r (a + 1) * j ^ (a + 1) : ℕ) : ℝ) * X ^ (r + a + 1) := by
      have hfac : X + Polynomial.C (j : ℝ) * X ^ 2 = X * (Polynomial.C (j : ℝ) * X + 1) := by ring
      rw [hfac, mul_pow, add_pow, Finset.mul_sum, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.sub_zero, pow_zero, one_pow, mul_one, Nat.cast_one]
      have hrest : (∑ x ∈ Finset.range r,
          X ^ r * ((Polynomial.C (j : ℝ) * X) ^ (x + 1) * (Nat.choose r (x + 1) : ℝ[X]))) =
          ∑ a ∈ Finset.range r,
            Polynomial.C ((Nat.choose r (a + 1) * j ^ (a + 1) : ℕ) : ℝ) * X ^ (r + a + 1) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [mul_pow, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, Polynomial.C_eq_natCast]
        ring
      rw [hrest]; ring
    rw [hpow, coeff_neg, finset_sum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hcond : r < n ∧ n ≤ 2 * r
    · have ha_mem : n - r - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (n - r - 1)
        (fun a _ ha ↦ ite_eq_right fun h ↦ absurd (by omega : a = n - r - 1) ha)
        (fun h ↦ absurd ha_mem h), ite_eq_left (by omega), ite_eq_left hcond,
        show n - r - 1 + 1 = n - r by omega]
      ring
    · rw [Finset.sum_eq_zero (fun a ha ↦ ite_eq_right fun h ↦
        absurd (by have := Finset.mem_range.mp ha; omega : r < n ∧ n ≤ 2 * r) hcond),
        ite_eq_right hcond, neg_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hn2
  · refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    exact ite_eq_right (by omega)
  · rfl

private lemma eLogFullPoly_sum_abs_le (j : ℕ) (hj : j ≤ 16) :
    ∑ n ∈ Finset.Icc 2 33, |(eLogFullPoly j 16).coeff n| ≤ (17 : ℝ) ^ 17 := by
  have hneg : ∀ n : ℕ, (eLogFullPoly j 16).coeff n ≤ 0 := by
    intro n
    rw [eLogFullPoly_coeff_eq]
    split_ifs
    · exact le_rfl
    · refine Finset.sum_nonpos fun r _ ↦ ?_
      split_ifs
      · rw [neg_div, neg_nonpos]; positivity
      · exact le_rfl
  have heval1 : (eLogFullPoly j 16).eval 1 =
      ∑ n ∈ Finset.Icc 2 33, (eLogFullPoly j 16).coeff n := by
    rw [(eLogFullPoly j 16).eval_eq_sum_range]
    have hdeg : Finset.range ((eLogFullPoly j 16).natDegree + 1) ⊆ Finset.range 34 :=
      Finset.range_mono ((Nat.add_le_add_right (eLogFullPoly_natDegree_le j 16) 1).trans (by omega))
    rw [Finset.sum_subset hdeg fun k _ hk ↦ by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (by have := Finset.mem_range.not.mp hk; omega), zero_mul]]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hc0 : (eLogFullPoly j 16).coeff 0 = 0 := by rw [eLogFullPoly_coeff_eq]; simp
    have hc1 : (eLogFullPoly j 16).coeff 1 = 0 := by rw [eLogFullPoly_coeff_eq]; simp
    simp only [one_pow, mul_one, hc0, hc1, add_zero, zero_add]
    refine Finset.sum_bij (fun k _ ↦ k + 2)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      (fun a _ b _ hab ↦ by omega)
      (fun n hn ↦ ⟨n - 2, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
        by have := Finset.mem_Icc.mp hn; omega⟩)
      (fun _ _ ↦ rfl)
  calc ∑ n ∈ Finset.Icc 2 33, |(eLogFullPoly j 16).coeff n|
      = ∑ n ∈ Finset.Icc 2 33, -(eLogFullPoly j 16).coeff n :=
        Finset.sum_congr rfl fun n _ ↦ abs_of_nonpos (hneg n)
    _ = -(eLogFullPoly j 16).eval 1 := by rw [Finset.sum_neg_distrib, heval1]
    _ = ∑ r ∈ Finset.Icc (1 : ℕ) 16, ((1 + (j : ℝ)) ^ r - 1) / (r : ℝ) := by
        simp only [eLogFullPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_add, one_pow, mul_one]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ ≤ ∑ r ∈ Finset.Icc (1 : ℕ) 16, (17 : ℝ) ^ r := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
        have hj17 : (1 + (j : ℝ)) ^ r ≤ (17 : ℝ) ^ r := by
          gcongr; exact_mod_cast (by omega : 1 + j ≤ 17)
        calc ((1 + (j : ℝ)) ^ r - 1) / (r : ℝ)
            ≤ (17 : ℝ) ^ r / (r : ℝ) := by gcongr; linarith
          _ ≤ (17 : ℝ) ^ r / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hr1
          _ = (17 : ℝ) ^ r := div_one _
    _ ≤ (17 : ℝ) ^ 17 := by
        have hsub : Finset.Icc (1 : ℕ) 16 ⊆ Finset.range 17 := fun r hr ↦
          Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega)
        calc ∑ r ∈ Finset.Icc (1 : ℕ) 16, (17 : ℝ) ^ r
            ≤ ∑ r ∈ Finset.range 17, (17 : ℝ) ^ r :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ ≤ (17 : ℝ) ^ 17 := by norm_num

private lemma eFactorFromTableZ_16_32_28 (D : ℤ) (minP j : ℕ) (ps : List ℕ) (pzTable : List ℤ) :
    eFactorFromTableZ D 16 32 28 minP j ps pzTable =
      fpMul D (prodEPrelimZ j minP D ps) (fpPoly D (expCoeffZ D) (sumInt (fun n ↦
        if 2 ≤ n then fpMul D (eLogCoeffZ D j 16 n) (pzTable[n]?.getD 0) else 0) 33) 28) := rfl

private lemma dFactorFromTableZ_32_28 (D : ℤ) (j : ℕ) (ps : List ℕ) (pzTable : List ℤ) :
    dFactorFromTableZ D 32 28 j ps pzTable =
      fpMul D (prodDPrelimZ j 5 D ps) (fpPoly D (expCoeffZ D) (sumInt (fun r ↦
        if 1 ≤ r then fpMul D ((-((j : ℤ) ^ r) * D) / (r : ℤ))
          (pzTable[2 * r]?.getD 0) else 0) 17) 28) := rfl

private noncomputable def eulerLogProd (minP j : ℕ) : ℝ :=
  ∏' q : {q : Nat.Primes // minP ≤ (q : ℕ)}, (1 - (j : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)))

private lemma eulerLogProd_approx {minP j : ℕ} (hminP : 2 ≤ minP) (hminP_le : minP ≤ 200)
    (hj1 : 1 ≤ j) (hj : j < minP * (minP - 1)) (hj16 : j ≤ 16) :
    |eulerLogProd minP j -
      (eFactorFromTableZ scaleD 16 32 28 minP j primes200 pzTable32Lit : ℝ) / scaleD| ≤
      8 * (10 ^ 34 : ℝ)⁻¹ := by
  have hD_val : scaleD = (10 : ℤ) ^ 65 := rfl
  have hD_pos : (0 : ℝ) < (scaleD : ℝ) := by rw [hD_val]; norm_num
  set D := scaleD
  have hD_r : (D : ℝ) = (10 : ℝ) ^ 65 := by exact_mod_cast hD_val
  let f : ℕ → ℝ := fun p ↦ 1 - (j : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
  have hq_pos : ∀ q : {q : Nat.Primes // minP ≤ (q : ℕ)},
      0 < (q : ℝ) * ((q : ℝ) - 1) ∧ (j : ℝ) < (q : ℝ) * ((q : ℝ) - 1) := by
    intro q
    have hqm : minP ≤ (q : ℕ) := q.2
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.1.2.two_le
    have hprod_ge : (minP * (minP - 1) : ℕ) ≤ (q : ℕ) * ((q : ℕ) - 1) :=
      Nat.mul_le_mul hqm (Nat.sub_le_sub_right hqm 1)
    refine ⟨mul_pos (by linarith) (by linarith), ?_⟩
    have : ((q * (q - 1) : ℕ) : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
      simp [Nat.cast_sub (by omega : 1 ≤ (q : ℕ))]
    rw [← this]
    exact_mod_cast lt_of_lt_of_le hj hprod_ge
  have hg_sum : Summable (fun q : {q : Nat.Primes // minP ≤ (q : ℕ)} ↦
      (j : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := by
    refine Summable.of_nonneg_of_le (fun q ↦ div_nonneg (Nat.cast_nonneg _) (hq_pos q).1.le)
      (fun q ↦ ?_) ((summable_primeZetaTail le_rfl).mul_left (2 * (j : ℝ)))
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.1.2.two_le
    have hqq1 : (q : ℝ) ^ 2 ≤ 2 * ((q : ℝ) * ((q : ℝ) - 1)) := by nlinarith
    rw [div_le_iff₀ (hq_pos q).1]
    calc (j : ℝ) = (2 * (j : ℝ)) * (1 / 2 : ℝ) := by ring
      _ ≤ (2 * (j : ℝ)) * ((q : ℝ)⁻¹ ^ 2 * ((q : ℝ) * ((q : ℝ) - 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
          linarith
      _ = 2 * (j : ℝ) * (q : ℝ)⁻¹ ^ 2 * ((q : ℝ) * ((q : ℝ) - 1)) := by ring
  have hpos_m : ∀ q : {q : Nat.Primes // minP ≤ (q : ℕ)}, 0 < f (q : ℕ) := fun q ↦
    sub_pos.mpr (by rw [div_lt_one (hq_pos q).1]; exact (hq_pos q).2)
  have hlog_m : Summable (fun q : {q : Nat.Primes // minP ≤ (q : ℕ)} ↦
      Real.log (f (q : ℕ))) := by
    simpa [f, sub_eq_add_neg] using Real.summable_log_one_add_of_summable hg_sum.neg
  have hsplit := tprod_primes_ge_eq_list_prod_mul_tprod minP 200 hminP_le hpos_m hlog_m
    primes200 primes200_nodup primes200_mem_iff
  let subM : {q : Nat.Primes // 200 ≤ (q : ℕ)} → {q : Nat.Primes // minP ≤ (q : ℕ)} :=
    fun q ↦ ⟨q.1, le_trans hminP_le q.2⟩
  have hg200 : Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦
      (j : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) :=
    hg_sum.comp_injective (i := subM) (fun _ _ hab ↦ Subtype.ext (by simpa [subM] using hab))
  have htail_eq : (∏' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, f (q : ℕ)) =
      Real.exp (∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, Real.log (f (q : ℕ))) := by
    refine (rexp_tsum_log_one_sub_eq_tprod (fun q ↦ ?_) hg200).symm
    have hq200 : (200 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.2
    have hj16r : (j : ℝ) ≤ 16 := by exact_mod_cast hj16
    have hden : 0 < (q : ℝ) * ((q : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    rw [div_lt_one hden]; nlinarith
  set logTailReal : ℝ := ∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, Real.log (f (q : ℕ))
  have hsum_log : Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦ Real.log (f (q : ℕ))) := by
    simpa [f, sub_eq_add_neg] using Real.summable_log_one_add_of_summable hg200.neg
  have hlt_bd : |logTailReal| ≤ 2 / 5 := by
    have hterm : ∀ q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
        |Real.log (f (q : ℕ))| ≤ 4 * (j : ℝ) * (q : ℝ)⁻¹ ^ 2 := by
      intro q
      have hq200 : (200 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.2
      have hq_pos' : 0 < (q : ℝ) := by linarith
      have hqq1_pos : 0 < (q : ℝ) * ((q : ℝ) - 1) := mul_pos hq_pos' (by linarith)
      set y := (j : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))
      have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hqq1_pos.le
      have hy1 : y ≤ 1 / 2 := by
        rw [div_le_iff₀ hqq1_pos]
        have : (j : ℝ) ≤ 16 := by exact_mod_cast hj16
        nlinarith
      have hlog_neg : Real.log (1 - y) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have habs := abs_log_one_sub_add_sum_le hy0 hy1 1
      simp only [Finset.range_one, Finset.sum_singleton, pow_one, Nat.cast_zero, zero_add,
        div_one] at habs
      have h1 := (abs_le.mp habs).2
      norm_num at h1
      have h2 : y ^ 2 ≤ (1 / 2) * y := by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right hy1 hy0
      have h1' : -Real.log (1 - y) ≤ 2 * y := by linarith
      have hy_le : y ≤ 2 * (j : ℝ) * (q : ℝ)⁻¹ ^ 2 := by
        rw [show y = (j : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) from rfl,
          show 2 * (j : ℝ) * (q : ℝ)⁻¹ ^ 2 = (2 * (j : ℝ)) / (q : ℝ) ^ 2 by
            rw [inv_pow, div_eq_mul_inv],
          div_le_div_iff₀ hqq1_pos (pow_pos hq_pos' 2)]
        have hj0' : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
        calc (j : ℝ) * (q : ℝ) ^ 2
            ≤ (j : ℝ) * (2 * ((q : ℝ) * ((q : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left (by nlinarith) hj0'
          _ = 2 * (j : ℝ) * ((q : ℝ) * ((q : ℝ) - 1)) := by ring
      rw [show f (q : ℕ) = 1 - y by rfl, abs_of_nonpos hlog_neg]
      linarith
    have hnorm_sum : Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦
        ‖Real.log (f (q : ℕ))‖) := by
      simp_rw [Real.norm_eq_abs]
      exact hsum_log.abs
    have hnorm_le := norm_tsum_le_tsum_norm hnorm_sum
    simp_rw [Real.norm_eq_abs] at hnorm_le
    calc |logTailReal|
        ≤ ∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, |Real.log (f (q : ℕ))| := hnorm_le
      _ ≤ ∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, 4 * (j : ℝ) * (q : ℝ)⁻¹ ^ 2 :=
          hsum_log.abs.tsum_le_tsum hterm ((summable_primeZetaTail le_rfl).mul_left _)
      _ = 4 * (j : ℝ) * primeZetaTail 200 2 := by rw [tsum_mul_left, primeZetaTail_def]
      _ ≤ 4 * 16 * (1 / ((2 - 1 : ℝ) * (200 : ℝ) ^ (2 - 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hj16) (by norm_num))
            (primeZetaTail_200_le le_rfl) (tsum_nonneg fun _ ↦ by positivity) (by positivity)
      _ ≤ 2 / 5 := by norm_num
  have hsum_poly : Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦
      ∑ n ∈ Finset.Icc 2 33, (eLogFullPoly j 16).coeff n * (q : ℝ)⁻¹ ^ n) := by
    refine summable_sum fun n hn ↦ ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    exact (summable_primeZetaTail hn2).mul_left _
  have hswap_poly : (∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
      ∑ n ∈ Finset.Icc 2 33, (eLogFullPoly j 16).coeff n * (q : ℝ)⁻¹ ^ n) =
      ∑ n ∈ Finset.Icc 2 33, (eLogFullPoly j 16).coeff n * primeZetaTail 200 n := by
    rw [Summable.tsum_finsetSum (fun n hn ↦
      (summable_primeZetaTail (Finset.mem_Icc.mp hn).1).mul_left _)]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [tsum_mul_left, primeZetaTail_def]
  have hanalytic_err : |logTailReal -
      ∑ n ∈ Finset.Icc 2 33, (eLogFullPoly j 16).coeff n * primeZetaTail 200 n| ≤
      2 * (10 ^ 36 : ℝ)⁻¹ := by
    rw [← hswap_poly, ← hsum_log.tsum_sub hsum_poly]
    have hterm : ∀ q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
        |Real.log (f (q : ℕ)) -
          ∑ n ∈ Finset.Icc 2 33, (eLogFullPoly j 16).coeff n * (q : ℝ)⁻¹ ^ n| ≤
          4 * (5 / 4 : ℝ) ^ 17 * (q : ℝ)⁻¹ ^ 17 := by
      intro q
      have hq211 : (211 : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast prime_ge_211_of_ge_200 q.1.2 q.2
      set t : ℝ := (q : ℝ)⁻¹
      have ht0 : 0 < t := by positivity
      have ht_le : t ≤ 1 / 211 := by
        rw [show t = 1 / (q : ℝ) by simp [t, one_div]]
        exact one_div_le_one_div_of_le (by norm_num) hq211
      set y1 : ℝ := t + (j : ℝ) * t ^ 2
      have hy1_nonneg : 0 ≤ y1 := by positivity
      have hy1_le_t : y1 ≤ (5 / 4 : ℝ) * t := by
        have hj_r : (j : ℝ) ≤ 16 := by exact_mod_cast hj16
        calc t + (j : ℝ) * t ^ 2 = t * (1 + (j : ℝ) * t) := by ring
          _ ≤ t * (1 + 16 * (1 / 211)) := by gcongr
          _ ≤ (5 / 4 : ℝ) * t := by nlinarith
      have hy1_half : y1 ≤ 1 / 2 := by linarith
      have ht_half : t ≤ 1 / 2 := by linarith
      have hq_ne : (q : ℝ) ≠ 0 := by linarith
      have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
      have hf_div : f (q : ℕ) = (1 - y1) / (1 - t) := by
        simp only [f, y1, t]
        rw [show (1 : ℝ) - (q : ℝ)⁻¹ = ((q : ℝ) - 1) / (q : ℝ) by field_simp [hq_ne]]
        field_simp [hq_ne, hq1_ne]; ring
      rw [hf_div, Real.log_div (by linarith) (by linarith)]
      have hlog1 := abs_log_one_sub_add_sum_le hy1_nonneg hy1_half 16
      have hlog2 := abs_log_one_sub_add_sum_le ht0.le ht_half 16
      have hpoly_eval : (∑ i ∈ Finset.range 16, t ^ (i + 1) / (i + 1 : ℝ)) -
          (∑ i ∈ Finset.range 16, y1 ^ (i + 1) / (i + 1 : ℝ)) =
          ∑ n ∈ Finset.Icc 2 33, (eLogFullPoly j 16).coeff n * t ^ n := by
        have heq_eval : (eLogFullPoly j 16).eval t =
            ∑ n ∈ Finset.Icc 2 33, (eLogFullPoly j 16).coeff n * t ^ n := by
          rw [(eLogFullPoly j 16).eval_eq_sum_range]
          have hdeg : Finset.range ((eLogFullPoly j 16).natDegree + 1) ⊆ Finset.range 34 :=
            Finset.range_mono ((Nat.add_le_add_right (eLogFullPoly_natDegree_le j 16) 1).trans
              (by omega))
          rw [Finset.sum_subset hdeg fun k _ hk ↦ by
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt
              (by have := Finset.mem_range.not.mp hk; omega), zero_mul]]
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have hc0 : (eLogFullPoly j 16).coeff 0 = 0 := by rw [eLogFullPoly_coeff_eq]; simp
          have hc1 : (eLogFullPoly j 16).coeff 1 = 0 := by rw [eLogFullPoly_coeff_eq]; simp
          simp only [pow_zero, mul_one, pow_one, hc0, hc1, zero_mul, add_zero, zero_add]
          refine Finset.sum_bij (fun k _ ↦ k + 2)
            (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
            (fun a _ b _ hab ↦ by omega)
            (fun n hn ↦ ⟨n - 2, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
              by have := Finset.mem_Icc.mp hn; omega⟩)
            (fun _ _ ↦ rfl)
        rw [← heq_eval, ← Finset.sum_sub_distrib]
        simp only [eLogFullPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_add]
        refine Finset.sum_bij (fun i _ ↦ i + 1)
          (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
          (fun a _ b _ hab ↦ by omega)
          (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega),
            by have := Finset.mem_Icc.mp hr; omega⟩)
          (fun i _ ↦ by dsimp only [y1]; push_cast; ring)
      have hdiff : (Real.log (1 - y1) - Real.log (1 - t)) -
          ∑ n ∈ Finset.Icc 2 33, (eLogFullPoly j 16).coeff n * t ^ n =
          (-Real.log (1 - t) - ∑ i ∈ Finset.range 16, t ^ (i + 1) / (i + 1 : ℝ)) -
          (-Real.log (1 - y1) - ∑ i ∈ Finset.range 16, y1 ^ (i + 1) / (i + 1 : ℝ)) := by
        rw [← hpoly_eval]; ring
      rw [hdiff]
      have hpow1 : y1 ^ 17 ≤ ((5 / 4 : ℝ) * t) ^ 17 := pow_le_pow_left₀ hy1_nonneg hy1_le_t 17
      have hpow2 : t ^ 17 ≤ ((5 / 4 : ℝ) * t) ^ 17 :=
        pow_le_pow_left₀ ht0.le (by linarith) 17
      calc |(-Real.log (1 - t) - ∑ i ∈ Finset.range 16, t ^ (i + 1) / (i + 1 : ℝ)) -
              (-Real.log (1 - y1) - ∑ i ∈ Finset.range 16, y1 ^ (i + 1) / (i + 1 : ℝ))|
          ≤ |-Real.log (1 - t) - ∑ i ∈ Finset.range 16, t ^ (i + 1) / (i + 1 : ℝ)| +
              |-Real.log (1 - y1) - ∑ i ∈ Finset.range 16, y1 ^ (i + 1) / (i + 1 : ℝ)| :=
            abs_sub _ _
        _ ≤ 2 * t ^ 17 + 2 * y1 ^ 17 := add_le_add hlog2 hlog1
        _ ≤ 2 * ((5 / 4 : ℝ) * t) ^ 17 + 2 * ((5 / 4 : ℝ) * t) ^ 17 := by linarith
        _ = 4 * (5 / 4 : ℝ) ^ 17 * t ^ 17 := by ring
    have hnorm_sum : Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦
        ‖Real.log (f (q : ℕ)) -
          ∑ n ∈ Finset.Icc 2 33, (eLogFullPoly j 16).coeff n * (q : ℝ)⁻¹ ^ n‖) := by
      simp_rw [Real.norm_eq_abs]
      exact (hsum_log.sub hsum_poly).abs
    have hnorm_le := norm_tsum_le_tsum_norm hnorm_sum
    simp_rw [Real.norm_eq_abs] at hnorm_le
    calc |∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
            (Real.log (f (q : ℕ)) -
              ∑ n ∈ Finset.Icc 2 33, (eLogFullPoly j 16).coeff n * (q : ℝ)⁻¹ ^ n)|
        ≤ ∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
            |Real.log (f (q : ℕ)) -
              ∑ n ∈ Finset.Icc 2 33, (eLogFullPoly j 16).coeff n * (q : ℝ)⁻¹ ^ n| := hnorm_le
      _ ≤ ∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, 4 * (5 / 4 : ℝ) ^ 17 * (q : ℝ)⁻¹ ^ 17 :=
          (hsum_log.sub hsum_poly).abs.tsum_le_tsum hterm
            ((summable_primeZetaTail (by omega : 2 ≤ 17)).mul_left _)
      _ = 4 * (5 / 4 : ℝ) ^ 17 * primeZetaTail 200 17 := by rw [tsum_mul_left, primeZetaTail_def]
      _ ≤ 4 * (5 / 4 : ℝ) ^ 17 * (1 / ((17 - 1 : ℝ) * (200 : ℝ) ^ (17 - 1))) :=
          mul_le_mul_of_nonneg_left (primeZetaTail_200_le (by omega)) (by positivity)
      _ ≤ 2 * (10 ^ 36 : ℝ)⁻¹ := by norm_num
  set logTailInt : ℤ := sumInt (fun n ↦
    if 2 ≤ n then fpMul D (eLogCoeffZ D j 16 n) (pzTable32Lit[n]?.getD 0) else 0) 33
  have hcoeff_err : ∀ n : ℕ, 2 ≤ n →
      |(eLogFullPoly j 16).coeff n - (eLogCoeffZ D j 16 n : ℝ) / D| ≤ 16 / (D : ℝ) := by
    intro n hn2
    rw [eLogFullPoly_coeff_eq, ite_eq_right (by omega : ¬ n < 2), eLogCoeffZ, sumInt_eq,
      Finset.sum_range_succ', ite_eq_left rfl, add_zero]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    have hbij : ∑ x ∈ Finset.range (min 16 n),
        (if x + 1 < n ∧ n ≤ 2 * (x + 1) then
          -((chooseFast (x + 1) (n - (x + 1)) * j ^ (n - (x + 1)) : ℕ) : ℤ) * D /
            ((x + 1 : ℕ) : ℤ)
        else 0) =
        ∑ r ∈ Finset.Icc 1 (min 16 n),
          if r < n ∧ n ≤ 2 * r then
            -((Nat.choose r (n - r) * j ^ (n - r) : ℕ) : ℤ) * D / (r : ℤ)
          else 0 := by
      refine Finset.sum_bij (fun x _ ↦ x + 1)
        (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hx; omega⟩)
        (fun a _ b _ hab ↦ by omega)
        (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega),
          by have := Finset.mem_Icc.mp hr; omega⟩)
        (fun x _ ↦ by simp [chooseFast_eq])
    have hext : ∑ r ∈ Finset.Icc 1 (min 16 n),
        (if r < n ∧ n ≤ 2 * r then
          -((Nat.choose r (n - r) * j ^ (n - r) : ℕ) : ℤ) * D / (r : ℤ)
        else 0) =
        ∑ r ∈ Finset.Icc 1 16,
          if r < n ∧ n ≤ 2 * r then
            -((Nat.choose r (n - r) * j ^ (n - r) : ℕ) : ℤ) * D / (r : ℤ)
          else 0 := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.min_le_left 16 n))
        fun r hr hnr ↦ ?_
      rw [Finset.mem_Icc] at hr hnr
      exact ite_eq_right fun ⟨hrn, _⟩ ↦ hnr ⟨hr.1, le_min hr.2 (le_of_lt hrn)⟩
    rw [hbij, hext, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ Finset.Icc 1 16,
            ((if r < n ∧ n ≤ 2 * r then
                -((Nat.choose r (n - r) * j ^ (n - r) : ℕ) : ℝ) / (r : ℝ)
              else 0) -
             ((if r < n ∧ n ≤ 2 * r then
                -((Nat.choose r (n - r) * j ^ (n - r) : ℕ) : ℤ) * D / (r : ℤ)
              else 0 : ℤ) : ℝ) / D)|
        ≤ ∑ r ∈ Finset.Icc 1 16,
            |(if r < n ∧ n ≤ 2 * r then
                -((Nat.choose r (n - r) * j ^ (n - r) : ℕ) : ℝ) / (r : ℝ)
              else 0) -
             ((if r < n ∧ n ≤ 2 * r then
                -((Nat.choose r (n - r) * j ^ (n - r) : ℕ) : ℤ) * D / (r : ℤ)
              else 0 : ℤ) : ℝ) / D| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.Icc 1 16, 1 / (D : ℝ) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr_pos : 0 < (r : ℤ) := Int.natCast_pos.mpr (Finset.mem_Icc.mp hr).1
          split_ifs
          · set num : ℤ := -((Nat.choose r (n - r) * j ^ (n - r) : ℕ) : ℤ) * D
            have heq : -((Nat.choose r (n - r) * j ^ (n - r) : ℕ) : ℝ) / (r : ℝ) -
                ((num / (r : ℤ) : ℤ) : ℝ) / D =
                ((num : ℝ) / (r : ℤ) - ((num / (r : ℤ) : ℤ) : ℝ)) / D := by
              simp only [num, Int.cast_neg, Int.cast_natCast, Int.cast_mul]; field_simp
            rw [heq, abs_div, abs_of_pos hD_pos]
            exact div_le_div_of_nonneg_right (abs_div_sub_intCast_ediv_le num r hr_pos) hD_pos.le
          · simp only [Int.cast_zero, zero_div, sub_self, abs_zero]
            exact div_nonneg zero_le_one hD_pos.le
      _ = 16 / (D : ℝ) := by simp [Nat.card_Icc, div_eq_mul_inv]
  have hlt_num_err : |logTailReal - (logTailInt : ℝ) / D| ≤ 3 * (10 ^ 34 : ℝ)⁻¹ := by
    have hcz33 : eLogCoeffZ D j 16 33 = 0 := by
      simp only [eLogCoeffZ, sumInt_eq]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr' := Finset.mem_range.mp hr
      split_ifs with h1 h2
      · rfl
      · omega
      · rfl
    have hsum_eq : (logTailInt : ℝ) / D = ∑ n ∈ Finset.Icc 2 33,
        ((fpMul D (eLogCoeffZ D j 16 n) (pzTable32Lit[n]?.getD 0) : ℤ) : ℝ) / D := by
      simp only [logTailInt, sumInt_eq, Int.cast_sum, Finset.sum_div]
      have hite : ∀ i : ℕ,
          ((if 2 ≤ i then fpMul D (eLogCoeffZ D j 16 i) (pzTable32Lit[i]?.getD 0)
            else 0 : ℤ) : ℝ) / D =
          if 2 ≤ i then
            ((fpMul D (eLogCoeffZ D j 16 i) (pzTable32Lit[i]?.getD 0) : ℤ) : ℝ) / D
          else 0 := fun i ↦ by split_ifs <;> simp
      simp_rw [hite]
      rw [← Finset.sum_filter]
      have h32 : Finset.filter (2 ≤ ·) (Finset.range 33) = Finset.Icc 2 32 := by
        ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [h32]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : 32 ≤ 33))
        fun n hn hnin ↦ ?_
      rw [Finset.mem_Icc] at hn hnin
      have hn33 : n = 33 := by omega
      subst hn33
      simp [hcz33, fpMul]
    have h33_zero : (eLogFullPoly j 16).coeff 33 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
        (eLogFullPoly_natDegree_le j 16) (by omega))
    have hmul_err : |∑ n ∈ Finset.Icc 2 33, (eLogFullPoly j 16).coeff n * primeZetaTail 200 n -
        (logTailInt : ℝ) / D| ≤
        (17 : ℝ) ^ 17 * ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹) + 32 * (18 / (D : ℝ)) := by
      rw [hsum_eq, ← Finset.sum_sub_distrib]
      have hterm : ∀ n ∈ Finset.Icc 2 33,
          |(eLogFullPoly j 16).coeff n * primeZetaTail 200 n -
            ((fpMul D (eLogCoeffZ D j 16 n) (pzTable32Lit[n]?.getD 0) : ℤ) : ℝ) / D| ≤
            |(eLogFullPoly j 16).coeff n| * ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹) + 18 / (D : ℝ) := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn33 : n ≤ 33 := (Finset.mem_Icc.mp hn).2
        rcases eq_or_lt_of_le hn33 with rfl | hn32
        · simp only [h33_zero, zero_mul, hcz33, fpMul, Int.zero_ediv, Int.cast_zero, zero_div,
            sub_zero, abs_zero, zero_add]
          exact div_nonneg (by norm_num) hD_pos.le
        · have hn32' : n ≤ 32 := by omega
          have hBx : |(eLogCoeffZ D j 16 n : ℝ) / D| ≤
              |(eLogFullPoly j 16).coeff n| + 16 / (D : ℝ) := by
            have := abs_sub_abs_le_abs_sub
              ((eLogCoeffZ D j 16 n : ℝ) / D) ((eLogFullPoly j 16).coeff n)
            rw [abs_sub_comm] at this
            linarith [hcoeff_err n hn2]
          have hBy : |primeZetaTail 200 n| ≤ 1 := by
            have hpz0 : 0 ≤ primeZetaTail 200 n := tsum_nonneg fun _ ↦ by positivity
            have hpz' := primeZetaTail_200_le hn2
            have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
              linarith
            have h200 : (200 : ℝ) ≤ (200 : ℝ) ^ (n - 1) := le_self_pow₀ (by norm_num) (by omega)
            have hpz1 : primeZetaTail 200 n ≤ 1 := by
              calc primeZetaTail 200 n ≤ 1 / (((n : ℝ) - 1) * (200 : ℝ) ^ (n - 1)) := hpz'
                _ ≤ 1 / (1 * 200) := by gcongr
                _ ≤ 1 := by norm_num
            rw [abs_of_nonneg hpz0]; exact hpz1
          have hm := abs_fpMul_sub_le (by rw [hD_val]; norm_num : 0 < D)
            (hcoeff_err n hn2) (pzTable32_approx hn2 hn32') hBx hBy
          have h_extra : (16 / (D : ℝ)) * ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹) ≤ 1 / (D : ℝ) := by
            calc (16 / (D : ℝ)) * ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹)
                = (16 * ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹)) / D := by ring
              _ ≤ 1 / D := div_le_div_of_nonneg_right (by norm_num) hD_pos.le
          have h16_18 : (16 : ℝ) / D * 1 + (|(eLogFullPoly j 16).coeff n| + 16 / D) *
              ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹) + 1 / D ≤
              |(eLogFullPoly j 16).coeff n| * ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹) + 18 / (D : ℝ) := by
            rw [add_mul]
            linarith [h_extra, show (16 : ℝ) / D * 1 + 1 / D + 1 / D = 18 / (D : ℝ) by ring]
          exact le_trans hm h16_18
      calc |∑ n ∈ Finset.Icc 2 33,
              ((eLogFullPoly j 16).coeff n * primeZetaTail 200 n -
                ((fpMul D (eLogCoeffZ D j 16 n) (pzTable32Lit[n]?.getD 0) : ℤ) : ℝ) / D)|
          ≤ ∑ n ∈ Finset.Icc 2 33,
              |(eLogFullPoly j 16).coeff n * primeZetaTail 200 n -
                ((fpMul D (eLogCoeffZ D j 16 n) (pzTable32Lit[n]?.getD 0) : ℤ) : ℝ) / D| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc 2 33,
              (|(eLogFullPoly j 16).coeff n| * ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹) + 18 / (D : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (∑ n ∈ Finset.Icc 2 33, |(eLogFullPoly j 16).coeff n|) *
              ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹) + 32 * (18 / (D : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Nat.card_Icc]
            norm_num
        _ ≤ (17 : ℝ) ^ 17 * ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹) + 32 * (18 / (D : ℝ)) := by
            gcongr; exact eLogFullPoly_sum_abs_le j hj16
    have htri := abs_add_le
      (logTailReal - ∑ n ∈ Finset.Icc 2 33, (eLogFullPoly j 16).coeff n * primeZetaTail 200 n)
      ((∑ n ∈ Finset.Icc 2 33, (eLogFullPoly j 16).coeff n * primeZetaTail 200 n) -
        (logTailInt : ℝ) / D)
    rw [hD_r] at hmul_err htri ⊢
    norm_num at hanalytic_err hmul_err htri ⊢
    linarith
  have hlt_nonpos : logTailReal ≤ 0 := by
    refine tsum_nonpos fun q ↦ Real.log_nonpos ?_ (sub_le_self _ ?_)
    · have hq200 : (200 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.2
      have hq_pos' : 0 < (q : ℝ) := by linarith
      have hqq1_pos : 0 < (q : ℝ) * ((q : ℝ) - 1) := mul_pos hq_pos' (by linarith)
      have : (j : ℝ) ≤ 16 := by exact_mod_cast hj16
      rw [sub_nonneg, div_le_one hqq1_pos]; nlinarith
    · have hq200 : (200 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.2
      have hq_pos' : 0 < (q : ℝ) := by linarith
      have hqq1_pos : 0 < (q : ℝ) * ((q : ℝ) - 1) := mul_pos hq_pos' (by linarith)
      exact div_nonneg (Nat.cast_nonneg _) hqq1_pos.le
  have hy_top : (logTailInt : ℝ) / scaleD ≤ 1 / 20 := by
    have := (abs_le.mp hlt_num_err).1
    change -(3 * (10 ^ 34 : ℝ)⁻¹) ≤ logTailReal - (logTailInt : ℝ) / scaleD at this
    linarith
  have hexp_err := abs_rexp_sub_fpPoly_exp_le (by positivity) hlt_bd hlt_num_err hy_top
    (by norm_num)
  set tailInt := fpPoly D (expCoeffZ D) logTailInt 28
  have hexp_num : |Real.exp logTailReal - (tailInt : ℝ) / D| ≤ 7 * (10 ^ 34 : ℝ)⁻¹ := by
    change |Real.exp logTailReal -
      (fpPoly scaleD (expCoeffZ scaleD) logTailInt 28 : ℝ) / scaleD| ≤ _ at hexp_err ⊢
    rw [hD_r] at hexp_err ⊢
    norm_num at hexp_err ⊢
    linarith
  obtain ⟨_, hpref_err⟩ := prodEPrelimAux_bound (by rw [hD_val]; norm_num : 0 < D) j minP hj.le
    primes200 1 D 0 (fun p hp ↦ ((primes200_mem_iff p).mp hp).1.two_le)
    (by rw [hD_val]; norm_num) (by simp [div_self hD_pos.ne'])
  simp only [one_mul, zero_add] at hpref_err
  set prefInt := prodEPrelimZ j minP D primes200
  have hlen : (primes200.length : ℝ) = 46 := by
    exact_mod_cast (by decide : primes200.length = 46)
  have hpref_bd : |(prefInt : ℝ) / D| ≤ 101 / 100 := by
    have hprod_bounds : 0 ≤ ((primes200.filter (minP ≤ ·)).map (fun p : ℕ ↦
        1 - (j : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))).prod ∧
        ((primes200.filter (minP ≤ ·)).map (fun p : ℕ ↦
        1 - (j : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))).prod ≤ 1 := by
      refine list_map_prod_nonneg_le_one _ _ fun p hp ↦ ?_
      rw [List.mem_filter, decide_eq_true_eq] at hp
      have hp2 := ((primes200_mem_iff p).mp hp.1).1.two_le
      have hpp1 : minP * (minP - 1) ≤ p * (p - 1) :=
        Nat.mul_le_mul hp.2 (Nat.sub_le_sub_right hp.2 1)
      have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hpos : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := mul_pos (by linarith) (by linarith)
      refine ⟨?_, sub_le_self _ (div_nonneg (Nat.cast_nonneg _) hpos.le)⟩
      rw [sub_nonneg, div_le_one hpos]
      have : ((p * (p - 1) : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
        simp [Nat.cast_sub (by omega : 1 ≤ p)]
      rw [← this]; exact_mod_cast le_trans hj.le hpp1
    have hprod_le : |((primes200.filter (minP ≤ ·)).map (fun p : ℕ ↦
        1 - (j : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))).prod| ≤ 1 := by
      rw [abs_of_nonneg hprod_bounds.1]; exact hprod_bounds.2
    have := abs_sub_abs_le_abs_sub ((prefInt : ℝ) / D)
      (((primes200.filter (minP ≤ ·)).map (fun p : ℕ ↦
        1 - (j : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))).prod)
    rw [abs_sub_comm] at this
    change |((primes200.filter (minP ≤ ·)).map (fun p : ℕ ↦
        1 - (j : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))).prod - (prefInt : ℝ) / D| ≤
      (primes200.length : ℝ) / D at hpref_err
    rw [hlen, hD_r] at hpref_err
    rw [hD_r] at this ⊢
    norm_num at hpref_err this ⊢
    linarith
  have hexp_by : |Real.exp logTailReal| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    refine tsum_nonpos fun q ↦ Real.log_nonpos (by
      have hq200 : (200 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.2
      have hq_pos' : 0 < (q : ℝ) := by linarith
      have hqq1_pos : 0 < (q : ℝ) * ((q : ℝ) - 1) := mul_pos hq_pos' (by linarith)
      have : (j : ℝ) ≤ 16 := by exact_mod_cast hj16
      rw [sub_nonneg, div_le_one hqq1_pos]; nlinarith)
      (sub_le_self _ (by
        have hq200 : (200 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.2
        have hq_pos' : 0 < (q : ℝ) := by linarith
        have hqq1_pos : 0 < (q : ℝ) * ((q : ℝ) - 1) := mul_pos hq_pos' (by linarith)
        exact div_nonneg (Nat.cast_nonneg _) hqq1_pos.le))
  have hmul_final := abs_fpMul_sub_le (by rw [hD_val]; norm_num : 0 < D)
    hpref_err hexp_num hpref_bd hexp_by
  have hpref_def : prodEPrelimAux j minP primes200 D = prefInt := rfl
  rw [hpref_def] at hmul_final
  have heq_prod : eulerLogProd minP j =
      ((primes200.filter (minP ≤ ·)).map (fun p : ℕ ↦
        1 - (j : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))).prod * Real.exp logTailReal := by
    rw [eulerLogProd, hsplit, htail_eq]
  have heq_int : eFactorFromTableZ D 16 32 28 minP j primes200 pzTable32Lit =
      fpMul D prefInt tailInt := eFactorFromTableZ_16_32_28 D minP j primes200 pzTable32Lit
  rw [heq_prod, heq_int]
  rw [hlen, hD_r] at hmul_final
  rw [hD_r]
  norm_num at hmul_final ⊢
  linarith

lemma dFactor_approx {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    |dFactor j - (dVals4Lit[j]?.getD 0 : ℝ) / scaleD| ≤ 8 * (10 ^ 34 : ℝ)⁻¹ := by
  have hD_val : scaleD = (10 : ℤ) ^ 65 := rfl
  have hD_pos : (0 : ℝ) < (scaleD : ℝ) := by rw [hD_val]; norm_num
  set D := scaleD
  have hD_r : (D : ℝ) = (10 : ℝ) ^ 65 := by exact_mod_cast hD_val
  let f : ℕ → ℝ := fun p ↦ 1 - (j : ℝ) / (p : ℝ) ^ 2
  have hg_sum : Summable (fun q : {q : Nat.Primes // 5 ≤ (q : ℕ)} ↦ (j : ℝ) / (q : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv, mul_comm] using (summable_primeZetaTail le_rfl).mul_left (j : ℝ)
  have hpos_m : ∀ q : {q : Nat.Primes // 5 ≤ (q : ℕ)}, 0 < f (q : ℕ) := fun q ↦ sub_pos.mpr (by
    have hq5 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.2
    have hj4r : (j : ℝ) ≤ 4 := by exact_mod_cast hj4
    rw [div_lt_one (by positivity)]; nlinarith)
  have hlog_m : Summable (fun q : {q : Nat.Primes // 5 ≤ (q : ℕ)} ↦ Real.log (f (q : ℕ))) := by
    simpa [f, sub_eq_add_neg] using Real.summable_log_one_add_of_summable hg_sum.neg
  have hsplit := tprod_primes_ge_eq_list_prod_mul_tprod 5 200 (by omega) hpos_m hlog_m
    primes200 primes200_nodup primes200_mem_iff
  let sub5 : {q : Nat.Primes // 200 ≤ (q : ℕ)} → {q : Nat.Primes // 5 ≤ (q : ℕ)} :=
    fun q ↦ ⟨q.1, by have := q.2; omega⟩
  have hg200 : Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦ (j : ℝ) / (q : ℝ) ^ 2) :=
    hg_sum.comp_injective (i := sub5) (fun _ _ hab ↦ Subtype.ext (by simpa [sub5] using hab))
  have htail_eq : (∏' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, f (q : ℕ)) =
      Real.exp (∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, Real.log (f (q : ℕ))) := by
    refine (rexp_tsum_log_one_sub_eq_tprod (fun q ↦ ?_) hg200).symm
    have hq200 : (200 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.2
    have hj4r : (j : ℝ) ≤ 4 := by exact_mod_cast hj4
    rw [div_lt_one (by positivity)]; nlinarith
  set logTailReal : ℝ := ∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, Real.log (f (q : ℕ))
  have hsum_log : Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦ Real.log (f (q : ℕ))) := by
    simpa [f, sub_eq_add_neg] using Real.summable_log_one_add_of_summable hg200.neg
  have hlt_bd : |logTailReal| ≤ 2 / 5 := by
    have hterm : ∀ q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
        |Real.log (f (q : ℕ))| ≤ 2 * (j : ℝ) * (q : ℝ)⁻¹ ^ 2 := fun q ↦ by
      have hq200 : (200 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.2
      set y := (j : ℝ) / (q : ℝ) ^ 2
      have hy0 : 0 ≤ y := by positivity
      have hy1 : y ≤ 1 / 2 := by
        have hq2_pos : 0 < (q : ℝ) ^ 2 := by positivity
        rw [div_le_iff₀ hq2_pos]
        have hj4r : (j : ℝ) ≤ 4 := by exact_mod_cast hj4
        nlinarith
      have habs := abs_log_one_sub_add_sum_le hy0 hy1 1
      simp only [Finset.range_one, Finset.sum_singleton, pow_one, Nat.cast_zero, zero_add,
        div_one] at habs
      have h1 := (abs_le.mp habs).2
      norm_num at h1
      have h2 : y ^ 2 ≤ (1 / 2) * y := by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right hy1 hy0
      have h1' : -Real.log (1 - y) ≤ 2 * y := by linarith
      rw [show f (q : ℕ) = 1 - y by rfl,
        abs_of_nonpos (Real.log_nonpos (by linarith) (by linarith))]
      calc -Real.log (1 - y) ≤ 2 * y := h1'
        _ = 2 * (j : ℝ) * (q : ℝ)⁻¹ ^ 2 := by simp [y, div_eq_mul_inv]; ring
    have hnorm_sum : Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦
        ‖Real.log (f (q : ℕ))‖) := by
      simp_rw [Real.norm_eq_abs]
      exact hsum_log.abs
    have hnorm_le := norm_tsum_le_tsum_norm hnorm_sum
    simp_rw [Real.norm_eq_abs] at hnorm_le
    calc |logTailReal|
        ≤ ∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, |Real.log (f (q : ℕ))| := hnorm_le
      _ ≤ ∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, 2 * (j : ℝ) * (q : ℝ)⁻¹ ^ 2 :=
          hsum_log.abs.tsum_le_tsum hterm ((summable_primeZetaTail le_rfl).mul_left _)
      _ = 2 * (j : ℝ) * primeZetaTail 200 2 := by rw [tsum_mul_left, primeZetaTail_def]
      _ ≤ 2 * 4 * (1 / ((2 - 1 : ℝ) * (200 : ℝ) ^ (2 - 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hj4) (by norm_num))
            (primeZetaTail_200_le le_rfl) (tsum_nonneg fun _ ↦ by positivity) (by positivity)
      _ ≤ 2 / 5 := by norm_num
  have hsum_poly : Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦
      ∑ r ∈ Finset.Icc (1 : ℕ) 16, (-(j : ℝ) ^ r / (r : ℝ)) * (q : ℝ)⁻¹ ^ (2 * r)) :=
    summable_sum fun r hr ↦
      (summable_primeZetaTail (by have := (Finset.mem_Icc.mp hr).1; omega)).mul_left _
  have hswap_poly : (∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
      ∑ r ∈ Finset.Icc (1 : ℕ) 16, (-(j : ℝ) ^ r / (r : ℝ)) * (q : ℝ)⁻¹ ^ (2 * r)) =
      ∑ r ∈ Finset.Icc (1 : ℕ) 16, (-(j : ℝ) ^ r / (r : ℝ)) * primeZetaTail 200 (2 * r) := by
    rw [Summable.tsum_finsetSum (fun r hr ↦
      (summable_primeZetaTail (by have := (Finset.mem_Icc.mp hr).1; omega)).mul_left _)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [tsum_mul_left, primeZetaTail_def]
  have hanalytic_err : |logTailReal -
      ∑ r ∈ Finset.Icc (1 : ℕ) 16, (-(j : ℝ) ^ r / (r : ℝ)) * primeZetaTail 200 (2 * r)| ≤
      (10 ^ 60 : ℝ)⁻¹ := by
    rw [← hswap_poly, ← hsum_log.tsum_sub hsum_poly]
    have hterm : ∀ q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
        |Real.log (f (q : ℕ)) -
          ∑ r ∈ Finset.Icc (1 : ℕ) 16, (-(j : ℝ) ^ r / (r : ℝ)) * (q : ℝ)⁻¹ ^ (2 * r)| ≤
          2 * (4 : ℝ) ^ 17 * (q : ℝ)⁻¹ ^ 34 := fun q ↦ by
      have hq211 : (211 : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast prime_ge_211_of_ge_200 q.1.2 q.2
      set y := (j : ℝ) / (q : ℝ) ^ 2
      have hy0 : 0 ≤ y := by positivity
      have hy1 : y ≤ 1 / 2 := by
        have hq2_pos : 0 < (q : ℝ) ^ 2 := by positivity
        rw [div_le_iff₀ hq2_pos]
        have : (j : ℝ) ≤ 4 := by exact_mod_cast hj4
        nlinarith
      have habs := abs_log_one_sub_add_sum_le hy0 hy1 16
      have hsum_eq : ∑ i ∈ Finset.range 16, y ^ (i + 1) / (i + 1 : ℝ) =
          -∑ r ∈ Finset.Icc (1 : ℕ) 16, (-(j : ℝ) ^ r / (r : ℝ)) * (q : ℝ)⁻¹ ^ (2 * r) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun i _ ↦ i + 1)
          (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
          (fun a _ b _ hab ↦ by omega)
          (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega),
            by have := Finset.mem_Icc.mp hr; omega⟩)
          (fun i _ ↦ by
            simp only [y, div_pow, ← pow_mul, Nat.cast_add, Nat.cast_one]
            rw [mul_comm 2 (i + 1)]; ring)
      rw [hsum_eq, show -Real.log (1 - y) -
          (-∑ r ∈ Finset.Icc (1 : ℕ) 16, (-(j : ℝ) ^ r / (r : ℝ)) * (q : ℝ)⁻¹ ^ (2 * r)) =
          (∑ r ∈ Finset.Icc (1 : ℕ) 16, (-(j : ℝ) ^ r / (r : ℝ)) * (q : ℝ)⁻¹ ^ (2 * r)) -
            Real.log (1 - y) by ring, abs_sub_comm] at habs
      have hpow : 2 * y ^ 17 ≤ 2 * (4 : ℝ) ^ 17 * (q : ℝ)⁻¹ ^ 34 := by
        have hj4_r : (j : ℝ) ≤ 4 := by exact_mod_cast hj4
        rw [show 2 * y ^ 17 = 2 * (j : ℝ) ^ 17 * (q : ℝ)⁻¹ ^ 34 by
          simp [y, div_eq_mul_inv, mul_pow, ← pow_mul]; ring]
        gcongr
      exact le_trans habs hpow
    have hnorm_sum : Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦
        ‖Real.log (f (q : ℕ)) -
          ∑ r ∈ Finset.Icc (1 : ℕ) 16, (-(j : ℝ) ^ r / (r : ℝ)) * (q : ℝ)⁻¹ ^ (2 * r)‖) := by
      simp_rw [Real.norm_eq_abs]
      exact (hsum_log.sub hsum_poly).abs
    have hnorm_le := norm_tsum_le_tsum_norm hnorm_sum
    simp_rw [Real.norm_eq_abs] at hnorm_le
    calc |∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
            (Real.log (f (q : ℕ)) -
              ∑ r ∈ Finset.Icc (1 : ℕ) 16, (-(j : ℝ) ^ r / (r : ℝ)) * (q : ℝ)⁻¹ ^ (2 * r))|
        ≤ ∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
            |Real.log (f (q : ℕ)) -
              ∑ r ∈ Finset.Icc (1 : ℕ) 16, (-(j : ℝ) ^ r / (r : ℝ)) * (q : ℝ)⁻¹ ^ (2 * r)| :=
          hnorm_le
      _ ≤ ∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, 2 * (4 : ℝ) ^ 17 * (q : ℝ)⁻¹ ^ 34 :=
          (hsum_log.sub hsum_poly).abs.tsum_le_tsum hterm
            ((summable_primeZetaTail (by omega : 2 ≤ 34)).mul_left _)
      _ = 2 * (4 : ℝ) ^ 17 * primeZetaTail 200 34 := by rw [tsum_mul_left, primeZetaTail_def]
      _ ≤ 2 * (4 : ℝ) ^ 17 * (1 / ((34 - 1 : ℝ) * (200 : ℝ) ^ (34 - 1))) :=
          mul_le_mul_of_nonneg_left (primeZetaTail_200_le (by omega)) (by positivity)
      _ ≤ (10 ^ 60 : ℝ)⁻¹ := by norm_num
  set logTailInt : ℤ := sumInt (fun r ↦
    if 1 ≤ r then fpMul D ((-((j : ℤ) ^ r) * D) / (r : ℤ))
      (pzTable32Lit[2 * r]?.getD 0) else 0) 17
  have hlt_num_err : |logTailReal - (logTailInt : ℝ) / D| ≤ 3 * (10 ^ 34 : ℝ)⁻¹ := by
    have hsum_eq : (logTailInt : ℝ) / D = ∑ r ∈ Finset.Icc (1 : ℕ) 16,
        ((fpMul D ((-((j : ℤ) ^ r) * D) / (r : ℤ))
          (pzTable32Lit[2 * r]?.getD 0) : ℤ) : ℝ) / D := by
      dsimp only [logTailInt]
      rw [sumInt_eq, Finset.sum_range_succ', ite_eq_right (by omega : ¬ 1 ≤ 0), add_zero,
        Int.cast_sum, Finset.sum_div]
      refine Finset.sum_bij (fun x _ ↦ x + 1)
        (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hx; omega⟩)
        (fun a _ b _ hab ↦ by omega)
        (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega),
          by have := Finset.mem_Icc.mp hr; omega⟩)
        (fun x _ ↦ by simp)
    have hmul_err : |∑ r ∈ Finset.Icc (1 : ℕ) 16,
          (-(j : ℝ) ^ r / (r : ℝ)) * primeZetaTail 200 (2 * r) -
        (logTailInt : ℝ) / D| ≤
        (∑ r ∈ Finset.Icc (1 : ℕ) 16,
          (4 : ℝ) ^ r) * ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹) + 16 * (3 / (D : ℝ)) := by
      rw [hsum_eq, ← Finset.sum_sub_distrib]
      have hterm : ∀ r ∈ Finset.Icc (1 : ℕ) 16,
          |(-(j : ℝ) ^ r / (r : ℝ)) * primeZetaTail 200 (2 * r) -
            ((fpMul D ((-((j : ℤ) ^ r) * D) / (r : ℤ))
              (pzTable32Lit[2 * r]?.getD 0) : ℤ) : ℝ) / D| ≤
            (4 : ℝ) ^ r * ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹) + 3 / (D : ℝ) := by
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hr16 : r ≤ 16 := (Finset.mem_Icc.mp hr).2
        have hr_pos : 0 < (r : ℤ) := Int.natCast_pos.mpr (by omega)
        set num : ℤ := -((j : ℤ) ^ r) * D
        have hc_err : |-(j : ℝ) ^ r / (r : ℝ) - ((num / (r : ℤ) : ℤ) : ℝ) / D| ≤ 1 / D := by
          have heq : -(j : ℝ) ^ r / (r : ℝ) - ((num / (r : ℤ) : ℤ) : ℝ) / D =
              ((num : ℝ) / (r : ℤ) - ((num / (r : ℤ) : ℤ) : ℝ)) / D := by
            simp only [num, Int.cast_neg, Int.cast_pow, Int.cast_natCast, Int.cast_mul]; field_simp
          rw [heq, abs_div, abs_of_pos hD_pos]
          exact div_le_div_of_nonneg_right (abs_div_sub_intCast_ediv_le num r hr_pos) hD_pos.le
        have hbx : |((num / (r : ℤ) : ℤ) : ℝ) / D| ≤ (4 : ℝ) ^ r + 1 / D := by
          have hreal : |-(j : ℝ) ^ r / (r : ℝ)| ≤ (4 : ℝ) ^ r := by
            have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            have hj_r : (j : ℝ) ≤ 4 := by exact_mod_cast hj4
            rw [abs_div, abs_neg, abs_pow, abs_of_nonneg (Nat.cast_nonneg j),
              abs_of_pos (by positivity : (0 : ℝ) < (r : ℝ))]
            refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
            calc (j : ℝ) ^ r ≤ (4 : ℝ) ^ r := by gcongr
              _ = (4 : ℝ) ^ r * 1 := (mul_one _).symm
              _ ≤ (4 : ℝ) ^ r * (r : ℝ) := mul_le_mul_of_nonneg_left hr_r (by positivity)
          have htri := abs_sub_abs_le_abs_sub
            (((num / (r : ℤ) : ℤ) : ℝ) / D) (-(j : ℝ) ^ r / (r : ℝ))
          rw [abs_sub_comm] at htri
          linarith
        have hby_r : |primeZetaTail 200 (2 * r)| ≤ 1 := by
          have hpz0 : 0 ≤ primeZetaTail 200 (2 * r) := tsum_nonneg fun _ ↦ by positivity
          have hr2 : 2 ≤ 2 * r := by omega
          have hpz' := primeZetaTail_200_le hr2
          have hn1 : (1 : ℝ) ≤ ((2 * r : ℕ) : ℝ) - 1 := by
            have : (2 : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast hr2
            linarith
          have h200 : (200 : ℝ) ≤ (200 : ℝ) ^ (2 * r - 1) := le_self_pow₀ (by norm_num) (by omega)
          have hpz1 : primeZetaTail 200 (2 * r) ≤ 1 := by
            calc primeZetaTail 200 (2 * r)
                ≤ 1 / ((((2 * r : ℕ) : ℝ) - 1) * (200 : ℝ) ^ (2 * r - 1)) := hpz'
              _ ≤ 1 / (1 * 200) := by gcongr
              _ ≤ 1 := by norm_num
          rw [abs_of_nonneg hpz0]; exact hpz1
        have hm := abs_fpMul_sub_le (by rw [hD_val]; norm_num : 0 < D)
          hc_err (pzTable32_approx (by omega) (by omega)) hbx hby_r
        have h_extra : ((4 : ℝ) ^ r + 1 / (D : ℝ)) * ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹) ≤
            (4 : ℝ) ^ r * ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹) + 1 / (D : ℝ) := by
          have h1D : (1 / (D : ℝ)) * ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹) ≤ 1 / (D : ℝ) :=
            mul_le_of_le_one_right (by positivity) (by norm_num)
          rw [add_mul]
          exact add_le_add le_rfl h1D
        have h3D : (1 : ℝ) / D * 1 + 1 / D + 1 / D = 3 / (D : ℝ) := by ring
        linarith
      calc |∑ r ∈ Finset.Icc (1 : ℕ) 16,
              ((-(j : ℝ) ^ r / (r : ℝ)) * primeZetaTail 200 (2 * r) -
                ((fpMul D ((-((j : ℤ) ^ r) * D) / (r : ℤ))
                  (pzTable32Lit[2 * r]?.getD 0) : ℤ) : ℝ) / D)|
          ≤ ∑ r ∈ Finset.Icc (1 : ℕ) 16,
              |(-(j : ℝ) ^ r / (r : ℝ)) * primeZetaTail 200 (2 * r) -
                ((fpMul D ((-((j : ℤ) ^ r) * D) / (r : ℤ))
                  (pzTable32Lit[2 * r]?.getD 0) : ℤ) : ℝ) / D| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Icc (1 : ℕ) 16,
              ((4 : ℝ) ^ r * ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹) + 3 / (D : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (∑ r ∈ Finset.Icc (1 : ℕ) 16,
              (4 : ℝ) ^ r) * ((7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹) + 16 * (3 / (D : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Nat.card_Icc]; norm_num
    have h4sum : ∑ r ∈ Finset.Icc (1 : ℕ) 16, (4 : ℝ) ^ r ≤ 4 ^ 17 := by
      have hsub : Finset.Icc (1 : ℕ) 16 ⊆ Finset.range 17 := fun r hr ↦
        Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega)
      calc ∑ r ∈ Finset.Icc (1 : ℕ) 16, (4 : ℝ) ^ r
          ≤ ∑ r ∈ Finset.range 17, (4 : ℝ) ^ r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ ≤ 4 ^ 17 := by norm_num
    have htri := abs_add_le
      (logTailReal - ∑ r ∈ Finset.Icc (1 : ℕ) 16,
        (-(j : ℝ) ^ r / (r : ℝ)) * primeZetaTail 200 (2 * r))
      ((∑ r ∈ Finset.Icc (1 : ℕ) 16, (-(j : ℝ) ^ r / (r : ℝ)) * primeZetaTail 200 (2 * r)) -
        (logTailInt : ℝ) / D)
    rw [hD_r] at hmul_err htri ⊢
    norm_num at hanalytic_err hmul_err h4sum htri ⊢
    linarith
  have hlt_nonpos : logTailReal ≤ 0 := by
    refine tsum_nonpos fun q ↦ Real.log_nonpos ?_ (sub_le_self _ (by positivity))
    have hq200 : (200 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.2
    have : (j : ℝ) ≤ 4 := by exact_mod_cast hj4
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  have hy_top : (logTailInt : ℝ) / scaleD ≤ 1 / 20 := by
    have := (abs_le.mp hlt_num_err).1
    change -(3 * (10 ^ 34 : ℝ)⁻¹) ≤ logTailReal - (logTailInt : ℝ) / scaleD at this
    linarith
  have hexp_err := abs_rexp_sub_fpPoly_exp_le (by positivity) hlt_bd hlt_num_err hy_top
    (by norm_num)
  set tailInt := fpPoly D (expCoeffZ D) logTailInt 28
  have hexp_num : |Real.exp logTailReal - (tailInt : ℝ) / D| ≤ 7 * (10 ^ 34 : ℝ)⁻¹ := by
    change |Real.exp logTailReal -
      (fpPoly scaleD (expCoeffZ scaleD) logTailInt 28 : ℝ) / scaleD| ≤ _ at hexp_err ⊢
    rw [hD_r] at hexp_err ⊢
    norm_num at hexp_err ⊢
    linarith
  obtain ⟨_, hpref_err⟩ := prodDPrelimAux_bound (by rw [hD_val]; norm_num : 0 < D) j hj4
    primes200 1 D 0 (fun p hp ↦ ((primes200_mem_iff p).mp hp).1.two_le)
    (by rw [hD_val]; norm_num) (by simp [div_self hD_pos.ne'])
  simp only [one_mul, zero_add] at hpref_err
  set prefInt := prodDPrelimZ j 5 D primes200
  have hlen : (primes200.length : ℝ) = 46 := by
    exact_mod_cast (by decide : primes200.length = 46)
  have hpref_bd : |(prefInt : ℝ) / D| ≤ 101 / 100 := by
    have hprod_bounds : 0 ≤ ((primes200.filter (5 ≤ ·)).map
        (fun p : ℕ ↦ 1 - (j : ℝ) / (p : ℝ) ^ 2)).prod ∧
        ((primes200.filter (5 ≤ ·)).map
          (fun p : ℕ ↦ 1 - (j : ℝ) / (p : ℝ) ^ 2)).prod ≤ 1 := by
      refine list_map_prod_nonneg_le_one _ _ fun p hp ↦ ?_
      rw [List.mem_filter, decide_eq_true_eq] at hp
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have hj_r : (j : ℝ) ≤ 4 := by exact_mod_cast hj4
      refine ⟨?_, sub_le_self _ (by positivity)⟩
      rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
    have := abs_sub_abs_le_abs_sub ((prefInt : ℝ) / D)
      (((primes200.filter (5 ≤ ·)).map (fun p : ℕ ↦ 1 - (j : ℝ) / (p : ℝ) ^ 2)).prod)
    rw [abs_sub_comm, abs_of_nonneg hprod_bounds.1] at this
    change |((primes200.filter (5 ≤ ·)).map
        (fun p : ℕ ↦ 1 - (j : ℝ) / (p : ℝ) ^ 2)).prod - (prefInt : ℝ) / D| ≤
      (primes200.length : ℝ) / D at hpref_err
    rw [hlen, hD_r] at hpref_err
    rw [hD_r] at this ⊢
    norm_num at hpref_err this ⊢; linarith
  have hexp_by : |Real.exp logTailReal| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    refine tsum_nonpos fun q ↦ Real.log_nonpos (by
      have hq200 : (200 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.2
      have : (j : ℝ) ≤ 4 := by exact_mod_cast hj4
      rw [sub_nonneg, div_le_one (by positivity)]; nlinarith) (sub_le_self _ (by positivity))
  have hmul_final := abs_fpMul_sub_le (by rw [hD_val]; norm_num : 0 < D)
    hpref_err hexp_num hpref_bd hexp_by
  have hpref_def : prodDPrelimAux j 5 primes200 D = prefInt := rfl
  rw [hpref_def] at hmul_final
  have hd_entry : dVals4Lit[j]?.getD 0 = fpMul D prefInt tailInt := by
    rw [dVals4_getElem? j hj4, computeDEntry, ite_eq_right (by omega : j ≠ 0),
      dFactorFromTableZ_32_28]
  have heq_prod : dFactor j =
      ((primes200.filter (5 ≤ ·)).map (fun p : ℕ ↦ 1 - (j : ℝ) / (p : ℝ) ^ 2)).prod *
        Real.exp logTailReal := by
    rw [dFactor_def, hsplit, htail_eq]
  rw [heq_prod, hd_entry]
  rw [hlen, hD_r] at hmul_final
  rw [hD_r]
  norm_num at hmul_final ⊢
  linarith

lemma eFactor_approx {j : ℕ} (hj : j ≤ 16) :
    |eFactor j - (eVals16Lit[j]?.getD 0 : ℝ) / scaleD| ≤ 8 * (10 ^ 34 : ℝ)⁻¹ := by
  have hD_pos : (0 : ℝ) < (scaleD : ℝ) := by rw [show scaleD = (10 : ℤ) ^ 65 from rfl]; norm_num
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [eVals16_getElem? 0 hj, computeEEntry, ite_eq_left rfl, div_self hD_pos.ne']
    simp
  · have h := eulerLogProd_approx (by omega : 2 ≤ 5) (by omega : 5 ≤ 200)
      (Nat.pos_of_ne_zero hj0) (by omega : j < 5 * (5 - 1)) hj
    have he_eq : eulerLogProd 5 j = eFactor j := rfl
    have he_entry : eVals16Lit[j]?.getD 0 =
        eFactorFromTableZ scaleD 16 32 28 5 j primes200 pzTable32Lit := by
      rw [eVals16_getElem? j hj, computeEEntry, ite_eq_right hj0]
    rw [he_entry]
    rwa [he_eq] at h

lemma artinConstant_approx :
    |artinConstant - (artinValLit : ℝ) / scaleD| ≤ 8 * (10 ^ 34 : ℝ)⁻¹ := by
  have h := eulerLogProd_approx le_rfl (by omega : 2 ≤ 200) le_rfl (by omega : 1 < 2 * (2 - 1))
    (by omega)
  have ha_eq : eulerLogProd 2 1 = artinConstant := by
    let e : {q : Nat.Primes // 2 ≤ (q : ℕ)} ≃ Nat.Primes :=
      { toFun := fun q ↦ q.1
        invFun := fun q ↦ ⟨q, q.2.two_le⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [eulerLogProd, artinConstant_def]
    simpa [e] using
      Equiv.tprod_eq e (fun q : Nat.Primes ↦ 1 - (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)))
  rw [ha_eq, artinVal_eq] at h
  exact h

lemma rhoFactor_approx {r : ℕ} (hr : r ≤ 16) :
    |rhoFactor r - (rhoZ r : ℝ) / scaleD| ≤ (2 : ℝ) ^ r * (8 * (10 ^ 34 : ℝ)⁻¹) := by
  rw [rhoFactor_def, rhoZ, sumInt_eq, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.range (r + 1),
          ((-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * eFactor j -
            ((-1 : ℤ) ^ j * (chooseFast r j : ℤ) * (eVals16Lit[j]?.getD 0) : ℤ) / (scaleD : ℝ))|
      ≤ ∑ j ∈ Finset.range (r + 1),
          |(-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * eFactor j -
            ((-1 : ℤ) ^ j * (chooseFast r j : ℤ) * (eVals16Lit[j]?.getD 0) : ℤ) / (scaleD : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * (8 * (10 ^ 34 : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjr : j ≤ 16 := by have := Finset.mem_range.mp hj; omega
        have heq : (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * eFactor j -
            ((-1 : ℤ) ^ j * (chooseFast r j : ℤ) * (eVals16Lit[j]?.getD 0) : ℤ) / (scaleD : ℝ) =
            (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) *
              (eFactor j - (eVals16Lit[j]?.getD 0 : ℝ) / scaleD) := by
          simp only [chooseFast_eq, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
            Int.cast_natCast]
          ring
        rw [heq, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (eFactor_approx hjr) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ r * (8 * (10 ^ 34 : ℝ)⁻¹) := by
        rw [← Finset.sum_mul]
        have hsum : (∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ)) = (2 : ℝ) ^ r := by
          exact_mod_cast Nat.sum_range_choose r
        rw [hsum]

lemma rhoZ4_approx :
    |rhoZ4 - (rhoZ4Int : ℝ) / scaleD| ≤ 128 * (10 ^ 34 : ℝ)⁻¹ := by
  have hd_all : ∀ j ≤ 4,
      |dFactor j - (dVals4Lit[j]?.getD 0 : ℝ) / scaleD| ≤ 8 * (10 ^ 34 : ℝ)⁻¹ := by
    intro j hj4
    rcases eq_or_ne j 0 with rfl | hj0
    · have hD_pos : (0 : ℝ) < (scaleD : ℝ) := by
        rw [show scaleD = (10 : ℤ) ^ 65 from rfl]; norm_num
      rw [dVals4_getElem? 0 hj4, computeDEntry, ite_eq_left rfl, div_self hD_pos.ne']
      simp
    · exact dFactor_approx (Nat.pos_of_ne_zero hj0) hj4
  rw [rhoZ4_def, rhoZ4Int, sumInt_eq, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.range 5,
          ((-1 : ℝ) ^ j * (Nat.choose 4 j : ℝ) * dFactor j -
            ((-1 : ℤ) ^ j * (chooseFast 4 j : ℤ) * (dVals4Lit[j]?.getD 0) : ℤ) / (scaleD : ℝ))|
      ≤ ∑ j ∈ Finset.range 5,
          |(-1 : ℝ) ^ j * (Nat.choose 4 j : ℝ) * dFactor j -
            ((-1 : ℤ) ^ j * (chooseFast 4 j : ℤ) * (dVals4Lit[j]?.getD 0) : ℤ) / (scaleD : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 5, (Nat.choose 4 j : ℝ) * (8 * (10 ^ 34 : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj4 : j ≤ 4 := by have := Finset.mem_range.mp hj; omega
        have heq : (-1 : ℝ) ^ j * (Nat.choose 4 j : ℝ) * dFactor j -
            ((-1 : ℤ) ^ j * (chooseFast 4 j : ℤ) * (dVals4Lit[j]?.getD 0) : ℤ) / (scaleD : ℝ) =
            (-1 : ℝ) ^ j * (Nat.choose 4 j : ℝ) *
              (dFactor j - (dVals4Lit[j]?.getD 0 : ℝ) / scaleD) := by
          simp only [chooseFast_eq, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
            Int.cast_natCast]
          ring
        rw [heq, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (hd_all j hj4) (Nat.cast_nonneg _)
    _ = 128 * (10 ^ 34 : ℝ)⁻¹ := by
        rw [← Finset.sum_mul]
        have hsum : (∑ j ∈ Finset.range 5, (Nat.choose 4 j : ℝ)) = 16 := by
          exact_mod_cast (by decide : (∑ j ∈ Finset.range 5, Nat.choose 4 j) = 16)
        rw [hsum]; ring

end

end Papers.arxiv_2610_07214
