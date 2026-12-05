module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20135.Defs

import Mathlib.Data.Nat.ModEq
import Papers.arxiv_2610_20135.COmegaCongruences
import Papers.arxiv_2610_20135.SquareClassSets
import Papers.arxiv_2610_20135.StronglyUnimodalCongruences

/-!
# Complete Modulo-$4$ Classification for `ou*(n)` and Bringmann--Lovejoy's Problem

Formalization of the main congruence classification (`\label{thm2}`), arithmetic-progression
corollaries (`\label{cor1}`, `\label{C:GD2}`, `\label{C:GD1}`), and Bringmann--Lovejoy's
modulo-$4$ congruence theorem (`\label{thm:BL62}`) from Section 1 and Section 3 of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`):

* `thm2`: complete classification of $\mathrm{ou}^*(n)$ modulo $2$ and $4$ for odd $n \ge 1$ in
  terms of $3n - 1 \in S_1$ and $3n - 1 \in S_2$.
* `cor1`: criterion $\mathrm{ou}^*(An + B) \equiv 0 \pmod 4 \Leftrightarrow 3(An + B) - 1 \notin
  S_1 \cup S_2$ for even $A$ and odd $B$.
* `cor_GD2`: sharp criterion for $\mathrm{ou}^*(2M^2\ell^2 n + R_{M,\ell,j}) \equiv 0 \pmod 4$ for
  all $n \ge 0$ versus $\equiv 2 \pmod 4$ for infinitely many $n \ge 0$.
* `cor_GD1`: specialization $M = 1$ of `cor_GD2`, resolving Bringmann and Lovejoy's open problem
  (`\label{prob:BL}`).
* `thm_BL62`: Bringmann--Lovejoy's theorem on congruences modulo $4P^2 p_{k+1}^2$.

## Main declarations

* `thm2`: modulo-$2$ and modulo-$4$ classification for `ouStar n` (`n` odd).
* `cor1`: arithmetic-progression criterion `4 ∣ ouStar (A * n + B)`.
* `cor_GD2`: sharp classification for `ouStar (2 * M ^ 2 * l ^ 2 * n + RParam M l j)`.
* `cor_GD1`: case `M = 1` resolving Bringmann--Lovejoy's problem.
* `thm_BL62`: Bringmann--Lovejoy's modulo-$4$ theorem.

## Source correspondence

Section 1 (`\label{thm:BL62}`, `\label{thm2}`, `\label{cor1}`, `\label{C:GD2}`, `\label{C:GD1}`)
and Section 3 of `UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).
-/

public section

namespace Papers.arxiv_2610_20135

open scoped NumberTheorySymbols

/-! ### Main Classification Theorem and Arithmetic Progression Corollaries -/

section MainClassification

private lemma isSquare_two_mul_iff_mem_S1Set {N : ℕ} (hN : 1 ≤ N) :
    IsSquare (2 * N) ↔ N ∈ S1Set := by
  constructor
  · rintro ⟨r, hr⟩
    have h2r : 2 ∣ r :=
      Nat.Prime.dvd_of_dvd_pow Nat.prime_two (by rw [← sq] at hr; exact ⟨N, hr.symm⟩)
    obtain ⟨m, rfl⟩ := h2r
    refine ⟨m, ?_, by linarith⟩
    by_contra hm0
    have : m = 0 := by omega
    subst this; omega
  · rintro ⟨m, _, rfl⟩
    exact ⟨2 * m, by ring⟩

private lemma modEq_two_zmod4_iff_neg_modEq_two (x : ℤ) :
    x ≡ 2 [ZMOD 4] ↔ -x ≡ 2 [ZMOD 4] := by
  simp only [Int.modEq_iff_dvd]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨1 - k, by linarith⟩

private lemma four_dvd_nat_iff_not_odd_and_not_modEq_two (x : ℕ) :
    4 ∣ x ↔ ¬ Odd x ∧ ¬ ((x : ℤ) ≡ 2 [ZMOD 4]) := by
  rw [Nat.odd_iff]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨by omega, fun h ↦ ?_⟩
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h
    omega
  · rintro ⟨hnot_odd, hnot_two⟩
    have hx4 : x % 4 < 4 := Nat.mod_lt x (by decide)
    interval_cases hmod : x % 4
    · exact ⟨x / 4, by omega⟩
    · omega
    · exfalso; apply hnot_two
      exact Int.modEq_iff_dvd.mpr ⟨-(x / 4 : ℕ), by omega⟩
    · omega

/-- **Theorem 2** (`\label{thm2}`, lines 271–278): complete modulo-$2$ and modulo-$4$
classification for `ou*(n)` when `n ≥ 1` is odd. -/
theorem thm2 {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    (Odd (ouStar n) ↔ 3 * n - 1 ∈ S1Set) ∧
    ((ouStar n : ℤ) ≡ 2 [ZMOD 4] ↔ 3 * n - 1 ∈ S2Set) ∧
    (4 ∣ ouStar n ↔ 3 * n - 1 ∉ S1Set ∪ S2Set) := by
  have h1 : Odd (ouStar n) ↔ 3 * n - 1 ∈ S1Set := by
    rw [thm_BLparity hn, show 6 * n - 2 = 2 * (3 * n - 1) by omega,
      isSquare_two_mul_iff_mem_S1Set (by omega)]
  have h2 : (ouStar n : ℤ) ≡ 2 [ZMOD 4] ↔ 3 * n - 1 ∈ S2Set := by
    rw [← assistlem1 hn]
    rcases assistlem2 hn hodd with hpos | hneg
    · exact ⟨fun h ↦ hpos.symm.trans h, fun h ↦ hpos.trans h⟩
    · rw [modEq_two_zmod4_iff_neg_modEq_two (cOmega n)]
      exact ⟨fun h ↦ hneg.symm.trans h, fun h ↦ hneg.trans h⟩
  refine ⟨h1, h2, ?_⟩
  rw [four_dvd_nat_iff_not_odd_and_not_modEq_two, h1, h2, Set.mem_union, not_or]

/-- **Corollary 1** (`\label{cor1}`, lines 281–286): for `A` even and `B` odd,
`ou*(An + B) ≡ 0 (mod 4)` if and only if `3(An + B) - 1 ∉ S_1 ∪ S_2`. -/
theorem cor1 {A B : ℕ} (hA : Even A) (hB : Odd B) (n : ℕ) :
    4 ∣ ouStar (A * n + B) ↔ 3 * (A * n + B) - 1 ∉ S1Set ∪ S2Set := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  have hn : 1 ≤ (a + a) * n + (2 * b + 1) := by omega
  have hodd : Odd ((a + a) * n + (2 * b + 1)) := ⟨a * n + b, by ring⟩
  exact (thm2 hn hodd).2.2

end MainClassification

/-! ### Sharpness Corollaries (`\label{C:GD2}`, `\label{C:GD1}`) and Bringmann--Lovejoy's Theorem -/

section BringmannLovejoyAndCorollaries

private lemma three_dvd_two_mul_sq_add_one {x : ℕ} (hx : ¬ 3 ∣ x) :
    3 ∣ 2 * x ^ 2 + 1 := by
  have hx3 : x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hsq : (x * x) % 3 = 1 := by
    rw [Nat.mul_mod]
    rcases hx3 with h | h <;> simp [h]
  rw [sq]
  omega

private lemma odd_two_mul_sq_add_one_div_three {x : ℕ} (hx : ¬ 3 ∣ x) :
    Odd ((2 * x ^ 2 + 1) / 3) := by
  obtain ⟨q, hq⟩ := three_dvd_two_mul_sq_add_one hx
  have hdiv : (2 * x ^ 2 + 1) / 3 = q := by omega
  rw [hdiv, Nat.odd_iff]
  omega

private lemma three_dvd_eight_mul_sq_add_one {x : ℕ} (hx : ¬ 3 ∣ x) :
    3 ∣ 8 * x ^ 2 + 1 := by
  have hx3 : x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hsq : (x * x) % 3 = 1 := by
    rw [Nat.mul_mod]
    rcases hx3 with h | h <;> simp [h]
  rw [Nat.dvd_iff_mod_eq_zero, sq, Nat.add_mod, Nat.mul_mod 8, hsq]

private lemma odd_eight_mul_sq_add_one_div_three {x : ℕ} (hx : ¬ 3 ∣ x) :
    Odd ((8 * x ^ 2 + 1) / 3) := by
  obtain ⟨q, hq⟩ := three_dvd_eight_mul_sq_add_one hx
  have hdiv : (8 * x ^ 2 + 1) / 3 = q := by omega
  rw [hdiv, Nat.odd_iff]
  omega

private lemma coprime_six_of_prime_ge_five {l : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l) :
    Nat.Coprime l 6 := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨q, hq_pr, hqd⟩ := Nat.exists_prime_and_dvd hne1
  have hql := dvd_trans hqd (Nat.gcd_dvd_left l 6)
  have hq6 := dvd_trans hqd (Nat.gcd_dvd_right l 6)
  have hq_le : q ≤ 6 := Nat.le_of_dvd (by decide) hq6
  have hql_eq : q = l := (Nat.prime_dvd_prime_iff_eq hq_pr hl).mp hql
  have hq_ne5 : q ≠ 5 := fun h ↦ by subst h; exact absurd hq6 (by decide)
  have hq_ne6 : q ≠ 6 := fun h ↦ by subst h; exact absurd hq_pr (by decide)
  omega

private lemma prime_ge_five_mod24_cases {l : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l) :
    l % 24 = 1 ∨ l % 24 = 5 ∨ l % 24 = 7 ∨ l % 24 = 11 ∨
    l % 24 = 13 ∨ l % 24 = 17 ∨ l % 24 = 19 ∨ l % 24 = 23 := by
  have hcop := coprime_six_of_prime_ge_five hl hl5
  have hl2 : l % 2 ≠ 0 := fun h ↦ by
    have : 2 ∣ Nat.gcd l 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)
    rw [hcop.gcd_eq_one] at this; omega
  have hl3 : l % 3 ≠ 0 := fun h ↦ by
    have : 3 ∣ Nat.gcd l 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)
    rw [hcop.gcd_eq_one] at this; omega
  omega

private lemma not_mem_S1Set_of_odd_factorization {N l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2)
    (hodd : Odd (N.factorization l)) : N ∉ S1Set := by
  rintro ⟨m, hm_pos, rfl⟩
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) (pow_ne_zero 2 (by omega)),
    Finsupp.coe_add, Pi.add_apply,
    Nat.factorization_eq_zero_of_not_dvd
      (fun h ↦ hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h)),
    zero_add, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hodd
  obtain ⟨t, ht⟩ := hodd
  omega

private lemma jacobiSym_three_prime_eq_one_iff {l : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l) :
    J(3 | l) = 1 ↔ l % 12 = 1 ∨ l % 12 = 11 := by
  have hl_odd : Odd l := hl.odd_of_ne_two (by omega)
  have h3_odd : Odd 3 := by decide
  have hqr := jacobiSym.quadratic_reciprocity h3_odd hl_odd
  have h3_mod : (3 : ℕ) / 2 = 1 := by decide
  rw [h3_mod, one_mul, Nat.cast_ofNat] at hqr
  have hcop := coprime_six_of_prime_ge_five hl hl5
  have hl_nd3 : l % 3 ≠ 0 := fun h ↦ by
    have : 3 ∣ Nat.gcd l 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)
    rw [hcop.gcd_eq_one] at this; omega
  have hJ3 : J(l | 3) = if l % 3 = 1 then 1 else -1 := by
    rw [jacobiSym.mod_left]
    have hl3 : l % 3 = 1 ∨ l % 3 = 2 := by omega
    rcases hl3 with h1 | h2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
      have hmod : ((l : ℤ) % (3 : ℕ)) = 1 := by omega
      rw [hmod, jacobiSym.one_left]
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      have hmod : ((l : ℤ) % (3 : ℕ)) = 2 := by omega
      rw [hmod, jacobiSym.at_two (by decide : Odd 3)]; decide
  have hl12 : l % 12 < 12 := Nat.mod_lt l (by decide)
  have hl_odd_mod : l % 2 = 1 := Nat.odd_iff.mp hl_odd
  interval_cases hmod : l % 12
  · omega
  · have hev : Even (l / 2) := ⟨l / 4, by omega⟩
    have h3 : l % 3 = 1 := by omega
    rw [hev.neg_one_pow, one_mul, hJ3, ite_eq_left_iff.mpr (fun h ↦ absurd h3 h)] at hqr
    rw [hqr]; decide
  · omega
  · omega
  · omega
  · have hev : Even (l / 2) := ⟨l / 4, by omega⟩
    have h3 : l % 3 = 2 := by omega
    rw [hev.neg_one_pow, one_mul, hJ3, ite_eq_right_iff.mpr (fun h ↦ by omega)] at hqr
    rw [hqr]; decide
  · omega
  · have h3 : l % 3 = 1 := by omega
    have hneg : (-1 : ℤ) ^ (l / 2) = -1 := Odd.neg_one_pow ⟨l / 4, by omega⟩
    rw [hneg, hJ3, ite_eq_left_iff.mpr (fun h ↦ absurd h3 h)] at hqr
    rw [hqr]; decide
  · omega
  · omega
  · omega
  · have h3 : l % 3 = 2 := by omega
    have hneg : (-1 : ℤ) ^ (l / 2) = -1 := Odd.neg_one_pow ⟨l / 4, by omega⟩
    rw [hneg, hJ3, ite_eq_right_iff.mpr (fun h ↦ by omega)] at hqr
    rw [hqr]; decide

private lemma jacobiSym_six_prime_eq_one_of_mod24 {l : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l)
    (hmod : l % 24 = 5 ∨ l % 24 = 23) : J(6 | l) = 1 := by
  have hne0 : NeZero l := ⟨hl.ne_zero⟩
  have hl_odd : Odd l := hl.odd_of_ne_two (by omega)
  have hmul : J(6 | l) = J(2 | l) * J(3 | l) := by
    rw [show (6 : ℤ) = 2 * 3 by decide, jacobiSym.mul_left]
  rw [hmul, jacobiSym.at_two hl_odd]
  rcases hmod with h5 | h23
  · have h2 : ZMod.χ₈ l = -1 := by
      rw [ZMod.χ₈_nat_eq_if_mod_eight]
      simp [show l % 2 = 1 by omega, show l % 8 = 5 by omega]
    have h3 : J(3 | l) = -1 := by
      have hne : J(3 | l) ≠ 1 := by
        rw [Ne, jacobiSym_three_prime_eq_one_iff hl hl5]; omega
      have h0 : J(3 | l) ≠ 0 := by
        rw [Ne, jacobiSym.eq_zero_iff_not_coprime]
        have hcop := coprime_six_of_prime_ge_five hl hl5
        have hcop3 : ((3 : ℤ).natAbs).Coprime l :=
          Nat.Coprime.coprime_dvd_left (by decide : 3 ∣ 6) hcop.symm
        exact not_not.mpr hcop3
      rcases jacobiSym.trichotomy 3 l with h0' | h1 | hm1
      · exact absurd h0' h0
      · exact absurd h1 hne
      · exact hm1
    rw [h2, h3]; ring
  · have h2 : ZMod.χ₈ l = 1 := by
      rw [ZMod.χ₈_nat_eq_if_mod_eight]
      simp [show l % 2 = 1 by omega, show l % 8 = 7 by omega]
    have h3 : J(3 | l) = 1 := (jacobiSym_three_prime_eq_one_iff hl hl5).mpr (Or.inr (by omega))
    rw [h2, h3]; ring

private lemma exists_sq_modEq_of_jacobiSym_eq_one {a l : ℕ} (hl : l.Prime)
    (_hla : ¬ l ∣ a) (hJ : J(a | l) = 1) : ∃ s₀ : ℕ, s₀ ^ 2 ≡ a [MOD l] := by
  have hfact : Fact l.Prime := ⟨hl⟩
  have hsq : IsSquare ((a : ℤ) : ZMod l) := by
    by_contra hnsq
    rw [← ZMod.nonsquare_iff_jacobiSym_eq_neg_one] at hnsq
    omega
  obtain ⟨r, hr⟩ := hsq
  refine ⟨r.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hr]
  simp

private lemma jacobiSym_eq_one_of_sq_modEq {a s l : ℕ} (hl : l.Prime) (_hl_odd : Odd l)
    (hla : ¬ l ∣ a) (hmod : s ^ 2 ≡ a [MOD l]) : J(a | l) = 1 := by
  have hne0 : NeZero l := ⟨hl.ne_zero⟩
  have hfact : Fact l.Prime := ⟨hl⟩
  have hsq : IsSquare ((a : ℤ) : ZMod l) := by
    refine ⟨(s : ZMod l), ?_⟩
    rw [← sq]
    have hc := (ZMod.natCast_eq_natCast_iff (s ^ 2) a l).mpr hmod
    simpa using hc.symm
  have hne_neg : J(a | l) ≠ -1 := by
    rw [Ne, ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    exact not_not.mpr hsq
  have hne_zero : J(a | l) ≠ 0 := by
    rw [Ne, jacobiSym.eq_zero_iff_not_coprime]
    have hcop : ((a : ℤ).natAbs).Coprime l := (hl.coprime_iff_not_dvd.mpr hla).symm
    exact not_not.mpr hcop
  rcases jacobiSym.trichotomy a l with h0 | h1 | hm1
  · exact absurd h0 hne_zero
  · exact h1
  · exact absurd hm1 hne_neg

private lemma sq_dvd_imp_dvd {a b : ℕ} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  exact Nat.pow_dvd_pow_iff two_ne_zero |>.mp h

private lemma cor_GD2_N_props {M l j : ℕ} (hM : 1 ≤ M) (hM6 : Nat.Coprime M 6)
    (hl : l.Prime) (hl5 : 5 ≤ l) (hj : 1 ≤ j) (hlj : ¬ l ∣ j) (n : ℕ) :
    let v := M.factorization l
    let B := ordCompl[l] M
    let N := 2 * M ^ 2 * l ^ 2 * n + RParam M l j
    let K := 3 * l * n + 3 * j + l
    1 ≤ N ∧ Odd N ∧ 3 * N - 1 = 2 * l ^ (2 * v + 1) * B ^ 2 * K ∧ ¬ l ∣ B * K := by
  have hM0 : M ≠ 0 := by omega
  have hl_cop6 : Nat.Coprime l 6 := coprime_six_of_prime_ge_five hl hl5
  have hMl_cop6 : Nat.Coprime (M * l) 6 := hM6.mul_left hl_cop6
  have hMl_nd3 : ¬ 3 ∣ M * l := fun h3 ↦ by
    have : 3 ∣ Nat.gcd (M * l) 6 := Nat.dvd_gcd h3 (by decide)
    rw [hMl_cop6.gcd_eq_one] at this; omega
  have hdiv3 : 3 ∣ 2 * M ^ 2 * l ^ 2 + 1 := by
    simpa [mul_pow, mul_assoc] using three_dvd_two_mul_sq_add_one hMl_nd3
  have hodd_q : Odd ((2 * M ^ 2 * l ^ 2 + 1) / 3) := by
    simpa [mul_pow, mul_assoc] using odd_two_mul_sq_add_one_div_three hMl_nd3
  set v : ℕ := M.factorization l
  set B : ℕ := ordCompl[l] M
  have hM_decomp : M = l ^ v * B := (Nat.ordProj_mul_ordCompl_eq_self M l).symm
  have hlB : ¬ l ∣ B := Nat.not_dvd_ordCompl hl hM0
  have hl3j : ¬ l ∣ 3 * j := fun h ↦ by
    rcases hl.dvd_mul.mp h with h3 | hj'
    · have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp h3; omega
    · exact hlj hj'
  dsimp only
  rw [RParam_def]
  obtain ⟨q, hq⟩ := hdiv3
  have hq_eq : (2 * M ^ 2 * l ^ 2 + 1) / 3 = q := by omega
  rw [hq_eq]
  have hN1 : 1 ≤ 2 * M ^ 2 * l ^ 2 * n + (2 * M ^ 2 * l * j + q) := by
    have : 1 ≤ q := by omega
    omega
  have hN_odd : Odd (2 * M ^ 2 * l ^ 2 * n + (2 * M ^ 2 * l * j + q)) := by
    rw [hq_eq] at hodd_q
    obtain ⟨r, hr⟩ := hodd_q
    exact ⟨M ^ 2 * l ^ 2 * n + M ^ 2 * l * j + r, by rw [hr]; ring⟩
  have h3N : 3 * (2 * M ^ 2 * l ^ 2 * n + (2 * M ^ 2 * l * j + q)) - 1 =
      2 * l ^ (2 * v + 1) * B ^ 2 * (3 * l * n + 3 * j + l) := by
    have hq1 : 1 ≤ 3 * q := by omega
    calc 3 * (2 * M ^ 2 * l ^ 2 * n + (2 * M ^ 2 * l * j + q)) - 1
        = 6 * M ^ 2 * l ^ 2 * n + 6 * M ^ 2 * l * j + (3 * q - 1) := by
            rw [mul_add, mul_add, ← add_assoc, Nat.add_sub_assoc hq1]; ring
      _ = 6 * M ^ 2 * l ^ 2 * n + 6 * M ^ 2 * l * j + 2 * M ^ 2 * l ^ 2 := by omega
      _ = 2 * M ^ 2 * l * (3 * l * n + 3 * j + l) := by ring
      _ = 2 * (l ^ v * B) ^ 2 * l * (3 * l * n + 3 * j + l) := by rw [← hM_decomp]
      _ = 2 * (l ^ (2 * v) * l) * B ^ 2 * (3 * l * n + 3 * j + l) := by
            rw [mul_pow, ← pow_mul, mul_comm v 2]; ring
      _ = 2 * l ^ (2 * v + 1) * B ^ 2 * (3 * l * n + 3 * j + l) := by
            rw [pow_succ l (2 * v)]
  have hlK : ¬ l ∣ 3 * l * n + 3 * j + l := fun h ↦ by
    have hsub : l ∣ (3 * l * n + 3 * j + l) - l * (3 * n + 1) :=
      Nat.dvd_sub h ⟨3 * n + 1, by ring⟩
    have heq : (3 * l * n + 3 * j + l) - l * (3 * n + 1) = 3 * j := by
      have : l * (3 * n + 1) = 3 * l * n + l := by ring
      omega
    rw [heq] at hsub
    exact hl3j hsub
  have hlBK : ¬ l ∣ B * (3 * l * n + 3 * j + l) := fun h ↦
    (hl.dvd_mul.mp h).elim hlB hlK
  exact ⟨hN1, hN_odd, h3N, hlBK⟩

private lemma cor_GD2_forward {M l j : ℕ} (hM : 1 ≤ M) (hM6 : Nat.Coprime M 6)
    (hl : l.Prime) (hl5 : 5 ≤ l) (hj : 1 ≤ j) (hlj : ¬ l ∣ j)
    (hcond : Odd (M.factorization l) ∨
      (l % 24 = 1 ∨ l % 24 = 11 ∨ l % 24 = 17 ∨ l % 24 = 19) ∨
      ((l % 24 = 5 ∨ l % 24 = 23) ∧ J(j | l) = -1) ∨
      ((l % 24 = 7 ∨ l % 24 = 13) ∧ J(3 * j | l) = -1))
    (n : ℕ) :
    4 ∣ ouStar (2 * M ^ 2 * l ^ 2 * n + RParam M l j) := by
  have hM0 : M ≠ 0 := by omega
  have hl0 : l ≠ 0 := hl.ne_zero
  have hl2 : l ≠ 2 := by omega
  have hl_odd : Odd l := hl.odd_of_ne_two hl2
  have hl_cop6 : Nat.Coprime l 6 := coprime_six_of_prime_ge_five hl hl5
  set v : ℕ := M.factorization l
  set B : ℕ := ordCompl[l] M
  have hM_decomp : M = l ^ v * B := (Nat.ordProj_mul_ordCompl_eq_self M l).symm
  have hB_pos : 1 ≤ B := Nat.ordCompl_pos l hM0
  have hB_odd : Odd B := by
    have hBM : B ∣ M := ⟨l ^ v, by linarith⟩
    have hB6 : Nat.Coprime B 6 := hM6.coprime_dvd_left hBM
    rw [Nat.odd_iff]
    by_contra h2
    have : 2 ∣ Nat.gcd B 6 := Nat.dvd_gcd (by omega) (by decide)
    rw [hB6.gcd_eq_one] at this; omega
  have hl3j : ¬ l ∣ 3 * j := fun h ↦ by
    rcases hl.dvd_mul.mp h with h3 | hj'
    · have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp h3; omega
    · exact hlj hj'
  obtain ⟨hN1, hN_odd, h3N, hlBK⟩ := cor_GD2_N_props hM hM6 hl hl5 hj hlj n
  set N := 2 * M ^ 2 * l ^ 2 * n + RParam M l j
  set K := 3 * l * n + 3 * j + l
  have hK1 : 1 ≤ K := by omega
  have hfac_l : (3 * N - 1).factorization l = 2 * v + 1 := by
    change 3 * N - 1 = 2 * l ^ (2 * v + 1) * B ^ 2 * K at h3N
    change ¬ l ∣ B * K at hlBK
    rw [h3N, show 2 * l ^ (2 * v + 1) * B ^ 2 * K = 2 * (l ^ (2 * v + 1) * (B ^ 2 * K)) by ring,
      Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity),
      Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd
        (fun h ↦ hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h)),
      zero_add, Nat.factorization_mul (pow_ne_zero _ hl0) (by positivity),
      Finsupp.coe_add, Pi.add_apply, hl.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hlBK (by
        rcases hl.dvd_mul.mp h with hB2 | hK
        · exact dvd_mul_of_dvd_left (hl.dvd_of_dvd_pow hB2) K
        · exact dvd_mul_of_dvd_right hK B)),
      add_zero]
  have hnotS1 : 3 * N - 1 ∉ S1Set :=
    not_mem_S1Set_of_odd_factorization hl hl2 ⟨v, hfac_l⟩
  have hnotS2_eps : ∀ eps : ℕ, eps = 1 ∨ eps = 2 → 3 * N - 1 ∉ S2SetEps eps := by
    rintro eps heps ⟨p, a, m, hp, hJ, hp_ndvd, hm_pos, heq⟩
    have hp0 : p ≠ 0 := hp.ne_zero
    have hpl_eq : p = l := by
      by_contra hne
      have hfac_rhs : (eps * p ^ (4 * a + 1) * m ^ 2).factorization l =
          2 * m.factorization l := by
        have heps0 : eps ≠ 0 := by omega
        rw [mul_assoc, Nat.factorization_mul heps0 (by positivity), Finsupp.coe_add, Pi.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (fun h ↦ by
            have : l ≤ 2 := Nat.le_of_dvd (by omega) (by
              rcases heps with rfl | rfl
              · exact dvd_trans h (by decide : 1 ∣ 2)
              · exact h)
            omega),
          zero_add, Nat.factorization_mul (pow_ne_zero _ hp0) (pow_ne_zero 2 (by omega)),
          Finsupp.coe_add, Pi.add_apply, hp.factorization_pow,
            Finsupp.single_eq_of_ne (Ne.symm hne),
          zero_add, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [← heq, hfac_l] at hfac_rhs
      omega
    subst hpl_eq
    have hfac_rhs : (eps * p ^ (4 * a + 1) * m ^ 2).factorization p = 4 * a + 1 := by
      have heps0 : eps ≠ 0 := by omega
      rw [mul_assoc, Nat.factorization_mul heps0 (by positivity), Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun h ↦ by
          have : p ≤ 2 := Nat.le_of_dvd (by omega) (by
            rcases heps with rfl | rfl
            · exact dvd_trans h (by decide : 1 ∣ 2)
            · exact h)
          omega),
        zero_add, Nat.factorization_mul (pow_ne_zero _ hp0) (pow_ne_zero 2 (by omega)),
        Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd, mul_zero, add_zero]
    rw [← heq, hfac_l] at hfac_rhs
    have hv_even : ¬ Odd v := by rintro ⟨t, ht⟩; omega
    have hp8 : p % 8 = 5 ∨ p % 8 = 7 := (jacobiSym_neg_two_prime_eq_neg_one_iff hp).mp hJ
    have hnot_c1 : ¬ (p % 24 = 1 ∨ p % 24 = 11 ∨ p % 24 = 17 ∨ p % 24 = 19) := by
      intro h; rcases h with h | h | h | h <;> rcases hp8 with h8 | h8 <;> omega
    have hmul_eq : 2 * B ^ 2 * K = eps * m ^ 2 := by
      have h1 : p ^ (4 * a + 1) * (2 * B ^ 2 * K) = p ^ (4 * a + 1) * (eps * m ^ 2) := by
        calc p ^ (4 * a + 1) * (2 * B ^ 2 * K)
            = 2 * p ^ (4 * a + 1) * B ^ 2 * K := by ring
          _ = 2 * p ^ (2 * v + 1) * B ^ 2 * K := by rw [← hfac_rhs]
          _ = 3 * N - 1 := h3N.symm
          _ = eps * p ^ (4 * a + 1) * m ^ 2 := heq
          _ = p ^ (4 * a + 1) * (eps * m ^ 2) := by ring
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h1
    rcases heps with rfl | rfl
    · rw [one_mul] at hmul_eq
      have h2m : 2 ∣ m :=
        Nat.Prime.dvd_of_dvd_pow Nat.prime_two (by rw [← hmul_eq]; exact ⟨B ^ 2 * K, by ring⟩)
      obtain ⟨m₁, rfl⟩ := h2m
      have hB2K : B ^ 2 * K = 2 * m₁ ^ 2 := by
        rw [show (2 * m₁) ^ 2 = 4 * m₁ ^ 2 by ring] at hmul_eq; linarith
      have hB_dvd : B ∣ m₁ := by
        apply sq_dvd_imp_dvd
        have hcopB2 : Nat.Coprime (B ^ 2) 2 :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
            have h2B := Nat.prime_two.dvd_of_dvd_pow h
            obtain ⟨u, hu⟩ := h2B
            obtain ⟨w, hw⟩ := hB_odd
            omega).symm
        exact hcopB2.dvd_of_dvd_mul_left ⟨K, hB2K.symm⟩
      obtain ⟨s, rfl⟩ := hB_dvd
      have hK_eq : K = 2 * s ^ 2 := by
        have : B ^ 2 * K = B ^ 2 * (2 * s ^ 2) := by calc B ^ 2 * K = 2 * (B * s) ^ 2 := hB2K
          _ = B ^ 2 * (2 * s ^ 2) := by ring
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hB_pos _) this
      have hs_nd3 : ¬ 3 ∣ s := fun h3s ↦ by
        have h3K : 3 ∣ K := by rw [hK_eq]; exact dvd_mul_of_dvd_right (dvd_pow h3s two_ne_zero) 2
        have h3p : 3 ∣ p := by
          have hK3 : K = 3 * (p * n + j) + p := by dsimp [K]; ring
          obtain ⟨u, hu⟩ := h3K
          exact ⟨u - (p * n + j), by omega⟩
        have : 3 ∣ Nat.gcd p 6 := Nat.dvd_gcd h3p (by decide)
        rw [hl_cop6.gcd_eq_one] at this; omega
      have hp_mod3 : p % 3 = 2 := by
        have hs3 : s % 3 = 1 ∨ s % 3 = 2 := by omega
        have hK3 : K % 3 = 2 := by
          rw [hK_eq, sq, Nat.mul_mod 2, Nat.mul_mod s s]
          rcases hs3 with h | h <;> rw [h]
        have : K % 3 = p % 3 := by
          have : K = 3 * (p * n + j) + p := by dsimp [K]; ring
          omega
        omega
      have hp5_23 : p % 24 = 5 ∨ p % 24 = 23 := by omega
      have hnot_c3 : ¬ ((p % 24 = 7 ∨ p % 24 = 13) ∧ J(3 * j | p) = -1) := by
        rintro ⟨h7 | h13, _⟩ <;> omega
      have hmod_l : (2 * s) ^ 2 ≡ 6 * j [MOD p] := by
        have hK_mod : K ≡ 3 * j [MOD p] := by
          rw [Nat.ModEq]
          have : K = p * (3 * n + 1) + 3 * j := by dsimp [K]; ring
          rw [this, Nat.mul_add_mod]
        rw [hK_eq] at hK_mod
        have h2 := hK_mod.mul_left 2
        simpa [show 2 * (2 * s ^ 2) = (2 * s) ^ 2 by ring,
          show 2 * (3 * j) = 6 * j by ring] using h2
      have hl6j : ¬ p ∣ 6 * j := fun h ↦ by
        rcases hp.dvd_mul.mp h with h6 | hj'
        · have := Nat.dvd_gcd (dvd_refl p) h6
          rw [hl_cop6.gcd_eq_one] at this
          have := Nat.le_of_dvd one_pos this
          omega
        · exact hlj hj'
      have hJ6j : J(6 * j | p) = 1 := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using
          jacobiSym_eq_one_of_sq_modEq hp hl_odd hl6j hmod_l
      have hJ6 : J(6 | p) = 1 := jacobiSym_six_prime_eq_one_of_mod24 hp hl5 hp5_23
      have hJj : J(j | p) = 1 := by
        have hmul6 : J(6 * j | p) = J(6 | p) * J(j | p) := jacobiSym.mul_left 6 (j : ℤ) p
        rw [hmul6, hJ6] at hJ6j
        linarith
      have hnot_c2 : ¬ ((p % 24 = 5 ∨ p % 24 = 23) ∧ J(j | p) = -1) := by
        rintro ⟨_, hJneg⟩; omega
      rcases hcond with h | h | h | h
      · exact hv_even h
      · exact hnot_c1 h
      · exact hnot_c2 h
      · exact hnot_c3 h
    · have hB2K : B ^ 2 * K = m ^ 2 := by linarith
      have hB_dvd : B ∣ m := sq_dvd_imp_dvd ⟨K, hB2K.symm⟩
      obtain ⟨s, rfl⟩ := hB_dvd
      have hK_eq : K = s ^ 2 := by
        have : B ^ 2 * K = B ^ 2 * s ^ 2 := by calc B ^ 2 * K = (B * s) ^ 2 := hB2K
          _ = B ^ 2 * s ^ 2 := by ring
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hB_pos _) this
      have hs_nd3 : ¬ 3 ∣ s := fun h3s ↦ by
        have h3K : 3 ∣ K := by rw [hK_eq]; exact dvd_pow h3s two_ne_zero
        have h3p : 3 ∣ p := by
          have hK3 : K = 3 * (p * n + j) + p := by dsimp [K]; ring
          obtain ⟨u, hu⟩ := h3K
          exact ⟨u - (p * n + j), by omega⟩
        have : 3 ∣ Nat.gcd p 6 := Nat.dvd_gcd h3p (by decide)
        rw [hl_cop6.gcd_eq_one] at this; omega
      have hp_mod3 : p % 3 = 1 := by
        have hs3 : s % 3 = 1 ∨ s % 3 = 2 := by omega
        have hK3 : K % 3 = 1 := by
          rw [hK_eq, sq, Nat.mul_mod]
          rcases hs3 with h | h <;> rw [h]
        have : K % 3 = p % 3 := by
          have : K = 3 * (p * n + j) + p := by dsimp [K]; ring
          omega
        omega
      have hp7_13 : p % 24 = 7 ∨ p % 24 = 13 := by omega
      have hnot_c2 : ¬ ((p % 24 = 5 ∨ p % 24 = 23) ∧ J(j | p) = -1) := by
        rintro ⟨h5 | h23, _⟩ <;> omega
      have hmod_l : s ^ 2 ≡ 3 * j [MOD p] := by
        rw [← hK_eq, Nat.ModEq]
        have : K = p * (3 * n + 1) + 3 * j := by dsimp [K]; ring
        rw [this, Nat.mul_add_mod]
      have hJ3j : J(3 * j | p) = 1 := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using
          jacobiSym_eq_one_of_sq_modEq hp hl_odd hl3j hmod_l
      have hnot_c3 : ¬ ((p % 24 = 7 ∨ p % 24 = 13) ∧ J(3 * j | p) = -1) := by
        rintro ⟨_, hJneg⟩; omega
      rcases hcond with h | h | h | h
      · exact hv_even h
      · exact hnot_c1 h
      · exact hnot_c2 h
      · exact hnot_c3 h
  have hnotS2 : 3 * N - 1 ∉ S2Set := by
    rw [S2Set_def, Set.mem_union, not_or]
    exact ⟨hnotS2_eps 1 (Or.inl rfl), hnotS2_eps 2 (Or.inr rfl)⟩
  refine (thm2 hN1 hN_odd).2.2.mpr ?_
  rw [Set.mem_union, not_or]
  exact ⟨hnotS1, hnotS2⟩

private lemma cor_GD2_backward_eps1 {M l j : ℕ} (hM : 1 ≤ M) (hM6 : Nat.Coprime M 6)
    (hl : l.Prime) (hl5 : 5 ≤ l) (hj : 1 ≤ j) (hlj : ¬ l ∣ j)
    (hv_ev : Even (M.factorization l))
    (hmod : l % 24 = 5 ∨ l % 24 = 23) (hJj_ne : J(j | l) ≠ -1) (N₀ : ℕ) :
    ∃ n : ℕ, N₀ ≤ n ∧ (ouStar (2 * M ^ 2 * l ^ 2 * n + RParam M l j) : ℤ) ≡ 2 [ZMOD 4] := by
  have hM0 : M ≠ 0 := by omega
  have hne0 : NeZero l := ⟨hl.ne_zero⟩
  have hl_odd : Odd l := hl.odd_of_ne_two (by omega)
  have hl_cop6 : Nat.Coprime l 6 := coprime_six_of_prime_ge_five hl hl5
  have hl_cop3 : Nat.Coprime l 3 := hl_cop6.coprime_dvd_right (by decide : 3 ∣ 6)
  set v : ℕ := M.factorization l
  set B : ℕ := ordCompl[l] M
  have hB_pos : 1 ≤ B := Nat.ordCompl_pos l hM0
  have hlB : ¬ l ∣ B := Nat.not_dvd_ordCompl hl hM0
  have hl3j : ¬ l ∣ 3 * j := fun h ↦ by
    rcases hl.dvd_mul.mp h with h3 | hj'
    · have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp h3; omega
    · exact hlj hj'
  obtain ⟨a, ha⟩ := hv_ev
  have hJ_neg_two : J(-2 | l) = -1 :=
    (jacobiSym_neg_two_prime_eq_neg_one_iff hl).mpr (by omega)
  have hJj0 : J(j | l) ≠ 0 := by
    rw [Ne, jacobiSym.eq_zero_iff_not_coprime]
    have hcop : ((j : ℤ).natAbs).Coprime l := (hl.coprime_iff_not_dvd.mpr hlj).symm
    exact not_not.mpr hcop
  have hJj1 : J(j | l) = 1 := by
    rcases jacobiSym.trichotomy j l with h0 | h1 | hm1
    · exact absurd h0 hJj0
    · exact h1
    · exact absurd hm1 hJj_ne
  have hJ6j : J((6 * j : ℕ) | l) = 1 := by
    have hmul6 : J((6 * j : ℕ) | l) = J(6 | l) * J(j | l) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; exact jacobiSym.mul_left 6 (j : ℤ) l
    rw [hmul6, jacobiSym_six_prime_eq_one_of_mod24 hl hl5 hmod, hJj1, one_mul]
  have hl6j : ¬ l ∣ 6 * j := fun h ↦ by
    rcases hl.dvd_mul.mp h with h6 | hj'
    · have := Nat.dvd_gcd (dvd_refl l) h6
      rw [hl_cop6.gcd_eq_one] at this
      have := Nat.le_of_dvd one_pos this
      omega
    · exact hlj hj'
  obtain ⟨s₀, hs₀⟩ := exists_sq_modEq_of_jacobiSym_eq_one hl hl6j hJ6j
  set s₁ : ℕ := if s₀ % 2 = 0 then s₀ / 2 else (s₀ + l) / 2
  have h2s₁ : 2 * s₁ ≡ s₀ [MOD l] := by
    rw [Nat.ModEq]
    dsimp only [s₁]
    split_ifs with hpar
    · rw [show 2 * (s₀ / 2) = s₀ by omega]
    · have hl2_mod : l % 2 = 1 := Nat.odd_iff.mp hl_odd
      rw [show 2 * ((s₀ + l) / 2) = s₀ + l by omega, Nat.add_mod_right]
  set crt := Nat.chineseRemainder hl_cop3 s₁ 1
  set s : ℕ := crt.val + 3 * l * (N₀ + j + 1)
  have hs_big : 3 * l * (N₀ + j + 1) ≤ s := by dsimp [s]; omega
  have hs_sq_ge : s ≤ s ^ 2 := Nat.le_self_pow two_ne_zero s
  have hs_ge_3jl : 3 * j + l + 3 * l * N₀ ≤ s ^ 2 := by nlinarith
  have hs_mod_l : s ≡ s₁ [MOD l] := by
    have h1 : s ≡ crt.val [MOD l] := by
      rw [Nat.ModEq]; dsimp [s]
      have : crt.val + 3 * l * (N₀ + j + 1) = crt.val + l * (3 * (N₀ + j + 1)) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    exact h1.trans crt.property.1
  have hs_mod_3 : s ≡ 1 [MOD 3] := by
    have h1 : s ≡ crt.val [MOD 3] := by
      rw [Nat.ModEq]; dsimp [s]
      have : crt.val + 3 * l * (N₀ + j + 1) = crt.val + 3 * (l * (N₀ + j + 1)) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    exact h1.trans crt.property.2
  have hdiv_l : l ∣ 2 * s ^ 2 - 3 * j - l := by
    have hsq_l : (2 * s) ^ 2 ≡ 6 * j [MOD l] :=
      (((hs_mod_l.mul_left 2).trans h2s₁).pow 2).trans hs₀
    have hdvd1 : l ∣ 2 * (2 * s ^ 2) - 2 * (3 * j) := by
      have heq1 : 2 * (2 * s ^ 2) = (2 * s) ^ 2 := by ring
      have heq2 : 2 * (3 * j) = 6 * j := by ring
      rw [heq1, heq2]
      have hle : 6 * j ≤ (2 * s) ^ 2 := by nlinarith
      exact (Nat.modEq_iff_dvd' hle).mp hsq_l.symm
    have hdvd2 : l ∣ 2 * (2 * s ^ 2 - 3 * j) := by
      have : 2 * (2 * s ^ 2 - 3 * j) = 2 * (2 * s ^ 2) - 2 * (3 * j) := by omega
      rw [this]; exact hdvd1
    have hcop2l : l.Coprime 2 := hl.coprime_iff_not_dvd.mpr fun h ↦ by
      have := Nat.le_of_dvd (by decide) h; omega
    have hdvd3 : l ∣ 2 * s ^ 2 - 3 * j := hcop2l.dvd_of_dvd_mul_left hdvd2
    exact Nat.dvd_sub hdvd3 (dvd_refl l)
  have hdiv_3 : 3 ∣ 2 * s ^ 2 - 3 * j - l := by
    have hs3 : s % 3 = 1 := hs_mod_3
    have hsq3 : (s * s) % 3 = 1 := by rw [Nat.mul_mod, hs3]
    rw [sq] at hs_ge_3jl ⊢
    omega
  have hdiv_3l : 3 * l ∣ 2 * s ^ 2 - 3 * j - l :=
    mul_comm l 3 ▸ hl_cop3.mul_dvd_of_dvd_of_dvd hdiv_l hdiv_3
  set n : ℕ := (2 * s ^ 2 - 3 * j - l) / (3 * l)
  have hn_ge : N₀ ≤ n := by
    have : 3 * l * N₀ ≤ 2 * s ^ 2 - 3 * j - l := by omega
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
  refine ⟨n, hn_ge, ?_⟩
  obtain ⟨hN1, hN_odd, h3N, _⟩ := cor_GD2_N_props hM hM6 hl hl5 hj hlj n
  set N := 2 * M ^ 2 * l ^ 2 * n + RParam M l j
  have hK_eq : 3 * l * n + 3 * j + l = 2 * s ^ 2 := by
    obtain ⟨q, hq⟩ := hdiv_3l
    have hn_eq : n = q := Nat.div_eq_of_eq_mul_right (by positivity) hq
    rw [hn_eq, ← hq]
    omega
  have hls : ¬ l ∣ 2 * B * s := fun h ↦ by
    rcases hl.dvd_mul.mp h with h2B | hs'
    · rcases hl.dvd_mul.mp h2B with h2 | hB'
      · have := Nat.le_of_dvd (by decide) h2; omega
      · exact hlB hB'
    · have hdvd_sq : l ∣ 2 * s ^ 2 := dvd_mul_of_dvd_right (dvd_pow hs' two_ne_zero) 2
      rw [← hK_eq] at hdvd_sq
      have : l ∣ (3 * l * n + 3 * j + l) - l * (3 * n + 1) :=
        Nat.dvd_sub hdvd_sq ⟨3 * n + 1, by ring⟩
      have heq : (3 * l * n + 3 * j + l) - l * (3 * n + 1) = 3 * j := by
        have : l * (3 * n + 1) = 3 * l * n + l := by ring
        omega
      rw [heq] at this
      exact hl3j this
  have hmemS2 : 3 * N - 1 ∈ S2Set := by
    left
    refine ⟨l, a, 2 * B * s, hl, hJ_neg_two, hls, by positivity, ?_⟩
    rw [h3N, hK_eq, show 2 * v + 1 = 4 * a + 1 by omega]
    ring
  exact (thm2 hN1 hN_odd).2.1.mpr hmemS2

private lemma cor_GD2_backward_eps2 {M l j : ℕ} (hM : 1 ≤ M) (hM6 : Nat.Coprime M 6)
    (hl : l.Prime) (hl5 : 5 ≤ l) (hj : 1 ≤ j) (hlj : ¬ l ∣ j)
    (hv_ev : Even (M.factorization l))
    (hmod : l % 24 = 7 ∨ l % 24 = 13) (hJ3j_ne : J(3 * j | l) ≠ -1) (N₀ : ℕ) :
    ∃ n : ℕ, N₀ ≤ n ∧ (ouStar (2 * M ^ 2 * l ^ 2 * n + RParam M l j) : ℤ) ≡ 2 [ZMOD 4] := by
  have hM0 : M ≠ 0 := by omega
  have hne0 : NeZero l := ⟨hl.ne_zero⟩
  have hl_cop6 : Nat.Coprime l 6 := coprime_six_of_prime_ge_five hl hl5
  have hl_cop3 : Nat.Coprime l 3 := hl_cop6.coprime_dvd_right (by decide : 3 ∣ 6)
  set v : ℕ := M.factorization l
  set B : ℕ := ordCompl[l] M
  have hB_pos : 1 ≤ B := Nat.ordCompl_pos l hM0
  have hlB : ¬ l ∣ B := Nat.not_dvd_ordCompl hl hM0
  have hl3j : ¬ l ∣ 3 * j := fun h ↦ by
    rcases hl.dvd_mul.mp h with h3 | hj'
    · have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp h3; omega
    · exact hlj hj'
  obtain ⟨a, ha⟩ := hv_ev
  have hJ_neg_two : J(-2 | l) = -1 :=
    (jacobiSym_neg_two_prime_eq_neg_one_iff hl).mpr (by omega)
  have hJ3j0 : J(3 * j | l) ≠ 0 := by
    rw [Ne, jacobiSym.eq_zero_iff_not_coprime]
    have hcop : ((3 * (j : ℤ)).natAbs).Coprime l := by
      rw [Int.natAbs_mul]; exact (hl.coprime_iff_not_dvd.mpr hl3j).symm
    exact not_not.mpr hcop
  have hJ3j1 : J((3 * j : ℕ) | l) = 1 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    rcases jacobiSym.trichotomy (3 * j) l with h0 | h1 | hm1
    · exact absurd h0 hJ3j0
    · exact h1
    · exact absurd hm1 hJ3j_ne
  obtain ⟨s₀, hs₀⟩ := exists_sq_modEq_of_jacobiSym_eq_one hl hl3j hJ3j1
  set crt := Nat.chineseRemainder hl_cop3 s₀ 1
  set s : ℕ := crt.val + 3 * l * (N₀ + j + 1)
  have hs_big : 3 * l * (N₀ + j + 1) ≤ s := by dsimp [s]; omega
  have hs_sq_ge : s ≤ s ^ 2 := Nat.le_self_pow two_ne_zero s
  have hs_ge_3jl : 3 * j + l + 3 * l * N₀ ≤ s ^ 2 := by nlinarith
  have hs_mod_l : s ≡ s₀ [MOD l] := by
    have h1 : s ≡ crt.val [MOD l] := by
      rw [Nat.ModEq]; dsimp [s]
      have : crt.val + 3 * l * (N₀ + j + 1) = crt.val + l * (3 * (N₀ + j + 1)) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    exact h1.trans crt.property.1
  have hs_mod_3 : s ≡ 1 [MOD 3] := by
    have h1 : s ≡ crt.val [MOD 3] := by
      rw [Nat.ModEq]; dsimp [s]
      have : crt.val + 3 * l * (N₀ + j + 1) = crt.val + 3 * (l * (N₀ + j + 1)) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    exact h1.trans crt.property.2
  have hdiv_l : l ∣ s ^ 2 - 3 * j - l := by
    have hsq_l : s ^ 2 ≡ 3 * j [MOD l] := (hs_mod_l.pow 2).trans hs₀
    have hdvd1 : l ∣ s ^ 2 - 3 * j := (Nat.modEq_iff_dvd' (by omega)).mp hsq_l.symm
    exact Nat.dvd_sub hdvd1 (dvd_refl l)
  have hdiv_3 : 3 ∣ s ^ 2 - 3 * j - l := by
    have hs3 : s % 3 = 1 := hs_mod_3
    have hsq3 : (s * s) % 3 = 1 := by rw [Nat.mul_mod, hs3]
    rw [sq] at hs_ge_3jl ⊢
    omega
  have hdiv_3l : 3 * l ∣ s ^ 2 - 3 * j - l :=
    mul_comm l 3 ▸ hl_cop3.mul_dvd_of_dvd_of_dvd hdiv_l hdiv_3
  set n : ℕ := (s ^ 2 - 3 * j - l) / (3 * l)
  have hn_ge : N₀ ≤ n := by
    have : 3 * l * N₀ ≤ s ^ 2 - 3 * j - l := by omega
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
  refine ⟨n, hn_ge, ?_⟩
  obtain ⟨hN1, hN_odd, h3N, _⟩ := cor_GD2_N_props hM hM6 hl hl5 hj hlj n
  set N := 2 * M ^ 2 * l ^ 2 * n + RParam M l j
  have hK_eq : 3 * l * n + 3 * j + l = s ^ 2 := by
    obtain ⟨q, hq⟩ := hdiv_3l
    have hn_eq : n = q := Nat.div_eq_of_eq_mul_right (by positivity) hq
    rw [hn_eq, ← hq]
    omega
  have hls : ¬ l ∣ B * s := fun h ↦ by
    rcases hl.dvd_mul.mp h with hB' | hs'
    · exact hlB hB'
    · have hdvd_sq : l ∣ s ^ 2 := dvd_pow hs' two_ne_zero
      rw [← hK_eq] at hdvd_sq
      have : l ∣ (3 * l * n + 3 * j + l) - l * (3 * n + 1) :=
        Nat.dvd_sub hdvd_sq ⟨3 * n + 1, by ring⟩
      have heq : (3 * l * n + 3 * j + l) - l * (3 * n + 1) = 3 * j := by
        have : l * (3 * n + 1) = 3 * l * n + l := by ring
        omega
      rw [heq] at this
      exact hl3j this
  have hmemS2 : 3 * N - 1 ∈ S2Set := by
    right
    refine ⟨l, a, B * s, hl, hJ_neg_two, hls, by positivity, ?_⟩
    rw [h3N, hK_eq, show 2 * v + 1 = 4 * a + 1 by omega]
    ring
  exact (thm2 hN1 hN_odd).2.1.mpr hmemS2

/-- **Corollary 2** (`\label{C:GD2}`, lines 293–308): sharp classification of when
`ou*(2 M^2 l^2 n + R_{M, l, j})` vanishes modulo `4` for all `n ≥ 0` versus is `≡ 2 (mod 4)`
for infinitely many `n ≥ 0`. -/
theorem cor_GD2 {M l j : ℕ} (hM : 1 ≤ M) (hM6 : Nat.Coprime M 6)
    (hl : l.Prime) (hl5 : 5 ≤ l) (hj : 1 ≤ j) (hlj : ¬ l ∣ j) :
    let cond := Odd (M.factorization l) ∨
      (l % 24 = 1 ∨ l % 24 = 11 ∨ l % 24 = 17 ∨ l % 24 = 19) ∨
      ((l % 24 = 5 ∨ l % 24 = 23) ∧ J(j | l) = -1) ∨
      ((l % 24 = 7 ∨ l % 24 = 13) ∧ J(3 * j | l) = -1)
    (cond → ∀ n : ℕ, 4 ∣ ouStar (2 * M ^ 2 * l ^ 2 * n + RParam M l j)) ∧
    (¬ cond → ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      (ouStar (2 * M ^ 2 * l ^ 2 * n + RParam M l j) : ℤ) ≡ 2 [ZMOD 4]) := by
  intro cond
  refine ⟨fun hcond n ↦ cor_GD2_forward hM hM6 hl hl5 hj hlj hcond n, fun hncond N₀ ↦ ?_⟩
  dsimp only [cond] at hncond
  push Not at hncond
  obtain ⟨hv_even, hnot1, hnot2, hnot3⟩ := hncond
  have hl_cases : (l % 24 = 5 ∨ l % 24 = 23) ∨ (l % 24 = 7 ∨ l % 24 = 13) := by
    rcases prime_ge_five_mod24_cases hl hl5 with h | h | h | h | h | h | h | h <;> omega
  rcases hl_cases with h523 | h713
  · exact cor_GD2_backward_eps1 hM hM6 hl hl5 hj hlj hv_even h523 (hnot2 h523) N₀
  · exact cor_GD2_backward_eps2 hM hM6 hl hl5 hj hlj hv_even h713 (hnot3 h713) N₀

/-- **Corollary 1 of GD** (`\label{C:GD1}`, lines 311–321): the case `M = 1` of `cor_GD2`,
resolving Bringmann and Lovejoy's open problem (`\label{prob:BL}`). -/
theorem cor_GD1 {l j : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l) (hj : 1 ≤ j) (hlj : ¬ l ∣ j) :
    let cond := (l % 24 = 1 ∨ l % 24 = 11 ∨ l % 24 = 17 ∨ l % 24 = 19) ∨
      ((l % 24 = 5 ∨ l % 24 = 23) ∧ J(j | l) = -1) ∨
      ((l % 24 = 7 ∨ l % 24 = 13) ∧ J(3 * j | l) = -1)
    (cond → ∀ n : ℕ, 4 ∣ ouStar (2 * l ^ 2 * n + RParam 1 l j)) ∧
    (¬ cond → ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      (ouStar (2 * l ^ 2 * n + RParam 1 l j) : ℤ) ≡ 2 [ZMOD 4]) := by
  intro cond
  have h := cor_GD2 le_rfl (Nat.coprime_one_left 6) hl hl5 hj hlj
  have hfac1 : (1 : ℕ).factorization l = 0 := Nat.factorization_one.symm ▸ Finsupp.zero_apply
  have hnot_odd1 : ¬ Odd ((1 : ℕ).factorization l) := by rw [hfac1]; decide
  have hcond_iff : (Odd ((1 : ℕ).factorization l) ∨ cond) ↔ cond := or_iff_right hnot_odd1
  refine ⟨fun hc n ↦ ?_, fun hnc N₀ ↦ ?_⟩
  · simpa [one_pow, mul_one, one_mul] using h.1 (hcond_iff.mpr hc) n
  · simpa [one_pow, mul_one, one_mul] using h.2 (mt hcond_iff.mp hnc) N₀

/-- **Bringmann--Lovejoy Theorem 6.2** (`\label{thm:BL62}`, lines 237–243): modulo-$4$
congruences for `ou*(n)` along progressions of modulus `4 P^2 p_{k+1}^2`. -/
theorem thm_BL62 {k : ℕ} {p : Fin (k + 1) → ℕ}
    (hp : ∀ r : Fin (k + 1), (p r).Prime ∧ 5 ≤ p r)
    {j : ℕ} (hj : ¬ p (Fin.last k) ∣ j)
    (hcond : (p (Fin.last k) % 24 ≠ 7 ∧ p (Fin.last k) % 24 ≠ 13) ∨
      J(3 * j | p (Fin.last k)) = -1)
    (n : ℕ) :
    let P := ∏ r : Fin k, p r.castSucc
    let l := p (Fin.last k)
    (Odd j → 4 ∣ ouStar (4 * P ^ 2 * l ^ 2 * n + 2 * P ^ 2 * l * j +
      (8 * P ^ 2 * l ^ 2 + 1) / 3)) ∧
    (Even j → 4 ∣ ouStar (4 * P ^ 2 * l ^ 2 * n + 2 * P ^ 2 * l * j +
      (2 * P ^ 2 * l ^ 2 + 1) / 3)) := by
  intro P l
  obtain ⟨hl, hl5⟩ := hp (Fin.last k)
  have hl0 : l ≠ 0 := hl.ne_zero
  have hl2 : l ≠ 2 := by omega
  have hl3 : l ≠ 3 := by omega
  have hl_odd : Odd l := hl.odd_of_ne_two hl2
  have hl_cop6 : Nat.Coprime l 6 := coprime_six_of_prime_ge_five hl hl5
  have hP_cop6 : Nat.Coprime P 6 :=
    Nat.Coprime.prod_left fun r _ ↦ coprime_six_of_prime_ge_five (hp r.castSucc).1 (hp r.castSucc).2
  have hP_pos : 1 ≤ P :=
    Finset.one_le_prod fun r _ ↦ Nat.one_le_of_lt (hp r.castSucc).1.one_lt
  have hP0 : P ≠ 0 := by omega
  have hPl_cop6 : Nat.Coprime (P * l) 6 := hP_cop6.mul_left hl_cop6
  have hPl_nd3 : ¬ 3 ∣ P * l := fun h3 ↦ by
    have : 3 ∣ Nat.gcd (P * l) 6 := Nat.dvd_gcd h3 (by decide)
    rw [hPl_cop6.gcd_eq_one] at this; omega
  have hl3j : ¬ l ∣ 3 * j := fun h ↦ by
    rcases hl.dvd_mul.mp h with h3 | hj'
    · have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp h3; omega
    · exact hj hj'
  have hcore : ∀ (N K : ℕ), 1 ≤ N → Odd N → Odd K →
      3 * N - 1 = 2 * P ^ 2 * l * K → ¬ l ∣ K → (K % 3 = l % 3) → (K ≡ 3 * j [MOD l]) →
      4 ∣ ouStar N := by
    intro N K hN1 hN_odd hK_odd h3N hlK hK_mod3 hK_modl
    set v : ℕ := P.factorization l
    have hK0 : K ≠ 0 := hK_odd.pos.ne'
    have hfac_l : (3 * N - 1).factorization l = 2 * v + 1 := by
      rw [h3N, show 2 * P ^ 2 * l * K = 2 * (P ^ 2 * (l * K)) by ring,
        Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity),
        Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd
          (fun h ↦ hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h)),
        zero_add, Nat.factorization_mul (pow_ne_zero 2 hP0) (by positivity),
        Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul,
        Nat.factorization_mul hl0 hK0, Finsupp.coe_add, Pi.add_apply,
        hl.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd hlK, add_zero]
    have hnotS1 : 3 * N - 1 ∉ S1Set :=
      not_mem_S1Set_of_odd_factorization hl hl2 ⟨v, hfac_l⟩
    have hnotS2_1 : 3 * N - 1 ∉ S2SetEps 1 := by
      rintro ⟨q, a, m, hq, hJ, _, hm_pos, heq⟩
      have hq2 : q ≠ 2 := fun h ↦ by
        rw [h] at hJ
        have : J(-2 | 2) = 0 := by
          rw [jacobiSym.mod_left]
          have hmod : (-2 : ℤ) % (2 : ℕ) = 0 := by decide
          rw [hmod, jacobiSym.zero_left (by decide : 1 < 2)]
        omega
      have hfac2_lhs : (3 * N - 1).factorization 2 = 1 := by
        have hP_odd : Odd P := by
          rw [Nat.odd_iff]
          by_contra h2
          have : 2 ∣ Nat.gcd P 6 := Nat.dvd_gcd (by omega) (by decide)
          rw [hP_cop6.gcd_eq_one] at this; omega
        have hodd_prod : Odd (P ^ 2 * l * K) := ((hP_odd.pow).mul hl_odd).mul hK_odd
        have h2_ndvd : ¬ 2 ∣ P ^ 2 * l * K := fun h2 ↦ by
          obtain ⟨u, hu⟩ := h2
          obtain ⟨w, hw⟩ := hodd_prod
          omega
        rw [h3N, show 2 * P ^ 2 * l * K = 2 * (P ^ 2 * l * K) by ring,
          Nat.factorization_mul (by decide : 2 ≠ 0) hodd_prod.pos.ne',
          Finsupp.coe_add, Pi.add_apply, Nat.prime_two.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd h2_ndvd, add_zero]
      have hfac2_rhs : (1 * q ^ (4 * a + 1) * m ^ 2).factorization 2 =
          2 * m.factorization 2 := by
        rw [one_mul, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero 2 (by omega)),
          Finsupp.coe_add, Pi.add_apply, hq.factorization_pow,
          Finsupp.single_eq_of_ne (Ne.symm hq2), zero_add, Nat.factorization_pow,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [← heq, hfac2_lhs] at hfac2_rhs
      omega
    have hnotS2_2 : 3 * N - 1 ∉ S2SetEps 2 := by
      rintro ⟨q, a, m, hq, hJ, _, hm_pos, heq⟩
      have hq0 : q ≠ 0 := hq.ne_zero
      have hql_eq : q = l := by
        by_contra hne
        have hfac_rhs : (2 * q ^ (4 * a + 1) * m ^ 2).factorization l =
            2 * m.factorization l := by
          rw [mul_assoc, Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity),
            Finsupp.coe_add, Pi.add_apply,
            Nat.factorization_eq_zero_of_not_dvd
              (fun h ↦ hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h)),
            zero_add, Nat.factorization_mul (pow_ne_zero _ hq0) (pow_ne_zero 2 (by omega)),
            Finsupp.coe_add, Pi.add_apply, hq.factorization_pow,
            Finsupp.single_eq_of_ne (Ne.symm hne), zero_add, Nat.factorization_pow,
            Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [← heq, hfac_l] at hfac_rhs
        omega
      subst hql_eq
      have hq8 : l % 8 = 5 ∨ l % 8 = 7 := (jacobiSym_neg_two_prime_eq_neg_one_iff hq).mp hJ
      have hmul_eq : P ^ 2 * K = l ^ (4 * a) * m ^ 2 := by
        have h1 : 2 * l * (P ^ 2 * K) = 2 * l * (l ^ (4 * a) * m ^ 2) := by
          calc 2 * l * (P ^ 2 * K)
              = 2 * P ^ 2 * l * K := by ring
            _ = 3 * N - 1 := h3N.symm
            _ = 2 * l ^ (4 * a + 1) * m ^ 2 := heq
            _ = 2 * l * (l ^ (4 * a) * m ^ 2) := by rw [pow_succ']; ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
      have hsq_rhs : l ^ (4 * a) * m ^ 2 = (l ^ (2 * a) * m) ^ 2 := by
        rw [mul_pow, ← pow_mul, show 2 * a * 2 = 4 * a by omega]
      rw [hsq_rhs] at hmul_eq
      have hP_dvd : P ∣ l ^ (2 * a) * m := sq_dvd_imp_dvd ⟨K, hmul_eq.symm⟩
      obtain ⟨s, hs⟩ := hP_dvd
      have hK_eq : K = s ^ 2 := by
        have : P ^ 2 * K = P ^ 2 * s ^ 2 := by
          calc P ^ 2 * K = (l ^ (2 * a) * m) ^ 2 := hmul_eq
            _ = (P * s) ^ 2 := by rw [hs]
            _ = P ^ 2 * s ^ 2 := by ring
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hP_pos _) this
      have hs_nd3 : ¬ 3 ∣ s := fun h3s ↦ by
        have h3K : 3 ∣ K := by rw [hK_eq]; exact dvd_pow h3s two_ne_zero
        have h3l : 3 ∣ l := by rw [Nat.dvd_iff_mod_eq_zero] at h3K ⊢; omega
        have : 3 ∣ Nat.gcd l 6 := Nat.dvd_gcd h3l (by decide)
        rw [hl_cop6.gcd_eq_one] at this; omega
      have hq_mod3 : l % 3 = 1 := by
        have hs3 : s % 3 = 1 ∨ s % 3 = 2 := by omega
        have hK3 : K % 3 = 1 := by
          rw [hK_eq, sq, Nat.mul_mod]
          rcases hs3 with h | h <;> simp [h]
        omega
      have hq7_13 : l % 24 = 7 ∨ l % 24 = 13 := by omega
      have hmod_l : s ^ 2 ≡ 3 * j [MOD l] := by rwa [← hK_eq]
      have hJ3j : J(3 * j | l) = 1 := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using
          jacobiSym_eq_one_of_sq_modEq hq hl_odd hl3j hmod_l
      change (l % 24 ≠ 7 ∧ l % 24 ≠ 13) ∨ J(3 * j | l) = -1 at hcond
      rcases hcond with ⟨h7, h13⟩ | hJneg
      · omega
      · omega
    refine (thm2 hN1 hN_odd).2.2.mpr ?_
    rw [S2Set_def, Set.mem_union, Set.mem_union, not_or, not_or]
    exact ⟨hnotS1, hnotS2_1, hnotS2_2⟩
  refine ⟨fun hj_odd ↦ ?_, fun hj_even ↦ ?_⟩
  · obtain ⟨q, hq⟩ := three_dvd_eight_mul_sq_add_one hPl_nd3
    have hq_eq : (8 * P ^ 2 * l ^ 2 + 1) / 3 = q := by
      have : 8 * (P * l) ^ 2 + 1 = 8 * P ^ 2 * l ^ 2 + 1 := by ring
      omega
    have hq_odd : Odd q := by
      have h := odd_eight_mul_sq_add_one_div_three hPl_nd3
      have : (8 * (P * l) ^ 2 + 1) / 3 = q := by
        have : 8 * (P * l) ^ 2 + 1 = 8 * P ^ 2 * l ^ 2 + 1 := by ring
        omega
      rwa [this] at h
    rw [hq_eq]
    refine hcore _ (6 * l * n + 3 * j + 4 * l) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    · obtain ⟨r, hr⟩ := hq_odd
      exact ⟨2 * P ^ 2 * l ^ 2 * n + P ^ 2 * l * j + r, by rw [hr]; ring⟩
    · obtain ⟨u, hu⟩ := hj_odd
      exact ⟨3 * l * n + 3 * u + 1 + 2 * l, by rw [hu]; ring⟩
    · have hq1 : 1 ≤ 3 * q := by omega
      calc 3 * (4 * P ^ 2 * l ^ 2 * n + 2 * P ^ 2 * l * j + q) - 1
          = 12 * P ^ 2 * l ^ 2 * n + 6 * P ^ 2 * l * j + (3 * q - 1) := by
              rw [mul_add, mul_add, Nat.add_sub_assoc hq1]; ring
        _ = 12 * P ^ 2 * l ^ 2 * n + 6 * P ^ 2 * l * j + 8 * P ^ 2 * l ^ 2 := by
              have : 8 * (P * l) ^ 2 + 1 = 8 * P ^ 2 * l ^ 2 + 1 := by ring
              omega
        _ = 2 * P ^ 2 * l * (6 * l * n + 3 * j + 4 * l) := by ring
    · intro h
      have hsub : l ∣ (6 * l * n + 3 * j + 4 * l) - l * (6 * n + 4) :=
        Nat.dvd_sub h ⟨6 * n + 4, by ring⟩
      have heq : (6 * l * n + 3 * j + 4 * l) - l * (6 * n + 4) = 3 * j := by
        have : l * (6 * n + 4) = 6 * l * n + 4 * l := by ring
        omega
      rw [heq] at hsub
      exact hl3j hsub
    · have : 6 * l * n + 3 * j + 4 * l = 3 * (2 * l * n + j + l) + l := by ring
      omega
    · rw [Nat.ModEq]
      have : 6 * l * n + 3 * j + 4 * l = l * (6 * n + 4) + 3 * j := by ring
      rw [this, Nat.mul_add_mod]
  · obtain ⟨q, hq⟩ := three_dvd_two_mul_sq_add_one hPl_nd3
    have hq_eq : (2 * P ^ 2 * l ^ 2 + 1) / 3 = q := by
      have : 2 * (P * l) ^ 2 + 1 = 2 * P ^ 2 * l ^ 2 + 1 := by ring
      omega
    have hq_odd : Odd q := by
      have h := odd_two_mul_sq_add_one_div_three hPl_nd3
      have : (2 * (P * l) ^ 2 + 1) / 3 = q := by
        have : 2 * (P * l) ^ 2 + 1 = 2 * P ^ 2 * l ^ 2 + 1 := by ring
        omega
      rwa [this] at h
    rw [hq_eq]
    refine hcore _ (6 * l * n + 3 * j + l) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    · obtain ⟨r, hr⟩ := hq_odd
      exact ⟨2 * P ^ 2 * l ^ 2 * n + P ^ 2 * l * j + r, by rw [hr]; ring⟩
    · obtain ⟨u, hu⟩ := hj_even
      obtain ⟨v', hv'⟩ := hl_odd
      exact ⟨3 * l * n + 3 * u + v', by rw [hu, hv']; ring⟩
    · have hq1 : 1 ≤ 3 * q := by omega
      calc 3 * (4 * P ^ 2 * l ^ 2 * n + 2 * P ^ 2 * l * j + q) - 1
          = 12 * P ^ 2 * l ^ 2 * n + 6 * P ^ 2 * l * j + (3 * q - 1) := by
              rw [mul_add, mul_add, Nat.add_sub_assoc hq1]; ring
        _ = 12 * P ^ 2 * l ^ 2 * n + 6 * P ^ 2 * l * j + 2 * P ^ 2 * l ^ 2 := by
              have : 2 * (P * l) ^ 2 + 1 = 2 * P ^ 2 * l ^ 2 + 1 := by ring
              omega
        _ = 2 * P ^ 2 * l * (6 * l * n + 3 * j + l) := by ring
    · intro h
      have hsub : l ∣ (6 * l * n + 3 * j + l) - l * (6 * n + 1) :=
        Nat.dvd_sub h ⟨6 * n + 1, by ring⟩
      have heq : (6 * l * n + 3 * j + l) - l * (6 * n + 1) = 3 * j := by
        have : l * (6 * n + 1) = 6 * l * n + l := by ring
        omega
      rw [heq] at hsub
      exact hl3j hsub
    · have : 6 * l * n + 3 * j + l = 3 * (2 * l * n + j) + l := by ring
      omega
    · rw [Nat.ModEq]
      have : 6 * l * n + 3 * j + l = l * (6 * n + 1) + 3 * j := by ring
      rw [this, Nat.mul_add_mod]

end BringmannLovejoyAndCorollaries

end Papers.arxiv_2610_20135
