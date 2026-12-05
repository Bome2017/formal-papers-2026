module
/- Source paper attribution (adapted work):
   Adapted from: Mario DeFranco, "On recurrence relations arising from NRS(2)
   applied to a cubic polynomial", arXiv:2602.12494 (v1),
   https://arxiv.org/abs/2602.12494. Copyright (c) 2026 Mario DeFranco,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization; no endorsement by the original author is implied.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2602_12494.CubicRecurrenceDefs

/-!
# Recurrence Relations from NRS(2) Applied to a Cubic Polynomial

This module proves the main theorems of Section 2 of Mario DeFranco, *On recurrence relations
arising from NRS(2) applied to a cubic polynomial* (`arXiv:2602.12494v1`), under standard Lean
axioms, building on the definitions in `Papers.arxiv_2602_12494.CubicRecurrenceDefs`.

We establish the exact $u_3$-degree formulas for the modified polynomial error recurrences, the
modified leading coefficient recurrences and their two-sequence reduction, homogeneity in
$(u_1, u_2)$, and the rational error-fraction identities over arbitrary fields as well as
unconditionally over the universal fraction field $\mathrm{Frac}(\mathbb{Z}[u_1, u_2, u_3])$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2602_12494`:

- **$u_3$-degrees, nonvanishing, leading coefficient recurrences, and homogeneity**:
  - `nrs2ErrModNegOne_natDegree`, `nrs2ErrModZero_natDegree`, `nrs2ErrModOne_natDegree`,
    `nrs2ErrModNegOne_degree`, `nrs2ErrModZero_degree`, `nrs2ErrModOne_degree`,
    `nrs2ErrModNegOne_map_complex_natDegree`, `nrs2ErrModZero_map_complex_natDegree`,
    `nrs2ErrModOne_map_complex_natDegree`, `nrs2ErrModNegOne_map_complex_degree`,
    `nrs2ErrModZero_map_complex_degree`, `nrs2ErrModOne_map_complex_degree`.
  - `eval_one_zero_nrs2ErrLeadZero`, `eval_one_zero_nrs2ErrLeadOne`,
    `eval_one_zero_nrs2ErrLeadNegOne`, `nrs2ErrLeadZero_ne_zero`, `nrs2ErrLeadOne_ne_zero`,
    `nrs2ErrLeadNegOne_ne_zero`, `nrs2ErrModZero_ne_zero`, `nrs2ErrModOne_ne_zero`,
    `nrs2ErrModNegOne_ne_zero`, `nrs2ErrModNegOne_map_complex_ne_zero`,
    `nrs2ErrModZero_map_complex_ne_zero`, `nrs2ErrModOne_map_complex_ne_zero`.
  - `nrs2ErrLeadZero_zero`, `nrs2ErrLeadOne_zero`, `nrs2ErrLeadNegOne_zero`,
    `nrs2ErrLeadZero_succ_mlcr`, `nrs2ErrLeadOne_succ_mlcr`, `nrs2ErrLeadNegOne_succ_mlcr`,
    `nrs2ErrLeadNegOne_eq_nrs2ErrLeadOne`, `nrs2ErrLeadZero_succ`, `nrs2ErrLeadOne_succ`,
    `isHomogeneous_nrs2ErrLeadZero`, `isHomogeneous_nrs2ErrLeadOne`,
    `isHomogeneous_nrs2ErrLeadNegOne`.
- **NRS(2) error fraction identities and universal instantiation**:
  - `nrs2ErrOrigNegOne_ne_zero`, `nrs2Iter_err_zero`, `nrs2Iter_err_one`,
    `aeval_nrs2ErrOrigNegOne_succ_mul`, `nrs2Jacobian_det_ne_zero`,
    `nrs2Iter_err_zero_fractionRing`, `nrs2Iter_err_one_fractionRing`,
    `isUnit_nrs2Jacobian_det_fractionRing`.

## Source correspondence

- Section 2 (`\label{rr}`, `lines 98–226` of `NRS_m=2_deg_3_leading_coeff-2.tex`):
  - Error fraction relations (`\label{errfrac 0}`, `lines 98–102`):
    `nrs2Iter_err_zero`, `nrs2Iter_err_one`, `nrs2Iter_err_zero_fractionRing`,
    `nrs2Iter_err_one_fractionRing`.
  - Lemma 1 (`\label{l u3 deg}`, `lines 177–187`): `nrs2ErrModNegOne_natDegree`,
    `nrs2ErrModZero_natDegree`, `nrs2ErrModOne_natDegree`.
  - Modified leading coefficient relations (`\label{mlcr}`, `lines 189–205`):
    `nrs2ErrLeadZero_succ_mlcr`, `nrs2ErrLeadOne_succ_mlcr`, `nrs2ErrLeadNegOne_succ_mlcr`.
  - Lemma 2 (`\label{l mlcre}`, `lines 207–225`):
    `nrs2ErrLeadNegOne_eq_nrs2ErrLeadOne`, `nrs2ErrLeadZero_succ`, `nrs2ErrLeadOne_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12494

open MvPolynomial

/-! ### Degrees in $u_3$, Modified Leading Coefficient Relations, and Homogeneity -/

private lemma coeff_mul_of_natDegree_le {R : Type*} [CommRing R] {p q : Polynomial R} {dp dq : ℕ}
    (hp : p.natDegree ≤ dp) (hq : q.natDegree ≤ dq) :
    (p * q).coeff (dp + dq) = p.coeff dp * q.coeff dq := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (dp, dq)]
  · intro b hb hne
    rw [Finset.mem_antidiagonal] at hb
    rcases lt_or_ge dp b.1 with h1 | h1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1), zero_mul]
    · have hb1 : b.1 ≠ dp ∨ b.2 ≠ dq := by
        by_cases h : b.1 = dp
        · right; intro h2; exact hne (Prod.ext h h2)
        · exact Or.inl h
      have h2 : dq < b.2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h2), mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))

private lemma nd_add {R : Type*} [Semiring R] {p q : Polynomial R} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) : (p + q).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans (max_le hp hq)

private lemma nd_sub {R : Type*} [Ring R] {p q : Polynomial R} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) : (p - q).natDegree ≤ d :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le hp hq)

private lemma nd_mul {R : Type*} [Semiring R] {p q : Polynomial R} {dp dq d : ℕ}
    (hp : p.natDegree ≤ dp) (hq : q.natDegree ≤ dq) (hd : dp + dq ≤ d) :
    (p * q).natDegree ≤ d :=
  (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq)).trans hd

private lemma nd_mul_C {R : Type*} [Semiring R] {p : Polynomial R} (a : R) {d : ℕ}
    (hp : p.natDegree ≤ d) : (p * Polynomial.C a).natDegree ≤ d :=
  nd_mul hp (Polynomial.natDegree_C a).le (Nat.add_zero d).le

private lemma nd_mul_X_pow {R : Type*} [Semiring R] {p : Polynomial R} (k : ℕ) {dp d : ℕ}
    (hp : p.natDegree ≤ dp) (hd : dp + k ≤ d) : (p * Polynomial.X ^ k).natDegree ≤ d :=
  nd_mul hp (Polynomial.natDegree_X_pow_le k) hd

private lemma nd_mul_X {R : Type*} [Semiring R] {p : Polynomial R} {dp d : ℕ}
    (hp : p.natDegree ≤ dp) (hd : dp + 1 ≤ d) : (p * Polynomial.X).natDegree ≤ d :=
  nd_mul hp Polynomial.natDegree_X_le hd

private lemma natDegree_and_lead_of_le_and_coeff {R : Type*} [Semiring R] {p : Polynomial R}
    (d : ℕ) (hle : p.natDegree ≤ d) (hcoeff : p.coeff d ≠ 0) :
    p.natDegree = d ∧ p.leadingCoeff = p.coeff d := by
  have hd : p.natDegree = d := le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff)
  exact ⟨hd, by rw [Polynomial.leadingCoeff, hd]⟩

private lemma two_pow_le_three_pow (n : ℕ) : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by decide) n

private lemma three_pow_pos_aux (n : ℕ) : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)

private lemma nrs2ErrModNegOne_step (n : ℕ)
    (hd0 : (nrs2ErrModZero n).natDegree = 2 * (3 ^ n - 2 ^ n))
    (hd1 : (nrs2ErrModOne n).natDegree = 2 * (3 ^ n - 2 ^ n))
    (hdm1 : (nrs2ErrModNegOne n).natDegree = 2 * 3 ^ n - 1)
    (hev0 : eval ![1, 0] (nrs2ErrLeadZero n) = 1)
    (hev1 : eval ![1, 0] (nrs2ErrLeadOne n) = 1)
    (hevm1 : eval ![1, 0] (nrs2ErrLeadNegOne n) = 1) :
    (nrs2ErrModNegOne (n + 1)).natDegree = 2 * 3 ^ (n + 1) - 1 ∧
      nrs2ErrLeadNegOne (n + 1) =
        nrs2ErrLeadNegOne n *
          (X 0 * X 1 * (nrs2ErrLeadNegOne n ^ 2 - nrs2ErrLeadNegOne n * nrs2ErrLeadOne n) +
            2 * nrs2ErrLeadZero n ^ 2 -
            (X 0 + X 1) * nrs2ErrLeadZero n * nrs2ErrLeadNegOne n) ∧
      eval ![1, 0] (nrs2ErrLeadNegOne (n + 1)) = 1 := by
  set e₀ := nrs2ErrModZero n; set e₁ := nrs2ErrModOne n; set eₘ₁ := nrs2ErrModNegOne n
  set l₀ := nrs2ErrLeadZero n; set l₁ := nrs2ErrLeadOne n; set lₘ₁ := nrs2ErrLeadNegOne n
  set d₀ := 2 * (3 ^ n - 2 ^ n); set dₘ₁ := 2 * 3 ^ n - 1; set q := 2 ^ (1 + n)
  have h2le3 : 2 ^ n ≤ 3 ^ n := two_pow_le_three_pow n
  have h3pos : 1 ≤ 3 ^ n := three_pow_pos_aux n
  have hq_eq : q = 2 * 2 ^ n := by simp only [q, Nat.add_comm 1 n, pow_succ]; ring
  have hc0 : e₀.coeff d₀ = l₀ := by rw [← hd0, ← Polynomial.leadingCoeff, ← nrs2ErrLeadZero_def]
  have hc1 : e₁.coeff d₀ = l₁ := by rw [← hd1, ← Polynomial.leadingCoeff, ← nrs2ErrLeadOne_def]
  have hcm1 : eₘ₁.coeff dₘ₁ = lₘ₁ := by
    rw [← hdm1, ← Polynomial.leadingCoeff, ← nrs2ErrLeadNegOne_def]
  have h_m1_0 : (eₘ₁ * e₀).natDegree ≤ dₘ₁ + d₀ := nd_mul hdm1.le hd0.le le_rfl
  have h_m1_1 : (eₘ₁ * e₁).natDegree ≤ dₘ₁ + d₀ := nd_mul hdm1.le hd1.le le_rfl
  have h_0_0 : (e₀ ^ 2).natDegree ≤ d₀ + d₀ := by rw [sq]; exact nd_mul hd0.le hd0.le le_rfl
  set E := (dₘ₁ + dₘ₁) + 2
  have hq2_eq : 2 ^ (2 + n) = 2 * q := by rw [show 2 + n = (1 + n) + 1 by omega, pow_succ]; ring
  have hE_2d0 : E = (d₀ + d₀) + 2 ^ (2 + n) := by omega
  have hE_m10 : E = (dₘ₁ + d₀) + (1 + q) := by omega
  have h_sq : (eₘ₁ ^ 2).natDegree ≤ dₘ₁ + dₘ₁ := by rw [sq]; exact nd_mul hdm1.le hdm1.le le_rfl
  have h_t2 : (eₘ₁ ^ 2 * Polynomial.C (X 0 + X 1) * Polynomial.X).natDegree ≤ dₘ₁ + dₘ₁ + 1 :=
    nd_mul_X (nd_mul_C _ h_sq) le_rfl
  have h_t4 : (3 * eₘ₁ * e₀ * Polynomial.X ^ q).natDegree ≤ dₘ₁ + d₀ + q := by
    have h3m : (3 * eₘ₁).natDegree ≤ dₘ₁ := by
      rw [show (3 : Polynomial (MvPolynomial (Fin 2) ℤ)) = Polynomial.C 3 from rfl]
      exact nd_mul (Polynomial.natDegree_C _).le hdm1.le (Nat.zero_add dₘ₁).le
    exact nd_mul_X_pow q (nd_mul h3m hd0.le le_rfl) le_rfl
  have h_2e0 : (2 * e₀ ^ 2).natDegree ≤ d₀ + d₀ := by
    rw [show (2 : Polynomial (MvPolynomial (Fin 2) ℤ)) = Polynomial.C 2 from rfl]
    exact nd_mul (Polynomial.natDegree_C _).le h_0_0 (Nat.zero_add _).le
  set Pₘ₁ := eₘ₁ ^ 2 - eₘ₁ ^ 2 * Polynomial.C (X 0 + X 1) * Polynomial.X +
    eₘ₁ ^ 2 * Polynomial.C (X 0 * X 1) * Polynomial.X ^ 2 +
    3 * eₘ₁ * e₀ * Polynomial.X ^ q + 2 * e₀ ^ 2 * Polynomial.X ^ (2 ^ (2 + n)) -
    eₘ₁ * e₀ * Polynomial.C (X 0 + X 1) * Polynomial.X ^ (1 + q) -
    eₘ₁ * e₁ * Polynomial.C (X 0 * X 1) * Polynomial.X ^ (1 + q)
  have hPm1_le : Pₘ₁.natDegree ≤ E := nd_sub (nd_sub (nd_add (nd_add (nd_add
    (nd_sub (h_sq.trans (by omega)) (h_t2.trans (by omega)))
    (nd_mul_X_pow 2 (nd_mul_C _ h_sq) le_rfl))
    (h_t4.trans (by omega)))
    (nd_mul_X_pow _ h_2e0 hE_2d0.symm.le))
    (nd_mul_X_pow _ (nd_mul_C _ h_m1_0) hE_m10.symm.le))
    (nd_mul_X_pow _ (nd_mul_C _ h_m1_1) hE_m10.symm.le)
  have hPm1_coeff :
      Pₘ₁.coeff E = X 0 * X 1 * (lₘ₁ ^ 2 - lₘ₁ * l₁) + 2 * l₀ ^ 2 - (X 0 + X 1) * l₀ * lₘ₁ := by
    simp only [Pₘ₁, Polynomial.coeff_add, Polynomial.coeff_sub]
    have ht3 : (eₘ₁ ^ 2 * Polynomial.C (X 0 * X 1) * Polynomial.X ^ 2).coeff E =
        X 0 * X 1 * lₘ₁ ^ 2 := by
      rw [show E = (dₘ₁ + dₘ₁) + 2 by rfl, Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_C,
        sq, coeff_mul_of_natDegree_le hdm1.le hdm1.le, hcm1]; ring
    have ht5 : (2 * e₀ ^ 2 * Polynomial.X ^ (2 ^ (2 + n))).coeff E = 2 * l₀ ^ 2 := by
      rw [hE_2d0, Polynomial.coeff_mul_X_pow,
        show (2 : Polynomial (MvPolynomial (Fin 2) ℤ)) = Polynomial.C 2 from rfl,
        Polynomial.coeff_C_mul, sq, coeff_mul_of_natDegree_le hd0.le hd0.le, hc0]; ring
    have ht6 : (eₘ₁ * e₀ * Polynomial.C (X 0 + X 1) * Polynomial.X ^ (1 + q)).coeff E =
        (X 0 + X 1) * l₀ * lₘ₁ := by
      rw [hE_m10, Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_C,
        coeff_mul_of_natDegree_le hdm1.le hd0.le, hcm1, hc0]; ring
    have ht7 : (eₘ₁ * e₁ * Polynomial.C (X 0 * X 1) * Polynomial.X ^ (1 + q)).coeff E =
        X 0 * X 1 * lₘ₁ * l₁ := by
      rw [hE_m10, Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_C,
        coeff_mul_of_natDegree_le hdm1.le hd1.le, hcm1, hc1]; ring
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h_sq.trans_lt (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (h_t2.trans_lt (by omega)), ht3,
      Polynomial.coeff_eq_zero_of_natDegree_lt (h_t4.trans_lt (by omega)), ht5, ht6, ht7]
    ring
  have hdm1_s : dₘ₁ + E = 2 * 3 ^ (n + 1) - 1 := by
    have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega
  have hem1_s_le : (nrs2ErrModNegOne (n + 1)).natDegree ≤ 2 * 3 ^ (n + 1) - 1 := by
    rw [nrs2ErrModNegOne_succ]; exact nd_mul hdm1.le hPm1_le hdm1_s.le
  have hem1_s_c : (nrs2ErrModNegOne (n + 1)).coeff (2 * 3 ^ (n + 1) - 1) =
      lₘ₁ * (X 0 * X 1 * (lₘ₁ ^ 2 - lₘ₁ * l₁) + 2 * l₀ ^ 2 - (X 0 + X 1) * l₀ * lₘ₁) := by
    rw [nrs2ErrModNegOne_succ, ← hdm1_s, coeff_mul_of_natDegree_le hdm1.le hPm1_le, hcm1,
      hPm1_coeff]
  have hevm1_s : eval ![1, 0]
      (lₘ₁ * (X 0 * X 1 * (lₘ₁ ^ 2 - lₘ₁ * l₁) + 2 * l₀ ^ 2 - (X 0 + X 1) * l₀ * lₘ₁)) = 1 := by
    simp [hev0, hev1, hevm1]
  have hm1_res := natDegree_and_lead_of_le_and_coeff _ hem1_s_le
    (by rw [hem1_s_c]; intro h; have := congr_arg (eval ![1, 0]) h; simp [hevm1_s] at this)
  have hlead_eq : nrs2ErrLeadNegOne (n + 1) =
      lₘ₁ * (X 0 * X 1 * (lₘ₁ ^ 2 - lₘ₁ * l₁) + 2 * l₀ ^ 2 - (X 0 + X 1) * l₀ * lₘ₁) := by
    rw [nrs2ErrLeadNegOne_def, hm1_res.2, hem1_s_c]
  exact ⟨hm1_res.1, hlead_eq, by rw [hlead_eq, hevm1_s]⟩

private theorem nrs2ErrMod_deg_and_lead_all (n : ℕ) :
    ((nrs2ErrModZero n).natDegree = 2 * (3 ^ n - 2 ^ n) ∧
      (nrs2ErrModOne n).natDegree = 2 * (3 ^ n - 2 ^ n) ∧
      (nrs2ErrModNegOne n).natDegree = 2 * 3 ^ n - 1) ∧
    (eval ![1, 0] (nrs2ErrLeadZero n) = 1 ∧
      eval ![1, 0] (nrs2ErrLeadOne n) = 1 ∧
      eval ![1, 0] (nrs2ErrLeadNegOne n) = 1) ∧
    (∀ k < n,
      nrs2ErrLeadZero (k + 1) =
          (nrs2ErrLeadZero k ^ 2 - X 0 * X 1 * nrs2ErrLeadNegOne k * nrs2ErrLeadOne k) *
            nrs2ErrLeadZero k ∧
        nrs2ErrLeadOne (k + 1) =
          nrs2ErrLeadZero k ^ 2 * (nrs2ErrLeadNegOne k + nrs2ErrLeadOne k) -
            (X 0 + X 1) * nrs2ErrLeadNegOne k * nrs2ErrLeadOne k * nrs2ErrLeadZero k ∧
        nrs2ErrLeadNegOne (k + 1) =
          nrs2ErrLeadNegOne k *
            (X 0 * X 1 * (nrs2ErrLeadNegOne k ^ 2 - nrs2ErrLeadNegOne k * nrs2ErrLeadOne k) +
              2 * nrs2ErrLeadZero k ^ 2 -
              (X 0 + X 1) * nrs2ErrLeadZero k * nrs2ErrLeadNegOne k)) := by
  induction n with
  | zero =>
    have hc1 : (1 + Polynomial.X * Polynomial.C (X 0 + X 1 : MvPolynomial (Fin 2) ℤ)).coeff 1 =
        X 0 + X 1 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_one, mul_comm, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_one, mul_one]
      simp
    have h1_ne : (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
      intro h; have := congr_arg (eval ![1, 0]) h; simp at this
    have hm1 := natDegree_and_lead_of_le_and_coeff 1
      (nd_add (Polynomial.natDegree_one.le.trans (Nat.zero_le 1))
        (nd_mul Polynomial.natDegree_X_le (Polynomial.natDegree_C _).le (by omega)))
      (by rw [hc1]; exact h1_ne)
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun _ hk ↦ by omega⟩
    · rw [nrs2ErrModZero_zero, Polynomial.natDegree_C]; rfl
    · rw [nrs2ErrModOne_zero, Polynomial.natDegree_C]; rfl
    · simpa [nrs2ErrModNegOne_zero] using hm1.1
    · rw [nrs2ErrLeadZero_def, nrs2ErrModZero_zero, Polynomial.leadingCoeff_C]; simp
    · rw [nrs2ErrLeadOne_def, nrs2ErrModOne_zero, Polynomial.leadingCoeff_C]; simp
    · rw [nrs2ErrLeadNegOne_def, nrs2ErrModNegOne_zero, hm1.2, hc1]; simp
  | succ n ih =>
    obtain ⟨⟨hd0, hd1, hdm1⟩, ⟨hev0, hev1, hevm1⟩, hrec⟩ := ih
    obtain ⟨hm1_deg, hm1_lead, hevm1_s⟩ :=
      nrs2ErrModNegOne_step n hd0 hd1 hdm1 hev0 hev1 hevm1
    set e₀ := nrs2ErrModZero n; set e₁ := nrs2ErrModOne n; set eₘ₁ := nrs2ErrModNegOne n
    set l₀ := nrs2ErrLeadZero n; set l₁ := nrs2ErrLeadOne n; set lₘ₁ := nrs2ErrLeadNegOne n
    set d₀ := 2 * (3 ^ n - 2 ^ n); set dₘ₁ := 2 * 3 ^ n - 1; set q := 2 ^ (1 + n)
    have h2le3 : 2 ^ n ≤ 3 ^ n := two_pow_le_three_pow n
    have h3pos : 1 ≤ 3 ^ n := three_pow_pos_aux n
    have hq_eq : q = 2 * 2 ^ n := by simp only [q, Nat.add_comm 1 n, pow_succ]; ring
    have hc0 : e₀.coeff d₀ = l₀ := by rw [← hd0, ← Polynomial.leadingCoeff, ← nrs2ErrLeadZero_def]
    have hc1 : e₁.coeff d₀ = l₁ := by rw [← hd1, ← Polynomial.leadingCoeff, ← nrs2ErrLeadOne_def]
    have hcm1 : eₘ₁.coeff dₘ₁ = lₘ₁ := by
      rw [← hdm1, ← Polynomial.leadingCoeff, ← nrs2ErrLeadNegOne_def]
    set D := dₘ₁ + d₀ + 1
    have hD_eq : D = (d₀ + d₀) + q := by omega
    have h_m1_0 : (eₘ₁ * e₀).natDegree ≤ dₘ₁ + d₀ := nd_mul hdm1.le hd0.le le_rfl
    have h_m1_1 : (eₘ₁ * e₁).natDegree ≤ dₘ₁ + d₀ := nd_mul hdm1.le hd1.le le_rfl
    have h_0_0 : (e₀ ^ 2).natDegree ≤ d₀ + d₀ := by rw [sq]; exact nd_mul hd0.le hd0.le le_rfl
    have h_0_1 : (e₀ * e₁).natDegree ≤ d₀ + d₀ := nd_mul hd0.le hd1.le le_rfl
    set P₀ := eₘ₁ * e₀ - eₘ₁ * e₁ * Polynomial.C (X 0 * X 1) * Polynomial.X +
      e₀ ^ 2 * Polynomial.X ^ q
    have hP0_le : P₀.natDegree ≤ D := nd_add
      (nd_sub (h_m1_0.trans (by omega)) (nd_mul_X (nd_mul_C _ h_m1_1) le_rfl))
      (nd_mul_X_pow q h_0_0 hD_eq.symm.le)
    have hP0_coeff : P₀.coeff D = l₀ ^ 2 - X 0 * X 1 * lₘ₁ * l₁ := by
      simp only [P₀, Polynomial.coeff_add, Polynomial.coeff_sub]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h_m1_0.trans_lt (by omega)),
        show D = (dₘ₁ + d₀) + 1 by rfl, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
        coeff_mul_of_natDegree_le hdm1.le hd1.le, hcm1, hc1, ← show D = (dₘ₁ + d₀) + 1 by rfl,
        hD_eq, Polynomial.coeff_mul_X_pow, sq, coeff_mul_of_natDegree_le hd0.le hd0.le, hc0]
      ring
    have hd0_s : d₀ + D = 2 * (3 ^ (n + 1) - 2 ^ (n + 1)) := by
      have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring)
      have : 2 ^ (n + 1) = 2 * 2 ^ n := (by ring)
      omega
    have he0_s_le : (nrs2ErrModZero (n + 1)).natDegree ≤ 2 * (3 ^ (n + 1) - 2 ^ (n + 1)) := by
      rw [nrs2ErrModZero_succ]; exact nd_mul hd0.le hP0_le hd0_s.le
    have he0_s_c : (nrs2ErrModZero (n + 1)).coeff (2 * (3 ^ (n + 1) - 2 ^ (n + 1))) =
        (l₀ ^ 2 - X 0 * X 1 * lₘ₁ * l₁) * l₀ := by
      rw [nrs2ErrModZero_succ, ← hd0_s, coeff_mul_of_natDegree_le hd0.le hP0_le, hc0, hP0_coeff,
        mul_comm]
    have hev0_s : eval ![1, 0] ((l₀ ^ 2 - X 0 * X 1 * lₘ₁ * l₁) * l₀) = 1 := by
      simp [hev0, hev1, hevm1]
    have h0_res := natDegree_and_lead_of_le_and_coeff _ he0_s_le
      (by rw [he0_s_c]; intro h; have := congr_arg (eval ![1, 0]) h; simp [hev0_s] at this)
    set P₁ := eₘ₁ * e₁ + eₘ₁ * e₀ * Polynomial.X -
      eₘ₁ * e₁ * Polynomial.C (X 0 + X 1) * Polynomial.X + e₀ * e₁ * Polynomial.X ^ q
    have hP1_le : P₁.natDegree ≤ D := nd_add
      (nd_sub (nd_add (h_m1_1.trans (by omega)) (nd_mul_X h_m1_0 le_rfl))
        (nd_mul_X (nd_mul_C _ h_m1_1) le_rfl))
      (nd_mul_X_pow q h_0_1 hD_eq.symm.le)
    have hP1_coeff : P₁.coeff D = lₘ₁ * l₀ - (X 0 + X 1) * lₘ₁ * l₁ + l₀ * l₁ := by
      simp only [P₁, Polynomial.coeff_add, Polynomial.coeff_sub]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h_m1_1.trans_lt (by omega)),
        show D = (dₘ₁ + d₀) + 1 by rfl, Polynomial.coeff_mul_X, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C, coeff_mul_of_natDegree_le hdm1.le hd0.le,
        coeff_mul_of_natDegree_le hdm1.le hd1.le, hcm1, hc0, hc1,
        ← show D = (dₘ₁ + d₀) + 1 by rfl, hD_eq, Polynomial.coeff_mul_X_pow,
        coeff_mul_of_natDegree_le hd0.le hd1.le, hc0, hc1]
      ring
    have he1_s_le : (nrs2ErrModOne (n + 1)).natDegree ≤ 2 * (3 ^ (n + 1) - 2 ^ (n + 1)) := by
      rw [nrs2ErrModOne_succ]; exact nd_mul hd0.le hP1_le hd0_s.le
    have he1_s_c : (nrs2ErrModOne (n + 1)).coeff (2 * (3 ^ (n + 1) - 2 ^ (n + 1))) =
        l₀ ^ 2 * (lₘ₁ + l₁) - (X 0 + X 1) * lₘ₁ * l₁ * l₀ := by
      rw [nrs2ErrModOne_succ, ← hd0_s, coeff_mul_of_natDegree_le hd0.le hP1_le, hc0, hP1_coeff]
      ring
    have hev1_s : eval ![1, 0] (l₀ ^ 2 * (lₘ₁ + l₁) - (X 0 + X 1) * lₘ₁ * l₁ * l₀) = 1 := by
      simp [hev0, hev1, hevm1]
    have h1_res := natDegree_and_lead_of_le_and_coeff _ he1_s_le
      (by rw [he1_s_c]; intro h; have := congr_arg (eval ![1, 0]) h; simp [hev1_s] at this)
    refine ⟨⟨h0_res.1, h1_res.1, hm1_deg⟩, ⟨?_, ?_, hevm1_s⟩, fun k hk ↦ ?_⟩
    · rw [nrs2ErrLeadZero_def, h0_res.2, he0_s_c, hev0_s]
    · rw [nrs2ErrLeadOne_def, h1_res.2, he1_s_c, hev1_s]
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
      · exact ⟨by rw [nrs2ErrLeadZero_def, h0_res.2, he0_s_c],
          by rw [nrs2ErrLeadOne_def, h1_res.2, he1_s_c], hm1_lead⟩
      · exact hrec k hlt

/-- The $u_3$-degree of `nrs2ErrModNegOne n` in $\mathbb{Z}[u_1, u_2][u_3]$ is $2 \cdot 3^n - 1$. -/
@[simp, grind =]
theorem nrs2ErrModNegOne_natDegree (n : ℕ) : (nrs2ErrModNegOne n).natDegree = 2 * 3 ^ n - 1 :=
  (nrs2ErrMod_deg_and_lead_all n).1.2.2

/-- The $u_3$-degree of `nrs2ErrModZero n` in $\mathbb{Z}[u_1, u_2][u_3]$ is $2(3^n - 2^n)$. -/
@[simp, grind =]
theorem nrs2ErrModZero_natDegree (n : ℕ) : (nrs2ErrModZero n).natDegree = 2 * (3 ^ n - 2 ^ n) :=
  (nrs2ErrMod_deg_and_lead_all n).1.1

/-- The $u_3$-degree of `nrs2ErrModOne n` in $\mathbb{Z}[u_1, u_2][u_3]$ is $2(3^n - 2^n)$. -/
@[simp, grind =]
theorem nrs2ErrModOne_natDegree (n : ℕ) : (nrs2ErrModOne n).natDegree = 2 * (3 ^ n - 2 ^ n) :=
  (nrs2ErrMod_deg_and_lead_all n).1.2.1

@[simp, grind =]
theorem eval_one_zero_nrs2ErrLeadZero (n : ℕ) : eval ![1, 0] (nrs2ErrLeadZero n) = 1 :=
  (nrs2ErrMod_deg_and_lead_all n).2.1.1

@[simp, grind =]
theorem eval_one_zero_nrs2ErrLeadOne (n : ℕ) : eval ![1, 0] (nrs2ErrLeadOne n) = 1 :=
  (nrs2ErrMod_deg_and_lead_all n).2.1.2.1

/-- Evaluation of `nrs2ErrLeadNegOne n` at `(1, 0)` equals `1`. -/
@[grind =]
theorem eval_one_zero_nrs2ErrLeadNegOne (n : ℕ) : eval ![1, 0] (nrs2ErrLeadNegOne n) = 1 :=
  (nrs2ErrMod_deg_and_lead_all n).2.1.2.2

/-- For every $n \in \mathbb{N}$, `nrs2ErrLeadZero n` is nonzero in $\mathbb{Z}[u_1, u_2]$. -/
theorem nrs2ErrLeadZero_ne_zero (n : ℕ) : nrs2ErrLeadZero n ≠ 0 := by
  intro h; have := congr_arg (eval ![1, 0]) h; simp at this

/-- For every $n \in \mathbb{N}$, `nrs2ErrLeadOne n` is nonzero in $\mathbb{Z}[u_1, u_2]$. -/
theorem nrs2ErrLeadOne_ne_zero (n : ℕ) : nrs2ErrLeadOne n ≠ 0 := by
  intro h; have := congr_arg (eval ![1, 0]) h; simp at this

/-- For every $n \in \mathbb{N}$, `nrs2ErrLeadNegOne n` is nonzero in $\mathbb{Z}[u_1, u_2]$. -/
theorem nrs2ErrLeadNegOne_ne_zero (n : ℕ) : nrs2ErrLeadNegOne n ≠ 0 := by
  intro h; have := congr_arg (eval ![1, 0]) h; simp [eval_one_zero_nrs2ErrLeadNegOne] at this

/-- For every $n \in \mathbb{N}$, `nrs2ErrModZero n` is nonzero in $\mathbb{Z}[u_1, u_2][u_3]$. -/
theorem nrs2ErrModZero_ne_zero (n : ℕ) : nrs2ErrModZero n ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mp (nrs2ErrLeadZero_def n ▸ nrs2ErrLeadZero_ne_zero n)

/-- For every $n \in \mathbb{N}$, `nrs2ErrModOne n` is nonzero in $\mathbb{Z}[u_1, u_2][u_3]$. -/
theorem nrs2ErrModOne_ne_zero (n : ℕ) : nrs2ErrModOne n ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mp (nrs2ErrLeadOne_def n ▸ nrs2ErrLeadOne_ne_zero n)

/-- For every $n \in \mathbb{N}$, `nrs2ErrModNegOne n` is nonzero in
$\mathbb{Z}[u_1, u_2][u_3]$. -/
theorem nrs2ErrModNegOne_ne_zero (n : ℕ) : nrs2ErrModNegOne n ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mp (nrs2ErrLeadNegOne_def n ▸ nrs2ErrLeadNegOne_ne_zero n)

/-- Exact `WithBot ℕ` $u_3$-degree of `nrs2ErrModNegOne n`. -/
@[simp, grind =]
theorem nrs2ErrModNegOne_degree (n : ℕ) :
    (nrs2ErrModNegOne n).degree = ((2 * 3 ^ n - 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (nrs2ErrModNegOne_ne_zero n), nrs2ErrModNegOne_natDegree]

/-- Exact `WithBot ℕ` $u_3$-degree of `nrs2ErrModZero n`. -/
@[simp, grind =]
theorem nrs2ErrModZero_degree (n : ℕ) :
    (nrs2ErrModZero n).degree = ((2 * (3 ^ n - 2 ^ n) : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (nrs2ErrModZero_ne_zero n), nrs2ErrModZero_natDegree]

/-- Exact `WithBot ℕ` $u_3$-degree of `nrs2ErrModOne n`. -/
@[simp, grind =]
theorem nrs2ErrModOne_degree (n : ℕ) :
    (nrs2ErrModOne n).degree = ((2 * (3 ^ n - 2 ^ n) : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (nrs2ErrModOne_ne_zero n), nrs2ErrModOne_natDegree]

/-- Over $\mathbb{C}[u_1, u_2][u_3]$, the mapped polynomial `nrs2ErrModNegOne n` is nonzero. -/
theorem nrs2ErrModNegOne_map_complex_ne_zero (n : ℕ) :
    (nrs2ErrModNegOne n).map (MvPolynomial.map (Int.castRingHom ℂ)) ≠ 0 :=
  (Polynomial.map_ne_zero_iff (map_injective _ Int.cast_injective)).mpr (nrs2ErrModNegOne_ne_zero n)

/-- Over $\mathbb{C}[u_1, u_2][u_3]$, the mapped polynomial `nrs2ErrModZero n` is nonzero. -/
theorem nrs2ErrModZero_map_complex_ne_zero (n : ℕ) :
    (nrs2ErrModZero n).map (MvPolynomial.map (Int.castRingHom ℂ)) ≠ 0 :=
  (Polynomial.map_ne_zero_iff (map_injective _ Int.cast_injective)).mpr (nrs2ErrModZero_ne_zero n)

/-- Over $\mathbb{C}[u_1, u_2][u_3]$, the mapped polynomial `nrs2ErrModOne n` is nonzero. -/
theorem nrs2ErrModOne_map_complex_ne_zero (n : ℕ) :
    (nrs2ErrModOne n).map (MvPolynomial.map (Int.castRingHom ℂ)) ≠ 0 :=
  (Polynomial.map_ne_zero_iff (map_injective _ Int.cast_injective)).mpr (nrs2ErrModOne_ne_zero n)

/-- Over $\mathbb{C}[u_1, u_2][u_3]$, the $u_3$-degree of `nrs2ErrModNegOne n` is
$2 \cdot 3^n - 1$. -/
@[simp, grind =]
theorem nrs2ErrModNegOne_map_complex_natDegree (n : ℕ) :
    ((nrs2ErrModNegOne n).map (MvPolynomial.map (Int.castRingHom ℂ))).natDegree =
      2 * 3 ^ n - 1 := by
  rw [Polynomial.natDegree_map_eq_of_injective (map_injective _ Int.cast_injective),
    nrs2ErrModNegOne_natDegree]

/-- Over $\mathbb{C}[u_1, u_2][u_3]$, the $u_3$-degree of `nrs2ErrModZero n` is
$2(3^n - 2^n)$. -/
@[simp, grind =]
theorem nrs2ErrModZero_map_complex_natDegree (n : ℕ) :
    ((nrs2ErrModZero n).map (MvPolynomial.map (Int.castRingHom ℂ))).natDegree =
      2 * (3 ^ n - 2 ^ n) := by
  rw [Polynomial.natDegree_map_eq_of_injective (map_injective _ Int.cast_injective),
    nrs2ErrModZero_natDegree]

/-- Over $\mathbb{C}[u_1, u_2][u_3]$, the $u_3$-degree of `nrs2ErrModOne n` is
$2(3^n - 2^n)$. -/
@[simp, grind =]
theorem nrs2ErrModOne_map_complex_natDegree (n : ℕ) :
    ((nrs2ErrModOne n).map (MvPolynomial.map (Int.castRingHom ℂ))).natDegree =
      2 * (3 ^ n - 2 ^ n) := by
  rw [Polynomial.natDegree_map_eq_of_injective (map_injective _ Int.cast_injective),
    nrs2ErrModOne_natDegree]

/-- Over $\mathbb{C}[u_1, u_2][u_3]$, the `WithBot ℕ` $u_3$-degree of `nrs2ErrModNegOne n` is
$2 \cdot 3^n - 1$. -/
@[simp, grind =]
theorem nrs2ErrModNegOne_map_complex_degree (n : ℕ) :
    ((nrs2ErrModNegOne n).map (MvPolynomial.map (Int.castRingHom ℂ))).degree =
      ((2 * 3 ^ n - 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_map_eq_of_injective (map_injective _ Int.cast_injective),
    nrs2ErrModNegOne_degree]

/-- Over $\mathbb{C}[u_1, u_2][u_3]$, the `WithBot ℕ` $u_3$-degree of `nrs2ErrModZero n` is
$2(3^n - 2^n)$. -/
@[simp, grind =]
theorem nrs2ErrModZero_map_complex_degree (n : ℕ) :
    ((nrs2ErrModZero n).map (MvPolynomial.map (Int.castRingHom ℂ))).degree =
      ((2 * (3 ^ n - 2 ^ n) : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_map_eq_of_injective (map_injective _ Int.cast_injective),
    nrs2ErrModZero_degree]

/-- Over $\mathbb{C}[u_1, u_2][u_3]$, the `WithBot ℕ` $u_3$-degree of `nrs2ErrModOne n` is
$2(3^n - 2^n)$. -/
@[simp, grind =]
theorem nrs2ErrModOne_map_complex_degree (n : ℕ) :
    ((nrs2ErrModOne n).map (MvPolynomial.map (Int.castRingHom ℂ))).degree =
      ((2 * (3 ^ n - 2 ^ n) : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_map_eq_of_injective (map_injective _ Int.cast_injective),
    nrs2ErrModOne_degree]

/-- Initial value $\mathrm{err}_0(0, 0) = u_1^2 + u_1 u_2 + u_2^2$ of `nrs2ErrLeadZero`. -/
@[simp, grind =]
theorem nrs2ErrLeadZero_zero : nrs2ErrLeadZero 0 = X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 := by
  rw [nrs2ErrLeadZero_def, nrs2ErrModZero_zero, Polynomial.leadingCoeff_C]

/-- Initial value $\mathrm{err}_0(0, 1) = u_1 + u_2$ of `nrs2ErrLeadOne`. -/
@[simp, grind =]
theorem nrs2ErrLeadOne_zero : nrs2ErrLeadOne 0 = X 0 + X 1 := by
  rw [nrs2ErrLeadOne_def, nrs2ErrModOne_zero, Polynomial.leadingCoeff_C]

/-- Initial value $\mathrm{err}_0(0, -1) = u_1 + u_2$ of `nrs2ErrLeadNegOne`. -/
theorem nrs2ErrLeadNegOne_zero : nrs2ErrLeadNegOne 0 = X 0 + X 1 := by
  rw [nrs2ErrLeadNegOne_def, Polynomial.leadingCoeff, nrs2ErrModNegOne_natDegree,
    show 2 * 3 ^ 0 - 1 = 1 by rfl, nrs2ErrModNegOne_zero, Polynomial.coeff_add,
    Polynomial.coeff_one, mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
  simp

/-- Modified leading coefficient recurrence for $\mathrm{err}_0(n + 1, 0)$. -/
theorem nrs2ErrLeadZero_succ_mlcr (n : ℕ) :
    nrs2ErrLeadZero (n + 1) =
      (nrs2ErrLeadZero n ^ 2 - X 0 * X 1 * nrs2ErrLeadNegOne n * nrs2ErrLeadOne n) *
        nrs2ErrLeadZero n :=
  ((nrs2ErrMod_deg_and_lead_all (n + 1)).2.2 n (Nat.lt_succ_self n)).1

/-- Modified leading coefficient recurrence for $\mathrm{err}_0(n + 1, 1)$. -/
theorem nrs2ErrLeadOne_succ_mlcr (n : ℕ) :
    nrs2ErrLeadOne (n + 1) =
      nrs2ErrLeadZero n ^ 2 * (nrs2ErrLeadNegOne n + nrs2ErrLeadOne n) -
        (X 0 + X 1) * nrs2ErrLeadNegOne n * nrs2ErrLeadOne n * nrs2ErrLeadZero n :=
  ((nrs2ErrMod_deg_and_lead_all (n + 1)).2.2 n (Nat.lt_succ_self n)).2.1

/-- Modified leading coefficient recurrence for $\mathrm{err}_0(n + 1, -1)$. -/
theorem nrs2ErrLeadNegOne_succ_mlcr (n : ℕ) :
    nrs2ErrLeadNegOne (n + 1) =
      nrs2ErrLeadNegOne n *
        (X 0 * X 1 * (nrs2ErrLeadNegOne n ^ 2 - nrs2ErrLeadNegOne n * nrs2ErrLeadOne n) +
          2 * nrs2ErrLeadZero n ^ 2 -
          (X 0 + X 1) * nrs2ErrLeadZero n * nrs2ErrLeadNegOne n) :=
  ((nrs2ErrMod_deg_and_lead_all (n + 1)).2.2 n (Nat.lt_succ_self n)).2.2

/-- Equality $\mathrm{err}_0(n, -1) = \mathrm{err}_0(n, 1)$ for all $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem nrs2ErrLeadNegOne_eq_nrs2ErrLeadOne (n : ℕ) :
    nrs2ErrLeadNegOne n = nrs2ErrLeadOne n := by
  induction n with
  | zero => rw [nrs2ErrLeadNegOne_zero, nrs2ErrLeadOne_zero]
  | succ n ih => rw [nrs2ErrLeadNegOne_succ_mlcr, nrs2ErrLeadOne_succ_mlcr, ih]; ring

/-- Reduced leading coefficient recurrence
$\mathrm{err}_0(n + 1, 0) = (\mathrm{err}_0(n, 0)^2 - u_1 u_2 \mathrm{err}_0(n, 1)^2)
\mathrm{err}_0(n, 0)$. -/
@[simp, grind =]
theorem nrs2ErrLeadZero_succ (n : ℕ) :
    nrs2ErrLeadZero (n + 1) =
      (nrs2ErrLeadZero n ^ 2 - X 0 * X 1 * nrs2ErrLeadOne n ^ 2) * nrs2ErrLeadZero n := by
  rw [nrs2ErrLeadZero_succ_mlcr, nrs2ErrLeadNegOne_eq_nrs2ErrLeadOne]; ring

/-- Reduced leading coefficient recurrence
$\mathrm{err}_0(n + 1, 1) = (2 \mathrm{err}_0(n, 0)^2 - (u_1 + u_2)\mathrm{err}_0(n, 1)
\mathrm{err}_0(n, 0))\mathrm{err}_0(n, 1)$. -/
@[simp, grind =]
theorem nrs2ErrLeadOne_succ (n : ℕ) :
    nrs2ErrLeadOne (n + 1) =
      (2 * nrs2ErrLeadZero n ^ 2 - (X 0 + X 1) * nrs2ErrLeadOne n * nrs2ErrLeadZero n) *
        nrs2ErrLeadOne n := by
  rw [nrs2ErrLeadOne_succ_mlcr, nrs2ErrLeadNegOne_eq_nrs2ErrLeadOne]; ring

private theorem isHomogeneous_nrs2ErrLead_pair (n : ℕ) :
    IsHomogeneous (nrs2ErrLeadZero n) (2 * 3 ^ n) ∧
      IsHomogeneous (nrs2ErrLeadOne n) (2 * 3 ^ n - 1) := by
  induction n with
  | zero =>
    simp only [Nat.reducePow, mul_one, Nat.reduceSub, nrs2ErrLeadZero_zero, nrs2ErrLeadOne_zero]
    refine ⟨?_, (isHomogeneous_X ℤ (0 : Fin 2)).add (isHomogeneous_X ℤ (1 : Fin 2))⟩
    have h00 : IsHomogeneous (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) 2 := by
      simpa using (isHomogeneous_X ℤ (0 : Fin 2)).pow 2
    have h01 : IsHomogeneous (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 2 :=
      (isHomogeneous_X ℤ (0 : Fin 2)).mul (isHomogeneous_X ℤ (1 : Fin 2))
    have h11 : IsHomogeneous (X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) 2 := by
      simpa using (isHomogeneous_X ℤ (1 : Fin 2)).pow 2
    exact (h00.add h01).add h11
  | succ n ih =>
    obtain ⟨ih0, ih1⟩ := ih
    set k := 2 * 3 ^ n
    have hk : 1 ≤ k := by have := three_pow_pos_aux n; omega
    have hk_succ : 2 * 3 ^ (n + 1) = 3 * k := by simp only [k]; ring
    have hX0 : IsHomogeneous (X 0 : MvPolynomial (Fin 2) ℤ) 1 := isHomogeneous_X ℤ 0
    have hX1 : IsHomogeneous (X 1 : MvPolynomial (Fin 2) ℤ) 1 := isHomogeneous_X ℤ 1
    have h0_sq : IsHomogeneous (nrs2ErrLeadZero n ^ 2) (2 * k) := by
      simpa [Nat.mul_comm] using ih0.pow 2
    have h1_sq : IsHomogeneous (nrs2ErrLeadOne n ^ 2) (2 * (k - 1)) := by
      simpa [Nat.mul_comm] using ih1.pow 2
    refine ⟨?_, ?_⟩
    · rw [nrs2ErrLeadZero_succ, hk_succ]
      have hterm2 : IsHomogeneous (X 0 * X 1 * nrs2ErrLeadOne n ^ 2) (2 * k) := by
        have h := (hX0.mul hX1).mul h1_sq
        rwa [show 1 + 1 + 2 * (k - 1) = 2 * k by omega] at h
      have hprod := (h0_sq.sub hterm2).mul ih0
      rwa [show 2 * k + k = 3 * k by omega] at hprod
    · rw [nrs2ErrLeadOne_succ, hk_succ]
      have h2_0_sq : IsHomogeneous (2 * nrs2ErrLeadZero n ^ 2) (2 * k) := by
        rw [show (2 : MvPolynomial (Fin 2) ℤ) = C 2 from rfl]
        simpa using (isHomogeneous_C (Fin 2) (2 : ℤ)).mul h0_sq
      have hterm2 : IsHomogeneous ((X 0 + X 1) * nrs2ErrLeadOne n * nrs2ErrLeadZero n) (2 * k) := by
        have h := ((hX0.add hX1).mul ih1).mul ih0
        rwa [show 1 + (k - 1) + k = 2 * k by omega] at h
      have hprod := (h2_0_sq.sub hterm2).mul ih1
      rwa [show 2 * k + (k - 1) = 3 * k - 1 by omega] at hprod

/-- Every `nrs2ErrLeadZero n` is homogeneous of total degree $2 \cdot 3^n$ in $(u_1, u_2)$. -/
theorem isHomogeneous_nrs2ErrLeadZero (n : ℕ) :
    IsHomogeneous (nrs2ErrLeadZero n) (2 * 3 ^ n) :=
  (isHomogeneous_nrs2ErrLead_pair n).1

/-- Every `nrs2ErrLeadOne n` is homogeneous of total degree $2 \cdot 3^n - 1$ in $(u_1, u_2)$. -/
theorem isHomogeneous_nrs2ErrLeadOne (n : ℕ) :
    IsHomogeneous (nrs2ErrLeadOne n) (2 * 3 ^ n - 1) :=
  (isHomogeneous_nrs2ErrLead_pair n).2

/-- Every `nrs2ErrLeadNegOne n` is homogeneous of total degree $2 \cdot 3^n - 1$ in $(u_1, u_2)$. -/
theorem isHomogeneous_nrs2ErrLeadNegOne (n : ℕ) :
    IsHomogeneous (nrs2ErrLeadNegOne n) (2 * 3 ^ n - 1) := by
  rw [nrs2ErrLeadNegOne_eq_nrs2ErrLeadOne]; exact isHomogeneous_nrs2ErrLeadOne n

/-! ### NRS(2) Error Fraction Theorems and Universal Fraction-Ring Instantiation -/

/-- For every $n \in \mathbb{N}$, the denominator polynomial `nrs2ErrOrigNegOne n` is nonzero in
$\mathbb{Z}[u_1, u_2, u_3]$. -/
theorem nrs2ErrOrigNegOne_ne_zero (n : ℕ) : nrs2ErrOrigNegOne n ≠ 0 := by
  intro h
  have hsub : substU (nrs2ErrOrigNegOne n) = 0 := by rw [h, map_zero]
  rw [substU_nrs2ErrOrigNegOne] at hsub
  have hS : (Polynomial.C (X 0 + X 1) + Polynomial.C (X 0 * X 1) * Polynomial.X :
      Polynomial (MvPolynomial (Fin 2) ℤ)) ≠ 0 := by
    intro h0; have hc := congr_arg (fun p ↦ eval ![1, 0] (p.coeff 0)) h0; simp at hc
  have hP : (Polynomial.C (X 0 * X 1) : Polynomial (MvPolynomial (Fin 2) ℤ)) ≠ 0 := by
    intro h0; have hc := congr_arg (fun p ↦ eval ![1, 1] (p.coeff 0)) h0; simp at hc
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hS) (pow_ne_zero _ hP))
    (nrs2ErrModNegOne_ne_zero n) hsub

section ErrorFraction

variable {K : Type*} [Field K]

private lemma aeval_step_algebra {u : Fin 3 → K} {c : Fin 2 → K} {e₀ e₁ eₘ₁ : K}
    (hu01 : u 0 * u 1 ≠ 0) (ha1 : -(u 0 + u 1 + u 2) ≠ 0)
    (ha2 : u 0 * u 1 + u 0 * u 2 + u 1 * u 2 ≠ 0) (hem1 : eₘ₁ ≠ 0)
    (hc0 : (u 0 + u 1) / (u 0 * u 1) - c 0 = e₀ / eₘ₁)
    (hc1 : (u 0 + u 1 + u 2) / (u 0 * u 1) - c 1 = e₁ / eₘ₁) :
    let a₁ := -(u 0 + u 1 + u 2)
    let a₂ := u 0 * u 1 + u 0 * u 2 + u 1 * u 2
    let a₃ := -(u 0 * u 1 * u 2)
    let next_e₀ :=
      -u 0 * u 1 * u 2 ^ 2 * e₀ * eₘ₁ * e₁ +
        u 0 * u 1 * u 2 * (u 0 + u 1 + u 2) * e₀ ^ 2 * eₘ₁ +
        u 0 * u 1 * u 2 ^ 2 * (u 0 + u 1 + u 2) * e₀ ^ 3
    let next_e₁ :=
      u 2 * (u 0 + u 1 + u 2) * (u 0 * u 1 - u 0 * u 2 - u 1 * u 2) * e₀ * e₁ * eₘ₁ +
        u 2 ^ 2 * (u 0 + u 1 + u 2) ^ 2 * e₀ ^ 2 * eₘ₁ +
        u 0 * u 1 * u 2 ^ 2 * (u 0 + u 1 + u 2) * e₀ ^ 2 * e₁
    let next_eₘ₁ :=
      eₘ₁ * ((u 0 - u 2) * (u 1 - u 2) * (u 0 + u 1 + u 2) * eₘ₁ ^ 2 -
        u 0 * u 1 * u 2 ^ 2 * e₁ * eₘ₁ +
        u 2 * (u 0 + u 1 + u 2) * (3 * u 0 * u 1 - u 0 * u 2 - u 1 * u 2) * e₀ * eₘ₁ +
        2 * u 0 * u 1 * u 2 ^ 2 * (u 0 + u 1 + u 2) * e₀ ^ 2)
    let J := nrs2Jacobian 1 a₁ a₂ a₃ (c 0) (c 1)
    next_eₘ₁ * (u 0 * u 1) = -a₁ * a₂ ^ 2 * eₘ₁ ^ 3 * J.det ∧
      (next_eₘ₁ ≠ 0 →
        (u 0 + u 1) / (u 0 * u 1) - nrs2Step 1 a₁ a₂ a₃ c 0 = next_e₀ / next_eₘ₁ ∧
          (u 0 + u 1 + u 2) / (u 0 * u 1) - nrs2Step 1 a₁ a₂ a₃ c 1 =
            next_e₁ / next_eₘ₁) := by
  intro a₁ a₂ a₃ next_e₀ next_e₁ next_eₘ₁ J
  have hu0 : u 0 ≠ 0 := left_ne_zero_of_mul hu01
  have hu1 : u 1 ≠ 0 := right_ne_zero_of_mul hu01
  have ha1' : a₁ ≠ 0 := ha1
  have ha2' : a₂ ≠ 0 := ha2
  have hc0_eq : c 0 = (u 0 + u 1) / (u 0 * u 1) - e₀ / eₘ₁ := by rw [← hc0]; ring
  have hc1_eq : c 1 = (u 0 + u 1 + u 2) / (u 0 * u 1) - e₁ / eₘ₁ := by rw [← hc1]; ring
  have hdet_eq : next_eₘ₁ * (u 0 * u 1) = -a₁ * a₂ ^ 2 * eₘ₁ ^ 3 * J.det := by
    rw [Matrix.det_fin_two]
    simp only [J, nrs2Jacobian_zero_zero, nrs2Jacobian_zero_one,
      nrs2Jacobian_one_zero, nrs2Jacobian_one_one, hc0_eq, hc1_eq]
    field_simp [hu0, hu1, ha1', ha2', hem1]
    simp only [next_eₘ₁, a₁, a₂, a₃]
    ring
  refine ⟨hdet_eq, fun hnext_em1 ↦ ?_⟩
  have hdet_ne : J.det ≠ 0 := fun h0 ↦ mul_ne_zero hnext_em1 hu01 (by rw [hdet_eq, h0, mul_zero])
  set w : Fin 2 → K := ![next_e₀ / next_eₘ₁ - e₀ / eₘ₁, next_e₁ / next_eₘ₁ - e₁ / eₘ₁]
  set v : Fin 2 → K :=
    ![nrs2Aux0 1 a₁ a₂ a₃ (c 0) (c 1), nrs2Aux1 a₁ a₂ a₃ (c 0) (c 1)]
  have hJw : J.mulVec w = v := by
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, w, v, J, nrs2Jacobian_zero_zero,
        nrs2Jacobian_zero_one, nrs2Aux0_def, hc0_eq, hc1_eq]
      field_simp [hu0, hu1, ha1', ha2', hem1, hnext_em1]
      simp only [next_e₀, next_e₁, next_eₘ₁, a₁, a₂, a₃]
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, w, v, J, nrs2Jacobian_one_zero,
        nrs2Jacobian_one_one, nrs2Aux1_def, hc0_eq, hc1_eq]
      field_simp [hu0, hu1, ha1', ha2', hem1, hnext_em1]
      simp only [next_e₀, next_e₁, next_eₘ₁, a₁, a₂, a₃]
      ring
  have hinv : J⁻¹.mulVec v = w := by
    rw [← hJw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.one_mulVec]
  refine ⟨?_, ?_⟩
  · rw [nrs2Step_apply, show (J⁻¹.mulVec v) 0 = w 0 from congr_fun hinv 0]
    simp only [w, Matrix.cons_val_zero, hc0_eq]; ring
  · rw [nrs2Step_apply, show (J⁻¹.mulVec v) 1 = w 1 from congr_fun hinv 1]
    simp only [w, Matrix.cons_val_one, Matrix.cons_val_zero, hc1_eq]; ring

private theorem nrs2Iter_err_both {u : Fin 3 → K}
    (hu01 : u 0 * u 1 ≠ 0) (ha1 : -(u 0 + u 1 + u 2) ≠ 0)
    (ha2 : u 0 * u 1 + u 0 * u 2 + u 1 * u 2 ≠ 0) :
    ∀ n : ℕ, (∀ k ≤ n, aeval u (nrs2ErrOrigNegOne k) ≠ 0) →
      let a₁ := -(u 0 + u 1 + u 2)
      let a₂ := u 0 * u 1 + u 0 * u 2 + u 1 * u 2
      let a₃ := -(u 0 * u 1 * u 2)
      (u 0 + u 1) / (u 0 * u 1) - nrs2Iter 1 a₁ a₂ a₃ n 0 =
          aeval u (nrs2ErrOrigZero n) / aeval u (nrs2ErrOrigNegOne n) ∧
        (u 0 + u 1 + u 2) / (u 0 * u 1) - nrs2Iter 1 a₁ a₂ a₃ n 1 =
          aeval u (nrs2ErrOrigOne n) / aeval u (nrs2ErrOrigNegOne n) := by
  have hu0 : u 0 ≠ 0 := left_ne_zero_of_mul hu01
  have hu1 : u 1 ≠ 0 := right_ne_zero_of_mul hu01
  intro n
  induction n with
  | zero =>
    intro hne a₁ a₂ a₃
    have ha2' : a₂ ≠ 0 := ha2
    simp only [nrs2Iter_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      nrs2ErrOrigZero_zero, nrs2ErrOrigOne_zero, nrs2ErrOrigNegOne_zero, map_mul, map_add,
      map_pow, aeval_X]
    change (u 0 + u 1) / (u 0 * u 1) - -a₁ / a₂ =
        (u 0 ^ 2 + u 0 * u 1 + u 1 ^ 2) * u 2 / (u 0 * u 1 * a₂) ∧
      (u 0 + u 1 + u 2) / (u 0 * u 1) - -a₁ / a₂ =
        (u 0 + u 1) * u 2 * (u 0 + u 1 + u 2) / (u 0 * u 1 * a₂)
    refine ⟨?_, ?_⟩ <;> · field_simp [hu0, hu1, ha2']; simp only [a₁, a₂]; ring
  | succ n ih =>
    intro hne
    obtain ⟨ih0, ih1⟩ := ih (fun k hk ↦ hne k (Nat.le_succ_of_le hk))
    have hstep := aeval_step_algebra hu01 ha1 ha2 (hne n (Nat.le_succ n)) ih0 ih1
    have hm1_succ := hne (n + 1) le_rfl
    simp only [nrs2ErrOrigNegOne_succ, map_mul, map_add, map_sub, map_pow, map_ofNat, aeval_X]
      at hm1_succ
    obtain ⟨hs0, hs1⟩ := hstep.2 hm1_succ
    intro a₁ a₂ a₃
    simp only [nrs2Iter_succ, nrs2ErrOrigZero_succ, nrs2ErrOrigOne_succ,
      nrs2ErrOrigNegOne_succ, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, aeval_X]
    exact ⟨hs0, hs1⟩

/-- Exact error-fraction formula for the first coordinate $c_{n, 0}$ of the $n$-th NRS(2) iterate
applied to a cubic with reciprocal zeros $u_0, u_1, u_2 \in K$. -/
theorem nrs2Iter_err_zero {u : Fin 3 → K} (n : ℕ)
    (hu01 : u 0 * u 1 ≠ 0) (ha1 : -(u 0 + u 1 + u 2) ≠ 0)
    (ha2 : u 0 * u 1 + u 0 * u 2 + u 1 * u 2 ≠ 0)
    (hne : ∀ k ≤ n, aeval u (nrs2ErrOrigNegOne k) ≠ 0) :
    let a₁ := -(u 0 + u 1 + u 2)
    let a₂ := u 0 * u 1 + u 0 * u 2 + u 1 * u 2
    let a₃ := -(u 0 * u 1 * u 2)
    (u 0 + u 1) / (u 0 * u 1) - nrs2Iter 1 a₁ a₂ a₃ n 0 =
      aeval u (nrs2ErrOrigZero n) / aeval u (nrs2ErrOrigNegOne n) :=
  (nrs2Iter_err_both hu01 ha1 ha2 n hne).1

/-- Exact error-fraction formula for the second coordinate $c_{n, 1}$ of the $n$-th NRS(2) iterate
applied to a cubic with reciprocal zeros $u_0, u_1, u_2 \in K$. -/
theorem nrs2Iter_err_one {u : Fin 3 → K} (n : ℕ)
    (hu01 : u 0 * u 1 ≠ 0) (ha1 : -(u 0 + u 1 + u 2) ≠ 0)
    (ha2 : u 0 * u 1 + u 0 * u 2 + u 1 * u 2 ≠ 0)
    (hne : ∀ k ≤ n, aeval u (nrs2ErrOrigNegOne k) ≠ 0) :
    let a₁ := -(u 0 + u 1 + u 2)
    let a₂ := u 0 * u 1 + u 0 * u 2 + u 1 * u 2
    let a₃ := -(u 0 * u 1 * u 2)
    (u 0 + u 1 + u 2) / (u 0 * u 1) - nrs2Iter 1 a₁ a₂ a₃ n 1 =
      aeval u (nrs2ErrOrigOne n) / aeval u (nrs2ErrOrigNegOne n) :=
  (nrs2Iter_err_both hu01 ha1 ha2 n hne).2

/-- Algebraic factorization relating the $(n + 1)$-st denominator polynomial
$\mathrm{err}(n + 1, -1)$ to the determinant of the $n$-th NRS(2) Jacobian matrix $J_n$. -/
theorem aeval_nrs2ErrOrigNegOne_succ_mul {u : Fin 3 → K} (n : ℕ)
    (hu01 : u 0 * u 1 ≠ 0) (ha1 : -(u 0 + u 1 + u 2) ≠ 0)
    (ha2 : u 0 * u 1 + u 0 * u 2 + u 1 * u 2 ≠ 0)
    (hne : ∀ k ≤ n, aeval u (nrs2ErrOrigNegOne k) ≠ 0) :
    let a₁ := -(u 0 + u 1 + u 2)
    let a₂ := u 0 * u 1 + u 0 * u 2 + u 1 * u 2
    let a₃ := -(u 0 * u 1 * u 2)
    aeval u (nrs2ErrOrigNegOne (n + 1)) * (u 0 * u 1) =
      -a₁ * a₂ ^ 2 * aeval u (nrs2ErrOrigNegOne n) ^ 3 *
        (nrs2Jacobian 1 a₁ a₂ a₃
          (nrs2Iter 1 a₁ a₂ a₃ n 0)
          (nrs2Iter 1 a₁ a₂ a₃ n 1)).det := by
  obtain ⟨h0, h1⟩ := nrs2Iter_err_both hu01 ha1 ha2 n hne
  have hdet := (aeval_step_algebra hu01 ha1 ha2 (hne n le_rfl) h0 h1).1
  simpa [nrs2ErrOrigNegOne_succ] using hdet

/-- Nonvanishing of the $n$-th NRS(2) Jacobian determinant whenever $\mathrm{err}(k, -1)$ does not
vanish at $u$ for $k \le n + 1$. -/
theorem nrs2Jacobian_det_ne_zero {u : Fin 3 → K} (n : ℕ)
    (hu01 : u 0 * u 1 ≠ 0) (ha1 : -(u 0 + u 1 + u 2) ≠ 0)
    (ha2 : u 0 * u 1 + u 0 * u 2 + u 1 * u 2 ≠ 0)
    (hne : ∀ k ≤ n, aeval u (nrs2ErrOrigNegOne k) ≠ 0)
    (hne_succ : aeval u (nrs2ErrOrigNegOne (n + 1)) ≠ 0) :
    let a₁ := -(u 0 + u 1 + u 2)
    let a₂ := u 0 * u 1 + u 0 * u 2 + u 1 * u 2
    let a₃ := -(u 0 * u 1 * u 2)
    (nrs2Jacobian 1 a₁ a₂ a₃
      (nrs2Iter 1 a₁ a₂ a₃ n 0)
      (nrs2Iter 1 a₁ a₂ a₃ n 1)).det ≠ 0 := by
  intro a₁ a₂ a₃ hdet0
  have hid := aeval_nrs2ErrOrigNegOne_succ_mul n hu01 ha1 ha2 hne
  dsimp only at hid
  rw [hdet0, mul_zero] at hid
  exact mul_ne_zero hne_succ hu01 hid

end ErrorFraction

section UniversalFractionRing

private lemma aeval_frac_eq (instInt : Algebra ℤ (FractionRing (MvPolynomial (Fin 3) ℤ)))
    (p : MvPolynomial (Fin 3) ℤ) :
    @aeval ℤ (FractionRing (MvPolynomial (Fin 3) ℤ)) (Fin 3) _ _ instInt
      (fun i ↦ algebraMap (MvPolynomial (Fin 3) ℤ)
        (FractionRing (MvPolynomial (Fin 3) ℤ)) (X i)) p =
      algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [@aeval_C ℤ _ (Fin 3) _ _ instInt, eq_intCast,
      show (C c : MvPolynomial (Fin 3) ℤ) = Int.cast c by simp, map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, @aeval_X ℤ _ (Fin 3) _ _ instInt]

private lemma universal_nonvanishing
    (instInt : Algebra ℤ (FractionRing (MvPolynomial (Fin 3) ℤ))) :
    let u : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ) :=
      fun i ↦ algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ)) (X i)
    u 0 * u 1 ≠ 0 ∧ -(u 0 + u 1 + u 2) ≠ 0 ∧
      u 0 * u 1 + u 0 * u 2 + u 1 * u 2 ≠ 0 ∧
      ∀ k : ℕ, @aeval ℤ _ (Fin 3) _ _ instInt u (nrs2ErrOrigNegOne k) ≠ 0 := by
  intro u
  have hinj :=
    IsFractionRing.injective (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ))
  refine ⟨?_, ?_, ?_, fun k ↦ ?_⟩
  · rw [show u 0 * u 1 = algebraMap _ _ (X 0 * X 1 : MvPolynomial (Fin 3) ℤ) by simp [u]]
    refine (map_ne_zero_iff _ hinj).mpr (fun h ↦ ?_)
    have := congr_arg (eval ![1, 1, 0]) h; simp at this
  · rw [show -(u 0 + u 1 + u 2) =
        algebraMap _ _ (-(X 0 + X 1 + X 2) : MvPolynomial (Fin 3) ℤ) by simp [u]]
    refine (map_ne_zero_iff _ hinj).mpr (fun h ↦ ?_)
    have := congr_arg (eval ![1, 0, 0]) h; simp at this
  · rw [show u 0 * u 1 + u 0 * u 2 + u 1 * u 2 =
        algebraMap _ _ (X 0 * X 1 + X 0 * X 2 + X 1 * X 2 : MvPolynomial (Fin 3) ℤ) by simp [u]]
    refine (map_ne_zero_iff _ hinj).mpr (fun h ↦ ?_)
    have := congr_arg (eval ![1, 1, 0]) h; simp at this
  · rw [aeval_frac_eq instInt]
    exact (map_ne_zero_iff _ hinj).mpr (nrs2ErrOrigNegOne_ne_zero k)

/-- Unconditional universal first-coordinate NRS(2) error-fraction identity in
`FractionRing (MvPolynomial (Fin 3) ℤ)` for all $n \in \mathbb{N}$. -/
theorem nrs2Iter_err_zero_fractionRing (n : ℕ) :
    let u : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ) :=
      fun i ↦ algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ)) (X i)
    let a₁ := -(u 0 + u 1 + u 2)
    let a₂ := u 0 * u 1 + u 0 * u 2 + u 1 * u 2
    let a₃ := -(u 0 * u 1 * u 2)
    (u 0 + u 1) / (u 0 * u 1) - nrs2Iter 1 a₁ a₂ a₃ n 0 =
      algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ))
          (nrs2ErrOrigZero n) /
        algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ))
          (nrs2ErrOrigNegOne n) := by
  obtain ⟨hu01, ha1, ha2, hne⟩ :=
    universal_nonvanishing (Ring.toIntAlgebra (FractionRing (MvPolynomial (Fin 3) ℤ)))
  intro u a₁ a₂ a₃
  exact (nrs2Iter_err_zero (K := FractionRing (MvPolynomial (Fin 3) ℤ))
    n hu01 ha1 ha2 (fun k _ ↦ hne k)).trans
    (by
      change @aeval ℤ _ (Fin 3) _ _ (Ring.toIntAlgebra _) u (nrs2ErrOrigZero n) /
          @aeval ℤ _ (Fin 3) _ _ (Ring.toIntAlgebra _) u (nrs2ErrOrigNegOne n) = _
      rw [aeval_frac_eq, aeval_frac_eq])

/-- Unconditional universal second-coordinate NRS(2) error-fraction identity in
`FractionRing (MvPolynomial (Fin 3) ℤ)` for all $n \in \mathbb{N}$. -/
theorem nrs2Iter_err_one_fractionRing (n : ℕ) :
    let u : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ) :=
      fun i ↦ algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ)) (X i)
    let a₁ := -(u 0 + u 1 + u 2)
    let a₂ := u 0 * u 1 + u 0 * u 2 + u 1 * u 2
    let a₃ := -(u 0 * u 1 * u 2)
    (u 0 + u 1 + u 2) / (u 0 * u 1) - nrs2Iter 1 a₁ a₂ a₃ n 1 =
      algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ))
          (nrs2ErrOrigOne n) /
        algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ))
          (nrs2ErrOrigNegOne n) := by
  obtain ⟨hu01, ha1, ha2, hne⟩ :=
    universal_nonvanishing (Ring.toIntAlgebra (FractionRing (MvPolynomial (Fin 3) ℤ)))
  intro u a₁ a₂ a₃
  exact (nrs2Iter_err_one (K := FractionRing (MvPolynomial (Fin 3) ℤ))
    n hu01 ha1 ha2 (fun k _ ↦ hne k)).trans
    (by
      change @aeval ℤ _ (Fin 3) _ _ (Ring.toIntAlgebra _) u (nrs2ErrOrigOne n) /
          @aeval ℤ _ (Fin 3) _ _ (Ring.toIntAlgebra _) u (nrs2ErrOrigNegOne n) = _
      rw [aeval_frac_eq, aeval_frac_eq])

/-- Over the universal fraction field `FractionRing (MvPolynomial (Fin 3) ℤ)`, the $n$-th NRS(2)
Jacobian determinant is a unit unconditionally for every $n \in \mathbb{N}$. -/
theorem isUnit_nrs2Jacobian_det_fractionRing (n : ℕ) :
    let u : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ) :=
      fun i ↦ algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ)) (X i)
    let a₁ := -(u 0 + u 1 + u 2)
    let a₂ := u 0 * u 1 + u 0 * u 2 + u 1 * u 2
    let a₃ := -(u 0 * u 1 * u 2)
    IsUnit (nrs2Jacobian 1 a₁ a₂ a₃
      (nrs2Iter 1 a₁ a₂ a₃ n 0)
      (nrs2Iter 1 a₁ a₂ a₃ n 1)).det := by
  obtain ⟨hu01, ha1, ha2, hne⟩ :=
    universal_nonvanishing (Ring.toIntAlgebra (FractionRing (MvPolynomial (Fin 3) ℤ)))
  intro u a₁ a₂ a₃
  have hdet := nrs2Jacobian_det_ne_zero (K := FractionRing (MvPolynomial (Fin 3) ℤ))
    n hu01 ha1 ha2 (fun k _ ↦ hne k) (hne (n + 1))
  exact isUnit_iff_ne_zero.mpr hdet

end UniversalFractionRing

end Papers.arxiv_2602_12494

end
