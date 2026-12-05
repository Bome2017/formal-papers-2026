module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Pedon, "Analytical properties of
   $q$-metallic numbers", arXiv:2604.19898 (v2), https://arxiv.org/abs/2604.19898. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import PaperLib.Combinatorics.Enumerative.UpperLatticePath
public import Papers.arxiv_2604_19898.QMetallic

import PaperLib.Combinatorics.Analytic.LagrangeInversion

/-!
# Closed Formulas for the Taylor Coefficients of `q`-Metallic Numbers

This module formalizes Section 4 of Emmanuel Pedon, *Analytical
properties of `q`-metallic numbers* (`arXiv:2604.19898v2`), establishing closed-form expressions
for the Taylor coefficients `κ_l(φ_n)` of the `q`-golden (`n = 1`), `q`-silver (`n = 2`), and
`q`-bronze (`n = 3`) ratios via Narayana numbers, ordinary Bell (De Moivre) polynomials,
multinomial coefficients, and formal Lagrange inversion over `ℤ[X]`. All results are proved under
standard Lean axioms.

## Source correspondence

* `q-metallic_AX_2026-09-24.tex` (`arXiv:2604.19898v2`):
  - Proposition 4.1 (`\eqref{g(n)}`, L845–855): `qMetallicCoeff_one_initial`,
    `qMetallicCoeff_one_cast_rat_eq_sum_choose`, `qMetallicCoeff_one_eq_sum_narayanaNumber`.
  - Multinomial & ordinary Bell polynomial identities (L857–879, L951, L957–965):
    `Nat.chooseInt`, `multinomialInt`, `prodBinom`, `multinomialInt_map_natCast_eq_prodBinom`,
    `multinomialInt_ofFn_eq_nat_multinomial`, `coeff_one_add_pow_eq_sum_ordBellPoly`,
    `coeff_pred_one_add_pow_eq_sum_ordBellPoly`, `ordBellPoly_two_term`.
  - Theorem 4.2 (`\label{thm:S-coeffs}`, `\eqref{s(n)}`, L883–896): `qMetallicCoeff_two_initial`,
    `qMetallicCoeff_two_cast_rat_eq_sum_multinomial`,
    `qMetallicCoeff_two_cast_rat_eq_sum_multinomial_ceil_floor`.
  - Remark 4.3 (`\label{rem:s(n)}`, L897–910): `qMetallicCoeff_two_cast_rat_eq_sum_choose`,
    `motzkin_sum_choose_eq_sum_multinomial`,
    `qMetallicCoeff_two_not_alternating_not_monotone`.
  - Theorem 4.4 (`\label{thm:B-coeffs}`, `\eqref{b(n)}`, L1001–1015):
    `qMetallicCoeff_three_initial`, `qMetallicCoeff_three_cast_rat_eq_sum_multinomial`,
    `qMetallicCoeff_three_cast_rat_eq_sum_multinomial_ceil_floor`,
    `qMetallicCoeff_three_not_alternating_not_monotone`.
-/

public section

namespace Papers.arxiv_2604_19898

open scoped Polynomial PowerSeries

/-! ### Integer-guarded binomials, multinomials, and floor/ceil bounds -/

/-- Integer-guarded multinomial coefficient `j! / (j_1! ⋯ j_m!)` when all entries of `ks` are
nonnegative and sum to `j`, and `0` otherwise. -/
def multinomialInt (j : ℕ) (ks : List ℤ) : ℕ :=
  if (∀ x ∈ ks, 0 ≤ x) ∧ ks.sum = (j : ℤ) then
    Nat.factorial j / (ks.map fun x ↦ Nat.factorial x.toNat).prod
  else 0

/-- Definitional unfolding of `multinomialInt`. -/
theorem multinomialInt_def (j : ℕ) (ks : List ℤ) :
    multinomialInt j ks =
      if (∀ x ∈ ks, 0 ≤ x) ∧ ks.sum = (j : ℤ) then
        Nat.factorial j / (ks.map fun x ↦ Nat.factorial x.toNat).prod
      else 0 := by rfl

/-- Vanishing of `multinomialInt` when any bottom index is negative. -/
theorem multinomialInt_eq_zero_of_neg {j : ℕ} {ks : List ℤ} {x : ℤ}
    (hx : x ∈ ks) (hneg : x < 0) : multinomialInt j ks = 0 := by
  rw [multinomialInt_def, ite_eq_right]; rintro ⟨hnn, _⟩; exact absurd (hnn x hx) (not_le.mpr hneg)

/-- Vanishing of `multinomialInt` when the bottom indices do not sum to `j`. -/
theorem multinomialInt_eq_zero_of_sum_ne {j : ℕ} {ks : List ℤ} (hne : ks.sum ≠ (j : ℤ)) :
    multinomialInt j ks = 0 := by
  rw [multinomialInt_def, ite_eq_right]; rintro ⟨_, hsum⟩; exact hne hsum

/-- Recursive product of binomial coefficients
`C(n, k_1) C(n - k_1, k_2) ⋯ C(n - k_1 - ⋯ - k_{m-1}, k_m)` (Section 4, L863–864). -/
def prodBinom : ℕ → List ℕ → ℕ
  | _, [] => 1
  | n, k :: ks => n.choose k * prodBinom (n - k) ks

/-- Definitional unfolding of `prodBinom` on the empty list. -/
@[simp] theorem prodBinom_nil (n : ℕ) : prodBinom n [] = 1 := by rfl

/-- Definitional unfolding of `prodBinom` on a cons list. -/
@[simp] theorem prodBinom_cons (n k : ℕ) (ks : List ℕ) :
    prodBinom n (k :: ks) = n.choose k * prodBinom (n - k) ks := by rfl

private theorem prodBinom_mul_factorial_prod :
    ∀ (ks : List ℕ) (j : ℕ), ks.sum = j →
      prodBinom j ks * (ks.map Nat.factorial).prod = Nat.factorial j
  | [], j, hj => by simp only [List.sum_nil] at hj; subst hj; simp
  | k :: ks, j, hj => by
    simp only [List.sum_cons] at hj
    have ih := prodBinom_mul_factorial_prod ks (j - k) (by omega)
    simp only [prodBinom_cons, List.map_cons, List.prod_cons]
    calc
      j.choose k * prodBinom (j - k) ks * (Nat.factorial k * (ks.map Nat.factorial).prod)
        = j.choose k * Nat.factorial k *
            (prodBinom (j - k) ks * (ks.map Nat.factorial).prod) := by ring
      _ = j.choose k * Nat.factorial k * Nat.factorial (j - k) := by rw [ih]
      _ = Nat.factorial j := Nat.choose_mul_factorial_mul_factorial (by omega)

private theorem list_factorial_prod_pos (ks : List ℕ) :
    0 < (ks.map Nat.factorial).prod := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.prod_cons]; exact Nat.mul_pos (Nat.factorial_pos k) ih

/-- Product-of-binomials identity for multinomial coefficients (Section 4, L863–864). -/
theorem multinomialInt_map_natCast_eq_prodBinom {j : ℕ} {ks : List ℕ} (hsum : ks.sum = j) :
    multinomialInt j (ks.map Nat.cast) = prodBinom j ks := by
  have hcond : (∀ x ∈ ks.map (Nat.cast : ℕ → ℤ), 0 ≤ x) ∧
      (ks.map (Nat.cast : ℕ → ℤ)).sum = (j : ℤ) := by
    refine ⟨?_, by rw [← Nat.cast_list_sum, hsum]⟩
    intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨a, _, rfl⟩; exact Int.natCast_nonneg a
  rw [multinomialInt_def, ite_eq_left hcond, List.map_map]
  have hcomp : ((fun x : ℤ ↦ Nat.factorial x.toNat) ∘ (Nat.cast : ℕ → ℤ)) = Nat.factorial := by
    funext a; simp
  rw [hcomp, ← prodBinom_mul_factorial_prod ks j hsum]
  exact Nat.mul_div_cancel _ (list_factorial_prod_pos ks)

/-- Bridge between `multinomialInt` and Mathlib's `Nat.multinomial`. -/
theorem multinomialInt_ofFn_eq_nat_multinomial {m j : ℕ} (f : Fin m → ℕ)
    (hsum : ∑ i : Fin m, f i = j) :
    multinomialInt j (List.ofFn fun i ↦ (f i : ℤ)) = Nat.multinomial Finset.univ f := by
  have hmap : (List.ofFn fun i : Fin m ↦ (f i : ℤ)) = (List.ofFn f).map Nat.cast := by
    rw [List.map_ofFn]; rfl
  have hlsum : (List.ofFn f).sum = j := by rw [List.sum_ofFn, hsum]
  have hspec := Nat.multinomial_spec Finset.univ f
  rw [hsum, mul_comm] at hspec
  have hprod : ((List.ofFn f).map Nat.factorial).prod = ∏ i : Fin m, Nat.factorial (f i) := by
    rw [List.map_ofFn, List.prod_ofFn]; rfl
  rw [hmap, multinomialInt_map_natCast_eq_prodBinom hlsum]
  have hmul := prodBinom_mul_factorial_prod (List.ofFn f) j hlsum
  rw [hprod] at hmul
  exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (f i))
    (hmul.trans hspec.symm)

/-- Two-part specialization of `multinomialInt`. -/
theorem multinomialInt_two {j a b : ℕ} (h : a + b = j) :
    multinomialInt j [(a : ℤ), (b : ℤ)] = j.choose a := by
  have hm := multinomialInt_map_natCast_eq_prodBinom (j := j) (ks := [a, b]) (by simpa using h)
  simp only [List.map_cons, List.map_nil, prodBinom_cons, prodBinom_nil, mul_one] at hm
  rw [hm, show j - a = b by omega, Nat.choose_self, mul_one]

/-- Three-part specialization of `multinomialInt`. -/
theorem multinomialInt_three {j a b c : ℕ} (h : a + b + c = j) :
    multinomialInt j [(a : ℤ), (b : ℤ), (c : ℤ)] = j.choose a * (j - a).choose b := by
  have hm := multinomialInt_map_natCast_eq_prodBinom (j := j) (ks := [a, b, c]) (by simp; omega)
  simp only [List.map_cons, List.map_nil, prodBinom_cons, prodBinom_nil, mul_one] at hm
  rw [hm, show j - a - b = c by omega, Nat.choose_self, mul_one]

/-- Four-part specialization of `multinomialInt`. -/
theorem multinomialInt_four {j a b c d : ℕ} (h : a + b + c + d = j) :
    multinomialInt j [(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)] =
      j.choose a * (j - a).choose b * (j - a - b).choose c := by
  have hm := multinomialInt_map_natCast_eq_prodBinom (j := j) (ks := [a, b, c, d]) (by simp; omega)
  simp only [List.map_cons, List.map_nil, prodBinom_cons, prodBinom_nil, mul_one] at hm
  rw [hm, show j - a - b - c = d by omega, Nat.choose_self, mul_one, mul_assoc]

/-- Five-part specialization of `multinomialInt`. -/
theorem multinomialInt_five {j a b c d e : ℕ} (h : a + b + c + d + e = j) :
    multinomialInt j [(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ), (e : ℤ)] =
      j.choose a * (j - a).choose b * (j - a - b).choose c * (j - a - b - c).choose d := by
  have hm := multinomialInt_map_natCast_eq_prodBinom (j := j) (ks := [a, b, c, d, e])
    (by simp; omega)
  simp only [List.map_cons, List.map_nil, prodBinom_cons, prodBinom_nil, mul_one] at hm
  rw [hm, show j - a - b - c - d = e by omega, Nat.choose_self, mul_one]; ring

/-- Floor of a quotient of natural numbers in `ℚ` equals Euclidean division `a / b`. -/
theorem nat_floor_natCast_div (a b : ℕ) :
    Nat.floor ((a : ℚ) / (b : ℚ)) = a / b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hbpos : (0 : ℚ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
    rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg a) (le_of_lt hbpos)),
      le_div_iff₀ hbpos, div_lt_iff₀ hbpos]
    norm_cast
    refine ⟨Nat.div_mul_le_self a b, ?_⟩
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add (Nat.pos_of_ne_zero hb)

/-- Ceiling of a quotient of natural numbers in `ℚ` equals `(a + b - 1) / b` for `0 < b`. -/
theorem nat_ceil_natCast_div {a b : ℕ} (hb : 0 < b) :
    Nat.ceil ((a : ℚ) / (b : ℚ)) = (a + b - 1) / b := by
  have hbpos : (0 : ℚ) < b := Nat.cast_pos.mpr hb
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Nat.div_eq_of_lt (show b - 1 < b by omega)]
  · have hpos : 0 < (a + b - 1) / b := Nat.div_pos (by omega) hb
    rw [Nat.ceil_eq_iff (Nat.ne_of_gt hpos), div_le_iff₀ hbpos, lt_div_iff₀ hbpos]
    norm_cast
    have hdm := Nat.div_add_mod (a + b - 1) b
    have hml := Nat.mod_lt (a + b - 1) hb
    have hcomm : (a + b - 1) / b * b = b * ((a + b - 1) / b) := mul_comm _ _
    constructor
    · have h2 : ((a + b - 1) / b - 1) * b + b = b * ((a + b - 1) / b) := by
        rw [← Nat.succ_mul, show ((a + b - 1) / b - 1).succ = (a + b - 1) / b by omega, mul_comm]
      omega
    · omega

/-- Exact integer-division value of `⌈(l - 1) / 3⌉` for `l ≥ 1`. -/
theorem ceil_sub_one_div_three {l : ℕ} (hl : 1 ≤ l) :
    Nat.ceil (((l : ℚ) - 1) / 3) = (l + 1) / 3 := by
  rw [show ((l : ℚ) - 1) / 3 = ((l - 1 : ℕ) : ℚ) / (3 : ℕ) by rw [Nat.cast_sub hl]; norm_num,
    nat_ceil_natCast_div (by omega)]; congr 1; omega

/-- Exact integer-division value of `⌊(l - 2) / 2⌋` for `l ≥ 2`. -/
theorem floor_sub_two_div_two {l : ℕ} (hl : 2 ≤ l) :
    Nat.floor (((l : ℚ) - 2) / 2) = (l - 2) / 2 := by
  rw [show ((l : ℚ) - 2) / 2 = ((l - 2 : ℕ) : ℚ) / (2 : ℕ) by rw [Nat.cast_sub hl]; norm_num,
    nat_floor_natCast_div]

/-- Exact integer-division value of `⌊(j - 1) / 2⌋` for `j ≥ 1`. -/
theorem floor_sub_one_div_two {j : ℕ} (hj : 1 ≤ j) :
    Nat.floor (((j : ℚ) - 1) / 2) = (j - 1) / 2 := by
  rw [show ((j : ℚ) - 1) / 2 = ((j - 1 : ℕ) : ℚ) / (2 : ℕ) by rw [Nat.cast_sub hj]; norm_num,
    nat_floor_natCast_div]

/-- Exact integer-division value of `⌈(l - 2) / 4⌉` for `l ≥ 2`. -/
theorem ceil_sub_two_div_four {l : ℕ} (hl : 2 ≤ l) :
    Nat.ceil (((l : ℚ) - 2) / 4) = (l + 1) / 4 := by
  rw [show ((l : ℚ) - 2) / 4 = ((l - 2 : ℕ) : ℚ) / (4 : ℕ) by rw [Nat.cast_sub hl]; norm_num,
    nat_ceil_natCast_div (by omega)]; congr 1; omega

/-- Exact integer-division value of `⌊(l - 4) / 2⌋` for `l ≥ 4`. -/
theorem floor_sub_four_div_two {l : ℕ} (hl : 4 ≤ l) :
    Nat.floor (((l : ℚ) - 4) / 2) = (l - 4) / 2 := by
  rw [show ((l : ℚ) - 4) / 2 = ((l - 4 : ℕ) : ℚ) / (2 : ℕ) by rw [Nat.cast_sub hl]; norm_num,
    nat_floor_natCast_div]

/-! ### Ordinary Bell polynomial identities (O'Sullivan formula and two-term evaluation) -/

/-- O'Sullivan's binomial-to-Bell formula (Section 4, L951): for any formal power series `f` with
zero constant term, `[X^m] (1 + f)^j = ∑_{k=0}^j C(j, k) A_{m, k}(f)`. -/
theorem coeff_one_add_pow_eq_sum_ordBellPoly {R : Type*} [CommRing R]
    {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 0) (j m : ℕ) :
    PowerSeries.coeff m ((1 + f) ^ j) =
      ∑ k ∈ Finset.range (j + 1),
        (j.choose k : R) * ordBellPoly m k (fun r ↦ PowerSeries.coeff r f) := by
  rw [add_comm, add_pow, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [one_pow, mul_one, mul_comm, show ((j.choose k : ℕ) : PowerSeries R) =
        PowerSeries.C (j.choose k : R) by simp, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_pow_of_constantCoeff_eq_zero hf]

/-- Specialized O'Sullivan formula at degree `j - 1` (`j ≥ 1`, Section 4, L951): the `k = j`
term vanishes since `A_{j - 1, j}(f) = 0`. -/
theorem coeff_pred_one_add_pow_eq_sum_ordBellPoly {R : Type*} [CommRing R]
    {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 0) {j : ℕ} (hj : 1 ≤ j) :
    PowerSeries.coeff (j - 1) ((1 + f) ^ j) =
      ∑ k ∈ Finset.range j,
        (j.choose k : R) * ordBellPoly (j - 1) k (fun r ↦ PowerSeries.coeff r f) := by
  rw [coeff_one_add_pow_eq_sum_ordBellPoly hf, Finset.sum_range_succ,
    ordBellPoly_eq_zero_of_lt (by omega : j - 1 < j), mul_zero, add_zero]

/-- Two-term ordinary Bell polynomial evaluation (Section 4, L957–965): for
`f = a X + b X^2`, `A_{m, k}(f) = C(k, m - k) a^{2k - m} b^{m - k}` when `k ≤ m ≤ 2k`, and `0`
otherwise. -/
theorem ordBellPoly_two_term {R : Type*} [CommRing R] (a b : R) (m k : ℕ) :
    ordBellPoly m k (fun r ↦ PowerSeries.coeff r
        (PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2)) =
      if k ≤ m ∧ m ≤ 2 * k then
        (k.choose (m - k) : R) * a ^ (2 * k - m) * b ^ (m - k)
      else 0 := by
  let f : PowerSeries R := PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2
  rw [← PowerSeries.coeff_pow_of_constantCoeff_eq_zero (show PowerSeries.constantCoeff f = 0 by
      simp [f, pow_two]),
    show f = PowerSeries.X * (PowerSeries.C a + PowerSeries.C b * PowerSeries.X) by
      simp only [f, pow_two]; ring,
    mul_pow, PowerSeries.coeff_X_pow_mul']
  by_cases hkm : k ≤ m
  · rw [ite_eq_left hkm]
    have hbin : (PowerSeries.C a + PowerSeries.C b * PowerSeries.X) ^ k =
        ∑ r ∈ Finset.range (k + 1),
          PowerSeries.C ((k.choose r : R) * a ^ (k - r) * b ^ r) * PowerSeries.X ^ r := by
      rw [add_comm, add_pow]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [mul_pow, ← map_pow, ← map_pow, show ((k.choose r : ℕ) : PowerSeries R) =
            PowerSeries.C (k.choose r : R) by simp, map_mul, map_mul]; ring
    rw [hbin, map_sum]
    by_cases hmk : m ≤ 2 * k
    · rw [ite_eq_left ⟨hkm, hmk⟩, Finset.sum_eq_single (m - k)]
      · simp only [PowerSeries.coeff_C_mul_X_pow, ↓reduceIte, show k - (m - k) = 2 * k - m by omega]
      · intro r _ hr; simp only [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hr)]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · rw [ite_eq_right (by omega)]
      exact Finset.sum_eq_zero fun r hr ↦ by
        rw [Finset.mem_range] at hr
        simp only [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega : m - k ≠ r)]
  · rw [ite_eq_right hkm, ite_eq_right (by omega)]

/-! ### Proposition 4.1: Closed formulas for the `q`-golden ratio (`n = 1`) -/

/-- Initial coefficients `κ_0(φ_1) = 1` and `κ_1(φ_1) = 0` (Proposition 4.1). -/
theorem qMetallicCoeff_one_initial :
    qMetallicCoeff 1 0 = 1 ∧ qMetallicCoeff 1 1 = 0 :=
  ⟨qMetallicCoeff_lt le_rfl (by omega), qMetallicCoeff_Ico le_rfl le_rfl (by omega)⟩

/-- Proposition 4.1 (`\eqref{g(n)}`, binomial form): for all `l ≥ 2`,
`κ_l(φ_1) = (-1)^l ∑_{k = 1}^{⌊l/2⌋} (1 / (l - k)) C(l - k, k) C(l - k, k - 1)`. -/
theorem qMetallicCoeff_one_cast_rat_eq_sum_choose {l : ℕ} (hl : 2 ≤ l) :
    (qMetallicCoeff 1 l : ℚ) =
      (-1 : ℚ) ^ l * ∑ k ∈ Finset.Icc 1 (l / 2),
        (1 / (l - k : ℚ)) * ((l - k).choose k : ℚ) * ((l - k).choose (k - 1) : ℚ) := by
  have h := congrArg (Int.cast (R := ℚ)) (qMetallicCoeff_one_eq_rnaCount hl)
  push_cast at h
  rw [h, rnaCount_sub_one_cast_rat_eq_sum_choose hl]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [one_div]

/-- Proposition 4.1 (`\eqref{g(n)}`, Narayana form): for all `l ≥ 2`,
`κ_l(φ_1) = (-1)^l ∑_{k = 1}^{⌊l/2⌋} N(l - k, k)`. -/
theorem qMetallicCoeff_one_eq_sum_narayanaNumber {l : ℕ} (hl : 2 ≤ l) :
    qMetallicCoeff 1 l =
      (-1 : ℤ) ^ l *
        ∑ k ∈ Finset.Icc 1 (l / 2), (PaperLib.Nat.narayanaNumber (l - k) k : ℤ) := by
  rw [qMetallicCoeff_one_eq_rnaCount hl, rnaCount_sub_one_eq_sum_narayanaNumber hl, Nat.cast_sum]

/-! ### Formal diagonal specialization and quadratic Lagrange–Bell machinery -/

private noncomputable def diagEval {R : Type*} [CommRing R] (F : (R[X])⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun l ↦
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal l, (PowerSeries.coeff p.1 F).coeff p.2

private theorem diagEval_add {R : Type*} [CommRing R] (F G : (R[X])⟦X⟧) :
    diagEval (F + G) = diagEval F + diagEval G := by
  ext l; simp [diagEval, Finset.sum_add_distrib]

private theorem diagEval_mul {R : Type*} [CommRing R] (F G : (R[X])⟦X⟧) :
    diagEval (F * G) = diagEval F * diagEval G := by
  ext l
  simp only [diagEval, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  have hexp : ∀ p : ℕ × ℕ,
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1,
          PowerSeries.coeff q.1 F * PowerSeries.coeff q.2 G).coeff p.2 =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1,
          ∑ r ∈ Finset.HasAntidiagonal.antidiagonal p.2,
            (PowerSeries.coeff q.1 F).coeff r.1 * (PowerSeries.coeff q.2 G).coeff r.2 := fun p ↦ by
    rw [← Polynomial.lcoeff_apply (R := R) p.2, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Polynomial.lcoeff_apply, Polynomial.coeff_mul]
  have hrhs : ∀ a : ℕ × ℕ,
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal a.1, (PowerSeries.coeff q.1 F).coeff q.2) *
          (∑ r ∈ Finset.HasAntidiagonal.antidiagonal a.2, (PowerSeries.coeff r.1 G).coeff r.2) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal a.1,
          ∑ r ∈ Finset.HasAntidiagonal.antidiagonal a.2,
            (PowerSeries.coeff q.1 F).coeff q.2 * (PowerSeries.coeff r.1 G).coeff r.2 :=
    fun a ↦ Finset.sum_mul_sum _ _ _ _
  simp_rw [hexp, hrhs, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun ⟨⟨_, _⟩, ⟨⟨q₁, q₂⟩, ⟨r₁, r₂⟩⟩⟩ ↦ ⟨⟨q₁ + r₁, q₂ + r₂⟩, ⟨⟨q₁, r₁⟩, ⟨q₂, r₂⟩⟩⟩)
    (fun ⟨⟨_, _⟩, ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩⟩ ↦ ⟨⟨i₁ + j₁, i₂ + j₂⟩, ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩⟩)
    (fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ h ↦ by
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, and_true] at h ⊢; omega)
    (fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ h ↦ by
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, and_true] at h ⊢; omega)
    (fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ h ↦ by
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
      rcases h with ⟨hp, hq, hr⟩; ext <;> simp [hq, hr])
    (fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ h ↦ by
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
      rcases h with ⟨ha, hq, hr⟩; ext <;> simp [hq, hr])
    (fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ _ ↦ rfl)

private theorem diagEval_C {R : Type*} [CommRing R] (p : R[X]) :
    diagEval (PowerSeries.C p) = (p : R⟦X⟧) := by
  ext n; simp only [diagEval, PowerSeries.coeff_mk, PowerSeries.coeff_C, Polynomial.coeff_coe]
  exact Finset.sum_eq_single (0, n)
    (fun ⟨a, b⟩ hab hne ↦ by
      have ha : a ≠ 0 := fun ha0 ↦ hne (by subst ha0; simp at hab; ext <;> simp [hab])
      simp [ha])
    (fun hnot ↦ (hnot (by simp)).elim) |>.trans (by simp)

private theorem diagEval_one {R : Type*} [CommRing R] : diagEval (1 : (R[X])⟦X⟧) = 1 := by
  simpa using diagEval_C (1 : R[X])

private theorem diagEval_X {R : Type*} [CommRing R] :
    diagEval (PowerSeries.X : (R[X])⟦X⟧) = PowerSeries.X := by
  ext n; simp only [diagEval, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  rcases n with _ | _ | n
  · simp
  · simp [Finset.Nat.antidiagonal_succ]
  · exact Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ by
      by_cases ha : a = 1
      · subst ha; simp [Polynomial.coeff_one, show b ≠ 0 by simp at hab; omega]
      · simp [ha]

private theorem diagEval_pow {R : Type*} [CommRing R] (F : (R[X])⟦X⟧) (n : ℕ) :
    diagEval (F ^ n) = diagEval F ^ n := by
  induction n with
  | zero => simp [diagEval_one]
  | succ n ih => rw [pow_succ, pow_succ, diagEval_mul, ih]

private theorem neg_one_pow_eq_of_even_sub {a b : ℕ} (h : Even ((a : ℤ) - (b : ℤ))) :
    (-1 : ℚ) ^ a = (-1 : ℚ) ^ b := by
  rcases h with ⟨d, hd⟩
  have hmod : a % 2 = b % 2 := by omega
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, pow_add, pow_add, pow_mul, pow_mul, hmod]
  norm_num

private theorem choose_mul_choose_comm {j k : ℕ} (h : 2 * k + 1 ≤ j) :
    j.choose k * (j - k).choose (k + 1) = j.choose (k + 1) * (j - 1 - k).choose k := by
  have ha := Nat.choose_mul_factorial_mul_factorial (show k ≤ j by omega)
  have hb := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ j - k by omega)
  have hc := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ j by omega)
  have hd := Nat.choose_mul_factorial_mul_factorial (show k ≤ j - 1 - k by omega)
  rw [show j - (k + 1) = j - 1 - k by omega] at hc
  rw [show j - k - (k + 1) = j - 1 - k - k by omega] at hb
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (k + 1)))
      (Nat.factorial_pos (j - 1 - k - k)))
  calc j.choose k * (j - k).choose (k + 1) *
        (Nat.factorial k * Nat.factorial (k + 1) * Nat.factorial (j - 1 - k - k))
      = j.choose k * Nat.factorial k *
          ((j - k).choose (k + 1) * Nat.factorial (k + 1) * Nat.factorial (j - 1 - k - k)) := by
          ring
    _ = Nat.factorial j := by rw [hb, ha]
    _ = j.choose (k + 1) * Nat.factorial (k + 1) *
          ((j - 1 - k).choose k * Nat.factorial k * Nat.factorial (j - 1 - k - k)) := by rw [hd, hc]
    _ = j.choose (k + 1) * (j - 1 - k).choose k *
          (Nat.factorial k * Nat.factorial (k + 1) * Nat.factorial (j - 1 - k - k)) := by ring

/-- Quadratic Lagrange solution series `F_t(u) = u (1 + a F_t(u) + b F_t(u)^2)` in `(ℤ[X])⟦X⟧`. -/
private noncomputable def lagrangeQuadSeries (a b : ℤ[X]) : (ℤ[X])⟦X⟧ :=
  PowerSeries.lagrangeSeries
    (1 + (PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2))
    (by simp [pow_two])

private theorem diagEval_lagrangeQuadSeries_eq (a b : ℤ[X]) :
    diagEval (lagrangeQuadSeries a b) =
      PowerSeries.X *
        (1 + (a : ℤ⟦X⟧) * diagEval (lagrangeQuadSeries a b) +
          (b : ℤ⟦X⟧) * diagEval (lagrangeQuadSeries a b) ^ 2) := by
  let φ : (ℤ[X])⟦X⟧ := 1 + (PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2)
  have hφ : IsUnit (PowerSeries.constantCoeff φ) := by simp [φ, pow_two]
  let Ft := PowerSeries.lagrangeSeries φ hφ
  have hFt_has : PowerSeries.HasSubst Ft := PowerSeries.hasSubst_lagrangeSeries φ hφ
  have hsub : φ.subst Ft = 1 + PowerSeries.C a * Ft + PowerSeries.C b * Ft ^ 2 := by
    have hφ' : φ = PowerSeries.C 1 + PowerSeries.C a * PowerSeries.X +
        PowerSeries.C b * PowerSeries.X ^ 2 := by simp only [φ, map_one]; ring
    rw [hφ', PowerSeries.subst_add hFt_has, PowerSeries.subst_add hFt_has,
      PowerSeries.subst_mul hFt_has, PowerSeries.subst_mul hFt_has, PowerSeries.subst_C,
      PowerSeries.subst_C, PowerSeries.subst_C, PowerSeries.subst_X hFt_has,
      PowerSeries.subst_pow hFt_has, PowerSeries.subst_X hFt_has, map_one]; rfl
  have h := congrArg diagEval
    (by simpa only [Ft, hsub] using PowerSeries.lagrangeSeries_eq_X_mul_subst φ hφ)
  rwa [diagEval_mul, diagEval_X, diagEval_add, diagEval_add, diagEval_one, diagEval_mul,
    diagEval_mul, diagEval_pow, diagEval_C, diagEval_C] at h

private theorem coeff_diagEval_lagrangeQuadSeries (a b : ℤ[X]) (n : ℕ) :
    PowerSeries.coeff n (diagEval (lagrangeQuadSeries a b)) =
      ∑ j ∈ Finset.Icc 1 n, (PowerSeries.coeff j (lagrangeQuadSeries a b)).coeff (n - j) := by
  simp only [diagEval, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (PowerSeries.coeff i (lagrangeQuadSeries a b)).coeff j), Finset.sum_range_succ']
  have hFt0 : PowerSeries.coeff 0 (lagrangeQuadSeries a b) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact PowerSeries.constantCoeff_lagrangeSeries _ _
  rw [hFt0, Polynomial.coeff_zero, add_zero]
  exact Finset.sum_bij (fun x _ ↦ x + 1)
    (fun _ hx ↦ by rw [Finset.mem_range] at hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

/-- Shared Lagrange–Bell coefficient identity for `lagrangeQuadSeries a b`:
`j * [t^r] [u^j] F_t(u) = ∑_{k=0}^{⌊(j-1)/2⌋} C(j, k+1) C(j-1-k, k) [t^r](a^{j-1-2k} b^k)`. -/
private theorem mul_coeff_lagrangeQuadSeries (a b : ℤ[X]) {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    (j : ℤ) * (PowerSeries.coeff j (lagrangeQuadSeries a b)).coeff r =
      ∑ k ∈ Finset.Icc 0 ((j - 1) / 2),
        (j.choose (k + 1) : ℤ) * ((j - 1 - k).choose k : ℤ) *
          (a ^ (j - 1 - 2 * k) * b ^ k).coeff r := by
  let g : (ℤ[X])⟦X⟧ := PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2
  have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g, pow_two]
  have hlag := PowerSeries.nsmul_coeff_succ_lagrangeSeries (1 + g) (by simp [g, pow_two]) (j - 1)
  rw [Nat.sub_add_cancel hj] at hlag
  have hbell : PowerSeries.coeff (j - 1) ((1 + g) ^ j) =
      ∑ k ∈ Finset.Icc 0 ((j - 1) / 2),
        (j.choose (k + 1) : ℤ[X]) * ((j - 1 - k).choose k : ℤ[X]) *
          a ^ (j - 1 - 2 * k) * b ^ k := by
    rw [coeff_pred_one_add_pow_eq_sum_ordBellPoly hg0 hj]
    have hre : ∑ k ∈ Finset.range j,
        (j.choose k : ℤ[X]) * ordBellPoly (j - 1) k (fun s ↦ PowerSeries.coeff s g) =
        ∑ k ∈ Finset.range j,
          (j.choose (j - 1 - k) : ℤ[X]) *
            ordBellPoly (j - 1) (j - 1 - k) (fun s ↦ PowerSeries.coeff s g) :=
      Finset.sum_nbij' (fun k ↦ j - 1 - k) (fun k ↦ j - 1 - k)
        (fun _ hk ↦ by rw [Finset.mem_range] at hk ⊢; omega)
        (fun _ hk ↦ by rw [Finset.mem_range] at hk ⊢; omega)
        (fun _ hk ↦ by rw [Finset.mem_range] at hk; omega)
        (fun _ hk ↦ by rw [Finset.mem_range] at hk; omega)
        (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [show j - 1 - (j - 1 - k) = k by omega])
    have hsub : Finset.Icc 0 ((j - 1) / 2) ⊆ Finset.range j := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
    rw [hre, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [ordBellPoly_two_term, ite_eq_left (by omega), show j - 1 - (j - 1 - k) = k by omega,
        show 2 * (j - 1 - k) - (j - 1) = j - 1 - 2 * k by omega,
        show j.choose (j - 1 - k) = j.choose (k + 1) by
          rw [← Nat.choose_symm (by omega : k + 1 ≤ j)]; congr 1; omega]; ring
    · intro k hk hnot
      rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hnot
      rw [ordBellPoly_two_term, ite_eq_right (by omega), mul_zero]
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff r) (hlag.trans hbell)
  rw [nsmul_eq_mul, Polynomial.coeff_natCast_mul] at hc
  rw [lagrangeQuadSeries, hc, ← Polynomial.lcoeff_apply (R := ℤ), map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.lcoeff_apply, mul_assoc, ← Nat.cast_mul, Polynomial.coeff_natCast_mul,
    Nat.cast_mul, mul_assoc]

/-- Exact coefficient of `(X (X - 2))^m` in `ℤ[X]`. -/
private theorem coeff_X_mul_X_sub_two_pow (m s : ℕ) :
    ((Polynomial.X * (Polynomial.X - 2) : ℤ[X]) ^ m).coeff s =
      if m ≤ s ∧ s ≤ 2 * m then
        (-1 : ℤ) ^ (2 * m - s) * (2 : ℤ) ^ (2 * m - s) * (m.choose (s - m) : ℤ)
      else 0 := by
  have hexp : (Polynomial.X * (Polynomial.X - 2) : ℤ[X]) ^ m =
      ∑ r ∈ Finset.range (m + 1),
        Polynomial.C ((-1 : ℤ) ^ (m - r) * (2 : ℤ) ^ (m - r) * (m.choose r : ℤ)) *
          Polynomial.X ^ (m + r) := by
    rw [mul_pow, show (Polynomial.X - 2 : ℤ[X]) = Polynomial.X + Polynomial.C (-2) by
        simp [sub_eq_add_neg], add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← map_pow, show (-2 : ℤ) ^ (m - r) = (-1 : ℤ) ^ (m - r) * (2 : ℤ) ^ (m - r) by
        rw [← mul_pow]; norm_num,
      show ((m.choose r : ℕ) : ℤ[X]) = Polynomial.C (m.choose r : ℤ) by simp, pow_add]
    simp only [map_mul]; ring
  rw [hexp, ← Polynomial.lcoeff_apply (R := ℤ) s, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  by_cases hs : m ≤ s ∧ s ≤ 2 * m
  · rw [ite_eq_left hs, Finset.sum_eq_single (s - m)]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left (by omega),
        show m - (s - m) = 2 * m - s by omega]
    · intro r _ hr; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · rw [ite_eq_right hs]
    exact Finset.sum_eq_zero fun r hr ↦ by
      rw [Finset.mem_range] at hr; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

private theorem coe_two_poly : ((2 : ℤ[X]) : ℤ⟦X⟧) = 2 := by
  rw [show (2 : ℤ[X]) = Polynomial.C 2 by rfl, Polynomial.coe_C, map_ofNat]

/-! ### Theorem 4.2: Closed formula for the `q`-silver ratio (`n = 2`) -/

/-- Initial coefficients `κ_0(φ_2) = κ_1(φ_2) = 1`, `κ_2(φ_2) = κ_3(φ_2) = 0` (Theorem 4.2). -/
theorem qMetallicCoeff_two_initial :
    qMetallicCoeff 2 0 = 1 ∧ qMetallicCoeff 2 1 = 1 ∧
      qMetallicCoeff 2 2 = 0 ∧ qMetallicCoeff 2 3 = 0 :=
  ⟨qMetallicCoeff_lt (by norm_num) (by omega), qMetallicCoeff_lt (by norm_num) (by omega),
   qMetallicCoeff_Ico (by norm_num) (by omega) (by omega),
   qMetallicCoeff_Ico (by norm_num) (by omega) (by omega)⟩

/-- Theorem 4.2 (`\label{thm:S-coeffs}`, `\eqref{s(n)}`): closed multinomial expression for
`κ_l(φ_2)` for all `l ≥ 4`, proved via formal Lagrange inversion over `ℤ[X]` and ordinary Bell
polynomials. -/
theorem qMetallicCoeff_two_cast_rat_eq_sum_multinomial {l : ℕ} (hl : 4 ≤ l) :
    (qMetallicCoeff 2 l : ℚ) =
      ∑ j ∈ Finset.Icc ((l + 1) / 3) ((l - 2) / 2),
        ∑ k ∈ Finset.Icc 0 ((j - 1) / 2),
          ((-1 : ℚ) ^ (j + l - 1) / (j : ℚ)) *
            (2 : ℚ) ^ (3 * (j : ℤ) - k - l + 1).toNat *
            (multinomialInt j [k, k + 1, (l : ℤ) - 2 - 2 * j - k,
              3 * (j : ℤ) - k - l + 1] : ℚ) := by
  let t : ℤ[X] := Polynomial.X
  let a : ℤ[X] := t * (t - 2)
  let b : ℤ[X] := -t ^ 3
  have hF_eq := diagEval_lagrangeQuadSeries_eq a b
  simp only [a, b, t, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_neg,
    Polynomial.coe_pow, Polynomial.coe_X, coe_two_poly] at hF_eq
  have hΦ2 : 1 + PowerSeries.X + PowerSeries.X ^ 3 * diagEval (lagrangeQuadSeries a b) =
      qMetallicSeries 2 := by
    refine qMetallicSeries_unique_quadratic (by norm_num) ?_
    rw [qMetallicR_two]
    simp only [Polynomial.coe_add, Polynomial.coe_neg, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_X, Polynomial.coe_pow, coe_two_poly]
    linear_combination PowerSeries.X ^ 3 * hF_eq
  have hcoeff_l : qMetallicCoeff 2 l =
      ∑ j ∈ Finset.Icc 1 (l - 3),
        (PowerSeries.coeff j (lagrangeQuadSeries a b)).coeff (l - 3 - j) := by
    rw [qMetallicCoeff_def, ← hΦ2, map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
      ite_eq_right (by omega), ite_eq_right (by omega), zero_add, zero_add,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega)]
    exact coeff_diagEval_lagrangeQuadSeries a b (l - 3)
  have hterm_j : ∀ j ∈ Finset.Icc 1 (l - 3),
      ((PowerSeries.coeff j (lagrangeQuadSeries a b)).coeff (l - 3 - j) : ℚ) =
        ∑ k ∈ Finset.Icc 0 ((j - 1) / 2),
          ((-1 : ℚ) ^ (j + l - 1) / (j : ℚ)) *
            (2 : ℚ) ^ (3 * (j : ℤ) - k - l + 1).toNat *
            (multinomialInt j [k, k + 1, (l : ℤ) - 2 - 2 * j - k,
              3 * (j : ℤ) - k - l + 1] : ℚ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq := congrArg (Int.cast (R := ℚ)) (mul_coeff_lagrangeQuadSeries a b hj.1 (l - 3 - j))
    push_cast at hq
    apply mul_left_cancel₀ hj_ne
    rw [hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hpow : a ^ (j - 1 - 2 * k) * b ^ k =
        Polynomial.C ((-1 : ℤ) ^ k) * (Polynomial.X ^ (3 * k) * a ^ (j - 1 - 2 * k)) := by
      have hneg : b ^ k = Polynomial.C ((-1 : ℤ) ^ k) * Polynomial.X ^ (3 * k) := by
        simp only [b, t]; rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm 3 k,
          map_pow, map_neg, map_one]
      rw [hneg]; ring
    rw [hpow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    by_cases hcond : 0 ≤ (l : ℤ) - 2 - 2 * j - k ∧ 0 ≤ 3 * (j : ℤ) - k - l + 1
    · rw [ite_eq_left (by omega : 3 * k ≤ l - 3 - j), coeff_X_mul_X_sub_two_pow,
        ite_eq_left (by omega)]
      set c := ((l : ℤ) - 2 - 2 * j - k).toNat
      set d := (3 * (j : ℤ) - k - l + 1).toNat
      rw [show l - 3 - j - 3 * k - (j - 1 - 2 * k) = c by omega,
        show 2 * (j - 1 - 2 * k) - (l - 3 - j - 3 * k) = d by omega]
      have hm4 : multinomialInt j [(k : ℤ), (k + 1 : ℤ), (l : ℤ) - 2 - 2 * j - k,
          3 * (j : ℤ) - k - l + 1] =
          j.choose (k + 1) * (j - 1 - k).choose k * (j - 1 - 2 * k).choose c := by
        rw [← Int.toNat_of_nonneg hcond.1, ← Int.toNat_of_nonneg hcond.2,
          show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
          multinomialInt_four (by omega : k + (k + 1) + c + d = j),
          choose_mul_choose_comm (by omega : 2 * k + 1 ≤ j),
          show j - k - (k + 1) = j - 1 - 2 * k by omega]
      rw [hm4]
      have hsign : (-1 : ℚ) ^ k * (-1 : ℚ) ^ d = (-1 : ℚ) ^ (j + l - 1) := by
        rw [← pow_add]; exact neg_one_pow_eq_of_even_sub ⟨(j : ℤ) - l + 1, by omega⟩
      push_cast; field_simp [hj_ne]; rw [← hsign]; ring
    · have hm0 : multinomialInt j [(k : ℤ), (k + 1 : ℤ), (l : ℤ) - 2 - 2 * j - k,
          3 * (j : ℤ) - k - l + 1] = 0 := by
        rcases not_and_or.mp hcond with h1 | h2
        · exact multinomialInt_eq_zero_of_neg (x := (l : ℤ) - 2 - 2 * j - k) (by simp) (by omega)
        · exact multinomialInt_eq_zero_of_neg (x := 3 * (j : ℤ) - k - l + 1) (by simp) (by omega)
      rw [hm0, Nat.cast_zero, mul_zero, mul_zero]
      split_ifs with h3k
      · rw [coeff_X_mul_X_sub_two_pow, ite_eq_right (by omega)]; simp
      · simp
  rw [show (qMetallicCoeff 2 l : ℚ) = ∑ j ∈ Finset.Icc 1 (l - 3),
        ((PowerSeries.coeff j (lagrangeQuadSeries a b)).coeff (l - 3 - j) : ℚ) by
      simpa only [Int.cast_sum] using congrArg (Int.cast (R := ℚ)) hcoeff_l,
    Finset.sum_congr rfl hterm_j]
  have hsub : Finset.Icc ((l + 1) / 3) ((l - 2) / 2) ⊆ Finset.Icc 1 (l - 3) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj ⊢; omega
  refine (Finset.sum_subset hsub fun j hj hnot ↦ Finset.sum_eq_zero fun k hk ↦ ?_).symm
  rw [Finset.mem_Icc] at hj hnot hk
  have hm0 : multinomialInt j [(k : ℤ), (k + 1 : ℤ), (l : ℤ) - 2 - 2 * j - k,
      3 * (j : ℤ) - k - l + 1] = 0 := by
    by_cases hlow : j < (l + 1) / 3
    · exact multinomialInt_eq_zero_of_neg (x := 3 * (j : ℤ) - k - l + 1) (by simp) (by omega)
    · exact multinomialInt_eq_zero_of_neg (x := (l : ℤ) - 2 - 2 * j - k) (by simp) (by omega)
  dsimp only; rw [hm0, Nat.cast_zero, mul_zero]

/-- Theorem 4.2 (`\eqref{s(n)}`) stated with explicit `Nat.ceil` and `Nat.floor` bounds. -/
theorem qMetallicCoeff_two_cast_rat_eq_sum_multinomial_ceil_floor {l : ℕ} (hl : 4 ≤ l) :
    (qMetallicCoeff 2 l : ℚ) =
      ∑ j ∈ Finset.Icc (Nat.ceil (((l : ℚ) - 1) / 3)) (Nat.floor (((l : ℚ) - 2) / 2)),
        ∑ k ∈ Finset.Icc 0 (Nat.floor (((j : ℚ) - 1) / 2)),
          ((-1 : ℚ) ^ (j + l - 1) / (j : ℚ)) *
            (2 : ℚ) ^ (3 * (j : ℤ) - k - l + 1).toNat *
            (multinomialInt j [k, k + 1, (l : ℤ) - 2 - 2 * j - k,
              3 * (j : ℤ) - k - l + 1] : ℚ) := by
  rw [ceil_sub_one_div_three (by omega), floor_sub_two_div_two (by omega),
    qMetallicCoeff_two_cast_rat_eq_sum_multinomial hl]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; rw [floor_sub_one_div_two (by omega)]

/-! ### Remark 4.3: Binomial form, Motzkin identity, and sign/monotonicity witnesses -/

/-- Remark 4.3: binomial-product form of `κ_l(φ_2)` for all `l ≥ 4`. -/
theorem qMetallicCoeff_two_cast_rat_eq_sum_choose {l : ℕ} (hl : 4 ≤ l) :
    (qMetallicCoeff 2 l : ℚ) =
      ∑ j ∈ Finset.Icc ((l + 1) / 3) ((l - 2) / 2),
        ∑ k ∈ Finset.Icc 0 ((j - 1) / 2),
          ((-1 : ℚ) ^ (j + l - 1) / (j : ℚ)) *
            (2 : ℚ) ^ (3 * (j : ℤ) - k - l + 1).toNat *
            ((Nat.chooseInt j ((j : ℤ) - k) * Nat.chooseInt (j - k) ((j : ℤ) - 2 * k - 1) *
              Nat.chooseInt (j - 2 * k - 1) (3 * (j : ℤ) - k - l + 1) : ℕ) : ℚ) := by
  rw [qMetallicCoeff_two_cast_rat_eq_sum_multinomial hl]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hj hk
  congr 1; apply congrArg (Nat.cast (R := ℚ))
  by_cases hcond : 0 ≤ (l : ℤ) - 2 - 2 * j - k ∧ 0 ≤ 3 * (j : ℤ) - k - l + 1
  · set c := ((l : ℤ) - 2 - 2 * j - k).toNat
    set d := (3 * (j : ℤ) - k - l + 1).toNat
    rw [← Int.toNat_of_nonneg hcond.1, ← Int.toNat_of_nonneg hcond.2,
      show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
      multinomialInt_four (by omega : k + (k + 1) + c + d = j),
      show (j : ℤ) - k = ((j - k : ℕ) : ℤ) by omega,
      show (j : ℤ) - 2 * k - 1 = ((j - 2 * k - 1 : ℕ) : ℤ) by omega,
      Nat.chooseInt_natCast, Nat.chooseInt_natCast, Nat.chooseInt_natCast,
      Nat.choose_symm (by omega : k ≤ j),
      show (j - k).choose (j - 2 * k - 1) = (j - k).choose (k + 1) by
        rw [← Nat.choose_symm (by omega : k + 1 ≤ j - k)]; congr 1; omega,
      show j - k - (k + 1) = j - 2 * k - 1 by omega,
      show (j - 2 * k - 1).choose d = (j - 2 * k - 1).choose c by
        rw [← Nat.choose_symm (by omega : c ≤ j - 2 * k - 1)]; congr 1; omega]
  · rcases not_and_or.mp hcond with hc | hd
    · rw [multinomialInt_eq_zero_of_neg (x := (l : ℤ) - 2 - 2 * j - k) (by simp) (not_le.mp hc)]
      by_cases hd0 : 0 ≤ 3 * (j : ℤ) - k - l + 1
      · rw [← Int.toNat_of_nonneg hd0, Nat.chooseInt_natCast, Nat.choose_eq_zero_of_lt (by omega),
          mul_zero]
      · rw [Nat.chooseInt_of_neg _ (not_le.mp hd0), mul_zero]
    · rw [multinomialInt_eq_zero_of_neg (x := 3 * (j : ℤ) - k - l + 1) (by simp) (not_le.mp hd),
        Nat.chooseInt_of_neg _ (not_le.mp hd), mul_zero]

/-- Remark 4.3 (L906–907): binomial-to-multinomial identity for the Motzkin numbers `M_l`. -/
theorem motzkin_sum_choose_eq_sum_multinomial (l : ℕ) :
    ∑ k ∈ Finset.Icc 0 (l / 2),
        (1 / (k + 1 : ℚ)) * (l.choose (2 * k) : ℚ) * ((2 * k).choose k : ℚ) =
      ∑ k ∈ Finset.Icc 0 (l / 2),
        (1 / (l + 1 : ℚ)) * (multinomialInt (l + 1) [k, k + 1, (l : ℤ) - 2 * k] : ℚ) := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hnat : (l + 1) * l.choose (2 * k) * (2 * k).choose k =
      (k + 1) * multinomialInt (l + 1) [k, k + 1, (l : ℤ) - 2 * k] := by
    rw [show (l : ℤ) - 2 * k = ((l - 2 * k : ℕ) : ℤ) by omega,
      show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
      multinomialInt_three (by omega : k + (k + 1) + (l - 2 * k) = l + 1)]
    have hpos : 0 < Nat.factorial k * Nat.factorial (k + 1) * Nat.factorial (l - 2 * k) :=
      Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ l by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    have h3 := Nat.choose_mul_factorial_mul_factorial (show k ≤ l + 1 by omega)
    have h4 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ l + 1 - k by omega)
    rw [show 2 * k - k = k by omega] at h2
    rw [show l + 1 - k - (k + 1) = l - 2 * k by omega] at h4
    calc (l + 1) * l.choose (2 * k) * (2 * k).choose k *
          (Nat.factorial k * Nat.factorial (k + 1) * Nat.factorial (l - 2 * k))
        = (k + 1) * (l + 1) *
            (l.choose (2 * k) * ((2 * k).choose k * Nat.factorial k * Nat.factorial k) *
              Nat.factorial (l - 2 * k)) := by rw [Nat.factorial_succ]; ring
      _ = (k + 1) * Nat.factorial (l + 1) := by rw [h2, h1, Nat.factorial_succ]; ring
      _ = (k + 1) * ((l + 1).choose k * Nat.factorial k *
            ((l + 1 - k).choose (k + 1) * Nat.factorial (k + 1) *
              Nat.factorial (l - 2 * k))) := by rw [h4, h3]
      _ = (k + 1) * ((l + 1).choose k * (l + 1 - k).choose (k + 1)) *
            (Nat.factorial k * Nat.factorial (k + 1) * Nat.factorial (l - 2 * k)) := by ring
  have hq := congrArg (Nat.cast (R := ℚ)) hnat
  push_cast at hq
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hl1 : (l : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hk1, hl1]; linarith

/-- Remark 4.3 (L909): `κ_l(φ_2)` is neither alternating (`κ_7(φ_2) = 1 > 0`, `κ_8(φ_2) = 4 > 0`)
nor monotone in absolute value (`|κ_7(φ_2)| = 1 < 2 = |κ_6(φ_2)|`). -/
theorem qMetallicCoeff_two_not_alternating_not_monotone :
    0 < qMetallicCoeff 2 7 ∧ 0 < qMetallicCoeff 2 8 ∧
      |qMetallicCoeff 2 7| < |qMetallicCoeff 2 6| := by
  have h := qMetallicSeries_two_initial_coeffs
  have h6 : qMetallicCoeff 2 6 = -2 := by have := congrArg (fun xs ↦ xs[6]?) h; simpa using this
  have h7 : qMetallicCoeff 2 7 = 1 := by have := congrArg (fun xs ↦ xs[7]?) h; simpa using this
  have h8 : qMetallicCoeff 2 8 = 4 := by have := congrArg (fun xs ↦ xs[8]?) h; simpa using this
  rw [h6, h7, h8]; norm_num

/-! ### Theorem 4.4: Closed formula for the `q`-bronze ratio (`n = 3`) -/

/-- Initial coefficients `κ_0(φ_3) = κ_1(φ_3) = κ_2(φ_3) = 1`, `κ_3(φ_3) = κ_4(φ_3) = 0`
(Theorem 4.4). -/
theorem qMetallicCoeff_three_initial :
    qMetallicCoeff 3 0 = 1 ∧ qMetallicCoeff 3 1 = 1 ∧ qMetallicCoeff 3 2 = 1 ∧
      qMetallicCoeff 3 3 = 0 ∧ qMetallicCoeff 3 4 = 0 :=
  ⟨qMetallicCoeff_lt (by norm_num) (by omega), qMetallicCoeff_lt (by norm_num) (by omega),
   qMetallicCoeff_lt (by norm_num) (by omega),
   qMetallicCoeff_Ico (by norm_num) (by omega) (by omega),
   qMetallicCoeff_Ico (by norm_num) (by omega) (by omega)⟩

/-- Exact coefficient of `(X (X^2 - 2X - 1))^m * (-X^5)^k` in `ℤ[X]` via
`X^2 - 2X - 1 = -1 + X (X - 2)`. -/
private theorem coeff_bronzePoly (m k r : ℕ) :
    ((Polynomial.X * (Polynomial.X ^ 2 - 2 * Polynomial.X - 1) : ℤ[X]) ^ m *
        (-Polynomial.X ^ 5) ^ k).coeff r =
      ∑ i ∈ Finset.range (m + 1),
        if m + 5 * k + (m - i) ≤ r ∧ r ≤ m + 5 * k + 2 * (m - i) then
          (-1 : ℤ) ^ (k + i + (3 * m + 5 * k - 2 * i - r)) *
            (2 : ℤ) ^ (3 * m + 5 * k - 2 * i - r) *
            (m.choose i : ℤ) * ((m - i).choose (r - (2 * m + 5 * k - i)) : ℤ)
        else 0 := by
  have hexp : (Polynomial.X * (Polynomial.X ^ 2 - 2 * Polynomial.X - 1) : ℤ[X]) ^ m *
      (-Polynomial.X ^ 5) ^ k =
      ∑ i ∈ Finset.range (m + 1),
        Polynomial.C ((-1 : ℤ) ^ (k + i) * (m.choose i : ℤ)) *
          (Polynomial.X ^ (m + 5 * k) *
            (Polynomial.X * (Polynomial.X - 2) : ℤ[X]) ^ (m - i)) := by
    have hsplit : (Polynomial.X ^ 2 - 2 * Polynomial.X - 1 : ℤ[X]) =
        Polynomial.C (-1) + Polynomial.X * (Polynomial.X - 2) := by simp; ring
    have hneg : (-Polynomial.X ^ 5 : ℤ[X]) ^ k =
        Polynomial.C ((-1 : ℤ) ^ k) * Polynomial.X ^ (5 * k) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm 5 k, map_pow, map_neg, map_one]
    rw [mul_pow, hsplit, add_pow, hneg, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_pow, show ((m.choose i : ℕ) : ℤ[X]) = Polynomial.C (m.choose i : ℤ) by simp,
      pow_add, map_mul, map_mul, pow_add]; ring
  rw [hexp, ← Polynomial.lcoeff_apply (R := ℤ) r, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  by_cases hcond : m + 5 * k + (m - i) ≤ r ∧ r ≤ m + 5 * k + 2 * (m - i)
  · rw [ite_eq_left hcond, ite_eq_left (by omega : m + 5 * k ≤ r), coeff_X_mul_X_sub_two_pow,
      ite_eq_left (by omega),
      show 2 * (m - i) - (r - (m + 5 * k)) = 3 * m + 5 * k - 2 * i - r by omega,
      show r - (m + 5 * k) - (m - i) = r - (2 * m + 5 * k - i) by omega, pow_add]; ring
  · rw [ite_eq_right hcond]
    split_ifs with hr
    · rw [coeff_X_mul_X_sub_two_pow, ite_eq_right (by omega), mul_zero]
    · simp

/-- Theorem 4.4 (`\label{thm:B-coeffs}`, `\eqref{b(n)}`): closed multinomial expression for
`κ_l(φ_3)` for all `l ≥ 5`, proved via formal Lagrange inversion over `ℤ[X]` and ordinary Bell
polynomials. -/
theorem qMetallicCoeff_three_cast_rat_eq_sum_multinomial {l : ℕ} (hl : 5 ≤ l) :
    (qMetallicCoeff 3 l : ℚ) =
      ∑ j ∈ Finset.Icc ((l + 1) / 4) ((l - 4) / 2),
        ∑ k ∈ Finset.Icc 0 ((j - 1) / 2),
          ∑ i ∈ Finset.Icc 0 (4 * (j : ℤ) - k - l + 2).toNat,
            ((-1 : ℚ) ^ (l + i) / (j : ℚ)) *
              (2 : ℚ) ^ (4 * (j : ℤ) - k - 2 * i - l + 2).toNat *
              (multinomialInt j [k, k + 1, i, (l : ℤ) - 3 - 3 * j - k + i,
                4 * (j : ℤ) - k - 2 * i - l + 2] : ℚ) := by
  let t : ℤ[X] := Polynomial.X
  let a : ℤ[X] := t * (t ^ 2 - 2 * t - 1)
  let b : ℤ[X] := -t ^ 5
  have hF_eq := diagEval_lagrangeQuadSeries_eq a b
  simp only [a, b, t, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_neg,
    Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_one, coe_two_poly] at hF_eq
  have hΦ3 : 1 + PowerSeries.X + PowerSeries.X ^ 2 +
      PowerSeries.X ^ 5 * diagEval (lagrangeQuadSeries a b) = qMetallicSeries 3 := by
    refine qMetallicSeries_unique_quadratic (by norm_num) ?_
    rw [qMetallicR_three]
    simp only [Polynomial.coe_add, Polynomial.coe_neg, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_X, Polynomial.coe_pow, coe_two_poly]
    linear_combination PowerSeries.X ^ 5 * hF_eq
  rcases eq_or_lt_of_le hl with rfl | hl6
  · rw [qMetallicCoeff_Ico (by norm_num) (by omega) (by omega), Int.cast_zero]; simp
  have hcoeff_l : qMetallicCoeff 3 l =
      ∑ j ∈ Finset.Icc 1 (l - 5),
        (PowerSeries.coeff j (lagrangeQuadSeries a b)).coeff (l - 5 - j) := by
    rw [qMetallicCoeff_def, ← hΦ3, map_add, map_add, map_add, PowerSeries.coeff_one,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), zero_add, zero_add, zero_add,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega)]
    exact coeff_diagEval_lagrangeQuadSeries a b (l - 5)
  have hterm_j : ∀ j ∈ Finset.Icc 1 (l - 5),
      ((PowerSeries.coeff j (lagrangeQuadSeries a b)).coeff (l - 5 - j) : ℚ) =
        ∑ k ∈ Finset.Icc 0 ((j - 1) / 2),
          ∑ i ∈ Finset.Icc 0 (4 * (j : ℤ) - k - l + 2).toNat,
            ((-1 : ℚ) ^ (l + i) / (j : ℚ)) *
              (2 : ℚ) ^ (4 * (j : ℤ) - k - 2 * i - l + 2).toNat *
              (multinomialInt j [k, k + 1, i, (l : ℤ) - 3 - 3 * j - k + i,
                4 * (j : ℤ) - k - 2 * i - l + 2] : ℚ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq := congrArg (Int.cast (R := ℚ)) (mul_coeff_lagrangeQuadSeries a b hj.1 (l - 5 - j))
    push_cast at hq
    apply mul_left_cancel₀ hj_ne
    rw [hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    set m := j - 1 - 2 * k
    rw [coeff_bronzePoly m k (l - 5 - j)]
    push_cast; rw [Finset.mul_sum, Finset.mul_sum]
    let B := max m (4 * (j : ℤ) - k - l + 2).toNat
    let fL : ℕ → ℚ := fun i ↦
      ((j.choose (k + 1) : ℚ) * ((j - 1 - k).choose k : ℚ)) *
        if m + 5 * k + (m - i) ≤ l - 5 - j ∧ l - 5 - j ≤ m + 5 * k + 2 * (m - i) then
          (-1 : ℚ) ^ (k + i + (3 * m + 5 * k - 2 * i - (l - 5 - j))) *
            (2 : ℚ) ^ (3 * m + 5 * k - 2 * i - (l - 5 - j)) *
            (m.choose i : ℚ) * ((m - i).choose (l - 5 - j - (2 * m + 5 * k - i)) : ℚ)
        else 0
    let fR : ℕ → ℚ := fun i ↦
      (j : ℚ) * (((-1 : ℚ) ^ (l + i) / (j : ℚ)) *
        (2 : ℚ) ^ (4 * (j : ℤ) - k - 2 * i - l + 2).toNat *
        (multinomialInt j [k, k + 1, i, (l : ℤ) - 3 - 3 * j - k + i,
          4 * (j : ℤ) - k - 2 * i - l + 2] : ℚ))
    change ∑ i ∈ Finset.range (m + 1), fL i =
      ∑ i ∈ Finset.Icc 0 (4 * (j : ℤ) - k - l + 2).toNat, fR i
    have hL : ∑ i ∈ Finset.range (m + 1), fL i = ∑ i ∈ Finset.Icc 0 B, fL i := by
      refine Finset.sum_subset
        (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega) fun i _ hnot ↦ ?_
      rw [Finset.mem_range] at hnot
      simp only [fL, Nat.choose_eq_zero_of_lt (by omega : m < i)]; split_ifs <;> simp
    have hR : ∑ i ∈ Finset.Icc 0 (4 * (j : ℤ) - k - l + 2).toNat, fR i =
        ∑ i ∈ Finset.Icc 0 B, fR i := by
      refine Finset.sum_subset (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
        fun i _ hnot ↦ ?_
      rw [Finset.mem_Icc] at hnot
      have hm0 : multinomialInt j [(k : ℤ), (k + 1 : ℤ), (i : ℤ),
          (l : ℤ) - 3 - 3 * j - k + i, 4 * (j : ℤ) - k - 2 * i - l + 2] = 0 :=
        multinomialInt_eq_zero_of_neg (x := 4 * (j : ℤ) - k - 2 * i - l + 2) (by simp) (by omega)
      simp only [fR, hm0, Nat.cast_zero, mul_zero]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [fL, fR]
    by_cases hcond :
        0 ≤ (l : ℤ) - 3 - 3 * j - k + i ∧ 0 ≤ 4 * (j : ℤ) - k - 2 * i - l + 2
    · rw [ite_eq_left (by omega : m + 5 * k + (m - i) ≤ l - 5 - j ∧
        l - 5 - j ≤ m + 5 * k + 2 * (m - i))]
      set α := ((l : ℤ) - 3 - 3 * j - k + i).toNat
      set β := (4 * (j : ℤ) - k - 2 * i - l + 2).toNat
      rw [show l - 5 - j - (2 * m + 5 * k - i) = α by omega,
        show 3 * m + 5 * k - 2 * i - (l - 5 - j) = β by omega]
      have hm5 : multinomialInt j [(k : ℤ), (k + 1 : ℤ), (i : ℤ),
          (l : ℤ) - 3 - 3 * j - k + i, 4 * (j : ℤ) - k - 2 * i - l + 2] =
          j.choose (k + 1) * (j - 1 - k).choose k * m.choose i * (m - i).choose α := by
        rw [← Int.toNat_of_nonneg hcond.1, ← Int.toNat_of_nonneg hcond.2,
          show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
          multinomialInt_five (by omega : k + (k + 1) + i + α + β = j),
          choose_mul_choose_comm (by omega : 2 * k + 1 ≤ j),
          show j - k - (k + 1) = m by omega]
      rw [hm5]
      have hsign : (-1 : ℚ) ^ (k + i + β) = (-1 : ℚ) ^ (l + i) :=
        neg_one_pow_eq_of_even_sub ⟨2 * (j : ℤ) - l - i + 1, by omega⟩
      push_cast; field_simp [hj_ne]; rw [hsign]; ring
    · have hm0 : multinomialInt j [(k : ℤ), (k + 1 : ℤ), (i : ℤ),
          (l : ℤ) - 3 - 3 * j - k + i, 4 * (j : ℤ) - k - 2 * i - l + 2] = 0 := by
        rcases not_and_or.mp hcond with h1 | h2
        · exact multinomialInt_eq_zero_of_neg (x := (l : ℤ) - 3 - 3 * j - k + i)
            (by simp) (by omega)
        · exact multinomialInt_eq_zero_of_neg (x := 4 * (j : ℤ) - k - 2 * i - l + 2)
            (by simp) (by omega)
      rw [hm0, Nat.cast_zero, mul_zero, mul_zero]
      by_cases him : i ≤ m
      · rw [ite_eq_right (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega : m < i)]; split_ifs <;> simp
  rw [show (qMetallicCoeff 3 l : ℚ) = ∑ j ∈ Finset.Icc 1 (l - 5),
        ((PowerSeries.coeff j (lagrangeQuadSeries a b)).coeff (l - 5 - j) : ℚ) by
      simpa only [Int.cast_sum] using congrArg (Int.cast (R := ℚ)) hcoeff_l,
    Finset.sum_congr rfl hterm_j]
  have hsub : Finset.Icc ((l + 1) / 4) ((l - 4) / 2) ⊆ Finset.Icc 1 (l - 5) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj ⊢; omega
  refine (Finset.sum_subset hsub fun j hj hnot ↦
    Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun i hi ↦ ?_).symm
  rw [Finset.mem_Icc] at hj hnot hk hi
  have hm0 : multinomialInt j [(k : ℤ), (k + 1 : ℤ), (i : ℤ),
      (l : ℤ) - 3 - 3 * j - k + i, 4 * (j : ℤ) - k - 2 * i - l + 2] = 0 := by
    by_cases h1 : (l : ℤ) - 3 - 3 * j - k + i < 0
    · exact multinomialInt_eq_zero_of_neg (x := (l : ℤ) - 3 - 3 * j - k + i) (by simp) h1
    · exact multinomialInt_eq_zero_of_neg (x := 4 * (j : ℤ) - k - 2 * i - l + 2)
        (by simp) (by omega)
  dsimp only; rw [hm0, Nat.cast_zero, mul_zero]

/-- Theorem 4.4 (`\eqref{b(n)}`) stated with explicit `Nat.ceil` and `Nat.floor` bounds. -/
theorem qMetallicCoeff_three_cast_rat_eq_sum_multinomial_ceil_floor {l : ℕ} (hl : 5 ≤ l) :
    (qMetallicCoeff 3 l : ℚ) =
      ∑ j ∈ Finset.Icc (Nat.ceil (((l : ℚ) - 2) / 4)) (Nat.floor (((l : ℚ) - 4) / 2)),
        ∑ k ∈ Finset.Icc 0 (Nat.floor (((j : ℚ) - 1) / 2)),
          ∑ i ∈ Finset.Icc 0 (4 * (j : ℤ) - k - l + 2).toNat,
            ((-1 : ℚ) ^ (l + i) / (j : ℚ)) *
              (2 : ℚ) ^ (4 * (j : ℤ) - k - 2 * i - l + 2).toNat *
              (multinomialInt j [k, k + 1, i, (l : ℤ) - 3 - 3 * j - k + i,
                4 * (j : ℤ) - k - 2 * i - l + 2] : ℚ) := by
  rw [ceil_sub_two_div_four (by omega), floor_sub_four_div_two (by omega),
    qMetallicCoeff_three_cast_rat_eq_sum_multinomial hl]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; rw [floor_sub_one_div_two (by omega)]

/-- Remark following Theorem 4.4 (L1015): `κ_l(φ_3)` is neither alternating
(`κ_8(φ_3) = -1 < 0`, `κ_9(φ_3) = -2 < 0`) nor monotone in absolute value
(`|κ_{12}(φ_3)| = 1 < 4 = |κ_{11}(φ_3)|`). -/
theorem qMetallicCoeff_three_not_alternating_not_monotone :
    qMetallicCoeff 3 8 < 0 ∧ qMetallicCoeff 3 9 < 0 ∧
      |qMetallicCoeff 3 12| < |qMetallicCoeff 3 11| := by
  have h := qMetallicSeries_three_initial_coeffs
  have h8 : qMetallicCoeff 3 8 = -1 := by have := congrArg (fun xs ↦ xs[8]?) h; simpa using this
  have h9 : qMetallicCoeff 3 9 = -2 := by have := congrArg (fun xs ↦ xs[9]?) h; simpa using this
  have h11 : qMetallicCoeff 3 11 = 4 := by have := congrArg (fun xs ↦ xs[11]?) h; simpa using this
  have h12 : qMetallicCoeff 3 12 = 1 := by have := congrArg (fun xs ↦ xs[12]?) h; simpa using this
  rw [h8, h9, h11, h12]; norm_num

end Papers.arxiv_2604_19898
