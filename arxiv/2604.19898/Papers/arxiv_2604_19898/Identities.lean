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

public import Papers.arxiv_2604_19898.QMetallic

import Papers.arxiv_2604_19898.QRealSymmetries

/-!
# Remarkable Identities and Functional Symmetries for `q`-Metallic Numbers

This module formalizes Section 6 of Emmanuel Pedon, *Analytical
properties of `q`-metallic numbers*, `arXiv:2604.19898v2`:

* Modular `PSL(2, ℤ)` and `PGL(2, ℤ)` equivariance identities for `[-1/φ_n]_q`, `[-φ_n]_q`, and
  `[1/φ_n]_q` (`\eqref{inv2phin}` L1401 and L1405–1407).
* Proposition 6.1 (`\eqref{rel1}`–`\eqref{rel4}`): linear relations linking `[φ_n]_q`,
  `[1/φ_n]_q`, `[-φ_n]_q`, and `[-1/φ_n]_q`, together with the conjugate square-root formula
  `\eqref{rel3b}` in `LaurentSeries ℚ`.
* Corollary 6.2 (`\label{cor-Laurent}`, `\eqref{crin}`): explicit Laurent coefficient formulas for
  `[1/φ_n]_q`, `[-1/φ_n]_q`, and `[-φ_n]_q` in terms of `κ_j(φ_n)` and the Laurent polynomial
  `α_n(q)`.
* Remark 6.3: explicit multiplicative inverse `1 / [φ_n]_q` and its exact
  Taylor coefficients in terms of `κ_j(φ_n)`.
* Example 6.4 (L1471–1487): initial Laurent/Taylor coefficients for `[1/φ_1]_q`, `[-φ_1]_q`,
  `[-1/φ_1]_q`, and `1 / [φ_1]_q`.
* Proposition 6.6 (`\label{phin1/q}`, L1523–1549): the `q ↦ q⁻¹` reflection identity for `R_n(q)`,
  complex algebraic branches of `Φ_n(q)`, and the real analytic branch on `(0, ∞)`, including the
  golden-ratio specialization `Φ_1(q⁻¹) - q⁻¹ = Φ_1(q) - q`.

All results are proved under standard Lean axioms.

## Source correspondence

* `q-metallic_AX_2026-09-24.tex` (`arXiv:2604.19898v2`):
  - `\eqref{inv2phin}` (L1401) and L1405–1407: `qReal_neg_inv_metallicMean`,
    `qReal_neg_metallicMean`, `qReal_inv_metallicMean`.
  - Proposition 6.1 (`\eqref{rel1}`–`\eqref{rel4}`, `\eqref{Phin-FE2}`, L1411–1438):
    `qReal_metallicMean_eq_shift_inv`, `qReal_neg_inv_metallicMean_eq_shift_neg`,
    `qReal_metallicMean_sub_qMetallicR_div`, `qReal_neg_inv_metallicMean_eq_sub`,
    `two_mul_qVar_mul_qReal_neg_inv_metallicMean`, `qReal_metallicMean_eq_sub_shift_neg`.
  - Corollary 6.2 (`\label{cor-Laurent}`, `\eqref{crin}`, L1442–1457): `qMetallicAlpha`,
    `qMetallicAlpha_eq_formula`, `coeff_qMetallicAlpha`, `qCoeff_inv_metallicMean`,
    `qCoeff_inv_metallicMean_of_lt`, `qCoeff_inv_metallicMean_self`,
    `qCoeff_inv_metallicMean_of_gt`, `qReal_neg_inv_metallicMean_decomp`,
    `qCoeff_neg_inv_metallicMean`, `qCoeff_neg_inv_metallicMean_of_gt`,
    `qReal_neg_metallicMean_eq_alpha_sub`, `qCoeff_neg_metallicMean`.
  - Remark 6.3 (`\label{rem-Laurent}`, L1463–1468): `inv_qReal_metallicMean_eq`,
    `coeff_inv_qReal_metallicMean`, `coeff_inv_qReal_metallicMean_of_neg`,
    `coeff_inv_qReal_metallicMean_of_ge`.
  - Example 6.4 (L1471–1487): `qCoeff_inv_metallicMean_one_initial`,
    `qCoeff_neg_metallicMean_one_initial`, `qCoeff_neg_inv_metallicMean_one_initial`,
    `coeff_inv_qReal_metallicMean_one_initial`.
  - Proposition 6.6 (`\label{phin1/q}`, L1523–1549): `aeval_qMetallicR_inv_mul`,
    `aeval_qMetallicP_inv_mul`, `qMetallicBranch_inv_identity`,
    `qMetallicBranch_one_inv_identity`, `qMetallicReal`, `aeval_qMetallicP_pos`,
    `qMetallicReal_inv_identity`, `qMetallicReal_one_inv_identity`.

## Formalization notes

* In the proof of Proposition 6.6 (L1542 and L1546), the intermediate reflection formula for
  `R_n(1/q)` prints `2(1 + q^n)(1 + q)` in place of `2(1 + q^n)(1 - q)`. The counterexample
  `qMetallicR_inv_proof_formula_ne` certifies this discrepancy at `n = 1, q = 2`, while the
  proposition statement `\eqref{phin1/q}` itself holds as stated and is proved via the corrected
  identity `aeval_qMetallicR_inv_mul`.
-/

public section

namespace Papers.arxiv_2604_19898

open scoped Polynomial

/-! ### Opening Modular Equivariance Identities (L1401–1408) -/

/-- Modular inversion relation (`\eqref{inv2phin}`):
`[-1/φ_n]_q = -(q [φ_n]_q)⁻¹` in `LaurentSeries ℤ`. -/
theorem qReal_neg_inv_metallicMean (n : ℕ) :
    qReal (-(GenContFract.metallicMean (n : ℝ))⁻¹) =
      -(qVar * qReal (GenContFract.metallicMean (n : ℝ)))⁻¹ :=
  qReal_neg_inv (GenContFract.metallicMean_pos (n : ℝ)).ne'

/-- `PGL(2, ℤ)` negation relation (L1406) for `[-φ_n]_q`. -/
theorem qReal_neg_metallicMean {n : ℕ} (hn : 1 ≤ n) :
    qReal (-GenContFract.metallicMean (n : ℝ)) =
      (-qReal (GenContFract.metallicMean (n : ℝ)) + 1 - qVar⁻¹) /
        ((qVar - 1) * qReal (GenContFract.metallicMean (n : ℝ)) + 1) :=
  qReal_neg_of_irrational (GenContFract.irrational_metallicMean hn)

/-- `PGL(2, ℤ)` reciprocal relation (L1407) for `[1/φ_n]_q`. -/
theorem qReal_inv_metallicMean {n : ℕ} (hn : 1 ≤ n) :
    qReal (GenContFract.metallicMean (n : ℝ))⁻¹ =
      ((qVar - 1) * qReal (GenContFract.metallicMean (n : ℝ)) + 1) /
        (qVar * qReal (GenContFract.metallicMean (n : ℝ)) + 1 - qVar) :=
  qReal_inv_of_irrational (GenContFract.irrational_metallicMean hn)

/-! ### Proposition 6.1 (`\eqref{rel1}`–`\eqref{rel4}`) -/

private theorem coe_qMetallicR_eq_laurent (n : ℕ) :
    (((qMetallicR n : PowerSeries ℤ) : LaurentSeries ℤ)) =
      qVar * qIntZ n + (qVar ^ (n : ℤ) + 1) * (qVar - 1) := by
  have h1 : (((qIntPoly n : PowerSeries ℤ) : LaurentSeries ℤ)) = qIntZ n := by
    rw [qIntZ_natCast]
    congr 1
    ext k
    rw [Polynomial.coeff_coe, coeff_qIntPoly, coeff_qIntNat]
  rw [qMetallicR_def]
  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
    Polynomial.coe_one, Polynomial.coe_sub, PowerSeries.coe_add, PowerSeries.coe_mul,
    PowerSeries.coe_pow, PowerSeries.coe_one, PowerSeries.coe_sub, coe_X_eq_qVar, h1, zpow_natCast]

private theorem qReal_metallicMean_quadratic_laurent {n : ℕ} (hn : 1 ≤ n) :
    qVar * qReal (GenContFract.metallicMean (n : ℝ)) ^ 2 =
      (((qMetallicR n : PowerSeries ℤ) : LaurentSeries ℤ)) *
        qReal (GenContFract.metallicMean (n : ℝ)) + 1 := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℤ) (qMetallicSeries_quadratic_eq hn)
  simpa only [map_mul, map_pow, map_add, map_one, coe_X_eq_qVar, coe_qMetallicSeries n] using h

/-- Proposition 6.1 (`\eqref{rel1}`): `[φ_n]_q = q^n [1/φ_n]_q + [n]_q` for all `n : ℕ`. -/
theorem qReal_metallicMean_eq_shift_inv (n : ℕ) :
    qReal (GenContFract.metallicMean (n : ℝ)) =
      qVar ^ (n : ℤ) * qReal (GenContFract.metallicMean (n : ℝ))⁻¹ + qIntZ n := by
  have h : GenContFract.metallicMean (n : ℝ) =
      (GenContFract.metallicMean (n : ℝ))⁻¹ + ((n : ℤ) : ℝ) := by
    push_cast
    linarith [GenContFract.metallicMean_sub_inv (n : ℝ)]
  nth_rw 1 [h]
  exact qReal_add_int _ (n : ℤ)

/-- Proposition 6.1 (`\eqref{rel2}`): `[-1/φ_n]_q = q^n [-φ_n]_q + [n]_q` for all `n : ℕ`. -/
theorem qReal_neg_inv_metallicMean_eq_shift_neg (n : ℕ) :
    qReal (-(GenContFract.metallicMean (n : ℝ))⁻¹) =
      qVar ^ (n : ℤ) * qReal (-GenContFract.metallicMean (n : ℝ)) + qIntZ n := by
  have h : -(GenContFract.metallicMean (n : ℝ))⁻¹ =
      -GenContFract.metallicMean (n : ℝ) + ((n : ℤ) : ℝ) := by
    push_cast
    linarith [GenContFract.metallicMean_sub_inv (n : ℝ)]
  nth_rw 1 [h]
  exact qReal_add_int _ (n : ℤ)

/-- Functional equation in Laurent form (`\eqref{Phin-FE2}`):
`[φ_n]_q - R_n(q) / q = (q [φ_n]_q)⁻¹` for all `n ≥ 1`. -/
theorem qReal_metallicMean_sub_qMetallicR_div {n : ℕ} (hn : 1 ≤ n) :
    qReal (GenContFract.metallicMean (n : ℝ)) -
        (((qMetallicR n : PowerSeries ℤ) : LaurentSeries ℤ)) / qVar =
      (qVar * qReal (GenContFract.metallicMean (n : ℝ)))⁻¹ := by
  have hφ_u : IsUnit (qReal (GenContFract.metallicMean (n : ℝ))) :=
    isUnit_qReal (GenContFract.metallicMean_pos (n : ℝ)).ne'
  apply laurentToRat_injective
  have hq := congrArg laurentToRat (qReal_metallicMean_quadratic_laurent hn)
  simp only [map_sub, map_add, map_mul, map_pow, map_one,
    laurentToRat_div_of_isUnit _ isUnit_qVar,
    laurentToRat_inv_of_isUnit (isUnit_qVar.mul hφ_u)] at hq ⊢
  have hqv : laurentToRat qVar ≠ 0 := laurentToRat_ne_zero_of_isUnit isUnit_qVar
  have hφv : laurentToRat (qReal (GenContFract.metallicMean (n : ℝ))) ≠ 0 :=
    laurentToRat_ne_zero_of_isUnit hφ_u
  field_simp [hqv, hφv]
  linear_combination hq

/-- Proposition 6.1 (`\eqref{rel3}`):
`[-1/φ_n]_q = [n]_q + (q^n + 1)(q - 1) / q - [φ_n]_q` for all `n ≥ 1`. -/
theorem qReal_neg_inv_metallicMean_eq_sub {n : ℕ} (hn : 1 ≤ n) :
    qReal (-(GenContFract.metallicMean (n : ℝ))⁻¹) =
      qIntZ n + (qVar ^ (n : ℤ) + 1) * (qVar - 1) / qVar -
        qReal (GenContFract.metallicMean (n : ℝ)) := by
  apply laurentToRat_injective
  have h1 := congrArg laurentToRat (qReal_neg_inv_metallicMean n)
  have h2 := congrArg laurentToRat (qReal_metallicMean_sub_qMetallicR_div hn)
  have h3 := congrArg laurentToRat (coe_qMetallicR_eq_laurent n)
  have hqv : laurentToRat qVar ≠ 0 := laurentToRat_ne_zero_of_isUnit isUnit_qVar
  simp only [map_neg, map_sub, map_add, map_mul, map_one,
    laurentToRat_div_of_isUnit _ isUnit_qVar] at h1 h2 h3 ⊢
  rw [h1, ← h2, h3]
  field_simp [hqv]
  ring

/-- Proposition 6.1 (`\eqref{rel3b}`): conjugate square-root formula in `LaurentSeries ℚ`,
`2 q [-1/φ_n]_q = R_n(q) - √(P_n(q))` for all `n ≥ 1`. -/
theorem two_mul_qVar_mul_qReal_neg_inv_metallicMean {n : ℕ} (hn : 1 ≤ n) :
    2 * laurentToRat qVar * laurentToRat (qReal (-(GenContFract.metallicMean (n : ℝ))⁻¹)) =
      (((qMetallicR n : PowerSeries ℤ).map (Int.castRingHom ℚ) : PowerSeries ℚ) :
        LaurentSeries ℚ) -
      (PowerSeries.posSqrt ((qMetallicP n : PowerSeries ℤ).map (Int.castRingHom ℚ)) :
        LaurentSeries ℚ) := by
  have hrel := congrArg laurentToRat (qReal_neg_inv_metallicMean_eq_sub hn)
  have hR := congrArg laurentToRat (coe_qMetallicR_eq_laurent n)
  have hqv : laurentToRat qVar ≠ 0 := laurentToRat_ne_zero_of_isUnit isUnit_qVar
  have hsqrt := congrArg (HahnSeries.ofPowerSeries ℤ ℚ)
    (two_mul_X_mul_qMetallicSeries_map (R := ℚ) hn)
  simp only [map_mul, map_ofNat, map_add] at hsqrt
  have hX : ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) = laurentToRat qVar := by
    rw [← coe_X_eq_qVar, laurentToRat_coe_powerSeries, PowerSeries.map_X]
  have hΦ : (((qMetallicSeries n).map (Int.castRingHom ℚ) : PowerSeries ℚ) : LaurentSeries ℚ) =
      laurentToRat (qReal (GenContFract.metallicMean (n : ℝ))) := by
    rw [← laurentToRat_coe_powerSeries, coe_qMetallicSeries n]
  rw [hX, hΦ] at hsqrt
  rw [laurentToRat_coe_powerSeries] at hR
  simp only [map_sub, map_add, map_mul, map_one,
    laurentToRat_div_of_isUnit _ isUnit_qVar] at hrel hR
  have hmul : laurentToRat qVar * laurentToRat (qReal (-(GenContFract.metallicMean (n : ℝ))⁻¹)) =
      (((qMetallicR n : PowerSeries ℤ).map (Int.castRingHom ℚ) : PowerSeries ℚ) :
        LaurentSeries ℚ) -
      laurentToRat qVar * laurentToRat (qReal (GenContFract.metallicMean (n : ℝ))) := by
    rw [hrel, hR]
    field_simp [hqv]
  linear_combination 2 * hmul - hsqrt

/-- Proposition 6.1 (`\eqref{rel4}`):
`[φ_n]_q = (q^n + 1)(q - 1) / q - q^n [-φ_n]_q` for all `n ≥ 1`. -/
theorem qReal_metallicMean_eq_sub_shift_neg {n : ℕ} (hn : 1 ≤ n) :
    qReal (GenContFract.metallicMean (n : ℝ)) =
      (qVar ^ (n : ℤ) + 1) * (qVar - 1) / qVar -
        qVar ^ (n : ℤ) * qReal (-GenContFract.metallicMean (n : ℝ)) := by
  have h2 := qReal_neg_inv_metallicMean_eq_shift_neg n
  have h3 := qReal_neg_inv_metallicMean_eq_sub hn
  linear_combination h3 - h2

/-! ### Corollary 6.2 (`\label{cor-Laurent}`, `\eqref{crin}`) -/

/-- The Laurent polynomial `α_n(q)` appearing in Corollary 6.2 (L1450–1456). -/
noncomputable def qMetallicAlpha (n : ℕ) : LaurentSeries ℤ :=
  if n = 1 then
    -qVar ^ (-2 : ℤ) - qVar⁻¹ + 1
  else if n = 2 then
    -qVar ^ (-3 : ℤ) - 2 * qVar⁻¹ + 1
  else
    -qVar ^ (-(n + 1 : ℤ)) -
      (∑ j ∈ Finset.Icc 2 (n - 1), qVar ^ (-(j : ℤ))) - 2 * qVar⁻¹ + 1

/-- Definitional unfolding of `qMetallicAlpha`. -/
theorem qMetallicAlpha_def (n : ℕ) :
    qMetallicAlpha n =
      if n = 1 then
        -qVar ^ (-2 : ℤ) - qVar⁻¹ + 1
      else if n = 2 then
        -qVar ^ (-3 : ℤ) - 2 * qVar⁻¹ + 1
      else
        -qVar ^ (-(n + 1 : ℤ)) -
          (∑ j ∈ Finset.Icc 2 (n - 1), qVar ^ (-(j : ℤ))) - 2 * qVar⁻¹ + 1 := by
  rfl

private theorem qVar_zpow_mul_qVar (k : ℤ) : qVar ^ k * qVar = qVar ^ (k + 1) := by
  rw [qVar_zpow_add, zpow_one]

private theorem qVar_inv_eq_zpow_neg_one : qVar⁻¹ = qVar ^ (-1 : ℤ) := by
  rw [qVar_zpow_neg, zpow_one]

private theorem coeff_qIntZ_nat (n : ℕ) (j : ℤ) :
    (qIntZ (n : ℤ)).coeff j = if 0 ≤ j ∧ j < n then 1 else 0 := by
  rw [qIntZ_natCast, PowerSeries.coeff_coe]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · rw [coeff_qIntNat]; split_ifs with h3 <;> omega
  · rw [coeff_qIntNat]; split_ifs with h3 <;> omega

private theorem coeff_qMetallicAlpha_formula {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    ((qVar ^ (n : ℤ) + 1) * (qVar - 1) * qVar ^ (-(n + 1 : ℤ)) -
        qVar ^ (-(n : ℤ)) * qIntZ n).coeff j =
      (if j = 0 then 1 else 0) - (if j = -1 then 1 else 0) +
        (if j = -(n : ℤ) then 1 else 0) - (if j = -(n + 1 : ℤ) then 1 else 0) -
        (if -(n : ℤ) ≤ j ∧ j < 0 then 1 else 0) := by
  have hexp : (qVar ^ (n : ℤ) + 1) * (qVar - 1) * qVar ^ (-(n + 1 : ℤ)) =
      1 - qVar ^ (-1 : ℤ) + qVar ^ (-(n : ℤ)) - qVar ^ (-(n + 1 : ℤ)) := by
    have h1 : qVar ^ (n : ℤ) * qVar * qVar ^ (-(n + 1 : ℤ)) = 1 := by
      rw [qVar_zpow_mul_qVar, ← qVar_zpow_add, add_neg_cancel, zpow_zero]
    have h2 : qVar ^ (n : ℤ) * qVar ^ (-(n + 1 : ℤ)) = qVar ^ (-1 : ℤ) := by
      rw [← qVar_zpow_add]; congr 1; omega
    have h3 : qVar * qVar ^ (-(n + 1 : ℤ)) = qVar ^ (-(n : ℤ)) := by
      rw [mul_comm, qVar_zpow_mul_qVar]; congr 1; omega
    linear_combination h1 - h2 + h3
  rw [hexp, HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_sub,
    HahnSeries.coeff_one, coeff_qVar_zpow, coeff_qVar_zpow, coeff_qVar_zpow, coeff_qVar_zpow_mul,
    coeff_qIntZ_nat]
  have hcond : (0 ≤ j - -(n : ℤ) ∧ j - -(n : ℤ) < (n : ℤ)) ↔ (-(n : ℤ) ≤ j ∧ j < 0) := by omega
  simp only [hcond]
  have : 1 ≤ n := hn
  split_ifs <;> omega

/-- Uniform closed form for `qMetallicAlpha n` (`n ≥ 1`):
`α_n(q) = (q^n + 1)(q - 1) q^{-(n+1)} - q^{-n} [n]_q`. -/
theorem qMetallicAlpha_eq_formula {n : ℕ} (hn : 1 ≤ n) :
    qMetallicAlpha n =
      (qVar ^ (n : ℤ) + 1) * (qVar - 1) * qVar ^ (-(n + 1 : ℤ)) -
        qVar ^ (-(n : ℤ)) * qIntZ n := by
  ext j
  rw [coeff_qMetallicAlpha_formula hn, qMetallicAlpha_def]
  have hqinv : qVar⁻¹ = qVar ^ (-1 : ℤ) := qVar_inv_eq_zpow_neg_one
  have h2q : (2 * qVar⁻¹).coeff j = if j = -1 then 2 else 0 := by
    rw [hqinv, two_mul, HahnSeries.coeff_add, coeff_qVar_zpow]
    split_ifs <;> omega
  by_cases h1 : n = 1
  · subst h1
    simp only [↓reduceIte, hqinv, HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_neg,
      coeff_qVar_zpow, HahnSeries.coeff_one]
    split_ifs <;> omega
  · by_cases h2 : n = 2
    · subst h2
      simp only [h1, ↓reduceIte, HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_neg,
        h2q, coeff_qVar_zpow, HahnSeries.coeff_one]
      split_ifs <;> omega
    · have hn3 : 3 ≤ n := by omega
      simp only [h1, h2, ↓reduceIte, HahnSeries.coeff_add, HahnSeries.coeff_sub,
        HahnSeries.coeff_neg, h2q, HahnSeries.coeff_sum, coeff_qVar_zpow, HahnSeries.coeff_one]
      have hsum : ∑ i ∈ Finset.Icc 2 (n - 1), (if j = -(i : ℤ) then (1 : ℤ) else 0) =
          if -((n - 1 : ℕ) : ℤ) ≤ j ∧ j ≤ -2 then 1 else 0 := by
        split_ifs with hj
        · refine (Finset.sum_eq_single (-j).toNat (fun i _ hi ↦ ?_) (fun hmem ↦ ?_)).trans ?_
          · split_ifs with hji
            · exfalso; apply hi; omega
            · rfl
          · exfalso; apply hmem; rw [Finset.mem_Icc]; omega
          · have hjeq : j = -(((-j).toNat : ℕ) : ℤ) := by omega
            split_ifs
            rfl
        · refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          split_ifs with hji
          · exfalso; apply hj; omega
          · rfl
      rw [hsum]
      split_ifs <;> omega

/-- Explicit Laurent coefficients of `α_n(q)` for all `n ≥ 1` and `j : ℤ`. -/
theorem coeff_qMetallicAlpha {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    (qMetallicAlpha n).coeff j =
      (if j = 0 then 1 else 0) - (if j = -1 then 1 else 0) +
        (if j = -(n : ℤ) then 1 else 0) - (if j = -(n + 1 : ℤ) then 1 else 0) -
        (if -(n : ℤ) ≤ j ∧ j < 0 then 1 else 0) := by
  rw [qMetallicAlpha_eq_formula hn, coeff_qMetallicAlpha_formula hn]

private theorem coeff_qReal_metallicMean_sub_qIntZ {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    (qReal (GenContFract.metallicMean (n : ℝ)) - qIntZ n).coeff k =
      if (2 * n : ℤ) ≤ k then qMetallicCoeff n k.toNat else 0 := by
  rw [HahnSeries.coeff_sub, ← coe_qMetallicSeries n, PowerSeries.coeff_coe, coeff_qIntZ_nat]
  by_cases hk0 : k < 0
  · have h1 : ¬ (2 * n : ℤ) ≤ k := by omega
    have h2 : ¬ (0 ≤ k ∧ k < (n : ℤ)) := by omega
    simp [hk0, h1, h2]
  · have hk_nn : 0 ≤ k := not_lt.mp hk0
    have hk_eq : k.natAbs = k.toNat := by omega
    simp only [hk0, ↓reduceIte, hk_eq, coeff_qMetallicSeries, ← qMetallicCoeff_eq_qCoeff]
    by_cases hkn : k < (n : ℤ)
    · have h1 : ¬ (2 * n : ℤ) ≤ k := by omega
      simp only [hk_nn, hkn, and_self, ↓reduceIte, h1,
        qMetallicCoeff_lt hn (show k.toNat < n by omega), sub_self]
    · have hnot : ¬ (0 ≤ k ∧ k < (n : ℤ)) := by omega
      simp only [hnot, ↓reduceIte, sub_zero]
      by_cases hk2n : (2 * n : ℤ) ≤ k
      · simp [hk2n]
      · simp only [hk2n, ↓reduceIte]
        exact qMetallicCoeff_Ico hn (by omega) (by omega)

/-- Corollary 6.2, Part 1: exact Laurent coefficients of `[1/φ_n]_q`
for all `n ≥ 1` and `j : ℤ`. -/
theorem qCoeff_inv_metallicMean {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    qCoeff (GenContFract.metallicMean (n : ℝ))⁻¹ j =
      if j < (n : ℤ) then 0 else qMetallicCoeff n (j.toNat + n) := by
  have hrel : qReal (GenContFract.metallicMean (n : ℝ))⁻¹ =
      qVar ^ (-(n : ℤ)) * (qReal (GenContFract.metallicMean (n : ℝ)) - qIntZ n) := by
    have h1 := qReal_metallicMean_eq_shift_inv n
    calc qReal (GenContFract.metallicMean (n : ℝ))⁻¹
        = qVar ^ (-(n : ℤ)) * (qVar ^ (n : ℤ) * qReal (GenContFract.metallicMean (n : ℝ))⁻¹) := by
          rw [← mul_assoc, ← qVar_zpow_add, neg_add_cancel, zpow_zero, one_mul]
      _ = qVar ^ (-(n : ℤ)) * (qReal (GenContFract.metallicMean (n : ℝ)) - qIntZ n) := by
          rw [h1]; ring
  rw [qCoeff_def, hrel, coeff_qVar_zpow_mul, coeff_qReal_metallicMean_sub_qIntZ hn]
  split_ifs <;> try omega
  · congr 1; omega

/-- Vanishing of `[1/φ_n]_q` below degree `n`. -/
theorem qCoeff_inv_metallicMean_of_lt {n : ℕ} (hn : 1 ≤ n) {j : ℤ} (hj : j < n) :
    qCoeff (GenContFract.metallicMean (n : ℝ))⁻¹ j = 0 := by
  rw [qCoeff_inv_metallicMean hn]
  simp [hj]

/-- Leading coefficient `κ_n(1/φ_n) = 1` of `[1/φ_n]_q`. -/
theorem qCoeff_inv_metallicMean_self {n : ℕ} (hn : 1 ≤ n) :
    qCoeff (GenContFract.metallicMean (n : ℝ))⁻¹ (n : ℤ) = 1 := by
  rw [qCoeff_inv_metallicMean hn]
  simpa [two_mul] using qMetallicCoeff_two_mul hn

/-- Higher coefficients `κ_j(1/φ_n) = κ_{j+n}(φ_n)` for `j ≥ n + 1`. -/
theorem qCoeff_inv_metallicMean_of_gt {n : ℕ} (hn : 1 ≤ n) {j : ℤ} (hj : (n : ℤ) + 1 ≤ j) :
    qCoeff (GenContFract.metallicMean (n : ℝ))⁻¹ j = qMetallicCoeff n (j.toNat + n) := by
  rw [qCoeff_inv_metallicMean hn]
  simp [show ¬ j < (n : ℤ) by omega]

/-- Corollary 6.2 (`\eqref{crin}`), Laurent-series decomposition of `[-1/φ_n]_q`. -/
theorem qReal_neg_inv_metallicMean_decomp {n : ℕ} (hn : 1 ≤ n) :
    qReal (-(GenContFract.metallicMean (n : ℝ))⁻¹) =
      -qVar⁻¹ + 1 - qVar ^ ((n : ℤ) - 1) + qVar ^ (n : ℤ) -
        (qReal (GenContFract.metallicMean (n : ℝ)) - qIntZ n) := by
  rw [qReal_neg_inv_metallicMean_eq_sub hn]
  have hdiv : (qVar ^ (n : ℤ) + 1) * (qVar - 1) / qVar =
      -qVar⁻¹ + 1 - qVar ^ ((n : ℤ) - 1) + qVar ^ (n : ℤ) := by
    apply laurentToRat_injective
    have hqv : laurentToRat qVar ≠ 0 := laurentToRat_ne_zero_of_isUnit isUnit_qVar
    have hsub : qVar ^ ((n : ℤ) - 1) * qVar = qVar ^ (n : ℤ) := by
      rw [qVar_zpow_mul_qVar, sub_add_cancel]
    have hsub' := congrArg laurentToRat hsub
    simp only [map_add, map_sub, map_neg, map_mul, map_one,
      laurentToRat_div_of_isUnit _ isUnit_qVar, laurentToRat_inv_of_isUnit isUnit_qVar] at hsub' ⊢
    field_simp [hqv]
    linear_combination hsub'
  rw [hdiv]
  ring

/-- Corollary 6.2 (`\eqref{crin}`), Part 2: exact Laurent coefficients of `[-1/φ_n]_q` for all
`n ≥ 1` and `j : ℤ`. -/
theorem qCoeff_neg_inv_metallicMean {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    qCoeff (-(GenContFract.metallicMean (n : ℝ))⁻¹) j =
      (if j = -1 then -1 else 0) + (if j = 0 then 1 else 0) -
        (if j = (n : ℤ) - 1 then 1 else 0) + (if j = (n : ℤ) then 1 else 0) -
        (if (2 * n : ℤ) ≤ j then qMetallicCoeff n j.toNat else 0) := by
  rw [qCoeff_def, qReal_neg_inv_metallicMean_decomp hn, qVar_inv_eq_zpow_neg_one]
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_neg, coeff_qVar_zpow,
    HahnSeries.coeff_one, coeff_qReal_metallicMean_sub_qIntZ hn]
  split_ifs <;> omega

/-- Tail identity `κ_j(-1/φ_n) = -κ_j(φ_n)` for `j ≥ 2n + 1` (`\eqref{crin}`). -/
theorem qCoeff_neg_inv_metallicMean_of_gt {n : ℕ} (hn : 1 ≤ n) {j : ℤ}
    (hj : (2 * n : ℤ) + 1 ≤ j) :
    qCoeff (-(GenContFract.metallicMean (n : ℝ))⁻¹) j = -qMetallicCoeff n j.toNat := by
  rw [qCoeff_neg_inv_metallicMean hn]
  split_ifs <;> omega

/-- Corollary 6.2, Part 3: `[-φ_n]_q = α_n(q) - [1/φ_n]_q` for all
`n ≥ 1`. -/
theorem qReal_neg_metallicMean_eq_alpha_sub {n : ℕ} (hn : 1 ≤ n) :
    qReal (-GenContFract.metallicMean (n : ℝ)) =
      qMetallicAlpha n - qReal (GenContFract.metallicMean (n : ℝ))⁻¹ := by
  rw [qMetallicAlpha_eq_formula hn]
  apply laurentToRat_injective
  have h1 := congrArg laurentToRat (qReal_metallicMean_eq_shift_inv n)
  have h4 := congrArg laurentToRat (qReal_metallicMean_eq_sub_shift_neg hn)
  have hq1 : qVar ^ (-(n + 1 : ℤ)) * qVar ^ (n : ℤ) * qVar = 1 := by
    rw [← qVar_zpow_add, qVar_zpow_mul_qVar]
    have : -(n + 1 : ℤ) + (n : ℤ) + 1 = 0 := by omega
    rw [this, zpow_zero]
  have hq2 : qVar ^ (-(n : ℤ)) * qVar ^ (n : ℤ) = 1 := by
    rw [← qVar_zpow_add, neg_add_cancel, zpow_zero]
  have hq1' := congrArg laurentToRat hq1
  have hq2' := congrArg laurentToRat hq2
  have hqv : laurentToRat qVar ≠ 0 := laurentToRat_ne_zero_of_isUnit isUnit_qVar
  have hqn : laurentToRat (qVar ^ (n : ℤ)) ≠ 0 :=
    laurentToRat_ne_zero_of_isUnit (isUnit_qVar_zpow (n : ℤ))
  simp only [map_sub, map_add, map_mul, map_one,
    laurentToRat_div_of_isUnit _ isUnit_qVar] at h1 h4 hq1' hq2' ⊢
  set Φ := laurentToRat (qReal (GenContFract.metallicMean (n : ℝ)))
  set Φinv := laurentToRat (qReal (GenContFract.metallicMean (n : ℝ))⁻¹)
  set Φneg := laurentToRat (qReal (-GenContFract.metallicMean (n : ℝ)))
  set q := laurentToRat qVar
  set qn := laurentToRat (qVar ^ (n : ℤ))
  set qmn := laurentToRat (qVar ^ (-(n : ℤ)))
  set qmn1 := laurentToRat (qVar ^ (-(n + 1 : ℤ)))
  set qint := laurentToRat (qIntZ n)
  have h4' : Φ * q = (qn + 1) * (q - 1) - qn * Φneg * q := by
    have := congrArg (· * q) h4
    simpa [div_mul_cancel₀ _ hqv, sub_mul] using this
  have hprod : qn * Φneg * q = qn * ((qn + 1) * (q - 1) * qmn1 - qmn * qint - Φinv) * q := by
    linear_combination h4' - h1 * q - (qn + 1) * (q - 1) * hq1' + qint * q * hq2'
  exact mul_left_cancel₀ hqn (mul_right_cancel₀ hqv hprod)

/-- Corollary 6.2, Part 3: exact Laurent coefficients of `[-φ_n]_q` for all
`n ≥ 1` and `j : ℤ`. -/
theorem qCoeff_neg_metallicMean {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    qCoeff (-GenContFract.metallicMean (n : ℝ)) j =
      (qMetallicAlpha n).coeff j -
        (if j < (n : ℤ) then 0 else qMetallicCoeff n (j.toNat + n)) := by
  rw [qCoeff_def, qReal_neg_metallicMean_eq_alpha_sub hn, HahnSeries.coeff_sub, ← qCoeff_def,
    qCoeff_inv_metallicMean hn]

/-! ### Remark 6.3: Multiplicative Inverse `1 / [φ_n]_q` -/

/-- Remark 6.3: exact Laurent-series expression for `1 / [φ_n]_q`:
`[φ_n]_q⁻¹ = 1 - q + q^n - q^{n+1} + q ([φ_n]_q - [n]_q)` for all `n ≥ 1`. -/
theorem inv_qReal_metallicMean_eq {n : ℕ} (hn : 1 ≤ n) :
    (qReal (GenContFract.metallicMean (n : ℝ)))⁻¹ =
      1 - qVar + qVar ^ (n : ℤ) - qVar ^ ((n : ℤ) + 1) +
        qVar * (qReal (GenContFract.metallicMean (n : ℝ)) - qIntZ n) := by
  apply inv_eq_of_mul_eq_one
  have hq := qReal_metallicMean_quadratic_laurent hn
  have hR := coe_qMetallicR_eq_laurent n
  have hpow : qVar ^ ((n : ℤ) + 1) = qVar ^ (n : ℤ) * qVar := by
    rw [qVar_zpow_add, zpow_one]
  rw [hR] at hq
  linear_combination hq - qReal (GenContFract.metallicMean (n : ℝ)) * hpow

/-- Remark 6.3: exact Laurent coefficients of `1 / [φ_n]_q` for all
`n ≥ 1` and `j : ℤ`. -/
theorem coeff_inv_qReal_metallicMean {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    ((qReal (GenContFract.metallicMean (n : ℝ)))⁻¹).coeff j =
      (if j = 0 then 1 else 0) - (if j = 1 then 1 else 0) +
        (if j = (n : ℤ) then 1 else 0) - (if j = (n : ℤ) + 1 then 1 else 0) +
        (if (2 * n + 1 : ℤ) ≤ j then qMetallicCoeff n (j.toNat - 1) else 0) := by
  rw [inv_qReal_metallicMean_eq hn]
  have hq1 : qVar = qVar ^ (1 : ℤ) := (zpow_one _).symm
  rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_sub,
    HahnSeries.coeff_one]
  nth_rw 1 [hq1]
  nth_rw 4 [hq1]
  rw [coeff_qVar_zpow, coeff_qVar_zpow, coeff_qVar_zpow, coeff_qVar_zpow_mul,
    coeff_qReal_metallicMean_sub_qIntZ hn]
  split_ifs with h1 h2 <;> try omega
  · have : (j - 1).toNat = j.toNat - 1 := by omega
    rw [this]

/-- Vanishing of negative-degree coefficients of `1 / [φ_n]_q`. -/
theorem coeff_inv_qReal_metallicMean_of_neg {n : ℕ} (hn : 1 ≤ n) {j : ℤ} (hj : j < 0) :
    ((qReal (GenContFract.metallicMean (n : ℝ)))⁻¹).coeff j = 0 := by
  rw [coeff_inv_qReal_metallicMean hn]
  split_ifs <;> omega

/-- Tail coefficients of `1 / [φ_n]_q`: for `j ≥ 2n + 2`, the `q^j` coefficient equals
`κ_{j - 1}(φ_n)` (and equals `1` at `j = 2n + 1`). -/
theorem coeff_inv_qReal_metallicMean_of_ge {n : ℕ} (hn : 1 ≤ n) {j : ℤ}
    (hj : (2 * n + 1 : ℤ) ≤ j) :
    ((qReal (GenContFract.metallicMean (n : ℝ)))⁻¹).coeff j = qMetallicCoeff n (j.toNat - 1) := by
  rw [coeff_inv_qReal_metallicMean hn]
  split_ifs <;> omega

/-! ### Example 6.4 (L1471–1487): Golden Ratio `φ_1` Expansions -/

private def qMetallicOneInitList : List ℤ :=
  [1, 0, 1, -1, 2, -4, 8, -17, 37, -82, 185, -423, 978, -2283, 5373, -12735,
    30372, -72832, 175502, -424748, 1032004]

private theorem qMetallicCoeff_one_val (k : ℕ) (hk : k < 21) :
    qMetallicCoeff 1 k = qMetallicOneInitList.getD k 0 := by
  have h := congrArg (fun L : List ℤ ↦ L.getD k 0) qMetallicSeries_one_initial_coeffs
  simpa only [qMetallicOneInitList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk, Option.map_some, Option.getD_some] using h

/-- Example 6.4 (L1476–1477): initial coefficients of `[1/φ_1]_q` for `j = 0, …, 16`. -/
theorem qCoeff_inv_metallicMean_one_initial :
    List.map (fun j : ℤ ↦ qCoeff (GenContFract.metallicMean (1 : ℝ))⁻¹ j)
        ((List.range 17).map fun k : ℕ ↦ (k : ℤ)) =
      [0, 1, -1, 2, -4, 8, -17, 37, -82, 185, -423, 978, -2283, 5373, -12735, 30372, -72832] := by
  rw [List.map_map]
  have hfun : ∀ k ∈ List.range 17,
      ((fun j : ℤ ↦ qCoeff (GenContFract.metallicMean (1 : ℝ))⁻¹ j) ∘ fun k : ℕ ↦ (k : ℤ)) k =
        if k < 1 then 0 else qMetallicOneInitList.getD (k + 1) 0 := by
    intro k hk
    rw [List.mem_range] at hk
    dsimp only [Function.comp_apply]
    have h1 := qCoeff_inv_metallicMean (n := 1) le_rfl (k : ℤ)
    have hlt : ((k : ℤ) < 1) ↔ k < 1 := by omega
    simp only [Nat.cast_one, hlt, Int.toNat_natCast] at h1
    rw [h1]
    split_ifs
    · rfl
    · exact qMetallicCoeff_one_val (k + 1) (by omega)
  rw [List.map_congr_left hfun]
  decide

/-- Example 6.4 (L1478–1479): initial coefficients of `[-φ_1]_q` for `j = -2, …, 15`. -/
theorem qCoeff_neg_metallicMean_one_initial :
    List.map (fun j : ℤ ↦ qCoeff (-GenContFract.metallicMean (1 : ℝ)) j)
        ((List.range 18).map fun k : ℕ ↦ (k : ℤ) - 2) =
      [-1, -1, 1, -1, 1, -2, 4, -8, 17, -37, 82, -185, 423, -978, 2283, -5373, 12735, -30372] := by
  rw [List.map_map]
  have hfun : ∀ k ∈ List.range 18,
      ((fun j : ℤ ↦ qCoeff (-GenContFract.metallicMean (1 : ℝ)) j) ∘
          fun k : ℕ ↦ (k : ℤ) - 2) k =
        (if k = 2 then 1 else 0) - (if k = 1 then 1 else 0) - (if k = 0 then 1 else 0) -
          if k < 3 then 0 else qMetallicOneInitList.getD (k - 1) 0 := by
    intro k hk
    rw [List.mem_range] at hk
    dsimp only [Function.comp_apply]
    have h1 := qCoeff_neg_metallicMean (n := 1) le_rfl ((k : ℤ) - 2)
    rw [coeff_qMetallicAlpha le_rfl] at h1
    simp only [Nat.cast_one] at h1
    rw [h1]
    by_cases hk3 : k < 3
    · have hlt : (k : ℤ) - 2 < 1 := by omega
      simp only [hlt, hk3, ↓reduceIte, sub_zero]
      split_ifs <;> omega
    · have hge : ¬ ((k : ℤ) - 2 < 1) := by omega
      have hto : ((k : ℤ) - 2).toNat + 1 = k - 1 := by omega
      simp only [hge, hk3, ↓reduceIte, hto, qMetallicCoeff_one_val (k - 1) (by omega)]
      split_ifs <;> omega
  rw [List.map_congr_left hfun]
  decide

/-- Example 6.4 (L1480–1481): initial coefficients of `[-1/φ_1]_q` for `j = -1, …, 16`. -/
theorem qCoeff_neg_inv_metallicMean_one_initial :
    List.map (fun j : ℤ ↦ qCoeff (-(GenContFract.metallicMean (1 : ℝ))⁻¹) j)
        ((List.range 18).map fun k : ℕ ↦ (k : ℤ) - 1) =
      [-1, 0, 1, -1, 1, -2, 4, -8, 17, -37, 82, -185, 423, -978, 2283, -5373, 12735, -30372] := by
  rw [List.map_map]
  have hfun : ∀ k ∈ List.range 18,
      ((fun j : ℤ ↦ qCoeff (-(GenContFract.metallicMean (1 : ℝ))⁻¹) j) ∘
          fun k : ℕ ↦ (k : ℤ) - 1) k =
        (if k = 0 then -1 else 0) + (if k = 2 then 1 else 0) -
          if k < 3 then 0 else qMetallicOneInitList.getD (k - 1) 0 := by
    intro k hk
    rw [List.mem_range] at hk
    dsimp only [Function.comp_apply]
    have h1 := qCoeff_neg_inv_metallicMean (n := 1) le_rfl ((k : ℤ) - 1)
    simp only [Nat.cast_one] at h1
    rw [h1]
    by_cases hk3 : k < 3
    · have hnot : ¬ ((2 * 1 : ℤ) ≤ (k : ℤ) - 1) := by omega
      simp only [hnot, hk3, ↓reduceIte, sub_zero]
      split_ifs <;> omega
    · have hge : (2 * 1 : ℤ) ≤ (k : ℤ) - 1 := by omega
      have hto : ((k : ℤ) - 1).toNat = k - 1 := by omega
      simp only [hge, hk3, ↓reduceIte, hto, qMetallicCoeff_one_val (k - 1) (by omega)]
      split_ifs <;> omega
  rw [List.map_congr_left hfun]
  decide

/-- Example 6.4 (L1483–1485): initial coefficients of `1 / [φ_1]_q` for `j = 0, …, 18`. -/
theorem coeff_inv_qReal_metallicMean_one_initial :
    List.map (fun j : ℤ ↦ ((qReal (GenContFract.metallicMean (1 : ℝ)))⁻¹).coeff j)
        ((List.range 19).map fun k : ℕ ↦ (k : ℤ)) =
      [1, 0, -1, 1, -1, 2, -4, 8, -17, 37, -82, 185, -423, 978, -2283, 5373, -12735, 30372,
        -72832] := by
  rw [List.map_map]
  have hfun : ∀ k ∈ List.range 19,
      ((fun j : ℤ ↦ ((qReal (GenContFract.metallicMean (1 : ℝ)))⁻¹).coeff j) ∘
          fun k : ℕ ↦ (k : ℤ)) k =
        (if k = 0 then 1 else 0) - (if k = 2 then 1 else 0) +
          if k < 3 then 0 else qMetallicOneInitList.getD (k - 1) 0 := by
    intro k hk
    rw [List.mem_range] at hk
    dsimp only [Function.comp_apply]
    have h1 := coeff_inv_qReal_metallicMean (n := 1) le_rfl (k : ℤ)
    simp only [Nat.cast_one, Int.toNat_natCast] at h1
    rw [h1]
    by_cases hk3 : k < 3
    · have hnot : ¬ ((2 * 1 + 1 : ℤ) ≤ (k : ℤ)) := by omega
      simp only [hk3, hnot, ↓reduceIte]
      split_ifs <;> omega
    · have hge : (2 * 1 + 1 : ℤ) ≤ (k : ℤ) := by omega
      simp only [hk3, hge, ↓reduceIte, qMetallicCoeff_one_val (k - 1) (by omega)]
      split_ifs <;> omega
  rw [List.map_congr_left hfun]
  decide

/-! ### Proposition 6.6: `q ↦ q⁻¹` Reflection Symmetry -/

/-- Reflection identity for `R_n(q)` over any field `K`: for `n : ℕ` and `q ≠ 0`,
`q^{n+1} R_n(q⁻¹) = R_n(q) + 2(1 + q^n)(1 - q)`. -/
theorem aeval_qMetallicR_inv_mul {K : Type*} [Field K] (n : ℕ) {q : K} (hq : q ≠ 0) :
    q ^ (n + 1) * Polynomial.aeval q⁻¹ (qMetallicR n) =
      Polynomial.aeval q (qMetallicR n) + 2 * (1 + q ^ n) * (1 - q) := by
  have hqint : q ^ n * Polynomial.aeval q⁻¹ (qIntPoly n) = q * Polynomial.aeval q (qIntPoly n) := by
    rw [qIntPoly_eq_sum, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [map_pow, Polynomial.aeval_X]
    have hterm : ∀ i ∈ Finset.range n, q ^ n * (q⁻¹) ^ i = q * q ^ (n - 1 - i) := by
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      have hpow : q ^ n = q * q ^ (n - 1 - i) * q ^ i := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      rw [hpow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq, one_pow, mul_one]
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_range_reflect (fun i ↦ q * q ^ i) n
  rw [qMetallicR_def]
  simp only [map_add, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X]
  have h1 : q ^ (n + 1) * (q⁻¹ * Polynomial.aeval q⁻¹ (qIntPoly n)) =
      q * Polynomial.aeval q (qIntPoly n) := by
    rw [pow_succ, mul_assoc, show q * (q⁻¹ * Polynomial.aeval q⁻¹ (qIntPoly n)) =
        Polynomial.aeval q⁻¹ (qIntPoly n) by rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]]
    exact hqint
  have h2 : q ^ (n + 1) * ((q⁻¹ ^ n + 1) * (q⁻¹ - 1)) = (1 + q ^ n) * (1 - q) := by
    have hqn : q ^ n * q⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
    have hq1 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
    rw [pow_succ]
    linear_combination (q * q⁻¹ - q) * hqn + (1 + q ^ n) * hq1
  rw [mul_add, h1, h2]
  ring

/-- Counterexample witnessing the sign typo in the proof of Proposition 6.6 (L1542, L1546):
at `n = 1, q = 2`, `q^{n+1} R_n(q⁻¹) = -1 ≠ 23 = R_n(q) + 2(1 + q^n)(1 + q)`. -/
theorem qMetallicR_inv_proof_formula_ne :
    (2 : ℚ) ^ (1 + 1) * Polynomial.aeval (2 : ℚ)⁻¹ (qMetallicR 1) ≠
      Polynomial.aeval (2 : ℚ) (qMetallicR 1) + 2 * (1 + (2 : ℚ) ^ 1) * (1 + 2) := by
  rw [qMetallicR_one]
  norm_num

/-- Palindromic reflection identity for `P_n(q)` over any field `K`:
for `n ≥ 1` and `q ≠ 0`, `q^{2n+2} P_n(q⁻¹) = P_n(q)`. -/
theorem aeval_qMetallicP_inv_mul {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) {q : K} (hq : q ≠ 0) :
    q ^ (2 * n + 2) * Polynomial.aeval q⁻¹ (qMetallicP n) = Polynomial.aeval q (qMetallicP n) := by
  have hdeg : (qMetallicP n).natDegree ≤ 2 * n + 2 := (natDegree_qMetallicP hn).le
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  simp only [zsmul_eq_mul]
  rw [Finset.sum_congr rfl fun i hi ↦ by
    have hid : i ≤ 2 * n + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_left_comm, show q ^ (2 * n + 2) * (q⁻¹) ^ i = q ^ (2 * n + 2 - i) by
      rw [show q ^ (2 * n + 2) = q ^ (2 * n + 2 - i) * q ^ i by
            rw [← pow_add, Nat.sub_add_cancel hid],
        mul_assoc, ← mul_pow, mul_inv_cancel₀ hq, one_pow, mul_one],
      ← coeff_qMetallicP_palindromic hn hid]]
  exact Finset.sum_range_reflect (fun i ↦ ((qMetallicP n).coeff i : K) * q ^ i) (2 * n + 3)

/-- Proposition 6.6 (`\eqref{phin1/q}`), algebraic/complex-branch form: for any `n ≥ 1`,
`q ≠ 0`, and square root `s : ℂ` of `evalP n q`, the reflected square root `q⁻¹ ^ (n + 1) * s`
satisfies `(q⁻¹ ^ (n + 1) * s) ^ 2 = evalP n q⁻¹` and the branch `Φ(q, s) = (R_n(q) + s) / (2q)`
satisfies `q^n Φ(q⁻¹, q⁻¹^{n+1} s) = (1 - q)(1 + q^n) + q Φ(q, s)`. -/
theorem qMetallicBranch_inv_identity {n : ℕ} (hn : 1 ≤ n) {q s : ℂ} (hq : q ≠ 0)
    (hs : s ^ 2 = evalP n q) :
    (q⁻¹ ^ (n + 1) * s) ^ 2 = evalP n q⁻¹ ∧
      q ^ n * ((Polynomial.aeval q⁻¹ (qMetallicR n) + q⁻¹ ^ (n + 1) * s) / (2 * q⁻¹)) =
        (1 - q) * (1 + q ^ n) + q * ((Polynomial.aeval q (qMetallicR n) + s) / (2 * q)) := by
  constructor
  · have hP := evalP_inv_mul hn hq
    rw [mul_pow, hs, ← hP, ← mul_assoc, ← pow_mul, show (n + 1) * 2 = 2 * n + 2 by omega,
      ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_mul]
  · have hR := aeval_qMetallicR_inv_mul n hq
    have hq1 : q ^ (n + 1) * q⁻¹ ^ (n + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
    set rInv := Polynomial.aeval q⁻¹ (qMetallicR n)
    set rVal := Polynomial.aeval q (qMetallicR n)
    have hdiv1 : q ^ n * ((rInv + q⁻¹ ^ (n + 1) * s) / (2 * q⁻¹)) =
        (q ^ (n + 1) * rInv + s) / 2 := by
      rw [div_eq_mul_inv, mul_inv, inv_inv, div_eq_mul_inv]
      rw [pow_succ] at hq1 ⊢
      linear_combination (s * 2⁻¹) * hq1
    have hdiv2 : q * ((rVal + s) / (2 * q)) = (rVal + s) / 2 := by
      field_simp [hq]
    rw [hdiv1, hdiv2, hR]
    ring

/-- Proposition 6.6 specialization for `n = 1` (complex-branch form):
`Φ_1(q⁻¹) - q⁻¹ = Φ_1(q) - q`. -/
theorem qMetallicBranch_one_inv_identity {q s : ℂ} (hq : q ≠ 0) (hs : s ^ 2 = evalP 1 q) :
    (Polynomial.aeval q⁻¹ (qMetallicR 1) + q⁻¹ ^ 2 * s) / (2 * q⁻¹) - q⁻¹ =
      (Polynomial.aeval q (qMetallicR 1) + s) / (2 * q) - q := by
  have h := (qMetallicBranch_inv_identity (n := 1) le_rfl hq hs).2
  set lhs := (Polynomial.aeval q⁻¹ (qMetallicR 1) + q⁻¹ ^ 2 * s) / (2 * q⁻¹)
  set rhs := (Polynomial.aeval q (qMetallicR 1) + s) / (2 * q)
  simp only [pow_one] at h
  have hq' : q * (lhs - q⁻¹) = q * (rhs - q) := by
    rw [mul_sub, mul_sub, mul_inv_cancel₀ hq, h]
    ring
  exact mul_left_cancel₀ hq hq'

/-- The real analytic branch `Φ_n(q) = (R_n(q) + √(P_n(q))) / (2q)` for `q ∈ (0, ∞)`. -/
noncomputable def qMetallicReal (n : ℕ) (q : ℝ) : ℝ :=
  (Polynomial.aeval q (qMetallicR n) + Real.sqrt (Polynomial.aeval q (qMetallicP n))) / (2 * q)

/-- Definitional unfolding of `qMetallicReal`. -/
theorem qMetallicReal_def (n : ℕ) (q : ℝ) :
    qMetallicReal n q =
      (Polynomial.aeval q (qMetallicR n) + Real.sqrt (Polynomial.aeval q (qMetallicP n))) /
        (2 * q) := by
  rfl

/-- Positivity of `P_n(q) = R_n(q)^2 + 4q` for all `q > 0`. -/
theorem aeval_qMetallicP_pos (n : ℕ) {q : ℝ} (hq : 0 < q) :
    0 < Polynomial.aeval q (qMetallicP n) := by
  rw [qMetallicP_def]
  simp only [map_add, map_pow, map_mul, map_ofNat, Polynomial.aeval_X]
  positivity

/-- Proposition 6.6 (`\eqref{phin1/q}`), real-function form on `(0, ∞)`:
for all `n ≥ 1` and `q > 0`, `q^n Φ_n(q⁻¹) = (1 - q)(1 + q^n) + q Φ_n(q)`. -/
theorem qMetallicReal_inv_identity {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q) :
    q ^ n * qMetallicReal n q⁻¹ = (1 - q) * (1 + q ^ n) + q * qMetallicReal n q := by
  have hq0 : q ≠ 0 := hq.ne'
  have hR := aeval_qMetallicR_inv_mul n hq0
  have hP := aeval_qMetallicP_inv_mul hn hq0
  have hq1 : q ^ (n + 1) * q⁻¹ ^ (n + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
  have hsqrt : Real.sqrt (Polynomial.aeval q⁻¹ (qMetallicP n)) =
      q⁻¹ ^ (n + 1) * Real.sqrt (Polynomial.aeval q (qMetallicP n)) := by
    have hPinv : Polynomial.aeval q⁻¹ (qMetallicP n) =
        (q⁻¹ ^ (n + 1)) ^ 2 * Polynomial.aeval q (qMetallicP n) := by
      rw [← hP, ← mul_assoc, ← pow_mul, show (n + 1) * 2 = 2 * n + 2 by omega,
        ← mul_pow, inv_mul_cancel₀ hq0, one_pow, one_mul]
    rw [hPinv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [qMetallicReal_def, qMetallicReal_def, hsqrt]
  set rInv := Polynomial.aeval q⁻¹ (qMetallicR n)
  set rVal := Polynomial.aeval q (qMetallicR n)
  set s := Real.sqrt (Polynomial.aeval q (qMetallicP n))
  have hdiv1 : q ^ n * ((rInv + q⁻¹ ^ (n + 1) * s) / (2 * q⁻¹)) =
      (q ^ (n + 1) * rInv + s) / 2 := by
    rw [div_eq_mul_inv, mul_inv, inv_inv, div_eq_mul_inv]
    rw [pow_succ] at hq1 ⊢
    linear_combination (s * 2⁻¹) * hq1
  have hdiv2 : q * ((rVal + s) / (2 * q)) = (rVal + s) / 2 := by
    field_simp [hq0]
  rw [hdiv1, hdiv2, hR]
  ring

/-- Proposition 6.6 specialization for `n = 1` on `(0, ∞)`:
`Φ_1(q⁻¹) - q⁻¹ = Φ_1(q) - q`. -/
theorem qMetallicReal_one_inv_identity {q : ℝ} (hq : 0 < q) :
    qMetallicReal 1 q⁻¹ - q⁻¹ = qMetallicReal 1 q - q := by
  have h := qMetallicReal_inv_identity (n := 1) le_rfl hq
  have hq0 : q ≠ 0 := hq.ne'
  simp only [pow_one] at h
  have hq' : q * (qMetallicReal 1 q⁻¹ - q⁻¹) = q * (qMetallicReal 1 q - q) := by
    rw [mul_sub, mul_sub, mul_inv_cancel₀ hq0, h]
    ring
  exact mul_left_cancel₀ hq0 hq'

end Papers.arxiv_2604_19898
