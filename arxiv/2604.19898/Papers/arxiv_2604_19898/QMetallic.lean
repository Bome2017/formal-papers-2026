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

public import Papers.arxiv_2604_19898.DominantRoots
public import Papers.arxiv_2604_19898.GeneralizedCatalan
public import Papers.arxiv_2604_19898.QRealNumbers

import Papers.arxiv_2604_19898.QRealSymmetries

/-!
# `q`-Metallic Power Series, Functional Equations, and Examples

This module formalizes the formal power series `Φ_n(q) = [φ_n]_q` of the `q`-deformed metallic
numbers (Section 1 and Section 2.2 of Emmanuel Pedon, *Analytical properties of `q`-metallic
numbers*, `arXiv:2604.19898v2`), bridging the continued-fraction definition `qReal (metallicMean n)`
with the quadratic functional equation, the positive square-root formula, the initial `2n + 1`
coefficients, the signed-shift identity with RNA secondary structures for `n = 1`, and Example 2.1
(`n = 1, 2, 3, 5`). All results are proved under standard Lean axioms.

## Source correspondence

* `q-metallic_AX_2026-09-24.tex` (`arXiv:2604.19898v2`):
  - `\eqref{defPhin}` (L234–237): `qReal_metallicMean_periodic_cf`.
  - `\eqref{GREq}`, `\eqref{GGF}`, `\eqref{SEPhi1}` (L256–275): `qMetallicSeries_one_quadratic`,
    `qMetallicSeries_one_initial_coeffs`.
  - `\eqref{G=A2}`, `\eqref{G=A}` (L289–296): `qMetallicSeries_one_eq_rnaSeries`,
    `qMetallicCoeff_one_eq_rnaCount`.
  - `\label{sec-metallicdef}` (`\eqref{Phin-FE}`, `\eqref{Phin-formula}`, `\eqref{Phin-SE0}`,
    `\eqref{Phin-SE}`, L507–549): `qMetallicSeries`, `qMetallicCoeff`, `coe_qMetallicSeries`,
    `qMetallicSeries_quadratic_eq`, `qMetallicSeries_unique_quadratic`,
    `two_mul_X_mul_qMetallicSeries_map`, `minus_branch_not_powerSeries`,
    `qMetallicCoeff_lt`, `qMetallicCoeff_Ico`, `qMetallicCoeff_two_mul`.
  - Example `\label{ex-met}` (`\eqref{SilverFE}`–`\eqref{BronzeS}`, `n = 1, 2, 3, 5`, L556–585):
    `qMetallicSeries_one_quadratic`, `qMetallicSeries_two_quadratic`,
    `qMetallicSeries_three_quadratic`, `qMetallicSeries_five_quadratic`,
    `qMetallicSeries_one_initial_coeffs`, `qMetallicSeries_two_initial_coeffs`,
    `qMetallicSeries_three_initial_coeffs`, `qMetallicSeries_five_initial_coeffs`.
-/

public section

namespace Papers.arxiv_2604_19898

open scoped Polynomial

/-- The formal power series `Φ_n(q) = [φ_n]_q = ∑_{l ≥ 0} κ_l(φ_n) q^l` in `ℤ⟦X⟧` representing
the `q`-deformation of the `n`-th metallic number `φ_n = (n + √(n^2 + 4)) / 2`. -/
noncomputable def qMetallicSeries (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun l ↦ qCoeff (GenContFract.metallicMean n) l

/-- Definitional unfolding of `qMetallicSeries`. -/
theorem qMetallicSeries_def (n : ℕ) :
    qMetallicSeries n = PowerSeries.mk fun l ↦ qCoeff (GenContFract.metallicMean n) l := by
  rfl

/-- The `l`-th Taylor coefficient `κ_l(φ_n)` of `[φ_n]_q`. -/
noncomputable def qMetallicCoeff (n l : ℕ) : ℤ :=
  PowerSeries.coeff l (qMetallicSeries n)

/-- Definitional unfolding of `qMetallicCoeff`. -/
theorem qMetallicCoeff_def (n l : ℕ) :
    qMetallicCoeff n l = PowerSeries.coeff l (qMetallicSeries n) := by
  rfl

@[simp]
theorem coeff_qMetallicSeries (n l : ℕ) :
    PowerSeries.coeff l (qMetallicSeries n) = qCoeff (GenContFract.metallicMean n) l := by
  rw [qMetallicSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem qMetallicCoeff_eq_qCoeff (n l : ℕ) :
    qMetallicCoeff n l = qCoeff (GenContFract.metallicMean n) l := by
  rw [qMetallicCoeff_def, coeff_qMetallicSeries]

/-- As a formal Laurent series, `qMetallicSeries n` equals `qReal (metallicMean n)`. -/
theorem coe_qMetallicSeries (n : ℕ) :
    (qMetallicSeries n : LaurentSeries ℤ) = qReal (GenContFract.metallicMean n) := by
  have hf := qReal_of_nonneg (le_of_lt (GenContFract.metallicMean_pos (n : ℝ)))
  rw [hf]
  congr 1
  ext l
  rw [coeff_qMetallicSeries, qCoeff_def, hf, PowerSeries.coeff_coe]
  simp

private theorem coe_qMetallicR_laurent (n : ℕ) :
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

/-- The 2-periodic continued fraction identity (`\eqref{defPhin}`) for `[φ_n]_q`:
`[φ_n]_q = [n]_q + q^n / ([n]_{q⁻¹} + q^{-n} / [φ_n]_q)`. -/
theorem qReal_metallicMean_periodic_cf {n : ℕ} (hn : 1 ≤ n) :
    let φ := GenContFract.metallicMean (n : ℝ)
    qReal φ = qIntZ n +
      qVar ^ (n : ℤ) / (qIntZ n * qVar ^ (1 - (n : ℤ)) + qVar ^ (-(n : ℤ)) / qReal φ) := by
  intro φ
  have hφ_irr : Irrational φ := GenContFract.irrational_metallicMean hn
  have hinv_pos : 0 < φ⁻¹ := GenContFract.metallicMean_inv_pos (n : ℝ)
  have hinv_lt : φ⁻¹ < 1 := GenContFract.metallicMean_inv_lt_one (by exact_mod_cast hn)
  have hφ_eq : φ = (n : ℝ) + φ⁻¹ := by
    linarith [GenContFract.metallicMean_sub_inv (n : ℝ)]
  have hfloor : ⌊φ⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have hfract : Int.fract φ = φ⁻¹ := by
    rw [Int.fract, hfloor]; push_cast; linarith
  have hd1 : GenContFract.cfDigit (Int.fract φ) 1 = n := by
    rw [hfract]; exact GenContFract.cfDigit_metallicMean_inv hn le_rfl
  have hg1 : GenContFract.gaussMap (Int.fract φ) = φ⁻¹ := by
    have hinv_eq := GenContFract.inv_eq_gaussDigit_add_gaussMap φ⁻¹
    have hgd : (GenContFract.gaussDigit φ⁻¹ : ℝ) = (n : ℝ) := by
      have h0 := GenContFract.cfDigit_succ_cast_real
        (show φ⁻¹ ∈ Set.Ico (0 : ℝ) 1 from ⟨le_of_lt hinv_pos, hinv_lt⟩) 0
      rw [Function.iterate_zero_apply] at h0
      rw [← h0, GenContFract.cfDigit_metallicMean_inv hn le_rfl]
    rw [hfract]; rw [inv_inv, hgd] at hinv_eq; linarith
  have h2step := qReal_of_irrational_twoStep hφ_irr
  dsimp only at h2step
  rw [hfloor, hd1, hg1, inv_inv, signedQInt_qUnit_inv_natCast n, mul_comm] at h2step
  exact h2step

/-- Quadratic functional equation (`\eqref{Phin-FE}`):
`q Φ_n(q)^2 = R_n(q) Φ_n(q) + 1` in `ℤ⟦X⟧` for every `n ≥ 1`. -/
theorem qMetallicSeries_quadratic_eq {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.X * qMetallicSeries n ^ 2 =
      (qMetallicR n : PowerSeries ℤ) * qMetallicSeries n + 1 := by
  have hφ_irr : Irrational (GenContFract.metallicMean (n : ℝ)) :=
    GenContFract.irrational_metallicMean hn
  have hadd : qReal (GenContFract.metallicMean (n : ℝ)) =
      qVar ^ (n : ℤ) * qReal (GenContFract.metallicMean (n : ℝ))⁻¹ + qIntZ n := by
    have h' : GenContFract.metallicMean (n : ℝ) =
        (GenContFract.metallicMean (n : ℝ))⁻¹ + ((n : ℤ) : ℝ) := by
      push_cast; linarith [GenContFract.metallicMean_sub_inv (n : ℝ)]
    nth_rw 1 [h']
    exact qReal_add_int _ (n : ℤ)
  have hinv := qReal_inv_of_irrational hφ_irr
  have hden_u := isUnit_qVar_mul_qReal_add_one_sub_qVar hφ_irr
  have hlaurent :
      qVar * qReal (GenContFract.metallicMean (n : ℝ)) ^ 2 =
        (((qMetallicR n : PowerSeries ℤ) : LaurentSeries ℤ)) *
          qReal (GenContFract.metallicMean (n : ℝ)) + 1 := by
    rw [coe_qMetallicR_laurent]
    set S := qReal (GenContFract.metallicMean (n : ℝ))
    have hsub : (S - qIntZ n) * (qVar * S + 1 - qVar) =
        qVar ^ (n : ℤ) * ((qVar - 1) * S + 1) := by
      have h1 : S - qIntZ n =
          qVar ^ (n : ℤ) * qReal (GenContFract.metallicMean (n : ℝ))⁻¹ := by
        rw [hadd]; ring
      rw [h1, hinv, mul_assoc, div_eq_mul_inv, mul_assoc, inv_mul_cancel_of_isUnit hden_u, mul_one]
    have hqint : (1 - qVar) * qIntZ n = 1 - qVar ^ (n : ℤ) := one_sub_qVar_mul_qIntZ n
    linear_combination hsub + hqint
  ext l
  have hc := congrArg (fun S : LaurentSeries ℤ ↦ S.coeff (l : ℤ)) hlaurent
  rw [← coe_qMetallicSeries n] at hc
  simpa only [← PowerSeries.coe_pow, ← coe_X_eq_qVar, ← PowerSeries.coe_mul, ← PowerSeries.coe_one,
    ← PowerSeries.coe_add, PowerSeries.coeff_coe, not_lt.mpr (Int.natCast_nonneg l), ↓reduceIte,
    Int.natAbs_natCast] using hc

/-- Uniqueness of the formal power series solution to `q Φ(q)^2 = R_n(q) Φ(q) + 1` in `ℤ⟦X⟧`. -/
theorem qMetallicSeries_unique_quadratic {n : ℕ} (hn : 1 ≤ n) {Φ : PowerSeries ℤ}
    (hΦ : PowerSeries.X * Φ ^ 2 = (qMetallicR n : PowerSeries ℤ) * Φ + 1) :
    Φ = qMetallicSeries n := by
  have hΨ := qMetallicSeries_quadratic_eq hn
  ext l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    have hdiff : PowerSeries.coeff l
        ((qMetallicR n : PowerSeries ℤ) * (Φ - qMetallicSeries n)) =
        PowerSeries.coeff l (PowerSeries.X * (Φ ^ 2 - qMetallicSeries n ^ 2)) := by
      have heq : (qMetallicR n : PowerSeries ℤ) * (Φ - qMetallicSeries n) =
          PowerSeries.X * (Φ ^ 2 - qMetallicSeries n ^ 2) := by
        linear_combination -hΦ + hΨ
      rw [heq]
    have hlhs : PowerSeries.coeff l ((qMetallicR n : PowerSeries ℤ) * (Φ - qMetallicSeries n)) =
        -(PowerSeries.coeff l Φ - PowerSeries.coeff l (qMetallicSeries n)) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a (qMetallicR n : PowerSeries ℤ) *
          PowerSeries.coeff b (Φ - qMetallicSeries n)), Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range l,
          PowerSeries.coeff (k + 1) (qMetallicR n : PowerSeries ℤ) *
            PowerSeries.coeff (l - (k + 1)) (Φ - qMetallicSeries n) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [map_sub, ih (l - (k + 1)) (by omega), sub_self, mul_zero]
      rw [hrest, zero_add, Polynomial.coeff_coe, coeff_qMetallicR_zero hn, Nat.sub_zero, map_sub]
      ring
    have hrhs : PowerSeries.coeff l (PowerSeries.X * (Φ ^ 2 - qMetallicSeries n ^ 2)) = 0 := by
      cases l with
      | zero => simp [PowerSeries.coeff_zero_X_mul]
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, map_sub, sq, sq, PowerSeries.coeff_mul,
          PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b ↦ PowerSeries.coeff a Φ * PowerSeries.coeff b Φ),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b ↦ PowerSeries.coeff a (qMetallicSeries n) *
              PowerSeries.coeff b (qMetallicSeries n))]
        have hsum : ∑ i ∈ Finset.range (m + 1),
            PowerSeries.coeff i Φ * PowerSeries.coeff (m - i) Φ =
            ∑ i ∈ Finset.range (m + 1),
              PowerSeries.coeff i (qMetallicSeries n) *
                PowerSeries.coeff (m - i) (qMetallicSeries n) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [ih i (by omega), ih (m - i) (by omega)]
        rw [hsum, sub_self]
    rw [hlhs, hrhs] at hdiff
    omega

/-- Explicit square-root formula (`\eqref{Phin-formula}`): over any commutative ring `R` in which
`2` is invertible (in particular `ℚ` or `ℂ`),
`2 q Φ_n(q) = R_n(q) + √(P_n(q))`. -/
theorem two_mul_X_mul_qMetallicSeries_map {R : Type*} [CommRing R] [Invertible (2 : R)]
    {n : ℕ} (hn : 1 ≤ n) :
    2 * PowerSeries.X * (qMetallicSeries n).map (Int.castRingHom R) =
      ((qMetallicR n : PowerSeries ℤ).map (Int.castRingHom R)) +
        PowerSeries.posSqrt ((qMetallicP n : PowerSeries ℤ).map (Int.castRingHom R)) := by
  set Φ : PowerSeries R := (qMetallicSeries n).map (Int.castRingHom R)
  set Rp : PowerSeries R := (qMetallicR n : PowerSeries ℤ).map (Int.castRingHom R)
  set Pp : PowerSeries R := (qMetallicP n : PowerSeries ℤ).map (Int.castRingHom R)
  have hquad : PowerSeries.X * Φ ^ 2 = Rp * Φ + 1 := by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) (qMetallicSeries_quadratic_eq hn)
    simpa only [map_mul, map_pow, map_add, map_one, PowerSeries.map_X] using h
  have hPeq : Pp = Rp ^ 2 + 4 * PowerSeries.X := by
    have h4 : ((4 : ℤ[X]) : PowerSeries ℤ) = 4 := by
      rw [show (4 : ℤ[X]) = Polynomial.C 4 by rfl, Polynomial.coe_C, map_ofNat]
    have h : (qMetallicP n : PowerSeries ℤ) =
        (qMetallicR n : PowerSeries ℤ) ^ 2 + 4 * PowerSeries.X := by
      rw [qMetallicP_def, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_mul,
        Polynomial.coe_X, h4]
    have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
    simpa only [map_add, map_pow, map_mul, map_ofNat, PowerSeries.map_X] using hm
  have hsq : (2 * PowerSeries.X * Φ - Rp) ^ 2 = Pp := by
    rw [hPeq]; linear_combination 4 * PowerSeries.X * hquad
  have hR0 : PowerSeries.constantCoeff Rp = -1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      Polynomial.coeff_coe, coeff_qMetallicR_zero hn]
    simp
  have hA0 : PowerSeries.constantCoeff (2 * PowerSeries.X : PowerSeries R) = 0 := by simp
  have hpos := PowerSeries.sub_eq_posSqrt_of_constantCoeff_eq_neg_one hA0 hR0 hsq
  linear_combination hpos

/-- The negative square-root branch `(R_n(q) - √(P_n(q))) / (2q)` has a simple pole at `q = 0`
and is not a formal power series (remark following `\eqref{Phin-formula}`, L523). -/
theorem minus_branch_not_powerSeries {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ Φ : PowerSeries ℚ,
      2 * PowerSeries.X * Φ =
        ((qMetallicR n : PowerSeries ℤ).map (Int.castRingHom ℚ)) -
          PowerSeries.posSqrt ((qMetallicP n : PowerSeries ℤ).map (Int.castRingHom ℚ)) := by
  rintro ⟨Φ, hΦ⟩
  have h0 := congrArg PowerSeries.constantCoeff hΦ
  have hR0 : PowerSeries.constantCoeff ((qMetallicR n : PowerSeries ℤ).map (Int.castRingHom ℚ)) =
      -1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      Polynomial.coeff_coe, coeff_qMetallicR_zero hn]
    simp
  simp only [map_mul, map_ofNat, PowerSeries.constantCoeff_X, mul_zero, zero_mul, map_sub, hR0,
    PowerSeries.constantCoeff_posSqrt] at h0
  norm_num at h0

/-! ### Initial `2n + 1` Coefficients (`\eqref{Phin-SE}`) -/

private theorem coeff_qMetallicR_explicit (n k : ℕ) :
    (qMetallicR n).coeff k =
      (if k = 0 then -1 else 0) +
      (if 1 ≤ k ∧ k ≤ n then 1 else 0) +
      (if k = 1 then 1 else 0) +
      (if k = n + 1 then 1 else 0) -
      (if k = n then 1 else 0) := by
  rw [qMetallicR_def, Polynomial.coeff_add]
  have hmul : ((Polynomial.X ^ n + 1) * (Polynomial.X - 1) : ℤ[X]).coeff k =
      (if k = n + 1 then 1 else 0) - (if k = n then 1 else 0) +
        (if k = 1 then 1 else 0) - (if k = 0 then 1 else 0) := by
    have : ((Polynomial.X ^ n + 1) * (Polynomial.X - 1) : ℤ[X]) =
        Polynomial.X ^ (n + 1) - Polynomial.X ^ n + Polynomial.X - 1 := by ring
    rw [this]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one]
    split_ifs <;> omega
  rw [hmul]
  cases k with
  | zero => simp; omega
  | succ m =>
    simp only [Polynomial.coeff_X_mul, coeff_qIntPoly]
    split_ifs <;> omega

private theorem qMetallicCoeff_step_eq {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    PowerSeries.coeff l (PowerSeries.X * qMetallicSeries n ^ 2) =
      -qMetallicCoeff n l +
      (∑ j ∈ Finset.Icc 1 (min l n), qMetallicCoeff n (l - j)) +
      (if 1 ≤ l then qMetallicCoeff n (l - 1) else 0) +
      (if n + 1 ≤ l then qMetallicCoeff n (l - (n + 1)) else 0) -
      (if n ≤ l then qMetallicCoeff n (l - n) else 0) +
      (if l = 0 then 1 else 0) := by
  have hq := congrArg (PowerSeries.coeff l) (qMetallicSeries_quadratic_eq hn)
  rw [map_add, PowerSeries.coeff_one] at hq
  nth_rw 2 [PowerSeries.coeff_mul] at hq
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (qMetallicR n : PowerSeries ℤ) *
        PowerSeries.coeff b (qMetallicSeries n)), Finset.sum_range_succ'] at hq
  simp only [Polynomial.coeff_coe, coeff_qMetallicR_zero hn, Nat.sub_zero,
    ← qMetallicCoeff_def, neg_one_mul] at hq
  have hsum : ∑ k ∈ Finset.range l,
      (qMetallicR n).coeff (k + 1) * qMetallicCoeff n (l - (k + 1)) =
      (∑ j ∈ Finset.Icc 1 (min l n), qMetallicCoeff n (l - j)) +
      (if 1 ≤ l then qMetallicCoeff n (l - 1) else 0) +
      (if n + 1 ≤ l then qMetallicCoeff n (l - (n + 1)) else 0) -
      (if n ≤ l then qMetallicCoeff n (l - n) else 0) := by
    have hterm : ∀ k ∈ Finset.range l,
        (qMetallicR n).coeff (k + 1) * qMetallicCoeff n (l - (k + 1)) =
        (if k + 1 ≤ n then qMetallicCoeff n (l - (k + 1)) else 0) +
        (if k = 0 then qMetallicCoeff n (l - 1) else 0) +
        (if k = n then qMetallicCoeff n (l - (n + 1)) else 0) -
        (if k + 1 = n then qMetallicCoeff n (l - n) else 0) := by
      intro k _
      rw [coeff_qMetallicR_explicit n (k + 1)]
      have h0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have h1 : 1 ≤ k + 1 := Nat.succ_pos k
      simp only [h0, h1, ↓reduceIte, true_and]
      split_ifs <;> subst_vars <;> try omega
      all_goals ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have s1 : ∑ k ∈ Finset.range l, (if k + 1 ≤ n then qMetallicCoeff n (l - (k + 1)) else 0) =
        ∑ j ∈ Finset.Icc 1 (min l n), qMetallicCoeff n (l - j) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
        rw [Finset.mem_Icc, le_min_iff]; omega
      · intro j hj; rw [Finset.mem_Icc, le_min_iff] at hj
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro k _; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro k _; rfl
    have s2 : ∑ k ∈ Finset.range l, (if k = 0 then qMetallicCoeff n (l - 1) else 0) =
        if 1 ≤ l then qMetallicCoeff n (l - 1) else 0 := by
      rw [Finset.sum_ite_eq']; simp only [Finset.mem_range, show 0 < l ↔ 1 ≤ l by omega]
    have s3 : ∑ k ∈ Finset.range l, (if k = n then qMetallicCoeff n (l - (n + 1)) else 0) =
        if n + 1 ≤ l then qMetallicCoeff n (l - (n + 1)) else 0 := by
      rw [Finset.sum_ite_eq']; simp only [Finset.mem_range, show n < l ↔ n + 1 ≤ l by omega]
    have s4 : ∑ k ∈ Finset.range l, (if k + 1 = n then qMetallicCoeff n (l - n) else 0) =
        if n ≤ l then qMetallicCoeff n (l - n) else 0 := by
      have hrewrite : ∑ k ∈ Finset.range l, (if k + 1 = n then qMetallicCoeff n (l - n) else 0) =
          ∑ k ∈ Finset.range l, (if k = n - 1 then qMetallicCoeff n (l - n) else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have : k + 1 = n ↔ k = n - 1 := by omega
        simp only [this]
      rw [hrewrite, Finset.sum_ite_eq']
      simp only [Finset.mem_range, show n - 1 < l ↔ n ≤ l by omega]
    rw [s1, s2, s3, s4]
  rw [hq, hsum]; ring

private theorem qMetallicCoeff_initial_block {n : ℕ} (hn : 1 ≤ n) :
    ∀ l ≤ 2 * n, qMetallicCoeff n l = if l < n ∨ l = 2 * n then 1 else 0 := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro hl
    have hq := qMetallicCoeff_step_eq hn l
    by_cases hl0 : l = 0
    · subst hl0
      simp only [PowerSeries.coeff_zero_X_mul, Nat.zero_min,
        Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty,
        ↓reduceIte, not_le_of_gt (by omega : 0 < n), not_le_of_gt (by omega : 0 < n + 1)] at hq
      simp only [show 0 < n ∨ (0 : ℕ) = 2 * n from Or.inl hn, ↓reduceIte]
      omega
    · have hlpos : 1 ≤ l := by omega
      have hlhs : PowerSeries.coeff l (PowerSeries.X * qMetallicSeries n ^ 2) =
          ∑ i ∈ Finset.range l, qMetallicCoeff n i * qMetallicCoeff n (l - 1 - i) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
        rw [PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b ↦ PowerSeries.coeff a (qMetallicSeries n) *
              PowerSeries.coeff b (qMetallicSeries n))]
        rfl
      rw [hlhs] at hq
      simp only [hl0, hlpos, ↓reduceIte, add_zero] at hq
      by_cases hln : l < n
      · have hconv : ∑ i ∈ Finset.range l, qMetallicCoeff n i * qMetallicCoeff n (l - 1 - i) =
            (l : ℤ) := by
          have : ∑ i ∈ Finset.range l, qMetallicCoeff n i * qMetallicCoeff n (l - 1 - i) =
              ∑ _i ∈ Finset.range l, (1 : ℤ) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            rw [ih i (by omega) (by omega), ih (l - 1 - i) (by omega) (by omega)]
            simp [show i < n by omega, show l - 1 - i < n by omega]
          rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have hsum1 : ∑ j ∈ Finset.Icc 1 (min l n), qMetallicCoeff n (l - j) = (l : ℤ) := by
          rw [min_eq_left (le_of_lt hln)]
          have : ∑ j ∈ Finset.Icc 1 l, qMetallicCoeff n (l - j) =
              ∑ _j ∈ Finset.Icc 1 l, (1 : ℤ) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_Icc] at hj
            rw [ih (l - j) (by omega) (by omega)]
            simp [show l - j < n by omega]
          rw [this, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; omega
        have hk1 : qMetallicCoeff n (l - 1) = 1 := by
          rw [ih (l - 1) (by omega) (by omega)]; simp [show l - 1 < n by omega]
        have hnot1 : ¬ n + 1 ≤ l := by omega
        have hnot2 : ¬ n ≤ l := by omega
        rw [hconv, hsum1, hk1] at hq
        simp only [hnot1, hnot2, ↓reduceIte] at hq
        simp only [show l < n ∨ l = 2 * n from Or.inl hln, ↓reduceIte]; omega
      · by_cases hl2n : l < 2 * n
        · have hconv : ∑ i ∈ Finset.range l, qMetallicCoeff n i * qMetallicCoeff n (l - 1 - i) =
              ((2 * n - l : ℕ) : ℤ) := by
            have : ∑ i ∈ Finset.range l, qMetallicCoeff n i * qMetallicCoeff n (l - 1 - i) =
                ∑ i ∈ Finset.range l, if l - n ≤ i ∧ i < n then (1 : ℤ) else 0 := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [Finset.mem_range] at hi
              rw [ih i (by omega) (by omega), ih (l - 1 - i) (by omega) (by omega)]
              have h1 : i ≠ 2 * n := by omega
              have h2 : l - 1 - i ≠ 2 * n := by omega
              simp only [h1, h2, or_false]; split_ifs <;> omega
            rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hset : (Finset.range l).filter (fun i ↦ l - n ≤ i ∧ i < n) =
                Finset.Ico (l - n) n := by
              ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
            rw [hset, Nat.card_Ico]; omega
          have hsum1 : ∑ j ∈ Finset.Icc 1 (min l n), qMetallicCoeff n (l - j) =
              ((2 * n - l : ℕ) : ℤ) := by
            rw [min_eq_right (by omega : n ≤ l)]
            have : ∑ j ∈ Finset.Icc 1 n, qMetallicCoeff n (l - j) =
                ∑ j ∈ Finset.Icc 1 n, if l - n + 1 ≤ j then (1 : ℤ) else 0 := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [Finset.mem_Icc] at hj
              rw [ih (l - j) (by omega) (by omega)]
              have h2 : l - j ≠ 2 * n := by omega
              simp only [h2, or_false]; split_ifs <;> omega
            rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hset : (Finset.Icc 1 n).filter (fun j ↦ l - n + 1 ≤ j) =
                Finset.Icc (l - n + 1) n := by
              ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            rw [hset, Nat.card_Icc]; omega
          have hk1 : qMetallicCoeff n (l - 1) = if l = n then 1 else 0 := by
            rw [ih (l - 1) (by omega) (by omega)]; split_ifs <;> omega
          have hkn : qMetallicCoeff n (l - n) = 1 := by
            rw [ih (l - n) (by omega) (by omega)]; simp [show l - n < n by omega]
          have hkn1 : (if n + 1 ≤ l then qMetallicCoeff n (l - (n + 1)) else 0) =
              if n + 1 ≤ l then 1 else 0 := by
            split_ifs with h
            · rw [ih (l - (n + 1)) (by omega) (by omega)]; simp [show l - (n + 1) < n by omega]
            · rfl
          have hnl : n ≤ l := by omega
          rw [hconv, hsum1, hk1, hkn1] at hq
          simp only [hnl, ↓reduceIte, hkn] at hq
          have hnot : ¬ (l < n ∨ l = 2 * n) := by omega
          simp only [hnot, ↓reduceIte]
          split_ifs at hq <;> omega
        · have hl_eq : l = 2 * n := by omega
          subst hl_eq
          have hconv : ∑ i ∈ Finset.range (2 * n),
              qMetallicCoeff n i * qMetallicCoeff n (2 * n - 1 - i) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            rw [ih i (by omega) (by omega), ih (2 * n - 1 - i) (by omega) (by omega)]
            have h1 : i ≠ 2 * n := by omega
            have h2 : 2 * n - 1 - i ≠ 2 * n := by omega
            simp only [h1, h2, or_false]; split_ifs <;> omega
          have hsum1 : ∑ j ∈ Finset.Icc 1 (min (2 * n) n), qMetallicCoeff n (2 * n - j) = 0 := by
            rw [min_eq_right (by omega : n ≤ 2 * n)]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [Finset.mem_Icc] at hj
            rw [ih (2 * n - j) (by omega) (by omega)]
            simp [show ¬ (2 * n - j < n) by omega, show 2 * n - j ≠ 2 * n by omega]
          have hk1 : qMetallicCoeff n (2 * n - 1) = 0 := by
            rw [ih (2 * n - 1) (by omega) (by omega)]
            simp [show ¬ (2 * n - 1 < n) by omega, show 2 * n - 1 ≠ 2 * n by omega]
          have hkn1 : qMetallicCoeff n (2 * n - (n + 1)) = 1 := by
            rw [ih (2 * n - (n + 1)) (by omega) (by omega)]
            simp [show 2 * n - (n + 1) < n by omega]
          have hkn : qMetallicCoeff n (2 * n - n) = 0 := by
            rw [ih (2 * n - n) (by omega) (by omega)]
            simp [show ¬ (2 * n - n < n) by omega, show 2 * n - n ≠ 2 * n by omega]
          have h1 : n + 1 ≤ 2 * n := by omega
          have h2 : n ≤ 2 * n := by omega
          rw [hconv, hsum1, hk1] at hq
          simp only [h1, h2, ↓reduceIte, hkn1, hkn] at hq
          simp only [or_true, ↓reduceIte]; omega

/-- Initial coefficients `κ_l(φ_n) = 1` for `0 ≤ l < n` (`\eqref{Phin-SE}`). -/
theorem qMetallicCoeff_lt {n l : ℕ} (hn : 1 ≤ n) (hl : l < n) :
    qMetallicCoeff n l = 1 := by
  rw [qMetallicCoeff_initial_block hn l (by omega)]
  simp [hl]

/-- Vanishing gap `κ_l(φ_n) = 0` for `n ≤ l < 2n` (`\eqref{Phin-SE}`). -/
theorem qMetallicCoeff_Ico {n l : ℕ} (hn : 1 ≤ n) (h1 : n ≤ l) (h2 : l < 2 * n) :
    qMetallicCoeff n l = 0 := by
  rw [qMetallicCoeff_initial_block hn l (by omega)]
  have hnot : ¬ (l < n ∨ l = 2 * n) := by omega
  simp [hnot]

/-- First coefficient after the vanishing gap: `κ_{2n}(φ_n) = 1` (`\eqref{Phin-SE}`). -/
theorem qMetallicCoeff_two_mul {n : ℕ} (hn : 1 ≤ n) :
    qMetallicCoeff n (2 * n) = 1 := by
  rw [qMetallicCoeff_initial_block hn (2 * n) le_rfl]
  simp

@[simp]
theorem constantCoeff_qMetallicSeries {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.constantCoeff (qMetallicSeries n) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← qMetallicCoeff_def]
  exact qMetallicCoeff_lt hn hn

/-! ### Link Between `[φ_1]_q` and RNA Secondary Structures (`\eqref{G=A2}`, `\eqref{G=A}`) -/

/-- Exact power series identity (`\eqref{G=A2}`): `Φ_1(q) = 1 + q - q A(-q)`. -/
theorem qMetallicSeries_one_eq_rnaSeries :
    qMetallicSeries 1 = 1 + PowerSeries.X - PowerSeries.X * PowerSeries.rescale (-1) rnaSeries := by
  set B : PowerSeries ℤ := PowerSeries.rescale (-1) rnaSeries
  have hB : PowerSeries.X ^ 2 * B ^ 2 - (PowerSeries.X ^ 2 + PowerSeries.X + 1) * B + 1 = 0 := by
    have h := congrArg (PowerSeries.rescale (-1 : ℤ)) rnaSeries_quadratic_eq
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_neg,
      PowerSeries.rescale_X] at h
    linear_combination h
  set Φ : PowerSeries ℤ := 1 + PowerSeries.X - PowerSeries.X * B
  have hΦ : PowerSeries.X * Φ ^ 2 = (qMetallicR 1 : PowerSeries ℤ) * Φ + 1 := by
    have hR1 : (qMetallicR 1 : PowerSeries ℤ) = -1 + PowerSeries.X + PowerSeries.X ^ 2 := by
      rw [qMetallicR_one]; simp
    rw [hR1]
    dsimp only [Φ]
    linear_combination PowerSeries.X * hB
  exact (qMetallicSeries_unique_quadratic le_rfl hΦ).symm

/-- Signed-shift identity (`\eqref{G=A}`): `κ_l(φ_1) = (-1)^l a_{l-1}` for all `l ≥ 2`. -/
theorem qMetallicCoeff_one_eq_rnaCount {l : ℕ} (hl : 2 ≤ l) :
    qMetallicCoeff 1 l = (-1 : ℤ) ^ l * (rnaCount (l - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [qMetallicCoeff_def, qMetallicSeries_one_eq_rnaSeries]
  simp only [map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
    show 2 + m ≠ 0 by omega, show 2 + m ≠ 1 by omega, ↓reduceIte, zero_add, zero_sub]
  rw [show 2 + m = (m + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale,
    coeff_rnaSeries]
  rw [show (m + 1) + 1 - 1 = m + 1 by omega, pow_succ]
  ring

/-! ### Example 2.1: `n = 1, 2, 3, 5` -/

/-- Functional equation (`\eqref{GREq}`) for the `q`-golden ratio `Φ_1`. -/
theorem qMetallicSeries_one_quadratic :
    PowerSeries.X * qMetallicSeries 1 ^ 2 +
      (1 - PowerSeries.X - PowerSeries.X ^ 2) * qMetallicSeries 1 - 1 = 0 := by
  have h := qMetallicSeries_quadratic_eq (n := 1) le_rfl
  rw [qMetallicR_one] at h
  simp only [Polynomial.coe_add, Polynomial.coe_neg, Polynomial.coe_one, Polynomial.coe_X,
    Polynomial.coe_pow] at h
  linear_combination h

/-- Functional equation (`\eqref{SilverFE}`) for the `q`-silver ratio `Φ_2`. -/
theorem qMetallicSeries_two_quadratic :
    PowerSeries.X * qMetallicSeries 2 ^ 2 +
      (1 - 2 * PowerSeries.X - PowerSeries.X ^ 3) * qMetallicSeries 2 - 1 = 0 := by
  have h := qMetallicSeries_quadratic_eq (n := 2) (by norm_num)
  have h2 : ((2 : ℤ[X]) : PowerSeries ℤ) = 2 := by
    rw [show (2 : ℤ[X]) = Polynomial.C 2 by rfl, Polynomial.coe_C, map_ofNat]
  rw [qMetallicR_two] at h
  simp only [Polynomial.coe_add, Polynomial.coe_neg, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_X, Polynomial.coe_pow, h2] at h
  linear_combination h

/-- Explicit polynomial `R_3(q) = -1 + 2q + q^2 + q^4` (`\eqref{BronzeEF}`). -/
theorem qMetallicR_three :
    qMetallicR 3 = -1 + 2 * Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 4 := by
  rw [qMetallicR_eq_sum (by norm_num)]; simp

/-- Functional equation (`\eqref{BronzeEF}`) for the `q`-bronze ratio `Φ_3`. -/
theorem qMetallicSeries_three_quadratic :
    PowerSeries.X * qMetallicSeries 3 ^ 2 +
      (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 4) * qMetallicSeries 3 - 1 =
      0 := by
  have h := qMetallicSeries_quadratic_eq (n := 3) (by norm_num)
  have h2 : ((2 : ℤ[X]) : PowerSeries ℤ) = 2 := by
    rw [show (2 : ℤ[X]) = Polynomial.C 2 by rfl, Polynomial.coe_C, map_ofNat]
  rw [qMetallicR_three] at h
  simp only [Polynomial.coe_add, Polynomial.coe_neg, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_X, Polynomial.coe_pow, h2] at h
  linear_combination h

/-- Explicit polynomial `R_5(q) = -1 + 2q + q^2 + q^3 + q^4 + q^6` (Example 2.1, `n = 5`). -/
theorem qMetallicR_five :
    qMetallicR 5 = -1 + 2 * Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 +
      Polynomial.X ^ 4 + Polynomial.X ^ 6 := by
  rw [qMetallicR_eq_sum (by norm_num)]
  have hs : ∑ j ∈ Finset.Ico 2 5, (Polynomial.X : ℤ[X]) ^ j =
      Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [show Finset.Ico 2 5 = {2, 3, 4} by decide]; simp; ring
  rw [hs]; ring

/-- Explicit polynomial `Q_5(q)` (Example 2.1, `n = 5`). -/
theorem qMetallicQ_five :
    qMetallicQ 5 = 1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
      4 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 5 + 4 * Polynomial.X ^ 6 +
      3 * Polynomial.X ^ 7 + 2 * Polynomial.X ^ 8 + Polynomial.X ^ 9 + Polynomial.X ^ 10 := by
  rw [qMetallicQ_eq_sum (by norm_num)]
  have h1 : Finset.Icc 1 (5 - 1) = {1, 2, 3, 4} := by decide
  rw [h1]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, map_ofNat, map_one, one_mul,
    pow_one]
  rw [show (5 : ℤ) + 2 = 7 by norm_num, map_ofNat]
  ring

/-- Functional equation for `Φ_5` (Example 2.1, `n = 5`). -/
theorem qMetallicSeries_five_quadratic :
    PowerSeries.X * qMetallicSeries 5 ^ 2 +
      (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 -
        PowerSeries.X ^ 4 - PowerSeries.X ^ 6) * qMetallicSeries 5 - 1 = 0 := by
  have h := qMetallicSeries_quadratic_eq (n := 5) (by norm_num)
  have h2 : ((2 : ℤ[X]) : PowerSeries ℤ) = 2 := by
    rw [show (2 : ℤ[X]) = Polynomial.C 2 by rfl, Polynomial.coe_C, map_ofNat]
  rw [qMetallicR_five] at h
  simp only [Polynomial.coe_add, Polynomial.coe_neg, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_X, Polynomial.coe_pow, h2] at h
  linear_combination h

/-- Fast `O(N^2)` prefix list generator for `[κ_0(φ_n), …, κ_m(φ_n)]` using the convolution
recurrence derived from `q Φ_n^2 = R_n Φ_n + 1`. -/
private def qMetallicNext (n m : ℕ) (prev : List ℤ) : ℤ :=
  let get (k : ℕ) : ℤ := prev.getD k 0
  let conv := ((List.range (m + 1)).map fun i ↦ get i * get (m - i)).sum
  let lin :=
    ((List.range (min (m + 1) n)).map fun j ↦ get (m - j)).sum +
    get m +
    (if n ≤ m then get (m - n) else 0) -
    (if n ≤ m + 1 then get (m + 1 - n) else 0)
  lin - conv

private def qMetallicPrefix (n : ℕ) : ℕ → List ℤ
  | 0 => [1]
  | m + 1 =>
    let prev := qMetallicPrefix n m
    prev ++ [qMetallicNext n m prev]

private theorem list_range_map_sum (k : ℕ) (f : ℕ → ℤ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

private theorem qMetallicPrefix_eq_map {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    qMetallicPrefix n m = (List.range (m + 1)).map (qMetallicCoeff n) := by
  induction m with
  | zero =>
    rw [qMetallicPrefix, List.range_one, List.map_singleton, qMetallicCoeff_lt hn hn]
  | succ m ih =>
    rw [qMetallicPrefix, ih, List.range_succ (n := m + 1), List.map_append, List.map_singleton]
    congr 1
    simp only [List.singleton_inj]
    set prev := (List.range (m + 1)).map (qMetallicCoeff n)
    have hget : ∀ k ≤ m, prev.getD k 0 = qMetallicCoeff n k := by
      intro k hk
      simp only [prev, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : k < m + 1), Option.map_some, Option.getD_some]
    have hq := qMetallicCoeff_step_eq hn (m + 1)
    rw [PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a (qMetallicSeries n) *
          PowerSeries.coeff b (qMetallicSeries n))] at hq
    simp only [← qMetallicCoeff_def, show 1 ≤ m + 1 by omega, show m + 1 ≠ 0 by omega,
      ↓reduceIte, Nat.add_sub_cancel, add_zero, show n + 1 ≤ m + 1 ↔ n ≤ m by omega] at hq
    rw [qMetallicNext]
    dsimp only
    rw [list_range_map_sum, list_range_map_sum]
    have hconv : ∑ i ∈ Finset.range (m + 1), prev.getD i 0 * prev.getD (m - i) 0 =
        ∑ i ∈ Finset.range (m + 1), qMetallicCoeff n i * qMetallicCoeff n (m - i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [hget i (by omega), hget (m - i) (by omega)]
    have hsum1 : ∑ j ∈ Finset.range (min (m + 1) n), prev.getD (m - j) 0 =
        ∑ j ∈ Finset.Icc 1 (min (m + 1) n), qMetallicCoeff n (m + 1 - j) := by
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j _; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [hget (m - j) (by omega)]
        congr 1; omega
    have hm1 : prev.getD m 0 = qMetallicCoeff n m := hget m le_rfl
    have hmn : (if n ≤ m then prev.getD (m - n) 0 else 0) =
        if n ≤ m then qMetallicCoeff n (m - n) else 0 := by
      split_ifs with h
      · exact hget (m - n) (by omega)
      · rfl
    have hmn1 : (if n ≤ m + 1 then prev.getD (m + 1 - n) 0 else 0) =
        if n ≤ m + 1 then qMetallicCoeff n (m + 1 - n) else 0 := by
      split_ifs with h
      · exact hget (m + 1 - n) (by omega)
      · rfl
    rw [Nat.add_sub_add_right, show m.succ = m + 1 from rfl] at hq
    rw [hconv, hsum1, hm1, hmn, hmn1]
    omega

/-- Initial coefficients `κ_0(φ_1), …, κ_20(φ_1)` matching `\eqref{SEPhi1}` and Example 2.1. -/
theorem qMetallicSeries_one_initial_coeffs :
    List.map (qMetallicCoeff 1) (List.range 21) =
      [1, 0, 1, -1, 2, -4, 8, -17, 37, -82, 185, -423, 978, -2283, 5373, -12735,
        30372, -72832, 175502, -424748, 1032004] := by
  rw [← qMetallicPrefix_eq_map le_rfl 20]; decide

/-- Initial coefficients `κ_0(φ_2), …, κ_20(φ_2)` matching `\eqref{SilverS}` (Example 2.1). -/
theorem qMetallicSeries_two_initial_coeffs :
    List.map (qMetallicCoeff 2) (List.range 21) =
      [1, 1, 0, 0, 1, 0, -2, 1, 4, -5, -7, 18, 7, -55, 18, 146, -155, -322, 692, 476, -2446] := by
  rw [← qMetallicPrefix_eq_map (by norm_num) 20]; decide

/-- Initial coefficients `κ_0(φ_3), …, κ_22(φ_3)` matching `\eqref{BronzeS}` (Example 2.1). -/
theorem qMetallicSeries_three_initial_coeffs :
    List.map (qMetallicCoeff 3) (List.range 23) =
      [1, 1, 1, 0, 0, 0, 1, 0, -1, -2, 2, 4, 1, -11, -7, 15, 34, -17, -83, -38, 189, 215,
        -260] := by
  rw [← qMetallicPrefix_eq_map (by norm_num) 22]; decide

/-- Initial coefficients `κ_0(φ_5), …, κ_27(φ_5)` matching Example 2.1 (`n = 5`). -/
theorem qMetallicSeries_five_initial_coeffs :
    List.map (qMetallicCoeff 5) (List.range 28) =
      [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 0, 3, 3, -2, -7, -4, -1, 10, 21, 9,
        -30, -44, -28] := by
  rw [← qMetallicPrefix_eq_map (by norm_num) 27]; decide

end Papers.arxiv_2604_19898
