module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhicong Lin, Yongzhou Wen, Sherry H. F. Yan, "Bijective proofs of several conjectures on
   Jacobi permutations", arXiv:2608.11771, https://arxiv.org/abs/2608.11771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2608_11771.PolynomialRecurrences
public import TauCeti.RingTheory.PowerSeries.Exp

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Exponential Generating Functions for Jacobi Permutations (`arXiv:2608.11771`)

Formal power series derivations of the bivariate ascent generating function $D(t; z)$, the
equinumerosity $|\mathcal{J}_S| = |\mathcal{A}^{\mathrm{I}}_S|$, and the trivariate closed form
for $F(t; x, y)$ proved under standard Lean axioms.

## Main declarations

- `TSer`, `tVar`, `ρ`, `D_coeff`, `D_series`, `D_even`, `D_odd`, `Q_series`, `lem_jacobi_D`.
- `card_jacobiPermsN_eq_card_andreIPermsN`, `card_jacobiPerms_eq_card_andreIPerms`.
- `Eρ`, `N_D`, `M_D`, `isUnit_M_D`, `eq_jacobi_D_closed_mul`, `eq_jacobi_D_closed`.
- `MvXY`, `xVar`, `yVar`, `F_series`, `H_series`, `eq_jacobi_F_boundary`,
  `eq_jacobi_F_differential`, `eq_jacobi_H_formula_mul`, `eq_jacobi_H_formula`,
  `eq_jacobi_F_in_D`.
- `Ex`, `Ey`, `Exy`, `Exy_eq_Ex_mul_Ey`, `N_F`, `M_F`, `isUnit_M_F`,
  `thm_jacobi_F_closed_mul`, `thm_jacobi_F_closed`.
- `MvTXY`, `tVar_mv3`, `xVar_mv3`, `yVar_mv3`, `ρ_mv3`, `F_mv3`, `Ex_mv3`, `Ey_mv3`,
  `Exy_mv3`, `N_F_mv3`, `M_F_mv3`, `isUnit_M_F_mv3`, `thm_jacobi_F_closed_mv3_mul`,
  `thm_jacobi_F_closed_mv3`.

## Source correspondence

`Jacobi-V0804.tex`:
- Section 1, lines 390–404 (`eq:jacobi-D-closed`): `D_series`, `eq_jacobi_D_closed_mul`,
  `eq_jacobi_D_closed`.
- Section 1, lines 419–447 (`thm:jacobi-F-closed`, `eq:jacobi-F-closed`): `F_series`,
  `thm_jacobi_F_closed_mul`, `thm_jacobi_F_closed`, `thm_jacobi_F_closed_mv3`.
- Section 3, line 2536 ($|\mathcal{J}_S| = |\mathcal{A}^{\mathrm{I}}_S|$):
  `card_jacobiPermsN_eq_card_andreIPermsN`, `card_jacobiPerms_eq_card_andreIPerms`.
- Section 5, lines 2965–3028 (`lem:jacobi-D`, `eq:jacobi-D-relations`): `lem_jacobi_D`.
- Section 5, lines 3030–3145 (`eq:jacobi-F-boundary`, `eq:jacobi-F-differential`,
  `eq:jacobi-H-formula`, `eq:jacobi-F-in-D`): `eq_jacobi_F_boundary`,
  `eq_jacobi_F_differential`, `eq_jacobi_H_formula`, `eq_jacobi_F_in_D`,
  `thm_jacobi_F_closed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_11771

open scoped PowerSeries

/-! ### 1. Univariate Exponential Generating Series $D(t; z)$ and Differential Relations -/

section UnivariateD

private lemma derivative_C_eq_zero {R : Type*} [CommSemiring R] (r : R) :
    PowerSeries.derivative (PowerSeries.C r) = 0 := by ext n; simp
private lemma derivative_C_mul {R : Type*} [CommSemiring R] (r : R) (f : PowerSeries R) :
    PowerSeries.derivative (PowerSeries.C r * f) = PowerSeries.C r * PowerSeries.derivative f := by
  ext n; simp [PowerSeries.coeff_derivative]
private lemma derivative_mul_eq {R : Type*} [CommSemiring R] (f g : PowerSeries R) :
    PowerSeries.derivative (f * g) =
      f * PowerSeries.derivative g + g * PowerSeries.derivative f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
private lemma rescale_C_self {R : Type*} [CommSemiring R] (a r : R) :
    PowerSeries.rescale a (PowerSeries.C r) = PowerSeries.C r := by
  ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]; split_ifs with h <;> simp [h]

/-- Formal power series ring `ℚ⟦X⟧` in the ascent indeterminate `t`. -/
abbrev TSer : Type := PowerSeries ℚ

/-- The ascent indeterminate `t` in `TSer = ℚ⟦X⟧`. -/
noncomputable def tVar : TSer := PowerSeries.X
theorem tVar_def : tVar = PowerSeries.X := by rfl
@[simp] private lemma constantCoeff_tVar : PowerSeries.constantCoeff tVar = 0 := by simp [tVar_def]

private noncomputable instance instInvertibleTwoAlgebra {R : Type*} [CommRing R] [Algebra ℚ R] :
    Invertible (2 : R) :=
  ⟨algebraMap ℚ R (2⁻¹ : ℚ),
    by rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num,
    by rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num⟩

/-- Canonical formal square root `ρ = √(1 - 2t)` in `TSer` with constant coefficient `1`. -/
noncomputable def ρ : TSer := PowerSeries.posSqrt (1 - 2 * tVar)
theorem ρ_def : ρ = PowerSeries.posSqrt (1 - 2 * tVar) := by rfl
/-- The constant coefficient of `ρ` in `ℚ` equals `1`. -/
@[simp] theorem constantCoeff_ρ : PowerSeries.constantCoeff ρ = 1 := by
  rw [ρ_def, PowerSeries.constantCoeff_posSqrt]
/-- Fundamental quadratic relation `ρ ^ 2 = 1 - 2 * tVar`. -/
theorem ρ_sq : ρ ^ 2 = 1 - 2 * tVar := by rw [ρ_def]; exact PowerSeries.posSqrt_sq (by simp)

/-- Ascent polynomial `jacobiAscPoly n` embedded as a formal power series in `t`. -/
noncomputable def D_coeff (n : ℕ) : TSer := (jacobiAscPoly n : TSer)
theorem D_coeff_def : D_coeff = fun n ↦ (jacobiAscPoly n : TSer) := by rfl
/-- Pointwise evaluation of `D_coeff`. -/
@[simp] theorem D_coeff_apply (n : ℕ) : D_coeff n = (jacobiAscPoly n : TSer) := by rfl
/-- Degree-zero value `D_coeff 0 = 1`. -/
theorem D_coeff_zero : D_coeff 0 = 1 := by simp

/-- Bivariate exponential generating series `D(t; z) = ∑_{n ≥ 0} D_n(t) z^n / n!` over `TSer`. -/
noncomputable def D_series : PowerSeries TSer := PowerSeries.egf D_coeff
theorem D_series_def : D_series = PowerSeries.egf D_coeff := by rfl
/-- Even-index part `D_e(t; z) = ∑_{n ≥ 0} D_{2n}(t) z^{2n} / (2n)!` of `D_series`. -/
noncomputable def D_even : PowerSeries TSer :=
  PowerSeries.egf fun n ↦ if Even n then D_coeff n else 0
theorem D_even_def : D_even = PowerSeries.egf fun n ↦ if Even n then D_coeff n else 0 := by rfl
/-- Odd-index part `D_o(t; z) = ∑_{n ≥ 0} D_{2n+1}(t) z^{2n+1} / (2n+1)!` of `D_series`. -/
noncomputable def D_odd : PowerSeries TSer :=
  PowerSeries.egf fun n ↦ if Odd n then D_coeff n else 0
theorem D_odd_def : D_odd = PowerSeries.egf fun n ↦ if Odd n then D_coeff n else 0 := by rfl
/-- Auxiliary series `Q(t; z) = 1 + t (D_e(t; z) - 1)` in `PowerSeries TSer`. -/
noncomputable def Q_series : PowerSeries TSer := 1 + PowerSeries.C tVar * (D_even - 1)
theorem Q_series_def : Q_series = 1 + PowerSeries.C tVar * (D_even - 1) := by rfl

private lemma egf_even_add_odd {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) :
    PowerSeries.egf a = (PowerSeries.egf fun n ↦ if Even n then a n else 0) +
      PowerSeries.egf fun n ↦ if Odd n then a n else 0 := by
  rw [← PowerSeries.egf_add]; congr 1; ext n
  by_cases he : Even n
  · simp [he, Nat.not_odd_iff_even.mpr he]
  · simp [he, Nat.not_even_iff_odd.mp he]

/-- Decomposition of `D_series` into its even and odd parts. -/
theorem D_series_eq_D_even_add_D_odd : D_series = D_even + D_odd := by
  rw [D_series_def, D_even_def, D_odd_def]; exact egf_even_add_odd D_coeff
/-- Even parity of `D_even` under `z ↦ -z`. -/
theorem rescale_neg_one_D_even : PowerSeries.rescale (-1 : TSer) D_even = D_even := by
  ext n; rw [PowerSeries.coeff_rescale, D_even_def, PowerSeries.coeff_egf]
  by_cases he : Even n <;> simp [he]
/-- Odd parity of `D_odd` under `z ↦ -z`. -/
theorem rescale_neg_one_D_odd : PowerSeries.rescale (-1 : TSer) D_odd = -D_odd := by
  ext n; rw [PowerSeries.coeff_rescale, map_neg, D_odd_def, PowerSeries.coeff_egf]
  by_cases ho : Odd n <;> simp [ho, Odd.neg_one_pow]
/-- Constant coefficient of `D_series` with respect to `z`. -/
@[simp] theorem constantCoeff_D_series : PowerSeries.constantCoeff D_series = 1 := by
  simp [D_series_def]
/-- Constant coefficient of `D_even` with respect to `z`. -/
@[simp] theorem constantCoeff_D_even : PowerSeries.constantCoeff D_even = 1 := by
  simp [D_even_def]
/-- Constant coefficient of `D_odd` with respect to `z`. -/
@[simp] theorem constantCoeff_D_odd : PowerSeries.constantCoeff D_odd = 0 := by
  simp [D_odd_def]
/-- Constant coefficient of `Q_series` with respect to `z`. -/
@[simp] theorem constantCoeff_Q_series : PowerSeries.constantCoeff Q_series = 1 := by
  simp [Q_series_def]
/-- `Q_series` is a unit in `PowerSeries TSer`. -/
theorem isUnit_Q_series : IsUnit Q_series := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

private lemma egf_jacobi_relations {R : Type*} [CommRing R] [Algebra ℚ R]
    (φ : Polynomial ℚ →ₐ[ℚ] R) :
    let d : ℕ → R := fun n ↦ φ (jacobiAscPoly n)
    let D : PowerSeries R := PowerSeries.egf d
    let De : PowerSeries R := PowerSeries.egf fun n ↦ if Even n then d n else 0
    let Do : PowerSeries R := PowerSeries.egf fun n ↦ if Odd n then d n else 0
    let Q : PowerSeries R := 1 + PowerSeries.C (φ (Polynomial.X : Polynomial ℚ)) * (De - 1)
    PowerSeries.derivative D = D * Q ∧
      PowerSeries.derivative De = Do * Q ∧
      PowerSeries.derivative Do = De * Q ∧
      PowerSeries.derivative Q = PowerSeries.C (φ (Polynomial.X : Polynomial ℚ)) * Do * Q ∧
      De ^ 2 - Do ^ 2 = 1 := by
  intro d D De Do Q
  have hadd : D = De + Do := egf_even_add_odd d
  have hDe_sub : De - 1 = PowerSeries.egf fun q ↦ if 2 ≤ q ∧ Even q then d q else 0 := by
    ext q; rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_egf, PowerSeries.coeff_egf]
    rcases q with _ | _ | q
    · simp [d]
    · simp [show ¬ Even 1 by decide]
    · simp [show 2 ≤ q + 2 by omega]
  have hD' : PowerSeries.derivative D = D * Q := by
    dsimp only [D, Q]
    rw [PowerSeries.derivative_egf, mul_add, mul_one, ← mul_assoc,
      mul_comm (PowerSeries.egf d) (PowerSeries.C (φ (Polynomial.X : Polynomial ℚ))), mul_assoc,
      hDe_sub, PowerSeries.egf_mul, ← PowerSeries.smul_eq_C_mul, ← PowerSeries.egf_smul,
      ← PowerSeries.egf_add]
    congr 1; ext n
    simp only [d, jacobiAscPoly_succ, map_add, map_mul, map_sum, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with h
    · rw [map_smul, map_mul, Algebra.smul_def, map_natCast]; ring
    · simp
  have hres_De : PowerSeries.rescale (-1 : R) De = De := by
    ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_egf]
    by_cases he : Even n <;> simp [he]
  have hres_Do : PowerSeries.rescale (-1 : R) Do = -Do := by
    ext n; rw [PowerSeries.coeff_rescale, map_neg, PowerSeries.coeff_egf]
    by_cases ho : Odd n <;> simp [ho, Odd.neg_one_pow]
  have hres_Q : PowerSeries.rescale (-1 : R) Q = Q := by
    dsimp only [Q]; rw [map_add, map_one, map_mul, rescale_C_self, map_sub, map_one, hres_De]
  have hder_res : ∀ f : PowerSeries R,
      PowerSeries.rescale (-1 : R) (PowerSeries.derivative f) =
        -PowerSeries.derivative (PowerSeries.rescale (-1 : R) f) := by
    intro f; ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, map_neg,
      PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, pow_succ]; ring
  have hneg : PowerSeries.derivative De - PowerSeries.derivative Do = (Do - De) * Q := by
    have h1 := congrArg (PowerSeries.rescale (-1 : R)) hD'
    simp only [hder_res, hadd, map_mul, map_add, hres_De, hres_Do, hres_Q, map_neg] at h1
    linear_combination -h1
  have hpos : PowerSeries.derivative De + PowerSeries.derivative Do = (De + Do) * Q := by
    simpa [hadd] using hD'
  have hcancel2 : ∀ u v : PowerSeries R, 2 * u = 2 * v → u = v := by
    intro u v huv
    have hc := congrArg (PowerSeries.C (algebraMap ℚ R (2⁻¹ : ℚ)) * ·) huv
    have h1 : PowerSeries.C (algebraMap ℚ R (2⁻¹ : ℚ)) * (2 : PowerSeries R) = 1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
      norm_num
    simpa only [← mul_assoc, h1, one_mul] using hc
  have hDe' : PowerSeries.derivative De = Do * Q :=
    hcancel2 _ _ (by linear_combination hpos + hneg)
  have hDo' : PowerSeries.derivative Do = De * Q :=
    hcancel2 _ _ (by linear_combination hpos - hneg)
  have hQ' : PowerSeries.derivative Q =
      PowerSeries.C (φ (Polynomial.X : Polynomial ℚ)) * Do * Q := by
    dsimp only [Q]
    rw [map_add, PowerSeries.derivative_one, zero_add, derivative_C_mul, map_sub,
      PowerSeries.derivative_one, sub_zero, hDe', mul_assoc]
  have hsq' : PowerSeries.derivative (De ^ 2 - Do ^ 2) = 0 := by
    rw [map_sub, PowerSeries.derivative_pow, PowerSeries.derivative_pow]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, hDe', hDo']; ring
  have hsq : De ^ 2 - Do ^ 2 = 1 := by
    ext n; cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [De, Do, d]
    | succ m =>
      have hm := congrArg (PowerSeries.coeff m) hsq'
      rw [map_zero, PowerSeries.coeff_derivative,
        show ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) by simp] at hm
      have hq_ne : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hinv := congrArg (· * algebraMap ℚ R ((m : ℚ) + 1)⁻¹) hm
      have h0 : PowerSeries.coeff (m + 1) (De ^ 2 - Do ^ 2) = 0 := by
        simpa only [mul_assoc, ← map_mul, mul_inv_cancel₀ hq_ne, map_one, mul_one,
          zero_mul] using hinv
      rw [h0, PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
  exact ⟨hD', hDe', hDo', hQ', hsq⟩

private lemma coeToTSer_algHom_apply (p : Polynomial ℚ) :
    Polynomial.coeToPowerSeries.algHom ℚ p = (p : TSer) := by
  simp [Polynomial.coeToPowerSeries.algHom_apply]
private lemma tser_relations :
    PowerSeries.derivative D_series = D_series * Q_series ∧
      PowerSeries.derivative D_even = D_odd * Q_series ∧
      PowerSeries.derivative D_odd = D_even * Q_series ∧
      PowerSeries.derivative Q_series = PowerSeries.C tVar * D_odd * Q_series ∧
      D_even ^ 2 - D_odd ^ 2 = 1 := by
  have h := egf_jacobi_relations (Polynomial.coeToPowerSeries.algHom ℚ)
  have hd : ∀ n, Polynomial.coeToPowerSeries.algHom ℚ (jacobiAscPoly n) = D_coeff n := fun n ↦ by
    rw [coeToTSer_algHom_apply, D_coeff_apply]
  have hX : Polynomial.coeToPowerSeries.algHom ℚ (Polynomial.X : Polynomial ℚ) = tVar := by
    rw [coeToTSer_algHom_apply, Polynomial.coe_X, tVar_def]
  simp only [hd, hX] at h
  rwa [D_series_def, D_even_def, D_odd_def, Q_series_def, D_even_def]

/-- Differential equation `d⁄dX D_series = D_series * Q_series` with respect to `z`. -/
theorem derivative_D_series : PowerSeries.derivative D_series = D_series * Q_series :=
  tser_relations.1
/-- Even-part differential relation `d⁄dX D_even = D_odd * Q_series`. -/
theorem derivative_D_even : PowerSeries.derivative D_even = D_odd * Q_series :=
  tser_relations.2.1
/-- Odd-part differential relation `d⁄dX D_odd = D_even * Q_series`. -/
theorem derivative_D_odd : PowerSeries.derivative D_odd = D_even * Q_series :=
  tser_relations.2.2.1

/-- Coupled differential and Pythagorean identities for `D_series`, `Q_series`, `D_even`, and
`D_odd` over `TSer`. -/
theorem lem_jacobi_D :
    PowerSeries.derivative D_series = D_series * Q_series ∧
      PowerSeries.derivative Q_series = PowerSeries.C tVar * D_odd * Q_series ∧
      D_even ^ 2 - D_odd ^ 2 = 1 :=
  ⟨tser_relations.1, tser_relations.2.2.2.1, tser_relations.2.2.2.2⟩

private lemma eq_of_riccati_ode {R : Type*} [CommRing R] [Algebra ℚ R] {a b c : R}
    {f g : PowerSeries R}
    (hf : 2 * PowerSeries.derivative f =
      PowerSeries.C a * f ^ 2 + PowerSeries.C b * f + PowerSeries.C c)
    (hg : 2 * PowerSeries.derivative g =
      PowerSeries.C a * g ^ 2 + PowerSeries.C b * g + PowerSeries.C c)
    (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  ext n; induction n using Nat.strong_induction_on with | _ n ih =>
  cases n with
  | zero =>
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ m =>
    have hsq : PowerSeries.coeff m (f ^ 2) = PowerSeries.coeff m (g ^ 2) := by
      rw [sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      have heq := Finset.mem_antidiagonal.mp hpq
      rw [ih pq.1 (by omega), ih pq.2 (by omega)]
    have hRHS : PowerSeries.coeff m
          (PowerSeries.C a * f ^ 2 + PowerSeries.C b * f + PowerSeries.C c) =
        PowerSeries.coeff m
          (PowerSeries.C a * g ^ 2 + PowerSeries.C b * g + PowerSeries.C c) := by
      simp only [map_add, PowerSeries.coeff_C_mul, hsq, ih m (Nat.lt_succ_self m)]
    have hLHS : PowerSeries.coeff m (2 * PowerSeries.derivative f) =
        PowerSeries.coeff m (2 * PowerSeries.derivative g) := by rw [hf, hg, hRHS]
    simp only [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_derivative] at hLHS
    have hq_ne : (2 * ((m : ℚ) + 1)) ≠ 0 := by positivity
    have hcast : ∀ x : R, 2 * (x * ((m : R) + 1)) = x * algebraMap ℚ R (2 * ((m : ℚ) + 1)) := by
      intro x; rw [map_mul, map_ofNat, map_add, map_natCast, map_one]; ring
    rw [hcast, hcast] at hLHS
    have hinv := congrArg (· * algebraMap ℚ R (2 * ((m : ℚ) + 1))⁻¹) hLHS
    simpa only [mul_assoc, ← map_mul, mul_inv_cancel₀ hq_ne, map_one, mul_one] using hinv

private lemma aeval_one_jacobiAscPoly (n : ℕ) :
    Polynomial.aeval (1 : ℚ) (jacobiAscPoly n) = ((jacobiPermsN n).card : ℚ) := by
  rw [jacobiAscPoly_def, map_sum]; simp

/-- Equinumerosity of Jacobi permutations and André I permutations of `{1, ..., n}`. -/
theorem card_jacobiPermsN_eq_card_andreIPermsN (n : ℕ) :
    (jacobiPermsN n).card = (andreIPermsN n).card := by
  have hrel := egf_jacobi_relations (Polynomial.aeval (1 : ℚ))
  simp only [aeval_one_jacobiAscPoly, Polynomial.aeval_X] at hrel
  let D1 : PowerSeries ℚ := PowerSeries.egf fun k ↦ ((jacobiPermsN k).card : ℚ)
  let De1 : PowerSeries ℚ :=
    PowerSeries.egf fun k ↦ if Even k then ((jacobiPermsN k).card : ℚ) else 0
  let Do1 : PowerSeries ℚ :=
    PowerSeries.egf fun k ↦ if Odd k then ((jacobiPermsN k).card : ℚ) else 0
  have hD1_der : PowerSeries.derivative D1 = D1 * De1 := by
    have h1 : PowerSeries.derivative D1 = D1 * (1 + PowerSeries.C (1 : ℚ) * (De1 - 1)) := hrel.1
    simpa using h1
  have hD1_pyth : De1 ^ 2 - Do1 ^ 2 = 1 := hrel.2.2.2.2
  have hD1_add : D1 = De1 + Do1 := egf_even_add_odd _
  have hD1_ode : 2 * PowerSeries.derivative D1 =
      PowerSeries.C (1 : ℚ) * D1 ^ 2 + PowerSeries.C (0 : ℚ) * D1 + PowerSeries.C (1 : ℚ) := by
    simp only [map_one, map_zero, one_mul, zero_mul, add_zero]
    rw [hD1_der, hD1_add]; linear_combination hD1_pyth
  let A1 : PowerSeries ℚ := PowerSeries.egf fun k ↦ ((andreIPermsN k).card : ℚ)
  have hA1_ode : 2 * PowerSeries.derivative A1 =
      PowerSeries.C (1 : ℚ) * A1 ^ 2 + PowerSeries.C (0 : ℚ) * A1 + PowerSeries.C (1 : ℚ) := by
    simp only [map_one, map_zero, one_mul, zero_mul, add_zero]
    dsimp only [A1]; rw [PowerSeries.derivative_egf, sq, PowerSeries.egf_mul]
    ext k; rw [PowerSeries.coeff_ofNat_mul, map_add, PowerSeries.coeff_egf, PowerSeries.coeff_egf,
      PowerSeries.coeff_one]
    rcases k with _ | m
    · simp [base_perms_eval.2.1, base_perms_eval.2.2.1]; norm_num
    · simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, Algebra.algebraMap_self_apply,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hrec := congrArg (Nat.cast (R := ℚ)) (card_andreIPermsN_succ (Nat.succ_pos m))
      push_cast at hrec
      linear_combination (1 / ((m + 1).factorial : ℚ)) * hrec
  have hD1_eq_A1 : D1 = A1 := eq_of_riccati_ode hD1_ode hA1_ode <| by
    simp [D1, A1, jacobiPermsN_zero_eq, base_perms_eval.2.1]
  have hcoeff := congrArg (PowerSeries.coeff n) hD1_eq_A1
  simp only [D1, A1, PowerSeries.coeff_egf, Algebra.algebraMap_self_apply] at hcoeff
  have hfac : (1 / (n.factorial : ℚ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  exact_mod_cast mul_left_cancel₀ hfac hcoeff

/-- Equinumerosity of Jacobi permutations and André I permutations on any finite set `S ⊆ ℕ`. -/
theorem card_jacobiPerms_eq_card_andreIPerms (S : Finset ℕ) :
    (jacobiPerms S).card = (andreIPerms S).card := by
  have hcard : S.card = (posRange S.card).card := (card_posRange S.card).symm
  rw [card_jacobiPerms_eq_of_card_eq hcard, ← jacobiPermsN_def,
    card_jacobiPermsN_eq_card_andreIPermsN, andreIPermsN_def,
    card_andreIPerms_eq_of_card_eq hcard.symm]

/-! ### 2. Closed Form for $D(t; z)$ -/

/-- Rescaled formal exponential series `Eρ = e^{ρ z}` in `PowerSeries TSer`. -/
noncomputable def Eρ : PowerSeries TSer := PowerSeries.rescale ρ (PowerSeries.exp TSer)
theorem Eρ_def : Eρ = PowerSeries.rescale ρ (PowerSeries.exp TSer) := by rfl

/-- Numerator `(ρ - 1) + (1 + ρ) e^{ρ z}` of the closed form of `D_series`. -/
noncomputable def N_D : PowerSeries TSer := PowerSeries.C (ρ - 1) + PowerSeries.C (1 + ρ) * Eρ
theorem N_D_def : N_D = PowerSeries.C (ρ - 1) + PowerSeries.C (1 + ρ) * Eρ := by rfl

/-- Denominator `(1 + ρ) + (ρ - 1) e^{ρ z}` of the closed form of `D_series`. -/
noncomputable def M_D : PowerSeries TSer := PowerSeries.C (1 + ρ) + PowerSeries.C (ρ - 1) * Eρ
theorem M_D_def : M_D = PowerSeries.C (1 + ρ) + PowerSeries.C (ρ - 1) * Eρ := by rfl

private lemma constantCoeff_Eρ : PowerSeries.constantCoeff Eρ = 1 := by
  rw [Eρ_def, PowerSeries.constantCoeff_rescale, PowerSeries.constantCoeff_exp]
private lemma Eρ_eq_egf_pow : Eρ = PowerSeries.egf (fun n ↦ ρ ^ n) := by
  ext n; rw [Eρ_def, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_egf,
    mul_comm]
private lemma derivative_Eρ : PowerSeries.derivative Eρ = PowerSeries.C ρ * Eρ := by
  rw [Eρ_eq_egf_pow, PowerSeries.derivative_egf]
  have hshift : (fun n ↦ ρ ^ (n + 1)) = ρ • (fun n ↦ ρ ^ n) := by ext n; simp [pow_succ']
  rw [hshift, PowerSeries.egf_smul, PowerSeries.smul_eq_C_mul]
private lemma isUnit_two_mul_ρ : IsUnit (2 * ρ) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [map_mul, map_ofNat, constantCoeff_ρ]; norm_num)
private lemma isUnit_four_mul_ρ : IsUnit (4 * ρ) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [map_mul, map_ofNat, constantCoeff_ρ]; norm_num)

/-- The denominator `M_D = (1 + ρ) + (ρ - 1) e^{ρ z}` is a unit in `PowerSeries TSer`. -/
theorem isUnit_M_D : IsUnit M_D := by
  rw [PowerSeries.isUnit_iff_constantCoeff, M_D_def, map_add, map_mul,
    PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C, constantCoeff_Eρ]
  rw [show (1 + ρ) + (ρ - 1) * 1 = 2 * ρ by ring]; exact isUnit_two_mul_ρ

private lemma derivative_N_D :
    PowerSeries.derivative N_D = PowerSeries.C (1 + ρ) * PowerSeries.C ρ * Eρ := by
  rw [N_D_def, map_add, derivative_C_eq_zero, zero_add, derivative_C_mul, derivative_Eρ, mul_assoc]
private lemma derivative_M_D :
    PowerSeries.derivative M_D = PowerSeries.C (ρ - 1) * PowerSeries.C ρ * Eρ := by
  rw [M_D_def, map_add, derivative_C_eq_zero, zero_add, derivative_C_mul, derivative_Eρ, mul_assoc]

/-- Closed-form exponential formula for `D_series` in `PowerSeries TSer`. -/
theorem eq_jacobi_D_closed : D_series = N_D * ↑isUnit_M_D.unit⁻¹ := by
  have hC2 : PowerSeries.C (2 * (1 - tVar)) = 2 * (1 - PowerSeries.C tVar) := by
    rw [map_mul, map_ofNat, map_sub, map_one]
  have hD_ode : 2 * PowerSeries.derivative D_series =
      PowerSeries.C tVar * D_series ^ 2 +
        PowerSeries.C (2 * (1 - tVar)) * D_series + PowerSeries.C tVar := by
    obtain ⟨hD', _, hpyth⟩ := lem_jacobi_D
    rw [hD', Q_series_def, D_series_eq_D_even_add_D_odd, hC2]
    linear_combination PowerSeries.C tVar * hpyth
  let invM : PowerSeries TSer := ↑isUnit_M_D.unit⁻¹
  have hinv_M : invM * M_D = 1 := isUnit_M_D.val_inv_mul
  let R_D : PowerSeries TSer := N_D * invM
  have hRM : R_D * M_D = N_D := by dsimp only [R_D]; rw [mul_assoc, hinv_M, mul_one]
  have hleib : PowerSeries.derivative N_D =
      R_D * PowerSeries.derivative M_D + M_D * PowerSeries.derivative R_D := by
    have h := congrArg PowerSeries.derivative hRM
    rw [derivative_mul_eq] at h; linear_combination -h
  have hCρ : PowerSeries.C ρ ^ 2 = 1 - 2 * PowerSeries.C tVar := by
    have hc := congrArg PowerSeries.C ρ_sq
    rwa [map_pow, map_sub, map_one, map_mul, map_ofNat] at hc
  have hR_ode_mul : M_D ^ 2 * (2 * PowerSeries.derivative R_D) =
      M_D ^ 2 * (PowerSeries.C tVar * R_D ^ 2 +
        PowerSeries.C (2 * (1 - tVar)) * R_D + PowerSeries.C tVar) := by
    have h1 : M_D ^ 2 * (2 * PowerSeries.derivative R_D) =
        2 * (PowerSeries.derivative N_D * M_D - N_D * PowerSeries.derivative M_D) := by
      have hRM' : M_D * R_D = N_D := by rw [mul_comm, hRM]
      calc M_D ^ 2 * (2 * PowerSeries.derivative R_D)
          = 2 * M_D * (M_D * PowerSeries.derivative R_D) := by ring
        _ = 2 * M_D * (PowerSeries.derivative N_D - R_D * PowerSeries.derivative M_D) := by
              rw [hleib]; ring
        _ = 2 * (PowerSeries.derivative N_D * M_D -
              (M_D * R_D) * PowerSeries.derivative M_D) := by ring
        _ = 2 * (PowerSeries.derivative N_D * M_D - N_D * PowerSeries.derivative M_D) := by
              rw [hRM']
    have h2 : M_D ^ 2 * (PowerSeries.C tVar * R_D ^ 2 +
          PowerSeries.C (2 * (1 - tVar)) * R_D + PowerSeries.C tVar) =
        PowerSeries.C tVar * N_D ^ 2 +
          PowerSeries.C (2 * (1 - tVar)) * N_D * M_D + PowerSeries.C tVar * M_D ^ 2 := by
      have hRM2 : M_D ^ 2 * R_D ^ 2 = N_D ^ 2 := by
        calc M_D ^ 2 * R_D ^ 2 = (R_D * M_D) ^ 2 := by ring
          _ = N_D ^ 2 := by rw [hRM]
      linear_combination PowerSeries.C tVar * hRM2 + PowerSeries.C (2 * (1 - tVar)) * M_D * hRM
    rw [h1, h2, derivative_N_D, derivative_M_D, N_D_def, M_D_def, hC2]
    simp only [map_add, map_sub, map_one]; ring_nf; rw [hCρ]; ring
  have hR_ode : 2 * PowerSeries.derivative R_D =
      PowerSeries.C tVar * R_D ^ 2 +
        PowerSeries.C (2 * (1 - tVar)) * R_D + PowerSeries.C tVar := by
    have hinv2 : invM ^ 2 * M_D ^ 2 = 1 := by
      calc invM ^ 2 * M_D ^ 2 = (invM * M_D) ^ 2 := by ring
        _ = 1 := by rw [hinv_M, one_pow]
    calc 2 * PowerSeries.derivative R_D
        = invM ^ 2 * (M_D ^ 2 * (2 * PowerSeries.derivative R_D)) := by
            rw [← mul_assoc, hinv2, one_mul]
      _ = invM ^ 2 * (M_D ^ 2 * (PowerSeries.C tVar * R_D ^ 2 +
            PowerSeries.C (2 * (1 - tVar)) * R_D + PowerSeries.C tVar)) := by rw [hR_ode_mul]
      _ = PowerSeries.C tVar * R_D ^ 2 +
            PowerSeries.C (2 * (1 - tVar)) * R_D + PowerSeries.C tVar := by
            rw [← mul_assoc, hinv2, one_mul]
  refine eq_of_riccati_ode hD_ode hR_ode ?_
  have hcRM := congrArg PowerSeries.constantCoeff hRM
  rw [map_mul, N_D_def, M_D_def] at hcRM
  simp only [map_add, map_mul, PowerSeries.constantCoeff_C, constantCoeff_Eρ, mul_one] at hcRM
  rw [show (ρ - 1) + (1 + ρ) = 2 * ρ by ring, show (1 + ρ) + (ρ - 1) = 2 * ρ by ring] at hcRM
  have hcR : PowerSeries.constantCoeff R_D = 1 :=
    isUnit_two_mul_ρ.mul_left_inj.mp (by linear_combination hcRM)
  rw [constantCoeff_D_series, hcR]

/-- Denominator-cleared closed-form identity `D_series * M_D = N_D`. -/
theorem eq_jacobi_D_closed_mul : D_series * M_D = N_D := by
  rw [eq_jacobi_D_closed, mul_assoc, isUnit_M_D.val_inv_mul, mul_one]

private lemma D_series_sq_sub_one : D_series ^ 2 - 1 = 2 * D_series * D_odd := by
  rw [D_series_eq_D_even_add_D_odd]; linear_combination lem_jacobi_D.2.2

private lemma D_odd_mul_two_ρ_Eρ :
    D_odd * (PowerSeries.C (2 * ρ) * Eρ) = (Eρ ^ 2 - 1) * Q_series := by
  have hrel1 : 2 * PowerSeries.derivative D_series * D_odd = (D_series ^ 2 - 1) * Q_series := by
    rw [lem_jacobi_D.1, D_series_sq_sub_one]; ring
  have hDM := eq_jacobi_D_closed_mul
  have hsq_M : (D_series ^ 2 - 1) * M_D ^ 2 = PowerSeries.C (4 * ρ) * (Eρ ^ 2 - 1) := by
    have hDM2 : D_series ^ 2 * M_D ^ 2 = N_D ^ 2 := by
      calc D_series ^ 2 * M_D ^ 2 = (D_series * M_D) ^ 2 := by ring
        _ = N_D ^ 2 := by rw [hDM]
    have hsub : (D_series ^ 2 - 1) * M_D ^ 2 = N_D ^ 2 - M_D ^ 2 := by linear_combination hDM2
    rw [hsub, N_D_def, M_D_def]
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat]; ring
  have hder_M : PowerSeries.derivative D_series * M_D ^ 2 =
      PowerSeries.C (4 * ρ) * (PowerSeries.C ρ * Eρ) := by
    have hleib := congrArg PowerSeries.derivative hDM
    rw [derivative_mul_eq] at hleib
    have h1 : PowerSeries.derivative D_series * M_D ^ 2 =
        PowerSeries.derivative N_D * M_D - N_D * PowerSeries.derivative M_D := by
      linear_combination M_D * hleib - PowerSeries.derivative M_D * hDM
    rw [h1, derivative_N_D, derivative_M_D, N_D_def, M_D_def]
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat]; ring
  have hmul : PowerSeries.C (4 * ρ) * (D_odd * (PowerSeries.C (2 * ρ) * Eρ)) =
      PowerSeries.C (4 * ρ) * ((Eρ ^ 2 - 1) * Q_series) := by
    have h2 : PowerSeries.C (2 * ρ) = 2 * PowerSeries.C ρ := by rw [map_mul, map_ofNat]
    calc PowerSeries.C (4 * ρ) * (D_odd * (PowerSeries.C (2 * ρ) * Eρ))
        = 2 * (PowerSeries.C (4 * ρ) * (PowerSeries.C ρ * Eρ)) * D_odd := by rw [h2]; ring
      _ = (2 * PowerSeries.derivative D_series * D_odd) * M_D ^ 2 := by rw [← hder_M]; ring
      _ = ((D_series ^ 2 - 1) * M_D ^ 2) * Q_series := by rw [hrel1]; ring
      _ = PowerSeries.C (4 * ρ) * ((Eρ ^ 2 - 1) * Q_series) := by rw [hsq_M]; ring
  have hu : IsUnit (PowerSeries.C (4 * ρ) : PowerSeries TSer) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using isUnit_four_mul_ρ)
  exact hu.mul_right_inj.mp hmul

end UnivariateD

/-! ### 3. Trivariate Generating Series $F(t; x, y)$, $H(t; x, y)$, and Closed Form -/

section TrivariateF

/-- Multivariate formal power series ring `TSer⟦x, y⟧` with variable `0` = `x` and `1` = `y`. -/
abbrev MvXY : Type := MvPowerSeries (Fin 2) TSer

/-- Indeterminate `x` (`MvPowerSeries.X 0`) in `MvXY`. -/
noncomputable def xVar : MvXY := MvPowerSeries.X 0
theorem xVar_def : xVar = MvPowerSeries.X 0 := by rfl

/-- Indeterminate `y` (`MvPowerSeries.X 1`) in `MvXY`. -/
noncomputable def yVar : MvXY := MvPowerSeries.X 1
theorem yVar_def : yVar = MvPowerSeries.X 1 := by rfl

private lemma coeff_rat_smul_mvxy (q : ℚ) (g : MvXY) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (q • g) = q • MvPowerSeries.coeff d g := by
  simp [MvPowerSeries.coeff_apply]
private lemma finTwo_finsupp_eq (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by ext i; fin_cases i <;> simp
private lemma finTwo_degree (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  conv_lhs => rw [finTwo_finsupp_eq d]
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]

/-- Trivariate exponential generating series
`F(t; x, y) = ∑_{n ≥ 1} ∑_{k = 1}^n J_{n, k}(t) x^{k-1}/(k-1)! · y^{n-k}/(n-k)!` in `MvXY`. -/
noncomputable def F_series : MvXY :=
  fun d ↦ (((d 0).factorial * (d 1).factorial : ℚ)⁻¹ : ℚ) •
    (jacobiLastAscPoly (d 0 + d 1 + 1) (d 0 + 1) : TSer)
theorem F_series_def :
    F_series = fun d ↦ (((d 0).factorial * (d 1).factorial : ℚ)⁻¹ : ℚ) •
      (jacobiLastAscPoly (d 0 + d 1 + 1) (d 0 + 1) : TSer) := by rfl

/-- Multi-index coefficient formula for `F_series`. -/
@[simp] theorem coeff_F_series (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d F_series =
      (((d 0).factorial * (d 1).factorial : ℚ)⁻¹ : ℚ) •
        (jacobiLastAscPoly (d 0 + d 1 + 1) (d 0 + 1) : TSer) := by rfl

/-- Finite double-sum characterization of `F_series` up to degree `N - 1`. -/
theorem coeff_F_series_eq_sum_Icc {N : ℕ} {d : Fin 2 →₀ ℕ} (hd : d 0 + d 1 + 1 ≤ N) :
    MvPowerSeries.coeff d F_series =
      MvPowerSeries.coeff d (∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 n,
        (((k - 1).factorial * (n - k).factorial : ℚ)⁻¹ : ℚ) •
          (MvPowerSeries.C (jacobiLastAscPoly n k : TSer) *
            xVar ^ (k - 1) * yVar ^ (n - k))) := by
  rw [map_sum]; simp_rw [map_sum]
  have hterm : ∀ n k : ℕ, MvPowerSeries.coeff d
      ((((k - 1).factorial * (n - k).factorial : ℚ)⁻¹ : ℚ) •
        (MvPowerSeries.C (jacobiLastAscPoly n k : TSer) * xVar ^ (k - 1) * yVar ^ (n - k))) =
      if k - 1 = d 0 ∧ n - k = d 1 then
        (((k - 1).factorial * (n - k).factorial : ℚ)⁻¹ : ℚ) • (jacobiLastAscPoly n k : TSer)
      else 0 := by
    intro n k
    rw [coeff_rat_smul_mvxy, xVar_def, yVar_def, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
      ← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.monomial_mul_monomial, zero_add, mul_one, mul_one,
      MvPowerSeries.coeff_monomial]
    have heq : (d = Finsupp.single 0 (k - 1) + Finsupp.single 1 (n - k)) ↔
        k - 1 = d 0 ∧ n - k = d 1 := by
      refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by rw [h0, h1, ← finTwo_finsupp_eq d]⟩
      have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
      simp at h0 h1; exact ⟨h0.symm, h1.symm⟩
    simp only [heq]; split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single (d 0 + d 1 + 1)]
  · rw [Finset.sum_eq_single (d 0 + 1)]
    · simp [coeff_F_series]
    · intro k hk _; have hk1 := (Finset.mem_Icc.mp hk).1
      rw [ite_eq_right_iff]; rintro ⟨h0, _⟩; omega
    · intro hmem; exfalso; exact hmem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · intro n _ _; refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_range := Finset.mem_Icc.mp hk
    rw [ite_eq_right_iff]; rintro ⟨h0, h1⟩; omega
  · intro hmem; exfalso; exact hmem (Finset.mem_Icc.mpr ⟨by omega, hd⟩)

/-- Substitution `D(t; y)` of `D_series` at `yVar` in `MvXY`. -/
noncomputable def D_y : MvXY := D_series.subst yVar
theorem D_y_def : D_y = D_series.subst yVar := by rfl
/-- Substitution `D_o(t; y)` of `D_odd` at `yVar` in `MvXY`. -/
noncomputable def D_o_y : MvXY := D_odd.subst yVar
theorem D_o_y_def : D_o_y = D_odd.subst yVar := by rfl
/-- Substitution `Q(t; y)` of `Q_series` at `yVar` in `MvXY`. -/
noncomputable def Q_y : MvXY := Q_series.subst yVar
theorem Q_y_def : Q_y = Q_series.subst yVar := by rfl
/-- Substitution `D(t; x + y)` of `D_series` at `xVar + yVar` in `MvXY`. -/
noncomputable def D_xy : MvXY := D_series.subst (xVar + yVar)
theorem D_xy_def : D_xy = D_series.subst (xVar + yVar) := by rfl
/-- Substitution `D_o(t; x + y)` of `D_odd` at `xVar + yVar` in `MvXY`. -/
noncomputable def D_o_xy : MvXY := D_odd.subst (xVar + yVar)
theorem D_o_xy_def : D_o_xy = D_odd.subst (xVar + yVar) := by rfl
/-- Substitution `Q(t; x + y)` of `Q_series` at `xVar + yVar` in `MvXY`. -/
noncomputable def Q_xy : MvXY := Q_series.subst (xVar + yVar)
theorem Q_xy_def : Q_xy = Q_series.subst (xVar + yVar) := by rfl
/-- Substitution `D'(t; x + y)` of `d⁄dX D_series` at `xVar + yVar` in `MvXY`. -/
noncomputable def D'_xy : MvXY := (PowerSeries.derivative D_series).subst (xVar + yVar)
theorem D'_xy_def : D'_xy = (PowerSeries.derivative D_series).subst (xVar + yVar) := by rfl
/-- Boundary evaluation `F(t; 0, y)` in `MvXY`. -/
noncomputable def F_at_zero_y : MvXY := F_series.subst ![0, yVar]
theorem F_at_zero_y_def : F_at_zero_y = F_series.subst ![0, yVar] := by rfl
/-- Sign-reversed evaluation `F(t; -x, -y)` in `MvXY`. -/
noncomputable def F_neg_xy : MvXY := F_series.subst ![-xVar, -yVar]
theorem F_neg_xy_def : F_neg_xy = F_series.subst ![-xVar, -yVar] := by rfl
/-- Odd-degree series `H(t; x, y) = (F(t; x, y) - F(t; -x, -y)) / 2` in `MvXY`. -/
noncomputable def H_series : MvXY := (⅟(2 : ℚ) : ℚ) • (F_series - F_neg_xy)
theorem H_series_def : H_series = (⅟(2 : ℚ) : ℚ) • (F_series - F_neg_xy) := by rfl

private lemma hasSubst_xVar : PowerSeries.HasSubst xVar := by
  rw [xVar_def]; exact PowerSeries.HasSubst.X 0
private lemma hasSubst_yVar : PowerSeries.HasSubst yVar := by
  rw [yVar_def]; exact PowerSeries.HasSubst.X 1
private lemma hasSubst_xy : PowerSeries.HasSubst (xVar + yVar) := hasSubst_xVar.add hasSubst_yVar
private lemma constantCoeff_xVar : MvPowerSeries.constantCoeff xVar = 0 := by
  rw [xVar_def, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_zero_X]
private lemma constantCoeff_yVar : MvPowerSeries.constantCoeff yVar = 0 := by
  rw [yVar_def, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_zero_X]
private lemma constantCoeff_xy : MvPowerSeries.constantCoeff (xVar + yVar) = 0 := by
  rw [map_add, constantCoeff_xVar, constantCoeff_yVar, add_zero]

/-- `Q_y = Q(t; y)` is a unit in `MvXY`. -/
theorem isUnit_Q_y : IsUnit Q_y := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, Q_y_def,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero constantCoeff_yVar,
    constantCoeff_Q_series, map_one]; exact isUnit_one
/-- `Q_xy = Q(t; x + y)` is a unit in `MvXY`. -/
theorem isUnit_Q_xy : IsUnit Q_xy := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, Q_xy_def,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero constantCoeff_xy,
    constantCoeff_Q_series, map_one]; exact isUnit_one

private lemma finTwo_prod_pow (a : Fin 2 → TSer) (d : Fin 2 →₀ ℕ) :
    (d.prod fun s m ↦ a s ^ m) = a 0 ^ d 0 * a 1 ^ d 1 := by
  rw [Finsupp.prod_fintype d (g := fun s m ↦ a s ^ m) (fun s ↦ pow_zero (a s)),
    Fin.prod_univ_two]
private lemma subst_zero_yVar_eq_rescale (g : MvXY) :
    g.subst ![0, yVar] = MvPowerSeries.rescale ![(0 : TSer), 1] g := by
  rw [MvPowerSeries.rescale_eq_subst]; congr 1; funext i; fin_cases i <;> simp [yVar_def]
private lemma coeff_subst_zero_yVar (g : MvXY) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (g.subst ![0, yVar]) =
      if d 0 = 0 then MvPowerSeries.coeff d g else 0 := by
  rw [subst_zero_yVar_eq_rescale, MvPowerSeries.coeff_rescale, finTwo_prod_pow]
  by_cases hd0 : d 0 = 0 <;> simp [hd0, zero_pow]
private lemma coeff_subst_yVar (f : PowerSeries TSer) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (f.subst yVar) =
      if d 0 = 0 then PowerSeries.coeff (d 1) f else 0 := by
  rw [yVar_def, PowerSeries.coeff_subst_single]
  have heq : (d = Finsupp.single 1 (d 1)) ↔ d 0 = 0 :=
    ⟨fun h ↦ by simpa using congrArg (· 0) h, fun h0 ↦ by ext i; fin_cases i <;> simp [h0]⟩
  simp only [heq]

/-- Boundary identity `F(t; 0, y) = D(t; y)` in `MvXY`. -/
theorem eq_jacobi_F_boundary : F_series.subst ![0, yVar] = D_y := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_subst_zero_yVar, D_y_def, coeff_subst_yVar]
  by_cases hd0 : d 0 = 0
  · simp only [hd0, ↓reduceIte, coeff_F_series, Nat.factorial_zero, Nat.cast_one, one_mul,
      zero_add, jacobiLastAscPoly_succ_one, D_series_def, PowerSeries.coeff_egf, D_coeff_apply]
    rw [Algebra.smul_def, one_div]
  · simp [hd0]

private lemma subst_neg_xy_eq_rescale (g : MvXY) :
    g.subst ![-xVar, -yVar] = MvPowerSeries.rescale (fun _ ↦ (-1 : TSer)) g := by
  rw [MvPowerSeries.rescale_eq_subst]; congr 1; funext i; fin_cases i <;> simp [xVar_def, yVar_def]
private lemma coeff_subst_neg_xy (g : MvXY) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (g.subst ![-xVar, -yVar]) =
      (-1 : TSer) ^ (d 0 + d 1) * MvPowerSeries.coeff d g := by
  rw [subst_neg_xy_eq_rescale, MvPowerSeries.coeff_rescale, finTwo_prod_pow, pow_add]

/-- Odd-degree coefficient expansion of `H_series`. -/
theorem coeff_H_series (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d H_series =
      if Odd (d 0 + d 1) then
        (((d 0).factorial * (d 1).factorial : ℚ)⁻¹ : ℚ) •
          (jacobiLastAscPoly (d 0 + d 1 + 1) (d 0 + 1) : TSer)
      else 0 := by
  rw [H_series_def, coeff_rat_smul_mvxy, map_sub, F_neg_xy_def, coeff_subst_neg_xy]
  by_cases ho : Odd (d 0 + d 1)
  · simp only [ho, ↓reduceIte, ho.neg_one_pow, neg_one_mul, sub_neg_eq_add, ← two_mul]
    rw [← coeff_F_series, Algebra.smul_def]
    have h2 : algebraMap ℚ TSer (⅟(2 : ℚ)) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ TSer) 2, ← map_mul, invOf_mul_self, map_one]
    rw [← mul_assoc, h2, one_mul]
  · have he : Even (d 0 + d 1) := Nat.not_odd_iff_even.mp ho; simp [ho, he]

private lemma H_series_subst_zero_y : H_series.subst ![0, yVar] = D_o_y := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_subst_zero_yVar, D_o_y_def, coeff_subst_yVar]
  by_cases hd0 : d 0 = 0
  · simp only [hd0, ↓reduceIte, coeff_H_series, zero_add, Nat.factorial_zero, Nat.cast_one,
      one_mul, jacobiLastAscPoly_succ_one, D_odd_def, PowerSeries.coeff_egf, D_coeff_apply]
    split_ifs with ho
    · rw [Algebra.smul_def, one_div]
    · simp
  · simp [hd0]

private lemma coeff_xy_pow (d : Fin 2 →₀ ℕ) (m : ℕ) :
    MvPowerSeries.coeff d ((xVar + yVar) ^ m) =
      if m = d 0 + d 1 then ((d 0 + d 1).choose (d 0) : TSer) else 0 := by
  rw [add_pow, map_sum]
  have hterm : ∀ i : ℕ,
      MvPowerSeries.coeff d (xVar ^ i * yVar ^ (m - i) * (m.choose i : MvXY)) =
        if i = d 0 ∧ m - i = d 1 then (m.choose i : TSer) else 0 := by
    intro i
    rw [xVar_def, yVar_def, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
      MvPowerSeries.monomial_mul_monomial, mul_one, ← map_natCast MvPowerSeries.C,
      ← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.monomial_mul_monomial,
      add_zero, one_mul, MvPowerSeries.coeff_monomial]
    have heq : (d = Finsupp.single 0 i + Finsupp.single 1 (m - i)) ↔
        i = d 0 ∧ m - i = d 1 := by
      refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by rw [h1, h0, ← finTwo_finsupp_eq d]⟩
      have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
      simp at h0 h1; exact ⟨h0.symm, h1.symm⟩
    simp only [heq]
  simp_rw [hterm]
  by_cases hm : m = d 0 + d 1
  · subst hm; simp only [↓reduceIte]; rw [Finset.sum_eq_single (d 0)]
    · simp
    · intro i _ hine; rw [ite_eq_right_iff]; rintro ⟨rfl, _⟩; exact absurd rfl hine
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
  · simp only [hm, ↓reduceIte]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hlt := Finset.mem_range.mp hi
    rw [ite_eq_right_iff]; rintro ⟨rfl, h1⟩; omega

private lemma coeff_subst_xy (g : PowerSeries TSer) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (g.subst (xVar + yVar)) =
      ((d 0 + d 1).choose (d 0) : TSer) * PowerSeries.coeff (d 0 + d 1) g := by
  rw [PowerSeries.coeff_subst_eq_sum_range_degree constantCoeff_xy, finTwo_degree]
  simp_rw [coeff_xy_pow, smul_eq_mul]
  rw [Finset.sum_eq_single (d 0 + d 1)]
  · simp [mul_comm]
  · intro m _ hmne; simp [hmne]
  · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.lt_succ_self _))

private lemma coeff_egf_subst_xy (a : ℕ → TSer) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d ((PowerSeries.egf a).subst (xVar + yVar)) =
      (((d 0).factorial * (d 1).factorial : ℚ)⁻¹ : ℚ) • a (d 0 + d 1) := by
  rw [coeff_subst_xy, PowerSeries.coeff_egf, Algebra.smul_def, ← mul_assoc]; congr 1
  have hchoose : ((d 0 + d 1).choose (d 0) * (d 0).factorial * (d 1).factorial : ℕ) =
      (d 0 + d 1).factorial := by
    simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (d 0) (d 1))
  have hrat : (((d 0 + d 1).choose (d 0) : ℚ) * (1 / ((d 0 + d 1).factorial : ℚ))) =
      (((d 0).factorial * (d 1).factorial : ℚ)⁻¹) := by
    have h0 : ((d 0).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 : ((d 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h01 : ((d 0 + d 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp; exact_mod_cast hchoose
  rw [← map_natCast (algebraMap ℚ TSer), ← map_mul, hrat]

/-- Binomial coefficient expansion of `D_xy = D(t; x + y)`. -/
theorem coeff_D_xy (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d D_xy =
      (((d 0).factorial * (d 1).factorial : ℚ)⁻¹ : ℚ) • D_coeff (d 0 + d 1) := by
  rw [D_xy_def, D_series_def, coeff_egf_subst_xy]

/-- Partial differential equation `∂F/∂x = t D(t; x + y) H(t; x, y)` in `MvXY`. -/
theorem eq_jacobi_F_differential :
    MvPowerSeries.pderiv 0 F_series = MvPowerSeries.C tVar * D_xy * H_series := by
  refine MvPowerSeries.ext fun d ↦ ?_
  let p := d 0; let q := d 1
  have hd0 : (d + Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 = p + 1 := by simp [p]
  have hd1 : (d + Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = q := by simp [q]
  have hLHS : MvPowerSeries.coeff d (MvPowerSeries.pderiv 0 F_series) =
      ((p.factorial * q.factorial : ℚ)⁻¹ : ℚ) •
        (jacobiLastAscPoly (p + q + 2) (p + 2) : TSer) := by
    rw [MvPowerSeries.coeff_pderiv, coeff_F_series, hd0, hd1,
      show p + 1 + q + 1 = p + q + 2 by omega, Algebra.smul_def, Algebra.smul_def]
    have hp1 : ((d 0 : TSer) + 1) = algebraMap ℚ TSer ((p : ℚ) + 1) := by simp [p]
    rw [hp1, mul_comm (_ * _) (algebraMap ℚ TSer _), ← mul_assoc, ← map_mul]; congr 1
    have hp_ne : ((p : ℚ) + 1) ≠ 0 := by positivity
    have hpf : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hqf : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; field_simp
  have hRHS_conv : MvPowerSeries.coeff d (H_series * D_xy) =
      ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
        if Odd (i + j) then
          ((p.factorial * q.factorial : ℚ)⁻¹ : ℚ) •
            (((p.choose i * q.choose j : ℚ) •
              (jacobiLastAscPoly (i + j + 1) (i + 1) * jacobiAscPoly (p + q - i - j)) :
                Polynomial ℚ) : TSer)
        else 0 := by
    rw [MvPowerSeries.coeff_mul]
    have hbij : ∑ uv ∈ Finset.antidiagonal d,
          MvPowerSeries.coeff uv.1 H_series * MvPowerSeries.coeff uv.2 D_xy =
        ∑ ij ∈ Finset.range (p + 1) ×ˢ Finset.range (q + 1),
          MvPowerSeries.coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2) H_series *
            MvPowerSeries.coeff
              (Finsupp.single 0 (p - ij.1) + Finsupp.single 1 (q - ij.2)) D_xy := by
      refine Finset.sum_bij (fun uv _ ↦ (uv.1 0, uv.1 1)) ?_ ?_ ?_ ?_
      · intro uv huv
        have heq := Finset.mem_antidiagonal.mp huv
        have h0 := congrArg (· 0) heq; have h1 := congrArg (· 1) heq
        simp only [Finsupp.add_apply] at h0 h1
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩
      · intro uv₁ huv₁ uv₂ huv₂ heq
        have ha₁ := Finset.mem_antidiagonal.mp huv₁
        have ha₂ := Finset.mem_antidiagonal.mp huv₂
        obtain ⟨h0, h1⟩ := Prod.mk.inj heq
        have hu : uv₁.1 = uv₂.1 := by
          rw [finTwo_finsupp_eq uv₁.1, finTwo_finsupp_eq uv₂.1, h0, h1]
        exact Prod.ext hu (add_left_cancel (hu ▸ ha₁.trans ha₂.symm))
      · intro ij hij
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
        have hip : ij.1 ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hjq : ij.2 ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        let u : Fin 2 →₀ ℕ := Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2
        let v : Fin 2 →₀ ℕ := Finsupp.single 0 (p - ij.1) + Finsupp.single 1 (q - ij.2)
        refine ⟨(u, v), Finset.mem_antidiagonal.mpr ?_, by simp [u]⟩
        ext s; fin_cases s <;> simp [u, v, p, q, hip, hjq]
      · intro uv huv
        have heq := Finset.mem_antidiagonal.mp huv
        have h0 : uv.2 0 = p - uv.1 0 := by
          have := congrArg (· 0) heq; simp only [Finsupp.add_apply] at this; omega
        have h1 : uv.2 1 = q - uv.1 1 := by
          have := congrArg (· 1) heq; simp only [Finsupp.add_apply] at this; omega
        rw [← finTwo_finsupp_eq uv.1, ← h0, ← h1, ← finTwo_finsupp_eq uv.2]
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hip : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    let u : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
    let v : Fin 2 →₀ ℕ := Finsupp.single 0 (p - i) + Finsupp.single 1 (q - j)
    change MvPowerSeries.coeff u H_series * MvPowerSeries.coeff v D_xy = _
    rw [coeff_H_series, coeff_D_xy, show u 0 = i by simp [u], show u 1 = j by simp [u],
      show v 0 = p - i by simp [v], show v 1 = q - j by simp [v]]
    by_cases ho : Odd (i + j)
    · simp only [ho, ↓reduceIte, D_coeff_apply, show p - i + (q - j) = p + q - i - j by omega,
        Polynomial.coe_smul, Polynomial.coe_mul]
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
      have hp_cast : (p.choose i : ℚ) * i.factorial * (p - i).factorial = p.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hip
      have hq_cast : (q.choose j : ℚ) * j.factorial * (q - j).factorial = q.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjq
      have hrat : (i.factorial * j.factorial : ℚ)⁻¹ *
            ((p - i).factorial * (q - j).factorial : ℚ)⁻¹ =
          (p.factorial * q.factorial : ℚ)⁻¹ * (p.choose i * q.choose j : ℚ) := by
        have hpf : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hqf : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hif : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hpif : ((p - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hqjf : ((q - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp; rw [← hp_cast, ← hq_cast]; ring
      have hmap := congrArg (algebraMap ℚ TSer) hrat
      rw [map_mul, map_mul] at hmap
      linear_combination (jacobiLastAscPoly (i + j + 1) (i + 1) : TSer) *
        (jacobiAscPoly (p + q - i - j) : TSer) * hmap
    · simp [ho]
  rw [hLHS, mul_assoc, mul_comm D_xy H_series, MvPowerSeries.coeff_C_mul, hRHS_conv]
  let ι : Polynomial ℚ →+* TSer := Polynomial.coeToPowerSeries.ringHom
  have hrec := congrArg ι
    (eq_jacobi_J_recurrence (n := p + q + 2) (k := p + 2) (by omega) (by omega))
  simp only [show p + 2 - 1 = p + 1 by omega, show p + q + 2 + 1 - (p + 2) = q + 1 by omega,
    show p + 2 - 2 = p by omega, show p + q + 2 - (p + 2) = q by omega, map_mul, map_sum] at hrec
  have hιX : ι (Polynomial.X : Polynomial ℚ) = tVar := by simp [ι, Polynomial.coe_X, tVar_def]
  have hLHS_ι : (jacobiLastAscPoly (p + q + 2) (p + 2) : TSer) =
      ι (jacobiLastAscPoly (p + q + 2) (p + 2)) := rfl
  rw [hLHS_ι, hrec, hιX, Algebra.smul_def, mul_left_comm _ tVar]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with ho
  · rw [show p + q + 2 - i - j - 2 = p + q - i - j by omega]
    simp [ι, Algebra.smul_def, PowerSeries.algebraMap_eq, mul_assoc]
  · simp [ι]

private lemma pderiv_zero_subst_xy (g : PowerSeries TSer) :
    MvPowerSeries.pderiv 0 (g.subst (xVar + yVar)) =
      (PowerSeries.derivative g).subst (xVar + yVar) := by
  rw [PowerSeries.pderiv_subst hasSubst_xy g 0, map_add, xVar_def, yVar_def,
    MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne (by decide), add_zero, mul_one]
private lemma pderiv_zero_subst_yVar (g : PowerSeries TSer) :
    MvPowerSeries.pderiv 0 (g.subst yVar) = 0 := by
  rw [PowerSeries.pderiv_subst hasSubst_yVar g 0, yVar_def,
    MvPowerSeries.pderiv_X_of_ne (by decide), mul_zero]
private lemma pderiv_zero_C_tser (r : TSer) :
    MvPowerSeries.pderiv 0 (MvPowerSeries.C r : MvXY) = 0 := by
  refine MvPowerSeries.ext fun d ↦ ?_; simp
private lemma pderiv_mul_mvxy (f g : MvXY) :
    MvPowerSeries.pderiv 0 (f * g) =
      f * MvPowerSeries.pderiv 0 g + g * MvPowerSeries.pderiv 0 f := by
  simpa only [smul_eq_mul] using (MvPowerSeries.pderiv 0).leibniz f g
private lemma pderiv_zero_C_mul_mvxy (r : TSer) (f : MvXY) :
    MvPowerSeries.pderiv 0 (MvPowerSeries.C r * f) =
      MvPowerSeries.C r * MvPowerSeries.pderiv 0 f := by
  rw [pderiv_mul_mvxy, pderiv_zero_C_tser, mul_zero, add_zero]
private lemma pderiv_zero_subst_neg_xy (f : MvXY) :
    MvPowerSeries.pderiv 0 (f.subst ![-xVar, -yVar]) =
      -(MvPowerSeries.pderiv 0 f).subst ![-xVar, -yVar] := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [MvPowerSeries.coeff_pderiv, coeff_subst_neg_xy, map_neg, coeff_subst_neg_xy,
    MvPowerSeries.coeff_pderiv]
  have hs0 : (d + Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 = d 0 + 1 := by simp
  have hs1 : (d + Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = d 1 := by simp
  rw [hs0, hs1, show d 0 + 1 + d 1 = (d 0 + d 1) + 1 by omega, pow_succ]; ring
private lemma subst_neg_xy_subst_xy (g : PowerSeries TSer) :
    (g.subst (xVar + yVar)).subst ![-xVar, -yVar] =
      (PowerSeries.rescale (-1 : TSer) g).subst (xVar + yVar) := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_subst_neg_xy, coeff_subst_xy, coeff_subst_xy, PowerSeries.coeff_rescale]; ring
private lemma subst_neg_xy_H_series : H_series.subst ![-xVar, -yVar] = -H_series := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_subst_neg_xy, map_neg, coeff_H_series]
  by_cases ho : Odd (d 0 + d 1) <;> simp [ho, Odd.neg_one_pow]

/-- Partial differential equation `∂H/∂x = t D_o(t; x + y) H(t; x, y)` in `MvXY`. -/
theorem pderiv_zero_H_series :
    MvPowerSeries.pderiv 0 H_series = MvPowerSeries.C tVar * D_o_xy * H_series := by
  let σ : MvXY →+* MvXY := MvPowerSeries.rescale (fun _ ↦ (-1 : TSer))
  have hσ : ∀ g : MvXY, g.subst ![-xVar, -yVar] = σ g := subst_neg_xy_eq_rescale
  have hF' := eq_jacobi_F_differential
  have hFneg' : MvPowerSeries.pderiv 0 F_neg_xy =
      MvPowerSeries.C tVar * (D_even.subst (xVar + yVar) - D_o_xy) * H_series := by
    rw [F_neg_xy_def, pderiv_zero_subst_neg_xy, hF']
    have hD_neg : D_xy.subst ![-xVar, -yVar] = D_even.subst (xVar + yVar) - D_o_xy := by
      rw [D_xy_def, subst_neg_xy_subst_xy, D_series_eq_D_even_add_D_odd, map_add,
        rescale_neg_one_D_even, rescale_neg_one_D_odd, ← sub_eq_add_neg,
        PowerSeries.subst_sub hasSubst_xy, D_o_xy_def]
    have hC_neg : (MvPowerSeries.C tVar : MvXY).subst ![-xVar, -yVar] = MvPowerSeries.C tVar := by
      rw [hσ]; refine MvPowerSeries.ext fun d ↦ ?_
      rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C]
      split_ifs with hd
      · subst hd; simp
      · simp
    rw [hσ (MvPowerSeries.C tVar * D_xy * H_series), map_mul, map_mul, ← hσ, ← hσ, ← hσ,
      hC_neg, hD_neg, subst_neg_xy_H_series]; ring
  have hD_split : D_xy = D_even.subst (xVar + yVar) + D_o_xy := by
    rw [D_xy_def, D_series_eq_D_even_add_D_odd, PowerSeries.subst_add hasSubst_xy, D_o_xy_def]
  have hH2 : MvPowerSeries.pderiv 0 (F_series - F_neg_xy) =
      2 * (MvPowerSeries.C tVar * D_o_xy * H_series) := by
    rw [map_sub, hF', hFneg', hD_split]; ring
  have hsmul : H_series = MvPowerSeries.C (algebraMap ℚ TSer (⅟(2 : ℚ))) *
      (F_series - F_neg_xy) := by
    refine MvPowerSeries.ext fun d ↦ ?_
    rw [H_series_def, coeff_rat_smul_mvxy, MvPowerSeries.coeff_C_mul, Algebra.smul_def]
  nth_rw 1 [hsmul]
  rw [pderiv_zero_C_mul_mvxy, hH2, ← mul_assoc]
  have h2 : MvPowerSeries.C (algebraMap ℚ TSer (⅟(2 : ℚ))) * (2 : MvXY) = 1 := by
    rw [← map_ofNat MvPowerSeries.C 2, ← map_mul, ← map_ofNat (algebraMap ℚ TSer) 2,
      ← map_mul, invOf_mul_self, map_one, map_one]
  rw [h2, one_mul]

/-- Partial differential equation `∂Q(t; x + y)/∂x = t D_o(t; x + y) Q(t; x + y)` in `MvXY`. -/
theorem pderiv_zero_Q_xy :
    MvPowerSeries.pderiv 0 Q_xy = MvPowerSeries.C tVar * D_o_xy * Q_xy := by
  nth_rw 1 [Q_xy_def]
  rw [pderiv_zero_subst_xy, lem_jacobi_D.2.1, PowerSeries.subst_mul hasSubst_xy,
    PowerSeries.subst_mul hasSubst_xy, PowerSeries.subst_C, D_o_xy_def, ← Q_xy_def]

private lemma eq_zero_of_pderiv_zero_of_subst_zero_y {G : MvXY}
    (hp : MvPowerSeries.pderiv 0 G = 0) (hb : G.subst ![0, yVar] = 0) : G = 0 := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [map_zero]
  by_cases hd0 : d 0 = 0
  · have hc := congrArg (MvPowerSeries.coeff d) hb
    simpa [coeff_subst_zero_yVar, hd0] using hc
  · let d' : Fin 2 →₀ ℕ := d - Finsupp.single 0 1
    have hd_eq : d' + Finsupp.single 0 1 = d := Finsupp.sub_add_single_one_cancel hd0
    have hc := congrArg (MvPowerSeries.coeff d') hp
    rw [map_zero, MvPowerSeries.coeff_pderiv, hd_eq,
      show ((d' 0 : TSer) + 1) = PowerSeries.C ((d' 0 : ℚ) + 1) by simp] at hc
    have hne : ((d' 0 : ℚ) + 1) ≠ 0 := by positivity
    have hinv := congrArg (· * PowerSeries.C ((d' 0 : ℚ) + 1)⁻¹) hc
    simpa only [mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, mul_one, zero_mul] using hinv
private lemma subst_zero_yVar_subst_yVar (g : PowerSeries TSer) :
    (g.subst yVar).subst ![0, yVar] = g.subst yVar := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_subst_zero_yVar, coeff_subst_yVar]; by_cases hd0 : d 0 = 0 <;> simp [hd0]
private lemma subst_zero_yVar_subst_xy (g : PowerSeries TSer) :
    (g.subst (xVar + yVar)).subst ![0, yVar] = g.subst yVar := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_subst_zero_yVar, coeff_subst_xy, coeff_subst_yVar]
  by_cases hd0 : d 0 = 0 <;> simp [hd0]

/-- Denominator-cleared closed formula `H(t; x, y) Q(t; y) = D_o(t; y) Q(t; x + y)`. -/
theorem eq_jacobi_H_formula_mul : H_series * Q_y = D_o_y * Q_xy := by
  let invQxy : MvXY := ↑isUnit_Q_xy.unit⁻¹
  have hinv_Qxy : invQxy * Q_xy = 1 := isUnit_Q_xy.val_inv_mul
  let K : MvXY := H_series * Q_y - D_o_y * Q_xy
  have hpQy : MvPowerSeries.pderiv 0 Q_y = 0 := by rw [Q_y_def, pderiv_zero_subst_yVar]
  have hpDoy : MvPowerSeries.pderiv 0 D_o_y = 0 := by rw [D_o_y_def, pderiv_zero_subst_yVar]
  have hK' : MvPowerSeries.pderiv 0 K = MvPowerSeries.C tVar * D_o_xy * K := by
    dsimp only [K]
    simp only [map_sub, pderiv_mul_mvxy, hpQy, hpDoy, mul_zero, add_zero, zero_add,
      pderiv_zero_H_series, pderiv_zero_Q_xy]; ring
  have hpG : MvPowerSeries.pderiv 0 (K * invQxy) = 0 := by
    have hKQ : (K * invQxy) * Q_xy = K := by rw [mul_assoc, hinv_Qxy, mul_one]
    have hleib := congrArg (MvPowerSeries.pderiv 0) hKQ
    rw [pderiv_mul_mvxy, hK', pderiv_zero_Q_xy] at hleib
    have hQmul : Q_xy * MvPowerSeries.pderiv 0 (K * invQxy) = 0 := by
      have hcancel : (K * invQxy) * (MvPowerSeries.C tVar * D_o_xy * Q_xy) =
          MvPowerSeries.C tVar * D_o_xy * K := by
        calc (K * invQxy) * (MvPowerSeries.C tVar * D_o_xy * Q_xy)
            = MvPowerSeries.C tVar * D_o_xy * ((K * invQxy) * Q_xy) := by ring
          _ = MvPowerSeries.C tVar * D_o_xy * K := by rw [hKQ]
      linear_combination hleib - hcancel
    calc MvPowerSeries.pderiv 0 (K * invQxy)
        = (invQxy * Q_xy) * MvPowerSeries.pderiv 0 (K * invQxy) := by rw [hinv_Qxy, one_mul]
      _ = invQxy * (Q_xy * MvPowerSeries.pderiv 0 (K * invQxy)) := by ring
      _ = 0 := by rw [hQmul, mul_zero]
  have hbG : (K * invQxy).subst ![0, yVar] = 0 := by
    rw [subst_zero_yVar_eq_rescale, map_mul]
    have hbK : MvPowerSeries.rescale ![(0 : TSer), 1] K = 0 := by
      dsimp only [K]
      rw [map_sub, map_mul, map_mul, ← subst_zero_yVar_eq_rescale, ← subst_zero_yVar_eq_rescale,
        ← subst_zero_yVar_eq_rescale, ← subst_zero_yVar_eq_rescale, H_series_subst_zero_y,
        Q_y_def, D_o_y_def, Q_xy_def, subst_zero_yVar_subst_yVar, subst_zero_yVar_subst_yVar,
        subst_zero_yVar_subst_xy, sub_self]
    rw [hbK, zero_mul]
  have hG0 : K * invQxy = 0 := eq_zero_of_pderiv_zero_of_subst_zero_y hpG hbG
  have hK0 : K = 0 := by
    calc K = (K * invQxy) * Q_xy := by rw [mul_assoc, hinv_Qxy, mul_one]
      _ = 0 := by rw [hG0, zero_mul]
  exact sub_eq_zero.mp hK0

/-- Explicit formula `H(t; x, y) = D_o(t; y) Q(t; x + y) Q(t; y)⁻¹` in `MvXY`. -/
theorem eq_jacobi_H_formula : H_series = D_o_y * Q_xy * (↑isUnit_Q_y.unit⁻¹ : MvXY) := by
  calc H_series = (H_series * Q_y) * (↑isUnit_Q_y.unit⁻¹ : MvXY) := by
        rw [mul_assoc, isUnit_Q_y.mul_val_inv, mul_one]
    _ = D_o_y * Q_xy * (↑isUnit_Q_y.unit⁻¹ : MvXY) := by rw [eq_jacobi_H_formula_mul]

/-- Expression of `F(t; x, y)` in terms of `D(t; y)`, `D_o(t; y)`, `Q(t; y)`, and `D(t; x + y)`. -/
theorem eq_jacobi_F_in_D :
    F_series = D_y + MvPowerSeries.C tVar * D_o_y * (↑isUnit_Q_y.unit⁻¹ : MvXY) * (D_xy - D_y) := by
  let invQy : MvXY := ↑isUnit_Q_y.unit⁻¹
  have hQy_inv : Q_y * invQy = 1 := isUnit_Q_y.mul_val_inv
  have hinv_Qy : invQy * Q_y = 1 := isUnit_Q_y.val_inv_mul
  have hpQy : MvPowerSeries.pderiv 0 Q_y = 0 := by rw [Q_y_def, pderiv_zero_subst_yVar]
  have hpDoy : MvPowerSeries.pderiv 0 D_o_y = 0 := by rw [D_o_y_def, pderiv_zero_subst_yVar]
  have hpDy : MvPowerSeries.pderiv 0 D_y = 0 := by rw [D_y_def, pderiv_zero_subst_yVar]
  have hp_invQy : MvPowerSeries.pderiv 0 invQy = 0 := by
    have h := congrArg (MvPowerSeries.pderiv 0) hQy_inv
    rw [pderiv_mul_mvxy, MvPowerSeries.pderiv_one, hpQy, mul_zero, add_zero] at h
    calc MvPowerSeries.pderiv 0 invQy
        = (invQy * Q_y) * MvPowerSeries.pderiv 0 invQy := by rw [hinv_Qy, one_mul]
      _ = invQy * (Q_y * MvPowerSeries.pderiv 0 invQy) := by ring
      _ = 0 := by rw [h, mul_zero]
  let R_F : MvXY := D_y + MvPowerSeries.C tVar * D_o_y * invQy * (D_xy - D_y)
  have hpR : MvPowerSeries.pderiv 0 R_F = MvPowerSeries.pderiv 0 F_series := by
    dsimp only [R_F]
    have hp_const : MvPowerSeries.pderiv 0 (MvPowerSeries.C tVar * D_o_y * invQy) = 0 := by
      rw [pderiv_mul_mvxy, hp_invQy, mul_zero, zero_add, pderiv_zero_C_mul_mvxy, hpDoy,
        mul_zero, mul_zero]
    have hD'_eq : MvPowerSeries.pderiv 0 D_xy = D_xy * Q_xy := by
      nth_rw 1 [D_xy_def]
      rw [pderiv_zero_subst_xy, lem_jacobi_D.1, PowerSeries.subst_mul hasSubst_xy, ← D_xy_def,
        ← Q_xy_def]
    rw [map_add, pderiv_mul_mvxy, hp_const, mul_zero, add_zero, map_sub, hpDy, zero_add, sub_zero,
      hD'_eq, eq_jacobi_F_differential, eq_jacobi_H_formula]
    dsimp only [invQy]; ring
  have hb_diff : (F_series - R_F).subst ![0, yVar] = 0 := by
    dsimp only [R_F]
    have hDy0 : D_y.subst ![0, yVar] = D_y := by rw [D_y_def, subst_zero_yVar_subst_yVar]
    have hDxy0 : D_xy.subst ![0, yVar] = D_y := by
      rw [D_xy_def, D_y_def, subst_zero_yVar_subst_xy]
    have hsub0 : (D_xy - D_y).subst ![0, yVar] = 0 := by
      rw [subst_zero_yVar_eq_rescale, map_sub, ← subst_zero_yVar_eq_rescale,
        ← subst_zero_yVar_eq_rescale, hDxy0, hDy0, sub_self]
    rw [subst_zero_yVar_eq_rescale, map_sub, map_add, map_mul,
      ← subst_zero_yVar_eq_rescale F_series, ← subst_zero_yVar_eq_rescale D_y,
      ← subst_zero_yVar_eq_rescale (D_xy - D_y), eq_jacobi_F_boundary, hDy0, hsub0,
      mul_zero, add_zero, sub_self]
  have hp_diff : MvPowerSeries.pderiv 0 (F_series - R_F) = 0 := by rw [map_sub, hpR, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pderiv_zero_of_subst_zero_y hp_diff hb_diff)

/-- Exponential series `Ex = e^{ρ x}` in `MvXY`. -/
noncomputable def Ex : MvXY := (PowerSeries.exp TSer).subst (ρ • xVar)
theorem Ex_def : Ex = (PowerSeries.exp TSer).subst (ρ • xVar) := by rfl

/-- Exponential series `Ey = e^{ρ y}` in `MvXY`. -/
noncomputable def Ey : MvXY := (PowerSeries.exp TSer).subst (ρ • yVar)
theorem Ey_def : Ey = (PowerSeries.exp TSer).subst (ρ • yVar) := by rfl

/-- Exponential series `Exy = e^{ρ(x + y)}` in `MvXY`. -/
noncomputable def Exy : MvXY := (PowerSeries.exp TSer).subst (ρ • (xVar + yVar))
theorem Exy_def : Exy = (PowerSeries.exp TSer).subst (ρ • (xVar + yVar)) := by rfl

/-- Numerator `(1 + ρ) e^{ρ y} + (ρ - 1) e^{ρ x}` of the closed form of `F_series`. -/
noncomputable def N_F : MvXY := MvPowerSeries.C (1 + ρ) * Ey + MvPowerSeries.C (ρ - 1) * Ex
theorem N_F_def : N_F = MvPowerSeries.C (1 + ρ) * Ey + MvPowerSeries.C (ρ - 1) * Ex := by rfl

/-- Denominator `(1 + ρ) + (ρ - 1) e^{ρ(x + y)}` of the closed form of `F_series`. -/
noncomputable def M_F : MvXY := MvPowerSeries.C (1 + ρ) + MvPowerSeries.C (ρ - 1) * Exy
theorem M_F_def : M_F = MvPowerSeries.C (1 + ρ) + MvPowerSeries.C (ρ - 1) * Exy := by rfl

private lemma Eρ_subst_eq {z : MvXY} (hz : PowerSeries.HasSubst z) :
    Eρ.subst z = (PowerSeries.exp TSer).subst (ρ • z) := by
  rw [Eρ_def, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' ρ) hz,
    PowerSeries.subst_smul hz, PowerSeries.subst_X hz]
private lemma Eρ_subst_xVar : Eρ.subst xVar = Ex := by rw [Ex_def, Eρ_subst_eq hasSubst_xVar]
private lemma Eρ_subst_yVar : Eρ.subst yVar = Ey := by rw [Ey_def, Eρ_subst_eq hasSubst_yVar]
private lemma Eρ_subst_xy : Eρ.subst (xVar + yVar) = Exy := by rw [Exy_def, Eρ_subst_eq hasSubst_xy]

/-- Exponential addition law `e^{ρ(x + y)} = e^{ρ x} e^{ρ y}` in `MvXY`. -/
theorem Exy_eq_Ex_mul_Ey : Exy = Ex * Ey := by
  rw [← Eρ_subst_xy, ← Eρ_subst_xVar, ← Eρ_subst_yVar, Eρ_eq_egf_pow]
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_egf_subst_xy, MvPowerSeries.coeff_mul]
  have hEx : ∀ e : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff e ((PowerSeries.egf fun n ↦ ρ ^ n).subst xVar) =
        if e 1 = 0 then PowerSeries.coeff (e 0) (PowerSeries.egf fun n ↦ ρ ^ n) else 0 := by
    intro e; rw [xVar_def, PowerSeries.coeff_subst_single]
    have heq : (e = Finsupp.single 0 (e 0)) ↔ e 1 = 0 :=
      ⟨fun h ↦ by simpa using congrArg (· 1) h, fun h1 ↦ by ext i; fin_cases i <;> simp [h1]⟩
    simp only [heq]
  simp_rw [hEx, coeff_subst_yVar]
  let u0 : Fin 2 →₀ ℕ := Finsupp.single 0 (d 0)
  let v0 : Fin 2 →₀ ℕ := Finsupp.single 1 (d 1)
  rw [Finset.sum_eq_single (u0, v0)]
  · simp only [u0, v0, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), ↓reduceIte,
      Finsupp.single_eq_same, PowerSeries.coeff_egf, pow_add, Algebra.smul_def]
    have h0 : ((d 0).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 : ((d 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrat : (1 / ((d 0).factorial : ℚ)) * (1 / ((d 1).factorial : ℚ)) =
        (((d 0).factorial * (d 1).factorial : ℚ)⁻¹) := by field_simp
    have hmap := congrArg (algebraMap ℚ TSer) hrat; rw [map_mul] at hmap
    linear_combination -(ρ ^ d 0 * ρ ^ d 1 : TSer) * hmap
  · intro uv huv hne
    by_cases h1 : uv.1 1 = 0
    · by_cases h2 : uv.2 0 = 0
      · exfalso; apply hne
        have heq := Finset.mem_antidiagonal.mp huv
        have hd0 : uv.1 0 = d 0 := by simpa [Finsupp.add_apply, h2] using congrArg (· 0) heq
        have hd1 : uv.2 1 = d 1 := by simpa [Finsupp.add_apply, h1] using congrArg (· 1) heq
        exact Prod.ext (by rw [finTwo_finsupp_eq uv.1, hd0, h1]; simp [u0])
          (by rw [finTwo_finsupp_eq uv.2, h2, hd1]; simp [v0])
      · simp [h1, h2]
    · simp [h1]
  · intro hmem; exfalso; exact hmem (Finset.mem_antidiagonal.mpr (finTwo_finsupp_eq d).symm)

private lemma constantCoeff_Ey : MvPowerSeries.constantCoeff Ey = 1 := by
  rw [← Eρ_subst_yVar, PowerSeries.constantCoeff_subst_of_constantCoeff_zero constantCoeff_yVar,
    constantCoeff_Eρ, map_one]
private lemma constantCoeff_Exy : MvPowerSeries.constantCoeff Exy = 1 := by
  rw [← Eρ_subst_xy, PowerSeries.constantCoeff_subst_of_constantCoeff_zero constantCoeff_xy,
    constantCoeff_Eρ, map_one]

/-- The denominator `M_F = (1 + ρ) + (ρ - 1) e^{ρ(x + y)}` is a unit in `MvXY`. -/
theorem isUnit_M_F : IsUnit M_F := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, M_F_def, map_add, map_mul,
    MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_C, constantCoeff_Exy]
  rw [show (1 + ρ) + (ρ - 1) * 1 = 2 * ρ by ring]; exact isUnit_two_mul_ρ

/-- Denominator-cleared closed-form identity `F_series * M_F = N_F` in `MvXY`. -/
theorem thm_jacobi_F_closed_mul : F_series * M_F = N_F := by
  let a : TSer := 1 + ρ
  let b : TSer := ρ - 1
  have hab : a * b = -2 * tVar := by dsimp only [a, b]; linear_combination ρ_sq
  have hab_diff : a ^ 2 - b ^ 2 = 4 * ρ := by dsimp only [a, b]; ring
  let N_Dy : MvXY := MvPowerSeries.C b + MvPowerSeries.C a * Ey
  let M_Dy : MvXY := MvPowerSeries.C a + MvPowerSeries.C b * Ey
  let N_Dxy : MvXY := MvPowerSeries.C b + MvPowerSeries.C a * Exy
  let invQy : MvXY := ↑isUnit_Q_y.unit⁻¹
  have hDy_mul : D_y * M_Dy = N_Dy := by
    have h := congrArg (PowerSeries.substAlgHom hasSubst_yVar) eq_jacobi_D_closed_mul
    simpa only [map_mul, map_add, PowerSeries.coe_substAlgHom, D_y_def, M_D_def, N_D_def,
      PowerSeries.subst_add hasSubst_yVar, PowerSeries.subst_mul hasSubst_yVar,
      PowerSeries.subst_C, Eρ_subst_yVar, M_Dy, N_Dy, a, b] using h
  have hDxy_mul : D_xy * M_F = N_Dxy := by
    have h := congrArg (PowerSeries.substAlgHom hasSubst_xy) eq_jacobi_D_closed_mul
    simpa only [map_mul, map_add, PowerSeries.coe_substAlgHom, D_xy_def, M_D_def, N_D_def,
      PowerSeries.subst_add hasSubst_xy, PowerSeries.subst_mul hasSubst_xy,
      PowerSeries.subst_C, Eρ_subst_xy, M_F_def, N_Dxy, a, b] using h
  have hDo_y : (MvPowerSeries.C tVar * D_o_y * invQy) *
      (MvPowerSeries.C (2 * ρ) * Ey) = MvPowerSeries.C tVar * (Ey ^ 2 - 1) := by
    have h := congrArg (PowerSeries.subst yVar) D_odd_mul_two_ρ_Eρ
    rw [PowerSeries.subst_mul hasSubst_yVar, PowerSeries.subst_mul hasSubst_yVar,
      PowerSeries.subst_mul hasSubst_yVar, PowerSeries.subst_sub hasSubst_yVar,
      PowerSeries.subst_pow hasSubst_yVar, PowerSeries.subst_one, PowerSeries.subst_C,
      Eρ_subst_yVar, ← D_o_y_def, ← Q_y_def] at h
    calc (MvPowerSeries.C tVar * D_o_y * invQy) * (MvPowerSeries.C (2 * ρ) * Ey)
        = MvPowerSeries.C tVar * (D_o_y * (MvPowerSeries.C (2 * ρ) * Ey)) * invQy := by ring
      _ = MvPowerSeries.C tVar * (Ey ^ 2 - 1) * (Q_y * invQy) := by rw [h]; ring
      _ = MvPowerSeries.C tVar * (Ey ^ 2 - 1) := by
            dsimp only [invQy]; rw [isUnit_Q_y.mul_val_inv, mul_one]
  have hdiff_mul : (D_xy - D_y) * (M_F * M_Dy) =
      MvPowerSeries.C (4 * ρ) * Ey * (Ex - 1) := by
    have h1 : (D_xy - D_y) * (M_F * M_Dy) = N_Dxy * M_Dy - N_Dy * M_F := by
      linear_combination M_Dy * hDxy_mul - M_F * hDy_mul
    have hCa2 : MvPowerSeries.C a ^ 2 - MvPowerSeries.C b ^ 2 =
        (MvPowerSeries.C (4 * ρ) : MvXY) := by rw [← map_pow, ← map_pow, ← map_sub, hab_diff]
    rw [h1, M_F_def]; dsimp only [N_Dxy, N_Dy, M_Dy]
    change (MvPowerSeries.C b + MvPowerSeries.C a * Exy) *
        (MvPowerSeries.C a + MvPowerSeries.C b * Ey) -
      (MvPowerSeries.C b + MvPowerSeries.C a * Ey) *
        (MvPowerSeries.C a + MvPowerSeries.C b * Exy) = _
    rw [Exy_eq_Ex_mul_Ey]; linear_combination Ey * (Ex - 1) * hCa2
  have hCab : 2 * (MvPowerSeries.C tVar : MvXY) = -MvPowerSeries.C a * MvPowerSeries.C b := by
    have hc := congrArg (MvPowerSeries.C : TSer →+* MvXY) hab
    rw [map_mul, map_mul, map_neg, map_ofNat] at hc; linear_combination hc
  have hC4 : (MvPowerSeries.C (4 * ρ) : MvXY) = 2 * MvPowerSeries.C (2 * ρ) := by
    rw [show (4 * ρ : TSer) = 2 * (2 * ρ) by ring, map_mul, map_ofNat]
  let U : MvXY := M_Dy * (MvPowerSeries.C (2 * ρ) * Ey)
  have hFinD : F_series = D_y + MvPowerSeries.C tVar * D_o_y * invQy * (D_xy - D_y) :=
    eq_jacobi_F_in_D
  have hmain : (F_series * M_F) * U = N_F * U := by
    dsimp only [U]
    calc (F_series * M_F) * (M_Dy * (MvPowerSeries.C (2 * ρ) * Ey))
        = (D_y * M_Dy) * M_F * (MvPowerSeries.C (2 * ρ) * Ey) +
            ((MvPowerSeries.C tVar * D_o_y * invQy) *
              (MvPowerSeries.C (2 * ρ) * Ey)) * ((D_xy - D_y) * (M_F * M_Dy)) := by
          rw [hFinD]; ring
      _ = N_Dy * M_F * (MvPowerSeries.C (2 * ρ) * Ey) +
            (MvPowerSeries.C tVar * (Ey ^ 2 - 1)) *
              (MvPowerSeries.C (4 * ρ) * Ey * (Ex - 1)) := by rw [hDy_mul, hDo_y, hdiff_mul]
      _ = (N_Dy * M_F + (2 * MvPowerSeries.C tVar) * (Ey ^ 2 - 1) * (Ex - 1)) *
            (MvPowerSeries.C (2 * ρ) * Ey) := by rw [hC4]; ring
      _ = (N_Dy * M_F + (-MvPowerSeries.C a * MvPowerSeries.C b) * (Ey ^ 2 - 1) * (Ex - 1)) *
            (MvPowerSeries.C (2 * ρ) * Ey) := by rw [hCab]
      _ = N_F * (M_Dy * (MvPowerSeries.C (2 * ρ) * Ey)) := by
          rw [M_F_def, N_F_def, Exy_eq_Ex_mul_Ey]; dsimp only [N_Dy, M_Dy, a, b]; ring
  have huU : IsUnit U := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]; dsimp only [U, M_Dy]
    rw [map_mul, map_mul, map_add, map_mul, MvPowerSeries.constantCoeff_C,
      MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_C, constantCoeff_Ey,
      show (a + b * 1) = 2 * ρ by dsimp only [a, b]; ring, mul_one]
    exact isUnit_two_mul_ρ.mul isUnit_two_mul_ρ
  exact huU.mul_left_inj.mp hmain

/-- Closed-form exponential formula for the trivariate generating series `F_series` in `MvXY`. -/
theorem thm_jacobi_F_closed : F_series = N_F * (↑isUnit_M_F.unit⁻¹ : MvXY) := by
  calc F_series = (F_series * M_F) * (↑isUnit_M_F.unit⁻¹ : MvXY) := by
        rw [mul_assoc, isUnit_M_F.mul_val_inv, mul_one]
    _ = N_F * (↑isUnit_M_F.unit⁻¹ : MvXY) := by rw [thm_jacobi_F_closed_mul]

end TrivariateF

/-! ### 4. Flat Trivariate Presentation in `MvPowerSeries (Fin 3) ℚ` -/

section FlatTrivariate

/-- Flat three-variable formal power series ring `ℚ⟦t, x, y⟧` (`0` = `t`, `1` = `x`, `2` = `y`). -/
abbrev MvTXY : Type := MvPowerSeries (Fin 3) ℚ

/-- Indeterminate `t` (`MvPowerSeries.X 0`) in `MvTXY`. -/
noncomputable def tVar_mv3 : MvTXY := MvPowerSeries.X 0
theorem tVar_mv3_def : tVar_mv3 = MvPowerSeries.X 0 := by rfl
/-- Indeterminate `x` (`MvPowerSeries.X 1`) in `MvTXY`. -/
noncomputable def xVar_mv3 : MvTXY := MvPowerSeries.X 1
theorem xVar_mv3_def : xVar_mv3 = MvPowerSeries.X 1 := by rfl
/-- Indeterminate `y` (`MvPowerSeries.X 2`) in `MvTXY`. -/
noncomputable def yVar_mv3 : MvTXY := MvPowerSeries.X 2
theorem yVar_mv3_def : yVar_mv3 = MvPowerSeries.X 2 := by rfl
/-- Formal square root `ρ = √(1 - 2t)` embedded in `MvTXY = ℚ⟦t, x, y⟧`. -/
noncomputable def ρ_mv3 : MvTXY := ρ.subst tVar_mv3
theorem ρ_mv3_def : ρ_mv3 = ρ.subst tVar_mv3 := by rfl

/-- Quadratic relation `ρ_mv3 ^ 2 = 1 - 2 * tVar_mv3` in `MvTXY`. -/
theorem ρ_mv3_sq : ρ_mv3 ^ 2 = 1 - 2 * tVar_mv3 := by
  have ht : PowerSeries.HasSubst tVar_mv3 := by rw [tVar_mv3_def]; exact PowerSeries.HasSubst.X 0
  have h := congrArg (PowerSeries.substAlgHom ht) ρ_sq
  simpa only [map_pow, map_sub, map_one, map_mul, map_ofNat, PowerSeries.coe_substAlgHom,
    ρ_mv3_def, tVar_def, PowerSeries.subst_X ht] using h

/-- Flat trivariate exponential generating series `F(t; x, y)` in `MvPowerSeries (Fin 3) ℚ`. -/
noncomputable def F_mv3 : MvTXY :=
  fun d ↦ (((d 1).factorial * (d 2).factorial : ℚ)⁻¹) *
    (jacobiLastAscPoly (d 1 + d 2 + 1) (d 1 + 1)).coeff (d 0)
theorem F_mv3_def :
    F_mv3 = fun d ↦ (((d 1).factorial * (d 2).factorial : ℚ)⁻¹) *
      (jacobiLastAscPoly (d 1 + d 2 + 1) (d 1 + 1)).coeff (d 0) := by rfl
/-- Multi-index coefficient formula for `F_mv3`. -/
@[simp] theorem coeff_F_mv3 (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d F_mv3 =
      (((d 1).factorial * (d 2).factorial : ℚ)⁻¹) *
        (jacobiLastAscPoly (d 1 + d 2 + 1) (d 1 + 1)).coeff (d 0) := by rfl
/-- Exponential series `e^{ρ x}` in `MvTXY`. -/
noncomputable def Ex_mv3 : MvTXY := (PowerSeries.exp ℚ).subst (ρ_mv3 * xVar_mv3)
theorem Ex_mv3_def : Ex_mv3 = (PowerSeries.exp ℚ).subst (ρ_mv3 * xVar_mv3) := by rfl
/-- Exponential series `e^{ρ y}` in `MvTXY`. -/
noncomputable def Ey_mv3 : MvTXY := (PowerSeries.exp ℚ).subst (ρ_mv3 * yVar_mv3)
theorem Ey_mv3_def : Ey_mv3 = (PowerSeries.exp ℚ).subst (ρ_mv3 * yVar_mv3) := by rfl
/-- Exponential series `e^{ρ(x + y)}` in `MvTXY`. -/
noncomputable def Exy_mv3 : MvTXY := (PowerSeries.exp ℚ).subst (ρ_mv3 * (xVar_mv3 + yVar_mv3))
theorem Exy_mv3_def : Exy_mv3 = (PowerSeries.exp ℚ).subst (ρ_mv3 * (xVar_mv3 + yVar_mv3)) := by rfl
/-- Numerator `(1 + ρ) e^{ρ y} + (ρ - 1) e^{ρ x}` in `MvTXY`. -/
noncomputable def N_F_mv3 : MvTXY := (1 + ρ_mv3) * Ey_mv3 + (ρ_mv3 - 1) * Ex_mv3
theorem N_F_mv3_def : N_F_mv3 = (1 + ρ_mv3) * Ey_mv3 + (ρ_mv3 - 1) * Ex_mv3 := by rfl
/-- Denominator `(1 + ρ) + (ρ - 1) e^{ρ(x + y)}` in `MvTXY`. -/
noncomputable def M_F_mv3 : MvTXY := (1 + ρ_mv3) + (ρ_mv3 - 1) * Exy_mv3
theorem M_F_mv3_def : M_F_mv3 = (1 + ρ_mv3) + (ρ_mv3 - 1) * Exy_mv3 := by rfl

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
private lemma finThree_finsupp_eq (d : Fin 3 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) := by
  ext i; fin_cases i <;> simp
private lemma finThree_degree (d : Fin 3 →₀ ℕ) : d.degree = d 0 + d 1 + d 2 := by
  conv_lhs => rw [finThree_finsupp_eq d]
  rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, Finsupp.degree_single]
private noncomputable def uncurryTXYFun (f : MvXY) : MvTXY :=
  fun d ↦ PowerSeries.coeff (d 0)
    (MvPowerSeries.coeff (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 2)) f)
private lemma coeff_uncurryTXYFun (f : MvXY) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (uncurryTXYFun f) =
      PowerSeries.coeff (d 0)
        (MvPowerSeries.coeff (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 2)) f) := rfl

private noncomputable def uncurryTXY : MvXY →+* MvTXY where
  toFun := uncurryTXYFun
  map_zero' := MvPowerSeries.ext fun d ↦ by simp [coeff_uncurryTXYFun]
  map_one' := MvPowerSeries.ext fun d ↦ by
    rw [coeff_uncurryTXYFun, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    by_cases h1 : d 1 = 0 <;> by_cases h2 : d 2 = 0 <;>
      simp [Finsupp.ext_iff, Fin.forall_fin_two, forall_fin_three, h1, h2, PowerSeries.coeff_one]
  map_add' f g := MvPowerSeries.ext fun d ↦ by simp [coeff_uncurryTXYFun]
  map_mul' f g := MvPowerSeries.ext fun d ↦ by
    rw [coeff_uncurryTXYFun, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, map_sum]
    simp_rw [PowerSeries.coeff_mul, coeff_uncurryTXYFun, ← Finset.sum_product']
    refine Finset.sum_bij
      (fun p _ ↦
        (Finsupp.single 0 p.2.1 + Finsupp.single 1 (p.1.1 0) + Finsupp.single 2 (p.1.1 1),
         Finsupp.single 0 p.2.2 + Finsupp.single 1 (p.1.2 0) + Finsupp.single 2 (p.1.2 1)))
      ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨huv, hij⟩ := Finset.mem_product.mp hp
      have heq_uv := Finset.mem_antidiagonal.mp huv
      have heq_ij := Finset.mem_antidiagonal.mp hij
      rw [Finset.mem_antidiagonal]
      have h1 : p.1.1 0 + p.1.2 0 = d 1 := by simpa using congrArg (· 0) heq_uv
      have h2 : p.1.1 1 + p.1.2 1 = d 2 := by simpa using congrArg (· 1) heq_uv
      ext i; fin_cases i <;> simp [heq_ij, h1, h2]
    · intro p₁ _ p₂ _ heq
      simp [Prod.ext_iff, Finsupp.ext_iff, Fin.forall_fin_two, forall_fin_three] at heq ⊢
      tauto
    · intro ab hab
      have heq := Finset.mem_antidiagonal.mp hab
      let u : Fin 2 →₀ ℕ := Finsupp.single 0 (ab.1 1) + Finsupp.single 1 (ab.1 2)
      let v : Fin 2 →₀ ℕ := Finsupp.single 0 (ab.2 1) + Finsupp.single 1 (ab.2 2)
      refine ⟨((u, v), (ab.1 0, ab.2 0)), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [Finset.mem_antidiagonal]
        have h1 : ab.1 1 + ab.2 1 = d 1 := by simpa using congrArg (· 1) heq
        have h2 : ab.1 2 + ab.2 2 = d 2 := by simpa using congrArg (· 2) heq
        ext s; fin_cases s <;> simp [u, v, h1, h2]
      · rw [Finset.mem_antidiagonal]; simpa using congrArg (· 0) heq
      · exact Prod.ext (by simp [u, ← finThree_finsupp_eq ab.1])
          (by simp [v, ← finThree_finsupp_eq ab.2])
    · intro p _; simp [← finTwo_finsupp_eq p.1.1, ← finTwo_finsupp_eq p.1.2]

private lemma coeff_uncurryTXY (f : MvXY) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (uncurryTXY f) =
      PowerSeries.coeff (d 0)
        (MvPowerSeries.coeff (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 2)) f) := rfl
private lemma uncurryTXY_C (s : TSer) : uncurryTXY (MvPowerSeries.C s) = s.subst tVar_mv3 := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_uncurryTXY, tVar_mv3_def, PowerSeries.coeff_subst_single, MvPowerSeries.coeff_C]
  by_cases h1 : d 1 = 0 <;> by_cases h2 : d 2 = 0 <;>
    simp [Finsupp.ext_iff, Fin.forall_fin_two, forall_fin_three, h1, h2]
private lemma uncurryTXY_xVar : uncurryTXY xVar = xVar_mv3 := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_uncurryTXY, xVar_def, xVar_mv3_def, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  by_cases h1 : d 1 = 1 <;> by_cases h2 : d 2 = 0 <;>
    simp [Finsupp.ext_iff, Fin.forall_fin_two, forall_fin_three, h1, h2, PowerSeries.coeff_one]
private lemma uncurryTXY_yVar : uncurryTXY yVar = yVar_mv3 := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_uncurryTXY, yVar_def, yVar_mv3_def, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  by_cases h1 : d 1 = 0 <;> by_cases h2 : d 2 = 1 <;>
    simp [Finsupp.ext_iff, Fin.forall_fin_two, forall_fin_three, h1, h2, PowerSeries.coeff_one]
private lemma uncurryTXY_F_series : uncurryTXY F_series = F_mv3 := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_uncurryTXY, coeff_F_series, coeff_F_mv3, Algebra.smul_def, PowerSeries.algebraMap_eq,
    PowerSeries.coeff_C_mul, Polynomial.coeff_coe]; simp

private lemma coeff_eq_zero_of_constantCoeff_zero_pow {σ R : Type*} [CommRing R]
    {z : MvPowerSeries σ R} (hz : MvPowerSeries.constantCoeff z = 0) {e : σ →₀ ℕ} {n : ℕ}
    (hlt : e.degree < n) : MvPowerSeries.coeff e (z ^ n) = 0 := by
  refine MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hlt) ?_)
  calc (n : ℕ∞) = n • (1 : ℕ∞) := by simp
    _ ≤ n • z.order := nsmul_le_nsmul_right
          (MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hz) n
    _ ≤ (z ^ n).order := MvPowerSeries.le_order_pow n

private lemma uncurryTXY_exp_subst {z : MvXY} (hz : MvPowerSeries.constantCoeff z = 0) :
    uncurryTXY ((PowerSeries.exp TSer).subst z) = (PowerSeries.exp ℚ).subst (uncurryTXY z) := by
  have hz3 : MvPowerSeries.constantCoeff (uncurryTXY z) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_uncurryTXY]
    have h00 : (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 0) = 0 := by simp
    simp only [Finsupp.coe_zero, Pi.zero_apply, h00,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hz, map_zero]
  refine MvPowerSeries.ext fun d ↦ ?_
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 (d 1) + Finsupp.single 1 (d 2)
  have he_le : e.degree ≤ d.degree := by rw [finTwo_degree, finThree_degree]; simp [e]
  rw [coeff_uncurryTXY, PowerSeries.coeff_subst_eq_sum_range_degree hz,
    PowerSeries.coeff_subst_eq_sum_range_degree hz3]
  have hext_sum : (∑ n ∈ Finset.range (e.degree + 1),
        PowerSeries.coeff n (PowerSeries.exp TSer) • MvPowerSeries.coeff e (z ^ n)) =
      ∑ n ∈ Finset.range (d.degree + 1),
        PowerSeries.coeff n (PowerSeries.exp TSer) • MvPowerSeries.coeff e (z ^ n) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right he_le 1)) fun n _ hnot ↦ ?_
    have hgt : e.degree < n := by by_contra hle; exact hnot (Finset.mem_range.mpr (by omega))
    rw [coeff_eq_zero_of_constantCoeff_zero_pow hz hgt, smul_zero]
  change PowerSeries.coeff (d 0) (∑ n ∈ Finset.range (e.degree + 1), _) = _
  rw [hext_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [PowerSeries.coeff_exp, PowerSeries.coeff_exp, Algebra.algebraMap_self_apply,
    smul_eq_mul, smul_eq_mul, PowerSeries.algebraMap_eq, PowerSeries.coeff_C_mul,
    ← map_pow uncurryTXY z n, coeff_uncurryTXY]

private lemma uncurryTXY_exp_ρ_smul {z : MvXY} (hz : MvPowerSeries.constantCoeff z = 0) :
    uncurryTXY ((PowerSeries.exp TSer).subst (ρ • z)) =
      (PowerSeries.exp ℚ).subst (ρ_mv3 * uncurryTXY z) := by
  have hs : ρ • z = MvPowerSeries.C ρ * z := Algebra.smul_def ρ z
  have hz' : MvPowerSeries.constantCoeff (ρ • z) = 0 := by rw [hs, map_mul, hz, mul_zero]
  rw [uncurryTXY_exp_subst hz', hs, map_mul, uncurryTXY_C, ← ρ_mv3_def]
private lemma uncurryTXY_Ex : uncurryTXY Ex = Ex_mv3 := by
  rw [Ex_def, uncurryTXY_exp_ρ_smul constantCoeff_xVar, uncurryTXY_xVar, Ex_mv3_def]
private lemma uncurryTXY_Ey : uncurryTXY Ey = Ey_mv3 := by
  rw [Ey_def, uncurryTXY_exp_ρ_smul constantCoeff_yVar, uncurryTXY_yVar, Ey_mv3_def]
private lemma uncurryTXY_Exy : uncurryTXY Exy = Exy_mv3 := by
  rw [Exy_def, uncurryTXY_exp_ρ_smul constantCoeff_xy, map_add, uncurryTXY_xVar, uncurryTXY_yVar,
    Exy_mv3_def]
private lemma uncurryTXY_N_F : uncurryTXY N_F = N_F_mv3 := by
  have ht : PowerSeries.HasSubst tVar_mv3 := by rw [tVar_mv3_def]; exact PowerSeries.HasSubst.X 0
  rw [N_F_def, map_add, map_mul, map_mul, uncurryTXY_C, uncurryTXY_C, uncurryTXY_Ey,
    uncurryTXY_Ex, PowerSeries.subst_add ht, PowerSeries.subst_sub ht, PowerSeries.subst_one,
    ← ρ_mv3_def, N_F_mv3_def]
private lemma uncurryTXY_M_F : uncurryTXY M_F = M_F_mv3 := by
  have ht : PowerSeries.HasSubst tVar_mv3 := by rw [tVar_mv3_def]; exact PowerSeries.HasSubst.X 0
  rw [M_F_def, map_add, map_mul, uncurryTXY_C, uncurryTXY_C, uncurryTXY_Exy,
    PowerSeries.subst_add ht, PowerSeries.subst_sub ht, PowerSeries.subst_one,
    ← ρ_mv3_def, M_F_mv3_def]

/-- Exponential addition law `e^{ρ(x + y)} = e^{ρ x} e^{ρ y}` in `MvTXY`. -/
theorem Exy_mv3_eq_Ex_mv3_mul_Ey_mv3 : Exy_mv3 = Ex_mv3 * Ey_mv3 := by
  have h := congrArg uncurryTXY Exy_eq_Ex_mul_Ey
  rwa [map_mul, uncurryTXY_Exy, uncurryTXY_Ex, uncurryTXY_Ey] at h

/-- The denominator `M_F_mv3 = (1 + ρ_mv3) + (ρ_mv3 - 1) e^{ρ_mv3 (x + y)}` is a unit in
`MvPowerSeries (Fin 3) ℚ`. -/
theorem isUnit_M_F_mv3 : IsUnit M_F_mv3 := by
  rw [← uncurryTXY_M_F]; exact uncurryTXY.isUnit_map isUnit_M_F

/-- Denominator-cleared closed-form identity `F_mv3 * M_F_mv3 = N_F_mv3` in
`MvPowerSeries (Fin 3) ℚ`. -/
theorem thm_jacobi_F_closed_mv3_mul : F_mv3 * M_F_mv3 = N_F_mv3 := by
  have h := congrArg uncurryTXY thm_jacobi_F_closed_mul
  rwa [map_mul, uncurryTXY_F_series, uncurryTXY_M_F, uncurryTXY_N_F] at h

/-- Closed-form exponential formula for the flat trivariate generating series `F_mv3` in
`MvPowerSeries (Fin 3) ℚ`. -/
theorem thm_jacobi_F_closed_mv3 : F_mv3 = N_F_mv3 * (↑isUnit_M_F_mv3.unit⁻¹ : MvTXY) := by
  calc F_mv3 = (F_mv3 * M_F_mv3) * (↑isUnit_M_F_mv3.unit⁻¹ : MvTXY) := by
        rw [mul_assoc, isUnit_M_F_mv3.mul_val_inv, mul_one]
    _ = N_F_mv3 * (↑isUnit_M_F_mv3.unit⁻¹ : MvTXY) := by rw [thm_jacobi_F_closed_mv3_mul]

end FlatTrivariate

end Papers.arxiv_2608_11771
