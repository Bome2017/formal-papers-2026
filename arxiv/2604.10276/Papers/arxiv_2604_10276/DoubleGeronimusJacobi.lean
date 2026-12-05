module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Neha, "Geronimus transformation and
   Sobolev-type orthogonal polynomials", arXiv:2604.10276v1, https://arxiv.org/abs/2604.10276v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import Papers.arxiv_2604_10276.DoubleGeronimus

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Monic Jacobi Specializations of Double Geronimus Transformations

Specializes the general double Geronimus theory from `Papers.«arxiv-2604.10276».DoubleGeronimus`
to monic Jacobi polynomials `monicJacobiPoly α β` and `monicJacobiPoly α (β - 2)` with weight
shift `(1 + x) ^ 2` at `a = -1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2604.10276».monicJacobiPoly`: monic Jacobi polynomial `P_n^{(α, β)}`.
* `Papers.«arxiv-2604.10276».isMonicOrthogonalSeq_jacobiMeasure`: monic orthogonality on
  `Polynomial.jacobiMeasure α β`.
* `Papers.«arxiv-2604.10276».jacobiMeasure_eq_quadModMeasure`: measure identity
  `jacobiMeasure α β = quadModMeasure (jacobiMeasure α (β - 2)) (-1)`.
* `Papers.«arxiv-2604.10276».monicBeta_jacobiMeasure_eq`,
  `Papers.«arxiv-2604.10276».monicGamma_jacobiMeasure_eq`,
  `Papers.«arxiv-2604.10276».geronimusB_jacobiMeasure`,
  `Papers.«arxiv-2604.10276».geronimusC_jacobiMeasure`: explicit closed-form recurrence and
  connection coefficients.
* `Papers.«arxiv-2604.10276».monicJacobiPoly_beta_sub_two_one`,
  `Papers.«arxiv-2604.10276».monicJacobiPoly_beta_sub_two_expansion`: explicit
  three-term expansion of `P_n^{(α, β - 2)}` in `{P_k^{(α, β)}}`.
* `Papers.«arxiv-2604.10276».X_mul_monicJacobiPoly_beta_sub_two`,
  `Papers.«arxiv-2604.10276».X_mul_monicJacobiPoly_beta_sub_two_of_ge_two`: explicit three-term
  recurrence for `P_n^{(α, β - 2)}`.
* `Papers.«arxiv-2604.10276».one_add_X_sq_mul_monicJacobiPoly`,
  `Papers.«arxiv-2604.10276».one_add_X_sq_mul_monicJacobiPoly_of_ge_one`: explicit connection
  expansion of `(1 + X) ^ 2 * P_n^{(α, β)}` in `{P_k^{(α, β - 2)}}`.

## Source correspondence

* Section 2 (`Neha_DG_STP.tex`, lines 226–244): `monicJacobiPoly_beta_sub_two_one`,
  `monicJacobiPoly_beta_sub_two_expansion`, `X_mul_monicJacobiPoly_beta_sub_two`.
* Section 3 (`Neha_DG_STP.tex`, lines 483–490): `one_add_X_sq_mul_monicJacobiPoly`.

## Implementation notes

In the closed-form rational Jacobi coefficients (`Neha_DG_STP.tex`, lines 233–235, 242–243, and
485–486), the denominator factor `2n + α + β - 3` vanishes at `n = 1` when `α + β = 1` and
`2n + α + β - 1` vanishes at `n = 0` when `α + β = 1` (cancelling the matching numerator factor).
Under `-1 < α` and `1 < β` we have `α + β > 0`, so every denominator is strictly positive for
`2 ≤ n` (resp. `1 ≤ n`); the low-degree formulas (`n = 0, 1`) are stated separately without
removable singularities.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Set
open scoped Nat

namespace Papers.arxiv_2604_10276

/-! ### Monic Jacobi polynomials and explicit `a = -1` specializations -/

private lemma ascPochhammer_eval_pos_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma factorial_mul_ringChoose (r : ℝ) (n : ℕ) :
    (n ! : ℝ) * Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r := by
  have h1 : (n ! : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma coeff_jacobiPoly_self_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < (jacobiPoly ℝ α β n).coeff n := by
  rw [coeff_jacobiPoly_self]
  refine div_pos ?_ (pow_pos two_pos n)
  cases n with
  | zero => simp
  | succ m =>
    have hmul := factorial_mul_ringChoose ((m + 1 : ℝ) + α + β + 1) (m + 1)
    rw [show ((m + 1 : ℝ) + α + β + 1) + ((m + 1 : ℕ) : ℝ) - 1 =
      α + β + 2 * ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hmul
    have hpos : 0 < (ascPochhammer ℝ (m + 1)).eval ((m + 1 : ℝ) + α + β + 1) :=
      ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m]) (m + 1)
    exact pos_of_mul_pos_right (hmul.symm ▸ hpos) (Nat.cast_pos.mpr (Nat.factorial_pos _)).le

/-- Closed-form Gamma expression for `(jacobiPoly ℝ α β k).coeff k` when `-1 < α`, `-1 < β`,
and `k ≠ 0 ∨ α + β + 1 ≠ 0`. -/
private lemma ascPochhammer_eval_mul_Gamma (s : ℝ) :
    ∀ k : ℕ, (∀ j < k, s + (j : ℝ) ≠ 0) →
      (ascPochhammer ℝ k).eval s * Real.Gamma s = Real.Gamma (s + (k : ℝ))
  | 0, _ => by simp
  | k + 1, hs => by
    rw [ascPochhammer_succ_eval, mul_right_comm,
      ascPochhammer_eval_mul_Gamma s k fun j hj ↦ hs j (Nat.lt_succ_of_lt hj),
      mul_comm, ← Real.Gamma_add_one (hs k (Nat.lt_succ_self k))]
    congr 1; push_cast; ring

private lemma gamma_pos_or_ne_zero {r : ℝ} (hr : -1 < r) (hr0 : r ≠ 0) :
    Real.Gamma r ≠ 0 := by
  have h1 : Real.Gamma (r + 1) = r * Real.Gamma r := Real.Gamma_add_one hr0
  have hpos : 0 < Real.Gamma (r + 1) := Real.Gamma_pos_of_pos (by linarith)
  intro hz
  rw [hz, mul_zero] at h1
  exact hpos.ne' h1

private lemma coeff_jacobiPoly_self_eq_gamma {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ)
    (hk : k ≠ 0 ∨ α + β + 1 ≠ 0) :
    (jacobiPoly ℝ α β k).coeff k =
      Real.Gamma (2 * (k : ℝ) + α + β + 1) /
        ((2 : ℝ) ^ k * (k ! : ℝ) * Real.Gamma ((k : ℝ) + α + β + 1)) := by
  have hs_ne : (k : ℝ) + α + β + 1 ≠ 0 := by
    rcases hk with hk0 | hne
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      linarith
    · rcases eq_or_ne k 0 with rfl | hk0
      · simpa using hne
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        linarith
  have hs_gt : -1 < (k : ℝ) + α + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hΓs : Real.Gamma ((k : ℝ) + α + β + 1) ≠ 0 := gamma_pos_or_ne_zero hs_gt hs_ne
  have hall : ∀ j < k, ((k : ℝ) + α + β + 1) + (j : ℝ) ≠ 0 := by
    intro j _
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpoch := ascPochhammer_eval_mul_Gamma ((k : ℝ) + α + β + 1) k hall
  have hfac := factorial_mul_ringChoose ((k : ℝ) + α + β + 1) k
  rw [show (k : ℝ) + α + β + 1 + (k : ℝ) - 1 = α + β + 2 * (k : ℝ) by ring] at hfac
  rw [show ((k : ℝ) + α + β + 1) + (k : ℝ) = 2 * (k : ℝ) + α + β + 1 by ring] at hpoch
  have hcomb : (k ! : ℝ) * Ring.choose (α + β + 2 * (k : ℝ)) k *
      Real.Gamma ((k : ℝ) + α + β + 1) = Real.Gamma (2 * (k : ℝ) + α + β + 1) := by
    rw [hfac]; exact hpoch
  rw [coeff_jacobiPoly_self]
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [h2k, hkf, hΓs]
  linear_combination hcomb

/-- The `n`-th monic Jacobi polynomial `P_n^{(α, β)}(X) ∈ ℝ[X]`, obtained by dividing the
classical Jacobi polynomial `Polynomial.jacobiPoly ℝ α β n` by its degree-`n` coefficient. -/
def monicJacobiPoly (α β : ℝ) (n : ℕ) : ℝ[X] :=
  C ((jacobiPoly ℝ α β n).coeff n)⁻¹ * jacobiPoly ℝ α β n

/-- Definitional expansion of `monicJacobiPoly`. -/
theorem monicJacobiPoly_def (α β : ℝ) (n : ℕ) :
    monicJacobiPoly α β n = C ((jacobiPoly ℝ α β n).coeff n)⁻¹ * jacobiPoly ℝ α β n :=
  (rfl)

@[simp, grind =]
theorem monicJacobiPoly_zero (α β : ℝ) : monicJacobiPoly α β 0 = 1 := by
  simp [monicJacobiPoly_def]

theorem monicJacobiPoly_one {α β : ℝ} (h : α + β + 2 ≠ 0) :
    monicJacobiPoly α β 1 = X + C ((α - β) / (α + β + 2)) := by
  rw [monicJacobiPoly_def, coeff_jacobiPoly_self, jacobiPoly_one]
  simp only [Nat.cast_one, Ring.choose_one_right, pow_one]
  rw [show α + β + 2 * (1 : ℝ) = α + β + 2 by ring, inv_div, mul_add, ← mul_assoc, ← map_mul,
    ← map_mul]
  have h1 : 2 / (α + β + 2) * ((α + β + 2) / 2) = 1 := by field_simp [h]
  have h2 : 2 / (α + β + 2) * ((α - β) / 2) = (α - β) / (α + β + 2) := by field_simp [h]
  rw [h1, h2, map_one, one_mul]

/-- Scaling identity
`jacobiPoly ℝ α β n = C ((jacobiPoly ℝ α β n).coeff n) * monicJacobiPoly α β n` for `-1 < α` and
`-1 < β`. -/
theorem jacobiPoly_eq_C_mul_monicJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    jacobiPoly ℝ α β n = C ((jacobiPoly ℝ α β n).coeff n) * monicJacobiPoly α β n := by
  rw [monicJacobiPoly_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (coeff_jacobiPoly_self_pos hα hβ n).ne', map_one, one_mul]

/-- Scaling identity connecting `orthonormalJacobiPoly α β n` and `monicJacobiPoly α β n` for
`-1 < α` and `-1 < β`. -/
theorem orthonormalJacobiPoly_eq_C_mul_monicJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    orthonormalJacobiPoly α β n =
      C ((orthonormalJacobiPoly α β n).leadingCoeff) * monicJacobiPoly α β n := by
  rw [leadingCoeff_orthonormalJacobiPoly_eq hα hβ n, orthonormalJacobiPoly_def]
  conv_lhs => rw [jacobiPoly_eq_C_mul_monicJacobiPoly hα hβ n]
  rw [← mul_assoc, ← map_mul]

/-- Monicity of `monicJacobiPoly α β n` for `-1 < α` and `-1 < β`. -/
theorem monic_monicJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (monicJacobiPoly α β n).Monic := by
  have hc : (jacobiPoly ℝ α β n).coeff n ≠ 0 := (coeff_jacobiPoly_self_pos hα hβ n).ne'
  rw [Monic, leadingCoeff, monicJacobiPoly_def, natDegree_C_mul (inv_ne_zero hc),
    natDegree_jacobiPoly_of_gt_neg_one hα hβ n, coeff_C_mul, inv_mul_cancel₀ hc]

/-- Exact natural degree `(monicJacobiPoly α β n).natDegree = n` for `-1 < α` and `-1 < β`. -/
theorem natDegree_monicJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (monicJacobiPoly α β n).natDegree = n := by
  have hc : (jacobiPoly ℝ α β n).coeff n ≠ 0 := (coeff_jacobiPoly_self_pos hα hβ n).ne'
  rw [monicJacobiPoly_def, natDegree_C_mul (inv_ne_zero hc),
    natDegree_jacobiPoly_of_gt_neg_one hα hβ n]

/-- Squared `L²` norm of `monicJacobiPoly α β n` against `jacobiMeasure α β`. -/
theorem measurePolyNormSq_monicJacobiPoly (α β : ℝ) (n : ℕ) :
    measurePolyNormSq (jacobiMeasure α β) (monicJacobiPoly α β n) =
      ((jacobiPoly ℝ α β n).coeff n)⁻¹ ^ 2 * jacobiNormSq α β n := by
  rw [monicJacobiPoly_def, measurePolyNormSq_C_mul, measurePolyNormSq_def,
    integral_jacobiMeasure_eq_intervalIntegral, jacobiNormSq_def]

/-- Exact Gamma formula for `measurePolyNormSq (jacobiMeasure α β) (monicJacobiPoly α β k)`
when `-1 < α`, `-1 < β`, and `k ≠ 0 ∨ α + β + 1 ≠ 0`. -/
theorem measurePolyNormSq_monicJacobiPoly_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ)
    (hk : k ≠ 0 ∨ α + β + 1 ≠ 0) :
    measurePolyNormSq (jacobiMeasure α β) (monicJacobiPoly α β k) =
      (2 : ℝ) ^ (2 * (k : ℝ) + α + β + 1) * (k ! : ℝ) *
        Real.Gamma ((k : ℝ) + α + 1) * Real.Gamma ((k : ℝ) + β + 1) *
        Real.Gamma ((k : ℝ) + α + β + 1) /
          ((2 * (k : ℝ) + α + β + 1) * (Real.Gamma (2 * (k : ℝ) + α + β + 1)) ^ 2) := by
  have h2k_ne : 2 * (k : ℝ) + α + β + 1 ≠ 0 := by
    rcases hk with hk0 | hne
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      linarith
    · rcases eq_or_ne k 0 with rfl | hk0
      · simpa using hne
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        linarith
  have hΓ2_ne : Real.Gamma (2 * (k : ℝ) + α + β + 1) ≠ 0 :=
    gamma_pos_or_ne_zero (by linarith [Nat.cast_nonneg (α := ℝ) k]) h2k_ne
  have hΓs_ne : Real.Gamma ((k : ℝ) + α + β + 1) ≠ 0 := by
    refine gamma_pos_or_ne_zero (by linarith [Nat.cast_nonneg (α := ℝ) k]) ?_
    rcases hk with hk0 | hne
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      linarith
    · rcases eq_or_ne k 0 with rfl | hk0
      · simpa using hne
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        linarith
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hpow : (2 : ℝ) ^ (2 * (k : ℝ) + α + β + 1) =
      ((2 : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ (α + β + 1) := by
    rw [show 2 * (k : ℝ) + α + β + 1 = ((2 * k : ℕ) : ℝ) + (α + β + 1) by push_cast; ring,
      Real.rpow_add two_pos, Real.rpow_natCast, pow_mul']
  rw [measurePolyNormSq_monicJacobiPoly, coeff_jacobiPoly_self_eq_gamma hα hβ k hk,
    jacobiNormSq_eq hα hβ k hk, hpow]
  field_simp [h2k_ne, hΓ2_ne, hΓs_ne, hkf]

/-- `monicJacobiPoly α β` forms a monic orthogonal polynomial sequence with respect to
`Polynomial.jacobiMeasure α β` for all `-1 < α` and `-1 < β`. -/
theorem isMonicOrthogonalSeq_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IsMonicOrthogonalSeq (jacobiMeasure α β) (monicJacobiPoly α β) where
  monic := monic_monicJacobiPoly hα hβ
  natDegree := natDegree_monicJacobiPoly hα hβ
  integrable_pow := integrable_pow_jacobiMeasure hα hβ
  ortho m n hmn := by
    rw [monicJacobiPoly_def, monicJacobiPoly_def, measurePolyInner_C_mul_left,
      measurePolyInner_C_mul_right, measurePolyInner_def,
      integral_jacobiMeasure_eq_intervalIntegral]
    have hcongr : (fun x : ℝ ↦ jacobiWeight α β x *
        ((jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x)) =
        fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β *
          (jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x := by
      ext x; rw [jacobiWeight_def]; ring
    rw [hcongr, integral_jacobiPoly_mul_eq_zero hα hβ hmn, mul_zero, mul_zero]
  normSq_pos n := by
    rw [measurePolyNormSq_monicJacobiPoly]
    exact mul_pos (pow_pos (inv_pos.mpr (coeff_jacobiPoly_self_pos hα hβ n)) 2)
      (jacobiNormSq_pos hα hβ n)

/-- Measure identity `jacobiMeasure α β = quadModMeasure (jacobiMeasure α (β - 2)) (-1)` realizing
`P_n^{(α, β - 2)}` as the double Geronimus polynomials of `jacobiMeasure α β` at `a = -1`. -/
theorem jacobiMeasure_eq_quadModMeasure (α β : ℝ) :
    jacobiMeasure α β = quadModMeasure (jacobiMeasure α (β - 2)) (-1) := by
  have hm1 : Measurable fun x : ℝ ↦ ENNReal.ofReal (jacobiWeight α (β - 2) x) := by
    have hfun : jacobiWeight α (β - 2) = fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ (β - 2) := by
      ext x; exact jacobiWeight_def α (β - 2) x
    rw [hfun]
    exact (((continuous_const.sub continuous_id).measurable.pow_const α).mul
      ((continuous_const.add continuous_id).measurable.pow_const (β - 2))).ennreal_ofReal
  have hm2 : Measurable fun x : ℝ ↦ ENNReal.ofReal ((x - (-1 : ℝ)) ^ 2) :=
    ((continuous_id.sub continuous_const).pow 2).measurable.ennreal_ofReal
  rw [quadModMeasure_def, jacobiMeasure_def, jacobiMeasure_def, ← withDensity_mul _ hm1 hm2]
  refine withDensity_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
  dsimp only [Pi.mul_apply]
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hw_nonneg : 0 ≤ jacobiWeight α (β - 2) x :=
    jacobiWeight_nonneg α (β - 2) (Ioc_subset_Icc_self hx)
  rw [← ENNReal.ofReal_mul hw_nonneg]
  congr 1
  rw [jacobiWeight_def, jacobiWeight_def, show x - (-1 : ℝ) = 1 + x by ring,
    ← Real.rpow_natCast (1 + x) 2, mul_assoc, ← Real.rpow_add hx1]
  congr 2
  push_cast
  ring

/-- Inner-product quadratic shift bridge between `jacobiMeasure α β` and
`jacobiMeasure α (β - 2)` at `a = -1`. -/
theorem measurePolyInner_jacobiMeasure_eq_beta_sub_two (α β : ℝ) (p q : ℝ[X]) :
    measurePolyInner (jacobiMeasure α β) p q =
      measurePolyInner (jacobiMeasure α (β - 2)) ((X - C (-1)) ^ 2 * p) q := by
  rw [jacobiMeasure_eq_quadModMeasure α β, measurePolyInner_quadModMeasure]

/-- Exact diagonal recurrence coefficient bridge:
`monicBeta (jacobiMeasure α β) (monicJacobiPoly α β) n = orthonormalJacobiRecB α β n`. -/
theorem monicBeta_jacobiMeasure_eq_orthonormal {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    monicBeta (jacobiMeasure α β) (monicJacobiPoly α β) n = orthonormalJacobiRecB α β n := by
  have hnorm1 : measurePolyNormSq (jacobiMeasure α β) (orthonormalJacobiPoly α β n) = 1 := by
    rw [measurePolyNormSq_def]
    simpa [sq] using integral_orthonormalJacobiPoly_mul_jacobiMeasure hα hβ n n
  rw [orthonormalJacobiPoly_eq_C_mul_monicJacobiPoly hα hβ n, measurePolyNormSq_C_mul] at hnorm1
  have hrecB : orthonormalJacobiRecB α β n =
      measurePolyInner (jacobiMeasure α β) (X * orthonormalJacobiPoly α β n)
        (orthonormalJacobiPoly α β n) := by
    rw [orthonormalJacobiRecB_def, measurePolyInner_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [sq]; ring
  rw [orthonormalJacobiPoly_eq_C_mul_monicJacobiPoly hα hβ n, mul_left_comm,
    measurePolyInner_C_mul_left, measurePolyInner_C_mul_right] at hrecB
  have hinv : (orthonormalJacobiPoly α β n).leadingCoeff ^ 2 =
      (measurePolyNormSq (jacobiMeasure α β) (monicJacobiPoly α β n))⁻¹ :=
    eq_inv_of_mul_eq_one_left hnorm1
  rw [monicBeta_def, hrecB, div_eq_mul_inv, ← hinv]
  ring

/-- Degree-zero diagonal recurrence coefficient of `monicJacobiPoly α β`. -/
theorem monicBeta_jacobiMeasure_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    monicBeta (jacobiMeasure α β) (monicJacobiPoly α β) 0 = (β - α) / (α + β + 2) := by
  rw [monicBeta_jacobiMeasure_eq_orthonormal hα hβ 0, orthonormalJacobiRecB_zero hα hβ]

/-- Explicit diagonal recurrence coefficient of `monicJacobiPoly α β` for `1 ≤ n`. -/
theorem monicBeta_jacobiMeasure_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 1 ≤ n) :
    monicBeta (jacobiMeasure α β) (monicJacobiPoly α β) n =
      (β ^ 2 - α ^ 2) / ((2 * (n : ℝ) + α + β) * (2 * (n : ℝ) + α + β + 2)) := by
  rw [monicBeta_jacobiMeasure_eq_orthonormal hα hβ n, orthonormalJacobiRecB_eq hα hβ hn]

/-- Explicit subdiagonal recurrence coefficient of `monicJacobiPoly α β` for `1 ≤ n` when
`2 * n + α + β - 1 ≠ 0` (automatic for `2 ≤ n` or `-1 < α, 1 < β`). -/
theorem monicGamma_jacobiMeasure_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 1 ≤ n)
    (hd : 2 * (n : ℝ) + α + β - 1 ≠ 0) :
    monicGamma (jacobiMeasure α β) (monicJacobiPoly α β) n =
      4 * (n : ℝ) * (α + (n : ℝ)) * (β + (n : ℝ)) * (α + β + (n : ℝ)) /
        ((2 * (n : ℝ) + α + β - 1) * (2 * (n : ℝ) + α + β) ^ 2 *
          (2 * (n : ℝ) + α + β + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hd_cast : 2 * (m : ℝ) + α + β + 1 ≠ 0 := by
    push_cast at hd; exact fun h ↦ hd (by linarith)
  have hm_reg : m ≠ 0 ∨ α + β + 1 ≠ 0 := by
    rcases eq_or_ne m 0 with rfl | hm0
    · right; simp only [Nat.cast_zero, mul_zero, zero_add] at hd_cast; exact hd_cast
    · exact Or.inl hm0
  rw [monicGamma_def, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel,
    measurePolyNormSq_monicJacobiPoly_eq hα hβ (m + 1) (Or.inl (Nat.succ_ne_zero m)),
    measurePolyNormSq_monicJacobiPoly_eq hα hβ m hm_reg]
  have hfac : (((m + 1)! : ℕ) : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hΓα : Real.Gamma (((m + 1 : ℕ) : ℝ) + α + 1) =
      ((m : ℝ) + α + 1) * Real.Gamma ((m : ℝ) + α + 1) := by
    rw [show ((m + 1 : ℕ) : ℝ) + α + 1 = ((m : ℝ) + α + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one (by linarith)]
  have hΓβ : Real.Gamma (((m + 1 : ℕ) : ℝ) + β + 1) =
      ((m : ℝ) + β + 1) * Real.Gamma ((m : ℝ) + β + 1) := by
    rw [show ((m + 1 : ℕ) : ℝ) + β + 1 = ((m : ℝ) + β + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one (by linarith)]
  have hmab_ne : (m : ℝ) + α + β + 1 ≠ 0 := by
    rcases hm_reg with hm0 | hne
    · have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm0
      linarith
    · rcases eq_or_ne m 0 with rfl | hm0
      · simpa using hne
      · have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm0
        linarith
  have hΓs : Real.Gamma (((m + 1 : ℕ) : ℝ) + α + β + 1) =
      ((m : ℝ) + α + β + 1) * Real.Gamma ((m : ℝ) + α + β + 1) := by
    rw [show ((m + 1 : ℕ) : ℝ) + α + β + 1 = ((m : ℝ) + α + β + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one hmab_ne]
  have hΓ2_1 : Real.Gamma (2 * ((m + 1 : ℕ) : ℝ) + α + β + 1) =
      (2 * (m : ℝ) + α + β + 2) * (2 * (m : ℝ) + α + β + 1) *
        Real.Gamma (2 * (m : ℝ) + α + β + 1) := by
    have h1 := Real.Gamma_add_one hd_cast
    have h2 := Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m] :
      (2 * (m : ℝ) + α + β + 1) + 1 ≠ 0)
    rw [show 2 * ((m + 1 : ℕ) : ℝ) + α + β + 1 = (2 * (m : ℝ) + α + β + 1) + 1 + 1 by
      push_cast; ring, h2, h1]
    ring
  have hpow : (2 : ℝ) ^ (2 * ((m + 1 : ℕ) : ℝ) + α + β + 1) =
      4 * (2 : ℝ) ^ (2 * (m : ℝ) + α + β + 1) := by
    rw [show 2 * ((m + 1 : ℕ) : ℝ) + α + β + 1 = (2 * (m : ℝ) + α + β + 1) + 2 by
      push_cast; ring, Real.rpow_add two_pos, Real.rpow_two]
    ring
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hΓα0 : Real.Gamma ((m : ℝ) + α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓβ0 : Real.Gamma ((m : ℝ) + β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓs0 : Real.Gamma ((m : ℝ) + α + β + 1) ≠ 0 :=
    gamma_pos_or_ne_zero (by linarith) hmab_ne
  have hΓ20 : Real.Gamma (2 * (m : ℝ) + α + β + 1) ≠ 0 :=
    gamma_pos_or_ne_zero (by linarith) hd_cast
  have h2pow : (2 : ℝ) ^ (2 * (m : ℝ) + α + β + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hd2 : 2 * (m : ℝ) + α + β + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd3 : 2 * (m : ℝ) + α + β + 3 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [hfac, hΓα, hΓβ, hΓs, hΓ2_1, hpow]
  push_cast
  rw [show 2 * ((m : ℝ) + 1) + α + β + 1 = 2 * (m : ℝ) + α + β + 3 by ring,
    show 2 * ((m : ℝ) + 1) + α + β - 1 = 2 * (m : ℝ) + α + β + 1 by ring,
    show 2 * ((m : ℝ) + 1) + α + β = 2 * (m : ℝ) + α + β + 2 by ring]
  field_simp [hmf, hΓα0, hΓβ0, hΓs0, hΓ20, h2pow, hd_cast, hd2, hd3]
  ring

private lemma jacobi_doubleGeronimus_setup {α β : ℝ} (hα : -1 < α) (hβ : 1 < β) :
    IsMonicOrthogonalSeq (jacobiMeasure α β) (monicJacobiPoly α β) ∧
      IsMonicOrthogonalSeq (jacobiMeasure α (β - 2)) (monicJacobiPoly α (β - 2)) ∧
      ∀ p q : ℝ[X],
        measurePolyInner (jacobiMeasure α β) p q =
          measurePolyInner (jacobiMeasure α (β - 2)) ((X - C (-1 : ℝ)) ^ 2 * p) q :=
  ⟨isMonicOrthogonalSeq_jacobiMeasure hα (by linarith),
    isMonicOrthogonalSeq_jacobiMeasure hα (by linarith),
    measurePolyInner_jacobiMeasure_eq_beta_sub_two α β⟩

/-- Explicit double Geronimus connection coefficient `B_n` for Jacobi `(α, β)` vs `(α, β - 2)`,
valid for all `1 ≤ n`, `-1 < α`, and `1 < β` (all denominators strictly positive). -/
theorem geronimusB_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : 1 < β) {n : ℕ} (hn : 1 ≤ n) :
    geronimusB (jacobiMeasure α β) (monicJacobiPoly α β) (monicJacobiPoly α (β - 2)) n =
      4 * (n : ℝ) * (α + (n : ℝ)) /
        ((2 * (n : ℝ) + α + β - 2) * (2 * (n : ℝ) + α + β)) := by
  have hβ0 : -1 < β := by linarith
  have hβ2 : -1 < β - 2 := by linarith
  obtain ⟨hP, hPgg, hquad⟩ := jacobi_doubleGeronimus_setup hα hβ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    have hstep := monicBeta_sub_eq_sigmaDiagGG hP hPgg hquad 0
    rw [sigmaDiagGG_def, geronimusB_zero] at hstep
    have hB1 :
        geronimusB (jacobiMeasure α β) (monicJacobiPoly α β) (monicJacobiPoly α (β - 2)) 1 =
          monicBeta (jacobiMeasure α β) (monicJacobiPoly α β) 0 -
            monicBeta (jacobiMeasure α (β - 2)) (monicJacobiPoly α (β - 2)) 0 := by
      linarith
    rw [zero_add, hB1, monicBeta_jacobiMeasure_zero hα hβ0, monicBeta_jacobiMeasure_zero hα hβ2]
    push_cast
    have h0 : α + β ≠ 0 := by linarith
    have h2 : α + β + 2 ≠ 0 := by linarith
    rw [show α + (β - 2) + 2 = α + β by ring,
      show 2 * (1 : ℝ) + α + β - 2 = α + β by ring,
      show 2 * (1 : ℝ) + α + β = α + β + 2 by ring]
    field_simp [h0, h2]
    ring
  | succ m ih =>
    have hstep := monicBeta_sub_eq_sigmaDiagGG hP hPgg hquad (m + 1)
    rw [sigmaDiagGG_def] at hstep
    have hB_succ :
        geronimusB (jacobiMeasure α β) (monicJacobiPoly α β) (monicJacobiPoly α (β - 2))
            (m + 1 + 1) =
          geronimusB (jacobiMeasure α β) (monicJacobiPoly α β) (monicJacobiPoly α (β - 2))
              (m + 1) +
            monicBeta (jacobiMeasure α β) (monicJacobiPoly α β) (m + 1) -
            monicBeta (jacobiMeasure α (β - 2)) (monicJacobiPoly α (β - 2)) (m + 1) := by
      linarith
    rw [hB_succ, ih (Nat.succ_pos m), monicBeta_jacobiMeasure_eq hα hβ0 (Nat.succ_pos m),
      monicBeta_jacobiMeasure_eq hα hβ2 (Nat.succ_pos m)]
    push_cast
    set u : ℝ := 2 * ((m : ℝ) + 1) + α + β
    have hu2 : 0 < u - 2 := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hu0 : 0 < u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hup : 0 < u + 2 := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [show 2 * ((m : ℝ) + 1) + α + (β - 2) = u - 2 by dsimp [u]; ring,
      show u - 2 + 2 = u by ring,
      show 2 * ((m : ℝ) + 1 + 1) + α + β - 2 = u by dsimp [u]; ring,
      show 2 * ((m : ℝ) + 1 + 1) + α + β = u + 2 by dsimp [u]; ring]
    field_simp [hu2.ne', hu0.ne', hup.ne']
    dsimp [u]; ring

/-- Explicit double Geronimus connection coefficient `C_n` for Jacobi `(α, β)` vs `(α, β - 2)`,
valid for all `2 ≤ n`, `-1 < α`, and `1 < β` (all denominators strictly positive). -/
theorem geronimusC_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : 1 < β) {n : ℕ} (hn : 2 ≤ n) :
    geronimusC (jacobiMeasure α β) (monicJacobiPoly α β) (monicJacobiPoly α (β - 2)) n =
      4 * (n : ℝ) * ((n : ℝ) - 1) * (α + (n : ℝ)) * (α + (n : ℝ) - 1) /
        ((2 * (n : ℝ) + α + β - 3) * (2 * (n : ℝ) + α + β - 2) ^ 2 *
          (2 * (n : ℝ) + α + β - 1)) := by
  have hβ0 : -1 < β := by linarith
  have hβ2 : -1 < β - 2 := by linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨hP, hPgg, hquad⟩ := jacobi_doubleGeronimus_setup hα hβ
  have hnorm := geronimus_normSq_eq hP hPgg hquad (show 2 ≤ m + 2 by omega)
  rw [show m + 2 - 2 = m by omega] at hnorm
  have hC :
      geronimusC (jacobiMeasure α β) (monicJacobiPoly α β) (monicJacobiPoly α (β - 2)) (m + 2) =
        measurePolyNormSq (jacobiMeasure α (β - 2)) (monicJacobiPoly α (β - 2) (m + 2)) /
          measurePolyNormSq (jacobiMeasure α β) (monicJacobiPoly α β m) := by
    exact eq_div_of_mul_eq (hP.normSq_ne_zero m) hnorm.symm
  have hm_reg : m ≠ 0 ∨ α + β + 1 ≠ 0 := Or.inr (by linarith)
  rw [hC, measurePolyNormSq_monicJacobiPoly_eq hα hβ2 (m + 2) (Or.inl (Nat.succ_ne_zero (m + 1))),
    measurePolyNormSq_monicJacobiPoly_eq hα hβ0 m hm_reg]
  have hfac : (((m + 2)! : ℕ) : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hΓα : Real.Gamma (((m + 2 : ℕ) : ℝ) + α + 1) =
      ((m : ℝ) + α + 2) * ((m : ℝ) + α + 1) * Real.Gamma ((m : ℝ) + α + 1) := by
    have h1 := Real.Gamma_add_one (by linarith : (m : ℝ) + α + 1 ≠ 0)
    have h2 := Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m] :
      ((m : ℝ) + α + 1) + 1 ≠ 0)
    rw [show ((m + 2 : ℕ) : ℝ) + α + 1 = ((m : ℝ) + α + 1) + 1 + 1 by push_cast; ring, h2, h1]
    ring
  have hΓβ : Real.Gamma (((m + 2 : ℕ) : ℝ) + (β - 2) + 1) = Real.Gamma ((m : ℝ) + β + 1) := by
    congr 1; push_cast; ring
  have hΓs : Real.Gamma (((m + 2 : ℕ) : ℝ) + α + (β - 2) + 1) =
      Real.Gamma ((m : ℝ) + α + β + 1) := by
    congr 1; push_cast; ring
  have hΓ2 : Real.Gamma (2 * ((m + 2 : ℕ) : ℝ) + α + (β - 2) + 1) =
      (2 * (m : ℝ) + α + β + 2) * (2 * (m : ℝ) + α + β + 1) *
        Real.Gamma (2 * (m : ℝ) + α + β + 1) := by
    have h1 := Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m] :
      2 * (m : ℝ) + α + β + 1 ≠ 0)
    have h2 := Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m] :
      (2 * (m : ℝ) + α + β + 1) + 1 ≠ 0)
    rw [show 2 * ((m + 2 : ℕ) : ℝ) + α + (β - 2) + 1 = (2 * (m : ℝ) + α + β + 1) + 1 + 1 by
      push_cast; ring, h2, h1]
    ring
  have hpow : (2 : ℝ) ^ (2 * ((m + 2 : ℕ) : ℝ) + α + (β - 2) + 1) =
      4 * (2 : ℝ) ^ (2 * (m : ℝ) + α + β + 1) := by
    rw [show 2 * ((m + 2 : ℕ) : ℝ) + α + (β - 2) + 1 = (2 * (m : ℝ) + α + β + 1) + 2 by
      push_cast; ring, Real.rpow_add two_pos, Real.rpow_two]
    ring
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hΓα0 : Real.Gamma ((m : ℝ) + α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓβ0 : Real.Gamma ((m : ℝ) + β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓs0 : Real.Gamma ((m : ℝ) + α + β + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
  have hΓ20 : Real.Gamma (2 * (m : ℝ) + α + β + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
  have h2pow : (2 : ℝ) ^ (2 * (m : ℝ) + α + β + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have d1 : 2 * (m : ℝ) + α + β + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have d2 : 2 * (m : ℝ) + α + β + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have d3 : 2 * (m : ℝ) + α + β + 3 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [hfac, hΓα, hΓβ, hΓs, hΓ2, hpow]
  push_cast
  rw [show 2 * ((m : ℝ) + 2) + α + (β - 2) + 1 = 2 * (m : ℝ) + α + β + 3 by ring,
    show 2 * ((m : ℝ) + 2) + α + β - 3 = 2 * (m : ℝ) + α + β + 1 by ring,
    show 2 * ((m : ℝ) + 2) + α + β - 2 = 2 * (m : ℝ) + α + β + 2 by ring,
    show 2 * ((m : ℝ) + 2) + α + β - 1 = 2 * (m : ℝ) + α + β + 3 by ring]
  field_simp [hmf, hΓα0, hΓβ0, hΓs0, hΓ20, h2pow, d1, d2, d3]
  ring

/-- **Jacobi specialization 1 (`n = 1` exact formula)**: two-term expansion of
`P_1^{(α, β - 2)}` in `{P_k^{(α, β)}}`, valid unconditionally for `-1 < α` and `1 < β`. -/
theorem monicJacobiPoly_beta_sub_two_one {α β : ℝ} (hα : -1 < α) (hβ : 1 < β) :
    monicJacobiPoly α (β - 2) 1 =
      monicJacobiPoly α β 1 +
        C (4 * (α + 1) / ((α + β) * (α + β + 2))) * monicJacobiPoly α β 0 := by
  have hP := isMonicOrthogonalSeq_jacobiMeasure hα (by linarith : -1 < β)
  have hPgg := isMonicOrthogonalSeq_jacobiMeasure hα (by linarith : -1 < β - 2)
  have hquad := measurePolyInner_jacobiMeasure_eq_beta_sub_two α β
  have h := geronimus_three_term_expansion hP hPgg hquad 1
  rw [geronimusC_one, map_zero, zero_mul, add_zero, geronimusB_jacobiMeasure hα hβ le_rfl] at h
  rw [h]
  congr 2
  push_cast
  ring_nf

/-- Three-term expansion of the shifted monic Jacobi polynomial `monicJacobiPoly α (β - 2) n` in
terms of `{monicJacobiPoly α β k}` for all `2 ≤ n`, `-1 < α`, and `1 < β` (with all denominators
strictly positive). -/
theorem monicJacobiPoly_beta_sub_two_expansion {α β : ℝ} (hα : -1 < α) (hβ : 1 < β) {n : ℕ}
    (hn : 2 ≤ n) :
    monicJacobiPoly α (β - 2) n =
      monicJacobiPoly α β n +
        C (4 * (n : ℝ) * (α + (n : ℝ)) /
            ((2 * (n : ℝ) + α + β - 2) * (2 * (n : ℝ) + α + β))) *
          monicJacobiPoly α β (n - 1) +
        C (4 * (n : ℝ) * ((n : ℝ) - 1) * (α + (n : ℝ)) * (α + (n : ℝ) - 1) /
            ((2 * (n : ℝ) + α + β - 3) * (2 * (n : ℝ) + α + β - 2) ^ 2 *
              (2 * (n : ℝ) + α + β - 1))) *
          monicJacobiPoly α β (n - 2) := by
  have hP := isMonicOrthogonalSeq_jacobiMeasure hα (by linarith : -1 < β)
  have hPgg := isMonicOrthogonalSeq_jacobiMeasure hα (by linarith : -1 < β - 2)
  have hquad := measurePolyInner_jacobiMeasure_eq_beta_sub_two α β
  rw [geronimus_three_term_expansion hP hPgg hquad n,
    geronimusB_jacobiMeasure hα hβ (by omega : 1 ≤ n), geronimusC_jacobiMeasure hα hβ hn]

/-- **Jacobi specialization 2 (`n = 0` exact formula)**: three-term multiplication formula for
`X * P_0^{(α, β - 2)}` valid unconditionally for `-1 < α` and `1 < β`. -/
theorem X_mul_monicJacobiPoly_beta_sub_two_zero {α β : ℝ} (hα : -1 < α) (hβ : 1 < β) :
    X * monicJacobiPoly α (β - 2) 0 =
      monicJacobiPoly α (β - 2) 1 +
        C ((β - α - 2) / (α + β)) * monicJacobiPoly α (β - 2) 0 := by
  have hPgg := isMonicOrthogonalSeq_jacobiMeasure hα (by linarith : -1 < β - 2)
  have h := hPgg.three_term_recurrence 0
  rw [monicBeta_jacobiMeasure_zero hα (by linarith : -1 < β - 2), monicGamma_zero, map_zero,
    zero_mul, add_zero] at h
  rw [h, show β - 2 - α = β - α - 2 by ring, show α + (β - 2) + 2 = α + β by ring]

/-- **Jacobi specialization 2 (`n = 1` exact formula)**: three-term multiplication formula for
`X * P_1^{(α, β - 2)}` valid unconditionally for `-1 < α` and `1 < β` (even when `α + β = 1`).
-/
theorem X_mul_monicJacobiPoly_beta_sub_two_one {α β : ℝ} (hα : -1 < α) (hβ : 1 < β) :
    X * monicJacobiPoly α (β - 2) 1 =
      monicJacobiPoly α (β - 2) 2 +
        C (((β - 2) ^ 2 - α ^ 2) / ((α + β) * (α + β + 2))) * monicJacobiPoly α (β - 2) 1 +
        C (4 * (α + 1) * (β - 1) / ((α + β) ^ 2 * (α + β + 1))) *
          monicJacobiPoly α (β - 2) 0 := by
  have hβ2 : -1 < β - 2 := by linarith
  have hPgg := isMonicOrthogonalSeq_jacobiMeasure hα hβ2
  have h := hPgg.three_term_recurrence 1
  rw [monicBeta_jacobiMeasure_eq hα hβ2 le_rfl] at h
  have hγ : monicGamma (jacobiMeasure α (β - 2)) (monicJacobiPoly α (β - 2)) 1 =
      4 * (α + 1) * (β - 1) / ((α + β) ^ 2 * (α + β + 1)) := by
    rw [monicGamma_def, ite_eq_right one_ne_zero, Nat.sub_self,
      measurePolyNormSq_monicJacobiPoly, measurePolyNormSq_monicJacobiPoly]
    simp only [jacobiPoly_zero, coeff_one, jacobiNormSq_def]
    have h0 : jacobiNormSq α (β - 2) 0 =
        2 ^ (α + (β - 2) + 1) * ProbabilityTheory.beta (α + 1) ((β - 2) + 1) :=
      jacobiNormSq_zero_eq hα hβ2
    have h1 : jacobiNormSq α (β - 2) 1 =
        2 ^ (α + (β - 2) + 1) / (2 * ((1 : ℕ) : ℝ) + α + (β - 2) + 1) *
          (Real.Gamma (((1 : ℕ) : ℝ) + α + 1) * Real.Gamma (((1 : ℕ) : ℝ) + (β - 2) + 1) /
            (Real.Gamma (((1 : ℕ) : ℝ) + α + (β - 2) + 1) * (1 ! : ℝ))) :=
      jacobiNormSq_eq hα hβ2 1 (Or.inl one_ne_zero)
    rw [jacobiNormSq_def] at h0 h1
    rw [show ∫ x in (-1 : ℝ)..1, jacobiWeight α (β - 2) x * eval x 1 ^ 2 =
        ∫ x in (-1 : ℝ)..1, jacobiWeight α (β - 2) x * eval x (jacobiPoly ℝ α (β - 2) 0) ^ 2 by
      simp]
    rw [h0, h1, ProbabilityTheory.beta, coeff_jacobiPoly_self]
    have hΓα : Real.Gamma (((1 : ℕ) : ℝ) + α + 1) = (α + 1) * Real.Gamma (α + 1) := by
      rw [show ((1 : ℕ) : ℝ) + α + 1 = (α + 1) + 1 by norm_num; ring,
        Real.Gamma_add_one (by linarith)]
    have hΓβ : Real.Gamma (((1 : ℕ) : ℝ) + (β - 2) + 1) = (β - 1) * Real.Gamma (β - 2 + 1) := by
      rw [show ((1 : ℕ) : ℝ) + (β - 2) + 1 = (β - 2 + 1) + 1 by norm_num; ring,
        Real.Gamma_add_one (by linarith)]
      ring_nf
    have hΓs : Real.Gamma (((1 : ℕ) : ℝ) + α + (β - 2) + 1) =
        Real.Gamma (α + 1 + (β - 2 + 1)) := by
      congr 1; norm_num; ring
    have hch : Ring.choose (α + (β - 2) + 2 * (1 : ℕ)) 1 = α + β := by
      simp only [Nat.cast_one, Ring.choose_one_right]; ring
    have h2pow : (2 : ℝ) ^ (α + (β - 2) + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hΓα0 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓβ0 : Real.Gamma (β - 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓs0 : Real.Gamma (α + 1 + (β - 2 + 1)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hΓα, hΓβ, hΓs, hch]
    push_cast
    rw [show 2 * (1 : ℝ) + α + (β - 2) + 1 = α + β + 1 by ring]
    field_simp [h2pow, hΓα0, hΓβ0, hΓs0, (by linarith : α + β ≠ 0),
      (by linarith : α + β + 1 ≠ 0)]
    ring
  rw [h, hγ]
  congr 2
  push_cast
  ring_nf

/-- Three-term multiplication recurrence for `monicJacobiPoly α (β - 2)` valid for all `1 ≤ n`,
`-1 < α`, and `1 < β` whenever `2 * n + α + β - 3 ≠ 0`. -/
theorem X_mul_monicJacobiPoly_beta_sub_two {α β : ℝ} (hα : -1 < α) (hβ : 1 < β) {n : ℕ}
    (hn : 1 ≤ n) (hd : 2 * (n : ℝ) + α + β - 3 ≠ 0) :
    X * monicJacobiPoly α (β - 2) n =
      monicJacobiPoly α (β - 2) (n + 1) +
        C (((β - 2) ^ 2 - α ^ 2) /
            ((2 * (n : ℝ) + α + β - 2) * (2 * (n : ℝ) + α + β))) *
          monicJacobiPoly α (β - 2) n +
        C (4 * (n : ℝ) * (α + (n : ℝ)) * ((n : ℝ) + β - 2) * ((n : ℝ) + α + β - 2) /
            ((2 * (n : ℝ) + α + β - 3) * (2 * (n : ℝ) + α + β - 2) ^ 2 *
              (2 * (n : ℝ) + α + β - 1))) *
          monicJacobiPoly α (β - 2) (n - 1) := by
  have hβ2 : -1 < β - 2 := by linarith
  have hPgg := isMonicOrthogonalSeq_jacobiMeasure hα hβ2
  have h := hPgg.three_term_recurrence n
  have hd' : 2 * (n : ℝ) + α + (β - 2) - 1 ≠ 0 := by
    intro h0; exact hd (by linarith)
  rw [monicBeta_jacobiMeasure_eq hα hβ2 hn, monicGamma_jacobiMeasure_eq hα hβ2 hn hd'] at h
  rw [h]
  congr 1
  · congr 1
    congr 2
    ring
  · congr 2
    ring

/-- **Jacobi specialization 2 (`2 ≤ n` variant)**: three-term recurrence for
`monicJacobiPoly α (β - 2)` holding unconditionally for all `2 ≤ n`, `-1 < α`, and `1 < β`. -/
theorem X_mul_monicJacobiPoly_beta_sub_two_of_ge_two {α β : ℝ} (hα : -1 < α) (hβ : 1 < β)
    {n : ℕ} (hn : 2 ≤ n) :
    X * monicJacobiPoly α (β - 2) n =
      monicJacobiPoly α (β - 2) (n + 1) +
        C (((β - 2) ^ 2 - α ^ 2) /
            ((2 * (n : ℝ) + α + β - 2) * (2 * (n : ℝ) + α + β))) *
          monicJacobiPoly α (β - 2) n +
        C (4 * (n : ℝ) * (α + (n : ℝ)) * ((n : ℝ) + β - 2) * ((n : ℝ) + α + β - 2) /
            ((2 * (n : ℝ) + α + β - 3) * (2 * (n : ℝ) + α + β - 2) ^ 2 *
              (2 * (n : ℝ) + α + β - 1))) *
          monicJacobiPoly α (β - 2) (n - 1) :=
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  X_mul_monicJacobiPoly_beta_sub_two hα hβ (by omega) (by linarith)

/-- **Jacobi specialization 3 (`n = 0` exact formula)**: connection expansion of `(1 + X) ^ 2 * 1`
in `{P_k^{(α, β - 2)}}` valid unconditionally for `-1 < α` and `1 < β` (even when `α + β = 1`).
-/
theorem one_add_X_sq_mul_monicJacobiPoly_zero {α β : ℝ} (hα : -1 < α) (hβ : 1 < β) :
    (1 + X) ^ 2 * monicJacobiPoly α β 0 =
      monicJacobiPoly α (β - 2) 2 +
        C (4 * β * (α + β) / ((α + β) * (α + β + 2))) * monicJacobiPoly α (β - 2) 1 +
        C (4 * (β - 1) * β / ((α + β) * (α + β + 1))) * monicJacobiPoly α (β - 2) 0 := by
  have hβ0 : -1 < β := by linarith
  have hβ2 : -1 < β - 2 := by linarith
  obtain ⟨hP, hPgg, hquad⟩ := jacobi_doubleGeronimus_setup hα hβ
  have hconn := quad_mul_std_eq_doubleGeronimus hP hPgg hquad 0
  rw [show X - C (-1 : ℝ) = 1 + X by rw [map_neg, map_one]; ring] at hconn
  have h1 :
      geronimusB (jacobiMeasure α β) (monicJacobiPoly α β) (monicJacobiPoly α (β - 2)) 1 *
          measurePolyNormSq (jacobiMeasure α β) (monicJacobiPoly α β 0) /
          measurePolyNormSq (jacobiMeasure α (β - 2)) (monicJacobiPoly α (β - 2) 1) =
        4 * β * (α + β) / ((α + β) * (α + β + 2)) := by
    rw [geronimusB_jacobiMeasure hα hβ le_rfl, measurePolyNormSq_monicJacobiPoly,
      measurePolyNormSq_monicJacobiPoly]
    simp only [Nat.cast_one, jacobiPoly_zero, coeff_one, jacobiNormSq_def]
    have h0 : jacobiNormSq α β 0 =
        2 ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1) :=
      jacobiNormSq_zero_eq hα hβ0
    have h1' : jacobiNormSq α (β - 2) 1 =
        2 ^ (α + (β - 2) + 1) / (2 * ((1 : ℕ) : ℝ) + α + (β - 2) + 1) *
          (Real.Gamma (((1 : ℕ) : ℝ) + α + 1) * Real.Gamma (((1 : ℕ) : ℝ) + (β - 2) + 1) /
            (Real.Gamma (((1 : ℕ) : ℝ) + α + (β - 2) + 1) * (1 ! : ℝ))) :=
      jacobiNormSq_eq hα hβ2 1 (Or.inl one_ne_zero)
    rw [jacobiNormSq_def] at h0 h1'
    rw [show ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * eval x 1 ^ 2 =
        ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * eval x (jacobiPoly ℝ α β 0) ^ 2 by simp]
    rw [h0, h1', ProbabilityTheory.beta, coeff_jacobiPoly_self]
    have hΓα : Real.Gamma (((1 : ℕ) : ℝ) + α + 1) = (α + 1) * Real.Gamma (α + 1) := by
      rw [show ((1 : ℕ) : ℝ) + α + 1 = (α + 1) + 1 by norm_num; ring,
        Real.Gamma_add_one (by linarith)]
    have hΓβ0 : Real.Gamma (β + 1) = β * Real.Gamma β := Real.Gamma_add_one (by linarith)
    have hΓβ1 : Real.Gamma (((1 : ℕ) : ℝ) + (β - 2) + 1) = Real.Gamma β := by
      congr 1; norm_num; ring
    have hΓs0 : Real.Gamma (α + 1 + (β + 1)) =
        (α + β + 1) * (α + β) * Real.Gamma (α + β) := by
      have ha1 := Real.Gamma_add_one (by linarith : α + β ≠ 0)
      have ha2 := Real.Gamma_add_one (by linarith : α + β + 1 ≠ 0)
      rw [show α + 1 + (β + 1) = (α + β + 1) + 1 by ring, ha2, ha1]
      ring
    have hΓs1 : Real.Gamma (((1 : ℕ) : ℝ) + α + (β - 2) + 1) = Real.Gamma (α + β) := by
      congr 1; norm_num; ring
    have hch : Ring.choose (α + (β - 2) + 2 * (1 : ℕ)) 1 = α + β := by
      simp only [Nat.cast_one, Ring.choose_one_right]; ring
    have h2pow : (2 : ℝ) ^ (α + β + 1) = 4 * (2 : ℝ) ^ (α + (β - 2) + 1) := by
      rw [show α + β + 1 = (α + (β - 2) + 1) + 2 by ring, Real.rpow_add two_pos, Real.rpow_two]
      ring
    have h2ne : (2 : ℝ) ^ (α + (β - 2) + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hΓαn : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓβn : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓsn : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hΓα, hΓβ0, hΓβ1, hΓs0, hΓs1, hch, h2pow]
    push_cast
    rw [show 2 * (1 : ℝ) + α + β - 2 = α + β by ring,
      show 2 * (1 : ℝ) + α + β = α + β + 2 by ring,
      show 2 * (1 : ℝ) + α + (β - 2) + 1 = α + β + 1 by ring]
    field_simp [h2ne, hΓαn, hΓβn, hΓsn, (by linarith : α + β ≠ 0),
      (by linarith : α + β + 1 ≠ 0), (by linarith : α + β + 2 ≠ 0),
      (by linarith : α + 1 ≠ 0)]
    norm_num
  have h0_coeff :
      measurePolyNormSq (jacobiMeasure α β) (monicJacobiPoly α β 0) /
          measurePolyNormSq (jacobiMeasure α (β - 2)) (monicJacobiPoly α (β - 2) 0) =
        4 * (β - 1) * β / ((α + β) * (α + β + 1)) := by
    rw [measurePolyNormSq_monicJacobiPoly, measurePolyNormSq_monicJacobiPoly]
    simp only [jacobiPoly_zero, coeff_one, jacobiNormSq_def]
    have h0a : jacobiNormSq α β 0 =
        2 ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1) :=
      jacobiNormSq_zero_eq hα hβ0
    have h0b : jacobiNormSq α (β - 2) 0 =
        2 ^ (α + (β - 2) + 1) * ProbabilityTheory.beta (α + 1) ((β - 2) + 1) :=
      jacobiNormSq_zero_eq hα hβ2
    rw [jacobiNormSq_def] at h0a h0b
    rw [show ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * eval x 1 ^ 2 =
        ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * eval x (jacobiPoly ℝ α β 0) ^ 2 by simp,
      show ∫ x in (-1 : ℝ)..1, jacobiWeight α (β - 2) x * eval x 1 ^ 2 =
        ∫ x in (-1 : ℝ)..1, jacobiWeight α (β - 2) x * eval x (jacobiPoly ℝ α (β - 2) 0) ^ 2 by
        simp]
    rw [h0a, h0b, ProbabilityTheory.beta, ProbabilityTheory.beta]
    have hΓβ : Real.Gamma (β + 1) = β * (β - 1) * Real.Gamma (β - 2 + 1) := by
      have h1 := Real.Gamma_add_one (by linarith : β - 2 + 1 ≠ 0)
      have h2 := Real.Gamma_add_one (by linarith : β - 2 + 1 + 1 ≠ 0)
      rw [show β + 1 = (β - 2 + 1) + 1 + 1 by ring, h2, h1]
      ring
    have hΓs : Real.Gamma (α + 1 + (β + 1)) =
        (α + β + 1) * (α + β) * Real.Gamma (α + 1 + (β - 2 + 1)) := by
      have ha1 := Real.Gamma_add_one (by linarith : α + β ≠ 0)
      have ha2 := Real.Gamma_add_one (by linarith : α + β + 1 ≠ 0)
      rw [show α + 1 + (β + 1) = (α + β + 1) + 1 by ring,
        show α + 1 + (β - 2 + 1) = α + β by ring, ha2, ha1]
      ring
    have h2pow : (2 : ℝ) ^ (α + β + 1) = 4 * (2 : ℝ) ^ (α + (β - 2) + 1) := by
      rw [show α + β + 1 = (α + (β - 2) + 1) + 2 by ring, Real.rpow_add two_pos, Real.rpow_two]
      ring
    have h2ne : (2 : ℝ) ^ (α + (β - 2) + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hΓαn : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓβn : Real.Gamma (β - 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓsn : Real.Gamma (α + 1 + (β - 2 + 1)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hΓβ, hΓs, h2pow]
    field_simp [h2ne, hΓαn, hΓβn, hΓsn, (by linarith : α + β ≠ 0),
      (by linarith : α + β + 1 ≠ 0)]
  rw [h1, h0_coeff] at hconn
  exact hconn

/-- Quadratic shift expansion of `(1 + X) ^ 2 * monicJacobiPoly α β n` in
`{monicJacobiPoly α (β - 2) k}` for all `n : ℕ`, `-1 < α`, and `1 < β` whenever
`2 * n + α + β - 1 ≠ 0`. -/
theorem one_add_X_sq_mul_monicJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : 1 < β) (n : ℕ)
    (hd : 2 * (n : ℝ) + α + β - 1 ≠ 0) :
    (1 + X) ^ 2 * monicJacobiPoly α β n =
      monicJacobiPoly α (β - 2) (n + 2) +
        C (4 * ((n : ℝ) + β) * ((n : ℝ) + α + β) /
            ((2 * (n : ℝ) + α + β) * (2 * (n : ℝ) + α + β + 2))) *
          monicJacobiPoly α (β - 2) (n + 1) +
        C (4 * ((n : ℝ) + β - 1) * ((n : ℝ) + β) * ((n : ℝ) + α + β - 1) * ((n : ℝ) + α + β) /
            ((2 * (n : ℝ) + α + β - 1) * (2 * (n : ℝ) + α + β) ^ 2 *
              (2 * (n : ℝ) + α + β + 1))) *
          monicJacobiPoly α (β - 2) n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [one_add_X_sq_mul_monicJacobiPoly_zero hα hβ]
    push_cast at hd ⊢
    have h0 : α + β ≠ 0 := by linarith
    have h1 : α + β + 1 ≠ 0 := by linarith
    have h2 : α + β + 2 ≠ 0 := by linarith
    have hd0 : α + β - 1 ≠ 0 := by intro h; apply hd; linarith
    have hc1 : 4 * β * (α + β) / ((α + β) * (α + β + 2)) =
        4 * (0 + β) * (0 + α + β) / ((2 * 0 + α + β) * (2 * 0 + α + β + 2)) := by
      simp only [mul_zero, zero_add]
    have hc0 : 4 * (β - 1) * β / ((α + β) * (α + β + 1)) =
        4 * (0 + β - 1) * (0 + β) * (0 + α + β - 1) * (0 + α + β) /
          ((2 * 0 + α + β - 1) * (2 * 0 + α + β) ^ 2 * (2 * 0 + α + β + 1)) := by
      simp only [mul_zero, zero_add]
      field_simp [hd0, h0, h1]
    rw [hc1, hc0]
  · have hβ0 : -1 < β := by linarith
    have hβ2 : -1 < β - 2 := by linarith
    have hP := isMonicOrthogonalSeq_jacobiMeasure hα hβ0
    have hPgg := isMonicOrthogonalSeq_jacobiMeasure hα hβ2
    have hquad := measurePolyInner_jacobiMeasure_eq_beta_sub_two α β
    have hconn := quad_mul_std_eq_doubleGeronimus hP hPgg hquad n
    rw [show X - C (-1 : ℝ) = 1 + X by rw [map_neg, map_one]; ring] at hconn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hratio1 :
        geronimusB (jacobiMeasure α β) (monicJacobiPoly α β)
            (monicJacobiPoly α (β - 2)) (n + 1) *
            measurePolyNormSq (jacobiMeasure α β) (monicJacobiPoly α β n) /
            measurePolyNormSq (jacobiMeasure α (β - 2)) (monicJacobiPoly α (β - 2) (n + 1)) =
          4 * ((n : ℝ) + β) * ((n : ℝ) + α + β) /
            ((2 * (n : ℝ) + α + β) * (2 * (n : ℝ) + α + β + 2)) := by
      rw [geronimusB_jacobiMeasure hα hβ (Nat.succ_pos n),
        measurePolyNormSq_monicJacobiPoly_eq hα hβ0 n (Or.inl hn0),
        measurePolyNormSq_monicJacobiPoly_eq hα hβ2 (n + 1) (Or.inl (Nat.succ_ne_zero n))]
      have hfac : (((n + 1)! : ℕ) : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hΓα : Real.Gamma (((n + 1 : ℕ) : ℝ) + α + 1) =
          ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + α + 1) := by
        rw [show ((n + 1 : ℕ) : ℝ) + α + 1 = ((n : ℝ) + α + 1) + 1 by push_cast; ring,
          Real.Gamma_add_one (by linarith)]
      have hΓβ : Real.Gamma ((n : ℝ) + β + 1) =
          ((n : ℝ) + β) * Real.Gamma (((n + 1 : ℕ) : ℝ) + (β - 2) + 1) := by
        rw [show ((n + 1 : ℕ) : ℝ) + (β - 2) + 1 = (n : ℝ) + β by push_cast; ring,
          Real.Gamma_add_one (by linarith)]
      have hΓs : Real.Gamma ((n : ℝ) + α + β + 1) =
          ((n : ℝ) + α + β) * Real.Gamma (((n + 1 : ℕ) : ℝ) + α + (β - 2) + 1) := by
        rw [show ((n + 1 : ℕ) : ℝ) + α + (β - 2) + 1 = (n : ℝ) + α + β by push_cast; ring,
          Real.Gamma_add_one (by linarith)]
      have hΓ2 : Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) + α + (β - 2) + 1) =
          Real.Gamma (2 * (n : ℝ) + α + β + 1) := by
        congr 1; push_cast; ring
      have hpow : (2 : ℝ) ^ (2 * ((n + 1 : ℕ) : ℝ) + α + (β - 2) + 1) =
          (2 : ℝ) ^ (2 * (n : ℝ) + α + β + 1) := by
        congr 1; push_cast; ring
      have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hΓαn : Real.Gamma ((n : ℝ) + α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hΓβn : Real.Gamma ((n : ℝ) + β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hΓsn : Real.Gamma ((n : ℝ) + α + β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hΓ2n : Real.Gamma (2 * (n : ℝ) + α + β + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith)).ne'
      have h2pow : (2 : ℝ) ^ (2 * (n : ℝ) + α + β + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      rw [hfac, hΓα, hΓβ, hΓs, hΓ2, hpow]
      push_cast
      set u : ℝ := 2 * (n : ℝ) + α + β
      have hu0 : u ≠ 0 := by dsimp [u]; linarith
      have hu1 : u + 1 ≠ 0 := by dsimp [u]; linarith
      have hu2 : u + 2 ≠ 0 := by dsimp [u]; linarith
      rw [show ((n : ℝ) + 1) + (β - 2) + 1 = (n : ℝ) + β by ring,
        show ((n : ℝ) + 1) + α + (β - 2) + 1 = (n : ℝ) + α + β by ring,
        show 2 * ((n : ℝ) + 1) + α + (β - 2) + 1 = u + 1 by dsimp [u]; ring,
        show 2 * ((n : ℝ) + 1) + α + β - 2 = u by dsimp [u]; ring,
        show 2 * ((n : ℝ) + 1) + α + β = u + 2 by dsimp [u]; ring]
      rw [show α + ((n : ℝ) + 1) = (n : ℝ) + α + 1 by ring] at *
      field_simp [hnf, hΓαn, hΓβn, hΓsn, hΓ2n, h2pow, (by linarith : (n : ℝ) + 1 ≠ 0),
        (by linarith : (n : ℝ) + α + 1 ≠ 0), hu0, hu1, hu2]
    have hratio0 :
        measurePolyNormSq (jacobiMeasure α β) (monicJacobiPoly α β n) /
            measurePolyNormSq (jacobiMeasure α (β - 2)) (monicJacobiPoly α (β - 2) n) =
          4 * ((n : ℝ) + β - 1) * ((n : ℝ) + β) * ((n : ℝ) + α + β - 1) *
              ((n : ℝ) + α + β) /
            ((2 * (n : ℝ) + α + β - 1) * (2 * (n : ℝ) + α + β) ^ 2 *
              (2 * (n : ℝ) + α + β + 1)) := by
      rw [measurePolyNormSq_monicJacobiPoly_eq hα hβ0 n (Or.inl hn0),
        measurePolyNormSq_monicJacobiPoly_eq hα hβ2 n (Or.inl hn0)]
      have hΓβ : Real.Gamma ((n : ℝ) + β + 1) =
          ((n : ℝ) + β) * ((n : ℝ) + β - 1) * Real.Gamma ((n : ℝ) + (β - 2) + 1) := by
        have h1 := Real.Gamma_add_one (by linarith : (n : ℝ) + (β - 2) + 1 ≠ 0)
        have h2 := Real.Gamma_add_one (by linarith : (n : ℝ) + (β - 2) + 1 + 1 ≠ 0)
        rw [show (n : ℝ) + β + 1 = (n : ℝ) + (β - 2) + 1 + 1 + 1 by ring, h2, h1]
        ring
      have hΓs : Real.Gamma ((n : ℝ) + α + β + 1) =
          ((n : ℝ) + α + β) * ((n : ℝ) + α + β - 1) *
            Real.Gamma ((n : ℝ) + α + (β - 2) + 1) := by
        have h1 := Real.Gamma_add_one (by linarith : (n : ℝ) + α + (β - 2) + 1 ≠ 0)
        have h2 := Real.Gamma_add_one (by linarith : (n : ℝ) + α + (β - 2) + 1 + 1 ≠ 0)
        rw [show (n : ℝ) + α + β + 1 = (n : ℝ) + α + (β - 2) + 1 + 1 + 1 by ring, h2, h1]
        ring
      have hΓ2 : Real.Gamma (2 * (n : ℝ) + α + β + 1) =
          (2 * (n : ℝ) + α + β) * (2 * (n : ℝ) + α + β - 1) *
            Real.Gamma (2 * (n : ℝ) + α + (β - 2) + 1) := by
        have h1 := Real.Gamma_add_one (by linarith : 2 * (n : ℝ) + α + (β - 2) + 1 ≠ 0)
        have h2 := Real.Gamma_add_one (by linarith : 2 * (n : ℝ) + α + (β - 2) + 1 + 1 ≠ 0)
        rw [show 2 * (n : ℝ) + α + β + 1 = 2 * (n : ℝ) + α + (β - 2) + 1 + 1 + 1 by ring, h2, h1]
        ring
      have hpow : (2 : ℝ) ^ (2 * (n : ℝ) + α + β + 1) =
          4 * (2 : ℝ) ^ (2 * (n : ℝ) + α + (β - 2) + 1) := by
        rw [show 2 * (n : ℝ) + α + β + 1 = (2 * (n : ℝ) + α + (β - 2) + 1) + 2 by ring,
          Real.rpow_add two_pos, Real.rpow_two]
        ring
      have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hΓαn : Real.Gamma ((n : ℝ) + α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hΓβn : Real.Gamma ((n : ℝ) + (β - 2) + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hΓsn : Real.Gamma ((n : ℝ) + α + (β - 2) + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hΓ2n : Real.Gamma (2 * (n : ℝ) + α + (β - 2) + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith)).ne'
      have h2pow : (2 : ℝ) ^ (2 * (n : ℝ) + α + (β - 2) + 1) ≠ 0 :=
        (Real.rpow_pos_of_pos two_pos _).ne'
      rw [hΓβ, hΓs, hΓ2, hpow]
      rw [show 2 * (n : ℝ) + α + (β - 2) + 1 = 2 * (n : ℝ) + α + β - 1 by ring] at hΓ2n ⊢
      field_simp [hnf, hΓαn, hΓβn, hΓsn, hΓ2n, h2pow, hd,
        (by linarith : 2 * (n : ℝ) + α + β ≠ 0),
        (by linarith : 2 * (n : ℝ) + α + β + 1 ≠ 0)]
    rw [hratio1, hratio0] at hconn
    exact hconn

/-- **Jacobi specialization 3 (`1 ≤ n` variant)**: quadratic shift expansion of
`(1 + X) ^ 2 * monicJacobiPoly α β n` holding unconditionally for all `1 ≤ n`, `-1 < α`,
and `1 < β`. -/
theorem one_add_X_sq_mul_monicJacobiPoly_of_ge_one {α β : ℝ} (hα : -1 < α) (hβ : 1 < β) {n : ℕ}
    (hn : 1 ≤ n) :
    (1 + X) ^ 2 * monicJacobiPoly α β n =
      monicJacobiPoly α (β - 2) (n + 2) +
        C (4 * ((n : ℝ) + β) * ((n : ℝ) + α + β) /
            ((2 * (n : ℝ) + α + β) * (2 * (n : ℝ) + α + β + 2))) *
          monicJacobiPoly α (β - 2) (n + 1) +
        C (4 * ((n : ℝ) + β - 1) * ((n : ℝ) + β) * ((n : ℝ) + α + β - 1) * ((n : ℝ) + α + β) /
            ((2 * (n : ℝ) + α + β - 1) * (2 * (n : ℝ) + α + β) ^ 2 *
              (2 * (n : ℝ) + α + β + 1))) *
          monicJacobiPoly α (β - 2) n :=
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  one_add_X_sq_mul_monicJacobiPoly hα hβ n (by linarith)

end Papers.arxiv_2604_10276
