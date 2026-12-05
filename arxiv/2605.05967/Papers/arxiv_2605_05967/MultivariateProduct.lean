module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Maran, Csaba Szepesvári, "Sharper
   Guarantees for Misspecified Kernelized Bandit Optimization", arXiv:2605.05967 (v1),
   https://arxiv.org/abs/2605.05967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_05967.Defs
public import Papers.arxiv_2605_05967.ProductAbelAndKernel
public import Papers.arxiv_2605_05967.SpectralLebesgue

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2605_05967.MonotoneLebesgue

/-!
# Euler Operator, Product Variation, and Multivariate Product Lebesgue Bound

Iterated Euler logarithmic derivative bounds, multivariate
product spectral variation, and the polylogarithmic Lebesgue
constant bound for stationary Fourier-diagonal product kernels in
`arXiv:2605.05967v1`, under standard Lean axioms.

## Main declarations

- `eulerOp` (`_def`, `_apply`), `abs_eulerOp_iter_div_le`.
- `product_variation_le` (`\label{lem:product_variation}` repaired for all `s > 0`),
  `product_variation_le_of_le_one` (`0 < s ≤ 1`), `not_product_variation_le_unbounded_s`.
- `lebesgueConst_productKernel_le`.

## Source correspondence & formalization notes

- `\label{lem:product_variation}` (`main.tex:996-1001`): `main.tex:1006` claims
  `log(e + i_j) ≲ s⁻¹ log(e + C₁ / y_j)` uniformly for all `s > 0`, which fails at `i_j = 1`
  (`α_j = 0`) as `s → ∞` (`not_product_variation_le_unbounded_s`). `product_variation_le` proves
  the sharp bound with `(max 1 s⁻¹) ^ m` for all `s > 0`, and `product_variation_le_of_le_one`
  recovers the literal `s⁻¹ ^ m` factor for `0 < s ≤ 1`. Since `s = 1` in
  `\label{thm:lebesgueproduct}`, `lebesgueConst_productKernel_le` holds verbatim.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_05967

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal

/-! ### 4. Iterated Euler Operator and Product Variation -/

section EulerAndProductVariation

/-- Euler differential operator `D f z = z * deriv f z`. -/
def eulerOp (f : ℝ → ℝ) (z : ℝ) : ℝ := z * deriv f z

/-- Definitional expansion of `eulerOp`. -/
lemma eulerOp_def (f : ℝ → ℝ) (z : ℝ) : eulerOp f z = z * deriv f z := by rfl

/-- Evaluation of `eulerOp`. -/
@[simp, grind =] lemma eulerOp_apply (f : ℝ → ℝ) (z : ℝ) : eulerOp f z = z * deriv f z := by rfl

private noncomputable def eulerPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 =>
    (eulerPoly k + Polynomial.X * (eulerPoly k).derivative) * (1 + Polynomial.X) -
      ((k + 1 : ℕ) : ℝ) • (Polynomial.X * eulerPoly k)

private lemma eulerPoly_one : eulerPoly 1 = 1 := by simp [eulerPoly]

private lemma natDegree_eulerPoly_le (k : ℕ) : (eulerPoly k).natDegree ≤ k - 1 := by
  induction k with
  | zero => simp [eulerPoly]
  | succ k ih =>
    rcases k with _ | k
    · simp [eulerPoly_one]
    · have ih' : (eulerPoly (k + 1)).natDegree ≤ k := by simpa using ih
      rw [eulerPoly]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have hd : (Polynomial.X * (eulerPoly (k + 1)).derivative).natDegree ≤ k := by
          rcases eq_or_ne (eulerPoly (k + 1)).derivative 0 with h0 | hne
          · simp [h0]
          · refine (Polynomial.natDegree_mul_le).trans ?_
            have h1 := (eulerPoly (k + 1)).natDegree_derivative_le
            have hpos : 1 ≤ (eulerPoly (k + 1)).natDegree := by
              by_contra hlt
              have h0' : (eulerPoly (k + 1)).natDegree = 0 := by omega
              rw [Polynomial.eq_C_of_natDegree_eq_zero h0', Polynomial.derivative_C] at hne
              exact hne rfl
            have : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := Polynomial.natDegree_X_le
            omega
        have hadd := Polynomial.natDegree_add_le (eulerPoly (k + 1))
          (Polynomial.X * (eulerPoly (k + 1)).derivative)
        have h1x : (1 + Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le 1 Polynomial.X).trans
            (max_le (by simp) Polynomial.natDegree_X_le)
        have hsum : (eulerPoly (k + 1) + Polynomial.X * (eulerPoly (k + 1)).derivative).natDegree ≤
            k := hadd.trans (max_le ih' hd)
        omega
      · refine (Polynomial.natDegree_smul_le _ _).trans ?_
        refine (Polynomial.natDegree_mul_le).trans ?_
        have := Polynomial.natDegree_X_le (R := ℝ)
        omega

private noncomputable def unitRat (k : ℕ) (u : ℝ) : ℝ :=
  u * (eulerPoly k).eval u / (1 + u) ^ (k + 1)

private noncomputable def derivRat (tau : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  (1 / tau) * (eulerPoly (k + 1)).eval (z / tau) / (1 + z / tau) ^ (k + 2)

private lemma hasDerivAt_unitRat (k : ℕ) {u : ℝ} (hu : -1 < u) :
    HasDerivAt (unitRat k) ((eulerPoly (k + 1)).eval u / (1 + u) ^ (k + 2)) u := by
  have h1u : 1 + u ≠ 0 := by linarith
  have hnum : HasDerivAt (fun w : ℝ ↦ w * (eulerPoly k).eval w)
      (1 * (eulerPoly k).eval u + u * (eulerPoly k).derivative.eval u) u :=
    (hasDerivAt_id u).mul ((eulerPoly k).hasDerivAt u)
  have hden : HasDerivAt (fun w : ℝ ↦ (1 + w) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (1 + u) ^ k * 1) u := by
    have h1 := ((hasDerivAt_const_add_iff (1 : ℝ)).mpr (hasDerivAt_id' u)).fun_pow (k + 1)
    rw [Nat.add_sub_cancel] at h1
    exact h1.congr_deriv (by ring)
  have hdiv := hnum.div hden (pow_ne_zero (k + 1) h1u)
  refine hdiv.congr_deriv ?_
  simp only [eulerPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_smul, smul_eq_mul]
  field_simp [h1u]
  ring

private lemma eulerOp_iter_div_eq_unitRat {tau : ℝ} (htau : 0 < tau) (k : ℕ) :
    ∀ z ∈ Set.Ioi (-tau),
      (eulerOp^[k] (fun w ↦ w / (tau + w))) z = unitRat k (z / tau) := by
  induction k with
  | zero =>
    intro z hz
    simp only [Function.iterate_zero, id_eq, unitRat, eulerPoly, Polynomial.eval_one, mul_one,
      zero_add, pow_one]
    have htz : tau + z ≠ 0 := by linarith [Set.mem_Ioi.mp hz]
    field_simp [htau.ne', htz]
  | succ k ih =>
    intro z hz
    have heq : (eulerOp^[k] (fun w ↦ w / (tau + w))) =ᶠ[𝓝 z] fun w ↦ unitRat k (w / tau) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hz) fun w hw ↦ ih w hw
    have hu : -1 < z / tau := by
      rw [lt_div_iff₀ htau]; linarith [Set.mem_Ioi.mp hz]
    have hd : HasDerivAt (fun w ↦ unitRat k (w / tau)) (derivRat tau k z) z := by
      have hc := (hasDerivAt_unitRat k hu).comp z ((hasDerivAt_id z).div_const tau)
      refine hc.congr_deriv ?_
      dsimp only [derivRat]; ring
    rw [Function.iterate_succ_apply', eulerOp_apply, heq.deriv_eq, hd.deriv]
    dsimp only [derivRat, unitRat]; ring

private lemma abs_unitRat_le {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 < u) :
    |unitRat m u| ≤ (1 + ∑ j ∈ Finset.range m, |(eulerPoly m).coeff j|) * min u u⁻¹ := by
  have h1u : 0 < 1 + u := by linarith
  have hpoly : |(eulerPoly m).eval u| ≤
      (∑ j ∈ Finset.range m, |(eulerPoly m).coeff j|) * (1 + u) ^ (m - 1) := by
    rw [Polynomial.eval_eq_sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsub : Finset.range ((eulerPoly m).natDegree + 1) ⊆ Finset.range m := by
      have := natDegree_eulerPoly_le m
      exact Finset.range_mono (by omega)
    calc ∑ j ∈ Finset.range ((eulerPoly m).natDegree + 1), |(eulerPoly m).coeff j * u ^ j|
      _ ≤ ∑ j ∈ Finset.range m, |(eulerPoly m).coeff j * u ^ j| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
      _ = ∑ j ∈ Finset.range m, |(eulerPoly m).coeff j| * u ^ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hu.le j)]
      _ ≤ ∑ j ∈ Finset.range m, |(eulerPoly m).coeff j| * (1 + u) ^ (m - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hjm : j ≤ m - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
          exact (pow_le_pow_left₀ hu.le (by linarith) j).trans
            (pow_le_pow_right₀ (by linarith) hjm)
      _ = (∑ j ∈ Finset.range m, |(eulerPoly m).coeff j|) * (1 + u) ^ (m - 1) :=
          (Finset.sum_mul _ _ _).symm
  have hmin : u / (1 + u) ^ 2 ≤ min u u⁻¹ := by
    refine le_min (div_le_self hu.le (by nlinarith)) ?_
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hu]
    nlinarith
  have hrat : |unitRat m u| = u * |(eulerPoly m).eval u| / (1 + u) ^ (m + 1) := by
    rw [unitRat, abs_div, abs_mul, abs_of_pos hu, abs_of_pos (pow_pos h1u _)]
  rw [hrat]
  have hpow : (1 + u) ^ (m + 1) = (1 + u) ^ 2 * (1 + u) ^ (m - 1) := by
    rw [← pow_add]; congr 1; omega
  calc u * |(eulerPoly m).eval u| / (1 + u) ^ (m + 1)
    _ ≤ u * ((∑ j ∈ Finset.range m, |(eulerPoly m).coeff j|) * (1 + u) ^ (m - 1)) /
        ((1 + u) ^ 2 * (1 + u) ^ (m - 1)) := by
        rw [← hpow]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hu.le)
          (pow_nonneg h1u.le _)
    _ = (∑ j ∈ Finset.range m, |(eulerPoly m).coeff j|) * (u / (1 + u) ^ 2) := by
        have hne : (1 + u) ^ (m - 1) ≠ 0 := pow_ne_zero _ h1u.ne'
        field_simp [hne]
    _ ≤ (1 + ∑ j ∈ Finset.range m, |(eulerPoly m).coeff j|) * min u u⁻¹ := by
        refine mul_le_mul (le_add_of_nonneg_left zero_le_one) hmin
          (div_nonneg hu.le (sq_nonneg _)) ?_
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, |(eulerPoly m).coeff j| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith

/-- Iterated Euler operator bound: for `m ≥ 1`, there
exists `C > 0` depending only on `m` such that for all `τ > 0` and `z > 0`,
`|(eulerOp^[m] (fun w ↦ w / (τ + w))) z| ≤ C * min (z / τ) (τ / z)`. -/
theorem abs_eulerOp_iter_div_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ {tau z : ℝ}, 0 < tau → 0 < z →
      |(eulerOp^[m] (fun w ↦ w / (tau + w))) z| ≤ C * min (z / tau) (tau / z) := by
  refine ⟨1 + ∑ j ∈ Finset.range m, |(eulerPoly m).coeff j|, ?_, fun {tau z} htau hz ↦ ?_⟩
  · have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, |(eulerPoly m).coeff j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  · rw [eulerOp_iter_div_eq_unitRat htau m z (Set.mem_Ioi.mpr (by linarith)), ← inv_div z tau]
    exact abs_unitRat_le hm (div_pos hz htau)

private lemma differentiableAt_derivRat {tau : ℝ} (htau : 0 < tau) (k : ℕ) {z : ℝ}
    (hz : -tau < z) : DifferentiableAt ℝ (derivRat tau k) z := by
  have h1z : 1 + z / tau ≠ 0 := by
    linarith [show -1 < z / tau from by rw [lt_div_iff₀ htau]; linarith]
  have hnum := (((eulerPoly (k + 1)).hasDerivAt (z / tau)).comp z
    ((hasDerivAt_id' z).div_const tau)).const_mul (1 / tau)
  have hden := ((hasDerivAt_const_add_iff (1 : ℝ)).mpr
    ((hasDerivAt_id' z).div_const tau)).fun_pow (k + 2)
  exact (hnum.div hden (pow_ne_zero _ h1z)).differentiableAt

private lemma derivRat_euler_id {tau : ℝ} (htau : 0 < tau) (k : ℕ) {z : ℝ} (hz : -tau < z) :
    derivRat tau k z + z * deriv (derivRat tau k) z = derivRat tau (k + 1) z := by
  have hu : -1 < z / tau := by rw [lt_div_iff₀ htau]; linarith
  have hdiff : DifferentiableAt ℝ (derivRat tau k) z := differentiableAt_derivRat htau k hz
  have h1 : HasDerivAt (fun w : ℝ ↦ w * derivRat tau k w)
      (1 * derivRat tau k z + z * deriv (derivRat tau k) z) z :=
    (hasDerivAt_id z).mul hdiff.hasDerivAt
  have h2 : HasDerivAt (fun w : ℝ ↦ unitRat (k + 1) (w / tau)) (derivRat tau (k + 1) z) z := by
    have hc := (hasDerivAt_unitRat (k + 1) hu).comp z ((hasDerivAt_id z).div_const tau)
    exact hc.congr_deriv (by dsimp only [derivRat]; ring)
  have heq : (fun w : ℝ ↦ w * derivRat tau k w) = fun w ↦ unitRat (k + 1) (w / tau) := by
    ext w; dsimp only [derivRat, unitRat]; ring
  rw [heq] at h1
  simpa only [one_mul] using h1.unique h2

private noncomputable def coordEulerProd (m : ℕ) (tau : ℝ) : ℕ → (Fin m → ℝ) → ℝ
  | 0, y => unitRat 0 ((∏ j : Fin m, y j) / tau)
  | k + 1, y =>
      (∏ j : Fin m, if k + 1 ≤ j.1 then y j else 1) * derivRat tau k (∏ j : Fin m, y j)

private lemma continuousOn_coordEulerProd (m : ℕ) {tau : ℝ} (htau : 0 < tau) (k : ℕ) :
    ContinuousOn (coordEulerProd m tau k) (Set.pi Set.univ fun _ : Fin m ↦ Set.Ici (0 : ℝ)) := by
  have hprod : Continuous (fun y : Fin m → ℝ ↦ ∏ j : Fin m, y j) :=
    continuous_finsetProd Finset.univ fun j _ ↦ continuous_apply j
  have hden (y : Fin m → ℝ) (hy : y ∈ Set.pi Set.univ fun _ : Fin m ↦ Set.Ici (0 : ℝ)) (p : ℕ) :
      (1 + (∏ j : Fin m, y j) / tau) ^ p ≠ 0 := by
    have hp : 0 ≤ ∏ j : Fin m, y j := Finset.prod_nonneg fun j _ ↦ hy j (Set.mem_univ j)
    exact pow_ne_zero _ (by linarith [div_nonneg hp htau.le])
  cases k with
  | zero =>
    change ContinuousOn (fun y : Fin m → ℝ ↦
      ((∏ j : Fin m, y j) / tau) * (eulerPoly 0).eval ((∏ j : Fin m, y j) / tau) /
        (1 + (∏ j : Fin m, y j) / tau) ^ (0 + 1))
      (Set.pi Set.univ fun _ : Fin m ↦ Set.Ici (0 : ℝ))
    refine ContinuousOn.div ?_ ?_ fun y hy ↦ hden y hy 1
    · exact ((hprod.div_const tau).mul
        ((eulerPoly 0).continuous.comp (hprod.div_const tau))).continuousOn
    · exact ((continuous_const.add (hprod.div_const tau)).pow 1).continuousOn
  | succ k =>
    change ContinuousOn (fun y : Fin m → ℝ ↦
      (∏ j : Fin m, if k + 1 ≤ j.1 then y j else 1) *
        ((1 / tau) * (eulerPoly (k + 1)).eval ((∏ j : Fin m, y j) / tau) /
          (1 + (∏ j : Fin m, y j) / tau) ^ (k + 2)))
      (Set.pi Set.univ fun _ : Fin m ↦ Set.Ici (0 : ℝ))
    have hfront : Continuous fun y : Fin m → ℝ ↦
        ∏ j : Fin m, if k + 1 ≤ j.1 then y j else 1 :=
      continuous_finsetProd Finset.univ fun j _ ↦
        by split_ifs <;> [exact continuous_apply j; exact continuous_const]
    refine hfront.continuousOn.mul (ContinuousOn.div ?_ ?_ fun y hy ↦ hden y hy (k + 2))
    · exact (continuous_const.mul
        ((eulerPoly (k + 1)).continuous.comp (hprod.div_const tau))).continuousOn
    · exact ((continuous_const.add (hprod.div_const tau)).pow (k + 2)).continuousOn

private lemma hasDerivAt_coordEulerProd {m : ℕ} {tau : ℝ} (htau : 0 < tau) {k : ℕ} (hk : k < m)
    {u : Fin m → ℝ} (hu : ∀ j : Fin m, 0 ≤ u j) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ coordEulerProd m tau k (Function.update u ⟨k, hk⟩ s))
      (coordEulerProd m tau (k + 1) (Function.update u ⟨k, hk⟩ t)) t := by
  let jk : Fin m := ⟨k, hk⟩
  let R : ℝ := ∏ j : Fin m, if j = jk then 1 else u j
  have hR_nn : 0 ≤ R :=
    Finset.prod_nonneg fun j _ ↦ by split_ifs <;> [exact zero_le_one; exact hu j]
  have hprod_eq (s : ℝ) : ∏ j : Fin m, Function.update u jk s j = s * R := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update u jk s j) (Finset.mem_univ jk),
      Function.update_self]
    congr 1
    dsimp only [R]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ if j = jk then 1 else u j)
      (Finset.mem_univ jk)]
    simp only [↓reduceIte, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by
      have hne := (Finset.mem_erase.mp hj).1
      simp [hne]
  have hz_pos : -1 < (t * R) / tau := by
    have : 0 ≤ t * R := mul_nonneg ht hR_nn
    linarith [div_nonneg this htau.le]
  cases k with
  | zero =>
    have h0_eq : (fun s ↦ coordEulerProd m tau 0 (Function.update u jk s)) =
        fun s ↦ unitRat 0 ((s * R) / tau) := funext fun s ↦ by simp [coordEulerProd, hprod_eq s]
    rw [h0_eq]
    have hd := (hasDerivAt_unitRat 0 hz_pos).comp t (((hasDerivAt_id' t).mul_const R).div_const tau)
    refine hd.congr_deriv ?_
    dsimp only [coordEulerProd, derivRat]
    have hfront : (∏ j : Fin m, if 1 ≤ j.1 then Function.update u jk t j else 1) = R := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = jk
      · subst hj; simp [jk]
      · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)
        simp [hj, hj1]
    rw [hfront, hprod_eq t]
    ring
  | succ k =>
    let Qprod : ℝ := ∏ j : Fin m, if k + 2 ≤ j.1 then u j else 1
    have hfront_eq (s : ℝ) :
        (∏ j : Fin m, if k + 1 ≤ j.1 then Function.update u jk s j else 1) = s * Qprod := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ if k + 1 ≤ j.1 then Function.update u jk s j else 1) (Finset.mem_univ jk)]
      simp only [jk, le_rfl, ↓reduceIte, Function.update_self]
      congr 1
      dsimp only [Qprod]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ if k + 2 ≤ j.1 then u j else 1)
        (Finset.mem_univ jk)]
      have hjk2 : ¬ (k + 2 ≤ jk.1) := by dsimp [jk]; omega
      simp only [hjk2, ↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ jk := (Finset.mem_erase.mp hj).1
      have hiff : (k + 1 ≤ j.1) ↔ (k + 2 ≤ j.1) := by
        have : j.1 ≠ k + 1 := fun h1 ↦ hne (Fin.ext h1); omega
      simp only [hiff, Function.update_of_ne (show j ≠ ⟨k + 1, hk⟩ from hne)]
    have hfun_eq : (fun s ↦ coordEulerProd m tau (k + 1) (Function.update u jk s)) =
        fun s ↦ Qprod * (s * derivRat tau k (s * R)) :=
      funext fun s ↦ by dsimp only [coordEulerProd]; rw [hfront_eq s, hprod_eq s]; ring
    rw [hfun_eq]
    have hdiff_d := differentiableAt_derivRat htau k
      (by linarith [mul_nonneg ht hR_nn] : -tau < t * R)
    have hcomp : HasDerivAt (fun s ↦ derivRat tau k (s * R))
        (deriv (derivRat tau k) (t * R) * R) t := by
      have hc := hdiff_d.hasDerivAt.comp t ((hasDerivAt_id' t).mul_const R)
      exact hc.congr_deriv (by ring)
    have hprod_d := ((hasDerivAt_id' t).mul hcomp).const_mul Qprod
    refine hprod_d.congr_deriv ?_
    dsimp only [coordEulerProd]
    have heul := derivRat_euler_id htau k (by linarith [mul_nonneg ht hR_nn] : -tau < t * R)
    have hfront2 : (∏ j : Fin m, if k + 2 ≤ j.1 then Function.update u jk t j else 1) = Qprod := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = jk
      · subst hj; have : ¬ (k + 2 ≤ jk.1) := by dsimp [jk]; omega
        simp [this]
      · simp [Function.update_of_ne hj]
    rw [show k + 1 + 1 = k + 2 by ring, hfront2, hprod_eq t]
    rw [show Qprod * (1 * derivRat tau k (t * R) + t * (deriv (derivRat tau k) (t * R) * R)) =
      Qprod * (derivRat tau k (t * R) + (t * R) * deriv (derivRat tau k) (t * R)) by ring, heul]

private lemma isFiniteMeasure_coordSlice (a b u : ℝ) (p : Prop) [Decidable p] :
    IsFiniteMeasure (if p then volume.restrict (Set.Ioc a b) else Measure.dirac u) := by
  split_ifs
  · exact ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  · infer_instance

private lemma pi_dirac_eq {m : ℕ} (u : Fin m → ℝ) :
    (Measure.pi fun j ↦ Measure.dirac (u j)) = Measure.dirac u := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases h : u ∈ Set.pi Set.univ s
  · simp only [Set.indicator_of_mem h, Pi.one_apply]
    symm
    exact Finset.prod_eq_one fun j _ ↦ by
      rw [Measure.dirac_apply' _ (hs j), Set.indicator_of_mem (h j (Set.mem_univ j))]; rfl
  · simp only [Set.indicator_of_notMem h]
    rw [Set.mem_pi] at h; push Not at h; obtain ⟨j, _, hj⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [Measure.dirac_apply' _ (hs j), Set.indicator_of_notMem hj])

private noncomputable def boxCoordMeasure {m : ℕ} (a b u : Fin m → ℝ) (k : ℕ) :
    Measure (Fin m → ℝ) :=
  Measure.pi fun j : Fin m ↦
    if j.1 < k then volume.restrict (Set.Ioc (a j) (b j)) else Measure.dirac (u j)

private lemma isFiniteMeasure_boxCoordMeasure {m : ℕ} (a b u : Fin m → ℝ) (k : ℕ) :
    IsFiniteMeasure (boxCoordMeasure a b u k) := by
  have := fun j : Fin m ↦ isFiniteMeasure_coordSlice (a j) (b j) (u j) (j.1 < k)
  dsimp only [boxCoordMeasure]; infer_instance

private lemma ae_mem_box_boxCoordMeasure {m : ℕ} {a b u : Fin m → ℝ}
    (hu : ∀ j, u j ∈ Set.Icc (a j) (b j)) (k : ℕ) :
    ∀ᵐ y ∂(boxCoordMeasure a b u k), y ∈ Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j) := by
  have := fun j : Fin m ↦ isFiniteMeasure_coordSlice (a j) (b j) (u j) (j.1 < k)
  have hj (j : Fin m) : ∀ᵐ t ∂(if j.1 < k then volume.restrict (Set.Ioc (a j) (b j))
      else Measure.dirac (u j)), t ∈ Set.Icc (a j) (b j) := by
    split_ifs
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦ Set.Ioc_subset_Icc_self ht
    · rw [ae_dirac_eq]; exact hu j
  exact (eventually_all.mpr fun j ↦ Measure.tendsto_eval_ae_ae.eventually (hj j)).mono
    fun _ hy j _ ↦ hy j

private lemma integrable_of_continuousOn_boxCoordMeasure {m : ℕ} {a b u : Fin m → ℝ}
    (hu : ∀ j, u j ∈ Set.Icc (a j) (b j)) (k : ℕ) {F : (Fin m → ℝ) → ℝ}
    (hF : ContinuousOn F (Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j))) :
    Integrable F (boxCoordMeasure a b u k) := by
  have : IsFiniteMeasure (boxCoordMeasure a b u k) := isFiniteMeasure_boxCoordMeasure a b u k
  let B := Set.pi Set.univ fun j : Fin m ↦ Set.Icc (a j) (b j)
  have hK : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hI : IntegrableOn F B (boxCoordMeasure a b u k) := hF.integrableOn_compact hK
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_mem_box_boxCoordMeasure hu k)] at hI

private lemma prefix_mixedDiff_eq_integral_boxCoordMeasure {n : ℕ} {tau : ℝ} (htau : 0 < tau)
    {a b : Fin (n + 1) → ℝ} (ha0 : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j) :
    ∀ k ≤ n + 1, ∀ u : Fin (n + 1) → ℝ, (∀ j, u j ∈ Set.Icc (a j) (b j)) →
      ∫ y, coordEulerProd (n + 1) tau k y ∂(boxCoordMeasure a b u k) =
        ∑ s ∈ (Finset.univ.filter fun j : Fin (n + 1) ↦ j.1 < k).powerset,
          (-1 : ℝ) ^ s.card *
            coordEulerProd (n + 1) tau 0
              (fun j ↦ if j ∈ s then a j else if j.1 < k then b j else u j) := by
  intro k hk
  induction k with
  | zero =>
    intro u hu
    have hdir : boxCoordMeasure a b u 0 = Measure.dirac u := by
      dsimp only [boxCoordMeasure]; simp only [Nat.not_lt_zero, ↓reduceIte]; exact pi_dirac_eq u
    have hfilt : (Finset.univ.filter fun j : Fin (n + 1) ↦ j.1 < 0) = ∅ := by ext j; simp
    rw [hdir, integral_dirac _ u, hfilt, Finset.powerset_empty, Finset.sum_singleton]; simp
  | succ k ih =>
    intro u hu
    let jk : Fin (n + 1) := ⟨k, hk⟩
    let B : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)
    let ν_rest : Fin n → Measure ℝ := fun r ↦
      if (jk.succAbove r).1 < k then volume.restrict (Set.Ioc (a (jk.succAbove r))
        (b (jk.succAbove r))) else Measure.dirac (u (jk.succAbove r))
    have hfin_rest := fun r ↦ isFiniteMeasure_coordSlice (a (jk.succAbove r))
      (b (jk.succAbove r)) (u (jk.succAbove r)) ((jk.succAbove r).1 < k)
    have hfin_Ioc : IsFiniteMeasure (volume.restrict (Set.Ioc (a jk) (b jk))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    let νk1 : Fin (n + 1) → Measure ℝ := fun j ↦
      if j.1 < k + 1 then volume.restrict (Set.Ioc (a j) (b j)) else Measure.dirac (u j)
    have hfin_νk1 := fun j ↦ isFiniteMeasure_coordSlice (a j) (b j) (u j) (j.1 < k + 1)
    have hmp1 := (measurePreserving_piFinSuccAbove νk1 jk).symm
    have hrest_eq : (fun r ↦ νk1 (jk.succAbove r)) = ν_rest := by
      ext1 r
      have hne : jk.succAbove r ≠ jk := Fin.succAbove_ne jk r
      have hjne : (jk.succAbove r).1 ≠ k := fun h ↦ hne (Fin.ext h)
      have hiff : (jk.succAbove r).1 < k + 1 ↔ (jk.succAbove r).1 < k := by omega
      simp only [νk1, ν_rest, hiff]
    have hjk1 : νk1 jk = volume.restrict (Set.Ioc (a jk) (b jk)) := by
      dsimp only [νk1, jk]; simp
    have hbox_nn : B ⊆ Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Ici (0 : ℝ) := fun y hy j _ ↦
      (ha0 j).trans (hy j (Set.mem_univ j)).1
    have hcont_k1 : ContinuousOn (coordEulerProd (n + 1) tau (k + 1)) B :=
      (continuousOn_coordEulerProd (n + 1) htau (k + 1)).mono hbox_nn
    have hint_k1 : Integrable (coordEulerProd (n + 1) tau (k + 1))
        (boxCoordMeasure a b u (k + 1)) :=
      integrable_of_continuousOn_boxCoordMeasure hu (k + 1) hcont_k1
    have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        coordEulerProd (n + 1) tau (k + 1) (jk.insertNth p.1 p.2))
        ((volume.restrict (Set.Ioc (a jk) (b jk))).prod (Measure.pi ν_rest)) := by
      rw [← hjk1, ← hrest_eq]
      exact (hmp1.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hint_k1
    have hstep1 : ∫ y, coordEulerProd (n + 1) tau (k + 1) y ∂(boxCoordMeasure a b u (k + 1)) =
        ∫ x : Fin n → ℝ, (∫ t in Set.Ioc (a jk) (b jk),
          coordEulerProd (n + 1) tau (k + 1) (jk.insertNth t x)) ∂(Measure.pi ν_rest) := by
      have h1 := hmp1.integral_comp' (coordEulerProd (n + 1) tau (k + 1))
      change ∫ p : ℝ × (Fin n → ℝ),
        coordEulerProd (n + 1) tau (k + 1) (jk.insertNth p.1 p.2) ∂((νk1 jk).prod
          (Measure.pi fun r ↦ νk1 (jk.succAbove r))) = _ at h1
      rw [hjk1, hrest_eq] at h1
      change ∫ y, coordEulerProd (n + 1) tau (k + 1) y ∂(Measure.pi νk1) = _
      rw [← h1, integral_prod_symm _ hint_prod]
    have h_ae_x : ∀ᵐ x ∂(Measure.pi ν_rest),
        ∀ r : Fin n, x r ∈ Set.Icc (a (jk.succAbove r)) (b (jk.succAbove r)) := by
      have hr (r : Fin n) : ∀ᵐ t ∂(ν_rest r),
          t ∈ Set.Icc (a (jk.succAbove r)) (b (jk.succAbove r)) := by
        dsimp only [ν_rest]; split_ifs
        · exact ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦ Set.Ioc_subset_Icc_self ht
        · rw [ae_dirac_eq]; exact hu (jk.succAbove r)
      exact (eventually_all.mpr fun r ↦ Measure.tendsto_eval_ae_ae.eventually (hr r))
    have hftc : (fun x : Fin n → ℝ ↦ ∫ t in Set.Ioc (a jk) (b jk),
          coordEulerProd (n + 1) tau (k + 1) (jk.insertNth t x)) =ᵐ[Measure.pi ν_rest]
        fun x ↦ coordEulerProd (n + 1) tau k (jk.insertNth (b jk) x) -
          coordEulerProd (n + 1) tau k (jk.insertNth (a jk) x) := by
      filter_upwards [h_ae_x] with x hx
      rw [← intervalIntegral.integral_of_le (hab jk)]
      let ux : Fin (n + 1) → ℝ := jk.insertNth (a jk) x
      have hux_nn : ∀ j : Fin (n + 1), 0 ≤ ux j := jk.forall_iff_succAbove.mpr
        ⟨by simpa [ux] using ha0 jk, fun r ↦ by simpa [ux] using (ha0 _).trans (hx r).1⟩
      have hux_upd (s : ℝ) :
          Function.update ux ⟨k, Nat.lt_of_succ_le hk⟩ s = jk.insertNth s x := by
        dsimp only [ux]; exact @Fin.update_insertNth n (fun _ ↦ ℝ) jk (a jk) s x
      have hderiv : ∀ t ∈ Set.uIcc (a jk) (b jk),
          HasDerivAt (fun s ↦ coordEulerProd (n + 1) tau k (jk.insertNth s x))
            (coordEulerProd (n + 1) tau (k + 1) (jk.insertNth t x)) t := by
        intro t ht
        rw [Set.uIcc_of_le (hab jk)] at ht
        simpa only [hux_upd] using hasDerivAt_coordEulerProd htau (Nat.lt_of_succ_le hk) hux_nn
          ((ha0 jk).trans ht.1)
      have hint_iv : IntervalIntegrable
          (fun t ↦ coordEulerProd (n + 1) tau (k + 1) (jk.insertNth t x)) volume (a jk) (b jk) := by
        have hcont_t : ContinuousOn
            (fun t ↦ coordEulerProd (n + 1) tau (k + 1) (jk.insertNth t x))
            (Set.Icc (a jk) (b jk)) := by
          refine (continuousOn_coordEulerProd (n + 1) htau (k + 1)).comp
            (continuousOn_pi.mpr fun j ↦ ?_) fun t ht j _ ↦ ?_
          · by_cases hj : j = jk
            · subst hj; simp only [Fin.insertNth_apply_same]; exact continuousOn_id
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj; simpa using continuousOn_const
          · by_cases hj : j = jk
            · subst hj; simpa using (ha0 jk).trans ht.1
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj; simpa using (ha0 _).trans (hx r).1
        exact hcont_t.intervalIntegrable_of_Icc (hab jk)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv
    have hslice (c : ℝ) (hc : c ∈ Set.Icc (a jk) (b jk)) :
        Integrable (fun x : Fin n → ℝ ↦ coordEulerProd (n + 1) tau k (jk.insertNth c x))
            (Measure.pi ν_rest) ∧
          ∫ x : Fin n → ℝ, coordEulerProd (n + 1) tau k (jk.insertNth c x) ∂(Measure.pi ν_rest) =
            ∫ y, coordEulerProd (n + 1) tau k y
              ∂(boxCoordMeasure a b (Function.update u jk c) k) := by
      let νc : Fin (n + 1) → Measure ℝ := fun j ↦
        if j.1 < k then volume.restrict (Set.Ioc (a j) (b j))
        else Measure.dirac (Function.update u jk c j)
      have hfin_νc := fun j ↦
        isFiniteMeasure_coordSlice (a j) (b j) (Function.update u jk c j) (j.1 < k)
      have hmpc := (measurePreserving_piFinSuccAbove νc jk).symm
      have hrest_c : (fun r ↦ νc (jk.succAbove r)) = ν_rest := by
        ext1 r; simp only [νc, ν_rest, Function.update_of_ne (Fin.succAbove_ne jk r)]
      have hjk_c : νc jk = Measure.dirac c := by dsimp only [νc, jk]; simp
      have hcont_k : ContinuousOn (coordEulerProd (n + 1) tau k) B :=
        (continuousOn_coordEulerProd (n + 1) htau k).mono hbox_nn
      have huc : ∀ j, Function.update u jk c j ∈ Set.Icc (a j) (b j) := fun j ↦ by
        by_cases hj : j = jk
        · subst hj; simpa using hc
        · simp [Function.update_of_ne hj, hu j]
      have hint_kc := integrable_of_continuousOn_boxCoordMeasure huc k hcont_k
      have hint_pc : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
          coordEulerProd (n + 1) tau k (jk.insertNth p.1 p.2))
          ((Measure.dirac c).prod (Measure.pi ν_rest)) := by
        rw [← hjk_c, ← hrest_c]
        exact (hmpc.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hint_kc
      refine ⟨by simpa [ae_dirac_eq] using hint_pc.prod_right_ae, ?_⟩
      have h1 := hmpc.integral_comp' (coordEulerProd (n + 1) tau k)
      change ∫ p : ℝ × (Fin n → ℝ),
        coordEulerProd (n + 1) tau k (jk.insertNth p.1 p.2) ∂((νc jk).prod
          (Measure.pi fun r ↦ νc (jk.succAbove r))) = _ at h1
      rw [hjk_c, hrest_c] at h1
      change _ = ∫ y, coordEulerProd (n + 1) tau k y ∂(Measure.pi νc)
      rw [← h1, integral_prod _ hint_pc]
      simp_rw [integral_dirac]
    rw [hstep1, integral_congr_ae hftc,
      integral_sub (hslice (b jk) ⟨hab jk, le_rfl⟩).1 (hslice (a jk) ⟨le_rfl, hab jk⟩).1,
      (hslice (b jk) ⟨hab jk, le_rfl⟩).2, (hslice (a jk) ⟨le_rfl, hab jk⟩).2,
      ih (Nat.le_of_succ_le hk) _ fun j ↦ by
        by_cases hj : j = jk <;> simp [hj, hab jk, hu j],
      ih (Nat.le_of_succ_le hk) _ fun j ↦ by
        by_cases hj : j = jk <;> simp [hj, hab jk, hu j]]
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ j.1 < k
    have hjkn : jk ∉ S := by simp [S, jk]
    have hS1 : (Finset.univ.filter fun j : Fin (n + 1) ↦ j.1 < k + 1) = insert jk S := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S]
      constructor
      · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt)
        · dsimp [jk]; omega
        · omega
    have hdisj : Disjoint S.powerset (S.powerset.image (insert jk)) := by
      rw [Finset.disjoint_left]; intro s hs hsi
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hsi
      exact hjkn (Finset.mem_powerset.mp hs (Finset.mem_insert_self jk t))
    rw [hS1, Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image (fun s₁ hs₁ s₂ hs₂ h ↦ by
        rw [← Finset.erase_insert (fun h' ↦ hjkn (Finset.mem_powerset.mp hs₁ h')),
          ← Finset.erase_insert (fun h' ↦ hjkn (Finset.mem_powerset.mp hs₂ h')), h]),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    have hiff_k (j : Fin (n + 1)) (hj : j ≠ jk) : (j.1 < k + 1) ↔ (j.1 < k) := by
      have : j.1 ≠ k := fun h1 ↦ hj (Fin.ext h1); omega
    congr 1
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hjks : jk ∉ s := fun h' ↦ hjkn (Finset.mem_powerset.mp hs h')
      refine congrArg (fun g ↦ (-1 : ℝ) ^ s.card * coordEulerProd (n + 1) tau 0 g)
        (funext fun j ↦ ?_)
      by_cases hj : j = jk
      · subst hj; simp [hjks, jk]
      · simp [hj, hiff_k j hj]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hjks : jk ∉ s := fun h' ↦ hjkn (Finset.mem_powerset.mp hs h')
      rw [Finset.card_insert_of_notMem hjks, pow_succ', neg_one_mul, neg_mul]
      refine congrArg (fun g ↦ -((-1 : ℝ) ^ s.card * coordEulerProd (n + 1) tau 0 g))
        (funext fun j ↦ ?_)
      by_cases hj : j = jk
      · subst hj; simp [hjks, jk]
      · simp [hj, hiff_k j hj]

private lemma abs_mixedDiff_H_le_integral {m : ℕ} (hm : 1 ≤ m) {tau : ℝ} (htau : 0 < tau)
    {lam : ℕ → ℝ} (hAnti : Antitone lam) (hnn : ∀ i, 0 ≤ lam i) (α : Fin m → ℕ) :
    |mixedDiff (fun β ↦ (∏ j : Fin m, lam (β j)) / (tau + ∏ j : Fin m, lam (β j))) α| ≤
      ∫ y in Set.pi Set.univ (fun j : Fin m ↦ Set.Ioc (lam (α j + 1)) (lam (α j))),
        |derivRat tau (m - 1) (∏ j : Fin m, y j)| := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  let a : Fin (n + 1) → ℝ := fun j ↦ lam (α j + 1)
  let b : Fin (n + 1) → ℝ := fun j ↦ lam (α j)
  have ha0 : ∀ j, 0 ≤ a j := fun j ↦ hnn _
  have hab : ∀ j, a j ≤ b j := fun j ↦ hAnti (Nat.le_succ (α j))
  have hid := prefix_mixedDiff_eq_integral_boxCoordMeasure htau ha0 hab (n + 1) le_rfl a
    fun j ↦ ⟨le_rfl, hab j⟩
  have hfilt : (Finset.univ.filter fun j : Fin (n + 1) ↦ j.1 < n + 1) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact j.isLt
  have hμm : boxCoordMeasure a b a (n + 1) =
      volume.restrict (Set.pi Set.univ fun j : Fin (n + 1) ↦ Set.Ioc (a j) (b j)) := by
    dsimp only [boxCoordMeasure]; simp_rw [Fin.isLt, ite_true]
    exact (Measure.restrict_pi_pi (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ))
      fun j ↦ Set.Ioc (a j) (b j)).symm
  have hphi0 (y : Fin (n + 1) → ℝ) (_hy : ∀ j, 0 ≤ y j) :
      coordEulerProd (n + 1) tau 0 y = (∏ j, y j) / (tau + ∏ j, y j) := by
    dsimp only [coordEulerProd, unitRat, eulerPoly]
    simp only [Polynomial.eval_one, mul_one]
    rw [zero_add, pow_one, div_div, mul_add, mul_one, mul_div_cancel₀ _ htau.ne']
  have hphim (y : Fin (n + 1) → ℝ) :
      coordEulerProd (n + 1) tau (n + 1) y = derivRat tau n (∏ j, y j) := by
    dsimp only [coordEulerProd]
    rw [Finset.prod_eq_one fun j _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le.mpr j.isLt), one_mul]
  have hmixed : (-1 : ℝ) ^ (n + 1) *
      mixedDiff (fun β ↦ (∏ j, lam (β j)) / (tau + ∏ j, lam (β j))) α =
      ∫ y in Set.pi Set.univ (fun j ↦ Set.Ioc (a j) (b j)), derivRat tau n (∏ j, y j) := by
    rw [← hμm, ← funext hphim, hid, hfilt, mixedDiff_eq_sum]
    have hsum_eq : (∑ s : Finset (Fin (n + 1)), (-1 : ℝ) ^ s.card *
          coordEulerProd (n + 1) tau 0 (fun j ↦ if j ∈ s then a j else b j)) =
        (-1 : ℝ) ^ (n + 1) * ∑ s : Finset (Fin (n + 1)), (-1 : ℝ) ^ (n + 1 - s.card) *
          ((∏ j, lam (if j ∈ s then α j + 1 else α j)) /
            (tau + ∏ j, lam (if j ∈ s then α j + 1 else α j))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hcard : s.card ≤ n + 1 := (Finset.card_le_univ s).trans_eq (Fintype.card_fin (n + 1))
      have hpow : (-1 : ℝ) ^ s.card = (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1 - s.card) := by
        rw [← pow_add, show (n + 1) + (n + 1 - s.card) = 2 * (n + 1 - s.card) + s.card by omega,
          pow_add, pow_mul]; norm_num
      have harg : (fun j : Fin (n + 1) ↦ if j ∈ s then a j else b j) =
          fun j ↦ lam (if j ∈ s then α j + 1 else α j) := by
        ext j; by_cases hj : j ∈ s <;> simp [hj, a, b]
      rw [hpow, harg, hphi0 _ fun _ ↦ hnn _, mul_assoc]
    have hsimp_rhs : (∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powerset, (-1 : ℝ) ^ s.card *
          coordEulerProd (n + 1) tau 0
            (fun j ↦ if j ∈ s then a j else if j.1 < n + 1 then b j else a j)) =
        ∑ s : Finset (Fin (n + 1)), (-1 : ℝ) ^ s.card *
          coordEulerProd (n + 1) tau 0 (fun j ↦ if j ∈ s then a j else b j) := by
      rw [Finset.powerset_univ]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 2; ext j; simp [j.isLt]
    rw [hsimp_rhs] at *; rw [hsum_eq]
  rw [show |mixedDiff (fun β ↦ (∏ j, lam (β j)) / (tau + ∏ j, lam (β j))) α| =
      |∫ y in Set.pi Set.univ (fun j ↦ Set.Ioc (a j) (b j)), derivRat tau n (∏ j, y j)| from by
    rw [← hmixed, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]]
  dsimp only [a, b]; exact abs_integral_le_integral_abs

private lemma image_piFinSuccAbove_symm_const {m : ℕ} (s : Set ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm ''
      (s ×ˢ Set.pi Set.univ fun _ : Fin m ↦ s) =
      Set.pi Set.univ (fun _ : Fin (m + 1) ↦ s) := by
  ext y
  simp only [Set.mem_image, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
    MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  constructor
  · rintro ⟨⟨y0, y'⟩, ⟨hy0, hy'⟩, rfl⟩ j
    exact Fin.cases hy0 hy' j
  · intro hy; refine ⟨⟨y 0, Fin.tail y⟩, ⟨hy 0, fun i ↦ hy i.succ⟩, ?_⟩
    ext j; exact Fin.cases rfl (fun _ ↦ rfl) j

private lemma cube_exp_change_of_variables (m : ℕ) {C1 : ℝ} (hC1 : 0 < C1)
    {F : (Fin m → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) C1), F y =
      ∫⁻ r in Set.pi Set.univ (fun _ : Fin m ↦ Set.Ici (0 : ℝ)),
        (∏ j : Fin m, ENNReal.ofReal (C1 * Real.exp (-r j))) *
          F (fun j ↦ C1 * Real.exp (-r j)) := by
  induction m with
  | zero =>
    rw [show Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Ioc (0 : ℝ) C1) = Set.univ from by ext y; simp,
      show Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Ici (0 : ℝ)) = Set.univ from by ext y; simp,
      Measure.restrict_univ]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    congr 1; ext y; congr 1; ext j; exact j.elim0
  | succ m ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    let mp := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) 0).symm
    let s1 : Set ℝ := Set.Ioc 0 C1
    let s2 : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m ↦ Set.Ioc 0 C1
    let t1 : Set ℝ := Set.Ici 0
    let t2 : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m ↦ Set.Ici 0
    have himg1 : e '' (s1 ×ˢ s2) = Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Set.Ioc 0 C1) :=
      image_piFinSuccAbove_symm_const (Set.Ioc 0 C1)
    have himg2 : e '' (t1 ×ˢ t2) = Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Set.Ici 0) :=
      image_piFinSuccAbove_symm_const (Set.Ici 0)
    have hL : ∫⁻ y in Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Set.Ioc (0 : ℝ) C1), F y =
        ∫⁻ y0 in s1, ∫⁻ y' in s2, F (Fin.cons y0 y') := by
      rw [← himg1]
      refine (mp.setLIntegral_comp_emb e.measurableEmbedding F (s1 ×ˢ s2)).symm.trans ?_
      have hmeas : AEMeasurable (F ∘ e)
          ((volume.prod (volume : Measure (Fin m → ℝ))).restrict (s1 ×ˢ s2)) :=
        (hF.comp e.measurable).aemeasurable
      change ∫⁻ z in s1 ×ˢ s2, (F ∘ e) z ∂(volume.prod (volume : Measure (Fin m → ℝ))) = _
      rw [setLIntegral_prod _ hmeas]
      refine setLIntegral_congr_fun measurableSet_Ioc fun y0 _ ↦
        setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun y' _ ↦ ?_
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hR : ∫⁻ r in Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Set.Ici (0 : ℝ)),
          (∏ j : Fin (m + 1), ENNReal.ofReal (C1 * Real.exp (-r j))) *
            F (fun j ↦ C1 * Real.exp (-r j)) =
        ∫⁻ r0 in t1, ENNReal.ofReal (C1 * Real.exp (-r0)) *
          ∫⁻ r' in t2, (∏ j : Fin m, ENNReal.ofReal (C1 * Real.exp (-r' j))) *
            F (Fin.cons (C1 * Real.exp (-r0)) (fun j ↦ C1 * Real.exp (-r' j))) := by
      let G : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun r ↦
        (∏ j : Fin (m + 1), ENNReal.ofReal (C1 * Real.exp (-r j))) *
          F (fun j ↦ C1 * Real.exp (-r j))
      have hG : Measurable G :=
        ((Finset.measurable_prod Finset.univ fun j _ ↦
          ENNReal.measurable_ofReal.comp (by fun_prop)).mul
          (hF.comp (measurable_pi_iff.mpr fun j ↦ by fun_prop)))
      rw [← himg2]
      refine (mp.setLIntegral_comp_emb e.measurableEmbedding G (t1 ×ˢ t2)).symm.trans ?_
      have hmeas : AEMeasurable (G ∘ e)
          ((volume.prod (volume : Measure (Fin m → ℝ))).restrict (t1 ×ˢ t2)) :=
        (hG.comp e.measurable).aemeasurable
      change ∫⁻ z in t1 ×ˢ t2, (G ∘ e) z ∂(volume.prod (volume : Measure (Fin m → ℝ))) = _
      rw [setLIntegral_prod _ hmeas]
      refine setLIntegral_congr_fun measurableSet_Ici fun r0 _ ↦ ?_
      have hprod_eq (r' : Fin m → ℝ) :
          (G ∘ e) (r0, r') = ENNReal.ofReal (C1 * Real.exp (-r0)) *
            ((∏ j : Fin m, ENNReal.ofReal (C1 * Real.exp (-r' j))) *
              F (Fin.cons (C1 * Real.exp (-r0)) (fun j ↦ C1 * Real.exp (-r' j)))) := by
        dsimp only [Function.comp_def, G, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv]
        simp only [Fin.prod_univ_succ]
        rw [mul_assoc]
        congr 3
        ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
      simp_rw [hprod_eq]
      have hmeas_in : Measurable fun r' : Fin m → ℝ ↦
          (∏ j : Fin m, ENNReal.ofReal (C1 * Real.exp (-r' j))) *
            F (Fin.cons (C1 * Real.exp (-r0)) (fun j ↦ C1 * Real.exp (-r' j))) :=
        (Finset.measurable_prod Finset.univ fun j _ ↦
          ENNReal.measurable_ofReal.comp (by fun_prop)).mul
          (hF.comp (measurable_pi_iff.mpr (Fin.cases measurable_const fun i ↦ by fun_prop)))
      rw [lintegral_const_mul _ hmeas_in]
    rw [hL, hR]
    let φ : ℝ → ℝ := fun r ↦ C1 * Real.exp (-r)
    have himg_φ : φ '' t1 = s1 := by
      ext y; simp only [Set.mem_image, t1, s1, Set.mem_Ici, Set.mem_Ioc, φ]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨mul_pos hC1 (Real.exp_pos _),
          mul_le_of_le_one_right hC1.le (Real.exp_le_one_iff.mpr (by linarith))⟩
      · rintro ⟨hy0, hyC⟩
        refine ⟨-Real.log (y / C1), ?_, ?_⟩
        · rw [neg_nonneg]; exact Real.log_nonpos (div_pos hy0 hC1).le ((div_le_one hC1).mpr hyC)
        · rw [neg_neg, Real.exp_log (div_pos hy0 hC1)]; field_simp [hC1.ne']
    have hderiv_φ : ∀ r ∈ t1, HasDerivWithinAt φ (-φ r) t1 r := fun r _ ↦
      ((((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)).const_mul C1).congr_deriv
        (by dsimp only [φ]; ring)).hasDerivWithinAt
    have hinj_φ : Set.InjOn φ t1 := fun r₁ _ r₂ _ h ↦ by
      dsimp only [φ] at h
      have := Real.exp_injective (mul_left_cancel₀ hC1.ne' h)
      linarith
    have hcov1 : (∫⁻ y0 in s1, ∫⁻ y' in s2, F (Fin.cons y0 y')) =
        ∫⁻ r0 in t1, ENNReal.ofReal (C1 * Real.exp (-r0)) *
          ∫⁻ y' in s2, F (Fin.cons (C1 * Real.exp (-r0)) y') := by
      rw [← himg_φ, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici hderiv_φ hinj_φ]
      refine setLIntegral_congr_fun measurableSet_Ici fun r0 _ ↦ ?_
      rw [abs_neg, abs_of_pos (mul_pos hC1 (Real.exp_pos _))]
    rw [hcov1]
    refine setLIntegral_congr_fun measurableSet_Ici fun r0 _ ↦ ?_
    congr 1
    exact ih (hF.comp (measurable_pi_iff.mpr fun j ↦ by
      refine Fin.cases measurable_const (fun i ↦ measurable_pi_apply i) j))

private lemma simplex_lintegral_eq {m' : ℕ} {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ r in Set.pi Set.univ (fun _ : Fin (m' + 1) ↦ Set.Ici (0 : ℝ)), φ (∑ j, r j) =
      ∫⁻ t in Set.Ioi (0 : ℝ), φ t * ENNReal.ofReal (t ^ m' / (m'.factorial : ℝ)) := by
  induction m' generalizing φ with
  | zero =>
    have heq : (fun r : Fin 1 → ℝ ↦ φ (∑ j, r j)) = fun r ↦ φ (r 0) := by ext r; simp
    have hmp := MeasureTheory.measurePreserving_piUnique (fun _ : Fin 1 ↦ (volume : Measure ℝ))
    let e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
    have himg : e '' Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ici (0 : ℝ)) = Set.Ici (0 : ℝ) := by
      ext t; simp [e]
    have h1 := hmp.setLIntegral_comp_emb e.measurableEmbedding φ
      (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ici (0 : ℝ))
    rw [himg] at h1
    rw [heq, show (fun r : Fin 1 → ℝ ↦ φ (r 0)) = fun r ↦ φ (e r) from rfl]
    refine h1.trans ?_
    rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume) (a := (0 : ℝ))).symm]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp
  | succ m' ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 2) ↦ ℝ) 0).symm
    let mp := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m' + 2) ↦ (volume : Measure ℝ)) 0).symm
    let t1 : Set ℝ := Set.Ici 0
    let t2 : Set (Fin (m' + 1) → ℝ) := Set.pi Set.univ fun _ : Fin (m' + 1) ↦ Set.Ici 0
    have himg : e '' (t1 ×ˢ t2) = Set.pi Set.univ (fun _ : Fin (m' + 2) ↦ Set.Ici 0) :=
      image_piFinSuccAbove_symm_const (Set.Ici 0)
    have hstep1 : ∫⁻ r in Set.pi Set.univ (fun _ : Fin (m' + 2) ↦ Set.Ici (0 : ℝ)),
          φ (∑ j, r j) =
        ∫⁻ r0 in Set.Ioi (0 : ℝ), ∫⁻ r' in t2, φ (r0 + ∑ j, r' j) := by
      rw [← himg]
      refine (mp.setLIntegral_comp_emb e.measurableEmbedding
        (fun r : Fin (m' + 2) → ℝ ↦ φ (∑ j, r j)) (t1 ×ˢ t2)).symm.trans ?_
      have hmeas : AEMeasurable ((fun r : Fin (m' + 2) → ℝ ↦ φ (∑ j, r j)) ∘ e)
          ((volume.prod (volume : Measure (Fin (m' + 1) → ℝ))).restrict (t1 ×ˢ t2)) :=
        ((hφ.comp (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_pi_apply j)).comp e.measurable).aemeasurable
      change ∫⁻ z in t1 ×ˢ t2, ((fun r : Fin (m' + 2) → ℝ ↦ φ (∑ j, r j)) ∘ e) z
          ∂(volume.prod (volume : Measure (Fin (m' + 1) → ℝ))) = _
      rw [setLIntegral_prod _ hmeas,
        Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume) (a := 0))]
      refine setLIntegral_congr_fun measurableSet_Ici fun r0 _ ↦
        setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici) fun r' _ ↦ ?_
      dsimp only [Function.comp_def, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv]
      simp [Fin.sum_univ_succ]
    rw [hstep1]
    have hstep2 : (∫⁻ r0 in Set.Ioi (0 : ℝ), ∫⁻ r' in t2, φ (r0 + ∑ j, r' j)) =
        ∫⁻ r0 in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi r0,
          φ t * ENNReal.ofReal ((t - r0) ^ m' / (m'.factorial : ℝ)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r0 _ ↦ ?_
      have ih' := ih (φ := fun u ↦ φ (r0 + u)) (hφ.comp (measurable_const.add measurable_id))
      rw [ih']
      let ψ : ℝ → ℝ := fun u ↦ r0 + u
      have himg_ψ : ψ '' Set.Ioi 0 = Set.Ioi r0 := by
        ext t; simp only [Set.mem_image, Set.mem_Ioi, ψ]
        exact ⟨fun ⟨u, hu, h⟩ ↦ by linarith, fun ht ↦ ⟨t - r0, by linarith, by ring⟩⟩
      have hd_ψ : ∀ u ∈ Set.Ioi 0, HasDerivWithinAt ψ 1 (Set.Ioi 0) u := fun u _ ↦
        ((hasDerivAt_const u r0).add (hasDerivAt_id u)).hasDerivWithinAt.congr_deriv (by ring)
      have hinj_ψ : Set.InjOn ψ (Set.Ioi 0) := fun u₁ _ u₂ _ h ↦ by dsimp [ψ] at h; linarith
      rw [← himg_ψ, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd_ψ hinj_ψ]
      exact setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp [ψ]
    rw [hstep2]
    let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2}
    have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
    let K : ℝ → ℝ → ℝ≥0∞ := fun r0 t ↦ Set.indicator S
      (fun p : ℝ × ℝ ↦ φ p.2 * ENNReal.ofReal ((p.2 - p.1) ^ m' / (m'.factorial : ℝ))) (r0, t)
    have hK : Measurable (Function.uncurry K) :=
      ((hφ.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp (by fun_prop))).indicator hS
    have hLHS : (∫⁻ r0 in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi r0,
          φ t * ENNReal.ofReal ((t - r0) ^ m' / (m'.factorial : ℝ))) =
        ∫⁻ r0, ∫⁻ t, K r0 t := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r0 ↦ ?_
      by_cases hr0 : 0 < r0
      · rw [Set.indicator_of_mem hr0, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun t ↦ ?_
        by_cases hrt : r0 < t <;> simp [K, S, hr0, hrt]
      · rw [Set.indicator_of_notMem hr0]; symm
        exact lintegral_eq_zero_iff (hK.comp (measurable_const.prodMk measurable_id)) |>.mpr
          (.of_forall fun t ↦ by simp [K, S, hr0])
    have hRHS : (∫⁻ t, ∫⁻ r0, K r0 t) =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          φ t * ENNReal.ofReal (t ^ (m' + 1) / ((m' + 1).factorial : ℝ)) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : 0 < t
      · rw [Set.indicator_of_mem ht]
        have hK_eq (r0 : ℝ) : K r0 t = (Set.Ioo 0 t).indicator
            (fun r0 ↦ φ t * ENNReal.ofReal ((t - r0) ^ m' / (m'.factorial : ℝ))) r0 := by
          by_cases hr0 : r0 ∈ Set.Ioo 0 t
          · simp [K, S, hr0.1, hr0.2, hr0]
          · have hnot : ¬ (0 < r0 ∧ r0 < t) := fun h ↦ hr0 h
            simp [K, S, hnot, hr0]
        simp_rw [hK_eq]
        rw [lintegral_indicator measurableSet_Ioo,
          lintegral_const_mul _ (by
            fun_prop : Measurable fun r0 : ℝ ↦ ENNReal.ofReal ((t - r0) ^ m' / (m'.factorial : ℝ)))]
        congr 1
        rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := t))]
        have hcont : Continuous (fun r0 : ℝ ↦ (t - r0) ^ m' / (m'.factorial : ℝ)) := by fun_prop
        have hint : IntegrableOn (fun r0 : ℝ ↦ (t - r0) ^ m' / (m'.factorial : ℝ))
            (Set.Ioc 0 t) volume := hcont.integrableOn_Ioc
        have hnn_int : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 t)]
            fun r0 : ℝ ↦ (t - r0) ^ m' / (m'.factorial : ℝ) :=
          ae_restrict_of_forall_mem measurableSet_Ioc fun r0 hr0 ↦
            div_nonneg (pow_nonneg (by linarith [hr0.2]) _) (Nat.cast_nonneg _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnn_int,
          ← intervalIntegral.integral_of_le ht.le]
        have hd : ∀ r0 ∈ Set.uIcc 0 t,
            HasDerivAt (fun s ↦ -((t - s) ^ (m' + 1) / ((m' + 1).factorial : ℝ)))
              ((t - r0) ^ m' / (m'.factorial : ℝ)) r0 := by
          intro r0 _
          have h1 := ((hasDerivAt_const r0 t).sub (hasDerivAt_id r0)).pow (m' + 1)
          refine (h1.div_const ((m' + 1).factorial : ℝ)).neg.congr_deriv ?_
          dsimp only [Pi.sub_apply, id_eq]
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
          have hfac : (m'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hm1 : ((m' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')
          field_simp [hfac, hm1]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 t)]
        simp
      · rw [Set.indicator_of_notMem ht]
        exact lintegral_eq_zero_iff (hK.comp (measurable_id.prodMk measurable_const)) |>.mpr
          (.of_forall fun r0 ↦ by
            have hnot : ¬ (0 < r0 ∧ r0 < t) := fun ⟨h1, h2⟩ ↦ ht (h1.trans h2)
            simp [K, S, hnot])
    rw [hLHS, lintegral_lintegral_swap hK.aemeasurable, hRHS]

private lemma lintegral_1d_min_exp_bound (n : ℕ) {A : ℝ} (hA : 0 < A) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal
      (min (A * Real.exp (-t)) (A⁻¹ * Real.exp t) * (1 + t) ^ n) ≤
      ENNReal.ofReal ((2 ^ (n + 1) * (n.factorial : ℝ) * Real.exp (1 / 2) + 1) *
        2 ^ n * (Real.log (Real.exp 1 + A)) ^ n) := by
  let K0 : ℝ := 2 ^ (n + 1) * (n.factorial : ℝ) * Real.exp (1 / 2) + 1
  have hK0 : 0 < K0 := by positivity
  have hexp_pow (u : ℝ) (hu : 0 ≤ u) :
      (1 + u) ^ n * Real.exp (-u) ≤
        (2 ^ n * (n.factorial : ℝ) * Real.exp (1 / 2)) * Real.exp ((-1 / 2 : ℝ) * u) := by
    have hfac := Real.pow_div_factorial_le_exp ((1 + u) / 2) (by linarith) n
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow : (1 + u) ^ n ≤ 2 ^ n * (n.factorial : ℝ) * Real.exp ((1 + u) / 2) := by
      rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hfac
      nlinarith [Real.exp_pos ((1 + u) / 2)]
    have hexp_eq : Real.exp ((1 + u) / 2) * Real.exp (-u) =
        Real.exp (1 / 2) * Real.exp ((-1 / 2 : ℝ) * u) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (1 + u) ^ n * Real.exp (-u)
      _ ≤ (2 ^ n * (n.factorial : ℝ) * Real.exp ((1 + u) / 2)) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = (2 ^ n * (n.factorial : ℝ) * Real.exp (1 / 2)) * Real.exp ((-1 / 2 : ℝ) * u) := by
          rw [mul_assoc, hexp_eq]; ring
  have htail_Ioi : ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + u) ^ n * Real.exp (-u)) ≤
      ENNReal.ofReal (2 ^ (n + 1) * (n.factorial : ℝ) * Real.exp (1 / 2)) := by
    have h1 : ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + u) ^ n * Real.exp (-u)) ≤
        ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal
          ((2 ^ n * (n.factorial : ℝ) * Real.exp (1 / 2)) * Real.exp ((-1 / 2 : ℝ) * u)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun u hu ↦
        ENNReal.ofReal_le_ofReal (hexp_pow u hu.le)
    refine h1.trans_eq ?_
    have hint : IntegrableOn (fun u : ℝ ↦ (2 ^ n * (n.factorial : ℝ) * Real.exp (1 / 2)) *
        Real.exp ((-1 / 2 : ℝ) * u)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 0).const_mul _
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)]
        fun u : ℝ ↦ (2 ^ n * (n.factorial : ℝ) * Real.exp (1 / 2)) *
          Real.exp ((-1 / 2 : ℝ) * u) :=
      ae_of_all _ fun _ ↦ by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
      integral_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 0]
    simp only [mul_zero, Real.exp_zero]
    congr 1; ring
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 + A) :=
    (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hA.le))
  rcases le_or_gt A 1 with hA1 | hA1
  · have hmono : ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (min (A * Real.exp (-t)) (A⁻¹ * Real.exp t) * (1 + t) ^ n) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + t) ^ n * Real.exp (-t)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
      have hle : min (A * Real.exp (-t)) (A⁻¹ * Real.exp t) ≤ Real.exp (-t) :=
        (min_le_left _ _).trans (mul_le_of_le_one_left (Real.exp_pos _).le hA1)
      exact (mul_le_mul_of_nonneg_right hle
        (pow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _)).trans_eq (mul_comm _ _)
    refine hmono.trans (htail_Ioi.trans (ENNReal.ofReal_le_ofReal ?_))
    have hpow1 : 1 ≤ (Real.log (Real.exp 1 + A)) ^ n := one_le_pow₀ hlog_ge1
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    calc 2 ^ (n + 1) * (n.factorial : ℝ) * Real.exp (1 / 2)
      _ ≤ K0 := le_add_of_nonneg_right zero_le_one
      _ = K0 * 1 * 1 := by ring
      _ ≤ K0 * 2 ^ n * (Real.log (Real.exp 1 + A)) ^ n := by gcongr
  · let T : ℝ := Real.log A
    have hT : 0 < T := Real.log_pos hA1
    have hsplit : (Set.Ioi (0 : ℝ)) = Set.Ioc 0 T ∪ Set.Ioi T := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun ht ↦ le_or_gt t T |>.imp (fun h ↦ ⟨ht, h⟩) id,
        fun h ↦ h.elim And.left hT.trans⟩
    have hdisj : Disjoint (Set.Ioc 0 T) (Set.Ioi T) := Set.Ioc_disjoint_Ioi le_rfl
    have hint_union : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal
          (min (A * Real.exp (-t)) (A⁻¹ * Real.exp t) * (1 + t) ^ n) =
        (∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal
            (min (A * Real.exp (-t)) (A⁻¹ * Real.exp t) * (1 + t) ^ n)) +
          ∫⁻ t in Set.Ioi T, ENNReal.ofReal
            (min (A * Real.exp (-t)) (A⁻¹ * Real.exp t) * (1 + t) ^ n) := by
      rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
    have hpart1 : ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal
          (min (A * Real.exp (-t)) (A⁻¹ * Real.exp t) * (1 + t) ^ n) ≤
        ENNReal.ofReal ((1 + T) ^ n) := by
      have hm1 : ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal
            (min (A * Real.exp (-t)) (A⁻¹ * Real.exp t) * (1 + t) ^ n) ≤
          ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal ((1 + T) ^ n * (A⁻¹ * Real.exp t)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
        have h1 : min (A * Real.exp (-t)) (A⁻¹ * Real.exp t) ≤ A⁻¹ * Real.exp t := min_le_right _ _
        have h2 : (1 + t) ^ n ≤ (1 + T) ^ n :=
          pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) n
        exact (mul_le_mul h1 h2 (pow_nonneg (by linarith [ht.1]) _) (by positivity)).trans_eq
          (mul_comm _ _)
      refine hm1.trans ?_
      have hint1 : IntegrableOn (fun t : ℝ ↦ (1 + T) ^ n * (A⁻¹ * Real.exp t)) (Set.Ioc 0 T)
          volume := Continuous.integrableOn_Ioc (by fun_prop)
      have hnn1 : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 T)]
          fun t : ℝ ↦ (1 + T) ^ n * (A⁻¹ * Real.exp t) :=
        ae_of_all _ fun _ ↦ by positivity
      rw [← ofReal_integral_eq_lintegral_ofReal hint1 hnn1,
        ← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero, Real.exp_log hA]
      refine ENNReal.ofReal_le_ofReal ?_
      have hA_le : A⁻¹ * (A - 1) ≤ 1 := by
        rw [mul_sub, inv_mul_cancel₀ hA.ne', mul_one]; linarith [inv_pos.mpr hA]
      nlinarith [pow_nonneg (by linarith : 0 ≤ 1 + T) n]
    have hpart2 : ∫⁻ t in Set.Ioi T, ENNReal.ofReal
          (min (A * Real.exp (-t)) (A⁻¹ * Real.exp t) * (1 + t) ^ n) ≤
        ENNReal.ofReal ((1 + T) ^ n * (2 ^ (n + 1) * (n.factorial : ℝ) * Real.exp (1 / 2))) := by
      let ψ : ℝ → ℝ := fun u ↦ T + u
      have himg_ψ : ψ '' Set.Ioi 0 = Set.Ioi T := by
        ext t; simp only [Set.mem_image, Set.mem_Ioi, ψ]
        exact ⟨fun ⟨u, hu, h⟩ ↦ by linarith, fun ht ↦ ⟨t - T, by linarith, by ring⟩⟩
      have hd_ψ : ∀ u ∈ Set.Ioi 0, HasDerivWithinAt ψ 1 (Set.Ioi 0) u := fun u _ ↦
        ((hasDerivAt_const u T).add (hasDerivAt_id u)).hasDerivWithinAt.congr_deriv (by ring)
      have hinj_ψ : Set.InjOn ψ (Set.Ioi 0) := fun u₁ _ u₂ _ h ↦ by dsimp [ψ] at h; linarith
      rw [← himg_ψ, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd_ψ hinj_ψ]
      have hm2 : ∫⁻ u in Set.Ioi 0, ENNReal.ofReal (|1|) *
            ENNReal.ofReal (min (A * Real.exp (-ψ u)) (A⁻¹ * Real.exp (ψ u)) * (1 + ψ u) ^ n) ≤
          ∫⁻ u in Set.Ioi 0, ENNReal.ofReal ((1 + T) ^ n) *
            ENNReal.ofReal ((1 + u) ^ n * Real.exp (-u)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ?_
        rw [abs_one, ENNReal.ofReal_one, one_mul,
          ← ENNReal.ofReal_mul (pow_nonneg (by linarith) n)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmin_le : min (A * Real.exp (-ψ u)) (A⁻¹ * Real.exp (ψ u)) ≤ Real.exp (-u) := by
          refine (min_le_left _ _).trans_eq ?_
          dsimp only [ψ]
          rw [← Real.exp_log hA, ← Real.exp_add]; congr 1; dsimp [T]; ring
        have hpow_le : (1 + ψ u) ^ n ≤ (1 + T) ^ n * (1 + u) ^ n := by
          rw [← mul_pow]
          refine pow_le_pow_left₀ (by linarith [Set.mem_Ioi.mp hu]) ?_ n
          dsimp only [ψ]
          nlinarith [Set.mem_Ioi.mp hu]
        calc min (A * Real.exp (-ψ u)) (A⁻¹ * Real.exp (ψ u)) * (1 + ψ u) ^ n
          _ ≤ Real.exp (-u) * ((1 + T) ^ n * (1 + u) ^ n) :=
              mul_le_mul hmin_le hpow_le (pow_nonneg (by linarith [Set.mem_Ioi.mp hu]) n)
                (Real.exp_pos _).le
          _ = (1 + T) ^ n * ((1 + u) ^ n * Real.exp (-u)) := by ring
      refine hm2.trans ?_
      rw [lintegral_const_mul _ (by
          fun_prop : Measurable fun u : ℝ ↦ ENNReal.ofReal ((1 + u) ^ n * Real.exp (-u)))]
      exact (mul_le_mul_of_nonneg_left htail_Ioi zero_le).trans_eq
        (by rw [← ENNReal.ofReal_mul (pow_nonneg (by linarith) n)])
    have hlog_T : 1 + T ≤ 2 * Real.log (Real.exp 1 + A) := by
      have h1 : 1 ≤ Real.log (Real.exp 1 + A) := hlog_ge1
      have h2 : T ≤ Real.log (Real.exp 1 + A) :=
        Real.log_le_log hA (le_add_of_nonneg_left (Real.exp_pos 1).le)
      linarith
    have hpow_T : (1 + T) ^ n ≤ 2 ^ n * (Real.log (Real.exp 1 + A)) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) hlog_T n
    rw [hint_union]
    refine (add_le_add hpart1 hpart2).trans ?_
    rw [← ENNReal.ofReal_add (pow_nonneg (by linarith) n) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 + T) ^ n + (1 + T) ^ n * (2 ^ (n + 1) * (n.factorial : ℝ) * Real.exp (1 / 2))
      _ = K0 * (1 + T) ^ n := by dsimp [K0]; ring
      _ ≤ K0 * (2 ^ n * (Real.log (Real.exp 1 + A)) ^ n) :=
          mul_le_mul_of_nonneg_left hpow_T hK0.le
      _ = K0 * 2 ^ n * (Real.log (Real.exp 1 + A)) ^ n := by ring

/-- Multivariate product variation bound (`\label{lem:product_variation}` repaired for all `s > 0`):
for `hm : 1 ≤ m`, antitone nonnegative `lam i ≤ C1 * (i + 1)^(-s)` (`C1, s, tau > 0`),
the weighted mixed-difference series of `(∏ j, lam (β j)) / (τ + ∏ j, lam (β j))` is summable
and bounded by `C(m) * log(e + C1^m / τ)^(2m - 1) * (max 1 s⁻¹)^m`. -/
theorem product_variation_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ {lam : ℕ → ℝ} {C1 s tau : ℝ},
      Antitone lam → (∀ i, 0 ≤ lam i) → 0 < C1 → 0 < s → 0 < tau →
      (∀ i, lam i ≤ C1 * (i + 1 : ℝ) ^ (-s)) →
      Summable (fun α : Fin m → ℕ ↦
        |mixedDiff (fun β ↦ (∏ j : Fin m, lam (β j)) /
          (tau + ∏ j : Fin m, lam (β j))) α| *
        ∏ j : Fin m, Real.log (Real.exp 1 + (α j + 1 : ℝ))) ∧
      ∑' α : Fin m → ℕ,
        |mixedDiff (fun β ↦ (∏ j : Fin m, lam (β j)) /
          (tau + ∏ j : Fin m, lam (β j))) α| *
        ∏ j : Fin m, Real.log (Real.exp 1 + (α j + 1 : ℝ)) ≤
          C * (Real.log (Real.exp 1 + C1 ^ m / tau)) ^ (2 * m - 1) * (max 1 s⁻¹) ^ m := by
  let C_eul : ℝ := 1 + ∑ j ∈ Finset.range m, |(eulerPoly m).coeff j|
  have hC_eul : 0 < C_eul := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range m, |(eulerPoly m).coeff j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let K0 : ℝ := 2 ^ (2 * m) * ((2 * m - 1).factorial : ℝ) * Real.exp (1 / 2) + 1
  let C : ℝ := 6 ^ m * C_eul * K0 * 2 ^ (2 * m - 1) / ((m - 1).factorial : ℝ)
  have hC : 0 < C := by
    have hfac : 0 < ((m - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  refine ⟨C, hC, fun {lam C1 s tau} hAnti hnn hC1 hs htau hdecay ↦ ?_⟩
  let h : (Fin m → ℕ) → ℝ := fun β ↦ (∏ j, lam (β j)) / (tau + ∏ j, lam (β j))
  let L : (Fin m → ℕ) → ℝ := fun α ↦ ∏ j, Real.log (Real.exp 1 + (α j + 1 : ℝ))
  let term : (Fin m → ℕ) → ℝ := fun α ↦ |mixedDiff h α| * L α
  have hL_nn (α : Fin m → ℕ) : 0 ≤ L α := Finset.prod_nonneg fun j _ ↦
    zero_le_one.trans (one_le_log_exp_one_add_nat (α j))
  have hterm_nn (α : Fin m → ℕ) : 0 ≤ term α := mul_nonneg (abs_nonneg _) (hL_nn α)
  let M_bd : ℝ := C * (Real.log (Real.exp 1 + C1 ^ m / tau)) ^ (2 * m - 1) * (max 1 s⁻¹) ^ m
  have hM_bd : 0 ≤ M_bd := by
    have h1 : 1 ≤ Real.log (Real.exp 1 + C1 ^ m / tau) :=
      (Real.log_exp 1).symm.trans_le
        (Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (by positivity)))
    positivity
  have hfin_le (F : Finset (Fin m → ℕ)) : ∑ α ∈ F, term α ≤ M_bd := by
    rw [← ENNReal.ofReal_le_ofReal_iff hM_bd, ENNReal.ofReal_sum_of_nonneg fun α _ ↦ hterm_nn α]
    let box : (Fin m → ℕ) → Set (Fin m → ℝ) := fun α ↦
      Set.pi Set.univ fun j ↦ Set.Ioc (lam (α j + 1)) (lam (α j))
    have hbox_meas (α : Fin m → ℕ) : MeasurableSet (box α) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    have hbox_disj : Set.PairwiseDisjoint (F : Set (Fin m → ℕ)) box := by
      intro α₁ _ α₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]; intro y hy1 hy2; apply hne
      by_contra hneq
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hneq
      have h1 := hy1 j₀ (Set.mem_univ j₀)
      have h2 := hy2 j₀ (Set.mem_univ j₀)
      rcases lt_or_gt_of_ne hj₀ with hlt | hgt
      · have ha : lam (α₂ j₀) ≤ lam (α₁ j₀ + 1) := hAnti (Nat.succ_le_of_lt hlt)
        linarith [h1.1, h1.2, h2.1, h2.2, ha]
      · have ha : lam (α₁ j₀) ≤ lam (α₂ j₀ + 1) := hAnti (Nat.succ_le_of_lt hgt)
        linarith [h1.1, h1.2, h2.1, h2.2, ha]
    have hbox_sub (α : Fin m → ℕ) :
        box α ⊆ Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) C1) := by
      intro y hy j _
      have hyj := hy j (Set.mem_univ j)
      have hlam0 : lam (α j) ≤ C1 :=
        (hAnti (Nat.zero_le _)).trans (by simpa using hdecay 0)
      exact ⟨lt_of_le_of_lt (hnn _) hyj.1, hyj.2.trans hlam0⟩
    have hlog_comp (α : Fin m → ℕ) {y : Fin m → ℝ} (hy : y ∈ box α) :
        L α ≤ (3 * max 1 s⁻¹) ^ m * ∏ j : Fin m, Real.log (Real.exp 1 + C1 / y j) := by
      rw [show (3 * max 1 s⁻¹) ^ m = ∏ _j : Fin m, (3 * max 1 s⁻¹) from by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun j _ ↦ zero_le_one.trans (one_le_log_exp_one_add_nat _))
        fun j _ ↦ ?_
      have hyj := hy j (Set.mem_univ j)
      have hy0 : 0 < y j := lt_of_le_of_lt (hnn _) hyj.1
      have hlam_j : y j ≤ C1 * ((α j : ℝ) + 1) ^ (-s) := hyj.2.trans (hdecay (α j))
      have hCy : 1 ≤ C1 / y j := by
        rw [one_le_div hy0]
        exact hyj.2.trans ((hAnti (Nat.zero_le _)).trans (by simpa using hdecay 0))
      have hlog_Cy1 : 1 ≤ Real.log (Real.exp 1 + C1 / y j) :=
        (Real.log_exp 1).symm.trans_le
          (Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (by positivity)))
      have hpow_le : ((α j : ℝ) + 1) ^ s ≤ C1 / y j := by
        rw [le_div_iff₀ hy0]
        calc ((α j : ℝ) + 1) ^ s * y j
          _ ≤ ((α j : ℝ) + 1) ^ s * (C1 * ((α j : ℝ) + 1) ^ (-s)) :=
              mul_le_mul_of_nonneg_left hlam_j (Real.rpow_nonneg (by positivity) _)
          _ = C1 * (((α j : ℝ) + 1) ^ s * ((α j : ℝ) + 1) ^ (-s)) := by ring
          _ = C1 := by rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
      have hs_log : s * Real.log ((α j : ℝ) + 1) ≤ Real.log (C1 / y j) := by
        rw [← Real.log_rpow (by positivity)]
        exact Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hpow_le
      have hlog_sub : Real.log ((α j : ℝ) + 1) ≤ s⁻¹ * Real.log (Real.exp 1 + C1 / y j) := by
        have h1 : Real.log ((α j : ℝ) + 1) ≤ s⁻¹ * Real.log (C1 / y j) := by
          rw [← le_div_iff₀' hs, div_eq_inv_mul] at hs_log; exact hs_log
        have h2 : Real.log (C1 / y j) ≤ Real.log (Real.exp 1 + C1 / y j) :=
          Real.log_le_log (by linarith) (le_add_of_nonneg_left (Real.exp_pos 1).le)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hs.le))
      have he_le : Real.exp 1 + ((α j : ℝ) + 1) ≤ Real.exp 2 * ((α j : ℝ) + 1) := by
        have hexp2 : Real.exp 1 + 1 ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
        have h1e2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
        nlinarith [(Nat.cast_nonneg (α j) : (0 : ℝ) ≤ α j)]
      have hlog_nat : Real.log (Real.exp 1 + ((α j : ℝ) + 1)) ≤
          2 + Real.log ((α j : ℝ) + 1) := by
        refine (Real.log_le_log (by positivity) he_le).trans_eq ?_
        rw [Real.log_mul (Real.exp_pos 2).ne' (by positivity), Real.log_exp]
      have h2_le : 2 ≤ 2 * max 1 s⁻¹ * Real.log (Real.exp 1 + C1 / y j) := by
        nlinarith [le_max_left 1 s⁻¹]
      have hs_le : Real.log ((α j : ℝ) + 1) ≤ max 1 s⁻¹ * Real.log (Real.exp 1 + C1 / y j) :=
        hlog_sub.trans (mul_le_mul_of_nonneg_right (le_max_right 1 s⁻¹)
          (zero_le_one.trans hlog_Cy1))
      linarith
    let G (y : Fin m → ℝ) : ℝ≥0∞ := ENNReal.ofReal
      ((3 * max 1 s⁻¹) ^ m * |derivRat tau (m - 1) (∏ j, y j)| *
        ∏ j : Fin m, Real.log (Real.exp 1 + C1 / y j))
    have hterm_le (α : Fin m → ℕ) : ENNReal.ofReal (term α) ≤ ∫⁻ y in box α, G y := by
      have habs := abs_mixedDiff_H_le_integral hm htau hAnti hnn α
      have hmul : term α ≤ ∫ y in box α, L α * |derivRat tau (m - 1) (∏ j, y j)| := by
        calc term α ≤ (∫ y in box α, |derivRat tau (m - 1) (∏ j, y j)|) * L α :=
              mul_le_mul_of_nonneg_right habs (hL_nn α)
          _ = ∫ y in box α, L α * |derivRat tau (m - 1) (∏ j, y j)| := by
              rw [mul_comm, integral_const_mul]
      have hint_box : IntegrableOn (fun y : Fin m → ℝ ↦ |derivRat tau (m - 1) (∏ j, y j)|)
          (box α) volume := by
        let B_icc := Set.pi Set.univ fun j : Fin m ↦ Set.Icc (lam (α j + 1)) (lam (α j))
        have hco : ContinuousOn (coordEulerProd m tau m) B_icc :=
          (continuousOn_coordEulerProd m htau m).mono fun y hy j _ ↦
            (hnn (α j + 1)).trans (hy j (Set.mem_univ j)).1
        have hcont : ContinuousOn (fun y : Fin m → ℝ ↦ |derivRat tau (m - 1) (∏ j, y j)|)
            B_icc := by
          refine (hco.congr fun y _ ↦ ?_).abs
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
          dsimp only [coordEulerProd]; simp only [Nat.add_sub_cancel]
          rw [Finset.prod_eq_one fun j _ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le.mpr j.isLt), one_mul]
        exact (hcont.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
          fun y hy j hj ↦ Set.Ioc_subset_Icc_self (hy j hj)
      have hint_L : IntegrableOn (fun y : Fin m → ℝ ↦ L α * |derivRat tau (m - 1) (∏ j, y j)|)
          (box α) volume := hint_box.const_mul (L α)
      have hnn_L : 0 ≤ᵐ[volume.restrict (box α)]
          fun y : Fin m → ℝ ↦ L α * |derivRat tau (m - 1) (∏ j, y j)| :=
        ae_of_all _ fun _ ↦ mul_nonneg (hL_nn α) (abs_nonneg _)
      calc ENNReal.ofReal (term α)
        _ ≤ ENNReal.ofReal (∫ y in box α, L α * |derivRat tau (m - 1) (∏ j, y j)|) :=
            ENNReal.ofReal_le_ofReal hmul
        _ = ∫⁻ y in box α, ENNReal.ofReal (L α * |derivRat tau (m - 1) (∏ j, y j)|) :=
            ofReal_integral_eq_lintegral_ofReal hint_L hnn_L
        _ ≤ ∫⁻ y in box α, G y :=
            setLIntegral_mono' (hbox_meas α) fun y hy ↦ ENNReal.ofReal_le_ofReal
              ((mul_le_mul_of_nonneg_right (hlog_comp α hy) (abs_nonneg _)).trans_eq (by ring))
    have hsum_box : ∑ α ∈ F, ENNReal.ofReal (term α) ≤
        ∫⁻ y in Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) C1), G y := by
      refine (Finset.sum_le_sum fun α _ ↦ hterm_le α).trans ?_
      rw [← lintegral_biUnion_finset hbox_disj fun α _ ↦ hbox_meas α]
      exact MeasureTheory.lintegral_mono_set (Set.iUnion₂_subset fun α _ ↦ hbox_sub α)
    have hG_meas : Measurable G := by
      refine ENNReal.measurable_ofReal.comp ((measurable_const.mul ?_).mul ?_)
      · refine continuous_abs.measurable.comp ?_
        dsimp only [derivRat]
        exact (measurable_const.mul ((eulerPoly (m - 1 + 1)).continuous.measurable.comp
          ((Finset.measurable_prod Finset.univ fun j _ ↦
            measurable_pi_apply j).div_const tau))).div
          ((measurable_const.add ((Finset.measurable_prod Finset.univ fun j _ ↦
            measurable_pi_apply j).div_const tau)).pow_const (m - 1 + 2))
      · exact Finset.measurable_prod Finset.univ fun j _ ↦ Real.measurable_log.comp
          (measurable_const.add (measurable_const.div (measurable_pi_apply j)))
    have hcov := cube_exp_change_of_variables m hC1 hG_meas
    let A : ℝ := C1 ^ m / tau
    have hA : 0 < A := by positivity
    let φ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal
      (C_eul * (6 * max 1 s⁻¹) ^ m * min (A * Real.exp (-t)) (A⁻¹ * Real.exp t) * (1 + t) ^ m)
    have hcov_le : ∫⁻ r in Set.pi Set.univ (fun _ : Fin m ↦ Set.Ici (0 : ℝ)),
          (∏ j : Fin m, ENNReal.ofReal (C1 * Real.exp (-r j))) *
            G (fun j ↦ C1 * Real.exp (-r j)) ≤
        ∫⁻ r in Set.pi Set.univ (fun _ : Fin m ↦ Set.Ici (0 : ℝ)), φ (∑ j, r j) := by
      refine setLIntegral_mono' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici) fun r hr ↦ ?_
      have hr_nn (j : Fin m) : 0 ≤ r j := hr j (Set.mem_univ j)
      let y : Fin m → ℝ := fun j ↦ C1 * Real.exp (-r j)
      let z : ℝ := ∏ j : Fin m, y j
      have hy_pos (j : Fin m) : 0 < y j := mul_pos hC1 (Real.exp_pos _)
      have hz_pos : 0 < z := Finset.prod_pos fun j _ ↦ hy_pos j
      have hz_eq : z = C1 ^ m * Real.exp (-∑ j, r j) := by
        dsimp only [z, y]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Real.exp_neg, Finset.prod_congr rfl fun j _ ↦ Real.exp_neg (r j),
          Finset.prod_inv_distrib, Real.exp_sum]
      have hz_div : z / tau = A * Real.exp (-∑ j, r j) := by rw [hz_eq]; dsimp only [A]; ring
      have htau_div : tau / z = A⁻¹ * Real.exp (∑ j, r j) := by
        rw [← inv_div z tau, hz_div, mul_inv, Real.exp_neg, inv_inv]
      have heul_bd : z * |derivRat tau (m - 1) z| ≤
          C_eul * min (A * Real.exp (-∑ j, r j)) (A⁻¹ * Real.exp (∑ j, r j)) := by
        have hzu : z * derivRat tau (m - 1) z = unitRat m (z / tau) := by
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
          dsimp only [derivRat, unitRat]; simp only [Nat.add_sub_cancel]; ring
        rw [show z * |derivRat tau (m - 1) z| = |z * derivRat tau (m - 1) z| from by
          rw [abs_mul, abs_of_pos hz_pos], hzu, ← hz_div, ← htau_div, ← inv_div z tau]
        exact abs_unitRat_le hm (div_pos hz_pos htau)
      have hlog_nn (j : Fin m) : 0 ≤ Real.log (Real.exp 1 + C1 / y j) :=
        Real.log_nonneg (by linarith [Real.exp_one_gt_d9, div_nonneg hC1.le (hy_pos j).le])
      have hlog_r (j : Fin m) : Real.log (Real.exp 1 + C1 / y j) ≤ 2 * (1 + r j) := by
        have hCy : C1 / y j = Real.exp (r j) := by
          dsimp only [y]; rw [Real.exp_neg]; field_simp [hC1.ne']
        have hexp2 : Real.exp 1 + Real.exp (r j) ≤ Real.exp (2 + r j) := by
          have hexp2' : Real.exp 1 + 1 ≤ Real.exp 2 := by
            rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
          have h1er : (1 : ℝ) ≤ Real.exp (r j) := Real.one_le_exp (hr_nn j)
          rw [Real.exp_add]; nlinarith [(Real.exp_pos 1).le, (Real.exp_pos (r j)).le]
        have hl : Real.log (Real.exp 1 + C1 / y j) ≤ 2 + r j := by
          rw [hCy]; exact (Real.log_le_log (by positivity) hexp2).trans_eq (Real.log_exp _)
        linarith [hl, hr_nn j]
      have hprod_log : ∏ j : Fin m, Real.log (Real.exp 1 + C1 / y j) ≤
          2 ^ m * (1 + ∑ j, r j) ^ m := by
        have h1 : (∏ j : Fin m, Real.log (Real.exp 1 + C1 / y j)) ≤
            ∏ j : Fin m, (2 * (1 + r j)) :=
          Finset.prod_le_prod₀ (fun j _ ↦ hlog_nn j) fun j _ ↦ hlog_r j
        have h2 : ∏ j : Fin m, (1 + r j) ≤ (1 + ∑ j, r j) ^ m := by
          rw [show (1 + ∑ j, r j) ^ m = ∏ _j : Fin m, (1 + ∑ j, r j) from by simp]
          exact Finset.prod_le_prod₀ (fun j _ ↦ by linarith [hr_nn j]) fun j _ ↦
            by linarith [Finset.single_le_sum (fun i _ ↦ hr_nn i) (Finset.mem_univ j)]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hprod_y : (∏ j : Fin m, ENNReal.ofReal (C1 * Real.exp (-r j))) = ENNReal.ofReal z := by
        dsimp only [z, y]
        exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (mul_pos hC1 (Real.exp_pos _)).le).symm
      rw [hprod_y, ← ENNReal.ofReal_mul hz_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h6 : (3 * max 1 s⁻¹) ^ m * 2 ^ m = (6 * max 1 s⁻¹) ^ m := by
        rw [← mul_pow]; congr 1; ring
      calc z * ((3 * max 1 s⁻¹) ^ m * |derivRat tau (m - 1) z| *
              ∏ j : Fin m, Real.log (Real.exp 1 + C1 / y j))
        _ = (3 * max 1 s⁻¹) ^ m * (z * |derivRat tau (m - 1) z|) *
              ∏ j : Fin m, Real.log (Real.exp 1 + C1 / y j) := by ring
        _ ≤ (3 * max 1 s⁻¹) ^ m * (C_eul * min (A * Real.exp (-∑ j, r j))
              (A⁻¹ * Real.exp (∑ j, r j))) * (2 ^ m * (1 + ∑ j, r j) ^ m) :=
            mul_le_mul (mul_le_mul_of_nonneg_left heul_bd (by positivity)) hprod_log
              (Finset.prod_nonneg fun j _ ↦ hlog_nn j) (by positivity)
        _ = ((3 * max 1 s⁻¹) ^ m * 2 ^ m) * (C_eul * min (A * Real.exp (-∑ j, r j))
              (A⁻¹ * Real.exp (∑ j, r j)) * (1 + ∑ j, r j) ^ m) := by ring
        _ = C_eul * (6 * max 1 s⁻¹) ^ m * min (A * Real.exp (-∑ j, r j))
              (A⁻¹ * Real.exp (∑ j, r j)) * (1 + ∑ j, r j) ^ m := by rw [h6]; ring
    have hφ_meas : Measurable φ := ENNReal.measurable_ofReal.comp (by fun_prop)
    have hsimp : ∫⁻ r in Set.pi Set.univ (fun _ : Fin m ↦ Set.Ici (0 : ℝ)), φ (∑ j, r j) =
        ∫⁻ t in Set.Ioi (0 : ℝ), φ t * ENNReal.ofReal (t ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
      simpa only [Nat.add_sub_cancel] using simplex_lintegral_eq (m' := n) hφ_meas
    have h1d_le : ∫⁻ t in Set.Ioi (0 : ℝ),
          φ t * ENNReal.ofReal (t ^ (m - 1) / ((m - 1).factorial : ℝ)) ≤ ENNReal.ofReal M_bd := by
      let K_front : ℝ := C_eul * (6 * max 1 s⁻¹) ^ m / ((m - 1).factorial : ℝ)
      have hK_front : 0 ≤ K_front := by positivity
      have hpt : ∫⁻ t in Set.Ioi (0 : ℝ),
            φ t * ENNReal.ofReal (t ^ (m - 1) / ((m - 1).factorial : ℝ)) ≤
          ENNReal.ofReal K_front * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal
            (min (A * Real.exp (-t)) (A⁻¹ * Real.exp t) * (1 + t) ^ (2 * m - 1)) := by
        rw [← lintegral_const_mul _ (by
          fun_prop : Measurable fun t : ℝ ↦
            ENNReal.ofReal (min (A * Real.exp (-t)) (A⁻¹ * Real.exp t) * (1 + t) ^ (2 * m - 1)))]
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK_front]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_m : (1 + t) ^ m * t ^ (m - 1) ≤ (1 + t) ^ (2 * m - 1) := by
          calc (1 + t) ^ m * t ^ (m - 1)
            _ ≤ (1 + t) ^ m * (1 + t) ^ (m - 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 (by linarith) _)
                  (pow_nonneg (by linarith) m)
            _ = (1 + t) ^ (2 * m - 1) := by rw [← pow_add]; congr 1; omega
        calc C_eul * (6 * max 1 s⁻¹) ^ m * min (A * Real.exp (-t)) (A⁻¹ * Real.exp t) *
              (1 + t) ^ m * (t ^ (m - 1) / ((m - 1).factorial : ℝ))
          _ = K_front * (min (A * Real.exp (-t)) (A⁻¹ * Real.exp t) *
                ((1 + t) ^ m * t ^ (m - 1))) := by dsimp only [K_front]; ring
          _ ≤ K_front * (min (A * Real.exp (-t)) (A⁻¹ * Real.exp t) * (1 + t) ^ (2 * m - 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_m (by positivity)) hK_front
      refine hpt.trans ?_
      refine (mul_le_mul_of_nonneg_left (lintegral_1d_min_exp_bound (2 * m - 1) hA)
        zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul hK_front]; congr 1; dsimp only [M_bd, C, K_front, K0, A]
      rw [show 2 * m - 1 + 1 = 2 * m by omega, mul_pow]; ring
    exact hsum_box.trans (hcov.trans_le (hcov_le.trans (hsimp.trans_le h1d_le)))
  exact ⟨summable_of_sum_le hterm_nn hfin_le, Real.tsum_le_of_sum_le hterm_nn hfin_le⟩

/-- Literal `s⁻¹ ^ m` corollary of `product_variation_le` for `0 < s ≤ 1`. -/
theorem product_variation_le_of_le_one {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ {lam : ℕ → ℝ} {C1 s tau : ℝ},
      Antitone lam → (∀ i, 0 ≤ lam i) → 0 < C1 → 0 < s → s ≤ 1 → 0 < tau →
      (∀ i, lam i ≤ C1 * (i + 1 : ℝ) ^ (-s)) →
      Summable (fun α : Fin m → ℕ ↦
        |mixedDiff (fun β ↦ (∏ j : Fin m, lam (β j)) /
          (tau + ∏ j : Fin m, lam (β j))) α| *
        ∏ j : Fin m, Real.log (Real.exp 1 + (α j + 1 : ℝ))) ∧
      ∑' α : Fin m → ℕ,
        |mixedDiff (fun β ↦ (∏ j : Fin m, lam (β j)) /
          (tau + ∏ j : Fin m, lam (β j))) α| *
        ∏ j : Fin m, Real.log (Real.exp 1 + (α j + 1 : ℝ)) ≤
          C * (Real.log (Real.exp 1 + C1 ^ m / tau)) ^ (2 * m - 1) / s ^ m := by
  obtain ⟨C, hC, hvar⟩ := product_variation_le hm
  refine ⟨C, hC, fun {lam C1 s tau} hAnti hnn hC1 hs hs1 htau hdecay ↦ ?_⟩
  obtain ⟨hSum, hle⟩ := hvar hAnti hnn hC1 hs htau hdecay
  have hmax : max 1 s⁻¹ = s⁻¹ := max_eq_right ((one_le_inv₀ hs).mpr hs1)
  rw [hmax, inv_pow, ← div_eq_mul_inv] at hle
  exact ⟨hSum, hle⟩

/-- Counterexample refuting the literal unbounded-`s` `s⁻¹` bound claimed in
`\label{lem:product_variation}` (`main.tex:1000`): at `m = 1, C₁ = 1, τ = 1` with
`λ_i = (i + 1)^{-s}`, the `α = 0` term stays bounded below by `1 / 4` as `s → ∞`,
while `C * log(e + 1) / s → 0`. -/
theorem not_product_variation_le_unbounded_s :
    ¬ ∃ C > 0, ∀ {lam : ℕ → ℝ} {C1 s tau : ℝ},
      Antitone lam → (∀ i, 0 ≤ lam i) → 0 < C1 → 0 < s → 0 < tau →
      (∀ i, lam i ≤ C1 * (i + 1 : ℝ) ^ (-s)) →
      ∑' α : Fin 1 → ℕ,
        |mixedDiff (fun β ↦ (∏ j : Fin 1, lam (β j)) /
          (tau + ∏ j : Fin 1, lam (β j))) α| *
        ∏ j : Fin 1, Real.log (Real.exp 1 + (α j + 1 : ℝ)) ≤
          C * (Real.log (Real.exp 1 + C1 ^ 1 / tau)) ^ (2 * 1 - 1) / s ^ 1 := by
  rintro ⟨C, hC, hbound⟩
  let s : ℝ := max 2 (8 * C * Real.log (Real.exp 1 + 1))
  have hs : 0 < s := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hs2 : 2 ≤ s := le_max_left _ _
  let lam : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) ^ (-s)
  have hAnti : Antitone lam := fun i j hij ↦
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
  have hnn (i : ℕ) : 0 ≤ lam i := Real.rpow_nonneg (by positivity) _
  have hdec (i : ℕ) : lam i ≤ 1 * (i + 1 : ℝ) ^ (-s) := by simp [lam]
  have hSumm := (product_variation_le (m := 1) le_rfl).choose_spec.2 hAnti hnn zero_lt_one hs
    zero_lt_one hdec |>.1
  have h_le := hbound hAnti hnn zero_lt_one hs zero_lt_one hdec
  let term : (Fin 1 → ℕ) → ℝ := fun α ↦
    |mixedDiff (fun β ↦ (∏ j : Fin 1, lam (β j)) / (1 + ∏ j : Fin 1, lam (β j))) α| *
    ∏ j : Fin 1, Real.log (Real.exp 1 + (α j + 1 : ℝ))
  have hterm_nn (α : Fin 1 → ℕ) : 0 ≤ term α := mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun j _ ↦ zero_le_one.trans (one_le_log_exp_one_add_nat _))
  have h0_le : term (fun _ ↦ 0) ≤ ∑' α : Fin 1 → ℕ, term α := by
    simpa using hSumm.sum_le_tsum {(fun _ : Fin 1 ↦ 0)} (fun α _ ↦ hterm_nn α)
  have hdiff0 : |mixedDiff (fun β ↦ (∏ j : Fin 1, lam (β j)) /
      (1 + ∏ j : Fin 1, lam (β j))) (fun _ ↦ 0)| ≥ 1 / 4 := by
    rw [mixedDiff_eq_sum]
    have hpow : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 1) ∈ t
      · right; ext j; fin_cases j; simp [h0]
      · left; ext j; fin_cases j; simp [h0]
    rw [hpow, Finset.sum_pair (by decide)]
    simp only [Finset.card_empty, Finset.card_singleton, Nat.sub_zero, pow_one, Nat.sub_self,
      pow_zero, one_mul, Finset.notMem_empty, ↓reduceIte, Finset.mem_singleton,
      Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, neg_mul]
    have hl0 : lam 0 = 1 := by simp [lam]
    have hl1 : lam 1 ≤ 1 / 4 := by
      dsimp only [lam]; norm_num
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (show -s ≤ -2 by linarith)).trans_eq ?_
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    have hq0 : lam 0 / (1 + lam 0) = 1 / 2 := by rw [hl0]; norm_num
    have hq1 : lam 1 / (1 + lam 1) ≤ 1 / 4 := (div_le_self (hnn 1) (by linarith [hnn 1])).trans hl1
    rw [hq0, abs_of_nonpos (by linarith)]; linarith
  have hterm0 : 1 / 4 ≤ term (fun _ ↦ 0) := by
    have hlog0 : (1 : ℝ) ≤ ∏ j : Fin 1, Real.log (Real.exp 1 + ((0 : ℕ) + 1 : ℝ)) := by
      simpa using one_le_log_exp_one_add_nat 0
    have : 1 / 4 * 1 ≤ term (fun _ ↦ 0) :=
      mul_le_mul hdiff0 hlog0 zero_le_one (by positivity)
    linarith
  have hrhs_lt : C * (Real.log (Real.exp 1 + 1 ^ 1 / 1)) ^ (2 * 1 - 1) / s ^ 1 ≤ 1 / 8 := by
    simp only [pow_one, one_div, div_one, Nat.mul_one]
    rw [div_le_iff₀ hs]
    have hs8 : 8 * C * Real.log (Real.exp 1 + 1) ≤ s := le_max_right _ _
    linarith
  linarith

end EulerAndProductVariation

/-! ### 5. Main Multivariate Product Kernel Lebesgue Bound -/

section MainTheorem

/-- Polylogarithmic Lebesgue constant bound for stationary Fourier-diagonal product kernels: for
`1 ≤ m`, `k₀` satisfying `IsStationaryBoundedKernel k₀ κ`
with 1D real Fourier eigenfunctions and antitone eigenvalues, `productMercer hm M₀` satisfies
`lebesgueConst (productMercer hm M₀) tau ≤ C(m) * log(e + κ ^ m / tau) ^ (2 * m - 1)`. -/
theorem lebesgueConst_productKernel_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ {k₀ : unitCube 1 → unitCube 1 → ℝ} {κ tau : ℝ}
      (_hk : IsStationaryBoundedKernel k₀ κ) (M₀ : MercerDecomposition k₀ witnessMeasure),
      M₀.eigenfun = realFourierBasis1D → Antitone M₀.eigenval → 0 < tau →
      lebesgueConst (productMercer hm M₀) tau ≤
        C * (Real.log (Real.exp 1 + κ ^ m / tau)) ^ (2 * m - 1) := by
  obtain ⟨C_var, hC_var, hvar⟩ := product_variation_le hm
  refine ⟨6 ^ m * C_var, by positivity, fun {k₀ κ tau} hk M₀ hφ₀ hAnti htau ↦ ?_⟩
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  obtain ⟨_, hκ, hmu⟩ := hasPolyEigendecay_one_of_antitone hk M₀ hAnti
  have hdec (i : ℕ) : M₀.eigenval i ≤ κ * (i + 1 : ℝ) ^ (-1 : ℝ) := by
    simpa using hmu i
  obtain ⟨hSum, htsum_le⟩ := hvar hAnti M₀.eigenval_nonneg hκ zero_lt_one htau hdec
  have h1 := lebesgueConst_productMercer_realFourier_le hm M₀ hφ₀ htau hSum
  have hmax1 : (max (1 : ℝ) (1 : ℝ)⁻¹) ^ m = 1 := by simp
  rw [hmax1, mul_one] at htsum_le
  exact h1.trans ((mul_le_mul_of_nonneg_left htsum_le (by positivity)).trans_eq (by ring))

end MainTheorem

end Papers.arxiv_2605_05967

end
