module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexuan Liu, "Trident Tableaux for
   Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux",
   arXiv:2609.28892, https://arxiv.org/abs/2609.28892v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2609_28892.Tableaux

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Data.Nat.Choose.Central
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.Data.List.OfFn

/-!
# Ordinary Generating Function and Enumeration of Trident-Shape Tableaux

This module formalizes the binomial–Catalan closed-form sequence, the formal power series and
real-analytic ordinary generating function $A(z) = \sum_{n \ge 2} \binom{n}{2} C_{n-1} z^n =
\frac{z^2}{(1 - 4z)^{3/2}}$, and the exact enumeration
$2 |\mathcal{Y}_n| = (2n + 1) \binom{2n}{n} - 4^n$ of trident-shape tableaux from Hexuan Liu,
*Trident Tableaux for Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall
Tableaux* (`arXiv:2609.28892v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_28892.tridentFormula`: the closed-form count $\binom{n}{2} C_{n-1}$,
  together with `tridentFormula_add_two` identifying `tridentFormula (n + 2)` with
  $(2n + 1) \binom{2n}{n}$ and initial values through $n = 7$.
- `Papers.arxiv_2609_28892.catalanSeries`, `Papers.arxiv_2609_28892.centralBinomSeries`, and
  `Papers.arxiv_2609_28892.tridentOGF`: formal power series over `ℚ`, satisfying
  `tridentOGF = X ^ 2 * centralBinomSeries ^ 3` and `tridentOGF ^ 2 * (1 - 4 • X) ^ 3 = X ^ 4`.
- `Papers.arxiv_2609_28892.hasSum_tridentFormula`: real-analytic generating function identity
  $\sum_{n=0}^\infty \binom{n}{2} C_{n-1} z^n = z^2 / (1 - 4z)^{3/2}$ for $|z| < 1/4$.
- `Papers.arxiv_2609_28892.tridentShapeEquivDyckGap`, `Papers.arxiv_2609_28892.dyckUSum`,
  `Papers.arxiv_2609_28892.two_mul_card_tridentShapeTableau`, and
  `Papers.arxiv_2609_28892.card_tridentShapeTableau_cast_rat`: Dyck-word gap bijection and
  closed-form cardinality of `TridentShapeTableau n`.

## Source correspondence

- `arxiv.tex` §1 (lines 118–127): `tridentFormula`, `tridentFormula_add_two`, initial values
  `tridentFormula_two` through `tridentFormula_seven`, `tridentOGF`,
  `tridentOGF_eq_X_sq_mul_centralBinomSeries_cube`, `tridentOGF_sq_mul_one_sub_four_X_cube`,
  `hasSum_tridentFormula`.
- `arxiv.tex` §5 (lines 459–481): `tridentShapeEquivDyckGap`, `dyckUSum`,
  `two_mul_card_tridentShapeTableau`, `card_tridentShapeTableau_cast_rat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28892

open Finset

/-! ### Binomial–Catalan coefficient identities -/

/-- Closed-form sequence $\binom{n}{2} C_{n-1}$ enumerating trident tableaux with $n$ columns for
$n \ge 2$ (and vanishing at $n = 0, 1$). -/
def tridentFormula (n : ℕ) : ℕ := n.choose 2 * catalan (n - 1)

theorem tridentFormula_def (n : ℕ) : tridentFormula n = n.choose 2 * catalan (n - 1) := by rfl
@[simp] theorem tridentFormula_zero : tridentFormula 0 = 0 := by rw [tridentFormula_def]; simp
@[simp] theorem tridentFormula_one : tridentFormula 1 = 0 := by rw [tridentFormula_def]; simp
@[simp] theorem tridentFormula_two : tridentFormula 2 = 1 := by
  rw [tridentFormula_def, show 2 - 1 = 1 by rfl, catalan_one]; decide

private theorem two_mul_choose_two_add_two (n : ℕ) :
    2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]; linarith

/-- Shifted identity $\binom{n+2}{2} C_{n+1} = (2n + 1) \binom{2n}{n}$ for all $n$. -/
theorem tridentFormula_add_two (n : ℕ) :
    tridentFormula (n + 2) = (2 * n + 1) * (2 * n).choose n := by
  apply Nat.eq_of_mul_eq_mul_left zero_lt_two
  have hc := succ_mul_catalan_eq_centralBinom (n + 1)
  have hb := Nat.succ_mul_centralBinom_succ n
  calc
    2 * tridentFormula (n + 2)
      = (n + 1) * ((n + 2) * catalan (n + 1)) := by
          rw [tridentFormula_def, show n + 2 - 1 = n + 1 by omega, ← mul_assoc,
            two_mul_choose_two_add_two]; ring
    _ = 2 * ((2 * n + 1) * (2 * n).choose n) := by
          rw [hc, hb, Nat.centralBinom_eq_two_mul_choose]; ring

theorem tridentFormula_three : tridentFormula 3 = 6 := by rw [tridentFormula_add_two 1]; decide
theorem tridentFormula_four : tridentFormula 4 = 30 := by rw [tridentFormula_add_two 2]; decide
theorem tridentFormula_five : tridentFormula 5 = 140 := by rw [tridentFormula_add_two 3]; decide
theorem tridentFormula_six : tridentFormula 6 = 630 := by rw [tridentFormula_add_two 4]; decide
theorem tridentFormula_seven : tridentFormula 7 = 2772 := by rw [tridentFormula_add_two 5]; decide

/-! ### Formal power series ordinary generating function -/

/-- Ordinary generating series $\sum_{n \ge 0} C_n X^n$ of the Catalan numbers over `ℚ`. -/
noncomputable def catalanSeries : PowerSeries ℚ := PowerSeries.mk fun n ↦ (catalan n : ℚ)

theorem catalanSeries_def : catalanSeries = PowerSeries.mk fun n ↦ (catalan n : ℚ) := by rfl
@[simp] theorem coeff_catalanSeries (n : ℕ) :
    PowerSeries.coeff n catalanSeries = (catalan n : ℚ) := by
  rw [catalanSeries_def, PowerSeries.coeff_mk]

/-- Ordinary generating series $\sum_{n \ge 0} \binom{2n}{n} X^n$ of the central binomial
coefficients over `ℚ`. -/
noncomputable def centralBinomSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ ((2 * n).choose n : ℚ)

theorem centralBinomSeries_def :
    centralBinomSeries = PowerSeries.mk fun n ↦ ((2 * n).choose n : ℚ) := by rfl
@[simp] theorem coeff_centralBinomSeries (n : ℕ) :
    PowerSeries.coeff n centralBinomSeries = ((2 * n).choose n : ℚ) := by
  rw [centralBinomSeries_def, PowerSeries.coeff_mk]

/-- Formal ordinary generating function $\sum_{n \ge 0} \binom{n}{2} C_{n-1} X^n$ over `ℚ`. -/
noncomputable def tridentOGF : PowerSeries ℚ := PowerSeries.mk fun n ↦ (tridentFormula n : ℚ)

theorem tridentOGF_def : tridentOGF = PowerSeries.mk fun n ↦ (tridentFormula n : ℚ) := by rfl
@[simp] theorem coeff_tridentOGF (n : ℕ) :
    PowerSeries.coeff n tridentOGF = (tridentFormula n : ℚ) := by
  rw [tridentOGF_def, PowerSeries.coeff_mk]

/-- Quadratic functional equation $1 + X C(X)^2 = C(X)$ for the Catalan generating series. -/
theorem one_add_X_mul_catalanSeries_sq :
    1 + PowerSeries.X * catalanSeries ^ 2 = catalanSeries := by
  ext n; cases n with
  | zero => simp [catalan_zero]
  | succ m =>
    have h0 : PowerSeries.coeff (m + 1) (1 : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_one, ite_eq_right_iff]; intro h; exact absurd h (Nat.succ_ne_zero m)
    rw [map_add, h0, zero_add, PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
      coeff_catalanSeries, catalan_succ' m, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [coeff_catalanSeries, coeff_catalanSeries, Nat.cast_mul]

/-- Square identity $(1 - 2 X C(X))^2 = 1 - 4 X$ in `PowerSeries ℚ`. -/
theorem sq_one_sub_two_X_mul_catalanSeries :
    (1 - 2 • ((PowerSeries.X : PowerSeries ℚ) * catalanSeries)) ^ 2 =
      1 - 4 • (PowerSeries.X : PowerSeries ℚ) := by
  have hC := one_add_X_mul_catalanSeries_sq
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination (4 : PowerSeries ℚ) * PowerSeries.X * hC

private theorem derivative_X_mul_catalanSeries :
    PowerSeries.derivative (R := ℚ) (PowerSeries.X * catalanSeries) = centralBinomSeries := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul, coeff_catalanSeries,
    coeff_centralBinomSeries, ← Nat.centralBinom_eq_two_mul_choose]
  have h : catalan n * (n + 1) = n.centralBinom := by
    rw [mul_comm]; exact succ_mul_catalan_eq_centralBinom n
  exact_mod_cast h

/-- Reciprocal identity $(1 - 2 X C(X)) B(X) = 1$, relating `catalanSeries` and
`centralBinomSeries`. -/
theorem one_sub_two_X_mul_catalanSeries_mul_centralBinomSeries :
    (1 - 2 • (PowerSeries.X * catalanSeries)) * centralBinomSeries = 1 := by
  set R : PowerSeries ℚ := 1 - 2 • (PowerSeries.X * catalanSeries)
  have hDR : PowerSeries.derivative (R := ℚ) R = -(2 • centralBinomSeries) := by
    rw [show R = 1 - 2 • (PowerSeries.X * catalanSeries) from rfl, map_sub,
      PowerSeries.derivative_one, zero_sub, map_nsmul, derivative_X_mul_catalanSeries]
  have hD1 : PowerSeries.derivative (R := ℚ) (R ^ 2) = -(4 • (1 : PowerSeries ℚ)) := by
    rw [sq_one_sub_two_X_mul_catalanSeries, map_sub, PowerSeries.derivative_one, zero_sub,
      map_nsmul, PowerSeries.derivative_X]
  have hD2 : PowerSeries.derivative (R := ℚ) (R ^ 2) = -(4 • (R * centralBinomSeries)) := by
    rw [PowerSeries.derivative_pow, Nat.cast_ofNat, pow_one, hDR]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  have h4 : (4 : ℚ) • (R * centralBinomSeries) = (4 : ℚ) • (1 : PowerSeries ℚ) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_ofNat]
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using neg_inj.mp (hD2.symm.trans hD1)
  exact (smul_right_inj (by norm_num : (4 : ℚ) ≠ 0)).mp h4

/-- Algebraic equation $B(X)^2 (1 - 4 X) = 1$ for `centralBinomSeries`. -/
theorem centralBinomSeries_sq_mul_one_sub_four_X :
    centralBinomSeries ^ 2 * (1 - 4 • PowerSeries.X) = 1 := by
  rw [← sq_one_sub_two_X_mul_catalanSeries, ← mul_pow, mul_comm,
    one_sub_two_X_mul_catalanSeries_mul_centralBinomSeries, one_pow]

private theorem derivative_centralBinomSeries :
    PowerSeries.derivative (R := ℚ) centralBinomSeries = 2 • centralBinomSeries ^ 3 := by
  have hsq := centralBinomSeries_sq_mul_one_sub_four_X
  have h0 : PowerSeries.derivative (R := ℚ)
      (centralBinomSeries ^ 2 * (1 - 4 • PowerSeries.X)) = 0 := by
    rw [hsq, PowerSeries.derivative_one]
  rw [Derivation.leibniz, PowerSeries.derivative_pow, Nat.cast_ofNat, pow_one] at h0
  have h1 : PowerSeries.derivative (R := ℚ) (1 - 4 • (PowerSeries.X : PowerSeries ℚ)) = -4 := by
    rw [map_sub, PowerSeries.derivative_one, zero_sub, map_nsmul, PowerSeries.derivative_X]
    simp [nsmul_eq_mul]
  rw [h1] at h0
  have hmul : (2 : ℚ) • PowerSeries.derivative (R := ℚ) centralBinomSeries =
      (2 : ℚ) • (2 • centralBinomSeries ^ 3) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_ofNat]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h0 hsq ⊢
    linear_combination centralBinomSeries * h0 -
      (2 : PowerSeries ℚ) * PowerSeries.derivative (R := ℚ) centralBinomSeries * hsq
  exact (smul_right_inj (by norm_num : (2 : ℚ) ≠ 0)).mp hmul

/-- Coefficient expansion $B(X)^3 = \sum_{n \ge 0} (2n + 1) \binom{2n}{n} X^n$ of the cube of
`centralBinomSeries`. -/
theorem centralBinomSeries_cube :
    centralBinomSeries ^ 3 = PowerSeries.mk fun n ↦ ((2 * n + 1) * (2 * n).choose n : ℚ) := by
  ext n
  have hD := congrArg (PowerSeries.coeff n) derivative_centralBinomSeries
  rw [PowerSeries.coeff_derivative, coeff_centralBinomSeries, map_nsmul, nsmul_eq_mul,
    Nat.cast_ofNat] at hD
  rw [PowerSeries.coeff_mk]
  have hb : (((2 * (n + 1)).choose (n + 1) : ℚ)) * (n + 1 : ℚ) =
      2 * ((2 * n + 1 : ℚ) * ((2 * n).choose n : ℚ)) := by
    have hnat : (n + 1).centralBinom * (n + 1) = 2 * ((2 * n + 1) * n.centralBinom) := by
      linarith [Nat.succ_mul_centralBinom_succ n]
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hnat
    exact_mod_cast hnat
  linarith [hD, hb]

/-- Formal generating function factorization $A(X) = X^2 B(X)^3$. -/
theorem tridentOGF_eq_X_sq_mul_centralBinomSeries_cube :
    tridentOGF = PowerSeries.X ^ 2 * centralBinomSeries ^ 3 := by
  ext n; cases n with
  | zero => simp
  | succ m => cases m with
    | zero =>
      rw [coeff_tridentOGF, tridentFormula_one, Nat.cast_zero, pow_two, mul_assoc,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
    | succ k =>
      rw [coeff_tridentOGF, tridentFormula_add_two k, pow_two, mul_assoc,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, centralBinomSeries_cube,
        PowerSeries.coeff_mk]
      push_cast; ring

/-- Polynomial equation $A(X)^2 (1 - 4 X)^3 = X^4$ satisfied by `tridentOGF`. -/
theorem tridentOGF_sq_mul_one_sub_four_X_cube :
    tridentOGF ^ 2 * (1 - 4 • PowerSeries.X) ^ 3 = PowerSeries.X ^ 4 := by
  rw [tridentOGF_eq_X_sq_mul_centralBinomSeries_cube]
  calc
    (PowerSeries.X ^ 2 * centralBinomSeries ^ 3) ^ 2 * (1 - 4 • PowerSeries.X) ^ 3
      = PowerSeries.X ^ 4 * (centralBinomSeries ^ 2 * (1 - 4 • PowerSeries.X)) ^ 3 := by ring
    _ = PowerSeries.X ^ 4 := by rw [centralBinomSeries_sq_mul_one_sub_four_X, one_pow, mul_one]

/-! ### Real-analytic ordinary generating function -/

private theorem ring_choose_add_half_mul_four_pow (n : ℕ) :
    Ring.choose ((n : ℝ) + 1 / 2) n * (4 : ℝ) ^ n =
      ((2 * n + 1) * (2 * n).choose n : ℕ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep := Ring.choose_add_smul_choose ((k : ℝ) + 1 / 2) k 1
    rw [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      show (k : ℝ) + 1 / 2 + 1 = ((k + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring] at hstep
    apply mul_left_cancel₀ (by positivity : (k + 1 : ℝ) ≠ 0)
    have hb : ((k + 1) * (k + 1).centralBinom : ℝ) =
        2 * (2 * k + 1) * (k.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    rw [← Nat.centralBinom_eq_two_mul_choose] at ih ⊢
    calc
      (k + 1 : ℝ) * (Ring.choose (((k + 1 : ℕ) : ℝ) + 1 / 2) (k + 1) * (4 : ℝ) ^ (k + 1))
        = (((k + 1 : ℕ) : ℝ) + 1 / 2) * 4 * (Ring.choose ((k : ℝ) + 1 / 2) k * (4 : ℝ) ^ k) := by
            rw [pow_succ, show (k + 1 : ℝ) = (k : ℝ) + 1 by norm_num, ← mul_assoc, hstep]; ring
      _ = (k + 1 : ℝ) * (((2 * (k + 1) + 1) * (k + 1).centralBinom : ℕ) : ℝ) := by
            rw [ih]; push_cast; linear_combination -(2 * (k : ℝ) + 3) * hb

/-- Real-analytic ordinary generating function identity: for every real `z` with `|z| < 1 / 4`,
$\sum_{n=0}^\infty \binom{n}{2} C_{n-1} z^n = \frac{z^2}{(1 - 4z)^{3/2}}$. -/
theorem hasSum_tridentFormula {z : ℝ} (hz : |z| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (tridentFormula n : ℝ) * z ^ n)
      (z ^ 2 / (1 - 4 * z) ^ ((3 : ℝ) / 2)) := by
  have hy : 4 * z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact ENNReal.ofReal_lt_one.mpr (by linarith)
  have hball :=
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero ((3 : ℝ) / 2)).hasSum hy
  rw [zero_add] at hball
  have hshift : HasSum (fun n : ℕ ↦ (tridentFormula (n + 2) : ℝ) * z ^ (n + 2))
      (z ^ 2 / (1 - 4 * z) ^ ((3 : ℝ) / 2)) := by
    have hmul := hball.mul_left (z ^ 2)
    rw [mul_one_div] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    simp only [FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
      smul_eq_mul]
    rw [mul_pow, show (3 : ℝ) / 2 + (n : ℝ) - 1 = (n : ℝ) + 1 / 2 by ring,
      tridentFormula_add_two, ← ring_choose_add_half_mul_four_pow, pow_add]; ring
  rw [← hasSum_nat_add_iff' 2]
  have hinit : ∑ i ∈ Finset.range 2, (tridentFormula i : ℝ) * z ^ i = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  simpa [hinit] using hshift

/-! ### Dyck-word gap bijection and enumeration of `TridentShapeTableau n` -/

private theorem lt_succAbove_iff_val_le {m : ℕ} (b : Fin (m + 1)) (x : Fin m) :
    b < b.succAbove x ↔ b.val ≤ x.val := by
  rcases lt_or_ge x.castSucc b with h | h
  · rw [Fin.succAbove_of_castSucc_lt b x h]
    have hlt : x.val < b.val := h
    simp only [Fin.lt_def]; omega
  · rw [Fin.succAbove_of_le_castSucc b x h]
    have hle : b.val ≤ x.val := h
    simp only [Fin.lt_def, Fin.val_succ]; omega

private def predAboveNe {m : ℕ} (b p : Fin (m + 1)) (hp : p ≠ b) : Fin m :=
  if h : p < b then ⟨p.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ b.isLt)⟩
  else ⟨p.val - 1, by
    have hbp : b.val < p.val := lt_of_le_of_ne (not_lt.mp h) (Fin.val_ne_of_ne hp.symm); omega⟩

private theorem succAbove_predAboveNe {m : ℕ} (b p : Fin (m + 1)) (hp : p ≠ b) :
    b.succAbove (predAboveNe b p hp) = p := by
  dsimp only [predAboveNe]; split_ifs with h
  · have hcs : (⟨p.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ b.isLt)⟩ : Fin m).castSucc < b := h
    rw [Fin.succAbove_of_castSucc_lt b _ hcs]; rfl
  · have hbp : b.val < p.val := lt_of_le_of_ne (not_lt.mp h) (Fin.val_ne_of_ne hp.symm)
    have hcs : b ≤ (⟨p.val - 1, by omega⟩ : Fin m).castSucc := by change b.val ≤ p.val - 1; omega
    rw [Fin.succAbove_of_le_castSucc b _ hcs]; ext; simp only [Fin.val_succ]; omega

private theorem nthPos_strictMono {s : DyckStep} {l : List DyckStep} {n : ℕ}
    (hc : l.count s = n) : StrictMono fun j : Fin n ↦ nthPos s l j.val := by
  intro i j hij; by_contra hge
  have hle := (count_take_le_iff_le_nthPos (by omega : i.val < l.count s)
    (nthPos s l j.val)).mpr (not_lt.mp hge)
  rw [count_take_nthPos (by omega : j.val < l.count s)] at hle
  exact absurd hle (not_le_of_gt hij)

private theorem nthPos_U_lt_nthPos_D {P : DyckWord} {n : ℕ} (hP : P.semilength = n) (j : Fin n) :
    nthPos .U P.toList j.val < nthPos .D P.toList j.val := by
  have hcU : P.toList.count .U = n := hP
  have hcD : P.toList.count .D = n := P.semilength_eq_count_D.symm.trans hP
  have hjU : j.val < P.toList.count .U := by omega
  have hjD : j.val < P.toList.count .D := by omega
  set d := nthPos .D P.toList j.val
  have hbal := P.count_D_le_count_U (d + 1)
  rw [List.take_add_one, nthPos_getElem? hjD, Option.toList_some, List.count_append,
    List.count_append, count_take_nthPos hjD] at hbal
  simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte, beq_iff_eq,
    reduceCtorEq, add_zero] at hbal
  by_contra hge
  have := (count_take_le_iff_le_nthPos hjU d).mpr (not_lt.mp hge); omega

private theorem nthPos_D_ne_nthPos_U {P : DyckWord} {n : ℕ} (hP : P.semilength = n)
    (i j : Fin n) :
    nthPos .D P.toList i.val ≠ nthPos .U P.toList j.val := by
  intro heq
  have hcU : P.toList.count .U = n := hP
  have hcD : P.toList.count .D = n := P.semilength_eq_count_D.symm.trans hP
  have hD := nthPos_getElem? (s := .D) (by omega : i.val < P.toList.count .D)
  have hU := nthPos_getElem? (s := .U) (by omega : j.val < P.toList.count .U)
  rw [heq, hU] at hD; nomatch hD

private def tableauOfDyckGap {n : ℕ} (P : {P : DyckWord // P.semilength = n}) (c : Fin n)
    (g : Fin (nthPos .U P.1.toList c.val + 1)) : TridentShapeTableau n :=
  have hcU : P.1.toList.count .U = n := P.2
  have hcD : P.1.toList.count .D = n := P.1.semilength_eq_count_D.symm.trans P.2
  have hlen : P.1.toList.length = 2 * n :=
    P.1.two_mul_semilength_eq_length.symm.trans (by rw [P.2])
  let b : Fin (2 * n + 1) := ⟨g.val, by
    have := nthPos_lt_length (s := .U) (by omega : c.val < P.1.toList.count .U)
    omega⟩
  let uPos : Fin n → Fin (2 * n) := fun j ↦ ⟨nthPos .U P.1.toList j.val, by
    have := nthPos_lt_length (s := .U) (by omega : j.val < P.1.toList.count .U)
    omega⟩
  let dPos : Fin n → Fin (2 * n) := fun j ↦ ⟨nthPos .D P.1.toList j.val, by
    have := nthPos_lt_length (s := .D) (by omega : j.val < P.1.toList.count .D)
    omega⟩
  { top := fun j ↦ b.succAbove (dPos j)
    middle := fun j ↦ b.succAbove (uPos j)
    bottomCol := c
    bottom := b
    top_strictMono := (Fin.strictMono_succAbove b).comp (nthPos_strictMono hcD)
    middle_strictMono := (Fin.strictMono_succAbove b).comp (nthPos_strictMono hcU)
    middle_lt_top := fun j ↦ Fin.strictMono_succAbove b (nthPos_U_lt_nthPos_D P.2 j)
    bottom_lt_middle := (lt_succAbove_iff_val_le b (uPos c)).mpr (Nat.le_of_lt_succ g.isLt)
    disjoint_top_middle := fun i j h ↦
      nthPos_D_ne_nthPos_U P.2 i j (congrArg Fin.val ((Fin.strictMono_succAbove b).injective h))
    bottom_ne_top := fun j ↦ (b.succAbove_ne (dPos j)).symm
    bottom_ne_middle := fun j ↦ (b.succAbove_ne (uPos j)).symm }

private def dyckStepAt {n : ℕ} (T : TridentShapeTableau n) (i : Fin (2 * n)) : DyckStep :=
  if T.rowSymbolAt (T.bottom.succAbove i) = .middle then .U else .D

private def toDyckList {n : ℕ} (T : TridentShapeTableau n) : List DyckStep :=
  List.ofFn (dyckStepAt T)

private def uIdx {n : ℕ} (T : TridentShapeTableau n) (j : Fin n) : Fin (2 * n) :=
  predAboveNe T.bottom (T.middle j) (T.bottom_ne_middle j).symm

private def dIdx {n : ℕ} (T : TridentShapeTableau n) (j : Fin n) : Fin (2 * n) :=
  predAboveNe T.bottom (T.top j) (T.bottom_ne_top j).symm

@[simp] private theorem succAbove_uIdx {n : ℕ} (T : TridentShapeTableau n) (j : Fin n) :
    T.bottom.succAbove (uIdx T j) = T.middle j :=
  succAbove_predAboveNe T.bottom (T.middle j) (T.bottom_ne_middle j).symm

@[simp] private theorem succAbove_dIdx {n : ℕ} (T : TridentShapeTableau n) (j : Fin n) :
    T.bottom.succAbove (dIdx T j) = T.top j :=
  succAbove_predAboveNe T.bottom (T.top j) (T.bottom_ne_top j).symm

private theorem uIdx_strictMono {n : ℕ} (T : TridentShapeTableau n) : StrictMono (uIdx T) :=
  fun _ _ h ↦
    (Fin.strictMono_succAbove T.bottom).lt_iff_lt.mp (by simpa using T.middle_strictMono h)

private theorem dIdx_strictMono {n : ℕ} (T : TridentShapeTableau n) : StrictMono (dIdx T) :=
  fun _ _ h ↦
    (Fin.strictMono_succAbove T.bottom).lt_iff_lt.mp (by simpa using T.top_strictMono h)

private theorem uIdx_lt_dIdx {n : ℕ} (T : TridentShapeTableau n) (j : Fin n) :
    uIdx T j < dIdx T j :=
  (Fin.strictMono_succAbove T.bottom).lt_iff_lt.mp (by simpa using T.middle_lt_top j)

private theorem dyckStepAt_eq_U_iff {n : ℕ} (T : TridentShapeTableau n) (i : Fin (2 * n)) :
    dyckStepAt T i = .U ↔ ∃ j : Fin n, uIdx T j = i := by
  simp only [dyckStepAt, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not,
    T.rowSymbolAt_eq_middle_iff]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, (Fin.strictMono_succAbove T.bottom).injective (by simp [hj])⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, by rw [← hj, succAbove_uIdx]⟩⟩

private theorem dyckStepAt_eq_D_iff {n : ℕ} (T : TridentShapeTableau n) (i : Fin (2 * n)) :
    dyckStepAt T i = .D ↔ ∃ j : Fin n, dIdx T j = i := by
  simp only [dyckStepAt, ite_eq_right_iff, reduceCtorEq, imp_false]
  have hns : T.rowSymbolAt (T.bottom.succAbove i) ≠ .star := by
    rw [ne_eq, T.rowSymbolAt_eq_star_iff]; exact T.bottom.succAbove_ne i
  have htop : ¬ T.rowSymbolAt (T.bottom.succAbove i) = .middle ↔
      T.rowSymbolAt (T.bottom.succAbove i) = .top := by
    rcases RowSymbol.trichotomy (T.rowSymbolAt (T.bottom.succAbove i)) with h | h | h <;> simp_all
  rw [htop, T.rowSymbolAt_eq_top_iff]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, (Fin.strictMono_succAbove T.bottom).injective (by simp [hj])⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, by rw [← hj, succAbove_dIdx]⟩⟩

private theorem count_take_toDyckList_eq {n : ℕ} (T : TridentShapeTableau n) (s : DyckStep)
    (g : Fin n → Fin (2 * n)) (hg : StrictMono g)
    (hiff : ∀ i : Fin (2 * n), dyckStepAt T i = s ↔ ∃ j : Fin n, g j = i) (m : ℕ) :
    ((toDyckList T).take m).count s = #{j : Fin n | (g j).val < m} := by
  rw [toDyckList, List.count_take_ofFn]
  refine (Finset.card_bij (fun j _ ↦ g j) ?_ (fun _ _ _ _ h ↦ hg.injective h) ?_).symm
  · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨hj, (hiff (g j)).mpr ⟨j, rfl⟩⟩
  · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
    obtain ⟨j, rfl⟩ := (hiff i).mp hi.2; exact ⟨j, by simpa using hi.1, rfl⟩

private theorem count_toDyckList_eq {n : ℕ} (T : TridentShapeTableau n) (s : DyckStep)
    (g : Fin n → Fin (2 * n)) (hg : StrictMono g)
    (hiff : ∀ i : Fin (2 * n), dyckStepAt T i = s ↔ ∃ j : Fin n, g j = i) :
    (toDyckList T).count s = n := by
  have htake : (toDyckList T).take (2 * n) = toDyckList T := by
    simp [toDyckList, List.take_of_length_le]
  rw [← htake, count_take_toDyckList_eq T s g hg hiff]; simp [(g _).isLt]

private theorem toDyckList_getElem {n : ℕ} (T : TridentShapeTableau n) (i : ℕ)
    (hi : i < (toDyckList T).length) :
    (toDyckList T)[i] = dyckStepAt T ⟨i, by simpa [toDyckList] using hi⟩ := by simp [toDyckList]

private theorem nthPos_toDyckList_eq {n : ℕ} (T : TridentShapeTableau n) (s : DyckStep)
    (g : Fin n → Fin (2 * n)) (hg : StrictMono g)
    (hiff : ∀ i : Fin (2 * n), dyckStepAt T i = s ↔ ∃ j : Fin n, g j = i) (j : Fin n) :
    nthPos s (toDyckList T) j.val = (g j).val := by
  have hc := count_toDyckList_eq T s g hg hiff
  rw [nthPos_eq_iff (by omega : j.val < (toDyckList T).count s)]
  have hlen : (g j).val < (toDyckList T).length := by simp [toDyckList, (g j).isLt]
  refine ⟨hlen, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem hlen, Option.some.injEq, toDyckList_getElem]
    exact (hiff (g j)).mpr ⟨j, rfl⟩
  · rw [count_take_toDyckList_eq T s g hg hiff]
    have hcard : #{i : Fin n | i < j} = j.val := by
      rw [← Fintype.card_subtype (· < j)]
      exact (Fintype.card_congr ⟨fun x ↦ ⟨x.1.val, x.2⟩,
        fun i ↦ ⟨⟨i.val, i.isLt.trans j.isLt⟩, i.isLt⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
        (Fintype.card_fin j.val)
    rw [← hcard]; congr 1; ext i; simp [hg.lt_iff_lt]

private def toDyckWord {n : ℕ} (T : TridentShapeTableau n) : {P : DyckWord // P.semilength = n} :=
  have hcU := count_toDyckList_eq T .U (uIdx T) (uIdx_strictMono T) (dyckStepAt_eq_U_iff T)
  have hcD := count_toDyckList_eq T .D (dIdx T) (dIdx_strictMono T) (dyckStepAt_eq_D_iff T)
  ⟨{ toList := toDyckList T
     count_U_eq_count_D := hcU.trans hcD.symm
     count_D_le_count_U := fun m ↦ by
       rw [count_take_toDyckList_eq T .D (dIdx T) (dIdx_strictMono T) (dyckStepAt_eq_D_iff T),
         count_take_toDyckList_eq T .U (uIdx T) (uIdx_strictMono T) (dyckStepAt_eq_U_iff T)]
       refine Finset.card_le_card fun j hj ↦ ?_
       simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact lt_trans (uIdx_lt_dIdx T j) hj },
   hcU⟩

private theorem take_count_lt_and_nthPos {s : DyckStep} {l : List DyckStep} {i : ℕ}
    (hi : i < l.length) (hs : l[i] = s) :
    (l.take i).count s < l.count s ∧ nthPos s l ((l.take i).count s) = i := by
  have hget : l[i]? = some s := by rw [List.getElem?_eq_getElem hi, hs]
  have hr : (l.take i).count s < l.count s := by
    have h1 := List.Sublist.count_le (a := s) (List.take_sublist (i + 1) l)
    rw [List.take_add_one, hget, Option.toList_some, List.count_append] at h1
    simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at h1; omega
  exact ⟨hr, (nthPos_eq_iff hr i).mpr ⟨hi, hget, rfl⟩⟩

/-- Explicit bijection between `TridentShapeTableau n` ($\mathcal{Y}_n$) and triples `(P, c, g)`
consisting of a Dyck word `P` of semilength `n`, a column index `c : Fin n`, and an insertion gap
`g : Fin (nthPos .U P.toList c + 1)` for the bottom cell entry prior to the `c`-th middle entry. -/
def tridentShapeEquivDyckGap (n : ℕ) :
    TridentShapeTableau n ≃
      Σ P : {P : DyckWord // P.semilength = n},
        Σ c : Fin n, Fin (nthPos .U P.1.toList c.val + 1) where
  toFun T :=
    ⟨toDyckWord T, T.bottomCol, ⟨T.bottom.val, Nat.lt_succ_of_le (by
      change T.bottom.val ≤ nthPos .U (toDyckList T) T.bottomCol.val
      rw [nthPos_toDyckList_eq T .U (uIdx T) (uIdx_strictMono T) (dyckStepAt_eq_U_iff T)]
      exact (lt_succAbove_iff_val_le T.bottom (uIdx T T.bottomCol)).mp
        (by simpa using T.bottom_lt_middle))⟩⟩
  invFun x := tableauOfDyckGap x.1 x.2.1 x.2.2
  left_inv T := by
    ext j
    · change (T.bottom.succAbove _).val = (T.top j).val; rw [← succAbove_dIdx T j]; congr 2; ext
      exact nthPos_toDyckList_eq T .D (dIdx T) (dIdx_strictMono T) (dyckStepAt_eq_D_iff T) j
    · change (T.bottom.succAbove _).val = (T.middle j).val; rw [← succAbove_uIdx T j]; congr 2; ext
      exact nthPos_toDyckList_eq T .U (uIdx T) (uIdx_strictMono T) (dyckStepAt_eq_U_iff T) j
    · rfl
    · rfl
  right_inv := by
    rintro ⟨P, c, g⟩
    have hcU : P.1.toList.count .U = n := P.2
    have hcD : P.1.toList.count .D = n := P.1.semilength_eq_count_D.symm.trans P.2
    have hlen : P.1.toList.length = 2 * n :=
      P.1.two_mul_semilength_eq_length.symm.trans (by rw [P.2])
    set T := tableauOfDyckGap P c g
    have hlist : toDyckList T = P.1.toList := by
      apply List.ext_getElem (by simp [toDyckList, hlen])
      intro i hi1 hi2; rw [toDyckList_getElem]
      cases hs : P.1.toList[i] with
      | U =>
        obtain ⟨hr, hpos⟩ := take_count_lt_and_nthPos hi2 hs
        have hmid : T.bottom.succAbove ⟨i, hi1.trans_eq (by simp [toDyckList])⟩ =
            T.middle ⟨(P.1.toList.take i).count .U, by omega⟩ := by
          change T.bottom.succAbove ⟨i, _⟩ = T.bottom.succAbove ⟨nthPos .U _ _, _⟩
          congr 1; exact Fin.ext hpos.symm
        simp [dyckStepAt, hmid]
      | D =>
        obtain ⟨hr, hpos⟩ := take_count_lt_and_nthPos hi2 hs
        have htop : T.bottom.succAbove ⟨i, hi1.trans_eq (by simp [toDyckList])⟩ =
            T.top ⟨(P.1.toList.take i).count .D, by omega⟩ := by
          change T.bottom.succAbove ⟨i, _⟩ = T.bottom.succAbove ⟨nthPos .D _ _, _⟩
          congr 1; exact Fin.ext hpos.symm
        simp [dyckStepAt, htop]
    have hP : toDyckWord T = P := Subtype.ext (DyckWord.ext hlist)
    have hmk : ∀ (U : {P : DyckWord // P.semilength = n}) (_ : U = P)
        (hg' : g.val < nthPos .U U.1.toList c.val + 1),
        (⟨U, c, ⟨g.val, hg'⟩⟩ :
          Σ P : {P : DyckWord // P.semilength = n},
            Σ c : Fin n, Fin (nthPos .U P.1.toList c.val + 1)) = ⟨P, c, g⟩ := by
      rintro _ rfl _; rfl
    exact hmk (toDyckWord T) hP _

/-- Total sum of `nthPos .U P.toList c + 1` over all Dyck words `P` of semilength `n` and all
up-step indices `c : Fin n`. -/
def dyckUSum (n : ℕ) : ℕ :=
  ∑ P : {P : DyckWord // P.semilength = n},
    ∑ c : Fin n, (nthPos .U P.1.toList c.val + 1)

theorem dyckUSum_def (n : ℕ) :
    dyckUSum n = ∑ P : {P : DyckWord // P.semilength = n},
      ∑ c : Fin n, (nthPos .U P.1.toList c.val + 1) := by rfl

@[simp] theorem dyckUSum_zero : dyckUSum 0 = 0 := by rw [dyckUSum_def]; simp

/-- The cardinality of `TridentShapeTableau n` equals `dyckUSum n`. -/
theorem card_tridentShapeTableau_eq_dyckUSum (n : ℕ) :
    Fintype.card (TridentShapeTableau n) = dyckUSum n := by
  rw [Fintype.card_congr (tridentShapeEquivDyckGap n), dyckUSum_def, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]

/-! ### First-return recurrence for `dyckUSum` and closed-form cardinality -/

private def wordUSum (p : DyckWord) : ℕ :=
  ∑ c : Fin p.semilength, (nthPos .U p.toList c.val + 1)

private theorem nthPos_cons_of_ne {s a : DyckStep} (ha : a ≠ s) (l : List DyckStep) (r : ℕ) :
    nthPos s (a :: l) r = 1 + nthPos s l r := by cases r <;> simp [ha]

private theorem nthPos_append_left {s : DyckStep} {l₁ : List DyckStep} (l₂ : List DyckStep)
    {r : ℕ} (hr : r < l₁.count s) :
    nthPos s (l₁ ++ l₂) r = nthPos s l₁ r := by
  induction l₁ generalizing r with
  | nil => simp at hr
  | cons a t ih =>
    by_cases ha : a = s
    · subst ha; cases r with
      | zero => simp
      | succ r' =>
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hr
        simp [ih (by omega : r' < t.count a)]
    · simp only [List.count_cons, beq_iff_eq, ha, ↓reduceIte, add_zero] at hr
      rw [List.cons_append, nthPos_cons_of_ne ha, nthPos_cons_of_ne ha, ih hr]

private theorem nthPos_append_right {s : DyckStep} (l₁ l₂ : List DyckStep) (r : ℕ) :
    nthPos s (l₁ ++ l₂) (l₁.count s + r) =
      l₁.length + nthPos s l₂ r := by
  induction l₁ generalizing r with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a = s
    · subst ha
      rw [show (a :: t).count a + r = (t.count a + r) + 1 by simp; omega, List.cons_append]
      simp only [nthPos_cons_succ, ↓reduceIte, ih, List.length_cons]; omega
    · rw [show (a :: t).count s + r = t.count s + r by simp [ha], List.cons_append,
        nthPos_cons_of_ne ha, ih, List.length_cons]; omega

private theorem wordUSum_nest_add (p₁ p₂ : DyckWord) :
    wordUSum (p₁.nest + p₂) = 1 + (wordUSum p₁ + p₁.semilength) +
      (wordUSum p₂ + (2 * p₁.semilength + 2) * p₂.semilength) := by
  set k := p₁.semilength; set m := p₂.semilength
  have hsem : (p₁.nest + p₂).semilength = (k + m) + 1 := by
    rw [DyckWord.semilength_add, DyckWord.semilength_nest]; omega
  have hlist : (p₁.nest + p₂).toList = .U :: (p₁.toList ++ (.D :: p₂.toList)) := by
    change ([.U] ++ p₁.toList ++ [.D]) ++ p₂.toList = _; simp
  have hc1 : p₁.toList.count .U = k := rfl
  have hl1 : p₁.toList.length = 2 * k := p₁.two_mul_semilength_eq_length.symm
  dsimp only [wordUSum]
  rw [← Equiv.sum_comp (finCongr hsem.symm)
    (fun x ↦ nthPos .U (p₁.nest + p₂).toList x.val + 1)]
  change ∑ x : Fin ((k + m) + 1), (nthPos .U (p₁.nest + p₂).toList x.val + 1) = _
  rw [Fin.sum_univ_succ, hlist]
  simp only [Fin.val_zero, nthPos_cons_zero, Fin.val_succ,
    nthPos_cons_succ, ↓reduceIte, zero_add]
  rw [Fin.sum_univ_add]; simp only [Fin.val_castAdd, Fin.val_natAdd]
  have hleft : ∑ i : Fin k, (1 + nthPos .U (p₁.toList ++ .D :: p₂.toList) i.val + 1) =
      (∑ i : Fin k, (nthPos .U p₁.toList i.val + 1)) + k := by
    trans ∑ i : Fin k, ((nthPos .U p₁.toList i.val + 1) + 1)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [nthPos_append_left (.D :: p₂.toList) (by omega : i.val < p₁.toList.count .U)]; omega
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
  have hright : ∑ j : Fin m,
      (1 + nthPos .U (p₁.toList ++ .D :: p₂.toList) (k + j.val) + 1) =
      (∑ j : Fin m, (nthPos .U p₂.toList j.val + 1)) + (2 * k + 2) * m := by
    trans ∑ j : Fin m, ((nthPos .U p₂.toList j.val + 1) + (2 * k + 2))
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show k + j.val = p₁.toList.count .U + j.val from rfl, nthPos_append_right, hl1,
        nthPos_cons_of_ne (by decide : DyckStep.D ≠ .U)]; omega
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]; ring
  rw [hleft, hright]; ring

private abbrev DyckAntidiag (n : ℕ) :=
  Σ km : {km : ℕ × ℕ // km ∈ Finset.antidiagonal n},
    {P₁ : DyckWord // P₁.semilength = km.1.1} × {P₂ : DyckWord // P₂.semilength = km.1.2}

private def dyckFirstReturnEquiv (n : ℕ) :
    {P : DyckWord // P.semilength = n + 1} ≃ DyckAntidiag n where
  toFun P :=
    have hp0 : P.1 ≠ 0 := by intro h; have := P.2; rw [h, DyckWord.semilength_zero] at this; omega
    have hsum : P.1.insidePart.semilength + P.1.outsidePart.semilength = n := by
      have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp0; omega
    ⟨⟨(P.1.insidePart.semilength, P.1.outsidePart.semilength), Finset.mem_antidiagonal.mpr hsum⟩,
      ⟨P.1.insidePart, rfl⟩, ⟨P.1.outsidePart, rfl⟩⟩
  invFun x := ⟨x.2.1.1.nest + x.2.2.1, by
    have hkm := Finset.mem_antidiagonal.mp x.1.2
    rw [DyckWord.semilength_add, DyckWord.semilength_nest, x.2.1.2, x.2.2.2]; omega⟩
  left_inv P := by
    have hp0 : P.1 ≠ 0 := by intro h; have := P.2; rw [h, DyckWord.semilength_zero] at this; omega
    exact Subtype.ext (DyckWord.nest_insidePart_add_outsidePart hp0)
  right_inv := by
    rintro ⟨⟨⟨k, m⟩, hkm⟩, ⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩⟩; dsimp only at hP₁ hP₂; subst hP₁ hP₂
    have hin : (P₁.nest + P₂).insidePart = P₁ := by
      rw [DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_nest]
    have hout : (P₁.nest + P₂).outsidePart = P₂ := by
      rw [DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_nest, zero_add]
    have hmk : ∀ (Q₁ Q₂ : DyckWord) (_ : Q₁ = P₁) (_ : Q₂ = P₂)
        (hs : (Q₁.semilength, Q₂.semilength) ∈ Finset.antidiagonal n),
        (⟨⟨(Q₁.semilength, Q₂.semilength), hs⟩, ⟨Q₁, rfl⟩, ⟨Q₂, rfl⟩⟩ : DyckAntidiag n) =
          ⟨⟨(P₁.semilength, P₂.semilength), hkm⟩, ⟨P₁, rfl⟩, ⟨P₂, rfl⟩⟩ := by
      rintro _ _ rfl rfl _; rfl
    exact hmk _ _ hin hout _

private theorem dyckUSum_succ (n : ℕ) :
    dyckUSum (n + 1) = ∑ ij ∈ Finset.antidiagonal n,
      (dyckUSum ij.1 * catalan ij.2 + catalan ij.1 * dyckUSum ij.2 +
        (ij.1 + 1) * (2 * ij.2 + 1) * catalan ij.1 * catalan ij.2) := by
  have hw : ∀ m (P : {P : DyckWord // P.semilength = m}),
      (∑ c : Fin m, (nthPos .U P.1.toList c.val + 1)) = wordUSum P.1 := by
    rintro m ⟨P, rfl⟩; rfl
  rw [dyckUSum_def]; simp_rw [hw (n + 1)]
  rw [← Equiv.sum_comp (dyckFirstReturnEquiv n).symm (fun P ↦ wordUSum P.1), Fintype.sum_sigma]
  change (∑ x : {km : ℕ × ℕ // km ∈ Finset.antidiagonal n},
    ∑ y : {P₁ : DyckWord // P₁.semilength = x.1.1} × {P₂ : DyckWord // P₂.semilength = x.1.2},
      wordUSum (y.1.1.nest + y.2.1)) = _
  rw [Finset.sum_coe_sort (Finset.antidiagonal n) (fun km ↦
    ∑ y : {P₁ : DyckWord // P₁.semilength = km.1} × {P₂ : DyckWord // P₂.semilength = km.2},
      wordUSum (y.1.1.nest + y.2.1))]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rcases ij with ⟨k, m⟩; rw [Fintype.sum_prod_type]
  have hterm : ∀ (P₁ : {P₁ : DyckWord // P₁.semilength = k})
      (P₂ : {P₂ : DyckWord // P₂.semilength = m}),
      wordUSum (P₁.1.nest + P₂.1) = wordUSum P₁.1 + wordUSum P₂.1 + (k + 1) * (2 * m + 1) := by
    intro P₁ P₂; rw [wordUSum_nest_add, P₁.2, P₂.2]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    DyckWord.card_dyckWord_semilength_eq_catalan, smul_eq_mul]
  have hs1 : ∑ x : {P₁ : DyckWord // P₁.semilength = k}, wordUSum x.1 = dyckUSum k := by
    rw [dyckUSum_def]; exact Finset.sum_congr rfl fun P _ ↦ (hw k P).symm
  have hs2 : ∑ x : {P₂ : DyckWord // P₂.semilength = m}, wordUSum x.1 = dyckUSum m := by
    rw [dyckUSum_def]; exact Finset.sum_congr rfl fun P _ ↦ (hw m P).symm
  rw [← Finset.mul_sum, hs1, hs2]; ring

private noncomputable def dyckUSumSeries : PowerSeries ℚ := PowerSeries.mk fun n ↦ (dyckUSum n : ℚ)

private theorem coeff_dyckUSumSeries (n : ℕ) :
    PowerSeries.coeff n dyckUSumSeries = (dyckUSum n : ℚ) := by
  rw [dyckUSumSeries, PowerSeries.coeff_mk]

private theorem one_sub_two_X_mul_catalanSeries_mul_dyckUSumSeries :
    (1 - 2 • (PowerSeries.X * catalanSeries)) * dyckUSumSeries =
      PowerSeries.X * centralBinomSeries * (2 • centralBinomSeries - catalanSeries) := by
  suffices h : dyckUSumSeries = PowerSeries.X * (dyckUSumSeries * catalanSeries) +
      PowerSeries.X * (catalanSeries * dyckUSumSeries) +
      PowerSeries.X * (centralBinomSeries * (2 • centralBinomSeries - catalanSeries)) by
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at h ⊢; linear_combination h
  ext n; cases n with
  | zero => simp [coeff_dyckUSumSeries]
  | succ m =>
    rw [coeff_dyckUSumSeries, dyckUSum_succ m, map_add, map_add,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ⟨k, l⟩ _ ↦ ?_
    rw [coeff_dyckUSumSeries, coeff_catalanSeries, coeff_catalanSeries, coeff_dyckUSumSeries,
      coeff_centralBinomSeries, map_sub, map_nsmul, coeff_centralBinomSeries, coeff_catalanSeries,
      nsmul_eq_mul, Nat.cast_ofNat]
    have hk : ((k + 1 : ℚ) * (catalan k : ℚ)) = ((2 * k).choose k : ℚ) := by
      rw [← Nat.centralBinom_eq_two_mul_choose]; exact_mod_cast succ_mul_catalan_eq_centralBinom k
    have hl : ((l + 1 : ℚ) * (catalan l : ℚ)) = ((2 * l).choose l : ℚ) := by
      rw [← Nat.centralBinom_eq_two_mul_choose]; exact_mod_cast succ_mul_catalan_eq_centralBinom l
    push_cast
    linear_combination ((2 * (l : ℚ) + 1) * (catalan l : ℚ)) * hk + 2 * ((2 * k).choose k : ℚ) * hl

private theorem two_smul_dyckUSumSeries :
    2 • dyckUSumSeries = centralBinomSeries ^ 3 - centralBinomSeries ^ 2 := by
  set R : PowerSeries ℚ := 1 - 2 • (PowerSeries.X * catalanSeries)
  have hR : R = 1 - 2 • (PowerSeries.X * catalanSeries) := rfl
  have hRS := one_sub_two_X_mul_catalanSeries_mul_dyckUSumSeries
  have hRB := one_sub_two_X_mul_catalanSeries_mul_centralBinomSeries
  have hR2 : R ^ 2 = 1 - 4 • PowerSeries.X := sq_one_sub_two_X_mul_catalanSeries
  change R * dyckUSumSeries = _ at hRS; change R * centralBinomSeries = 1 at hRB
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hR hRS hRB hR2 ⊢
  linear_combination 2 * centralBinomSeries * hRS - 2 * dyckUSumSeries * hRB +
    centralBinomSeries ^ 3 * hR2 - centralBinomSeries ^ 2 * hR - centralBinomSeries ^ 2 * R * hRB

/-- Coefficient expansion $B(X)^2 = \sum_{n \ge 0} 4^n X^n$ of `centralBinomSeries ^ 2`. -/
theorem centralBinomSeries_sq :
    centralBinomSeries ^ 2 = PowerSeries.mk fun n ↦ ((4 : ℚ) ^ n) := by
  set F : PowerSeries ℚ := PowerSeries.mk fun n ↦ ((4 : ℚ) ^ n)
  have hF : (1 - 4 • PowerSeries.X) * F = 1 := by
    have hF' : F - 4 • (PowerSeries.X * F) = 1 := by
      ext n; cases n with
      | zero => simp [F]
      | succ m =>
        have h0 : PowerSeries.coeff (m + 1) (1 : PowerSeries ℚ) = 0 := by
          rw [PowerSeries.coeff_one, ite_eq_right_iff]; intro h; exact absurd h (Nat.succ_ne_zero m)
        rw [map_sub, map_nsmul, PowerSeries.coeff_succ_X_mul, h0]
        simp only [F, PowerSeries.coeff_mk, nsmul_eq_mul, Nat.cast_ofNat, pow_succ]; ring
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hF' ⊢; linear_combination hF'
  rw [← mul_one (centralBinomSeries ^ 2), ← hF, ← mul_assoc,
    centralBinomSeries_sq_mul_one_sub_four_X, one_mul]

/-- Rational closed form $|\mathcal{Y}_n| = \frac{2n + 1}{2} \binom{2n}{n} - 2^{2n - 1}$
for $n \ge 1$. -/
theorem card_tridentShapeTableau_cast_rat {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (TridentShapeTableau n) : ℚ) =
      (2 * n + 1 : ℚ) / 2 * ((2 * n).choose n : ℚ) - (2 : ℚ) ^ (2 * n - 1) := by
  rw [card_tridentShapeTableau_eq_dyckUSum]
  have hc := congrArg (PowerSeries.coeff n) two_smul_dyckUSumSeries
  rw [map_nsmul, coeff_dyckUSumSeries, map_sub, centralBinomSeries_cube, centralBinomSeries_sq,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, nsmul_eq_mul, Nat.cast_ofNat] at hc
  have hpow : (4 : ℚ) ^ n = 2 * (2 : ℚ) ^ (2 * n - 1) := by
    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]
    conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ']
  rw [hpow] at hc; linarith

/-- Twice $|\mathcal{Y}_n|$ equals $(2n + 1) \binom{2n}{n} - 4^n$ for every $n \ge 1$. -/
theorem two_mul_card_tridentShapeTableau {n : ℕ} (hn : 1 ≤ n) :
    2 * Fintype.card (TridentShapeTableau n) = (2 * n + 1) * (2 * n).choose n - 4 ^ n := by
  have hrat := card_tridentShapeTableau_cast_rat hn
  have hpow : 2 * (2 : ℚ) ^ (2 * n - 1) = (4 : ℚ) ^ n := by
    rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega, pow_mul]; norm_num
  have hle : 4 ^ n ≤ (2 * n + 1) * (2 * n).choose n := by
    simpa [Nat.centralBinom_eq_two_mul_choose] using
      Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  apply Nat.cast_injective (R := ℚ); rw [Nat.cast_sub hle]; push_cast; linarith

end Papers.arxiv_2609_28892
