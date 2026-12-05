module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Lau, Seewoo Lee, Ken Ono, "Formalized
   $q$-series: The Rogers-Ramanujan Identities and Beyond", arXiv:2607.01544,
   https://arxiv.org/abs/2607.01544. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2607_01544.InfiniteQPochhammer
public import Papers.arxiv_2607_01544.MvLaurentSeries
public import Papers.arxiv_2607_01544.StrongNonarchimedean

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The Jacobi Triple Product Identity

Formalization of the algebraic and analytic forms of the Jacobi triple product identity from
Section 1.1 and Section 4 of Kenny Lau, Seewoo Lee, and Ken Ono, *Formalized $q$-series: The
Rogers--Ramanujan Identities and Beyond* (`arXiv:2607.01544`).

## Main declarations

- `summable_zpow_mul_zpow_choose_two`, `jacobi_triple_product_units_of_isTopologicallyNilpotent`,
  `jacobi_triple_product_units_alt`: the unit-and-nilpotent Jacobi triple product identity over
  complete Hausdorff strongly non-archimedean commutative rings.
- `tsum_ringInverse_qPochhammer_mul_ringInverse_qPochhammer_mul_pow`,
  `tsum_ringInverse_qPochhammer_mul_pow_nonarchimedean`: the countable family of power series
  identities $\sum_{k = 0}^\infty (q; q)_k^{-1} (q; q)_{k + \ell}^{-1} q^{k(k + \ell)} =
  (q; q)_\infty^{-1}$ over `PowerSeries R` and over arbitrary complete Hausdorff non-archimedean
  commutative rings.
- `abPow`, `abPow_natCast`, `abPow_negSucc`, `abPow_zero`, `abPow_neg`,
  `summable_abPow_mul_pow_choose_two`, `jacobi_triple_product`, `jacobi_triple_product'`: the
  general Jacobi triple product identity for elements $a, b, q$ satisfying $a b = q$ without
  invertibility assumptions on $a$ or $b$.
- `hasSum_jacobi_triple_product_complex`, `hasProd_jacobi_triple_product_complex`,
  `jacobi_triple_product_complex`: the classical analytic Jacobi triple product identity over
  $\mathbb{C}$ for $\lVert q \rVert < 1$ and $z \ne 0$.

## Source correspondence

All references are to `main.tex` (`arXiv:2607.01544`):

- Section 1.1, Theorem `thm:JTP` (lines 416–422): `hasSum_jacobi_triple_product_complex`,
  `hasProd_jacobi_triple_product_complex`, `jacobi_triple_product_complex`.
- Section 4, Lemma `lem:jtp-a-q` and Equation `eqn:jtp-a-q` (lines 1554–1602):
  `jacobi_triple_product_units_of_isTopologicallyNilpotent`, `jacobi_triple_product_units_alt`.
- Section 4, Lemma `lem:jtp-iden` (lines 1607–1641):
  `tsum_ringInverse_qPochhammer_mul_ringInverse_qPochhammer_mul_pow`,
  `tsum_ringInverse_qPochhammer_mul_pow_nonarchimedean`.
- Section 4, Theorem `thm:jtp-general` and Equation `eqn:jtp-general` (lines 1536–1550,
  1644–1668): `abPow`, `jacobi_triple_product`, `jacobi_triple_product'`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_01544

open Filter Topology
open Finset (range)
open QAnalogue (qPochhammer)

/-! ### Arithmetic and Topological Helpers -/

section Helpers

private lemma two_mul_choose_two_int (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  have h : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  cases n with
  | zero => simp
  | succ n => have h1 : 1 ≤ n + 1 := Nat.succ_pos n; zify [h1] at h; exact h

private lemma int_choose_two_natCast (n : ℕ) :
    (n : ℤ) * ((n : ℤ) - 1) / 2 = (n.choose 2 : ℤ) := by
  rw [← two_mul_choose_two_int n, Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma int_choose_two_neg_natCast (n : ℕ) :
    (-(n : ℤ)) * (-(n : ℤ) - 1) / 2 = (n.choose 2 : ℤ) + (n : ℤ) := by
  have h1 : (-(n : ℤ)) * (-(n : ℤ) - 1) = (n : ℤ) * ((n : ℤ) - 1) + 2 * (n : ℤ) := by ring
  rw [h1, Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0), int_choose_two_natCast]

private lemma int_jtp_exponent (m : ℤ) (k : ℕ) :
    (k : ℤ) * (m + 1) + (k.choose 2 : ℤ) + m * (m + 1) / 2 =
      (-(m + (k : ℤ))) * (-(m + (k : ℤ)) - 1) / 2 := by
  obtain ⟨a, ha⟩ : 2 ∣ m * (m + 1) := by
    simpa [mul_comm, add_sub_cancel_right] using (Int.even_mul_pred_self (m + 1)).two_dvd
  obtain ⟨b, hb⟩ := (Int.even_mul_pred_self (-(m + (k : ℤ)))).two_dvd
  rw [ha, hb, Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  have hk := two_mul_choose_two_int k
  have h2 : 2 * ((k : ℤ) * (m + 1) + (k.choose 2 : ℤ) + a) = 2 * b := by
    linear_combination hk - ha + hb
  linarith

private lemma nat_jtp_exponent (j l : ℕ) :
    j + (j + l).choose 2 + j.choose 2 = l.choose 2 + j * (j + l) := by
  have h1 := two_mul_choose_two_int j
  have h2 := two_mul_choose_two_int l
  have h3 := two_mul_choose_two_int (j + l)
  zify; push_cast at h3; linarith

private lemma isTopologicallyNilpotent_neg {R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] {x : R} (hx : IsTopologicallyNilpotent x) :
    IsTopologicallyNilpotent (-x) := by
  rw [IsTopologicallyNilpotent, Filter.tendsto_def]
  intro U hU
  have hnegU : (Neg.neg ⁻¹' U : Set R) ∈ 𝓝 (0 : R) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by simpa only [neg_zero] using hU)
  filter_upwards [hx (Filter.inter_mem hU hnegU)] with n hn
  change (-x) ^ n ∈ U
  change x ^ n ∈ U ∧ -(x ^ n) ∈ U at hn
  rw [neg_pow]
  rcases Nat.even_or_odd n with hev | hodd
  · rw [hev.neg_one_pow, one_mul]; exact hn.1
  · rw [hodd.neg_one_pow, neg_one_mul]; exact hn.2

private lemma map_ringInverse_of_isUnit {R S F : Type*} [MonoidWithZero R] [MonoidWithZero S]
    [FunLike F R S] [MonoidWithZeroHomClass F R S] (f : F) {x : R} (hx : IsUnit x) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit]
  exact (Ring.inverse_unit (Units.map (MonoidHom.ofClass f) u)).symm

private lemma summable_jtp_iden_term {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [CompleteSpace R] [StrongNonarchimedeanRing R] [T2Space R]
    {q : R} (hq : IsTopologicallyNilpotent q) (l : ℕ) :
    Summable (fun k : ℕ ↦
      Ring.inverse (qPochhammer q q k) * Ring.inverse (qPochhammer q q (k + l)) *
        q ^ (k * (k + l))) := by
  rw [summable_iff_tendsto_atTop_zero]
  have h1 := tendsto_ringInverse_qPochhammer_self hq
  have hexp : Filter.Tendsto (fun k : ℕ ↦ k * (k + l)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨max N 1, fun k hk ↦ by
      have hkN : N ≤ k := le_trans (le_max_left N 1) hk
      have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
      exact le_trans hkN (Nat.le_mul_of_pos_right k (by omega))⟩
  simpa only [Function.comp_def, mul_zero] using
    (h1.mul (h1.comp (Filter.tendsto_add_atTop_nat l))).mul (hq.comp hexp)

end Helpers

/-! ### Part A: Units and Nilpotent Case (`lem:jtp-a-q`, §4) -/

section UnitsCase

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [CompleteSpace R] [StrongNonarchimedeanRing R] [T2Space R]

omit [T2Space R] in
/-- Unconditional summability of $\sum_{n \in \mathbb{Z}} a^n q^{n(n - 1)/2}$ for units
$a, q \in R^\times$ with $q$ topologically nilpotent. -/
theorem summable_zpow_mul_zpow_choose_two (a : Rˣ) {q : Rˣ}
    (hq : IsTopologicallyNilpotent (q : R)) :
    Summable (fun n : ℤ ↦ ((a ^ n : Rˣ) : R) * ((q ^ (n * (n - 1) / 2) : Rˣ) : R)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · rw [summable_iff_tendsto_atTop_zero]
    refine (tendsto_pow_mul_pow_choose_two_zero (a : R) hq).congr fun n ↦ ?_
    rw [int_choose_two_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
  · rw [summable_iff_tendsto_atTop_zero]
    refine (tendsto_pow_mul_pow_choose_two_zero (↑(a⁻¹ * q) : R) hq).congr fun n ↦ ?_
    have ha_inv : ((a⁻¹ : Rˣ) : R) ^ n = (((a ^ n : Rˣ)⁻¹ : Rˣ) : R) := by
      rw [← Units.val_pow_eq_pow_val, inv_pow]
    rw [int_choose_two_neg_natCast, zpow_add, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast,
      Units.val_mul, Units.val_mul, mul_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      ha_inv]
    ring

private lemma qPochhammerInf_zpow_succ_eq_zero_of_lt_zero {q : Rˣ}
    (hq : IsTopologicallyNilpotent (q : R)) {m : ℤ} (hm : m < 0) :
    qPochhammerInf ((q ^ (m + 1) : Rˣ) : R) (q : R) = 0 := by
  let j : ℕ := (-(m + 1)).toNat
  have hj : (j : ℤ) = -(m + 1) := Int.toNat_of_nonneg (by omega)
  have hmul : ((q ^ (m + 1) : Rˣ) : R) * (q : R) ^ j = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add, hj,
      add_neg_cancel, zpow_zero, Units.val_one]
  have hev : ∀ᶠ N in Filter.atTop, qPochhammer ((q ^ (m + 1) : Rˣ) : R) (q : R) N = 0 :=
    Filter.eventually_atTop.mpr ⟨j + 1, fun N hN ↦ by
      rw [QAnalogue.qPochhammer_def]
      exact Finset.prod_eq_zero (i := j) (Finset.mem_range.mpr (by omega)) (by rw [hmul, sub_self])⟩
  exact tendsto_nhds_unique (tendsto_qPochhammer (a := ((q ^ (m + 1) : Rˣ) : R)) hq)
    (tendsto_nhds_of_eventually_eq hev)

private def jtpUnitsEquiv : ℤ × ℕ ≃ ℤ × ℕ where
  toFun p := (-(p.1 + (p.2 : ℤ)), p.2)
  invFun p := (-(p.1 + (p.2 : ℤ)), p.2)
  left_inv p := Prod.ext (by dsimp only; ring) rfl
  right_inv p := Prod.ext (by dsimp only; ring) rfl

/-- Lemma `lem:jtp-a-q` (negative signs on the left, `main.tex:1563–1569`): for topologically
nilpotent units $a, q \in R^\times$ in a complete Hausdorff strongly non-archimedean commutative
ring,
$(q; q)_\infty (-a^{-1} q; q)_\infty (-a; q)_\infty = \sum_{n \in \mathbb{Z}} a^n q^{n(n-1)/2}$. -/
theorem jacobi_triple_product_units_of_isTopologicallyNilpotent {a q : Rˣ}
    (hq : IsTopologicallyNilpotent (q : R)) (ha : IsTopologicallyNilpotent (a : R)) :
    qPochhammerInf (q : R) (q : R) * qPochhammerInf (-(↑(a⁻¹ * q) : R)) (q : R) *
        qPochhammerInf (-(a : R)) (q : R) =
      ∑' n : ℤ, ((a ^ n : Rˣ) : R) * ((q ^ (n * (n - 1) / 2) : Rˣ) : R) := by
  have ha_neg : IsTopologicallyNilpotent (-(a : R)) := isTopologicallyNilpotent_neg ha
  let f₁ : ℤ → R := fun n ↦ ((a ^ n : Rˣ) : R) * ((q ^ (n * (n - 1) / 2) : Rˣ) : R)
  let f₂ : ℕ → R := fun k ↦ Ring.inverse (qPochhammer (q : R) (q : R) k) * (-(a : R)) ^ k
  let T : ℤ × ℕ → R := fun p ↦
    qPochhammerInfInner (-((q ^ (p.1 + 1) : Rˣ) : R)) (q : R) p.2 *
      (((a ^ (-p.1) : Rˣ) : R) * ((q ^ (p.1 * (p.1 + 1) / 2) : Rˣ) : R))
  have hf₁ : Summable f₁ := summable_zpow_mul_zpow_choose_two a hq
  have hf₂ : Summable f₂ := summable_ringInverse_qPochhammer_mul_pow ha_neg hq
  have hprod : Summable (fun p : ℤ × ℕ ↦ f₁ p.1 * f₂ p.2) :=
    summable_mul_prod_of_summable hf₁ hf₂
  have hTeq : ∀ p : ℤ × ℕ, T (jtpUnitsEquiv p) = f₁ p.1 * f₂ p.2 := by
    rintro ⟨n, k⟩
    dsimp only [T, jtpUnitsEquiv, Equiv.coe_fn_mk, f₁, f₂]
    rw [qPochhammerInfInner_def]
    have hpow_neg : (-((q ^ (-(n + (k : ℤ)) + 1) : Rˣ) : R)) ^ k =
        (-1 : R) ^ k * ((q ^ ((k : ℤ) * (-(n + (k : ℤ)) + 1)) : Rˣ) : R) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
        mul_comm (-(n + (k : ℤ)) + 1)]
    have hpow_a : ((a ^ (-(-(n + (k : ℤ)))) : Rˣ) : R) = ((a ^ n : Rˣ) : R) * (a : R) ^ k := by
      rw [neg_neg, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
    have hpow_q : ((q ^ ((k : ℤ) * (-(n + (k : ℤ)) + 1)) : Rˣ) : R) * (q : R) ^ (k.choose 2) *
          ((q ^ ((-(n + (k : ℤ))) * (-(n + (k : ℤ)) + 1) / 2) : Rˣ) : R) =
        ((q ^ (n * (n - 1) / 2) : Rˣ) : R) := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← Units.val_mul,
        ← zpow_add, ← zpow_add]
      congr 2
      have hexp := int_jtp_exponent (-(n + (k : ℤ))) k
      rw [show -(-(n + (k : ℤ)) + (k : ℤ)) = n by ring] at hexp
      exact hexp
    rw [hpow_neg, hpow_a, neg_eq_neg_one_mul (a : R), mul_pow]
    linear_combination
      (Ring.inverse (qPochhammer (q : R) (q : R) k) * (-1 : R) ^ k *
        (((a ^ n : Rˣ) : R) * (a : R) ^ k)) * hpow_q
  have hTsum : Summable T := jtpUnitsEquiv.summable_iff.mp (hprod.congr fun p ↦ (hTeq p).symm)
  have hstep1 : qPochhammerInf (q : R) (q : R) * qPochhammerInf (-(↑(a⁻¹ * q) : R)) (q : R) =
      ∑' m : ℕ, qPochhammerInf ((q ^ ((m : ℤ) + 1) : Rˣ) : R) (q : R) *
        (((a ^ (-(m : ℤ)) : Rˣ) : R) * ((q ^ ((m : ℤ) * ((m : ℤ) + 1) / 2) : Rˣ) : R)) := by
    rw [qPochhammerInf_eq_tsum (a := -(↑(a⁻¹ * q) : R)) hq, neg_neg,
      ← (summable_qPochhammerInfInner (↑(a⁻¹ * q) : R) hq).tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [qPochhammerInfInner_def]
    have hshift := qPochhammerInf_shift_eq_ringInverse_qPochhammer_mul hq
      (isUnit_qPochhammerInf_self hq) m
    have hqpow : (q : R) * (q : R) ^ m = ((q ^ ((m : ℤ) + 1) : Rˣ) : R) := by
      rw [← pow_succ', ← Units.val_pow_eq_pow_val, ← zpow_natCast, Nat.cast_add, Nat.cast_one]
    rw [hqpow] at hshift
    have haq : (↑(a⁻¹ * q) : R) ^ m * (q : R) ^ m.choose 2 =
        ((a ^ (-(m : ℤ)) : Rˣ) : R) * ((q ^ ((m : ℤ) * ((m : ℤ) + 1) / 2) : Rˣ) : R) := by
      have hm : ((m : ℤ) + (m.choose 2 : ℤ)) = (m : ℤ) * ((m : ℤ) + 1) / 2 := by
        have h := int_choose_two_neg_natCast m
        rw [show (-(m : ℤ)) * (-(m : ℤ) - 1) = (m : ℤ) * ((m : ℤ) + 1) by ring] at h
        linarith
      rw [Units.val_mul, mul_pow, mul_assoc, ← pow_add, ← Units.val_pow_eq_pow_val,
        ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_neg,
        Nat.cast_add, hm]
    rw [haq, ← mul_assoc, mul_comm (qPochhammerInf (q : R) (q : R)), ← hshift]
  have hstep2 : qPochhammerInf (q : R) (q : R) * qPochhammerInf (-(↑(a⁻¹ * q) : R)) (q : R) =
      ∑' m : ℤ, qPochhammerInf ((q ^ (m + 1) : Rˣ) : R) (q : R) *
        (((a ^ (-m) : Rˣ) : R) * ((q ^ (m * (m + 1) / 2) : Rˣ) : R)) := by
    rw [hstep1]
    exact (Nat.cast_injective (R := ℤ)).tsum_eq
      (f := fun m : ℤ ↦ qPochhammerInf ((q ^ (m + 1) : Rˣ) : R) (q : R) *
        (((a ^ (-m) : Rˣ) : R) * ((q ^ (m * (m + 1) / 2) : Rˣ) : R)))
      fun m hm ↦ by
        refine ⟨m.toNat, Int.toNat_of_nonneg ?_⟩
        by_contra hlt
        exact hm (by
          dsimp only
          rw [qPochhammerInf_zpow_succ_eq_zero_of_lt_zero hq (not_le.mp hlt), zero_mul])
  have hstep3 : qPochhammerInf (q : R) (q : R) * qPochhammerInf (-(↑(a⁻¹ * q) : R)) (q : R) =
      (∑' n : ℤ, f₁ n) * Ring.inverse (qPochhammerInf (-(a : R)) (q : R)) := by
    calc
      qPochhammerInf (q : R) (q : R) * qPochhammerInf (-(↑(a⁻¹ * q) : R)) (q : R)
        = ∑' m : ℤ, ∑' k : ℕ, T (m, k) := by
            rw [hstep2]
            refine tsum_congr fun m ↦ ?_
            rw [qPochhammerInf_eq_tsum hq,
              ← (summable_qPochhammerInfInner (-((q ^ (m + 1) : Rˣ) : R)) hq).tsum_mul_right]
      _ = ∑' p : ℤ × ℕ, T p :=
            (hTsum.tsum_prod' fun m ↦ hTsum.comp_injective (Prod.mk_right_injective m)).symm
      _ = ∑' p : ℤ × ℕ, T (jtpUnitsEquiv p) := (jtpUnitsEquiv.tsum_eq T).symm
      _ = ∑' p : ℤ × ℕ, f₁ p.1 * f₂ p.2 := tsum_congr hTeq
      _ = (∑' n : ℤ, f₁ n) * ∑' k : ℕ, f₂ k := (hf₁.tsum_mul_tsum hf₂ hprod).symm
      _ = (∑' n : ℤ, f₁ n) * Ring.inverse (qPochhammerInf (-(a : R)) (q : R)) := by
            rw [ringInverse_qPochhammerInf_eq_tsum ha_neg hq]
  have hu := isUnit_qPochhammerInf_of_isTopologicallyNilpotent ha_neg hq
  rw [hstep3, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

/-- Lemma `lem:jtp-a-q` in sign-flipped form (Equation `eqn:jtp-a-q`, `main.tex:1557`):
$(q; q)_\infty (a; q)_\infty (a^{-1} q; q)_\infty =
\sum_{n \in \mathbb{Z}} (-a)^n q^{n(n - 1)/2}$. -/
theorem jacobi_triple_product_units_alt {a q : Rˣ}
    (hq : IsTopologicallyNilpotent (q : R)) (ha : IsTopologicallyNilpotent (a : R)) :
    qPochhammerInf (q : R) (q : R) * qPochhammerInf (a : R) (q : R) *
        qPochhammerInf (↑(a⁻¹ * q) : R) (q : R) =
      ∑' n : ℤ, (((-a) ^ n : Rˣ) : R) * ((q ^ (n * (n - 1) / 2) : Rˣ) : R) := by
  have ha' : IsTopologicallyNilpotent ((-a : Rˣ) : R) := by
    rw [Units.val_neg]; exact isTopologicallyNilpotent_neg ha
  have h := jacobi_triple_product_units_of_isTopologicallyNilpotent (a := -a) hq ha'
  have h1 : -(↑((-a)⁻¹ * q) : R) = (↑(a⁻¹ * q) : R) := by
    rw [inv_neg, neg_mul, Units.val_neg, neg_neg]
  have h2 : -((-a : Rˣ) : R) = (a : R) := by rw [Units.val_neg, neg_neg]
  rw [h1, h2] at h
  linear_combination h

end UnitsCase

/-! ### Part B: Countable Family of Power Series Identities (`lem:jtp-iden`, §4) -/

section PowerSeriesIdentity

private abbrev MvBool := MvLaurentSeries Bool ℤ

private lemma coeff_mul_hahnSingle_one {σ R : Type*} [CommRing R] (f : MvLaurentSeries σ R)
    (α γ : TotalDeg σ) : (f * HahnSeries.single α 1).coeff γ = f.coeff (γ - α) := by
  conv_lhs => rw [mul_comm, ← sub_add_cancel γ α]
  rw [HahnSeries.coeff_single_mul_add, one_mul]

private noncomputable def boolDeg (m r : ℤ) : TotalDeg Bool :=
  TotalDeg.ofFinsupp (Finsupp.single true m + Finsupp.single false r)

private lemma coeff_emb_mul_boolDeg_eq {P : PowerSeries ℤ} {m r : ℤ} {d : ℕ} :
    (powerSeriesToMvLaurentSingle false P * HahnSeries.single (boolDeg m r) 1).coeff
        (boolDeg m ((d : ℤ) + r)) =
      PowerSeries.coeff d P := by
  rw [coeff_mul_hahnSingle_one]
  have hsub : boolDeg m ((d : ℤ) + r) - boolDeg m r =
      TotalDeg.ofFinsupp (Finsupp.single false (d : ℤ)) := by
    ext b
    change (boolDeg m ((d : ℤ) + r)).toFinsupp b - (boolDeg m r).toFinsupp b = _
    cases b <;> simp [boolDeg]
  rw [hsub, coeff_powerSeriesToMvLaurentSingle_nat]

private lemma coeff_emb_mul_boolDeg_of_ne_true {P : PowerSeries ℤ} {m₁ m₂ r₁ r₂ : ℤ}
    (hm : m₁ ≠ m₂) :
    (powerSeriesToMvLaurentSingle false P * HahnSeries.single (boolDeg m₁ r₁) 1).coeff
        (boolDeg m₂ r₂) = 0 := by
  rw [coeff_mul_hahnSingle_one]
  refine coeff_powerSeriesToMvLaurentSingle_of_notMem false P fun n hn ↦ hm ?_
  have htrue := congrArg (fun g : TotalDeg Bool ↦ g.toFinsupp true) hn
  change (boolDeg m₂ r₂).toFinsupp true - (boolDeg m₁ r₁).toFinsupp true = _ at htrue
  simp [boolDeg] at htrue; omega

private lemma coeff_emb_mul_boolDeg_of_lt_false {P : PowerSeries ℤ} {m r₁ r₂ : ℤ}
    (hr : r₂ < r₁) :
    (powerSeriesToMvLaurentSingle false P * HahnSeries.single (boolDeg m r₁) 1).coeff
        (boolDeg m r₂) = 0 := by
  rw [coeff_mul_hahnSingle_one]
  refine coeff_powerSeriesToMvLaurentSingle_of_notMem false P fun n hn ↦ ?_
  have hfalse := congrArg (fun g : TotalDeg Bool ↦ g.toFinsupp false) hn
  change (boolDeg m r₂).toFinsupp false - (boolDeg m r₁).toFinsupp false = _ at hfalse
  simp [boolDeg] at hfalse; omega

private lemma coeff_mul_X_pow_eq_zero_of_lt {R : Type*} [CommRing R] (P : PowerSeries R)
    {d N : ℕ} (hd : d < N) : PowerSeries.coeff d (P * PowerSeries.X ^ N) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  have h2 : ij.2 ≠ N := by have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega
  rw [PowerSeries.coeff_X_pow, ite_eq_right h2, mul_zero]

section PowerSeriesIntProof

open scoped PowerSeries.WithPiTopology

private noncomputable abbrev boolA : MvBoolˣ := mvLaurentVarUnit true
private noncomputable abbrev boolQ : MvBoolˣ := mvLaurentVarUnit false

private lemma isTopologicallyNilpotent_powerSeriesX (R : Type*) [CommRing R]
    [TopologicalSpace R] :
    IsTopologicallyNilpotent (PowerSeries.X : PowerSeries R) :=
  PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero
    PowerSeries.constantCoeff_X

private noncomputable def jtpIdenLterm (p : ℕ × ℕ) : MvBool :=
  powerSeriesToMvLaurentSingle false
      (Ring.inverse (qPochhammer (PowerSeries.X : PowerSeries ℤ) PowerSeries.X p.1) *
        Ring.inverse (qPochhammer PowerSeries.X PowerSeries.X p.2)) *
    HahnSeries.single (boolDeg ((p.1 : ℤ) - (p.2 : ℤ))
      ((p.2 + p.1.choose 2 + p.2.choose 2 : ℕ) : ℤ)) 1

private noncomputable def jtpIdenRterm (n : ℤ) : MvBool :=
  powerSeriesToMvLaurentSingle false
      (Ring.inverse (qPochhammerInf (PowerSeries.X : PowerSeries ℤ) PowerSeries.X)) *
    HahnSeries.single (boolDeg n (n * (n - 1) / 2)) 1

private lemma jtpIdenLterm_eq (p : ℕ × ℕ) :
    qPochhammerInfInner (boolA : MvBool) (boolQ : MvBool) p.1 *
        qPochhammerInfInner (↑(boolA⁻¹ * boolQ) : MvBool) (boolQ : MvBool) p.2 =
      jtpIdenLterm p := by
  rcases p with ⟨k, m⟩
  have hX := isTopologicallyNilpotent_powerSeriesX ℤ
  have hemb_poch : ∀ r : ℕ,
      powerSeriesToMvLaurentSingle false
          (Ring.inverse (qPochhammer (PowerSeries.X : PowerSeries ℤ) PowerSeries.X r)) =
        Ring.inverse (qPochhammer (boolQ : MvBool) (boolQ : MvBool) r) := fun r ↦ by
    rw [map_ringInverse_of_isUnit _ (isUnit_qPochhammer_self hX r), QAnalogue.map_qPochhammer,
      powerSeriesToMvLaurentSingle_X]; rfl
  dsimp only [jtpIdenLterm]
  rw [qPochhammerInfInner_def, qPochhammerInfInner_def, map_mul, hemb_poch k, hemb_poch m]
  have h1 : (boolA : MvBool) ^ k * (↑(boolA⁻¹ * boolQ) : MvBool) ^ m =
      ((boolA ^ ((k : ℤ) - (m : ℤ)) : MvBoolˣ) : MvBool) * (boolQ : MvBool) ^ m := by
    rw [Units.val_mul, mul_pow, ← mul_assoc, sub_eq_add_neg, zpow_add, zpow_neg, zpow_natCast,
      zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, ← inv_pow, Units.val_pow_eq_pow_val]
  have hmon : (boolA : MvBool) ^ k * (boolQ : MvBool) ^ k.choose 2 *
        ((↑(boolA⁻¹ * boolQ) : MvBool) ^ m * (boolQ : MvBool) ^ m.choose 2) =
      HahnSeries.single (boolDeg ((k : ℤ) - (m : ℤ))
        ((m + k.choose 2 + m.choose 2 : ℕ) : ℤ)) 1 := by
    calc
      (boolA : MvBool) ^ k * (boolQ : MvBool) ^ k.choose 2 *
          ((↑(boolA⁻¹ * boolQ) : MvBool) ^ m * (boolQ : MvBool) ^ m.choose 2)
        = ((boolA : MvBool) ^ k * (↑(boolA⁻¹ * boolQ) : MvBool) ^ m) *
          ((boolQ : MvBool) ^ k.choose 2 * (boolQ : MvBool) ^ m.choose 2) := by ring
      _ = ((boolA ^ ((k : ℤ) - (m : ℤ)) : MvBoolˣ) : MvBool) *
            (boolQ : MvBool) ^ (m + k.choose 2 + m.choose 2) := by
          rw [h1, mul_assoc, ← pow_add, ← pow_add, add_assoc]
      _ = HahnSeries.single (boolDeg ((k : ℤ) - (m : ℤ))
            ((m + k.choose 2 + m.choose 2 : ℕ) : ℤ)) 1 := by
          rw [mvLaurentVarUnit_zpow, mvLaurentVarUnit_val, mvLaurentVar_pow,
            HahnSeries.single_mul_single, mul_one, ← TotalDeg.ofFinsupp_add]; rfl
  linear_combination
    (Ring.inverse (qPochhammer (boolQ : MvBool) (boolQ : MvBool) k) *
      Ring.inverse (qPochhammer (boolQ : MvBool) (boolQ : MvBool) m)) * hmon

private lemma jtpIden_mvLaurent_eq :
    Summable jtpIdenLterm ∧ Summable jtpIdenRterm ∧
      (∑' p : ℕ × ℕ, jtpIdenLterm p) = ∑' n : ℤ, jtpIdenRterm n := by
  have hX := isTopologicallyNilpotent_powerSeriesX ℤ
  have ha : IsTopologicallyNilpotent (boolA : MvBool) := isTopologicallyNilpotent_mvLaurentVar true
  have hq : IsTopologicallyNilpotent (boolQ : MvBool) := isTopologicallyNilpotent_mvLaurentVar false
  have hemb_inf :
      powerSeriesToMvLaurentSingle false
          (Ring.inverse (qPochhammerInf (PowerSeries.X : PowerSeries ℤ) PowerSeries.X)) =
        Ring.inverse (qPochhammerInf (boolQ : MvBool) (boolQ : MvBool)) := by
    rw [map_ringInverse_of_isUnit _ (isUnit_qPochhammerInf_self hX),
      map_qPochhammerInf _ (continuous_powerSeriesToMvLaurentSingle false) PowerSeries.X hX,
      powerSeriesToMvLaurentSingle_X]; rfl
  have hRsum : Summable jtpIdenRterm := by
    refine ((summable_zpow_mul_zpow_choose_two boolA hq).mul_left
      (powerSeriesToMvLaurentSingle false
        (Ring.inverse (qPochhammerInf (PowerSeries.X : PowerSeries ℤ) PowerSeries.X)))).congr
      fun n ↦ ?_
    dsimp only [jtpIdenRterm, boolDeg]
    rw [mvLaurentVarUnit_zpow, mvLaurentVarUnit_zpow, HahnSeries.single_mul_single, mul_one,
      ← TotalDeg.ofFinsupp_add]
  have hLsum0 := summable_mul_prod_of_summable
    (summable_qPochhammerInfInner (boolA : MvBool) hq)
    (summable_qPochhammerInfInner (↑(boolA⁻¹ * boolQ) : MvBool) hq)
  refine ⟨hLsum0.congr jtpIdenLterm_eq, hRsum, ?_⟩
  have hjtp := jacobi_triple_product_units_of_isTopologicallyNilpotent
    (a := boolA) (q := boolQ) hq ha
  have huq := isUnit_qPochhammerInf_self hq
  have hdiv : qPochhammerInf (-(boolA : MvBool)) (boolQ : MvBool) *
        qPochhammerInf (-(↑(boolA⁻¹ * boolQ) : MvBool)) (boolQ : MvBool) =
      Ring.inverse (qPochhammerInf (boolQ : MvBool) (boolQ : MvBool)) *
        ∑' n : ℤ, ((boolA ^ n : MvBoolˣ) : MvBool) *
          ((boolQ ^ (n * (n - 1) / 2) : MvBoolˣ) : MvBool) := by
    have hmul := congrArg
      (Ring.inverse (qPochhammerInf (boolQ : MvBool) (boolQ : MvBool)) * ·) hjtp
    rw [← mul_assoc, ← mul_assoc, Ring.inverse_mul_cancel _ huq, one_mul,
      mul_comm (qPochhammerInf (-(↑(boolA⁻¹ * boolQ) : MvBool)) _)] at hmul
    exact hmul
  have hLhs : qPochhammerInf (-(boolA : MvBool)) (boolQ : MvBool) *
        qPochhammerInf (-(↑(boolA⁻¹ * boolQ) : MvBool)) (boolQ : MvBool) =
      ∑' p : ℕ × ℕ, jtpIdenLterm p := by
    rw [qPochhammerInf_eq_tsum hq, qPochhammerInf_eq_tsum hq, neg_neg, neg_neg,
      (summable_qPochhammerInfInner (boolA : MvBool) hq).tsum_mul_tsum
        (summable_qPochhammerInfInner (↑(boolA⁻¹ * boolQ) : MvBool) hq) hLsum0]
    exact tsum_congr jtpIdenLterm_eq
  have hRhs : Ring.inverse (qPochhammerInf (boolQ : MvBool) (boolQ : MvBool)) *
        ∑' n : ℤ, ((boolA ^ n : MvBoolˣ) : MvBool) *
          ((boolQ ^ (n * (n - 1) / 2) : MvBoolˣ) : MvBool) =
      ∑' n : ℤ, jtpIdenRterm n := by
    rw [← hemb_inf, ← (summable_zpow_mul_zpow_choose_two boolA hq).tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [jtpIdenRterm, boolDeg]
    rw [mvLaurentVarUnit_zpow, mvLaurentVarUnit_zpow, HahnSeries.single_mul_single, mul_one,
      ← TotalDeg.ofFinsupp_add]
  rw [← hLhs, hdiv, hRhs]

private lemma jtpIdenLterm_diag_eq (l j : ℕ) :
    jtpIdenLterm (j + l, j) =
      powerSeriesToMvLaurentSingle false
          (Ring.inverse (qPochhammer (PowerSeries.X : PowerSeries ℤ) PowerSeries.X j) *
            Ring.inverse (qPochhammer PowerSeries.X PowerSeries.X (j + l)) *
            PowerSeries.X ^ (j * (j + l))) *
        HahnSeries.single (boolDeg (l : ℤ) (l.choose 2 : ℤ)) 1 := by
  dsimp only [jtpIdenLterm]
  have hsub : ((j + l : ℕ) : ℤ) - (j : ℤ) = (l : ℤ) := by push_cast; ring
  have hdeg : boolDeg (l : ℤ) ((l.choose 2 + j * (j + l) : ℕ) : ℤ) =
      TotalDeg.ofFinsupp (Finsupp.single false ((j * (j + l) : ℕ) : ℤ)) +
        boolDeg (l : ℤ) (l.choose 2 : ℤ) := by
    ext b
    change (boolDeg (l : ℤ) ((l.choose 2 + j * (j + l) : ℕ) : ℤ)).toFinsupp b =
      (Finsupp.single false ((j * (j + l) : ℕ) : ℤ)) b +
        (boolDeg (l : ℤ) (l.choose 2 : ℤ)).toFinsupp b
    cases b <;> simp [boolDeg]; ring
  have hsing : (HahnSeries.single (boolDeg (l : ℤ) ((l.choose 2 + j * (j + l) : ℕ) : ℤ)) (1 : ℤ) :
        MvBool) =
      HahnSeries.single (TotalDeg.ofFinsupp (Finsupp.single false ((j * (j + l) : ℕ) : ℤ))) 1 *
        HahnSeries.single (boolDeg (l : ℤ) (l.choose 2 : ℤ)) 1 := by
    rw [hdeg, HahnSeries.single_mul_single, mul_one]
  rw [hsub, nat_jtp_exponent j l, hsing, ← mvLaurentVar_pow,
    ← powerSeriesToMvLaurentSingle_X (R := ℤ) false, ← map_pow, ← mul_assoc, ← map_mul,
    mul_comm (Ring.inverse (qPochhammer PowerSeries.X PowerSeries.X (j + l)))]

private lemma tsum_jtp_iden_int (l : ℕ) :
    (∑' k : ℕ, Ring.inverse (qPochhammer (PowerSeries.X : PowerSeries ℤ) PowerSeries.X k) *
        Ring.inverse (qPochhammer PowerSeries.X PowerSeries.X (k + l)) *
        PowerSeries.X ^ (k * (k + l))) =
      Ring.inverse (qPochhammerInf (PowerSeries.X : PowerSeries ℤ) PowerSeries.X) := by
  obtain ⟨hLsum, hRsum, htsum_eq⟩ := jtpIden_mvLaurent_eq
  ext d
  let g : ℕ → PowerSeries ℤ := fun k ↦
    Ring.inverse (qPochhammer (PowerSeries.X : PowerSeries ℤ) PowerSeries.X k) *
      Ring.inverse (qPochhammer PowerSeries.X PowerSeries.X (k + l)) *
      PowerSeries.X ^ (k * (k + l))
  have hcoeff_g : PowerSeries.coeff d (∑' k : ℕ, g k) =
      ∑ k ∈ range (d + 1), PowerSeries.coeff d (g k) := by
    have hmap := (summable_jtp_iden_term (isTopologicallyNilpotent_powerSeriesX ℤ) l).hasSum.map
      (PowerSeries.coeff (R := ℤ) d) (PowerSeries.WithPiTopology.continuous_coeff ℤ d)
    rw [← hmap.tsum_eq]
    refine tsum_eq_sum fun k hk ↦ ?_
    have hk' : d < k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
    exact coeff_mul_X_pow_eq_zero_of_lt _
      (lt_of_lt_of_le hk' (Nat.le_mul_of_pos_right k (by omega)))
  let γ : TotalDeg Bool := boolDeg (l : ℤ) ((d : ℤ) + (l.choose 2 : ℤ))
  have hRcoeff : (∑' n : ℤ, jtpIdenRterm n).coeff γ =
      PowerSeries.coeff d
        (Ring.inverse (qPochhammerInf (PowerSeries.X : PowerSeries ℤ) PowerSeries.X)) := by
    rw [coeff_tsum_eq_sum hRsum γ (S := {(l : ℤ)}) fun n hn ↦
      coeff_emb_mul_boolDeg_of_ne_true (by simpa using hn), Finset.sum_singleton]
    dsimp only [jtpIdenRterm, γ]
    rw [int_choose_two_natCast]
    exact coeff_emb_mul_boolDeg_eq
  let S : Finset (ℕ × ℕ) := (range (d + 1)).image fun j ↦ (j + l, j)
  have hLcoeff : (∑' p : ℕ × ℕ, jtpIdenLterm p).coeff γ =
      ∑ j ∈ range (d + 1), PowerSeries.coeff d (g j) := by
    rw [coeff_tsum_eq_sum hLsum γ (S := S)]
    · rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ (Prod.mk.inj h).2)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [jtpIdenLterm_diag_eq l j]
      exact coeff_emb_mul_boolDeg_eq
    · rintro ⟨k, m⟩ hkm
      dsimp only [jtpIdenLterm, γ]
      by_cases hkl : (k : ℤ) - (m : ℤ) = (l : ℤ)
      · rw [hkl]
        have hk_eq : k = m + l := by omega
        subst hk_eq
        have hm_gt : d < m := by
          by_contra hle
          exact hkm (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩)
        refine coeff_emb_mul_boolDeg_of_lt_false ?_
        rw [nat_jtp_exponent m l]
        have hdm : d < m * (m + l) := lt_of_lt_of_le hm_gt (Nat.le_mul_of_pos_right m (by omega))
        push_cast; linarith
      · exact coeff_emb_mul_boolDeg_of_ne_true hkl
  rw [hcoeff_g, ← hLcoeff, htsum_eq, hRcoeff]

private lemma tsum_jtp_iden_of_continuous_ringHom {S : Type*} [CommRing S] [TopologicalSpace S]
    [T2Space S] (φ : PowerSeries ℤ →+* S) (hφ : Continuous φ) (l : ℕ) :
    (∑' k : ℕ, Ring.inverse (qPochhammer (φ PowerSeries.X) (φ PowerSeries.X) k) *
        Ring.inverse (qPochhammer (φ PowerSeries.X) (φ PowerSeries.X) (k + l)) *
        (φ PowerSeries.X) ^ (k * (k + l))) =
      Ring.inverse (qPochhammerInf (φ PowerSeries.X) (φ PowerSeries.X)) := by
  have hX := isTopologicallyNilpotent_powerSeriesX ℤ
  have hmap := (summable_jtp_iden_term hX l).hasSum.map φ.toAddMonoidHom hφ
  rw [tsum_jtp_iden_int l] at hmap
  have hmap' : HasSum
      (fun k : ℕ ↦ Ring.inverse (qPochhammer (φ PowerSeries.X) (φ PowerSeries.X) k) *
        Ring.inverse (qPochhammer (φ PowerSeries.X) (φ PowerSeries.X) (k + l)) *
        (φ PowerSeries.X) ^ (k * (k + l)))
      (φ (Ring.inverse (qPochhammerInf (PowerSeries.X : PowerSeries ℤ) PowerSeries.X))) :=
    hmap.congr_fun fun k ↦ by
      symm; change φ _ = _
      rw [map_mul, map_mul, map_pow,
        map_ringInverse_of_isUnit φ (isUnit_qPochhammer_self hX k),
        map_ringInverse_of_isUnit φ (isUnit_qPochhammer_self hX (k + l)),
        QAnalogue.map_qPochhammer, QAnalogue.map_qPochhammer]
  rw [hmap'.tsum_eq, map_ringInverse_of_isUnit φ (isUnit_qPochhammerInf_self hX),
    map_qPochhammerInf φ hφ PowerSeries.X hX]

/-- Lemma `lem:jtp-iden` (`main.tex:1618–1619`): for every commutative ring `R` with the discrete
topology and every $\ell \in \mathbb{N}$,
$\sum_{k = 0}^\infty (X; X)_k^{-1} (X; X)_{k + \ell}^{-1} X^{k(k + \ell)} = (X; X)_\infty^{-1}$
in `PowerSeries R` under `PowerSeries.WithPiTopology`. -/
theorem tsum_ringInverse_qPochhammer_mul_ringInverse_qPochhammer_mul_pow {R : Type*}
    [CommRing R] [TopologicalSpace R] [DiscreteTopology R] (l : ℕ) :
    (∑' k : ℕ, Ring.inverse (qPochhammer (PowerSeries.X : PowerSeries R) PowerSeries.X k) *
        Ring.inverse (qPochhammer PowerSeries.X PowerSeries.X (k + l)) *
        PowerSeries.X ^ (k * (k + l))) =
      Ring.inverse (qPochhammerInf (PowerSeries.X : PowerSeries R) PowerSeries.X) := by
  let φ : PowerSeries ℤ →+* PowerSeries R := PowerSeries.map (Int.castRingHom R)
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun P ↦
    (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto R _ _ _).mpr fun d ↦ by
      have hcomp : (fun Q : PowerSeries ℤ ↦ PowerSeries.coeff d (φ Q)) =
          (Int.castRingHom R) ∘ (PowerSeries.coeff (R := ℤ) d) := by
        funext Q; exact PowerSeries.coeff_map (Int.castRingHom R) d Q
      rw [hcomp]
      exact (continuous_of_discreteTopology.comp
        (PowerSeries.WithPiTopology.continuous_coeff ℤ d)).continuousAt
  simpa only [φ, PowerSeries.map_X] using tsum_jtp_iden_of_continuous_ringHom φ hφ l

/-- Generalization of Lemma `lem:jtp-iden` (`main.tex:1641`) to any complete Hausdorff
non-archimedean commutative ring via `powerSeriesEvalInt`:
$\sum_{k = 0}^\infty (q; q)_k^{-1} (q; q)_{k + \ell}^{-1} q^{k(k + \ell)} = (q; q)_\infty^{-1}$. -/
theorem tsum_ringInverse_qPochhammer_mul_pow_nonarchimedean {R : Type*} [CommRing R]
    [UniformSpace R] [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R]
    [T2Space R] {q : R} (hq : IsTopologicallyNilpotent q) (l : ℕ) :
    (∑' k : ℕ, Ring.inverse (qPochhammer q q k) *
        Ring.inverse (qPochhammer q q (k + l)) * q ^ (k * (k + l))) =
      Ring.inverse (qPochhammerInf q q) := by
  simpa only [powerSeriesEvalInt_X hq] using
    tsum_jtp_iden_of_continuous_ringHom (powerSeriesEvalInt hq) (continuous_powerSeriesEvalInt hq) l

end PowerSeriesIntProof

end PowerSeriesIdentity

/-! ### Part C: General Jacobi Triple Product (`thm:jtp-general`, §4) -/

section GeneralJTP

/-- Bilateral power function $e_{a, b}(n)$ equal to $a^n$ for $n \ge 0$ and $b^{-n}$ for $n < 0$
(`main.tex:1543, 1655–1657`). -/
def abPow {R : Type*} [Pow R ℕ] (a b : R) : ℤ → R
  | (n : ℕ) => a ^ n
  | Int.negSucc n => b ^ (n + 1)

/-- On nonnegative integers `n : ℕ`, `abPow a b (n : ℤ) = a ^ n`. -/
@[simp] theorem abPow_natCast {R : Type*} [Pow R ℕ] (a b : R) (n : ℕ) :
    abPow a b (n : ℤ) = a ^ n := rfl

/-- On negative integers `Int.negSucc n = -(n + 1)`, `abPow a b (Int.negSucc n) = b ^ (n + 1)`. -/
@[simp] theorem abPow_negSucc {R : Type*} [Pow R ℕ] (a b : R) (n : ℕ) :
    abPow a b (Int.negSucc n) = b ^ (n + 1) := rfl

/-- At `n = 0`, `abPow a b 0 = 1`. -/
@[simp] theorem abPow_zero {R : Type*} [Monoid R] (a b : R) : abPow a b 0 = 1 := pow_zero a

/-- Negating the exponent swaps the two bases: `abPow a b (-n) = abPow b a n`. -/
theorem abPow_neg {R : Type*} [Monoid R] (a b : R) (n : ℤ) :
    abPow a b (-n) = abPow b a n := by
  cases n with
  | ofNat k => cases k with | zero => simp | succ k => rfl
  | negSucc k => rfl

private def jtpGeneralEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun
    | (Int.ofNat l, j) => (j + l, j)
    | (Int.negSucc l, j) => (j, j + l + 1)
  invFun
    | (k, m) => if m ≤ k then (Int.ofNat (k - m), m) else (Int.negSucc (m - k - 1), k)
  left_inv := by
    rintro ⟨l | l, j⟩ <;> dsimp only
    · simp
    · simp [show ¬ (j + l + 1 ≤ j) by omega]; omega
  right_inv := by
    rintro ⟨k, m⟩; dsimp only; split_ifs with h <;> dsimp only
    · exact Prod.ext (by omega) rfl
    · exact Prod.ext rfl (by omega)

section GeneralJTPTheorems

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [CompleteSpace R] [StrongNonarchimedeanRing R]

/-- Unconditional summability of $\sum_{n \in \mathbb{Z}} e_{a, b}(n) q^{\binom{|n|}{2}}$ for
topologically nilpotent $q$ in a complete strongly non-archimedean commutative ring. -/
theorem summable_abPow_mul_pow_choose_two (a b : R) {q : R} (hq : IsTopologicallyNilpotent q) :
    Summable (fun n : ℤ ↦ abPow a b n * q ^ (n.natAbs.choose 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · rw [summable_iff_tendsto_atTop_zero]
    simpa only [abPow_natCast, Int.natAbs_natCast] using tendsto_pow_mul_pow_choose_two_zero a hq
  · rw [← summable_nat_add_iff 1, summable_iff_tendsto_atTop_zero]
    exact ((tendsto_pow_mul_pow_choose_two_zero b hq).comp (Filter.tendsto_add_atTop_nat 1)).congr
      fun _ ↦ rfl

private lemma jtp_general_fiber_nat [T2Space R] {a b q : R}
    (hq : IsTopologicallyNilpotent q) (hab : a * b = q) (l : ℕ) :
    (∑' j : ℕ, qPochhammerInfInner a q (j + l) * qPochhammerInfInner b q j) =
      a ^ l * q ^ (l.choose 2) * Ring.inverse (qPochhammerInf q q) := by
  rw [← tsum_ringInverse_qPochhammer_mul_pow_nonarchimedean hq l,
    ← (summable_jtp_iden_term hq l).tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [qPochhammerInfInner_def, qPochhammerInfInner_def]
  have hab_pow : a ^ (j + l) * b ^ j = a ^ l * q ^ j := by
    rw [pow_add, mul_comm (a ^ j), mul_assoc, ← mul_pow, hab]
  have hq_exp : q ^ j * q ^ (j + l).choose 2 * q ^ j.choose 2 =
      q ^ l.choose 2 * q ^ (j * (j + l)) := by
    rw [← pow_add, ← pow_add, nat_jtp_exponent j l, pow_add]
  linear_combination
    (Ring.inverse (qPochhammer q q j) * Ring.inverse (qPochhammer q q (j + l)) *
      (q ^ (j + l).choose 2 * q ^ j.choose 2)) * hab_pow +
    (Ring.inverse (qPochhammer q q j) * Ring.inverse (qPochhammer q q (j + l)) * a ^ l) * hq_exp

/-- Theorem `thm:jtp-general` (negative signs on the left, `main.tex:1659–1662`): in a complete
Hausdorff strongly non-archimedean commutative ring, if $q$ is topologically nilpotent and
$a b = q$, then
$(q; q)_\infty (-a; q)_\infty (-b; q)_\infty =
\sum_{n \in \mathbb{Z}} e_{a, b}(n) q^{\binom{|n|}{2}}$. -/
theorem jacobi_triple_product [T2Space R] {a b q : R}
    (hq : IsTopologicallyNilpotent q) (hab : a * b = q) :
    qPochhammerInf q q * qPochhammerInf (-a) q * qPochhammerInf (-b) q =
      ∑' n : ℤ, abPow a b n * q ^ (n.natAbs.choose 2) := by
  let P : ℕ × ℕ → R := fun p ↦ qPochhammerInfInner a q p.1 * qPochhammerInfInner b q p.2
  have hP : Summable P := summable_mul_prod_of_summable
    (summable_qPochhammerInfInner a hq) (summable_qPochhammerInfInner b hq)
  have hP_comp : Summable (fun p : ℤ × ℕ ↦ P (jtpGeneralEquiv p)) :=
    jtpGeneralEquiv.summable_iff.mpr hP
  have hprod : qPochhammerInf (-a) q * qPochhammerInf (-b) q =
      (∑' n : ℤ, abPow a b n * q ^ (n.natAbs.choose 2)) * Ring.inverse (qPochhammerInf q q) := by
    calc
      qPochhammerInf (-a) q * qPochhammerInf (-b) q
        = ∑' p : ℕ × ℕ, P p := by
            rw [qPochhammerInf_eq_tsum hq, qPochhammerInf_eq_tsum hq, neg_neg, neg_neg]
            exact (summable_qPochhammerInfInner a hq).tsum_mul_tsum
              (summable_qPochhammerInfInner b hq) hP
      _ = ∑' p : ℤ × ℕ, P (jtpGeneralEquiv p) := (jtpGeneralEquiv.tsum_eq P).symm
      _ = ∑' n : ℤ, ∑' j : ℕ, P (jtpGeneralEquiv (n, j)) :=
            hP_comp.tsum_prod' fun n ↦ hP_comp.comp_injective (Prod.mk_right_injective n)
      _ = ∑' n : ℤ, abPow a b n * q ^ (n.natAbs.choose 2) * Ring.inverse (qPochhammerInf q q) := by
            refine tsum_congr fun n ↦ ?_
            cases n with
            | ofNat l => exact jtp_general_fiber_nat hq hab l
            | negSucc l =>
              have hcomm : (fun j : ℕ ↦ P (jtpGeneralEquiv (Int.negSucc l, j))) =
                  fun j : ℕ ↦ qPochhammerInfInner b q (j + (l + 1)) * qPochhammerInfInner a q j :=
                funext fun j ↦ by
                  dsimp only [P, jtpGeneralEquiv, Equiv.coe_fn_mk]; rw [mul_comm, add_assoc]
              rw [hcomm]
              exact jtp_general_fiber_nat hq (mul_comm b a ▸ hab) (l + 1)
      _ = (∑' n : ℤ, abPow a b n * q ^ (n.natAbs.choose 2)) * Ring.inverse (qPochhammerInf q q) :=
            (summable_abPow_mul_pow_choose_two a b hq).tsum_mul_right _
  have hu := isUnit_qPochhammerInf_self hq
  linear_combination
    qPochhammerInf q q * hprod +
      (∑' n : ℤ, abPow a b n * q ^ (n.natAbs.choose 2)) * Ring.mul_inverse_cancel _ hu

/-- Theorem `thm:jtp-general` (negative signs on the right, `main.tex:1647, 1664–1667`): in a
complete Hausdorff strongly non-archimedean commutative ring, if $q$ is topologically nilpotent
and $a b = q$, then
$(q; q)_\infty (a; q)_\infty (b; q)_\infty =
\sum_{n \in \mathbb{Z}} e_{-a, -b}(n) q^{\binom{|n|}{2}}$. -/
theorem jacobi_triple_product' [T2Space R] {a b q : R}
    (hq : IsTopologicallyNilpotent q) (hab : a * b = q) :
    qPochhammerInf q q * qPochhammerInf a q * qPochhammerInf b q =
      ∑' n : ℤ, abPow (-a) (-b) n * q ^ (n.natAbs.choose 2) := by
  have h := jacobi_triple_product (a := -a) (b := -b) hq (by rw [neg_mul_neg, hab])
  rwa [neg_neg, neg_neg] at h

end GeneralJTPTheorems

end GeneralJTP

/-! ### Part D: Analytic Jacobi Triple Product over `ℂ` (`thm:JTP`, §1.1) -/

section AnalyticComplexJTP

private lemma hasProd_one_sub_mul_pow_complex {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    HasProd (fun m : ℕ ↦ 1 - a * q ^ m) (TauCeti.qPochhammerInf a q) := by
  have hm : Multipliable (fun n : ℕ ↦ 1 - a * q ^ (n + 1)) := by
    simpa only [mul_comm a] using TauCeti.multipliable_one_sub_pow_mul hq a
  have h0 : HasProd (fun m : ℕ ↦ 1 - a * q ^ m)
      ((∏ i ∈ range 1, (1 - a * q ^ i)) * ∏' n : ℕ, (1 - a * q ^ (n + 1))) :=
    hm.hasProd.prod_range_mul
  rw [Finset.prod_range_one, pow_zero, mul_one] at h0
  simpa only [mul_comm a, TauCeti.qPochhammerInf_def] using h0

private lemma hasProd_jtp_factors_complex {q z : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun m : ℕ ↦ (1 - q ^ (m + 1)) * (1 - z * q ^ m) * (1 - z⁻¹ * q ^ (m + 1)))
      (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf z q *
        TauCeti.qPochhammerInf (q / z) q) := by
  have h1 : HasProd (fun m : ℕ ↦ 1 - q ^ (m + 1)) (TauCeti.qPochhammerInf q q) := by
    simpa only [pow_succ'] using hasProd_one_sub_mul_pow_complex hq q
  have h2 : HasProd (fun m : ℕ ↦ 1 - z * q ^ m) (TauCeti.qPochhammerInf z q) :=
    hasProd_one_sub_mul_pow_complex hq z
  have h3 : HasProd (fun m : ℕ ↦ 1 - z⁻¹ * q ^ (m + 1)) (TauCeti.qPochhammerInf (q / z) q) := by
    refine (hasProd_one_sub_mul_pow_complex hq (q / z)).congr_fun fun m ↦ ?_
    rw [pow_succ', div_eq_inv_mul, mul_assoc]
  exact (h1.mul h2).mul h3

/-- Theorem `thm:JTP` (`HasSum` form, `main.tex:416–422`): for $q, z \in \mathbb{C}$ with
$\lVert q \rVert < 1$ and $z \ne 0$, the bilateral theta series
$\sum_{n \in \mathbb{Z}} (-1)^n z^n q^{n(n - 1)/2}$ converges unconditionally to the infinite
product $\prod_{m = 0}^\infty (1 - q^{m + 1})(1 - z q^m)(1 - z^{-1} q^{m + 1})$. -/
theorem hasSum_jacobi_triple_product_complex {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * z ^ n * q ^ (n * (n - 1) / 2))
      (∏' m : ℕ, (1 - q ^ (m + 1)) * (1 - z * q ^ m) * (1 - z⁻¹ * q ^ (m + 1))) := by
  rw [(hasProd_jtp_factors_complex (z := z) hq).tprod_eq]
  refine (QCalculus.hasSum_jacobi_triple_product hq hz).congr_fun fun n ↦ ?_
  ring

/-- Theorem `thm:JTP` (`main.tex:416–422`, Jacobi Triple Product over $\mathbb{C}$): for
$q, z \in \mathbb{C}$ with $\lVert q \rVert < 1$ and $z \ne 0$,
$\sum_{n \in \mathbb{Z}} (-1)^n z^n q^{n(n - 1)/2} =
\prod_{m = 0}^\infty (1 - q^{m + 1})(1 - z q^m)(1 - z^{-1} q^{m + 1})$. -/
theorem jacobi_triple_product_complex {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∑' n : ℤ, (-1 : ℂ) ^ n * z ^ n * q ^ (n * (n - 1) / 2)) =
      ∏' m : ℕ, (1 - q ^ (m + 1)) * (1 - z * q ^ m) * (1 - z⁻¹ * q ^ (m + 1)) :=
  (hasSum_jacobi_triple_product_complex hq hz).tsum_eq

/-- Theorem `thm:JTP` (`HasProd` form, `main.tex:416–422`): for $q, z \in \mathbb{C}$ with
$\lVert q \rVert < 1$ and $z \ne 0$, the infinite product
$\prod_{m = 0}^\infty (1 - q^{m + 1})(1 - z q^m)(1 - z^{-1} q^{m + 1})$ converges unconditionally
to $\sum_{n \in \mathbb{Z}} (-1)^n z^n q^{n(n - 1)/2}$. -/
theorem hasProd_jacobi_triple_product_complex {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasProd (fun m : ℕ ↦ (1 - q ^ (m + 1)) * (1 - z * q ^ m) * (1 - z⁻¹ * q ^ (m + 1)))
      (∑' n : ℤ, (-1 : ℂ) ^ n * z ^ n * q ^ (n * (n - 1) / 2)) := by
  rw [jacobi_triple_product_complex hq hz, (hasProd_jtp_factors_complex (z := z) hq).tprod_eq]
  exact hasProd_jtp_factors_complex hq

end AnalyticComplexJTP

end Papers.arxiv_2607_01544
