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
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2607_01544.FiniteQIdentities
public import Papers.arxiv_2607_01544.InfiniteQPochhammer
public import Papers.arxiv_2607_01544.JacobiTripleProduct
public import Papers.arxiv_2607_01544.StrongNonarchimedean

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The Rogers--Ramanujan Identities

Formalization of the Rogers--Ramanujan identities over complete Hausdorff strongly non-archimedean
commutative rings, their relaxation to arbitrary complete Hausdorff non-archimedean commutative
rings via continuous power-series evaluation, and the classical formal power series statement from
Kenny Lau, Seewoo Lee, and Ken Ono, *Formalized $q$-series: The Rogers--Ramanujan Identities and
Beyond* (`arXiv:2607.01544`).

## Main declarations

- `first_rogers_ramanujan_hasSum_strong`, `second_rogers_ramanujan_hasSum_strong`: `HasSum` forms
  of the first and second Rogers--Ramanujan identities over complete Hausdorff strongly
  non-archimedean commutative rings, proved by combining the limiting Bailey's lemma, the general
  Jacobi triple product identity, and the 5-fold splitting lemma for $(q; q)_\infty$.
- `first_rogers_ramanujan_hasSum`, `first_rogers_ramanujan`, `second_rogers_ramanujan_hasSum`,
  `second_rogers_ramanujan`: relaxation of both Rogers--Ramanujan identities to arbitrary complete
  Hausdorff non-archimedean commutative rings by pushing forward from $\mathbb{Z}\llbracket X
  \rrbracket$ along `powerSeriesEvalInt`.
- `rogersRamanujanG`, `rogersRamanujanG_def`, `rogersRamanujanG_zero`, `rogersRamanujanH`,
  `rogersRamanujanH_def`, `rogersRamanujanH_zero`: the two Rogers--Ramanujan $q$-series $G(q)$ and
  $H(q)$ and their basic unfolding and evaluation lemmas.
- `rogers_ramanujan_identities_powerSeries`, `rogers_ramanujan_identities_powerSeries_mul`: the
  formal power series Rogers--Ramanujan identities in `PowerSeries R` (for any discrete
  commutative ring `R`), both in inverse-product form and in cleared-denominator product form.

## Source correspondence

All references are to `main.tex` (`arXiv:2607.01544`):

- Section 1.1, Equations `RR1` and Theorem `thm:RR_Identities` (lines 440–452):
  `rogersRamanujanG`, `rogersRamanujanH`, `rogers_ramanujan_identities_powerSeries`,
  `rogers_ramanujan_identities_powerSeries_mul`.
- Section 5.2 (lines 1743–1839): `first_rogers_ramanujan_hasSum_strong`,
  `second_rogers_ramanujan_hasSum_strong`.
- Section 5.3 `sec:relax` (lines 1846–1860): `first_rogers_ramanujan_hasSum`,
  `first_rogers_ramanujan`, `second_rogers_ramanujan_hasSum`, `second_rogers_ramanujan`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_01544

open Filter Topology
open QAnalogue (qInt qPochhammer)

/-! ### Arithmetic, Bilateral Folding, and Splitting Helpers -/

section Helpers

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma rr1_exp_pos (r : ℕ) : 2 * r ^ 2 + r.choose 2 = 2 * r + 5 * r.choose 2 := by
  cases r with
  | zero => simp
  | succ k =>
    have h := two_mul_choose_two (k + 1)
    rw [Nat.add_sub_cancel] at h
    have hring : 4 * (k + 1) ^ 2 + (k + 1) * k = 4 * (k + 1) + 5 * ((k + 1) * k) := by ring
    omega

private lemma rr1_exp_neg (r : ℕ) : 2 * r ^ 2 + r.choose 2 + r = 3 * r + 5 * r.choose 2 := by
  have := rr1_exp_pos r; omega

private lemma rr2_exp_neg (r : ℕ) : 2 * r ^ 2 + 2 * r + r.choose 2 = 4 * r + 5 * r.choose 2 := by
  have := rr1_exp_pos r; omega

private lemma rr2_exp_pos (r : ℕ) :
    2 * r ^ 2 + 2 * r + r.choose 2 + (2 * r + 1) = (r + 1) + 5 * (r + 1).choose 2 := by
  have h1 := rr2_exp_neg r
  have h2 : (r + 1).choose 2 = r.choose 2 + r := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  omega

private lemma map_ringInverse_of_isUnit {R S F : Type*} [MonoidWithZero R] [MonoidWithZero S]
    [FunLike F R S] [MonoidWithZeroHomClass F R S] (f : F) {x : R} (hx : IsUnit x) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit]
  exact (Ring.inverse_unit (Units.map (MonoidHom.ofClass f) u)).symm

private lemma cancel_five_factors {R : Type*} [CommRing R] {a b c d e P : R}
    (hP : P = a * b * c * d * e) (hPu : IsUnit P) (hau : IsUnit a) (hbu : IsUnit b) :
    Ring.inverse P * (e * c * d) = Ring.inverse a * Ring.inverse b := by
  apply hPu.mul_left_cancel
  linear_combination
    (e * c * d) * Ring.mul_inverse_cancel P hPu - (Ring.inverse a * Ring.inverse b) * hP -
    (c * d * e) * (b * Ring.inverse b) * Ring.mul_inverse_cancel a hau -
    (c * d * e) * Ring.mul_inverse_cancel b hbu

private lemma hasSum_fold_int_zero {G : Type*} [AddCommGroup G] [UniformSpace G]
    [IsUniformAddGroup G] [CompleteSpace G] [T2Space G] {f : ℤ → G} (hf : Summable f) :
    HasSum (fun r : ℕ ↦ if r = 0 then f 0 else f (r : ℤ) + f (-(r : ℤ))) (∑' n : ℤ, f n) := by
  let g : ℕ → G := fun r ↦ if r = 0 then f 0 else f (r : ℤ) + f (-(r : ℤ))
  have hf_pos : Summable (fun k : ℕ ↦ f ((k : ℤ) + 1)) := hf.comp_injective fun a b h ↦ by omega
  have hf_neg : Summable (fun k : ℕ ↦ f (-((k : ℤ) + 1))) := hf.comp_injective fun a b h ↦ by omega
  have htail : HasSum (fun k : ℕ ↦ g (k + 1))
      ((∑' k : ℕ, f ((k : ℤ) + 1)) + ∑' k : ℕ, f (-((k : ℤ) + 1))) :=
    (hf_pos.hasSum.add hf_neg.hasSum).congr_fun fun k ↦ by simp [g]
  have hval :
      g 0 + ((∑' k : ℕ, f ((k : ℤ) + 1)) + ∑' k : ℕ, f (-((k : ℤ) + 1))) = ∑' n : ℤ, f n := by
    rw [show g 0 = f 0 from rfl, tsum_of_add_one_of_neg_add_one hf_pos hf_neg]
    abel
  exact hval ▸ htail.zero_add

private lemma hasSum_fold_int_shift {G : Type*} [AddCommGroup G] [UniformSpace G]
    [IsUniformAddGroup G] [CompleteSpace G] [T2Space G] {f : ℤ → G} (hf : Summable f) :
    HasSum (fun r : ℕ ↦ f (-(r : ℤ)) + f ((r : ℤ) + 1)) (∑' n : ℤ, f n) := by
  have hf_neg : Summable (fun r : ℕ ↦ f (-(r : ℤ))) := hf.comp_injective fun a b h ↦ by omega
  have hf_pos : Summable (fun r : ℕ ↦ f ((r : ℤ) + 1)) := hf.comp_injective fun a b h ↦ by omega
  have hsum : HasSum (fun r : ℕ ↦ f (-(r : ℤ)) + f ((r : ℤ) + 1))
      ((∑' r : ℕ, f (-(r : ℤ))) + ∑' r : ℕ, f ((r : ℤ) + 1)) :=
    hf_neg.hasSum.add hf_pos.hasSum
  have hneg_tsum : ∑' n : ℤ, f (-n) = ∑' n : ℤ, f n := (Equiv.neg ℤ).tsum_eq f
  have hsplit : ∑' n : ℤ, f (-n) = (∑' r : ℕ, f (-(r : ℤ))) + ∑' r : ℕ, f ((r : ℤ) + 1) := by
    simpa only [neg_neg] using tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ f (-n))
      hf_neg (by simpa only [neg_neg] using hf_pos)
  rw [← hsplit, hneg_tsum] at hsum
  exact hsum

private lemma qPochhammerInf_split_five {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] [StrongNonarchimedeanRing R]
    {q : R} (hq : IsTopologicallyNilpotent q) :
    qPochhammerInf q q =
      qPochhammerInf q (q ^ 5) * qPochhammerInf (q ^ 2) (q ^ 5) *
        qPochhammerInf (q ^ 3) (q ^ 5) * qPochhammerInf (q ^ 4) (q ^ 5) *
        qPochhammerInf (q ^ 5) (q ^ 5) := by
  have h := qPochhammerInf_eq_prod_range (a := q) (m := 5) (by norm_num) hq
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one] at h
  have h0 : q * q ^ 0 = q := by ring
  have h1 : q * q ^ 1 = q ^ 2 := by ring
  have h2 : q * q ^ 2 = q ^ 3 := by ring
  have h3 : q * q ^ 3 = q ^ 4 := by ring
  have h4 : q * q ^ 4 = q ^ 5 := by ring
  rw [h0, h1, h2, h3, h4] at h
  exact h

end Helpers

/-! ### Part A: Strongly Non-Archimedean Rogers--Ramanujan Identities (§5.2) -/

section StrongRogersRamanujan

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [CompleteSpace R] [T2Space R] [StrongNonarchimedeanRing R]

/-- First Rogers--Ramanujan identity (`HasSum` form over complete Hausdorff strongly
non-archimedean commutative rings, `main.tex:1791–1794`):
$\sum_{j = 0}^\infty q^{j^2} (q; q)_j^{-1} = (q; q^5)_\infty^{-1} (q^4; q^5)_\infty^{-1}$. -/
theorem first_rogers_ramanujan_hasSum_strong {q : R} (hq : IsTopologicallyNilpotent q) :
    HasSum (fun j : ℕ ↦ q ^ (j ^ 2) * Ring.inverse (qPochhammer q q j))
      (Ring.inverse (qPochhammerInf q (q ^ 5)) *
        Ring.inverse (qPochhammerInf (q ^ 4) (q ^ 5))) := by
  have hq5 : IsTopologicallyNilpotent (q ^ 5) := isTopologicallyNilpotent_pow hq (by norm_num)
  let f : ℤ → R := fun n ↦ abPow (-(q ^ 2)) (-(q ^ 3)) n * (q ^ 5) ^ (n.natAbs.choose 2)
  have hfold := hasSum_fold_int_zero (summable_abPow_mul_pow_choose_two (-(q ^ 2)) (-(q ^ 3)) hq5)
  have hterm : ∀ r : ℕ,
      (1 : R) ^ r * q ^ (r ^ 2) * rrAlphaT₁ q r =
        if r = 0 then f 0 else f (r : ℤ) + f (-(r : ℤ)) := by
    intro r
    cases r with
    | zero => simp [f, rrAlphaT₁_def]
    | succ k =>
      have hneg_eq : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := rfl
      simp only [Nat.succ_ne_zero, ite_false, one_pow, one_mul, rrAlphaT₁_def, rrAlpha₁_succ, f,
        hneg_eq, abPow_natCast, abPow_negSucc, Int.natAbs_natCast, Int.natAbs_negSucc]
      rw [neg_eq_neg_one_mul (q ^ 2), neg_eq_neg_one_mul (q ^ 3), mul_pow, mul_pow,
        ← pow_mul, ← pow_mul, ← pow_mul,
        mul_assoc ((-1 : R) ^ (k + 1)) (q ^ (2 * (k + 1))),
        mul_assoc ((-1 : R) ^ (k + 1)) (q ^ (3 * (k + 1))),
        ← pow_add, ← pow_add, ← rr1_exp_pos (k + 1), ← rr1_exp_neg (k + 1),
        pow_add (a := q) (2 * (k + 1) ^ 2 + (k + 1).choose 2) (k + 1)]
      have hq2 : q ^ ((k + 1) ^ 2) * q ^ ((k + 1) ^ 2) * q ^ ((k + 1).choose 2) =
          q ^ (2 * (k + 1) ^ 2 + (k + 1).choose 2) := by
        rw [← pow_add, ← pow_add, two_mul]
      linear_combination ((-1 : R) ^ (k + 1) * (1 + q ^ (k + 1))) * hq2
  have hfold' : HasSum (fun r : ℕ ↦ (1 : R) ^ r * q ^ (r ^ 2) * rrAlphaT₁ q r) (∑' n : ℤ, f n) :=
    hfold.congr_fun hterm
  have hα : Filter.Tendsto (fun r : ℕ ↦ (1 : R) ^ r * q ^ (r ^ 2) * rrAlphaT₁ q r)
      Filter.atTop (𝓝 0) :=
    summable_iff_tendsto_atTop_zero.mp hfold'.summable
  have hbp : IsBaileyPair 1 q (rrAlphaT₁ q) (rrBetaT q) :=
    isBaileyPair_rrAlphaT₁_rrBetaT (isUnit_qPochhammer_self hq)
  have hbailey := hasSum_bailey_limit 1 q (rrAlphaT₁ q) (rrBetaT q) hbp hq (by simpa using hq) hα
  have hlhs : (fun j : ℕ ↦ (1 : R) ^ j * q ^ (j ^ 2) * rrBetaT q j) =
      fun j : ℕ ↦ q ^ (j ^ 2) * Ring.inverse (qPochhammer q q j) :=
    funext fun j ↦ by simp only [one_pow, one_mul, rrBetaT_def]
  rw [hlhs, one_mul, hfold'.tsum_eq] at hbailey
  have hjtp : ∑' n : ℤ, f n =
      qPochhammerInf (q ^ 5) (q ^ 5) * qPochhammerInf (q ^ 2) (q ^ 5) *
        qPochhammerInf (q ^ 3) (q ^ 5) :=
    (jacobi_triple_product' hq5 (by ring : q ^ 2 * q ^ 3 = q ^ 5)).symm
  have hrhs : Ring.inverse (qPochhammerInf q q) * (∑' n : ℤ, f n) =
      Ring.inverse (qPochhammerInf q (q ^ 5)) * Ring.inverse (qPochhammerInf (q ^ 4) (q ^ 5)) := by
    rw [hjtp]
    refine cancel_five_factors ?_ (isUnit_qPochhammerInf_self hq)
      (isUnit_qPochhammerInf_of_isTopologicallyNilpotent hq hq5)
      (isUnit_qPochhammerInf_of_isTopologicallyNilpotent
        (isTopologicallyNilpotent_pow hq (by norm_num : (4 : ℕ) ≠ 0)) hq5)
    rw [qPochhammerInf_split_five hq]; ring
  exact hrhs ▸ hbailey

/-- Second Rogers--Ramanujan identity (`HasSum` form over complete Hausdorff strongly
non-archimedean commutative rings, `main.tex:1834–1838`):
$\sum_{j = 0}^\infty q^{j(j + 1)} (q; q)_j^{-1} = (q^2; q^5)_\infty^{-1} (q^3; q^5)_\infty^{-1}$.
-/
theorem second_rogers_ramanujan_hasSum_strong {q : R} (hq : IsTopologicallyNilpotent q) :
    HasSum (fun j : ℕ ↦ q ^ (j * (j + 1)) * Ring.inverse (qPochhammer q q j))
      (Ring.inverse (qPochhammerInf (q ^ 2) (q ^ 5)) *
        Ring.inverse (qPochhammerInf (q ^ 3) (q ^ 5))) := by
  have hq2 : IsTopologicallyNilpotent (q * q) :=
    isTopologicallyNilpotent_mul_of_commute hq hq (Commute.refl q)
  have hq5 : IsTopologicallyNilpotent (q ^ 5) := isTopologicallyNilpotent_pow hq (by norm_num)
  let f : ℤ → R := fun n ↦ abPow (-q) (-(q ^ 4)) n * (q ^ 5) ^ (n.natAbs.choose 2)
  have hfold := hasSum_fold_int_shift (summable_abPow_mul_pow_choose_two (-q) (-(q ^ 4)) hq5)
  have hterm : ∀ r : ℕ,
      (1 - q) * (q ^ r * q ^ (r ^ 2) * rrAlphaT₂ q r) = f (-(r : ℤ)) + f ((r : ℤ) + 1) := by
    intro r
    have hpos : f ((r : ℤ) + 1) =
        (-1 : R) ^ (r + 1) * q ^ ((r + 1) + 5 * (r + 1).choose 2) := by
      have hcast : ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) := by push_cast; rfl
      simp only [f, hcast, abPow_natCast, Int.natAbs_natCast]
      rw [neg_eq_neg_one_mul q, mul_pow, ← pow_mul, mul_assoc, ← pow_add]
    have hneg : f (-(r : ℤ)) = (-1 : R) ^ r * q ^ (4 * r + 5 * r.choose 2) := by
      cases r with
      | zero => simp [f]
      | succ k =>
        have hcast : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := rfl
        simp only [f, hcast, abPow_negSucc, Int.natAbs_negSucc]
        rw [neg_eq_neg_one_mul (q ^ 4), mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
    rw [hpos, hneg, ← rr2_exp_neg r, ← rr2_exp_pos r, pow_add, pow_succ, rrAlphaT₂_def]
    have hqexp : q ^ r * q ^ (r ^ 2) * q ^ (r ^ 2 + r + r.choose 2) =
        q ^ (2 * r ^ 2 + 2 * r + r.choose 2) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have htel := QAnalogue.one_sub_mul_qInt q (2 * r + 1)
    linear_combination
      ((-1 : R) ^ r * q ^ (2 * r ^ 2 + 2 * r + r.choose 2)) * htel +
      ((1 - q) * (-1 : R) ^ r * qInt q (2 * r + 1)) * hqexp
  have h1q : IsUnit (1 - q) := isUnit_one_sub_of_isTopologicallyNilpotent hq
  have hfold_mul :
      HasSum (fun r : ℕ ↦ (1 - q) * (q ^ r * q ^ (r ^ 2) * rrAlphaT₂ q r)) (∑' n : ℤ, f n) :=
    hfold.congr_fun hterm
  have hα_hasSum :
      HasSum (fun r : ℕ ↦ q ^ r * q ^ (r ^ 2) * rrAlphaT₂ q r)
        (Ring.inverse (1 - q) * ∑' n : ℤ, f n) := by
    refine (hfold_mul.mul_left (Ring.inverse (1 - q))).congr_fun fun r ↦ ?_
    rw [← mul_assoc, Ring.inverse_mul_cancel _ h1q, one_mul]
  have hα : Filter.Tendsto (fun r : ℕ ↦ q ^ r * q ^ (r ^ 2) * rrAlphaT₂ q r)
      Filter.atTop (𝓝 0) :=
    summable_iff_tendsto_atTop_zero.mp hα_hasSum.summable
  have hbp : IsBaileyPair q q (rrAlphaT₂ q) (rrBetaT q) :=
    isBaileyPair_rrAlphaT₂_rrBetaT (isUnit_qPochhammer_self hq)
  have hbailey := hasSum_bailey_limit q q (rrAlphaT₂ q) (rrBetaT q) hbp hq hq2 hα
  have hlhs : (fun j : ℕ ↦ q ^ j * q ^ (j ^ 2) * rrBetaT q j) =
      fun j : ℕ ↦ q ^ (j * (j + 1)) * Ring.inverse (qPochhammer q q j) :=
    funext fun j ↦ by rw [rrBetaT_def, ← pow_add]; congr 2; ring
  rw [hlhs, hα_hasSum.tsum_eq] at hbailey
  have hshift : qPochhammerInf q q = (1 - q) * qPochhammerInf (q * q) q := by
    simpa only [QAnalogue.qPochhammer_one, pow_one] using qPochhammerInf_eq_qPochhammer_mul q hq 1
  have hu := isUnit_qPochhammerInf_self hq
  have hu_qq := isUnit_qPochhammerInf_of_isTopologicallyNilpotent hq2 hq
  have hinv_rel :
      Ring.inverse (qPochhammerInf (q * q) q) * Ring.inverse (1 - q) =
        Ring.inverse (qPochhammerInf q q) := by
    apply hu.mul_left_cancel
    linear_combination
      (Ring.inverse (qPochhammerInf (q * q) q) * Ring.inverse (1 - q)) * hshift +
      (qPochhammerInf (q * q) q * Ring.inverse (qPochhammerInf (q * q) q)) *
        Ring.mul_inverse_cancel (1 - q) h1q +
      Ring.mul_inverse_cancel (qPochhammerInf (q * q) q) hu_qq -
      Ring.mul_inverse_cancel (qPochhammerInf q q) hu
  have hjtp : ∑' n : ℤ, f n =
      qPochhammerInf (q ^ 5) (q ^ 5) * qPochhammerInf q (q ^ 5) *
        qPochhammerInf (q ^ 4) (q ^ 5) :=
    (jacobi_triple_product' hq5 (by ring : q * q ^ 4 = q ^ 5)).symm
  have hrhs :
      Ring.inverse (qPochhammerInf (q * q) q) * (Ring.inverse (1 - q) * ∑' n : ℤ, f n) =
        Ring.inverse (qPochhammerInf (q ^ 2) (q ^ 5)) *
          Ring.inverse (qPochhammerInf (q ^ 3) (q ^ 5)) := by
    rw [← mul_assoc, hinv_rel, hjtp]
    refine cancel_five_factors ?_ hu
      (isUnit_qPochhammerInf_of_isTopologicallyNilpotent
        (isTopologicallyNilpotent_pow hq (by norm_num : (2 : ℕ) ≠ 0)) hq5)
      (isUnit_qPochhammerInf_of_isTopologicallyNilpotent
        (isTopologicallyNilpotent_pow hq (by norm_num : (3 : ℕ) ≠ 0)) hq5)
    rw [qPochhammerInf_split_five hq]; ring
  exact hrhs ▸ hbailey

end StrongRogersRamanujan

/-! ### Part B: Relaxation to Complete Non-Archimedean Rings (§5.3) -/

section Pushforward

open scoped PowerSeries.WithPiTopology

private lemma isTopologicallyNilpotent_powerSeriesX (R : Type*) [CommRing R]
    [TopologicalSpace R] :
    IsTopologicallyNilpotent (PowerSeries.X : PowerSeries R) :=
  PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero
    PowerSeries.constantCoeff_X

private lemma isUnit_qPochhammerInf_pow_five_of_continuous_ringHom {S : Type*} [CommRing S]
    [TopologicalSpace S] [T2Space S] (φ : PowerSeries ℤ →+* S) (hφ : Continuous φ)
    {k : ℕ} (hk : k ≠ 0) :
    IsUnit (qPochhammerInf ((φ PowerSeries.X) ^ k) ((φ PowerSeries.X) ^ 5)) := by
  have hX := isTopologicallyNilpotent_powerSeriesX ℤ
  have hX5 : IsTopologicallyNilpotent ((PowerSeries.X : PowerSeries ℤ) ^ 5) :=
    isTopologicallyNilpotent_pow hX (by norm_num)
  have hu := isUnit_qPochhammerInf_of_isTopologicallyNilpotent
    (isTopologicallyNilpotent_pow hX hk) hX5
  have hmap : φ (qPochhammerInf ((PowerSeries.X : PowerSeries ℤ) ^ k) (PowerSeries.X ^ 5)) =
      qPochhammerInf ((φ PowerSeries.X) ^ k) ((φ PowerSeries.X) ^ 5) := by
    rw [map_qPochhammerInf φ hφ _ hX5, map_pow, map_pow]
  exact hmap ▸ hu.map φ

private lemma first_rogers_ramanujan_hasSum_of_continuous_ringHom {S : Type*} [CommRing S]
    [TopologicalSpace S] [T2Space S] (φ : PowerSeries ℤ →+* S) (hφ : Continuous φ) :
    HasSum
      (fun j : ℕ ↦ (φ PowerSeries.X) ^ (j ^ 2) *
        Ring.inverse (qPochhammer (φ PowerSeries.X) (φ PowerSeries.X) j))
      (Ring.inverse (qPochhammerInf (φ PowerSeries.X) ((φ PowerSeries.X) ^ 5)) *
        Ring.inverse (qPochhammerInf ((φ PowerSeries.X) ^ 4) ((φ PowerSeries.X) ^ 5))) := by
  have hX := isTopologicallyNilpotent_powerSeriesX ℤ
  have hX5 : IsTopologicallyNilpotent ((PowerSeries.X : PowerSeries ℤ) ^ 5) :=
    isTopologicallyNilpotent_pow hX (by norm_num)
  have hmap := (first_rogers_ramanujan_hasSum_strong hX).map φ.toAddMonoidHom hφ
  have hlhs :
      (fun j : ℕ ↦ φ ((PowerSeries.X : PowerSeries ℤ) ^ (j ^ 2) *
        Ring.inverse (qPochhammer PowerSeries.X PowerSeries.X j))) =
      fun j : ℕ ↦ (φ PowerSeries.X) ^ (j ^ 2) *
        Ring.inverse (qPochhammer (φ PowerSeries.X) (φ PowerSeries.X) j) :=
    funext fun j ↦ by
      rw [map_mul, map_pow, map_ringInverse_of_isUnit φ (isUnit_qPochhammer_self hX j),
        QAnalogue.map_qPochhammer]
  have hrhs :
      φ (Ring.inverse (qPochhammerInf (PowerSeries.X : PowerSeries ℤ) (PowerSeries.X ^ 5)) *
          Ring.inverse (qPochhammerInf (PowerSeries.X ^ 4) (PowerSeries.X ^ 5))) =
        Ring.inverse (qPochhammerInf (φ PowerSeries.X) ((φ PowerSeries.X) ^ 5)) *
          Ring.inverse (qPochhammerInf ((φ PowerSeries.X) ^ 4) ((φ PowerSeries.X) ^ 5)) := by
    have hu1 := isUnit_qPochhammerInf_of_isTopologicallyNilpotent hX hX5
    have hu4 := isUnit_qPochhammerInf_of_isTopologicallyNilpotent
      (isTopologicallyNilpotent_pow hX (by norm_num : (4 : ℕ) ≠ 0)) hX5
    rw [map_mul, map_ringInverse_of_isUnit φ hu1, map_ringInverse_of_isUnit φ hu4,
      map_qPochhammerInf φ hφ _ hX5, map_qPochhammerInf φ hφ _ hX5, map_pow, map_pow]
  change HasSum (fun j : ℕ ↦ φ _) (φ _) at hmap
  rwa [hlhs, hrhs] at hmap

private lemma second_rogers_ramanujan_hasSum_of_continuous_ringHom {S : Type*} [CommRing S]
    [TopologicalSpace S] [T2Space S] (φ : PowerSeries ℤ →+* S) (hφ : Continuous φ) :
    HasSum
      (fun j : ℕ ↦ (φ PowerSeries.X) ^ (j * (j + 1)) *
        Ring.inverse (qPochhammer (φ PowerSeries.X) (φ PowerSeries.X) j))
      (Ring.inverse (qPochhammerInf ((φ PowerSeries.X) ^ 2) ((φ PowerSeries.X) ^ 5)) *
        Ring.inverse (qPochhammerInf ((φ PowerSeries.X) ^ 3) ((φ PowerSeries.X) ^ 5))) := by
  have hX := isTopologicallyNilpotent_powerSeriesX ℤ
  have hX5 : IsTopologicallyNilpotent ((PowerSeries.X : PowerSeries ℤ) ^ 5) :=
    isTopologicallyNilpotent_pow hX (by norm_num)
  have hmap := (second_rogers_ramanujan_hasSum_strong hX).map φ.toAddMonoidHom hφ
  have hlhs :
      (fun j : ℕ ↦ φ ((PowerSeries.X : PowerSeries ℤ) ^ (j * (j + 1)) *
        Ring.inverse (qPochhammer PowerSeries.X PowerSeries.X j))) =
      fun j : ℕ ↦ (φ PowerSeries.X) ^ (j * (j + 1)) *
        Ring.inverse (qPochhammer (φ PowerSeries.X) (φ PowerSeries.X) j) :=
    funext fun j ↦ by
      rw [map_mul, map_pow, map_ringInverse_of_isUnit φ (isUnit_qPochhammer_self hX j),
        QAnalogue.map_qPochhammer]
  have hrhs :
      φ (Ring.inverse (qPochhammerInf ((PowerSeries.X : PowerSeries ℤ) ^ 2) (PowerSeries.X ^ 5)) *
          Ring.inverse (qPochhammerInf (PowerSeries.X ^ 3) (PowerSeries.X ^ 5))) =
        Ring.inverse (qPochhammerInf ((φ PowerSeries.X) ^ 2) ((φ PowerSeries.X) ^ 5)) *
          Ring.inverse (qPochhammerInf ((φ PowerSeries.X) ^ 3) ((φ PowerSeries.X) ^ 5)) := by
    have hu2 := isUnit_qPochhammerInf_of_isTopologicallyNilpotent
      (isTopologicallyNilpotent_pow hX (by norm_num : (2 : ℕ) ≠ 0)) hX5
    have hu3 := isUnit_qPochhammerInf_of_isTopologicallyNilpotent
      (isTopologicallyNilpotent_pow hX (by norm_num : (3 : ℕ) ≠ 0)) hX5
    rw [map_mul, map_ringInverse_of_isUnit φ hu2, map_ringInverse_of_isUnit φ hu3,
      map_qPochhammerInf φ hφ _ hX5, map_qPochhammerInf φ hφ _ hX5, map_pow, map_pow, map_pow]
  change HasSum (fun j : ℕ ↦ φ _) (φ _) at hmap
  rwa [hlhs, hrhs] at hmap

end Pushforward

section NonarchimedeanRogersRamanujan

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [CompleteSpace R] [T2Space R] [NonarchimedeanRing R]

/-- First Rogers--Ramanujan identity (`HasSum` form) over an arbitrary complete Hausdorff
non-archimedean commutative ring (§5.3 `sec:relax`, `main.tex:1846–1854`). -/
theorem first_rogers_ramanujan_hasSum {q : R} (hq : IsTopologicallyNilpotent q) :
    HasSum (fun j : ℕ ↦ q ^ (j ^ 2) * Ring.inverse (qPochhammer q q j))
      (Ring.inverse (qPochhammerInf q (q ^ 5)) *
        Ring.inverse (qPochhammerInf (q ^ 4) (q ^ 5))) := by
  simpa only [powerSeriesEvalInt_X hq] using
    first_rogers_ramanujan_hasSum_of_continuous_ringHom
      (powerSeriesEvalInt hq) (continuous_powerSeriesEvalInt hq)

/-- First Rogers--Ramanujan identity over an arbitrary complete Hausdorff non-archimedean
commutative ring (§5.3 `sec:relax`, `main.tex:1851–1854`):
$\sum_{j = 0}^\infty q^{j^2} (q; q)_j^{-1} = (q; q^5)_\infty^{-1} (q^4; q^5)_\infty^{-1}$. -/
theorem first_rogers_ramanujan {q : R} (hq : IsTopologicallyNilpotent q) :
    (∑' j : ℕ, q ^ (j ^ 2) * Ring.inverse (qPochhammer q q j)) =
      Ring.inverse (qPochhammerInf q (q ^ 5)) * Ring.inverse (qPochhammerInf (q ^ 4) (q ^ 5)) :=
  (first_rogers_ramanujan_hasSum hq).tsum_eq

/-- Second Rogers--Ramanujan identity (`HasSum` form) over an arbitrary complete Hausdorff
non-archimedean commutative ring (§5.3 `sec:relax`, `main.tex:1846–1860`). -/
theorem second_rogers_ramanujan_hasSum {q : R} (hq : IsTopologicallyNilpotent q) :
    HasSum (fun j : ℕ ↦ q ^ (j * (j + 1)) * Ring.inverse (qPochhammer q q j))
      (Ring.inverse (qPochhammerInf (q ^ 2) (q ^ 5)) *
        Ring.inverse (qPochhammerInf (q ^ 3) (q ^ 5))) := by
  simpa only [powerSeriesEvalInt_X hq] using
    second_rogers_ramanujan_hasSum_of_continuous_ringHom
      (powerSeriesEvalInt hq) (continuous_powerSeriesEvalInt hq)

/-- Second Rogers--Ramanujan identity over an arbitrary complete Hausdorff non-archimedean
commutative ring (§5.3 `sec:relax`, `main.tex:1856–1859`):
$\sum_{j = 0}^\infty q^{j(j + 1)} (q; q)_j^{-1} = (q^2; q^5)_\infty^{-1} (q^3; q^5)_\infty^{-1}$.
-/
theorem second_rogers_ramanujan {q : R} (hq : IsTopologicallyNilpotent q) :
    (∑' j : ℕ, q ^ (j * (j + 1)) * Ring.inverse (qPochhammer q q j)) =
      Ring.inverse (qPochhammerInf (q ^ 2) (q ^ 5)) *
        Ring.inverse (qPochhammerInf (q ^ 3) (q ^ 5)) :=
  (second_rogers_ramanujan_hasSum hq).tsum_eq

end NonarchimedeanRogersRamanujan

/-! ### Part C: Formal Power Series Rogers--Ramanujan Identities (`thm:RR_Identities`, §1.1) -/

section RogersRamanujanSeriesDefs

variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- The first Rogers--Ramanujan $q$-series
$G(q) := \sum_{n = 0}^\infty q^{n^2} (q; q)_n^{-1}$ (`main.tex:440–441`). -/
noncomputable def rogersRamanujanG (q : R) : R :=
  ∑' n : ℕ, q ^ (n ^ 2) * Ring.inverse (qPochhammer q q n)

/-- Explicit unfolding of `rogersRamanujanG`. -/
lemma rogersRamanujanG_def (q : R) :
    rogersRamanujanG q = ∑' n : ℕ, q ^ (n ^ 2) * Ring.inverse (qPochhammer q q n) := rfl

/-- Evaluation of `rogersRamanujanG` at `0`: $G(0) = 1$. -/
@[simp] theorem rogersRamanujanG_zero : rogersRamanujanG (0 : R) = 1 := by
  rw [rogersRamanujanG_def, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow (pow_ne_zero 2 hn), zero_mul]

/-- The second Rogers--Ramanujan $q$-series
$H(q) := \sum_{n = 0}^\infty q^{n(n + 1)} (q; q)_n^{-1}$ (`main.tex:441–442`). -/
noncomputable def rogersRamanujanH (q : R) : R :=
  ∑' n : ℕ, q ^ (n * (n + 1)) * Ring.inverse (qPochhammer q q n)

/-- Explicit unfolding of `rogersRamanujanH`. -/
lemma rogersRamanujanH_def (q : R) :
    rogersRamanujanH q = ∑' n : ℕ, q ^ (n * (n + 1)) * Ring.inverse (qPochhammer q q n) := rfl

/-- Evaluation of `rogersRamanujanH` at `0`: $H(0) = 1$. -/
@[simp] theorem rogersRamanujanH_zero : rogersRamanujanH (0 : R) = 1 := by
  rw [rogersRamanujanH_def, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow (mul_ne_zero hn (Nat.succ_ne_zero n)), zero_mul]

end RogersRamanujanSeriesDefs

section FormalPowerSeriesRogersRamanujan

open scoped PowerSeries.WithPiTopology

private lemma continuous_powerSeries_map_intCast (R : Type*) [CommRing R] [TopologicalSpace R] :
    Continuous (PowerSeries.map (Int.castRingHom R)) :=
  continuous_iff_continuousAt.mpr fun P ↦
    (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto R _ _ _).mpr fun d ↦ by
      have hcomp :
          (fun Q : PowerSeries ℤ ↦ PowerSeries.coeff d (PowerSeries.map (Int.castRingHom R) Q)) =
            (Int.castRingHom R) ∘ (PowerSeries.coeff (R := ℤ) d) :=
        funext fun Q ↦ PowerSeries.coeff_map (Int.castRingHom R) d Q
      rw [hcomp]
      exact (continuous_of_discreteTopology.comp
        (PowerSeries.WithPiTopology.continuous_coeff ℤ d)).continuousAt

private lemma isUnit_qPochhammerInf_powerSeriesX_pow (R : Type*) [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] {k : ℕ} (hk : k ≠ 0) :
    IsUnit (qPochhammerInf ((PowerSeries.X : PowerSeries R) ^ k) (PowerSeries.X ^ 5)) := by
  simpa only [PowerSeries.map_X] using
    isUnit_qPochhammerInf_pow_five_of_continuous_ringHom
      (PowerSeries.map (Int.castRingHom R)) (continuous_powerSeries_map_intCast R) hk

/-- Theorem `thm:RR_Identities` (`main.tex:446–452`): over `PowerSeries R` for any discrete
commutative ring `R` equipped with `PowerSeries.WithPiTopology`,
$G(X) = ((X; X^5)_\infty (X^4; X^5)_\infty)^{-1}$ and
$H(X) = ((X^2; X^5)_\infty (X^3; X^5)_\infty)^{-1}$. -/
theorem rogers_ramanujan_identities_powerSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] :
    rogersRamanujanG (PowerSeries.X : PowerSeries R) =
        Ring.inverse (qPochhammerInf (PowerSeries.X : PowerSeries R) (PowerSeries.X ^ 5) *
          qPochhammerInf (PowerSeries.X ^ 4) (PowerSeries.X ^ 5)) ∧
      rogersRamanujanH (PowerSeries.X : PowerSeries R) =
        Ring.inverse (qPochhammerInf (PowerSeries.X ^ 2 : PowerSeries R) (PowerSeries.X ^ 5) *
          qPochhammerInf (PowerSeries.X ^ 3) (PowerSeries.X ^ 5)) := by
  let φ : PowerSeries ℤ →+* PowerSeries R := PowerSeries.map (Int.castRingHom R)
  have hφ : Continuous φ := continuous_powerSeries_map_intCast R
  have h1 := (first_rogers_ramanujan_hasSum_of_continuous_ringHom φ hφ).tsum_eq
  have h2 := (second_rogers_ramanujan_hasSum_of_continuous_ringHom φ hφ).tsum_eq
  have hu1 : IsUnit (qPochhammerInf (PowerSeries.X : PowerSeries R) (PowerSeries.X ^ 5)) := by
    simpa only [pow_one] using isUnit_qPochhammerInf_powerSeriesX_pow R one_ne_zero
  have hu2 := isUnit_qPochhammerInf_powerSeriesX_pow R (by norm_num : (2 : ℕ) ≠ 0)
  simp only [φ, PowerSeries.map_X] at h1 h2
  constructor
  · rw [rogersRamanujanG_def, h1, Ring.inverse_mul (Or.inl hu1), mul_comm]
  · rw [rogersRamanujanH_def, h2, Ring.inverse_mul (Or.inl hu2), mul_comm]

/-- Cleared-denominator formal power series form of Theorem `thm:RR_Identities`
(`main.tex:446–452`): over `PowerSeries R` for any discrete commutative ring `R`,
$G(X) \cdot ((X; X^5)_\infty (X^4; X^5)_\infty) = 1$ and
$H(X) \cdot ((X^2; X^5)_\infty (X^3; X^5)_\infty) = 1$. -/
theorem rogers_ramanujan_identities_powerSeries_mul {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] :
    rogersRamanujanG (PowerSeries.X : PowerSeries R) *
        (qPochhammerInf (PowerSeries.X : PowerSeries R) (PowerSeries.X ^ 5) *
          qPochhammerInf (PowerSeries.X ^ 4) (PowerSeries.X ^ 5)) = 1 ∧
      rogersRamanujanH (PowerSeries.X : PowerSeries R) *
        (qPochhammerInf (PowerSeries.X ^ 2 : PowerSeries R) (PowerSeries.X ^ 5) *
          qPochhammerInf (PowerSeries.X ^ 3) (PowerSeries.X ^ 5)) = 1 := by
  have hu1 : IsUnit (qPochhammerInf (PowerSeries.X : PowerSeries R) (PowerSeries.X ^ 5)) := by
    simpa only [pow_one] using isUnit_qPochhammerInf_powerSeriesX_pow R one_ne_zero
  have hu2 := isUnit_qPochhammerInf_powerSeriesX_pow R (by norm_num : (2 : ℕ) ≠ 0)
  have hu3 := isUnit_qPochhammerInf_powerSeriesX_pow R (by norm_num : (3 : ℕ) ≠ 0)
  have hu4 := isUnit_qPochhammerInf_powerSeriesX_pow R (by norm_num : (4 : ℕ) ≠ 0)
  obtain ⟨hG, hH⟩ := rogers_ramanujan_identities_powerSeries (R := R)
  exact ⟨by rw [hG, Ring.inverse_mul_cancel _ (hu1.mul hu4)],
    by rw [hH, Ring.inverse_mul_cancel _ (hu2.mul hu3)]⟩

end FormalPowerSeriesRogersRamanujan

end Papers.arxiv_2607_01544
