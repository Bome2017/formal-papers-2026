module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Papers.arxiv_2610_20135.Defs
public import Papers.arxiv_2610_20135.GeneratingFunctions
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.RingTheory.PowerSeries.Radius

/-!
# Ring-Homomorphism Commutation and Open-Disc Evaluation for Mock Theta Series

Commutation of `PowerSeries.map` with the formal power series `mockThetaF`, `mockThetaOmega`,
`mockThetaNu`, `mockThetaPsi`, and `rescale (-1)`, together with analyticity on the open disc
$\lVert z \rVert < 1 / 32$, identity-principle uniqueness `eq_of_onOpenDisc_evalAt_eq`, and
closed-form `evalAt` evaluations into `TauCeti.qPochhammer` and `TauCeti.qPochhammerInf`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `map_mockThetaF`, `map_mockThetaOmega`, `map_mockThetaNu`, `map_mockThetaPsi`: ring-homomorphism
  commutation for third-order mock theta series.
* `eq_of_onOpenDisc_evalAt_eq`: uniqueness of formal power series agreeing pointwise on the open
  disc $\lVert z \rVert < 1 / 32$.
* `onOpenDisc_mockThetaF`, `evalAt_mockThetaF`, `onOpenDisc_mockThetaOmega`,
  `evalAt_mockThetaOmega`, `onOpenDisc_mockThetaNu`, `evalAt_mockThetaNu`,
  `onOpenDisc_mockThetaPsi`, `evalAt_mockThetaPsi`: open-disc convergence and evaluations.
* `onOpenDisc_pentagonalSeries`, `evalAt_pentagonalSeries`, `onOpenDisc_expand`, `evalAt_expand`,
  `onOpenDisc_rescale_neg_one`, `evalAt_rescale_neg_one`: open-disc operations for Euler products.

## Source correspondence

Supporting analytic bridges for Section 2 (`\label{thm:watson}`, `\eqref{W1}`, `\eqref{W2}`,
`\eqref{thm:fine}`) of `UnimodalcongruenceBL.tex`
(`arXiv:2610.20135`).

-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### `PowerSeries.map` Commutation for Mock Theta Series -/

private lemma isUnit_qPochhammer_X_of_constantCoeff_zero {R : Type*} [CommRing R]
    {a q : R⟦X⟧} (ha : constantCoeff a = 0) (n : ℕ) :
    IsUnit (qPochhammer a q n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ_right]
    refine ih.mul (PowerSeries.isUnit_iff_constantCoeff.mpr ?_)
    simp [ha]

private lemma map_qPochhammer_ps {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a q : R⟦X⟧) (n : ℕ) :
    PowerSeries.map φ (qPochhammer a q n) =
      qPochhammer (PowerSeries.map φ a) (PowerSeries.map φ q) n := by
  simp only [qPochhammer_def, map_prod, map_sub, map_one, map_mul, map_pow]

private lemma coeff_tsum_of_lt_vanish {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : ℕ → R⟦X⟧} (hvan : ∀ n k : ℕ, k < n → coeff k (f n) = 0) (k : ℕ) :
    coeff k (∑' n : ℕ, f n) = ∑ n ∈ Finset.range (k + 1), coeff k (f n) := by
  have hsum : HasSum f (mk fun m ↦ ∑ n ∈ Finset.range (m + 1), coeff m (f n)) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro m
    rw [coeff_mk]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    simp only [Finset.mem_range, not_lt] at hn
    exact hvan n m hn
  rw [hsum.tsum_eq, coeff_mk]

private lemma map_tsum_of_lt_vanish {R S : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [CommRing S] [TopologicalSpace S] [T2Space S] (φ : R →+* S) {f : ℕ → R⟦X⟧}
    (hvan : ∀ n k : ℕ, k < n → coeff k (f n) = 0) :
    PowerSeries.map φ (∑' n : ℕ, f n) = ∑' n : ℕ, PowerSeries.map φ (f n) := by
  have hvanS : ∀ n k : ℕ, k < n → coeff k (PowerSeries.map φ (f n)) = 0 := fun n k hk ↦ by
    rw [coeff_map, hvan n k hk, map_zero]
  ext k
  rw [coeff_map, coeff_tsum_of_lt_vanish hvan, coeff_tsum_of_lt_vanish hvanS, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ coeff_map _ _ _

private lemma n_le_sq (n : ℕ) : n ≤ n ^ 2 := by
  cases n with
  | zero => simp
  | succ m => nlinarith

private lemma mockThetaF_eq (R : Type*) [CommRing R] [TopologicalSpace R] :
    mockThetaF R =
      ∑' n : ℕ, (X : R⟦X⟧) ^ (n ^ 2) * Ring.inverse (qPochhammer (-X : R⟦X⟧) X n ^ 2) := rfl

private lemma mockThetaOmega_eq (R : Type*) [CommRing R] [TopologicalSpace R] :
    mockThetaOmega R =
      ∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
        Ring.inverse (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) ^ 2) := rfl

private lemma mockThetaNu_eq (R : Type*) [CommRing R] [TopologicalSpace R] :
    mockThetaNu R =
      ∑' n : ℕ, qPochhammer (X : R⟦X⟧) (X ^ 2) n * (-X : R⟦X⟧) ^ n := rfl

private lemma mockThetaPsi_eq (R : Type*) [CommRing R] [TopologicalSpace R] :
    mockThetaPsi R =
      ∑' n : ℕ, if n = 0 then 0 else (X : R⟦X⟧) ^ (n ^ 2) *
        Ring.inverse (qPochhammer (X : R⟦X⟧) (X ^ 2) n) := rfl

/-- Coefficientwise ring-homomorphism commutation for `mockThetaF`. -/
theorem map_mockThetaF {R S : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [CommRing S] [TopologicalSpace S] [T2Space S] (φ : R →+* S) :
    PowerSeries.map φ (mockThetaF R) = mockThetaF S := by
  rw [mockThetaF_eq, mockThetaF_eq]
  rw [map_tsum_of_lt_vanish φ fun n k hk ↦ by
    have hlt : k < n ^ 2 := lt_of_lt_of_le hk (n_le_sq n)
    rw [coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hlt) h).elim]]
  refine tsum_congr fun n ↦ ?_
  have hu : IsUnit (qPochhammer (-X : R⟦X⟧) X n ^ 2) :=
    (isUnit_qPochhammer_X_of_constantCoeff_zero (by simp) n).pow 2
  rw [map_mul, map_pow, map_X, map_ringInverse_of_isUnit φ hu, map_pow,
    map_qPochhammer_ps, map_neg, map_X]

/-- Coefficientwise ring-homomorphism commutation for `mockThetaOmega`. -/
theorem map_mockThetaOmega {R S : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [CommRing S] [TopologicalSpace S] [T2Space S] (φ : R →+* S) :
    PowerSeries.map φ (mockThetaOmega R) = mockThetaOmega S := by
  rw [mockThetaOmega_eq, mockThetaOmega_eq]
  rw [map_tsum_of_lt_vanish φ fun n k hk ↦ by
    have hlt : k < 2 * n * (n + 1) := by nlinarith
    rw [coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hlt) h).elim]]
  refine tsum_congr fun n ↦ ?_
  have hu : IsUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) ^ 2) :=
    (isUnit_qPochhammer_X_of_constantCoeff_zero (by simp) (n + 1)).pow 2
  rw [map_mul, map_pow, map_X, map_ringInverse_of_isUnit φ hu, map_pow,
    map_qPochhammer_ps, map_X, map_pow, map_X]

private lemma qPochhammer_mul_neg_X_pow {R : Type*} [CommRing R] (n : ℕ) :
    qPochhammer (X : R⟦X⟧) (X ^ 2) n * (-X : R⟦X⟧) ^ n =
      ((-1 : R) ^ n) • (X ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n) := by
  have hneg : (-X : R⟦X⟧) ^ n = ((-1 : R) ^ n) • X ^ n := by
    rw [← neg_one_smul R X, smul_pow]
  rw [hneg, mul_smul_comm, mul_comm (qPochhammer _ _ _)]

/-- Coefficientwise ring-homomorphism commutation for `mockThetaNu`. -/
theorem map_mockThetaNu {R S : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [CommRing S] [TopologicalSpace S] [T2Space S] (φ : R →+* S) :
    PowerSeries.map φ (mockThetaNu R) = mockThetaNu S := by
  rw [mockThetaNu_eq, mockThetaNu_eq]
  rw [map_tsum_of_lt_vanish φ fun n k hk ↦ by
    rw [qPochhammer_mul_neg_X_pow, coeff_smul, coeff_X_pow_mul',
      ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hk) h).elim, smul_zero]]
  refine tsum_congr fun n ↦ ?_
  rw [map_mul, map_qPochhammer_ps, map_X, map_pow, map_X, map_pow, map_neg, map_X]

/-- Coefficientwise ring-homomorphism commutation for `mockThetaPsi`. -/
theorem map_mockThetaPsi {R S : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [CommRing S] [TopologicalSpace S] [T2Space S] (φ : R →+* S) :
    PowerSeries.map φ (mockThetaPsi R) = mockThetaPsi S := by
  rw [mockThetaPsi_eq, mockThetaPsi_eq]
  rw [map_tsum_of_lt_vanish φ fun n k hk ↦ by
    split_ifs with hn
    · simp
    · have hlt : k < n ^ 2 := lt_of_lt_of_le hk (n_le_sq n)
      rw [coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hlt) h).elim]]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · simp
  · have hu : IsUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) n) :=
      isUnit_qPochhammer_X_of_constantCoeff_zero (by simp) n
    rw [map_mul, map_pow, map_X, map_ringInverse_of_isUnit φ hu,
      map_qPochhammer_ps, map_X, map_pow, map_X]

/-- Coefficientwise ring-homomorphism commutation for `rescale (-1)`. -/
theorem map_rescale_neg_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (rescale (-1) f) = rescale (-1) (PowerSeries.map φ f) := by
  ext n
  rw [coeff_map, coeff_rescale, coeff_rescale, coeff_map, map_mul, map_pow, map_neg, map_one]

/-! ### Open-Disc Analyticity and Evaluation Bridges on $\lVert z \rVert < 1 / 32$ -/

private lemma hasFPowerSeriesOnBall_of_onOpenDisc {f : ℂ⟦X⟧} (hf : f.OnOpenDisc (1 / 32)) :
    HasFPowerSeriesOnBall f.evalAt
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f) 0 ‖(1 / 64 : ℝ)‖ₑ := by
  have hrest : f.IsRestricted (1 / 64 : ℝ) := hf.isRestricted (by norm_num)
  have hrad : ‖(1 / 64 : ℝ)‖ₑ ≤ (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f).radius := by
    rw [← radius_eq_radius_ofScalars ℂ f]
    exact le_radius_of_isRestricted hrest
  have hpos : (0 : ENNReal) < ‖(1 / 64 : ℝ)‖ₑ := by simp
  have h := ((FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f).hasFPowerSeriesOnBall
    (lt_of_lt_of_le hpos hrad)).mono hpos hrad
  have hfun : (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f).sum = f.evalAt := by
    ext z; exact (evalAt_eq_ofScalarsSum f z).symm
  rwa [hfun] at h

/-- Identity principle on the open disc $\lVert z \rVert < 1 / 32$: two formal power series
convergent on the disc with equal values at every point of the disc are equal. -/
theorem eq_of_onOpenDisc_evalAt_eq {f g : ℂ⟦X⟧} (hf : f.OnOpenDisc (1 / 32))
    (hg : g.OnOpenDisc (1 / 32)) (heval : ∀ z : ℂ, ‖z‖ < 1 / 32 → f.evalAt z = g.evalAt z) :
    f = g := by
  have hpos : (0 : ℝ) < 1 / 64 := by norm_num
  have hball_f := hasFPowerSeriesOnBall_of_onOpenDisc hf
  have hball_g := hasFPowerSeriesOnBall_of_onOpenDisc hg
  have hev : ∀ᶠ z in nhds (0 : ℂ), f.evalAt z = g.evalAt z :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hpos)
      fun z hz ↦ heval z (lt_trans (by simpa [Metric.mem_ball] using hz) (by norm_num))
  have hseries := hball_f.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    hball_g.hasFPowerSeriesAt hev
  ext n
  have hn := congrFun (congrArg (fun p ↦ p n) hseries) (fun _ ↦ (1 : ℂ))
  simpa using hn

private lemma nat_add_one_le_two_pow (k : ℕ) : (k + 1 : ℝ) ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    push_cast at ih ⊢
    rw [pow_succ']
    linarith

private lemma onOpenDisc_of_coeff_bound {f : ℂ⟦X⟧} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k : ℕ, ‖coeff k f‖ ≤ C * 16 ^ k) :
    f.OnOpenDisc (1 / 32) := by
  let r₀ : NNReal := ⟨1 / 32, by norm_num⟩
  have hrad : (r₀ : ENNReal) ≤ f.radius := by
    refine le_radius_of_bound C fun k ↦ ?_
    have hpow : ((1 / 2 : ℝ) ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc ‖coeff k f‖ * (r₀ : ℝ) ^ k ≤ (C * 16 ^ k) * (1 / 32 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (h k) (by positivity)
      _ = C * (1 / 2 : ℝ) ^ k := by rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hpow hC
      _ = C := mul_one C
  rw [onOpenDisc_iff]
  intro r hr0 hr32
  refine isRestricted_of_lt_radius (lt_of_lt_of_le ?_ hrad)
  have hnn : ‖r‖₊ < r₀ := by
    rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_of_nonneg hr0.le]
    exact hr32
  simpa [eNorm_eq_nnNorm] using ENNReal.coe_lt_coe.mpr hnn

private lemma onOpenDisc_of_tsum_bound {f : ℕ → ℂ⟦X⟧}
    (hvan : ∀ n k : ℕ, k < n → coeff k (f n) = 0)
    (hbdd : ∀ n k : ℕ, ‖coeff k (f n)‖ ≤ 8 ^ k) :
    (∑' n : ℕ, f n).OnOpenDisc (1 / 32) := by
  refine onOpenDisc_of_coeff_bound (C := 1) zero_le_one fun k ↦ ?_
  rw [coeff_tsum_of_lt_vanish hvan, one_mul]
  calc ‖∑ n ∈ Finset.range (k + 1), coeff k (f n)‖
      ≤ ∑ n ∈ Finset.range (k + 1), ‖coeff k (f n)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.range (k + 1), (8 : ℝ) ^ k :=
        Finset.sum_le_sum fun n _ ↦ hbdd n k
    _ = (k + 1 : ℝ) * 8 ^ k := by simp
    _ ≤ 2 ^ k * 8 ^ k := mul_le_mul_of_nonneg_right (nat_add_one_le_two_pow k) (by positivity)
    _ = 16 ^ k := by rw [← mul_pow]; norm_num

private lemma evalAt_tsum_of_bound {f : ℕ → ℂ⟦X⟧}
    (hvan : ∀ n k : ℕ, k < n → coeff k (f n) = 0)
    (hbdd : ∀ n k : ℕ, ‖coeff k (f n)‖ ≤ 8 ^ k)
    {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    (∑' n : ℕ, f n).evalAt z = ∑' n : ℕ, (f n).evalAt z := by
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have h16z : 16 * ‖z‖ < 1 := by linarith
  have hmaj_swap : Summable fun p : ℕ × ℕ ↦
      if p.2 ≤ p.1 then (8 : ℝ) ^ p.1 * ‖z‖ ^ p.1 else 0 := by
    have hrow : ∀ k : ℕ, Summable fun n : ℕ ↦
        if n ≤ k then (8 : ℝ) ^ k * ‖z‖ ^ k else 0 := fun k ↦
      summable_of_ne_finset_zero fun n hn ↦
        ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_range.not.mp hn) (Nat.lt_succ_of_le h)).elim
    have hsum_row : Summable fun k : ℕ ↦
        ∑' n : ℕ, (if n ≤ k then (8 : ℝ) ^ k * ‖z‖ ^ k else 0) := by
      refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun n ↦ by split_ifs <;> positivity)
        (fun k ↦ ?_) (summable_geometric_of_lt_one (by positivity) h16z)
      rw [tsum_eq_sum fun n hn ↦
        ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_range.not.mp hn) (Nat.lt_succ_of_le h)).elim]
      have hfin : ∑ n ∈ Finset.range (k + 1), (if n ≤ k then (8 : ℝ) ^ k * ‖z‖ ^ k else 0) =
          (k + 1 : ℝ) * 8 ^ k * ‖z‖ ^ k := by
        rw [Finset.sum_congr rfl fun n hn ↦
          ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_of_lt_succ (Finset.mem_range.mp hn))).elim]
        simp [mul_assoc]
      rw [hfin]
      calc (k + 1 : ℝ) * 8 ^ k * ‖z‖ ^ k
          ≤ (2 : ℝ) ^ k * 8 ^ k * ‖z‖ ^ k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (nat_add_one_le_two_pow k) (by positivity))
              (by positivity)
        _ = (16 * ‖z‖) ^ k := by
          rw [show (16 : ℝ) = 2 * 8 by norm_num, mul_pow, mul_pow]
    exact (summable_prod_of_nonneg fun p ↦ by split_ifs <;> positivity).mpr ⟨hrow, hsum_row⟩
  have hmaj : Summable fun p : ℕ × ℕ ↦
      if p.1 ≤ p.2 then (8 : ℝ) ^ p.2 * ‖z‖ ^ p.2 else 0 :=
    hmaj_swap.prod_symm
  have hG : Summable fun p : ℕ × ℕ ↦ coeff p.2 (f p.1) * z ^ p.2 := by
    refine Summable.of_norm_bounded hmaj fun ⟨n, k⟩ ↦ ?_
    by_cases hnk : n ≤ k
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hnk).elim, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hbdd n k) (pow_nonneg hz_nn k)
    · rw [ite_eq_right_iff.mpr fun h ↦ (hnk h).elim, hvan n k (not_le.mp hnk),
        zero_mul, norm_zero]
  rw [evalAt_def]
  simp only [smul_eq_mul]
  have h1 : (∑' k : ℕ, coeff k (∑' n : ℕ, f n) * z ^ k) =
      ∑' k : ℕ, ∑' n : ℕ, coeff k (f n) * z ^ k := by
    refine tsum_congr fun k ↦ ?_
    rw [coeff_tsum_of_lt_vanish hvan, Finset.sum_mul,
      tsum_eq_sum fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn
        rw [hvan n k hn, zero_mul]]
  rw [h1, hG.tsum_comm]
  exact tsum_congr fun n ↦ by rw [evalAt_def]; simp only [smul_eq_mul]

private lemma norm_coeff_qPochhammer_le (c : ℂ) (hc : ‖c‖ ≤ 1) {d : ℕ} (hd : 1 ≤ d)
    (n j : ℕ) :
    ‖coeff j (qPochhammer (c • X : ℂ⟦X⟧) (X ^ d) n)‖ ≤ (2 : ℝ) ^ (min n j) := by
  induction n generalizing j with
  | zero =>
    rw [qPochhammer_zero, Nat.zero_min, pow_zero]
    cases j <;> simp
  | succ n ih =>
    rw [qPochhammer_succ_right, mul_sub, mul_one, ← pow_mul, smul_mul_assoc, mul_smul_comm,
      ← pow_succ', mul_comm (qPochhammer _ _ _), map_sub, coeff_smul, coeff_X_pow_mul']
    split_ifs with hle
    · have hnj : n + 1 ≤ j := by nlinarith
      have hmin : min (n + 1) j = n + 1 := Nat.min_eq_left hnj
      have h1 : ‖coeff j (qPochhammer (c • X : ℂ⟦X⟧) (X ^ d) n)‖ ≤ (2 : ℝ) ^ n :=
        (ih j).trans (pow_le_pow_right₀ (by norm_num) (Nat.min_le_left n j))
      have h2 : ‖c • coeff (j - (d * n + 1)) (qPochhammer (c • X : ℂ⟦X⟧) (X ^ d) n)‖ ≤
          (2 : ℝ) ^ n := by
        rw [norm_smul]
        calc ‖c‖ * ‖coeff (j - (d * n + 1)) (qPochhammer (c • X : ℂ⟦X⟧) (X ^ d) n)‖
            ≤ 1 * (2 : ℝ) ^ (min n (j - (d * n + 1))) :=
              mul_le_mul hc (ih _) (norm_nonneg _) zero_le_one
          _ ≤ (2 : ℝ) ^ n := by
              rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) (Nat.min_le_left _ _)
      rw [hmin, pow_succ']
      calc ‖coeff j (qPochhammer (c • X : ℂ⟦X⟧) (X ^ d) n) -
              c • coeff (j - (d * n + 1)) (qPochhammer (c • X : ℂ⟦X⟧) (X ^ d) n)‖
          ≤ ‖coeff j (qPochhammer (c • X : ℂ⟦X⟧) (X ^ d) n)‖ +
              ‖c • coeff (j - (d * n + 1)) (qPochhammer (c • X : ℂ⟦X⟧) (X ^ d) n)‖ :=
            norm_sub_le _ _
        _ ≤ (2 : ℝ) ^ n + (2 : ℝ) ^ n := add_le_add h1 h2
        _ = 2 * (2 : ℝ) ^ n := by ring
    · rw [smul_zero, sub_zero]
      exact (ih j).trans (pow_le_pow_right₀ (by norm_num)
        (le_min ((Nat.min_le_left n j).trans (Nat.le_succ n)) (Nat.min_le_right n j)))

private lemma sum_two_pow_sub_le (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ (m - j)) ≤ (2 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ r ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ]
    rw [pow_succ' (2 : ℝ) (r + 1)]
    linarith

private lemma norm_coeff_ringInverse_le {P : ℂ⟦X⟧} (h0 : constantCoeff P = 1)
    (hP : ∀ j : ℕ, ‖coeff j P‖ ≤ (2 : ℝ) ^ j) (k : ℕ) :
    ‖coeff k (Ring.inverse P)‖ ≤ (4 : ℝ) ^ k := by
  have hu : IsUnit P := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [h0])
  have hmul : P * Ring.inverse P = 1 := Ring.mul_inverse_cancel P hu
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      have hc : coeff 0 (P * Ring.inverse P) = 1 := by rw [hmul]; simp
      rw [coeff_zero_eq_constantCoeff, map_mul, h0, one_mul,
        ← coeff_zero_eq_constantCoeff] at hc
      simp [hc]
    | succ m =>
      have hc : coeff (m + 1) (P * Ring.inverse P) = 0 := by rw [hmul]; simp
      have hp0 : coeff 0 P = 1 := by rwa [coeff_zero_eq_constantCoeff]
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ', Nat.sub_zero, hp0, one_mul, add_comm] at hc
      dsimp only at hc
      simp only [Nat.succ_sub_succ_eq_sub] at hc
      have hcoeff : coeff (m + 1) (Ring.inverse P) =
          -∑ j ∈ Finset.range (m + 1), coeff (j + 1) P * coeff (m - j) (Ring.inverse P) :=
        eq_neg_of_add_eq_zero_left hc
      rw [hcoeff, norm_neg]
      calc ‖∑ j ∈ Finset.range (m + 1), coeff (j + 1) P * coeff (m - j) (Ring.inverse P)‖
          ≤ ∑ j ∈ Finset.range (m + 1), ‖coeff (j + 1) P * coeff (m - j) (Ring.inverse P)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (m - j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hlt : m - j < m + 1 := by
              have := Finset.mem_range.mp hj; omega
            rw [norm_mul]
            exact mul_le_mul (hP (j + 1)) (ih (m - j) hlt) (norm_nonneg _) (by positivity)
        _ = (∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ (m - j)) * (2 : ℝ) ^ (m + 1) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjle : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
            have hexp : (j + 1) + 2 * (m - j) = (m - j) + (m + 1) := by omega
            calc (2 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (m - j)
                = (2 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ 2) ^ (m - j) := by norm_num
              _ = (2 : ℝ) ^ ((j + 1) + 2 * (m - j)) := by rw [← pow_mul, ← pow_add]
              _ = (2 : ℝ) ^ ((m - j) + (m + 1)) := by rw [hexp]
              _ = (2 : ℝ) ^ (m - j) * (2 : ℝ) ^ (m + 1) := by rw [pow_add]
        _ ≤ (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (sum_two_pow_sub_le m) (by positivity)
        _ = (4 : ℝ) ^ (m + 1) := by rw [← mul_pow]; norm_num

private lemma norm_coeff_ringInverse_sq_le {P : ℂ⟦X⟧} (h0 : constantCoeff P = 1)
    (hP : ∀ j : ℕ, ‖coeff j P‖ ≤ (2 : ℝ) ^ j) (k : ℕ) :
    ‖coeff k (Ring.inverse (P ^ 2))‖ ≤ (8 : ℝ) ^ k := by
  have hinv_sq : Ring.inverse (P ^ 2) = Ring.inverse P * Ring.inverse P := by
    rw [sq]
    exact (Ring.mul_inverse_rev P P).trans (mul_comm _ _)
  rw [hinv_sq, coeff_mul]
  calc ‖∑ p ∈ Finset.antidiagonal k, coeff p.1 (Ring.inverse P) * coeff p.2 (Ring.inverse P)‖
      ≤ ∑ p ∈ Finset.antidiagonal k, ‖coeff p.1 (Ring.inverse P) * coeff p.2 (Ring.inverse P)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _p ∈ Finset.antidiagonal k, (4 : ℝ) ^ k := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rw [norm_mul]
        calc ‖coeff p.1 (Ring.inverse P)‖ * ‖coeff p.2 (Ring.inverse P)‖
            ≤ (4 : ℝ) ^ p.1 * (4 : ℝ) ^ p.2 :=
              mul_le_mul (norm_coeff_ringInverse_le h0 hP p.1)
                (norm_coeff_ringInverse_le h0 hP p.2) (norm_nonneg _) (by positivity)
          _ = (4 : ℝ) ^ (p.1 + p.2) := (pow_add _ _ _).symm
          _ = (4 : ℝ) ^ k := by rw [Finset.mem_antidiagonal.mp hp]
    _ = (k + 1 : ℝ) * 4 ^ k := by simp
    _ ≤ 2 ^ k * 4 ^ k := mul_le_mul_of_nonneg_right (nat_add_one_le_two_pow k) (by positivity)
    _ = (8 : ℝ) ^ k := by rw [← mul_pow]; norm_num

private lemma onOpenDisc_qPochhammer_ps {a q : ℂ⟦X⟧} (ha : a.OnOpenDisc (1 / 32))
    (hq : q.OnOpenDisc (1 / 32)) (n : ℕ) :
    (qPochhammer a q n).OnOpenDisc (1 / 32) := by
  induction n with
  | zero => simp [onOpenDisc_one]
  | succ n ih =>
    rw [qPochhammer_succ_right]
    exact ih.mul (onOpenDisc_one.sub (ha.mul (hq.pow n)))

/-- Evaluation of a power of a formal power series on the open disc $\lVert z \rVert < 1 / 32$. -/
theorem evalAt_pow_onOpenDisc {f : ℂ⟦X⟧} (hf : f.OnOpenDisc (1 / 32)) (n : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    (f ^ n).evalAt z = (f.evalAt z) ^ n := by
  induction n with
  | zero => simp [evalAt_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, (hf.pow n).evalAt_mul hf hz, ih]

private lemma evalAt_qPochhammer_ps {a q : ℂ⟦X⟧} (ha : a.OnOpenDisc (1 / 32))
    (hq : q.OnOpenDisc (1 / 32)) (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    (qPochhammer a q n).evalAt z = TauCeti.qPochhammer (a.evalAt z) (q.evalAt z) n := by
  induction n with
  | zero => simp [evalAt_one]
  | succ n ih =>
    rw [qPochhammer_succ_right, TauCeti.qPochhammer_succ,
      (onOpenDisc_qPochhammer_ps ha hq n).evalAt_mul
        (onOpenDisc_one.sub (ha.mul (hq.pow n))) hz, ih]
    congr 1
    rw [sub_eq_add_neg, onOpenDisc_one.evalAt_add (ha.mul (hq.pow n)).neg hz, evalAt_one,
      evalAt_neg, ha.evalAt_mul (hq.pow n) hz, evalAt_pow_onOpenDisc hq n hz, sub_eq_add_neg]

/-- Evaluation of `Ring.inverse P` on the open disc $\lVert z \rVert < 1 / 32$. -/
theorem evalAt_ringInverse_of_isUnit {P : ℂ⟦X⟧} (hu : IsUnit P)
    (hP : P.OnOpenDisc (1 / 32)) (hinv : (Ring.inverse P).OnOpenDisc (1 / 32))
    {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    (Ring.inverse P).evalAt z = (P.evalAt z)⁻¹ := by
  have hmul : P.evalAt z * (Ring.inverse P).evalAt z = 1 := by
    rw [← hP.evalAt_mul hinv hz, Ring.mul_inverse_cancel P hu, evalAt_one]
  exact eq_inv_of_mul_eq_one_right hmul

private lemma constantCoeff_qPochhammer_X_of_zero {a q : ℂ⟦X⟧} (ha : constantCoeff a = 0)
    (n : ℕ) :
    constantCoeff (qPochhammer a q n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ_right, map_mul, ih, one_mul, map_sub, map_one, map_mul, ha, zero_mul,
      sub_zero]

private lemma norm_coeff_qPochhammer_negX_le (n j : ℕ) :
    ‖coeff j (qPochhammer (-X : ℂ⟦X⟧) X n)‖ ≤ (2 : ℝ) ^ j := by
  rw [show qPochhammer (-X : ℂ⟦X⟧) X n = qPochhammer ((-1 : ℂ) • X) (X ^ 1) n by simp]
  exact (norm_coeff_qPochhammer_le (-1 : ℂ) (by norm_num) le_rfl n j).trans
    (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (Nat.min_le_right n j))

private lemma norm_coeff_qPochhammer_X_sq_le (n j : ℕ) :
    ‖coeff j (qPochhammer (X : ℂ⟦X⟧) (X ^ 2) n)‖ ≤ (2 : ℝ) ^ j := by
  rw [show qPochhammer (X : ℂ⟦X⟧) (X ^ 2) n = qPochhammer ((1 : ℂ) • X) (X ^ 2) n by simp]
  exact (norm_coeff_qPochhammer_le (1 : ℂ) (by norm_num) (by decide) n j).trans
    (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (Nat.min_le_right n j))

private lemma onOpenDisc_ringInverse_of_le {P : ℂ⟦X⟧} (h0 : constantCoeff P = 1)
    (hP : ∀ j : ℕ, ‖coeff j P‖ ≤ (2 : ℝ) ^ j) :
    (Ring.inverse P).OnOpenDisc (1 / 32) :=
  onOpenDisc_of_coeff_bound (C := 1) zero_le_one fun k ↦ by
    rw [one_mul]
    exact (norm_coeff_ringInverse_le h0 hP k).trans
      (pow_le_pow_left₀ (by positivity) (by norm_num) k)

private lemma onOpenDisc_ringInverse_sq_of_le {P : ℂ⟦X⟧} (h0 : constantCoeff P = 1)
    (hP : ∀ j : ℕ, ‖coeff j P‖ ≤ (2 : ℝ) ^ j) :
    (Ring.inverse (P ^ 2)).OnOpenDisc (1 / 32) :=
  onOpenDisc_of_coeff_bound (C := 1) zero_le_one fun k ↦ by
    rw [one_mul]
    exact (norm_coeff_ringInverse_sq_le h0 hP k).trans
      (pow_le_pow_left₀ (by positivity) (by norm_num) k)

private lemma vanish_mockThetaF_term (n k : ℕ) (hk : k < n) :
    coeff k ((X : ℂ⟦X⟧) ^ (n ^ 2) * Ring.inverse (qPochhammer (-X : ℂ⟦X⟧) X n ^ 2)) = 0 := by
  have hlt : k < n ^ 2 := lt_of_lt_of_le hk (n_le_sq n)
  rw [coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hlt) h).elim]

private lemma bound_mockThetaF_term (n k : ℕ) :
    ‖coeff k ((X : ℂ⟦X⟧) ^ (n ^ 2) * Ring.inverse (qPochhammer (-X : ℂ⟦X⟧) X n ^ 2))‖ ≤
      (8 : ℝ) ^ k := by
  rw [coeff_X_pow_mul']
  split_ifs with hle
  · exact (norm_coeff_ringInverse_sq_le (constantCoeff_qPochhammer_X_of_zero (by simp) n)
      (norm_coeff_qPochhammer_negX_le n) (k - n ^ 2)).trans
      (pow_le_pow_right₀ (a := (8 : ℝ)) (by norm_num) (Nat.sub_le k (n ^ 2)))
  · simp

/-- Convergence of `mockThetaF ℂ` on the open disc $\lVert z \rVert < 1 / 32$. -/
theorem onOpenDisc_mockThetaF : (mockThetaF ℂ).OnOpenDisc (1 / 32) :=
  onOpenDisc_of_tsum_bound vanish_mockThetaF_term bound_mockThetaF_term

/-- Analytic evaluation of `mockThetaF ℂ` on $\lVert z \rVert < 1 / 32$. -/
theorem evalAt_mockThetaF {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    (mockThetaF ℂ).evalAt z =
      ∑' n : ℕ, z ^ (n ^ 2) / TauCeti.qPochhammer (-z) z n ^ 2 := by
  rw [mockThetaF_eq, evalAt_tsum_of_bound vanish_mockThetaF_term bound_mockThetaF_term hz]
  refine tsum_congr fun n ↦ ?_
  have h0 := constantCoeff_qPochhammer_X_of_zero (a := (-X : ℂ⟦X⟧)) (q := X) (by simp) n
  have hsq_od := (onOpenDisc_qPochhammer_ps onOpenDisc_X.neg onOpenDisc_X n).pow 2
  have hinv_od := onOpenDisc_ringInverse_sq_of_le h0 (norm_coeff_qPochhammer_negX_le n)
  have hu : IsUnit (qPochhammer (-X : ℂ⟦X⟧) X n ^ 2) :=
    (isUnit_qPochhammer_X_of_constantCoeff_zero (by simp) n).pow 2
  rw [(onOpenDisc_X.pow (n ^ 2)).evalAt_mul hinv_od hz,
    evalAt_pow_onOpenDisc onOpenDisc_X (n ^ 2) hz, evalAt_X,
    evalAt_ringInverse_of_isUnit hu hsq_od hinv_od hz,
    evalAt_pow_onOpenDisc (onOpenDisc_qPochhammer_ps onOpenDisc_X.neg onOpenDisc_X n) 2 hz,
    evalAt_qPochhammer_ps onOpenDisc_X.neg onOpenDisc_X n hz,
    evalAt_neg, evalAt_X, div_eq_mul_inv]

private lemma vanish_mockThetaOmega_term (n k : ℕ) (hk : k < n) :
    coeff k ((X : ℂ⟦X⟧) ^ (2 * n * (n + 1)) *
      Ring.inverse (qPochhammer (X : ℂ⟦X⟧) (X ^ 2) (n + 1) ^ 2)) = 0 := by
  have hlt : k < 2 * n * (n + 1) := by nlinarith
  rw [coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hlt) h).elim]

private lemma bound_mockThetaOmega_term (n k : ℕ) :
    ‖coeff k ((X : ℂ⟦X⟧) ^ (2 * n * (n + 1)) *
      Ring.inverse (qPochhammer (X : ℂ⟦X⟧) (X ^ 2) (n + 1) ^ 2))‖ ≤ (8 : ℝ) ^ k := by
  rw [coeff_X_pow_mul']
  split_ifs with hle
  · exact (norm_coeff_ringInverse_sq_le
      (constantCoeff_qPochhammer_X_of_zero (by simp) (n + 1))
      (norm_coeff_qPochhammer_X_sq_le (n + 1)) (k - 2 * n * (n + 1))).trans
      (pow_le_pow_right₀ (a := (8 : ℝ)) (by norm_num) (Nat.sub_le k _))
  · simp

/-- Convergence of `mockThetaOmega ℂ` on the open disc $\lVert z \rVert < 1 / 32$. -/
theorem onOpenDisc_mockThetaOmega : (mockThetaOmega ℂ).OnOpenDisc (1 / 32) :=
  onOpenDisc_of_tsum_bound vanish_mockThetaOmega_term bound_mockThetaOmega_term

/-- Analytic evaluation of `mockThetaOmega ℂ` on $\lVert z \rVert < 1 / 32$. -/
theorem evalAt_mockThetaOmega {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    (mockThetaOmega ℂ).evalAt z =
      ∑' n : ℕ, z ^ (2 * n * (n + 1)) / TauCeti.qPochhammer z (z ^ 2) (n + 1) ^ 2 := by
  rw [mockThetaOmega_eq,
    evalAt_tsum_of_bound vanish_mockThetaOmega_term bound_mockThetaOmega_term hz]
  refine tsum_congr fun n ↦ ?_
  have h0 := constantCoeff_qPochhammer_X_of_zero (a := (X : ℂ⟦X⟧)) (q := X ^ 2) (by simp) (n + 1)
  have hq_od := onOpenDisc_qPochhammer_ps onOpenDisc_X (onOpenDisc_X.pow 2) (n + 1)
  have hinv_od := onOpenDisc_ringInverse_sq_of_le h0 (norm_coeff_qPochhammer_X_sq_le (n + 1))
  have hu : IsUnit (qPochhammer (X : ℂ⟦X⟧) (X ^ 2) (n + 1) ^ 2) :=
    (isUnit_qPochhammer_X_of_constantCoeff_zero (by simp) (n + 1)).pow 2
  rw [(onOpenDisc_X.pow (2 * n * (n + 1))).evalAt_mul hinv_od hz,
    evalAt_pow_onOpenDisc onOpenDisc_X (2 * n * (n + 1)) hz, evalAt_X,
    evalAt_ringInverse_of_isUnit hu (hq_od.pow 2) hinv_od hz,
    evalAt_pow_onOpenDisc hq_od 2 hz,
    evalAt_qPochhammer_ps onOpenDisc_X (onOpenDisc_X.pow 2) (n + 1) hz,
    evalAt_X, evalAt_pow_onOpenDisc onOpenDisc_X 2 hz, evalAt_X, div_eq_mul_inv]

private lemma vanish_mockThetaNu_term (n k : ℕ) (hk : k < n) :
    coeff k (qPochhammer (X : ℂ⟦X⟧) (X ^ 2) n * (-X : ℂ⟦X⟧) ^ n) = 0 := by
  rw [qPochhammer_mul_neg_X_pow, coeff_smul, coeff_X_pow_mul',
    ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hk) h).elim, smul_zero]

private lemma bound_mockThetaNu_term (n k : ℕ) :
    ‖coeff k (qPochhammer (X : ℂ⟦X⟧) (X ^ 2) n * (-X : ℂ⟦X⟧) ^ n)‖ ≤ (8 : ℝ) ^ k := by
  rw [qPochhammer_mul_neg_X_pow, coeff_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, coeff_X_pow_mul']
  split_ifs with hle
  · exact ((norm_coeff_qPochhammer_X_sq_le n (k - n)).trans
      (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (Nat.sub_le k n))).trans
      (pow_le_pow_left₀ (by positivity) (by norm_num) k)
  · simp

/-- Convergence of `mockThetaNu ℂ` on the open disc $\lVert z \rVert < 1 / 32$. -/
theorem onOpenDisc_mockThetaNu : (mockThetaNu ℂ).OnOpenDisc (1 / 32) :=
  onOpenDisc_of_tsum_bound vanish_mockThetaNu_term bound_mockThetaNu_term

/-- Analytic evaluation of `mockThetaNu ℂ` on $\lVert z \rVert < 1 / 32$. -/
theorem evalAt_mockThetaNu {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    (mockThetaNu ℂ).evalAt z = ∑' n : ℕ, TauCeti.qPochhammer z (z ^ 2) n * (-z) ^ n := by
  rw [mockThetaNu_eq, evalAt_tsum_of_bound vanish_mockThetaNu_term bound_mockThetaNu_term hz]
  refine tsum_congr fun n ↦ ?_
  have hq_od := onOpenDisc_qPochhammer_ps onOpenDisc_X (onOpenDisc_X.pow 2) n
  rw [hq_od.evalAt_mul (onOpenDisc_X.neg.pow n) hz,
    evalAt_qPochhammer_ps onOpenDisc_X (onOpenDisc_X.pow 2) n hz,
    evalAt_pow_onOpenDisc onOpenDisc_X.neg n hz,
    evalAt_neg, evalAt_X, evalAt_pow_onOpenDisc onOpenDisc_X 2 hz, evalAt_X]

private lemma vanish_mockThetaPsi_term (n k : ℕ) (hk : k < n) :
    coeff k (if n = 0 then (0 : ℂ⟦X⟧) else
      (X : ℂ⟦X⟧) ^ (n ^ 2) * Ring.inverse (qPochhammer (X : ℂ⟦X⟧) (X ^ 2) n)) = 0 := by
  split_ifs with hn
  · simp
  · have hlt : k < n ^ 2 := lt_of_lt_of_le hk (n_le_sq n)
    rw [coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hlt) h).elim]

private lemma bound_mockThetaPsi_term (n k : ℕ) :
    ‖coeff k (if n = 0 then (0 : ℂ⟦X⟧) else
      (X : ℂ⟦X⟧) ^ (n ^ 2) * Ring.inverse (qPochhammer (X : ℂ⟦X⟧) (X ^ 2) n))‖ ≤ (8 : ℝ) ^ k := by
  split_ifs with hn
  · simp
  · rw [coeff_X_pow_mul']
    split_ifs with hle
    · exact ((norm_coeff_ringInverse_le (constantCoeff_qPochhammer_X_of_zero (by simp) n)
        (norm_coeff_qPochhammer_X_sq_le n) (k - n ^ 2)).trans
        (pow_le_pow_right₀ (a := (4 : ℝ)) (by norm_num) (Nat.sub_le k (n ^ 2)))).trans
        (pow_le_pow_left₀ (by positivity) (by norm_num) k)
    · simp

/-- Convergence of `mockThetaPsi ℂ` on the open disc $\lVert z \rVert < 1 / 32$. -/
theorem onOpenDisc_mockThetaPsi : (mockThetaPsi ℂ).OnOpenDisc (1 / 32) :=
  onOpenDisc_of_tsum_bound vanish_mockThetaPsi_term bound_mockThetaPsi_term

/-- Analytic evaluation of `mockThetaPsi ℂ` on $\lVert z \rVert < 1 / 32$. -/
theorem evalAt_mockThetaPsi {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    (mockThetaPsi ℂ).evalAt z =
      ∑' n : ℕ, if n = 0 then 0 else z ^ (n ^ 2) / TauCeti.qPochhammer z (z ^ 2) n := by
  rw [mockThetaPsi_eq, evalAt_tsum_of_bound vanish_mockThetaPsi_term bound_mockThetaPsi_term hz]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · simp [evalAt_zero]
  · have h0 := constantCoeff_qPochhammer_X_of_zero (a := (X : ℂ⟦X⟧)) (q := X ^ 2) (by simp) n
    have hq_od := onOpenDisc_qPochhammer_ps onOpenDisc_X (onOpenDisc_X.pow 2) n
    have hinv_od := onOpenDisc_ringInverse_of_le h0 (norm_coeff_qPochhammer_X_sq_le n)
    have hu : IsUnit (qPochhammer (X : ℂ⟦X⟧) (X ^ 2) n) :=
      isUnit_qPochhammer_X_of_constantCoeff_zero (by simp) n
    rw [(onOpenDisc_X.pow (n ^ 2)).evalAt_mul hinv_od hz,
      evalAt_pow_onOpenDisc onOpenDisc_X (n ^ 2) hz, evalAt_X,
      evalAt_ringInverse_of_isUnit hu hq_od hinv_od hz,
      evalAt_qPochhammer_ps onOpenDisc_X (onOpenDisc_X.pow 2) n hz,
      evalAt_X, evalAt_pow_onOpenDisc onOpenDisc_X 2 hz, evalAt_X, div_eq_mul_inv]

/-- Convergence of `pentagonalSeries ℂ` on the open disc $\lVert z \rVert < 1 / 32$. -/
theorem onOpenDisc_pentagonalSeries : (pentagonalSeries ℂ).OnOpenDisc (1 / 32) := by
  refine onOpenDisc_of_coeff_bound (C := 1) zero_le_one fun k ↦ ?_
  by_cases hk : k ∈ Set.range pentagonal
  · obtain ⟨m, rfl⟩ := hk
    rw [coeff_pentagonalSeries_pentagonal]
    have h1 : ‖(m.negOnePow : ℂ)‖ ≤ 1 := by
      rcases Int.units_eq_one_or m.negOnePow with h | h <;> simp [h]
    rw [one_mul]
    exact h1.trans (one_le_pow₀ (by norm_num))
  · rw [coeff_pentagonalSeries_eq_zero (R := ℂ) hk, norm_zero]
    positivity

private lemma prod_one_sub_pow_succ_eq_qPochhammer (z : ℂ) (N : ℕ) :
    (∏ n ∈ Finset.range N, (1 - z ^ (n + 1))) = TauCeti.qPochhammer z z N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, TauCeti.qPochhammer_succ, ih, pow_succ']

/-- Evaluation of `pentagonalSeries ℂ` on $\lVert z \rVert < 1 / 32$ as `(z; z)_∞`. -/
theorem evalAt_pentagonalSeries {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    (pentagonalSeries ℂ).evalAt z = TauCeti.qPochhammerInf z z := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have heu : (pentagonalSeries ℂ).evalAt z = eulerFunction z := by
    rw [evalAt_def (R := ℂ), eulerFunction_def (R := ℂ)]
    simp only [smul_eq_mul]
  have hm : Multipliable fun n : ℕ ↦ 1 - z ^ (n + 1) := by
    have hsum : Summable fun n : ℕ ↦ ‖-z ^ (n + 1)‖ := by
      simp only [norm_neg, norm_pow]
      exact (summable_geometric_of_lt_one (norm_nonneg z) hz1).comp_injective
        (add_left_injective 1)
    exact (multipliable_one_add_of_summable hsum).congr fun n ↦ (sub_eq_add_neg 1 _).symm
  have ht1 : Filter.Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, (1 - z ^ (n + 1)))
      Filter.atTop (nhds (eulerFunction z)) := by
    rw [eulerFunction_eq_tprod hz1]
    exact hm.hasProd.tendsto_prod_nat
  have ht2 : Filter.Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, (1 - z ^ (n + 1)))
      Filter.atTop (nhds (TauCeti.qPochhammerInf z z)) :=
    (TauCeti.tendsto_qPochhammer hz1 z).congr fun N ↦
      (prod_one_sub_pow_succ_eq_qPochhammer z N).symm
  rw [heu]
  exact tendsto_nhds_unique ht1 ht2

private lemma isRestricted_of_coeff_mul_pow_bdd {f : ℂ⟦X⟧} {r s B : ℝ} (hr0 : 0 < r) (hrs : r < s)
    (hB : ∀ k : ℕ, ‖coeff k f‖ * s ^ k ≤ B) :
    f.IsRestricted r := by
  have hs_pos : 0 < s := lt_trans hr0 hrs
  let r₀ : NNReal := ⟨s, hs_pos.le⟩
  refine isRestricted_of_lt_radius ?_
  have hrad : (r₀ : ENNReal) ≤ f.radius :=
    le_radius_of_bound B fun k ↦ hB k
  have hnn : ‖r‖₊ < r₀ := by
    rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_of_nonneg hr0.le]
    exact hrs
  exact lt_of_lt_of_le (by simpa [eNorm_eq_nnNorm] using ENNReal.coe_lt_coe.mpr hnn) hrad

/-- Preservation of open-disc convergence on $\lVert z \rVert < 1 / 32$ under `expand m hm`. -/
theorem onOpenDisc_expand {f : ℂ⟦X⟧} (hf : f.OnOpenDisc (1 / 32)) {m : ℕ} (hm : m ≠ 0) :
    (expand m hm f).OnOpenDisc (1 / 32) := by
  rw [onOpenDisc_iff]
  intro r hr0 hr32
  set s : ℝ := (r + 1 / 32) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hs32 : s < 1 / 32 := by dsimp [s]; linarith
  have hs0 : 0 < s := lt_trans hr0 hrs
  have hsum : Summable fun k : ℕ ↦ ‖coeff k f‖ * s ^ k := by
    have ht : |s| < 1 / 32 := by rw [abs_of_pos hs0]; exact hs32
    simpa [abs_of_pos hs0] using hf.summable_norm_coeff_mul_pow ht
  obtain ⟨B, hB⟩ := hsum.tendsto_atTop_zero.bddAbove_range
  refine isRestricted_of_coeff_mul_pow_bdd (B := B) hr0 hrs fun n ↦ ?_
  by_cases hdiv : m ∣ n
  · obtain ⟨k, rfl⟩ := hdiv
    rw [coeff_expand_mul, pow_mul]
    have hsm : s ^ m ≤ s := by
      simpa using pow_le_pow_of_le_one hs0.le (by linarith) (Nat.one_le_iff_ne_zero.mpr hm)
    calc ‖coeff k f‖ * (s ^ m) ^ k
        ≤ ‖coeff k f‖ * s ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsm k) (norm_nonneg _)
      _ ≤ B := hB ⟨k, rfl⟩
  · rw [coeff_expand_of_not_dvd m hm f hdiv, norm_zero, zero_mul]
    exact le_trans (by positivity) (hB ⟨0, rfl⟩)

/-- Pointwise evaluation of `expand m hm f` at `z` as `f.evalAt (z ^ m)`. -/
theorem evalAt_expand {f : ℂ⟦X⟧} {m : ℕ} (hm : m ≠ 0) (z : ℂ) :
    (expand m hm f).evalAt z = f.evalAt (z ^ m) := by
  rw [evalAt_def (R := ℂ), evalAt_def (R := ℂ)]
  simp only [smul_eq_mul]
  symm
  have hcongr : (∑' k : ℕ, coeff k f * (z ^ m) ^ k) =
      ∑' k : ℕ, coeff (m * k) (expand m hm f) * z ^ (m * k) :=
    tsum_congr fun k ↦ by rw [coeff_expand_mul, pow_mul]
  rw [hcongr]
  refine Function.Injective.tsum_eq (f := fun n ↦ coeff n (expand m hm f) * z ^ n)
    (mul_right_injective₀ hm) fun n hn ↦ ?_
  by_contra hnr
  have hndiv : ¬ (m ∣ n) := fun ⟨k, hk⟩ ↦ hnr ⟨k, hk.symm⟩
  rw [Function.mem_support, coeff_expand_of_not_dvd m hm f hndiv, zero_mul] at hn
  exact hn rfl

/-- Preservation of open-disc convergence on $\lVert z \rVert < 1 / 32$ under `rescale (-1)`. -/
theorem onOpenDisc_rescale_neg_one {f : ℂ⟦X⟧} (hf : f.OnOpenDisc (1 / 32)) :
    (rescale (-1) f).OnOpenDisc (1 / 32) := by
  rw [onOpenDisc_iff]
  intro r hr0 hr32
  set s : ℝ := (r + 1 / 32) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hs32 : s < 1 / 32 := by dsimp [s]; linarith
  have hs0 : 0 < s := lt_trans hr0 hrs
  have hsum : Summable fun k : ℕ ↦ ‖coeff k f‖ * s ^ k := by
    have ht : |s| < 1 / 32 := by rw [abs_of_pos hs0]; exact hs32
    simpa [abs_of_pos hs0] using hf.summable_norm_coeff_mul_pow ht
  obtain ⟨B, hB⟩ := hsum.tendsto_atTop_zero.bddAbove_range
  refine isRestricted_of_coeff_mul_pow_bdd (B := B) hr0 hrs fun k ↦ ?_
  rw [coeff_rescale, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact hB ⟨k, rfl⟩

/-- Pointwise evaluation of `rescale (-1) f` at `z` as `f.evalAt (-z)`. -/
theorem evalAt_rescale_neg_one (f : ℂ⟦X⟧) (z : ℂ) :
    (rescale (-1) f).evalAt z = f.evalAt (-z) := by
  rw [evalAt_def (R := ℂ), evalAt_def (R := ℂ)]
  simp only [smul_eq_mul]
  refine tsum_congr fun k ↦ ?_
  rw [coeff_rescale, neg_pow]
  ring

private lemma norm_coeff_pentagonalSeries_le (k : ℕ) :
    ‖coeff k (pentagonalSeries ℂ)‖ ≤ 1 := by
  by_cases hk : k ∈ Set.range pentagonal
  · obtain ⟨m, rfl⟩ := hk
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.units_eq_one_or m.negOnePow with h | h <;> simp [h]
  · rw [coeff_pentagonalSeries_eq_zero (R := ℂ) hk, norm_zero]
    exact zero_le_one

private lemma norm_coeff_pentagonalSeries_sq_le (k : ℕ) :
    ‖coeff k (pentagonalSeries ℂ ^ 2)‖ ≤ (2 : ℝ) ^ k := by
  rw [sq, coeff_mul]
  calc ‖∑ p ∈ Finset.antidiagonal k,
          coeff p.1 (pentagonalSeries ℂ) * coeff p.2 (pentagonalSeries ℂ)‖
      ≤ ∑ p ∈ Finset.antidiagonal k,
          ‖coeff p.1 (pentagonalSeries ℂ) * coeff p.2 (pentagonalSeries ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ Finset.antidiagonal k, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [norm_mul]
        simpa using mul_le_mul (norm_coeff_pentagonalSeries_le p.1)
          (norm_coeff_pentagonalSeries_le p.2) (norm_nonneg _) zero_le_one
    _ = (k + 1 : ℝ) := by simp
    _ ≤ (2 : ℝ) ^ k := nat_add_one_le_two_pow k

/-- Open-disc convergence of `Ring.inverse (pentagonalSeries ℂ ^ 2)`
on $\lVert z \rVert < 1 / 32$. -/
theorem onOpenDisc_inv_pentagonalSeries_sq :
    (Ring.inverse (pentagonalSeries ℂ ^ 2)).OnOpenDisc (1 / 32) :=
  onOpenDisc_ringInverse_of_le (by simp) norm_coeff_pentagonalSeries_sq_le

/-- Open-disc convergence of
`Ring.inverse (pentagonalSeries ℂ ^ 2 * expand 8 _ (pentagonalSeries ℂ) ^ 4)`
on $\lVert z \rVert < 1 / 32$. -/
theorem onOpenDisc_inv_pentagonalSeries_sq_mul_expand8_pow4 :
    (Ring.inverse (pentagonalSeries ℂ ^ 2 *
      expand 8 (NeZero.ne 8) (pentagonalSeries ℂ) ^ 4)).OnOpenDisc (1 / 32) := by
  have huB4 : IsUnit (pentagonalSeries ℂ ^ 4) := (isUnit_pentagonalSeries ℂ).pow 4
  have hinv4 : Ring.inverse (pentagonalSeries ℂ ^ 4) =
      Ring.inverse (pentagonalSeries ℂ ^ 2) * Ring.inverse (pentagonalSeries ℂ ^ 2) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
    exact (Ring.mul_inverse_rev _ _).trans (mul_comm _ _)
  have hinv4_od : (Ring.inverse (pentagonalSeries ℂ ^ 4)).OnOpenDisc (1 / 32) := by
    rw [hinv4]
    exact onOpenDisc_inv_pentagonalSeries_sq.mul onOpenDisc_inv_pentagonalSeries_sq
  have hrev : Ring.inverse (pentagonalSeries ℂ ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries ℂ) ^ 4) =
      expand 8 (NeZero.ne 8) (Ring.inverse (pentagonalSeries ℂ ^ 4)) *
        Ring.inverse (pentagonalSeries ℂ ^ 2) := by
    rw [Ring.mul_inverse_rev (pentagonalSeries ℂ ^ 2)
      (expand 8 (NeZero.ne 8) (pentagonalSeries ℂ) ^ 4), ← map_pow,
      expand_ringInverse_of_isUnit (NeZero.ne 8) huB4]
  rw [hrev]
  exact (onOpenDisc_expand hinv4_od (NeZero.ne 8)).mul onOpenDisc_inv_pentagonalSeries_sq

end Papers.arxiv_2610_20135
