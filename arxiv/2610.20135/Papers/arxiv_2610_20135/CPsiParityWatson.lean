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

public import Papers.arxiv_2610_20135.CPsiParitySetup
public import Papers.arxiv_2610_20135.Defs

import Papers.arxiv_2610_20135.CPsiParityInvolutions
import Papers.arxiv_2610_20135.CPsiParityR2
import Papers.arxiv_2610_20135.CPsiParityShift
import Papers.arxiv_2610_20135.GeneratingFunctions
import Papers.arxiv_2610_20135.MockThetaAnalytic
import Papers.arxiv_2610_20135.OpenDiscEval
import Papers.arxiv_2610_20135.QuadraticPrelims
import TauCeti.RingTheory.PowerSeries.Radius

/-!
# Watson-Type Reduction for the Modulo-`2` Pentagonal–Mock Theta Identity

Combinatorial and analytic bridges completing the modulo-`2` identity
`(q; q)_∞ ψ(q) ≡ rhsZ2 (mod 2)` (`pentagonalSeries (ZMod 2) * mockThetaPsi (ZMod 2) = rhsZ2`)
from Watson's third-order mock theta identity (`\eqref{W2}`):

* `pentagonalSeries_mul_divPsiSeriesZ2`: combinatorial identity
  `pentagonalSeries (ZMod 2) * divPsiSeriesZ2 = rhsZ2` combining the shift bijection,
  involutions on positive and negative shift sets, and divisor splits.
* `pentagonalSeries_mul_mockThetaPsi_zmod2_of_watson_W2`: derivation of
  `pentagonalSeries (ZMod 2) * mockThetaPsi (ZMod 2) = rhsZ2` from Watson's identity
  `f(q) + 4 ψ(-q) = (q)_∞^3 / (q^2; q^2)_∞^2` via Gauss's two-square formula and Watson's
  partial-fraction expansion of `(q)_∞ f(q)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `pentagonalSeries_mul_divPsiSeriesZ2`: `(q)_∞ * divPsiSeriesZ2 = rhsZ2` in `(ZMod 2)⟦X⟧`.
* `pentagonalSeries_mul_mockThetaPsi_zmod2_of_watson_W2`: `(q)_∞ * ψ(q) = rhsZ2` in `(ZMod 2)⟦X⟧`
  conditional on Watson's identity `\eqref{W2}` over `ℤ⟦X⟧`.

## Source correspondence

Section 2 (`\label{thm:d}`, `\eqref{W2}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Combinatorial Modulo-`2` Identity `pentagonalSeries * divPsiSeriesZ2 = rhsZ2` -/

/-- The modulo-`2` pentagonal product with `divPsiSeriesZ2` equals `rhsZ2`. -/
theorem pentagonalSeries_mul_divPsiSeriesZ2 :
    pentagonalSeries (ZMod 2) * divPsiSeriesZ2 = rhsZ2 := by
  ext N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_pentagonalSeries, one_mul,
      ← coeff_zero_eq_constantCoeff, coeff_divPsiSeriesZ2,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, coeff_zero_rhsZ2]
  · rw [coeff_lhs_eq_pos_add_neg hN, coeff_rhsZ2_pos hN]
    have hpos := card_uPos_modEq_two N
    have hneg := card_uNeg_modEq_two N
    have hdiv_split : (N.divisors.filter Odd).card =
        (N.divisors.filter fun d ↦ Odd d ∧ ¬ 3 ∣ d).card +
        (N.divisors.filter fun d ↦ Odd d ∧ 3 ∣ d).card := by
      have hunion : N.divisors.filter Odd =
          (N.divisors.filter fun d ↦ Odd d ∧ ¬ 3 ∣ d) ∪
            (N.divisors.filter fun d ↦ Odd d ∧ 3 ∣ d) := by
        ext d
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj : Disjoint (N.divisors.filter fun d ↦ Odd d ∧ ¬ 3 ∣ d)
          (N.divisors.filter fun d ↦ Odd d ∧ 3 ∣ d) := by
        rw [Finset.disjoint_left]
        intro d h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact h1.2.2 h2.2.2
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hs34 := card_s3_s4_eq_divisors_odd_not_dvd_three hN
    have hr2 := card_r2_split_eq hN
    have hpos_z : (((uPosSet N).filter fun x ↦ x.2 ≤ 2 * (x.1.2 : ℤ)).card : ZMod 2) =
        (((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
          3 * p.1 ^ 2 + p.1 * (6 * p.2 + 5) = 2 * N).card : ZMod 2) +
        (((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
          p.1 * (6 * p.2 + 5) = N).card : ZMod 2) := by
      rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
      exact hpos
    have hneg_z : (((uNegSet N).filter fun x ↦ -2 * (x.1.2 : ℤ) + 1 ≤ x.2).card : ZMod 2) =
        (((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
          3 * p.1 ^ 2 + p.1 * (6 * p.2 + 1) = 2 * N).card : ZMod 2) +
        (((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
          p.1 * (6 * p.2 + 1) = N).card : ZMod 2) := by
      rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
      exact hneg
    rw [hpos_z, hneg_z, hdiv_split, ← hs34, hr2]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    have he : (((N.divisors.filter fun d ↦ Odd d ∧ 3 ∣ d).card : ZMod 2)) * 2 = 0 := by
      rw [h2, mul_zero]
    linear_combination -he

/-! ### Analytic and Arithmetic Helpers for Watson's Identity (`\eqref{W2}`) -/

private lemma two_mul_pent_right (r : ℕ) : 2 * (r * (3 * r + 1) / 2) = r * (3 * r + 1) := by
  refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩

private lemma pentagonal_pow4_mul_inv_expand2_sq :
    pentagonalSeries ℤ ^ 4 * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) =
      rescale (-1) (ramanujanPhi ℤ) ^ 2 := by
  have hu2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) :=
    (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).pow 2
  have hphi : rescale (-1) (ramanujanPhi ℤ) * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) =
      pentagonalSeries ℤ ^ 2 := rescale_neg_one_ramanujanPhi_mul
  have hsq : rescale (-1) (ramanujanPhi ℤ) ^ 2 *
      expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 = pentagonalSeries ℤ ^ 4 := by
    calc rescale (-1) (ramanujanPhi ℤ) ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2
        = (rescale (-1) (ramanujanPhi ℤ) * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) ^ 2 := by
          ring
      _ = (pentagonalSeries ℤ ^ 2) ^ 2 := by rw [hphi]
      _ = pentagonalSeries ℤ ^ 4 := by ring
  rw [← hsq, mul_assoc, Ring.mul_inverse_cancel _ hu2, mul_one]

private lemma coeff_ramanujanPhi_eq_card_sq (N k : ℕ) (hkN : k ≤ N) :
    coeff k (ramanujanPhi ℤ) =
      (((Finset.Icc (-(N : ℤ)) N).filter fun x : ℤ ↦ x.natAbs ^ 2 = k).card : ℤ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hset : (Finset.Icc (-(N : ℤ)) N).filter (fun x : ℤ ↦ x.natAbs ^ 2 = 0) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, sq_eq_zero_iff,
        Int.natAbs_eq_zero]
      refine ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨⟨by omega, by omega⟩, hx⟩⟩
    rw [hset, Finset.card_singleton, Nat.cast_one, coeff_zero_eq_constantCoeff,
      constantCoeff_ramanujanPhi]
  · by_cases hsq : IsSquare k
    · obtain ⟨m, rfl⟩ := hsq
      have hm0 : m ≠ 0 := fun h ↦ hk0 (by simp [h])
      rw [← sq, coeff_ramanujanPhi_sq ℤ hm0]
      have hmN : (m : ℤ) ≤ N := by
        have : m ≤ m * m := Nat.le_mul_self m
        omega
      have hset : (Finset.Icc (-(N : ℤ)) N).filter (fun x : ℤ ↦ x.natAbs ^ 2 = m ^ 2) =
          {(m : ℤ), -(m : ℤ)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨_, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
        · have habs : x.natAbs = m := Nat.pow_left_injective two_ne_zero hx
          rcases Int.natAbs_eq x with h | h <;> [left; right] <;> omega
        · rcases hx with rfl | rfl
          · exact ⟨⟨by omega, by omega⟩, by simp⟩
          · exact ⟨⟨by omega, by omega⟩, by simp⟩
      rw [hset, Finset.card_pair (by omega)]
      norm_num
    · rw [coeff_ramanujanPhi_eq_zero ℤ hsq]
      have hemp : (Finset.Icc (-(N : ℤ)) N).filter (fun x : ℤ ↦ x.natAbs ^ 2 = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        exact hsq ⟨x.natAbs, by linarith [sq x.natAbs]⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]

private lemma coeff_ramanujanPhi_sq_eq_r2 (N : ℕ) :
    coeff N (ramanujanPhi ℤ ^ 2) = (r2 N : ℤ) := by
  rw [sq, coeff_mul, r2_def]
  have hfib : ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
      fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.2 ^ 2 = (N : ℤ)).card =
      ∑ ij ∈ Finset.antidiagonal N,
        ((Finset.Icc (-(N : ℤ)) N).filter fun x : ℤ ↦ x.natAbs ^ 2 = ij.1).card *
        ((Finset.Icc (-(N : ℤ)) N).filter fun y : ℤ ↦ y.natAbs ^ 2 = ij.2).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : ℤ × ℤ ↦ (p.1.natAbs ^ 2, p.2.natAbs ^ 2))
      (t := Finset.antidiagonal N)
      (fun p hp ↦ by
        rw [Finset.mem_coe, Finset.mem_antidiagonal]
        have h := (Finset.mem_filter.mp hp).2
        zify; simp only [sq_abs]; exact h)]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_eq := Finset.mem_antidiagonal.mp hij
    have hset : (((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
        fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.2 ^ 2 = (N : ℤ)).filter
        fun p : ℤ × ℤ ↦ (p.1.natAbs ^ 2, p.2.natAbs ^ 2) = ij) =
        ((Finset.Icc (-(N : ℤ)) N).filter fun x : ℤ ↦ x.natAbs ^ 2 = ij.1) ×ˢ
        ((Finset.Icc (-(N : ℤ)) N).filter fun y : ℤ ↦ y.natAbs ^ 2 = ij.2) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Prod.ext_iff]
      refine ⟨fun ⟨⟨hmem, _⟩, h1, h2⟩ ↦ ⟨⟨hmem.1, h1⟩, ⟨hmem.2, h2⟩⟩,
        fun ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ ↦ ⟨⟨⟨hx1, hy1⟩, ?_⟩, hx2, hy2⟩⟩
      have hsum : (x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) = N := by omega
      zify at hsum; simp only [sq_abs] at hsum; exact hsum
    rw [hset, Finset.card_product]
  rw [hfib, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij_eq := Finset.mem_antidiagonal.mp hij
  rw [Nat.cast_mul, coeff_ramanujanPhi_eq_card_sq N ij.1 (by omega),
    coeff_ramanujanPhi_eq_card_sq N ij.2 (by omega)]

private lemma coeff_rescale_ramanujanPhi_sq {N : ℕ} (hN : 1 ≤ N) :
    coeff N (rescale (-1) (ramanujanPhi ℤ) ^ 2) =
      4 * ((-1 : ℤ) ^ N * ∑ d ∈ N.divisors, chiNeg4 d) := by
  rw [sq, coeff_mul]
  have hsum : ∑ ij ∈ Finset.antidiagonal N,
      coeff ij.1 (rescale (-1) (ramanujanPhi ℤ)) * coeff ij.2 (rescale (-1) (ramanujanPhi ℤ)) =
      (-1 : ℤ) ^ N * ∑ ij ∈ Finset.antidiagonal N,
        coeff ij.1 (ramanujanPhi ℤ) * coeff ij.2 (ramanujanPhi ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_eq := Finset.mem_antidiagonal.mp hij
    rw [coeff_rescale, coeff_rescale, ← hij_eq, pow_add]
    ring
  rw [hsum, ← coeff_mul, ← sq, coeff_ramanujanPhi_sq_eq_r2 N, lem5 hN]
  ring

private noncomputable def fHalfSeriesZ : ℤ⟦X⟧ :=
  PowerSeries.mk fun N ↦
    ∑ r ∈ Finset.Icc 1 N,
      if r * (3 * r + 1) / 2 ≤ N ∧ r ∣ N - r * (3 * r + 1) / 2 then
        (-1 : ℤ) ^ r * (-1 : ℤ) ^ ((N - r * (3 * r + 1) / 2) / r)
      else 0

private noncomputable def fHalfTermC (r : ℕ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun N ↦
    if (r + 1) * (3 * (r + 1) + 1) / 2 ≤ N ∧
        (r + 1) ∣ N - (r + 1) * (3 * (r + 1) + 1) / 2 then
      (-1 : ℂ) ^ (r + 1) *
        (-1 : ℂ) ^ ((N - (r + 1) * (3 * (r + 1) + 1) / 2) / (r + 1))
    else 0

private lemma vanish_fHalfTermC (r N : ℕ) (hN : N ≤ r) :
    coeff N (fHalfTermC r) = 0 := by
  rw [fHalfTermC, coeff_mk, ite_eq_right_iff.mpr]
  rintro ⟨hle, _⟩
  have h2 := two_mul_pent_right (r + 1)
  nlinarith

private lemma bound_fHalfTermC (r N : ℕ) :
    ‖coeff N (fHalfTermC r)‖ ≤ (8 : ℝ) ^ N := by
  rw [fHalfTermC, coeff_mk]
  split_ifs
  · rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_pow, one_mul]
    exact one_le_pow₀ (by norm_num)
  · simp

private lemma nat_succ_le_two_pow (k : ℕ) : (k + 1 : ℝ) ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    push_cast at ih ⊢
    rw [pow_succ']
    linarith

private lemma onOpenDisc_of_coeff_bound_16 {f : ℂ⟦X⟧}
    (h : ∀ k : ℕ, ‖coeff k f‖ ≤ (16 : ℝ) ^ k) :
    f.OnOpenDisc (1 / 32) := by
  let r₀ : NNReal := ⟨1 / 32, by norm_num⟩
  have hrad : (r₀ : ENNReal) ≤ f.radius := by
    refine le_radius_of_bound 1 fun k ↦ ?_
    have hpow : ((1 / 2 : ℝ) ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc ‖coeff k f‖ * (r₀ : ℝ) ^ k ≤ (16 : ℝ) ^ k * (1 / 32 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (h k) (by positivity)
      _ = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      _ ≤ 1 := hpow
  rw [onOpenDisc_iff]
  intro r hr0 hr32
  refine isRestricted_of_lt_radius (lt_of_lt_of_le ?_ hrad)
  have hnn : ‖r‖₊ < r₀ := by
    rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_of_nonneg hr0.le]
    exact hr32
  simpa [eNorm_eq_nnNorm] using ENNReal.coe_lt_coe.mpr hnn

private lemma onOpenDisc_fHalfTermC (r : ℕ) : (fHalfTermC r).OnOpenDisc (1 / 32) :=
  onOpenDisc_of_coeff_bound_16 fun k ↦
    (bound_fHalfTermC r k).trans (pow_le_pow_left₀ (by positivity) (by norm_num) k)

private lemma map_fHalfSeriesZ_eq_tsum :
    PowerSeries.map (Int.castRingHom ℂ) fHalfSeriesZ = ∑' r : ℕ, fHalfTermC r := by
  have hhas : HasSum fHalfTermC (PowerSeries.map (Int.castRingHom ℂ) fHalfSeriesZ) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro N
    suffices ∑ r ∈ Finset.range N, coeff N (fHalfTermC r) =
        coeff N (PowerSeries.map (Int.castRingHom ℂ) fHalfSeriesZ) by
      rw [← this]
      refine hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
      rw [Finset.mem_range, not_lt] at hr
      exact vanish_fHalfTermC r N hr
    rw [coeff_map, fHalfSeriesZ, coeff_mk, map_sum]
    have hbij : ∑ r ∈ Finset.range N, coeff N (fHalfTermC r) =
        ∑ m ∈ Finset.Icc 1 N, coeff N (fHalfTermC (m - 1)) := by
      refine Finset.sum_nbij' (fun r ↦ r + 1) (fun m ↦ m - 1) ?_ ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢; omega
      · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
      · intro r _; simp
      · intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        omega
      · intro r _; simp
    rw [hbij]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [fHalfTermC, coeff_mk, show m - 1 + 1 = m by omega]
    split_ifs <;> simp
  exact hhas.tsum_eq.symm

private lemma onOpenDisc_map_fHalfSeriesZ :
    (PowerSeries.map (Int.castRingHom ℂ) fHalfSeriesZ).OnOpenDisc (1 / 32) := by
  rw [map_fHalfSeriesZ_eq_tsum]
  refine onOpenDisc_of_coeff_bound_16 fun k ↦ ?_
  have hts : coeff k (∑' r : ℕ, fHalfTermC r) =
      ∑ r ∈ Finset.range (k + 1), coeff k (fHalfTermC r) := by
    have hsum : HasSum fHalfTermC (mk fun m ↦ ∑ r ∈ Finset.range (m +
      1), coeff m (fHalfTermC r)) := by
      rw [WithPiTopology.hasSum_iff_hasSum_coeff]
      intro m
      rw [coeff_mk]
      refine hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
      simp only [Finset.mem_range, not_lt] at hr
      exact vanish_fHalfTermC r m (by omega)
    rw [hsum.tsum_eq, coeff_mk]
  rw [hts]
  calc ‖∑ r ∈ Finset.range (k + 1), coeff k (fHalfTermC r)‖
      ≤ ∑ r ∈ Finset.range (k + 1), ‖coeff k (fHalfTermC r)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range (k + 1), (8 : ℝ) ^ k :=
        Finset.sum_le_sum fun r _ ↦ bound_fHalfTermC r k
    _ = (k + 1 : ℝ) * 8 ^ k := by simp
    _ ≤ 2 ^ k * 8 ^ k := mul_le_mul_of_nonneg_right (nat_succ_le_two_pow k) (by positivity)
    _ = 16 ^ k := by rw [← mul_pow]; norm_num

private lemma one_add_X_pow_mul_fHalfTermC (r : ℕ) :
    (1 + (X : ℂ⟦X⟧) ^ (r + 1)) * fHalfTermC r =
      (-1 : ℂ) ^ (r + 1) • (X : ℂ⟦X⟧) ^ ((r + 1) * (3 * (r + 1) + 1) / 2) := by
  set m := r + 1
  set p := m * (3 * m + 1) / 2
  have hm1 : 1 ≤ m := Nat.succ_pos r
  have hp_le : m ≤ p := by
    have h2 : 2 * p = m * (3 * m + 1) := two_mul_pent_right m
    nlinarith
  ext N
  rw [add_mul, one_mul, map_add, coeff_X_pow_mul', coeff_smul, coeff_X_pow]
  simp only [fHalfTermC, coeff_mk]
  change (if p ≤ N ∧ m ∣ N - p then (-1 : ℂ) ^ m * (-1 : ℂ) ^ ((N - p) / m) else 0) +
      (if m ≤ N then
        if p ≤ N - m ∧ m ∣ N - m - p then (-1 : ℂ) ^ m * (-1 : ℂ) ^ ((N - m - p) / m) else 0
      else 0) = (-1 : ℂ) ^ m • if N = p then 1 else 0
  rcases lt_trichotomy N p with hlt | rfl | hgt
  · have h1 : ¬ (p ≤ N ∧ m ∣ N - p) := by omega
    have h2 : ¬ (p ≤ N - m ∧ m ∣ N - m - p) := by omega
    have h3 : N ≠ p := by omega
    simp [h1, h2, h3]
  · simp [hp_le]
    omega
  · have h3 : N ≠ p := by omega
    simp only [h3, ↓reduceIte, smul_zero]
    by_cases hpm : p + m ≤ N
    · have hmN : m ≤ N := by omega
      have hpN : p ≤ N := by omega
      have hpNm : p ≤ N - m := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmN h]
      by_cases hdvd : m ∣ N - p
      · have hsub : N - p = (N - m - p) + m := by omega
        have hdvd2 : m ∣ N - m - p := (Nat.dvd_add_left (dvd_refl m)).mp (hsub ▸ hdvd)
        have hquo : (N - p) / m = (N - m - p) / m + 1 := by
          rw [hsub, Nat.add_div_right _ hm1]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpN, hdvd⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpNm, hdvd2⟩ h, hquo, pow_succ]
        ring
      · have hsub : N - p = (N - m - p) + m := by omega
        have hndvd2 : ¬ (m ∣ N - m - p) := fun h ↦ hdvd (hsub ▸ dvd_add h (dvd_refl m))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hdvd,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 hndvd2, add_zero]
    · have hndvd : ¬ (m ∣ N - p) := fun ⟨q, hq⟩ ↦ by
        rcases q with _ | q
        · omega
        · have : m * (q + 1) = m * q + m := by ring
          omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hndvd, zero_add]
      split_ifs with hmN h2
      · omega
      · rfl
      · rfl

private lemma evalAt_smul_C (c : ℂ) (f : ℂ⟦X⟧) (z : ℂ) :
    (c • f).evalAt z = c * f.evalAt z := by
  rw [evalAt_def, evalAt_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]

private lemma evalAt_fHalfTermC (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    (fHalfTermC r).evalAt z =
      (-1 : ℂ) ^ (r + 1) * z ^ ((r + 1) * (3 * (r + 1) + 1) / 2) / (1 + z ^ (r + 1)) := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have h1r : 1 + z ^ (r + 1) ≠ 0 := fun h ↦ by
    have h1 : ‖z ^ (r + 1)‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    rw [norm_pow] at h1
    have hlt : ‖z‖ ^ (r + 1) < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
    linarith
  have hod1 : (1 + (X : ℂ⟦X⟧) ^ (r + 1)).OnOpenDisc (1 / 32) :=
    onOpenDisc_one.add (onOpenDisc_X.pow (r + 1))
  have hmul := congrArg (fun f : ℂ⟦X⟧ ↦ f.evalAt z) (one_add_X_pow_mul_fHalfTermC r)
  rw [hod1.evalAt_mul (onOpenDisc_fHalfTermC r) hz,
    onOpenDisc_one.evalAt_add (onOpenDisc_X.pow (r + 1)) hz, evalAt_one,
    evalAt_pow_onOpenDisc onOpenDisc_X (r + 1) hz, evalAt_X,
    evalAt_smul_C, evalAt_pow_onOpenDisc onOpenDisc_X _ hz, evalAt_X] at hmul
  exact eq_div_of_mul_eq h1r (by linear_combination hmul)

private lemma evalAt_map_fHalfSeriesZ {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    (PowerSeries.map (Int.castRingHom ℂ) fHalfSeriesZ).evalAt z =
      ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * z ^ ((r + 1) * (3 * (r + 1) + 1) / 2) /
        (1 + z ^ (r + 1)) := by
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
              (mul_le_mul_of_nonneg_right (nat_succ_le_two_pow k) (by positivity))
              (by positivity)
        _ = (16 * ‖z‖) ^ k := by
          rw [show (16 : ℝ) = 2 * 8 by norm_num, mul_pow, mul_pow]
    exact (summable_prod_of_nonneg fun p ↦ by split_ifs <;> positivity).mpr ⟨hrow, hsum_row⟩
  have hmaj : Summable fun p : ℕ × ℕ ↦
      if p.1 ≤ p.2 then (8 : ℝ) ^ p.2 * ‖z‖ ^ p.2 else 0 :=
    hmaj_swap.prod_symm
  have hG : Summable fun p : ℕ × ℕ ↦ coeff p.2 (fHalfTermC p.1) * z ^ p.2 := by
    refine Summable.of_norm_bounded hmaj fun ⟨n, k⟩ ↦ ?_
    by_cases hnk : n ≤ k
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hnk).elim, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (bound_fHalfTermC n k) (pow_nonneg hz_nn k)
    · rw [ite_eq_right_iff.mpr fun h ↦ (hnk h).elim,
        vanish_fHalfTermC n k (le_of_lt (not_le.mp hnk)), zero_mul, norm_zero]
  rw [map_fHalfSeriesZ_eq_tsum, evalAt_def]
  simp only [smul_eq_mul]
  have h1 : (∑' k : ℕ, coeff k (∑' r : ℕ, fHalfTermC r) * z ^ k) =
      ∑' k : ℕ, ∑' r : ℕ, coeff k (fHalfTermC r) * z ^ k := by
    refine tsum_congr fun k ↦ ?_
    have hts : coeff k (∑' r : ℕ, fHalfTermC r) =
        ∑ r ∈ Finset.range (k + 1), coeff k (fHalfTermC r) := by
      have hsum : HasSum fHalfTermC
          (mk fun m ↦ ∑ r ∈ Finset.range (m + 1), coeff m (fHalfTermC r)) := by
        rw [WithPiTopology.hasSum_iff_hasSum_coeff]
        intro m
        rw [coeff_mk]
        refine hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
        simp only [Finset.mem_range, not_lt] at hr
        exact vanish_fHalfTermC r m (by omega)
      rw [hsum.tsum_eq, coeff_mk]
    rw [hts, Finset.sum_mul, tsum_eq_sum (s := Finset.range (k + 1)) fun r hr ↦ by
      rw [Finset.mem_range, not_lt] at hr
      rw [vanish_fHalfTermC r k (by omega), zero_mul]]
  rw [h1, hG.tsum_comm]
  refine tsum_congr fun r ↦ ?_
  rw [← evalAt_fHalfTermC r hz, evalAt_def]
  simp only [smul_eq_mul]

private lemma pentagonalSeries_mul_mockThetaF_Z :
    let _ : TopologicalSpace ℤ := ⊥
    pentagonalSeries ℤ * mockThetaF ℤ = 1 + (4 : ℕ) • fHalfSeriesZ := by
  let _ : TopologicalSpace ℤ := ⊥
  refine PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective ?_
  rw [map_mul, map_pentagonalSeries, map_mockThetaF, map_add, map_one, map_nsmul]
  have hod4 : ((4 : ℕ) • PowerSeries.map (Int.castRingHom ℂ) fHalfSeriesZ).OnOpenDisc (1 / 32) := by
    rw [nsmul_eq_mul, show ((4 : ℕ) : ℂ⟦X⟧) = (1 + 1) + (1 + 1) by norm_num]
    exact ((onOpenDisc_one.add onOpenDisc_one).add
      (onOpenDisc_one.add onOpenDisc_one)).mul onOpenDisc_map_fHalfSeriesZ
  refine eq_of_onOpenDisc_evalAt_eq (onOpenDisc_pentagonalSeries.mul onOpenDisc_mockThetaF)
    (onOpenDisc_one.add hod4) fun z hz ↦ ?_
  rw [onOpenDisc_pentagonalSeries.evalAt_mul onOpenDisc_mockThetaF hz,
    evalAt_pentagonalSeries hz, qPochhammerInf_mul_evalAt_mockThetaF hz,
    onOpenDisc_one.evalAt_add hod4 hz, evalAt_one, nsmul_eq_mul,
    show ((4 : ℕ) : ℂ⟦X⟧) = (1 + 1) + (1 + 1) by norm_num,
    ((onOpenDisc_one.add onOpenDisc_one).add
      (onOpenDisc_one.add onOpenDisc_one)).evalAt_mul onOpenDisc_map_fHalfSeriesZ hz,
    ((onOpenDisc_one.add onOpenDisc_one).evalAt_add (onOpenDisc_one.add onOpenDisc_one) hz),
    onOpenDisc_one.evalAt_add onOpenDisc_one hz, evalAt_one, evalAt_map_fHalfSeriesZ hz]
  ring

private lemma coeff_zero_mockThetaPsi_zmod2 :
    let _ : TopologicalSpace (ZMod 2) := ⊥
    have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
    coeff 0 (mockThetaPsi (ZMod 2)) = 0 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hhas : HasSum
      (fun n : ℕ ↦ if n = 0 then (0 : (ZMod 2)⟦X⟧) else
        (X : (ZMod 2)⟦X⟧) ^ (n ^ 2) * Ring.inverse (qPochhammer (X : (ZMod 2)⟦X⟧) (X ^ 2) n))
      (mk fun m ↦ ∑ n ∈ Finset.range (m + 1),
        coeff m (if n = 0 then (0 : (ZMod 2)⟦X⟧) else
          (X : (ZMod 2)⟦X⟧) ^ (n ^ 2) *
            Ring.inverse (qPochhammer (X : (ZMod 2)⟦X⟧) (X ^ 2) n))) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro m
    rw [coeff_mk]
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range (m + 1)) fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    split_ifs with hn0
    · simp
    · have hlt : m < n ^ 2 := by nlinarith
      rw [coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hlt) h).elim]
  dsimp only
  rw [mockThetaPsi_def, hhas.tsum_eq, coeff_mk, Finset.range_one, Finset.sum_singleton]
  simp

private lemma intCast_fHalfSeriesZ_zmod2 {N : ℕ} (hN : 1 ≤ N) :
    ((coeff N fHalfSeriesZ : ℤ) : ZMod 2) =
      (((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
        3 * p.1 ^ 2 + p.1 * (2 * p.2 + 1) = 2 * N).card : ZMod 2) := by
  rw [fHalfSeriesZ, coeff_mk, Int.cast_sum]
  have hsum_card : (∑ r ∈ Finset.Icc 1 N,
      ((if r * (3 * r + 1) / 2 ≤ N ∧ r ∣ N - r * (3 * r + 1) / 2 then
        (-1 : ℤ) ^ r * (-1 : ℤ) ^ ((N - r * (3 * r + 1) / 2) / r) else 0 : ℤ) : ZMod 2)) =
      (((Finset.Icc 1 N).filter fun r ↦
        r * (3 * r + 1) / 2 ≤ N ∧ r ∣ N - r * (3 * r + 1) / 2).card : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs
    · push_cast
      have hneg : (-1 : ZMod 2) = 1 := by decide
      simp [hneg]
    · simp
  rw [hsum_card]
  congr 1
  refine Finset.card_nbij'
    (fun r ↦ (r, (N - r * (3 * r + 1) / 2) / r))
    (fun p ↦ p.1) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr_mem, hle, hdvd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
    obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hr_mem
    set j := (N - r * (3 * r + 1) / 2) / r
    have hj_mul : r * j = N - r * (3 * r + 1) / 2 := Nat.mul_div_cancel' hdvd
    have h2 := two_mul_pent_right r
    have htri1 : 1 ≤ r * (3 * r + 1) / 2 := by
      have : 2 ≤ r * (3 * r + 1) := by nlinarith
      omega
    have hj_lt : j < N := by
      have h1 : r * j ≤ N - 1 := by omega
      have h2' : 1 * j ≤ r * j := Nat.mul_le_mul_right j hr1
      omega
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hr_mem, Finset.mem_range.mpr hj_lt⟩, ?_⟩)
    dsimp only
    change 3 * r ^ 2 + r * (2 * j + 1) = 2 * N
    have halg : 3 * r ^ 2 + r * (2 * j + 1) = r * (3 * r + 1) + 2 * (r * j) := by ring
    omega
  · intro p hp
    obtain ⟨hp_mem, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    change 3 * p.1 ^ 2 + p.1 * (2 * p.2 + 1) = 2 * N at heq
    obtain ⟨hr_mem, _⟩ := Finset.mem_product.mp hp_mem
    have h2 := two_mul_pent_right p.1
    have halg : p.1 * (3 * p.1 + 1) + 2 * (p.1 * p.2) =
        3 * p.1 ^ 2 + p.1 * (2 * p.2 + 1) := by ring
    have hsum : p.1 * (3 * p.1 + 1) / 2 + p.1 * p.2 = N := by omega
    have hle : p.1 * (3 * p.1 + 1) / 2 ≤ N := by omega
    have hsub : N - p.1 * (3 * p.1 + 1) / 2 = p.1 * p.2 := by omega
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hr_mem, hle, ⟨p.2, hsub⟩⟩)
  · intro _ _; rfl
  · intro p hp
    obtain ⟨hp_mem, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    change 3 * p.1 ^ 2 + p.1 * (2 * p.2 + 1) = 2 * N at heq
    obtain ⟨hr_mem, _⟩ := Finset.mem_product.mp hp_mem
    obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hr_mem
    have h2 := two_mul_pent_right p.1
    have halg : p.1 * (3 * p.1 + 1) + 2 * (p.1 * p.2) =
        3 * p.1 ^ 2 + p.1 * (2 * p.2 + 1) := by ring
    have hsum : p.1 * (3 * p.1 + 1) / 2 + p.1 * p.2 = N := by omega
    ext
    · rfl
    · dsimp only
      rw [show N - p.1 * (3 * p.1 + 1) / 2 = p.1 * p.2 by omega,
        Nat.mul_div_cancel_left _ (by omega)]

/-! ### Main Watson-to-Mod-2 Reduction Theorem -/

/-- Derivation of `pentagonalSeries (ZMod 2) * mockThetaPsi (ZMod 2) = rhsZ2` from Watson's
identity `\eqref{W2}` (`f(q) + 4 ψ(-q) = (q)_∞^3 / (q^2; q^2)_∞^2`) over `ℤ⟦X⟧`. -/
theorem pentagonalSeries_mul_mockThetaPsi_zmod2_of_watson_W2
    (hw2 : let _ : TopologicalSpace ℤ := ⊥
      mockThetaF ℤ + (4 : ℕ) • rescale (-1) (mockThetaPsi ℤ) =
        pentagonalSeries ℤ ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2)) :
    let _ : TopologicalSpace (ZMod 2) := ⊥
    have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
    pentagonalSeries (ZMod 2) * mockThetaPsi (ZMod 2) = rhsZ2 := by
  let _ : TopologicalSpace ℤ := ⊥
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hmul : pentagonalSeries ℤ * mockThetaF ℤ +
      (4 : ℕ) • (pentagonalSeries ℤ * rescale (-1) (mockThetaPsi ℤ)) =
      rescale (-1) (ramanujanPhi ℤ) ^ 2 := by
    calc pentagonalSeries ℤ * mockThetaF ℤ +
          (4 : ℕ) • (pentagonalSeries ℤ * rescale (-1) (mockThetaPsi ℤ))
        = pentagonalSeries ℤ * (mockThetaF ℤ + (4 : ℕ) • rescale (-1) (mockThetaPsi ℤ)) := by
          rw [mul_add, mul_smul_comm]
      _ = pentagonalSeries ℤ * (pentagonalSeries ℤ ^ 3 *
            Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2)) := by
          rw [hw2]
      _ = pentagonalSeries ℤ ^ 4 *
            Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) := by
          ring
      _ = rescale (-1) (ramanujanPhi ℤ) ^ 2 := pentagonal_pow4_mul_inv_expand2_sq
  rw [pentagonalSeries_mul_mockThetaF_Z] at hmul
  ext N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_pentagonalSeries, one_mul,
      ← coeff_zero_eq_constantCoeff, coeff_zero_mockThetaPsi_zmod2, coeff_zero_rhsZ2]
  · have hcN := congrArg (coeff N) hmul
    rw [map_add, map_add, coeff_one, ite_eq_right_iff.mpr (by omega), zero_add,
      map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul,
      coeff_rescale_ramanujanPhi_sq hN] at hcN
    have hcoeff_z : coeff N (pentagonalSeries ℤ * rescale (-1) (mockThetaPsi ℤ)) =
        (-1 : ℤ) ^ N * (∑ d ∈ N.divisors, chiNeg4 d) - coeff N fHalfSeriesZ := by
      omega
    have hlhs : ((coeff N (pentagonalSeries ℤ * rescale (-1) (mockThetaPsi ℤ)) : ℤ) : ZMod 2) =
        coeff N (pentagonalSeries (ZMod 2) * mockThetaPsi (ZMod 2)) := by
      change Int.castRingHom (ZMod 2)
        (coeff N (pentagonalSeries ℤ * rescale (-1) (mockThetaPsi ℤ))) = _
      rw [← coeff_map, map_mul, map_pentagonalSeries, map_rescale_neg_one, map_mockThetaPsi,
        show (-1 : ZMod 2) = 1 by decide, rescale_one, RingHom.id_apply]
    have hchi : (((-1 : ℤ) ^ N * (∑ d ∈ N.divisors, chiNeg4 d) : ℤ) : ZMod 2) =
        ((N.divisors.filter Odd).card : ZMod 2) := by
      push_cast
      have hneg : (-1 : ZMod 2) = 1 := by decide
      rw [hneg, one_pow, one_mul, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [chiNeg4_def]
      rcases Nat.even_or_odd d with hev | hodd
      · have hmod : d % 2 = 0 := Nat.even_iff.mp hev
        have hnot : ¬ Odd d := Nat.not_odd_iff_even.mpr hev
        simp [hmod, hnot]
      · have hmod : d % 2 ≠ 0 := by
          obtain ⟨k, rfl⟩ := hodd
          omega
        simp only [hmod, ↓reduceIte, hodd]
        split_ifs
        · simp
        · simp [hneg]
    have hsub_zmod2 : ∀ a b : ZMod 2, a - b = a + b := fun a b ↦ by
      have h2 : (2 : ZMod 2) = 0 := by decide
      calc a - b = a - b + 2 * b := by rw [h2, zero_mul, add_zero]
        _ = a + b := by ring
    rw [← hlhs, hcoeff_z, Int.cast_sub, hchi, intCast_fHalfSeriesZ_zmod2 hN,
      hsub_zmod2, coeff_rhsZ2_pos hN]

end Papers.arxiv_2610_20135
