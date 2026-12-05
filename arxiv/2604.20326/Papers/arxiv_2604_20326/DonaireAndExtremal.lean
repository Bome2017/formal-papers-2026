/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, "Sharp multiplier estimates
   for the higher-order Schwarzian derivatives of the Koebe function", arXiv:2604.20326,
   https://arxiv.org/abs/2604.20326. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20326.Defs
public import Papers.arxiv_2604_20326.KoebeSchwarzian

import PaperLib.Analysis.Complex.WeightedBanach.MoebiusKernels
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Donaire's Multiplier Theorem, Growth-Space Bounds, and Koebe Extremality (`arXiv:2604.20326`)

This module formalizes Section 3 and the Section 1 inequalities (`Theorem \ref{th-d}` and
`Theorem \ref{th-sh}`) of Jianjun Jin, *Sharp multiplier estimates for the higher-order Schwarzian
derivatives of the Koebe function* (`arXiv:2604.20326`), under standard Lean axioms.

## Main declarations

* `lemma_d_l_sharp`, `lemma_d_l`, `donairePqSeries_identity`: sharp weighted $A_{2p-2}^2$ and
  $A_{2p}^2$ slice estimates (`Lemma \ref{d-l}`) and the Koebe diagonal series identity.
* `isBergmanMultiplier_higherSchwarzian`, `theorem_th_d`: Donaire's multiplier theorem
  (`Theorem \ref{th-d}`).
* `isBergmanMultiplier_schwarzian`, `theorem_th_sh_sq`, `theorem_th_sh`: Shimorin's multiplier
  estimate (`Theorem \ref{th-sh}`).
* `norm_higherSchwarzian_mul_rpow_le`, `higherSchwarzianGrowth`,
  `higherSchwarzianGrowth_apply_of_mem`, `prop_last_p`: growth-space estimate `\eqref{jia-m}`
  (`Proposition \ref{last-p}`).
* `koebe_higherSchwarzian_growthNorm`, `sqrt_factorial_gt_factorial`,
  `sharpHigherSchwarzianGrowthQuestion`, `sharpHigherSchwarzianGrowthQuestion_def`: Koebe growth
  norm extremality and the open sharp growth-norm question (`Section 3`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2604_20326

/-! ### Arithmetic helpers and weighted Grunsky sequence -/

private lemma descFactorial_le_descFactorial {m n k : ℕ} (hmn : m ≤ n) :
    m.descFactorial k ≤ n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right hmn k) ih

private lemma descFactorial_lt_descFactorial {m n k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m + 1)
    (hmn : m < n) : m.descFactorial k < n.descFactorial k := by
  induction k, hk using Nat.le_induction with
  | base => simpa using hmn
  | succ k hk ih =>
    calc m.descFactorial (k + 1)
        = (m - k) * m.descFactorial k := Nat.descFactorial_succ m k
      _ ≤ (n - k) * m.descFactorial k := Nat.mul_le_mul_right _ (by omega)
      _ < (n - k) * n.descFactorial k := Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by omega)
      _ = n.descFactorial (k + 1) := (Nat.descFactorial_succ n k).symm

private lemma bergmanMonomialNormSq_mul_factorial_div_sq_le {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    Complex.bergmanMonomialNormSq (2 * (p : ℝ) - 2) m *
        (((m + p).factorial : ℝ) / (m.factorial : ℝ)) ^ 2 ≤
      ((2 * p - 1).factorial : ℝ) * (m + p : ℝ) := by
  rw [Complex.bergmanMonomialNormSq_def]
  have hG1 : Real.Gamma (2 * (p : ℝ) - 2 + 2) = ((2 * p - 1).factorial : ℝ) := by
    rw [show 2 * (p : ℝ) - 2 + 2 = ((2 * p - 1 : ℕ) : ℝ) + 1 by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring,
      Real.Gamma_nat_eq_factorial]
  have hG2 : Real.Gamma ((m : ℝ) + (2 * (p : ℝ) - 2) + 2) = ((m + 2 * p - 1).factorial : ℝ) := by
    rw [show (m : ℝ) + (2 * (p : ℝ) - 2) + 2 = ((m + 2 * p - 1 : ℕ) : ℝ) + 1 by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring,
      Real.Gamma_nat_eq_factorial]
  have hfac1 : m.factorial * (m + p - 1).descFactorial (p - 1) = (m + p - 1).factorial := by
    simpa [show m + p - 1 - (p - 1) = m by omega] using
      Nat.factorial_mul_descFactorial (n := m + p - 1) (k := p - 1) (by omega)
  have hfac2 : (m + p).factorial * (m + 2 * p - 1).descFactorial (p - 1) =
      (m + 2 * p - 1).factorial := by
    simpa [show m + 2 * p - 1 - (p - 1) = m + p by omega] using
      Nat.factorial_mul_descFactorial (n := m + 2 * p - 1) (k := p - 1) (by omega)
  have hreal_sq : ((m + p).factorial : ℝ) ^ 2 ≤
      ((m : ℝ) + p) * (m.factorial : ℝ) * ((m + 2 * p - 1).factorial : ℝ) := by
    exact_mod_cast (show (m + p).factorial ^ 2 ≤
        (m + p) * m.factorial * (m + 2 * p - 1).factorial by
      calc (m + p).factorial ^ 2 = (m + p) * ((m + p - 1).factorial * (m + p).factorial) := by
            rw [sq, ← Nat.mul_factorial_pred (by omega)]; ring
        _ = (m + p) * (m.factorial * (m + p).factorial * (m + p - 1).descFactorial (p - 1)) := by
            rw [← hfac1]; ring
        _ ≤ (m + p) * (m.factorial * (m + p).factorial * (m + 2 * p - 1).descFactorial (p - 1)) :=
            Nat.mul_le_mul_left _
              (Nat.mul_le_mul_left _ (descFactorial_le_descFactorial (by omega)))
        _ = (m + p) * m.factorial * (m + 2 * p - 1).factorial := by rw [← hfac2]; ring)
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm2p_ne : ((m + 2 * p - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden_pos : 0 < (m.factorial : ℝ) * ((m + 2 * p - 1).factorial : ℝ) := by positivity
  rw [hG1, hG2, div_pow, show ((m.factorial : ℝ) * ((2 * p - 1).factorial : ℝ) /
      ((m + 2 * p - 1).factorial : ℝ)) * (((m + p).factorial : ℝ) ^ 2 / (m.factorial : ℝ) ^ 2) =
      ((2 * p - 1).factorial : ℝ) * ((m + p).factorial : ℝ) ^ 2 /
        ((m.factorial : ℝ) * ((m + 2 * p - 1).factorial : ℝ)) by
      field_simp [hm_ne, hm2p_ne], div_le_iff₀ hden_pos]
  exact (mul_le_mul_of_nonneg_left hreal_sq (Nat.cast_nonneg _)).trans_eq (by ring)

private def grunskyWeightSeq (m : ℕ) (w : ℂ) (j : ℕ) : ℂ :=
  if m ≤ j then (j.factorial : ℂ) / ((j - m).factorial : ℂ) * w ^ (j - m) else 0

private lemma grunskyWeightSeq_of_lt {m j : ℕ} (w : ℂ) (hj : j + 1 < m) :
    grunskyWeightSeq m w (j + 1) = 0 := by
  dsimp only [grunskyWeightSeq]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)

private lemma grunskyWeightSeq_add {m : ℕ} (w : ℂ) (n : ℕ) :
    grunskyWeightSeq m w (n + m) = ((n + m).factorial : ℂ) / (n.factorial : ℂ) * w ^ n := by
  dsimp only [grunskyWeightSeq]; rw [ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel]

private lemma hasSum_grunskyWeightSeq {m : ℕ} (hm : 1 ≤ m) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    HasSum (fun j : ℕ ↦ ‖grunskyWeightSeq m w (j + 1)‖ ^ 2 / ((j + 1 : ℕ) : ℝ))
      (-(Complex.higherSchwarzian Complex.koebeFun m m (‖w‖ : ℂ)).re) := by
  have hdiag := Complex.hasSum_grunsky_koebe_diagonal hm ⟨norm_nonneg w, mem_ball_zero_iff.mp hw⟩
  rw [← hasSum_nat_add_iff' (m - 1)]
  have hfin : ∑ j ∈ Finset.range (m - 1),
      ‖grunskyWeightSeq m w (j + 1)‖ ^ 2 / ((j + 1 : ℕ) : ℝ) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [grunskyWeightSeq_of_lt w (by have := Finset.mem_range.mp hj; omega)]; simp
  rw [hfin, sub_zero]
  refine hdiag.congr_fun fun n ↦ ?_
  rw [show n + (m - 1) + 1 = n + m by omega, grunskyWeightSeq_add]
  simp only [norm_mul, norm_div, Complex.norm_natCast, norm_pow, div_pow, mul_pow]
  rw [show (‖w‖ ^ n) ^ 2 = (‖w‖ ^ 2) ^ n by rw [← pow_mul, ← pow_mul, mul_comm n 2], Nat.cast_add]
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm_ne : ((n : ℝ) + m) ≠ 0 := by have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; linarith
  field_simp [hn_ne, hm_ne]

private lemma summable_grunskyWeightSeq {m : ℕ} (hm : 1 ≤ m) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Summable (fun j : ℕ ↦ ‖grunskyWeightSeq m w (j + 1)‖ ^ 2 / ((j + 1 : ℕ) : ℝ)) :=
  (hasSum_grunskyWeightSeq hm hw).summable

private lemma tsum_grunskyWeightSeq_le {m : ℕ} (hm : 1 ≤ m) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (∑' j : ℕ, ‖grunskyWeightSeq m w (j + 1)‖ ^ 2 / ((j + 1 : ℕ) : ℝ)) ≤
      ((2 * m - 1).factorial : ℝ) / (1 - ‖w‖ ^ 2) ^ (2 * m) := by
  rw [(hasSum_grunskyWeightSeq hm hw).tsum_eq]
  have hw_ball : (‖w‖ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (norm_nonneg w)]; exact mem_ball_zero_iff.mp hw
  have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]
  have hre : -(Complex.higherSchwarzian Complex.koebeFun m m (‖w‖ : ℂ)).re ≤
      ‖Complex.higherSchwarzian Complex.koebeFun m m (‖w‖ : ℂ)‖ := by
    simpa [Complex.neg_re, norm_neg] using
      Complex.re_le_norm (-Complex.higherSchwarzian Complex.koebeFun m m (‖w‖ : ℂ))
  have hk := koebe_higherSchwarzian_norm_le hm le_rfl hw_ball
  have hnorm_eq : ‖1 - (‖w‖ : ℂ) ^ 2‖ = 1 - ‖w‖ ^ 2 := by
    rw [show (1 : ℂ) - (‖w‖ : ℂ) ^ 2 = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg h1w_pos.le]
  rw [hnorm_eq, show m + m - 1 = 2 * m - 1 by omega, show m + m = 2 * m by omega] at hk
  exact hre.trans hk

private lemma tsum_grunskyWeightSeq_mul {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    {q : ℕ} (hq : 1 ≤ q) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {m : ℕ} (hm : 1 ≤ m) :
    (∑' n : ℕ, Complex.grunskyMatrixCoeff f (n + q) m *
        ((n + q).factorial / (n.factorial : ℂ)) * w ^ n) =
      ∑' j : ℕ, Complex.grunskyMatrixCoeff f (j + 1) m * grunskyWeightSeq q w (j + 1) := by
  have hx := summable_grunskyWeightSeq hq hw
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hs : Summable (fun j : ℕ ↦
      Complex.grunskyMatrixCoeff f (j + 1) m * grunskyWeightSeq q w (j + 1)) := by
    rw [← hm1]; exact Complex.summable_grunskyMatrixCoeff_mul hf hx (m - 1)
  have h0 : ∑ j ∈ Finset.range (q - 1),
      Complex.grunskyMatrixCoeff f (j + 1) m * grunskyWeightSeq q w (j + 1) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [grunskyWeightSeq_of_lt w (by have := Finset.mem_range.mp hj; omega), mul_zero]
  have hhas := (hasSum_nat_add_iff' (q - 1)).mpr hs.hasSum
  rw [h0, sub_zero] at hhas
  refine (hhas.congr_fun fun n ↦ ?_).tsum_eq
  rw [show n + (q - 1) + 1 = n + q by omega, grunskyWeightSeq_add, mul_assoc]

/-! ### Lemma `\ref{d-l}` and Koebe diagonal series (`Section 3`) -/

private lemma differentiableOn_higherSchwarzianGen_left {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    (p q : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun z ↦ Complex.higherSchwarzianGen f p q z w) (ball (0 : ℂ) 1) :=
  fun z hz ↦ (((Complex.analyticOnNhd_higherSchwarzianGen hf p q (z, w) ⟨hz, hw⟩).comp₂
    analyticAt_id analyticAt_const).differentiableAt).differentiableWithinAt

private lemma taylorCoeff_higherSchwarzianGen {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    (p q : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (k : ℕ) :
    (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun z ↦ Complex.higherSchwarzianGen f p q z w) 0 =
      ((k + p).factorial / (k.factorial : ℂ)) *
        (∑' n : ℕ, Complex.grunskyMatrixCoeff f (n + q) (k + p) *
          ((n + q).factorial / (n.factorial : ℂ)) * w ^ n) := by
  let c : ℕ → ℂ := fun j ↦ ((j + p).factorial / (j.factorial : ℂ)) *
    (∑' n : ℕ, Complex.grunskyMatrixCoeff f (n + q) (j + p) *
      ((n + q).factorial / (n.factorial : ℂ)) * w ^ n)
  have hs_half := Complex.hasSum_higherSchwarzianGen hf p q
    (by norm_num [mem_ball_zero_iff] : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1) hw
  have hlt : ∀ᶠ j in atTop, ‖c j * (1 / 2 : ℂ) ^ j‖ < 1 :=
    (hs_half.summable.tendsto_atTop_zero.norm).eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlt
  have hc_sum : Summable (fun j : ℕ ↦ ‖c j‖ * (1 / 4 : ℝ) ^ j) := by
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        (add_left_injective N))
    have hbd : ‖c (j + N)‖ * (1 / 2 : ℝ) ^ (j + N) ≤ 1 := by
      simpa [norm_mul, norm_pow] using (hN (j + N) (Nat.le_add_left N j)).le
    rw [show (1 / 4 : ℝ) ^ (j + N) = (1 / 2 : ℝ) ^ (j + N) * (1 / 2 : ℝ) ^ (j + N) by
      rw [← mul_pow]; norm_num, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hbd
  have heq_nhds : (fun z : ℂ ↦ ∑' j : ℕ, c j * z ^ j) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ Complex.higherSchwarzianGen f p q z w := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))]
      with z hz
    exact (Complex.hasSum_higherSchwarzianGen hf p q
      (ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1) hz) hw).tsum_eq
  have hs := Complex.hasSum_iteratedDeriv_of_summable_norm (F := fun j z ↦ c j * z ^ j) hc_sum
    (fun j ↦ (differentiableOn_const (c j)).mul (differentiableOn_pow j)) isOpen_ball
    (fun j z hz ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le j) (norm_nonneg _))
    k (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))
  rw [heq_nhds.iteratedDeriv_eq k] at hs
  have hs' : HasSum (fun j : ℕ ↦ if j = k then c k * (k.factorial : ℂ) else 0)
      (iteratedDeriv k (fun z ↦ Complex.higherSchwarzianGen f p q z w) 0) :=
    hs.congr_fun fun j ↦ by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      by_cases hjk : j = k <;> simp [hjk, Ne.symm]
  rw [hs'.unique (hasSum_ite_eq k (c k * (k.factorial : ℂ))), mul_comm (c k), ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

/-- Sharp slice $A_{2p-2}^2$ estimate for the two-variable higher-order Schwarzian derivative
`G_f^{[p,q]}(\cdot, w)` (`Section 3`, underlying `Lemma \ref{d-l}`): for `1 ≤ p, q`,
`f ∈ S`, and `w ∈ Δ`,
`∫⁻ z, ‖G_f^{[p,q]}(z, w)‖ₑ^2 dA_{2p-2}(z) ≤ (2p - 1)! (2q - 1)! / (1 - |w|^2)^{2q}`. -/
theorem lemma_d_l_sharp {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : Complex.IsSchlicht f) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∫⁻ z, ‖Complex.higherSchwarzianGen f p q z w‖ₑ ^ 2
        ∂Complex.normalizedWeightedDiskAreaMeasure (2 * (p : ℝ) - 2) ≤
      ENNReal.ofReal
        (((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ) / (1 - ‖w‖ ^ 2) ^ (2 * q)) := by
  have hγ : -1 < 2 * (p : ℝ) - 2 := by
    have : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp; linarith
  rw [Complex.lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_eq_tsum hγ
    (differentiableOn_higherSchwarzianGen_left hf p q hw)]
  have hx := summable_grunskyWeightSeq hq hw
  have hgrun := Complex.tsum_mul_norm_sq_tsum_grunskyMatrixCoeff_le hf hx
  have hgrun_sum := Complex.summable_mul_norm_sq_tsum_grunskyMatrixCoeff hf hx
  let term : ℕ → ℝ := fun k ↦ Complex.bergmanMonomialNormSq (2 * (p : ℝ) - 2) k *
    ‖(k.factorial : ℂ)⁻¹ *
      iteratedDeriv k (fun z ↦ Complex.higherSchwarzianGen f p q z w) 0‖ ^ 2
  let bound : ℕ → ℝ := fun k ↦ ((2 * p - 1).factorial : ℝ) * (((k + (p - 1) + 1 : ℕ) : ℝ) *
    ‖∑' j : ℕ, Complex.grunskyMatrixCoeff f (j + 1) (k + (p - 1) + 1) *
      grunskyWeightSeq q w (j + 1)‖ ^ 2)
  have hterm_le : ∀ k : ℕ, term k ≤ bound k := fun k ↦ by
    dsimp only [term, bound]
    rw [show k + (p - 1) + 1 = k + p by omega, taylorCoeff_higherSchwarzianGen hf p q hw k,
      norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, mul_pow, ← mul_assoc,
      tsum_grunskyWeightSeq_mul hf hq hw (by omega : 1 ≤ k + p)]
    refine (mul_le_mul_of_nonneg_right (bergmanMonomialNormSq_mul_factorial_div_sq_le hp k)
      (sq_nonneg _)).trans_eq ?_
    push_cast; ring
  have hbound_sum : Summable bound :=
    (hgrun_sum.comp_injective (add_left_injective (p - 1))).mul_left _
  have hterm_sum : Summable term :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Complex.bergmanMonomialNormSq_pos hγ k).le (sq_nonneg _))
      hterm_le hbound_sum
  have hshift :
      (∑' k : ℕ, ((k + (p - 1) + 1 : ℕ) : ℝ) *
          ‖∑' j : ℕ, Complex.grunskyMatrixCoeff f (j + 1) (k + (p - 1) + 1) *
            grunskyWeightSeq q w (j + 1)‖ ^ 2) ≤
        ∑' k' : ℕ, ((k' + 1 : ℕ) : ℝ) *
          ‖∑' j : ℕ, Complex.grunskyMatrixCoeff f (j + 1) (k' + 1) *
            grunskyWeightSeq q w (j + 1)‖ ^ 2 := by
    have hhas := (hasSum_nat_add_iff' (p - 1)).mpr hgrun_sum.hasSum
    have hfin_nn : 0 ≤ ∑ k' ∈ Finset.range (p - 1), ((k' + 1 : ℕ) : ℝ) *
        ‖∑' j : ℕ, Complex.grunskyMatrixCoeff f (j + 1) (k' + 1) *
          grunskyWeightSeq q w (j + 1)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith [hhas.tsum_eq]
  have htsum_bound : (∑' k : ℕ, term k) ≤
      ((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ) / (1 - ‖w‖ ^ 2) ^ (2 * q) := by
    calc (∑' k : ℕ, term k) ≤ ∑' k : ℕ, bound k := hterm_sum.tsum_le_tsum hterm_le hbound_sum
      _ = ((2 * p - 1).factorial : ℝ) * ∑' k : ℕ, ((k + (p - 1) + 1 : ℕ) : ℝ) *
            ‖∑' j : ℕ, Complex.grunskyMatrixCoeff f (j + 1) (k + (p - 1) + 1) *
              grunskyWeightSeq q w (j + 1)‖ ^ 2 := tsum_mul_left
      _ ≤ ((2 * p - 1).factorial : ℝ) *
            ∑' j : ℕ, ‖grunskyWeightSeq q w (j + 1)‖ ^ 2 / ((j + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (hshift.trans hgrun) (Nat.cast_nonneg _)
      _ ≤ ((2 * p - 1).factorial : ℝ) *
            (((2 * q - 1).factorial : ℝ) / (1 - ‖w‖ ^ 2) ^ (2 * q)) :=
          mul_le_mul_of_nonneg_left (tsum_grunskyWeightSeq_le hq hw) (Nat.cast_nonneg _)
      _ = ((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ) / (1 - ‖w‖ ^ 2) ^ (2 * q) := by
          ring
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ mul_nonneg (Complex.bergmanMonomialNormSq_pos hγ k).le (sq_nonneg _)) hterm_sum]
  exact ENNReal.ofReal_le_ofReal htsum_bound

/-- **Lemma (`\ref{d-l}`)**: for `1 ≤ p, q`, `f ∈ S`, and `w ∈ Δ`, the slice function
`z ↦ G_f^{[p,q]}(z, w)` belongs to `A_{2p}^2(Δ)` with squared norm at most
`(2p - 1)! (2q - 1)! / (1 - |w|^2)^{2q}`. (Note: source line 344 contains a stray unused
parameter `α > -1` in the statement, which is omitted here.) -/
theorem lemma_d_l {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∫⁻ z, ‖Complex.higherSchwarzianGen f p q z w‖ₑ ^ 2
        ∂Complex.normalizedWeightedDiskAreaMeasure (2 * (p : ℝ)) ≤
      ENNReal.ofReal
        (((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ) / (1 - ‖w‖ ^ 2) ^ (2 * q)) := by
  have hγ : -1 < 2 * (p : ℝ) - 2 := by
    have : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp; linarith
  exact (Complex.lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_mono hγ (by linarith)
    (differentiableOn_higherSchwarzianGen_left hf p q hw)).trans (lemma_d_l_sharp hp hq hf hw)

/-- Explicit series identity for the Koebe diagonal power series (`Section 3`, `\ref{d-l}`):
for `1 ≤ q` and `r ∈ [0, 1)`,
`∑' n, ((n + q)!^2 / ((n + q) * (n!)^2)) * (r^2)^n = -Re(S_κ^{[q,q]}(r))`. -/
theorem donairePqSeries_identity {q : ℕ} (hq : 1 ≤ q) :
    ∀ r ∈ Set.Ico (0 : ℝ) 1,
      (∑' n : ℕ, ((n + q).factorial : ℝ) ^ 2 /
          ((n + q : ℝ) * (n.factorial : ℝ) ^ 2) * (r ^ 2) ^ n) =
        -(Complex.higherSchwarzian Complex.koebeFun q q (r : ℂ)).re :=
  fun _ hr ↦ (Complex.hasSum_grunsky_koebe_diagonal hq hr).tsum_eq

/-! ### Donaire's multiplier theorem (`\ref{th-d}`) and Shimorin's theorem (`\ref{th-sh}`) -/

private lemma ae_mem_ball_weightedDisk (α : ℝ) :
    ∀ᵐ z ∂Complex.normalizedWeightedDiskAreaMeasure α, z ∈ ball (0 : ℂ) 1 := by
  rw [Complex.normalizedWeightedDiskAreaMeasure_def,
    ae_withDensity_iff (Complex.measurable_normalizedWeightedDiskAreaDensity α)]
  exact Eventually.of_forall fun z hz ↦ by
    by_contra hnot; exact hz (Complex.normalizedWeightedDiskAreaDensity_of_notMem α hnot)

private lemma lintegral_higherSchwarzian_mul_le {α : ℝ} (hα : -1 < α) {p q : ℕ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    (φ : Complex.NormalizedWeightedBergmanSpace 2 α) :
    ∫⁻ z, ‖Complex.higherSchwarzian f p q z * φ z‖ₑ ^ 2
        ∂Complex.normalizedWeightedDiskAreaMeasure (α + 2 * (p : ℝ) + 2 * (q : ℝ)) ≤
      ENNReal.ofReal
        (((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ) *
          ((α + 2 * (q : ℝ) + 1) / (α + 1)) * ‖φ‖ ^ 2) := by
  let γ : ℝ := 2 * (p : ℝ) - 2
  let δ : ℝ := α + 2 * (q : ℝ)
  have hγ : -1 < γ := by have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; dsimp only [γ]; linarith
  have hδ : -1 < δ := by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; dsimp only [δ]; linarith
  let H : ℂ → ℂ → ℂ := fun z w ↦ Complex.higherSchwarzianGen f p q z w * φ w
  have hH : AnalyticOnNhd ℂ (Function.uncurry H) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) :=
    fun r hr ↦ (Complex.analyticOnNhd_higherSchwarzianGen hf p q r hr).mul
      ((φ.differentiableOn.analyticOnNhd isOpen_ball r.2 hr.2).comp analyticAt_snd)
  have hdiag := Complex.lintegral_norm_sq_diag_le_double_lintegral hγ hδ hH
  rw [show γ + δ + 2 = α + 2 * (p : ℝ) + 2 * (q : ℝ) by dsimp only [γ, δ]; ring] at hdiag
  have hdiag' := (lintegral_congr fun z ↦ show ‖Complex.higherSchwarzian f p q z * φ z‖ₑ ^ 2 =
      ‖H z z‖ₑ ^ 2 by dsimp only [H]; rw [Complex.higherSchwarzian_def]).trans_le hdiag
  let M : ℝ := ((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ)
  have hM_nn : 0 ≤ M := by positivity
  let G : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (1 / (1 - ‖w‖ ^ 2) ^ (2 * q)) * ‖φ w‖ₑ ^ 2
  have hinner : ∀ᵐ w ∂Complex.normalizedWeightedDiskAreaMeasure δ,
      (∫⁻ z, ‖H z w‖ₑ ^ 2 ∂Complex.normalizedWeightedDiskAreaMeasure γ) ≤
        ENNReal.ofReal M * G w := by
    refine (ae_mem_ball_weightedDisk δ).mono fun w hw ↦ ?_
    have hcongr : (fun z ↦ ‖H z w‖ₑ ^ 2) =
        fun z ↦ ‖φ w‖ₑ ^ 2 * ‖Complex.higherSchwarzianGen f p q z w‖ₑ ^ 2 := by
      ext z; dsimp only [H]; rw [eNorm_mul, mul_pow, mul_comm]
    rw [hcongr, lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
    refine (mul_le_mul_of_nonneg_left (lemma_d_l_sharp hp hq hf hw) zero_le).trans_eq ?_
    dsimp only [G]; rw [div_eq_mul_inv, ENNReal.ofReal_mul hM_nn, one_div]; ring
  have hG_meas : Measurable G :=
    (ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.div ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const
        (2 * q)))).mul (φ.measurable.eNorm.pow_const 2)
  have hα1 : 0 < α + 1 := by linarith
  let R : ℝ := (α + 2 * (q : ℝ) + 1) / (α + 1)
  have hR_nn : 0 ≤ R := (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) q]) hα1).le
  have houter :
      (∫⁻ w, G w ∂Complex.normalizedWeightedDiskAreaMeasure δ) =
        ENNReal.ofReal R * ENNReal.ofReal (‖φ‖ ^ 2) := by
    rw [Complex.normalizedWeightedDiskAreaMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _
        (Complex.measurable_normalizedWeightedDiskAreaDensity δ) hG_meas]
    have hpt : ∀ w : ℂ, (Complex.normalizedWeightedDiskAreaDensity δ * G) w =
        ENNReal.ofReal R * (Complex.normalizedWeightedDiskAreaDensity α w * ‖φ w‖ₑ ^ 2) := by
      intro w; dsimp only [Pi.mul_apply]
      by_cases hw : w ∈ ball (0 : ℂ) 1
      · have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]
        have hpow : (1 - ‖w‖ ^ 2) ^ δ = (1 - ‖w‖ ^ 2) ^ α * (1 - ‖w‖ ^ 2) ^ (2 * q) := by
          dsimp only [δ]
          rw [Real.rpow_add h1w, show (2 : ℝ) * (q : ℝ) = ((2 * q : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]
        have hdens :
            (δ + 1) / Real.pi * (1 - ‖w‖ ^ 2) ^ δ * (1 / (1 - ‖w‖ ^ 2) ^ (2 * q)) =
              R * ((α + 1) / Real.pi * (1 - ‖w‖ ^ 2) ^ α) := by
          dsimp only [R, δ]; rw [hpow]
          field_simp [hα1.ne', Real.pi_ne_zero, pow_ne_zero (2 * q) h1w.ne']
        rw [Complex.normalizedWeightedDiskAreaDensity_of_mem δ hw,
          Complex.normalizedWeightedDiskAreaDensity_of_mem α hw]
        dsimp only [G]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (by linarith) Real.pi_pos.le)
            (Real.rpow_nonneg h1w.le _)), hdens, ENNReal.ofReal_mul hR_nn, mul_assoc]
      · rw [Complex.normalizedWeightedDiskAreaDensity_of_notMem δ hw,
          Complex.normalizedWeightedDiskAreaDensity_of_notMem α hw, zero_mul, zero_mul, mul_zero]
    rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hl := Complex.NormalizedWeightedBergmanSpace.lintegral_enorm_rpow_eq_ofReal_norm_rpow
      zero_lt_two φ
    simp only [ENNReal.rpow_two, Real.rpow_two] at hl
    rw [← hl, Complex.normalizedWeightedDiskAreaMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _
        (Complex.measurable_normalizedWeightedDiskAreaDensity α) (φ.measurable.eNorm.pow_const 2)]
    rfl
  refine hdiag'.trans ((lintegral_mono_ae hinner).trans_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, houter, ← ENNReal.ofReal_mul hR_nn,
    ← ENNReal.ofReal_mul hM_nn]
  congr 1; dsimp only [M]; ring

private lemma lintegral_higherSchwarzian_mul_le_all {α : ℝ} (hα : -1 < α) {p q : ℕ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    (φ : Complex.NormalizedWeightedBergmanSpace 2 α) :
    ∫⁻ z, ‖Complex.higherSchwarzian f p q z * φ z‖ₑ ^ 2
        ∂Complex.normalizedWeightedDiskAreaMeasure (α + 2 * (p : ℝ) + 2 * (q : ℝ)) ≤
      ENNReal.ofReal
        (((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ) *
          ((α + 2 * (min p q : ℝ) + 1) / (α + 1)) * ‖φ‖ ^ 2) := by
  by_cases hpq : q ≤ p
  · rw [min_eq_right (Nat.cast_le.mpr hpq)]
    exact lintegral_higherSchwarzian_mul_le hα hp hq hf φ
  · rw [min_eq_left (Nat.cast_le.mpr (by omega : p ≤ q))]
    have hcongr :
        (∫⁻ z, ‖Complex.higherSchwarzian f p q z * φ z‖ₑ ^ 2
            ∂Complex.normalizedWeightedDiskAreaMeasure (α + 2 * (p : ℝ) + 2 * (q : ℝ))) =
          ∫⁻ z, ‖Complex.higherSchwarzian f q p z * φ z‖ₑ ^ 2
            ∂Complex.normalizedWeightedDiskAreaMeasure (α + 2 * (q : ℝ) + 2 * (p : ℝ)) := by
      rw [show α + 2 * (p : ℝ) + 2 * (q : ℝ) = α + 2 * (q : ℝ) + 2 * (p : ℝ) by ring]
      refine lintegral_congr_ae ((ae_mem_ball_weightedDisk _).mono fun z hz ↦ ?_)
      dsimp only; rw [Complex.higherSchwarzian_comm hf p q hz]
    rw [hcongr]
    refine (lintegral_higherSchwarzian_mul_le hα hq hp hf φ).trans_eq ?_
    rw [mul_comm (((2 * q - 1).factorial : ℝ))]

private lemma donaireConstant_nonneg {α : ℝ} (hα : -1 < α) (p q : ℕ) :
    0 ≤ ((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ) *
      ((α + 2 * (min p q : ℝ) + 1) / (α + 1)) := by
  have hm : (0 : ℝ) ≤ min (p : ℝ) (q : ℝ) := le_min (Nat.cast_nonneg p) (Nat.cast_nonneg q)
  have h1 : 0 < α + 1 := by linarith
  have h2 : 0 ≤ α + 2 * min (p : ℝ) (q : ℝ) + 1 := by linarith
  positivity

/-- **Donaire's multiplier theorem (`Theorem \ref{th-d}`)** (membership): for `-1 < α`,
`1 ≤ p, q`, and `f ∈ S`, the higher-order Schwarzian `S_f^{[p,q]}` is a bounded multiplier from
`A_α^2(Δ)` to `A_{α + 2p + 2q}^2(Δ)`. -/
theorem isBergmanMultiplier_higherSchwarzian {α : ℝ} (hα : -1 < α) {p q : ℕ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    Complex.IsBergmanMultiplier α (α + 2 * (p : ℝ) + 2 * (q : ℝ))
      (Complex.higherSchwarzian f p q) := by
  let D : ℝ := ((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ) *
    ((α + 2 * (min p q : ℝ) + 1) / (α + 1))
  rw [Complex.isBergmanMultiplier_def]
  refine ⟨Complex.differentiableOn_higherSchwarzian hf p q, Real.sqrt D, Real.sqrt_nonneg _,
    fun φ ↦ (lintegral_higherSchwarzian_mul_le_all hα hp hq hf φ).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (donaireConstant_nonneg hα p q)])⟩

/-- **Donaire's multiplier theorem (`Theorem \ref{th-d}`)** (norm bound): for `-1 < α`,
`1 ≤ p, q`, and `f ∈ S`,
`‖S_f^{[p,q]}‖_{M_{α, α + 2p + 2q}}^2 ≤ (2p - 1)! (2q - 1)! * (α + 2 min{p,q} + 1) / (α + 1)`. -/
theorem theorem_th_d {α : ℝ} (hα : -1 < α) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : Complex.IsSchlicht f) :
    Complex.bergmanMultiplierNorm α (α + 2 * (p : ℝ) + 2 * (q : ℝ))
        (Complex.higherSchwarzian f p q) ^ 2 ≤
      ((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ) *
        ((α + 2 * (min p q : ℝ) + 1) / (α + 1)) := by
  let D : ℝ := ((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ) *
    ((α + 2 * (min p q : ℝ) + 1) / (α + 1))
  have hD_nn := donaireConstant_nonneg hα p q
  have hnorm : Complex.bergmanMultiplierNorm α (α + 2 * (p : ℝ) + 2 * (q : ℝ))
      (Complex.higherSchwarzian f p q) ≤ Real.sqrt D :=
    Complex.bergmanMultiplierNorm_le_of_forall (Real.sqrt_nonneg _) fun φ ↦
      (lintegral_higherSchwarzian_mul_le_all hα hp hq hf φ).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hD_nn])
  exact (pow_le_pow_left₀ (Complex.bergmanMultiplierNorm_nonneg _ _ _) hnorm 2).trans_eq
    (Real.sq_sqrt hD_nn)

private lemma lintegral_const_mul_sq {α : ℝ} (β : ℝ) (c : ℂ) (g : ℂ → ℂ)
    (φ : Complex.NormalizedWeightedBergmanSpace 2 α) :
    (∫⁻ z, ‖c * g z * φ z‖ₑ ^ 2 ∂Complex.normalizedWeightedDiskAreaMeasure β) =
      ENNReal.ofReal (‖c‖ ^ 2) *
        ∫⁻ z, ‖g z * φ z‖ₑ ^ 2 ∂Complex.normalizedWeightedDiskAreaMeasure β := by
  have heq : (fun z ↦ ‖c * g z * φ z‖ₑ ^ 2) = fun z ↦ ‖c‖ₑ ^ 2 * ‖g z * φ z‖ₑ ^ 2 := by
    ext z; rw [mul_assoc, eNorm_mul, mul_pow]
  rw [heq, lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top), ← ofReal_norm,
    ENNReal.ofReal_pow (norm_nonneg c) 2]

/-- **Shimorin's multiplier theorem (`Theorem \ref{th-sh}`)** (membership): for `-1 < α` and
`f ∈ S`, the classical Schwarzian derivative `S_f` is a bounded multiplier from `A_α^2(Δ)` to
`A_{α+4}^2(Δ)`. -/
theorem isBergmanMultiplier_schwarzian {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : Complex.IsSchlicht f) :
    Complex.IsBergmanMultiplier α (α + 4) (TauCeti.schwarzian f) := by
  have hm := isBergmanMultiplier_higherSchwarzian hα (p := 1) (q := 1) le_rfl le_rfl hf
  rw [show α + 2 * ((1 : ℕ) : ℝ) + 2 * ((1 : ℕ) : ℝ) = α + 4 by push_cast; ring,
    Complex.isBergmanMultiplier_def] at hm
  rcases hm with ⟨hg, C, hC, hfor⟩
  have hscaled : Complex.IsBergmanMultiplier α (α + 4)
      (fun z ↦ (6 : ℂ) * Complex.higherSchwarzian f 1 1 z) := by
    rw [Complex.isBergmanMultiplier_def]
    refine ⟨hg.const_mul (6 : ℂ), 6 * C, by positivity, fun φ ↦ ?_⟩
    rw [lintegral_const_mul_sq, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (hfor φ) zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, mul_assoc]
  exact hscaled.congr fun z hz ↦ by dsimp only; rw [higherSchwarzian_one_one hf hz]; ring

/-- Squared multiplier norm bound for the classical Schwarzian derivative (`Theorem \ref{th-sh}`
squared form): for `-1 < α` and `f ∈ S`,
`‖S_f‖_{M_{α, α+4}}^2 ≤ 36 * (α + 3) / (α + 1)`. -/
theorem theorem_th_sh_sq {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    Complex.bergmanMultiplierNorm α (α + 4) (TauCeti.schwarzian f) ^ 2 ≤
      36 * ((α + 3) / (α + 1)) := by
  have hthd := theorem_th_d hα (p := 1) (q := 1) le_rfl le_rfl hf
  norm_num at hthd
  rw [show α + 2 + 2 = α + 4 by ring, show α + 2 + 1 = α + 3 by ring] at hthd
  have heq : EqOn (TauCeti.schwarzian f) (fun z ↦ (6 : ℂ) * Complex.higherSchwarzian f 1 1 z)
      (ball (0 : ℂ) 1) := fun z hz ↦ by dsimp only; rw [higherSchwarzian_one_one hf hz]; ring
  rw [Complex.bergmanMultiplierNorm_congr heq]
  have hscale :
      Complex.bergmanMultiplierNorm α (α + 4) (fun z ↦ (6 : ℂ) * Complex.higherSchwarzian f 1 1 z) ≤
        6 * Complex.bergmanMultiplierNorm α (α + 4) (Complex.higherSchwarzian f 1 1) := by
    refine Complex.bergmanMultiplierNorm_le_of_forall
      (mul_nonneg (by norm_num) (Complex.bergmanMultiplierNorm_nonneg _ _ _)) fun φ ↦ ?_
    have hhs := isBergmanMultiplier_higherSchwarzian hα (p := 1) (q := 1) le_rfl le_rfl hf
    rw [show α + 2 * ((1 : ℕ) : ℝ) + 2 * ((1 : ℕ) : ℝ) = α + 4 by push_cast; ring] at hhs
    rw [lintegral_const_mul_sq, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (Complex.lintegral_mul_le_bergmanMultiplierNorm hhs φ)
      zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, mul_assoc]
  have hsq := pow_le_pow_left₀ (Complex.bergmanMultiplierNorm_nonneg _ _ _) hscale 2
  rw [mul_pow, show (6 : ℝ) ^ 2 = 36 by norm_num] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_left hthd (by norm_num))

/-- **Shimorin's multiplier theorem (`Theorem \ref{th-sh}`)**: for `-1 < α` and `f ∈ S`,
`‖S_f‖_{M_{α, α+4}} ≤ 36 * (α + 3) / (α + 1)`. -/
theorem theorem_th_sh {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    Complex.bergmanMultiplierNorm α (α + 4) (TauCeti.schwarzian f) ≤
      36 * ((α + 3) / (α + 1)) := by
  have hratio : 1 < (α + 3) / (α + 1) := (one_lt_div (by linarith : 0 < α + 1)).mpr (by linarith)
  exact le_of_sq_le_sq ((theorem_th_sh_sq hα hf).trans (le_self_pow₀ (by linarith) two_ne_zero))
    (by linarith)

/-! ### Growth-space estimate (`Proposition \ref{last-p}`) and Koebe extremality -/

/-- **Pointwise growth estimate (`Proposition \ref{last-p}`, `\eqref{jia-m}`)**: for `1 ≤ p, q`,
`f ∈ S`, and `z ∈ Δ`,
`‖S_f^{[p,q]}(z)‖ * (1 - |z|^2)^{p + q} ≤ sqrt((2p - 1)! * (2q - 1)!)`. -/
theorem norm_higherSchwarzian_mul_rpow_le {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : Complex.IsSchlicht f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖Complex.higherSchwarzian f p q z‖ * (1 - ‖z‖ ^ 2) ^ ((p : ℝ) + (q : ℝ)) ≤
      Real.sqrt (((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ)) := by
  have hx := summable_grunskyWeightSeq hq hz
  have hy := summable_grunskyWeightSeq hp hz
  have hbil := Complex.norm_tsum_grunskyMatrixCoeff_sq_le hf hx hy
  let T : ℕ → ℂ := fun m ↦ ∑' j : ℕ, Complex.grunskyMatrixCoeff f (m + 1) (j + 1) *
    grunskyWeightSeq q z (j + 1) * grunskyWeightSeq p z (m + 1)
  have hT_zero : ∀ m : ℕ, m < p - 1 → T m = 0 := fun m hm ↦ by
    dsimp only [T]; simp_rw [grunskyWeightSeq_of_lt z (by omega : m + 1 < p), mul_zero, tsum_zero]
  have hT_shift : ∀ k : ℕ,
      T (k + (p - 1)) =
        ((k + p).factorial / (k.factorial : ℂ)) *
          (∑' n : ℕ, Complex.grunskyMatrixCoeff f (n + q) (k + p) *
            ((n + q).factorial / (n.factorial : ℂ)) * z ^ n) * z ^ k := fun k ↦ by
    dsimp only [T]
    rw [show k + (p - 1) + 1 = k + p by omega]
    have hs_inner : Summable (fun j : ℕ ↦
        Complex.grunskyMatrixCoeff f (k + p) (j + 1) * grunskyWeightSeq q z (j + 1)) := by
      refine (Complex.summable_grunskyMatrixCoeff_mul hf hx (k + p - 1)).congr fun j ↦ ?_
      rw [Complex.grunskyMatrixCoeff_comm hf, show k + p - 1 + 1 = k + p by omega]
    rw [hs_inner.tsum_mul_right (grunskyWeightSeq p z (k + p))]
    have hcomm : (∑' j : ℕ, Complex.grunskyMatrixCoeff f (k + p) (j + 1) *
        grunskyWeightSeq q z (j + 1)) =
        ∑' j : ℕ, Complex.grunskyMatrixCoeff f (j + 1) (k + p) *
          grunskyWeightSeq q z (j + 1) :=
      tsum_congr fun j ↦ by rw [Complex.grunskyMatrixCoeff_comm hf]
    rw [hcomm, ← tsum_grunskyWeightSeq_mul hf hq hz (by omega : 1 ≤ k + p), grunskyWeightSeq_add]
    ring
  have hS_sum : HasSum T (Complex.higherSchwarzian f p q z) := by
    have hT_has : HasSum (fun k ↦ T (k + (p - 1))) (Complex.higherSchwarzian f p q z) :=
      (Complex.hasSum_higherSchwarzian hf p q hz).congr_fun hT_shift
    have h0 : ∑ m ∈ Finset.range (p - 1), T m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ hT_zero m (Finset.mem_range.mp hm)
    rwa [← hasSum_nat_add_iff' (p - 1), h0, sub_zero]
  rw [hS_sum.tsum_eq] at hbil
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  have hsq_le : ‖Complex.higherSchwarzian f p q z‖ ^ 2 ≤
      ((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ) / (1 - ‖z‖ ^ 2) ^ (2 * (p + q)) := by
    calc ‖Complex.higherSchwarzian f p q z‖ ^ 2
        ≤ (∑' k : ℕ, ‖grunskyWeightSeq q z (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ)) *
            (∑' n : ℕ, ‖grunskyWeightSeq p z (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) := hbil
      _ ≤ (((2 * q - 1).factorial : ℝ) / (1 - ‖z‖ ^ 2) ^ (2 * q)) *
            (((2 * p - 1).factorial : ℝ) / (1 - ‖z‖ ^ 2) ^ (2 * p)) :=
          mul_le_mul (tsum_grunskyWeightSeq_le hq hz) (tsum_grunskyWeightSeq_le hp hz)
            (tsum_nonneg fun _ ↦ by positivity) (by positivity)
      _ = ((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ) /
            (1 - ‖z‖ ^ 2) ^ (2 * (p + q)) := by
          rw [show 2 * (p + q) = 2 * q + 2 * p by ring, pow_add]; ring
  rw [show (p : ℝ) + (q : ℝ) = ((p + q : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, ← pow_mul, mul_comm (p + q) 2]
  have hmul := mul_le_mul_of_nonneg_right hsq_le (pow_nonneg h1z_pos.le (2 * (p + q)))
  rwa [div_mul_cancel₀ _ (pow_ne_zero _ h1z_pos.ne')] at hmul

/-- The higher-order Schwarzian derivative `S_f^{[p,q]}` as an element of the growth space
`Complex.DiskGrowthSpace (p + q)` for `1 ≤ p, q` and `f ∈ S`. -/
def higherSchwarzianGrowth (f : ℂ → ℂ) (hf : Complex.IsSchlicht f) {p q : ℕ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) : Complex.DiskGrowthSpace ((p : ℝ) + (q : ℝ)) :=
  Complex.DiskWeightedBanachSpace.mkOfDifferentiableOn
    (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ ((p : ℝ) + (q : ℝ)))
    (Complex.higherSchwarzian f p q)
    (Complex.differentiableOn_higherSchwarzian hf p q)
    (C := Real.sqrt (((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ)))
    fun z hz ↦ by rw [mul_comm]; exact norm_higherSchwarzian_mul_rpow_le hp hq hf hz

/-- Evaluation of `higherSchwarzianGrowth f hf hp hq` on `ball (0 : ℂ) 1`. -/
@[simp]
theorem higherSchwarzianGrowth_apply_of_mem (f : ℂ → ℂ) (hf : Complex.IsSchlicht f)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    higherSchwarzianGrowth f hf hp hq z = Complex.higherSchwarzian f p q z :=
  Complex.DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz

/-- Outside `ball (0 : ℂ) 1`, `higherSchwarzianGrowth f hf hp hq` vanishes. -/
theorem higherSchwarzianGrowth_apply_of_notMem (f : ℂ → ℂ) (hf : Complex.IsSchlicht f)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    higherSchwarzianGrowth f hf hp hq z = 0 :=
  Complex.DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_notMem _ _ _ _ hz

/-- **Proposition (`\ref{last-p}`, `\eqref{jia-m}`)**: for `1 ≤ p, q` and `f ∈ S`,
`‖S_f^{[p,q]}‖_{B_{p+q}} ≤ sqrt((2p - 1)! * (2q - 1)!)`. -/
theorem prop_last_p {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {p q : ℕ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) :
    ‖higherSchwarzianGrowth f hf hp hq‖ ≤
      Real.sqrt (((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ)) := by
  refine Complex.DiskWeightedBanachSpace.norm_le_of_forall_mem_ball _ fun z hz ↦ ?_
  rw [higherSchwarzianGrowth_apply_of_mem f hf hp hq hz, mul_comm]
  exact norm_higherSchwarzian_mul_rpow_le hp hq hf hz

private lemma koebe_higherSchwarzian_real_norm_mul {p q : ℕ} (hq : 1 ≤ q) (hpq : q ≤ p)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (1 - r ^ 2) ^ (p + q) * ‖Complex.higherSchwarzian Complex.koebeFun p q (r : ℂ)‖ =
      (p.factorial : ℝ) * r ^ (p - q) *
        ∑ d ∈ Finset.range q, koebeSchwarzianCoeff p q d * r ^ (2 * d) := by
  have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le]; exact hr1
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  rw [lemma_key_l hq hpq hr_ball, norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_natCast,
    norm_pow, Complex.norm_of_nonneg hr0.le]
  have hden : ‖1 - (r : ℂ) ^ 2‖ = 1 - r ^ 2 := by
    rw [show (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg h1r2_pos.le]
  have hsum_eq : ‖∑ d ∈ Finset.range q, (koebeSchwarzianCoeff p q d : ℂ) * (r : ℂ) ^ (2 * d)‖ =
      ∑ d ∈ Finset.range q, koebeSchwarzianCoeff p q d * r ^ (2 * d) := by
    have hcast :
        (∑ d ∈ Finset.range q, (koebeSchwarzianCoeff p q d : ℂ) * (r : ℂ) ^ (2 * d)) =
          ((∑ d ∈ Finset.range q, koebeSchwarzianCoeff p q d * r ^ (2 * d) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_of_nonneg]
    exact Finset.sum_nonneg fun d hd ↦ mul_nonneg
      (koebeSchwarzianCoeff_pos hq hpq (Finset.mem_range.mp hd)).le (pow_nonneg hr0.le _)
  rw [norm_pow, hden, hsum_eq]
  field_simp [pow_ne_zero (p + q) h1r2_pos.ne']

/-- **Extremality of the Koebe function (`Section 3`)**: for all `1 ≤ p, q`,
`‖S_κ^{[p,q]}‖_{B_{p+q}} = (p + q - 1)!`. -/
theorem koebe_higherSchwarzian_growthNorm {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ‖higherSchwarzianGrowth Complex.koebeFun Complex.isSchlicht_koebeFun hp hq‖ =
      ((p + q - 1).factorial : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine Complex.DiskWeightedBanachSpace.norm_le_of_forall_mem_ball _ fun z hz ↦ ?_
    rw [higherSchwarzianGrowth_apply_of_mem _ _ hp hq hz,
      show (p : ℝ) + (q : ℝ) = ((p + q : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
    have hle_norm : 1 - ‖z‖ ^ 2 ≤ ‖1 - z ^ 2‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (z ^ 2); rwa [norm_one, norm_pow] at h
    have hpow_le := (div_le_one (pow_pos (h1z_pos.trans_le hle_norm) (p + q))).mpr
      (pow_le_pow_left₀ h1z_pos.le hle_norm (p + q))
    calc (1 - ‖z‖ ^ 2) ^ (p + q) * ‖Complex.higherSchwarzian Complex.koebeFun p q z‖
        ≤ (1 - ‖z‖ ^ 2) ^ (p + q) * (((p + q - 1).factorial : ℝ) / ‖1 - z ^ 2‖ ^ (p + q)) :=
          mul_le_mul_of_nonneg_left (koebe_higherSchwarzian_norm_le_all hp hq hz) (by positivity)
      _ = ((p + q - 1).factorial : ℝ) * ((1 - ‖z‖ ^ 2) ^ (p + q) / ‖1 - z ^ 2‖ ^ (p + q)) := by
          ring
      _ ≤ ((p + q - 1).factorial : ℝ) := by
          simpa using mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
  · have hlower_poly : ∀ (a b : ℕ) (hb : 1 ≤ b) (hab : b ≤ a),
        Tendsto (fun r : ℝ ↦ (a.factorial : ℝ) * r ^ (a - b) *
            ∑ d ∈ Finset.range b, koebeSchwarzianCoeff a b d * r ^ (2 * d))
          (𝓝[<] (1 : ℝ)) (𝓝 (((a + b - 1).factorial : ℝ))) := by
      intro a b hb hab
      have hcont : Continuous (fun r : ℝ ↦ (a.factorial : ℝ) * r ^ (a - b) *
          ∑ d ∈ Finset.range b, koebeSchwarzianCoeff a b d * r ^ (2 * d)) :=
        (continuous_const.mul (continuous_pow (a - b))).mul
          (continuous_finsetSum (Finset.range b) fun d _ ↦
            continuous_const.mul (continuous_pow (2 * d)))
      have hval : (a.factorial : ℝ) * (1 : ℝ) ^ (a - b) *
          ∑ d ∈ Finset.range b, koebeSchwarzianCoeff a b d * (1 : ℝ) ^ (2 * d) =
          ((a + b - 1).factorial : ℝ) := by
        simp only [one_pow, mul_one, sum_koebeSchwarzianCoeff_eq hb hab]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)]
      exact hval ▸ (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r ∧ r < 1 :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
    have hr_mem : ∀ r : ℝ, 0 < r → r < 1 → (r : ℂ) ∈ ball (0 : ℂ) 1 := fun r hr0 hr1 ↦ by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le]; exact hr1
    have hpow_r : ∀ r : ℝ, (1 - r ^ 2) ^ ((p : ℝ) + (q : ℝ)) = (1 - r ^ 2) ^ (p + q) := fun r ↦ by
      rw [show (p : ℝ) + (q : ℝ) = ((p + q : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    by_cases hpq : q ≤ p
    · refine le_of_tendsto (hlower_poly p q hq hpq) (hev.mono fun r ⟨hr0, hr1⟩ ↦ ?_)
      have hle := (higherSchwarzianGrowth Complex.koebeFun Complex.isSchlicht_koebeFun
        hp hq).mul_norm_apply_le_norm (hr_mem r hr0 hr1)
      rwa [higherSchwarzianGrowth_apply_of_mem _ _ hp hq (hr_mem r hr0 hr1),
        Complex.norm_of_nonneg hr0.le, hpow_r r,
        koebe_higherSchwarzian_real_norm_mul hq hpq hr0 hr1] at hle
    · have hqp : p ≤ q := by omega
      rw [add_comm p q]
      refine le_of_tendsto (hlower_poly q p hp hqp) (hev.mono fun r ⟨hr0, hr1⟩ ↦ ?_)
      have hle := (higherSchwarzianGrowth Complex.koebeFun Complex.isSchlicht_koebeFun
        hp hq).mul_norm_apply_le_norm (hr_mem r hr0 hr1)
      rwa [higherSchwarzianGrowth_apply_of_mem _ _ hp hq (hr_mem r hr0 hr1),
        Complex.norm_of_nonneg hr0.le, hpow_r r, add_comm p q,
        Complex.higherSchwarzian_comm Complex.isSchlicht_koebeFun p q (hr_mem r hr0 hr1),
        koebe_higherSchwarzian_real_norm_mul hp hqp hr0 hr1] at hle

/-- Strict inequality `(p + q - 1)! < sqrt((2p - 1)! * (2q - 1)!)` for `1 ≤ p, q` with `p ≠ q`
(`Section 3`). -/
theorem sqrt_factorial_gt_factorial {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hne : p ≠ q) :
    ((p + q - 1).factorial : ℝ) <
      Real.sqrt (((2 * p - 1).factorial * (2 * q - 1).factorial : ℝ)) := by
  have hlt_nat : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → b < a →
      (a + b - 1).factorial ^ 2 < (2 * a - 1).factorial * (2 * b - 1).factorial := by
    intro a b ha hb hba
    have hdesc_lt := descFactorial_lt_descFactorial (m := a + b) (n := 2 * a) (k := a - b)
      (by omega) (by omega) (by omega)
    have hfac1 : (2 * b).factorial * (a + b).descFactorial (a - b) = (a + b).factorial := by
      simpa [show a + b - (a - b) = 2 * b by omega] using
        Nat.factorial_mul_descFactorial (n := a + b) (k := a - b) (by omega)
    have hfac2 : (a + b).factorial * (2 * a).descFactorial (a - b) = (2 * a).factorial := by
      simpa [show 2 * a - (a - b) = a + b by omega] using
        Nat.factorial_mul_descFactorial (n := 2 * a) (k := a - b) (by omega)
    have hsum_sq_lt : (a + b).factorial ^ 2 < (2 * a).factorial * (2 * b).factorial := by
      rw [sq]; nth_rw 2 [← hfac1]; rw [← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_left hdesc_lt (by positivity)).trans_eq
        (by rw [mul_right_comm, hfac2])
    have h4ab_lt : 4 * a * b < (a + b) ^ 2 := by have : b + 1 ≤ a := hba; nlinarith
    have hmul_lt : (a + b) ^ 2 * (a + b - 1).factorial ^ 2 <
        (a + b) ^ 2 * ((2 * a - 1).factorial * (2 * b - 1).factorial) := by
      rw [← mul_pow, Nat.mul_factorial_pred (by omega)]
      refine hsum_sq_lt.trans_le ?_
      rw [← Nat.mul_factorial_pred (n := 2 * a) (by omega),
        ← Nat.mul_factorial_pred (n := 2 * b) (by omega),
        show 2 * a * (2 * a - 1).factorial * (2 * b * (2 * b - 1).factorial) =
          4 * a * b * ((2 * a - 1).factorial * (2 * b - 1).factorial) by ring]
      exact Nat.mul_le_mul_right _ h4ab_lt.le
    exact (Nat.mul_lt_mul_left (by positivity : 0 < (a + b) ^ 2)).mp hmul_lt
  have hsq_nat : (p + q - 1).factorial ^ 2 < (2 * p - 1).factorial * (2 * q - 1).factorial := by
    rcases lt_trichotomy p q with hpq | hpq | hpq
    · rw [add_comm p q, mul_comm ((2 * p - 1).factorial)]; exact hlt_nat q p hq hp hpq
    · exact absurd hpq hne
    · exact hlt_nat p q hp hq hpq
  refine Real.lt_sqrt_of_sq_lt ?_; exact_mod_cast hsq_nat

/-- **Open question (`Section 3`)**: can the upper bound `sqrt((2p - 1)! * (2q - 1)!)` in
`Proposition \ref{last-p}` (`\eqref{jia-m}`) be sharpened to `(p + q - 1)!` for all `f ∈ S`
when `p ≠ q`? -/
def sharpHigherSchwarzianGrowthQuestion : Prop :=
  ∀ {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q), p ≠ q →
    ∀ {f : ℂ → ℂ} (hf : Complex.IsSchlicht f),
      ‖higherSchwarzianGrowth f hf hp hq‖ ≤ ((p + q - 1).factorial : ℝ)

/-- Definitional characterization of `sharpHigherSchwarzianGrowthQuestion`. -/
theorem sharpHigherSchwarzianGrowthQuestion_def :
    sharpHigherSchwarzianGrowthQuestion ↔
      ∀ {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q), p ≠ q →
        ∀ {f : ℂ → ℂ} (hf : Complex.IsSchlicht f),
          ‖higherSchwarzianGrowth f hf hp hq‖ ≤ ((p + q - 1).factorial : ℝ) := by
  rw [sharpHigherSchwarzianGrowthQuestion]

end Papers.arxiv_2604_20326
