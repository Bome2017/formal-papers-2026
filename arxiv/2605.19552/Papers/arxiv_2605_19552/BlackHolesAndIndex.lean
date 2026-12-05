module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Alexandrov, Albrecht Klemm, Boris
   Pioline, "Large Order Enumerative Geometry, Black Holes and Black Rings", arXiv:2605.19552
   (v3), https://arxiv.org/abs/2605.19552, DOI: https://doi.org/10.21468/SciPostPhys.21.5.118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2605_19552.Defs

import PaperLib.Analysis.SpecialFunctions.LogCosine
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.NumberTheory.ZetaValues

/-!
# 5D BPS Index and BMPV Black Hole Asymptotics

Formalizes Section 3 (§3.1–3.3) of `arXiv:2605.19552v3` (*Large Order Enumerative Geometry,
Black Holes and Black Rings*).

## Source correspondence

- `DTgrowthpap_v3.tex` (`arXiv:2605.19552v3`), §3.1–3.4: `\eqref{Om5Dindex}`–`\eqref{newindex-def}`,
  `\eqref{Sbh}`–`\eqref{Sbrc2}`, `\eqref{alph-pred-2j}`–`\eqref{alph-pred-j}`,
  `\eqref{expOm5}`–`\eqref{coeff-b}`, `\eqref{exprho}`–`\eqref{allp}`, `\eqref{Sbhfull}`,
  `\eqref{omkink}`, `\eqref{omkink-app}`, `\eqref{GV-gauss-new}`–`\eqref{GVtop}`.

## Formalization notes

- `\eqref{omkink-app}` (`DTgrowthpap_v3.tex`, §3.3.3): the `1/d` coefficient in `ω_kink(d)` is
  `-(3κ + 4c₂)/(16 d)`, not `-(3κ + 4c₂)/(8 d)`.
-/

public section

namespace Papers.arxiv_2605_19552

open Asymptotics Filter MeasureTheory
open scoped LaurentPolynomial Topology

/-! ### 1. 5D BPS Index from GV Invariants (§3.1) -/

/-- The Laurent unit `-T` in `ℤ[T;T⁻¹]` with inverse `-T⁻¹`. -/
@[expose] noncomputable def laurentNegT : (ℤ[T;T⁻¹])ˣ where
  val := -(LaurentPolynomial.T 1)
  inv := -(LaurentPolynomial.T (-1))
  val_inv := by
    rw [neg_mul_neg, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by
    rw [neg_mul_neg, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

/-- Value of `laurentNegT`. -/
@[simp] theorem laurentNegT_val : (laurentNegT : ℤ[T;T⁻¹]) = -(LaurentPolynomial.T 1) := rfl

/-- Value of `laurentNegT⁻¹`. -/
@[simp] theorem laurentNegT_inv_val :
    ((laurentNegT⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = -(LaurentPolynomial.T (-1)) := rfl

/-- Explicit power formula `(-T)^m = (-1)^{|m|} • T^m` in `ℤ[T;T⁻¹]`. -/
@[simp] theorem laurentNegT_zpow (m : ℤ) :
    ((laurentNegT ^ m : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) =
      (-1 : ℤ) ^ m.natAbs • LaurentPolynomial.T m := by
  have hstep : ∀ (u : ℤ[T;T⁻¹]) (s : ℤ) (_ : u = -(LaurentPolynomial.T s)) (k : ℕ),
      u ^ k = (-1 : ℤ) ^ k • LaurentPolynomial.T ((k : ℤ) * s) := by
    intro u s hs k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, hs, zsmul_eq_mul, zsmul_eq_mul, mul_neg, mul_assoc,
        ← LaurentPolynomial.T_add, pow_succ,
        show (k : ℤ) * s + s = ((k + 1 : ℕ) : ℤ) * s by push_cast; ring]; push_cast; ring
  cases m with
  | ofNat k => simpa [Int.ofNat_eq_natCast, zpow_natCast] using hstep _ 1 laurentNegT_val k
  | negSucc k =>
    have h := hstep ((laurentNegT⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) (-1) laurentNegT_inv_val (k + 1)
    rw [show ((k + 1 : ℕ) : ℤ) * (-1 : ℤ) = Int.negSucc k by omega] at h
    simpa [zpow_negSucc, Int.natAbs_negSucc] using h

private lemma single_genus_laurent_identity (g : ℕ) :
    (2 - LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ (g + 1) =
      ∑ m ∈ Finset.Icc (-((g : ℤ) + 1)) ((g : ℤ) + 1),
        (Nat.choose (2 * g + 2) (Int.toNat ((g : ℤ) + 1 - m)) : ℤ) •
          ((laurentNegT ^ m : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) := by
  have hbase : (2 - LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) =
      ((laurentNegT⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) * ((laurentNegT : ℤ[T;T⁻¹]) + 1) ^ 2 := by
    have hT0 : (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) * LaurentPolynomial.T 1 = 1 := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    have hT2 : (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) * (LaurentPolynomial.T 1) ^ 2 =
        LaurentPolynomial.T 1 := by rw [sq, ← mul_assoc, hT0, one_mul]
    rw [laurentNegT_val, laurentNegT_inv_val]; linear_combination hT2 - 2 * hT0
  rw [hbase, mul_pow, ← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast, ← zpow_neg,
    ← pow_mul, show 2 * (g + 1) = 2 * g + 2 by ring, add_pow]
  simp only [one_pow, mul_one, Finset.mul_sum]
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - ((g : ℤ) + 1))
    (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega))
    (fun _ _ _ _ h ↦ by omega) (fun m hm ↦ ⟨Int.toNat (m + ((g : ℤ) + 1)),
      Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
      by rw [Finset.mem_Icc] at hm; omega⟩) (fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk; set m : ℤ := (k : ℤ) - ((g : ℤ) + 1)
  have hch : Nat.choose (2 * g + 2) k = Nat.choose (2 * g + 2) (Int.toNat ((g : ℤ) + 1 - m)) := by
    rw [← Nat.choose_symm (by omega), show 2 * g + 2 - k = Int.toNat ((g : ℤ) + 1 - m) by omega]
  have hpow : ((laurentNegT ^ (-((g + 1 : ℕ) : ℤ)) : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) *
      ((laurentNegT : ℤ[T;T⁻¹]) ^ k) = ((laurentNegT ^ m : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast laurentNegT k, ← Units.val_mul,
      ← zpow_add laurentNegT, show (-((g + 1 : ℕ) : ℤ)) + (k : ℤ) = m by omega]
  rw [← hch, ← mul_assoc, hpow, zsmul_eq_mul, Int.cast_natCast, mul_comm]

/-- Laurent polynomial generating identity `\eqref{Om5Dindex}` for `Ω_{5D}(d, m)` in `ℤ[T;T⁻¹]`. -/
theorem omega5D_laurentGenerating (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) :
    (∑ g ∈ Finset.range (gmax d + 1),
      gv d g • (2 - LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ (g + 1)) =
    ∑ m ∈ Finset.Icc (-((gmax d : ℤ) + 1)) ((gmax d : ℤ) + 1),
      omega5D gmax gv d m • ((laurentNegT ^ m : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) := by
  simp_rw [single_genus_laurent_identity, Finset.smul_sum]
  have hext : ∀ g ∈ Finset.range (gmax d + 1),
      (∑ m ∈ Finset.Icc (-((g : ℤ) + 1)) ((g : ℤ) + 1),
        gv d g • (Nat.choose (2 * g + 2) (Int.toNat ((g : ℤ) + 1 - m)) : ℤ) •
          ((laurentNegT ^ m : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹])) =
      ∑ m ∈ Finset.Icc (-((gmax d : ℤ) + 1)) ((gmax d : ℤ) + 1),
        (if (Int.natAbs m : ℤ) + (-1) ≤ (g : ℤ) then
          gv d g * (Nat.choose (Int.toNat (2 * ((g : ℤ) - (-1))))
            (Int.toNat ((g : ℤ) - (-1) - m)) : ℤ) else 0) •
          ((laurentNegT ^ m : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) := by
    intro g hg; rw [Finset.mem_range] at hg
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
        Finset.Icc (-((g : ℤ) + 1)) ((g : ℤ) + 1) ⊆
          Finset.Icc (-((gmax d : ℤ) + 1)) ((gmax d : ℤ) + 1)) (fun m hm hnot ↦ by
        simp only [Finset.mem_Icc] at hm hnot
        simp only [show ¬(Int.natAbs m : ℤ) + (-1) ≤ (g : ℤ) by omega, ↓reduceIte, zero_smul])]
    refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_Icc] at hm
    simp only [show (Int.natAbs m : ℤ) + (-1) ≤ (g : ℤ) by omega, ↓reduceIte,
      show Int.toNat (2 * ((g : ℤ) - (-1))) = 2 * g + 2 by omega,
      show Int.toNat ((g : ℤ) - (-1) - m) = Int.toNat ((g : ℤ) + 1 - m) by omega, smul_smul]
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [← Finset.sum_smul, omega5D_def, ptShellSum_def]

/-- Symmetry `Ω_{5D}(d, -m) = Ω_{5D}(d, m)` under spin inversion `m ↦ -m`. -/
theorem omega5D_neg (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) (m : ℤ) :
    omega5D gmax gv d (-m) = omega5D gmax gv d m := by
  rw [omega5D_def, omega5D_def, ptShellSum_def, ptShellSum_def]
  refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [Int.natAbs_neg]; split_ifs with h
  · rw [← Nat.choose_symm (show Int.toNat ((g : ℤ) - (-1) - m) ≤
        Int.toNat (2 * ((g : ℤ) - (-1))) by omega),
      show Int.toNat (2 * ((g : ℤ) - (-1))) - Int.toNat ((g : ℤ) - (-1) - m) =
        Int.toNat ((g : ℤ) - (-1) - (-m)) by omega]
  · rfl

/-- Vanishing `Ω_{5D}(d, m) = 0` whenever `|m| > g_max(d) + 1`. -/
theorem omega5D_eq_zero_of_lt (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) {d : ℕ} {m : ℤ}
    (hm : (gmax d + 1 : ℤ) < |m|) : omega5D gmax gv d m = 0 := by
  rw [omega5D_def, ptShellSum_def]; refine Finset.sum_eq_zero fun g hg ↦ ?_
  rw [Finset.mem_range] at hg
  have hna : (gmax d + 1 : ℤ) < (Int.natAbs m : ℤ) := by rw [Int.natCast_natAbs]; exact hm
  simp only [show ¬(Int.natAbs m : ℤ) + (-1) ≤ (g : ℤ) by omega, ↓reduceIte]

/-- Nonnegativity `Ω_{5D}(d, m) ≥ 0` whenever `GV_d^{(g)} ≥ 0` for all `g ≤ g_max(d)`. -/
theorem omega5D_nonneg (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) (m : ℤ)
    (hgv : ∀ g ≤ gmax d, 0 ≤ gv d g) : 0 ≤ omega5D gmax gv d m := by
  rw [omega5D_def, ptShellSum_def]; refine Finset.sum_nonneg fun g hg ↦ ?_
  rw [Finset.mem_range] at hg
  split_ifs <;> [exact mul_nonneg (hgv g (by omega)) (Int.natCast_nonneg _); exact le_rfl]

/-- Strict positivity `Ω_{5D}(d, m) > 0` if `GV_d^{(g)} ≥ 0` and some contributing term is `> 0`. -/
theorem omega5D_pos (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) {d : ℕ} {m : ℤ}
    (hgv : ∀ g ≤ gmax d, 0 ≤ gv d g) (hpos : ∃ g ≤ gmax d, |m| - 1 ≤ (g : ℤ) ∧ 0 < gv d g) :
    0 < omega5D gmax gv d m := by
  obtain ⟨g₀, hg₀, hm₀, hgv₀⟩ := hpos; rw [omega5D_def, ptShellSum_def]
  refine Finset.sum_pos' (fun g hg ↦ ?_) ⟨g₀, Finset.mem_range.mpr (by omega), ?_⟩
  · rw [Finset.mem_range] at hg
    split_ifs <;> [exact mul_nonneg (hgv g (by omega)) (Int.natCast_nonneg _); exact le_rfl]
  · have hm₀' : (Int.natAbs m : ℤ) - 1 ≤ (g₀ : ℤ) := by rw [Int.natCast_natAbs]; exact hm₀
    simp only [show (Int.natAbs m : ℤ) + (-1) ≤ (g₀ : ℤ) by omega, ↓reduceIte]
    exact mul_pos hgv₀ (Int.natCast_pos.mpr (Nat.choose_pos (by omega)))

private lemma choose_sub_two_rat (g : ℕ) {m : ℤ} (hm0 : 0 ≤ m) (hmg : m - 1 ≤ (g : ℤ)) :
    ((Nat.choose (2 * g + 2) (Int.toNat ((g : ℤ) - m + 1)) : ℚ) -
      if m + 1 ≤ (g : ℤ) then
        (Nat.choose (2 * g + 2) (Int.toNat ((g : ℤ) - m - 1)) : ℚ) else 0) =
      2 * ((m : ℚ) + 1) * (Nat.choose (2 * g + 2) (Int.toNat ((g : ℤ) - m + 1)) : ℚ) *
        ((2 * (g : ℚ) + 3) / (((g : ℚ) + m + 2) * ((g : ℚ) + m + 3))) := by
  have hm_nn : (0 : ℚ) ≤ (m : ℚ) := Int.cast_nonneg hm0
  have hg_nn : (0 : ℚ) ≤ (g : ℚ) := Nat.cast_nonneg g
  have hd1 : ((g : ℚ) + m + 2) ≠ 0 := by linarith
  have hd2 : ((g : ℚ) + m + 3) ≠ 0 := by linarith
  by_cases hlt : m + 1 ≤ (g : ℤ)
  · simp only [hlt, ↓reduceIte]; set k : ℕ := Int.toNat ((g : ℤ) - m - 1)
    have hk_eq : (k : ℚ) = (g : ℚ) - m - 1 := by
      exact_mod_cast (show (k : ℤ) = (g : ℤ) - m - 1 by omega)
    have hq1 := congr_arg (Nat.cast (R := ℚ)) (Nat.choose_succ_right_eq (2 * g + 2) k)
    have hnat2 := Nat.choose_succ_right_eq (2 * g + 2) (k + 1)
    rw [show 2 * g + 2 - (k + 1) = 2 * g + 1 - k by omega] at hnat2
    have hq2 := congr_arg (Nat.cast (R := ℚ)) hnat2
    push_cast [show k ≤ 2 * g + 2 by omega, show k ≤ 2 * g + 1 by omega] at hq1 hq2
    rw [show (k : ℚ) + 1 = (g : ℚ) - m by linarith,
      show 2 * (g : ℚ) + 2 - (k : ℚ) = (g : ℚ) + m + 3 by linarith] at hq1
    rw [show (k : ℚ) + 1 + 1 = (g : ℚ) - m + 1 by linarith,
      show 2 * (g : ℚ) + 1 - (k : ℚ) = (g : ℚ) + m + 2 by linarith] at hq2
    have hrel : (Nat.choose (2 * g + 2) k : ℚ) * (((g : ℚ) + m + 2) * ((g : ℚ) + m + 3)) =
        (Nat.choose (2 * g + 2) (k + 2) : ℚ) * (((g : ℚ) - m) * ((g : ℚ) - m + 1)) := by
      linear_combination -((g : ℚ) + m + 2) * hq1 - ((g : ℚ) - m) * hq2
    rw [show Int.toNat ((g : ℤ) - m + 1) = k + 2 by omega]; field_simp; linear_combination -hrel
  · simp only [hlt, ↓reduceIte, sub_zero]
    rcases (show (g : ℤ) = m - 1 ∨ (g : ℤ) = m by omega) with h1 | h2
    · have hgm : (g : ℚ) = (m : ℚ) - 1 := by exact_mod_cast h1
      rw [show Int.toNat ((g : ℤ) - m + 1) = 0 by omega, Nat.choose_zero_right, Nat.cast_one, hgm]
      rw [hgm] at hd1 hd2; field_simp; ring
    · have hgm : (g : ℚ) = (m : ℚ) := by exact_mod_cast h2
      rw [show Int.toNat ((g : ℤ) - m + 1) = 1 by omega, Nat.choose_one_right, hgm]
      rw [hgm] at hd1 hd2; push_cast; field_simp; ring

/-- Exact closed-form identity `\eqref{newindex-def}` for `Ω̃_{5D}(d, m)` (`m ≥ 0`). -/
theorem tildeOmega5D_eq_sum_rat (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) {m : ℤ} (hm : 0 ≤ m) :
    (tildeOmega5D gmax gv d m : ℚ) =
      2 * ((m : ℚ) + 1) * ∑ g ∈ Finset.range (gmax d + 1),
        if m - 1 ≤ (g : ℤ) then
          (gv d g : ℚ) * (Nat.choose (2 * g + 2) (Int.toNat ((g : ℤ) - m + 1)) : ℚ) *
            ((2 * (g : ℚ) + 3) / (((g : ℚ) + (m : ℚ) + 2) * ((g : ℚ) + (m : ℚ) + 3)))
        else 0 := by
  rw [tildeOmega5D_def, omega5D_def, omega5D_def, ptShellSum_def, ptShellSum_def,
    Int.natAbs_of_nonneg hm, Int.natAbs_of_nonneg (by omega : 0 ≤ m + 2)]
  push_cast; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hmg : m - 1 ≤ (g : ℤ)
  · have hstep := choose_sub_two_rat g hm hmg
    simp only [hmg, show m + (-1 : ℤ) ≤ (g : ℤ) by omega, ↓reduceIte,
      show Int.toNat (2 * ((g : ℤ) - (-1))) = 2 * g + 2 by omega,
      show Int.toNat ((g : ℤ) - (-1) - m) = Int.toNat ((g : ℤ) - m + 1) by omega,
      show Int.toNat ((g : ℤ) - (-1) - (m + 2)) = Int.toNat ((g : ℤ) - m - 1) by omega]
    by_cases h2 : m + 1 ≤ (g : ℤ)
    · simp only [h2, show m + 2 + (-1 : ℤ) ≤ (g : ℤ) by omega, ↓reduceIte] at hstep ⊢
      linear_combination (gv d g : ℚ) * hstep
    · simp only [h2, show ¬(m + 2 + (-1 : ℤ) ≤ (g : ℤ)) by omega, ↓reduceIte, sub_zero]
        at hstep ⊢
      linear_combination (gv d g : ℚ) * hstep
  · simp only [hmg, show ¬m + (-1 : ℤ) ≤ (g : ℤ) by omega,
      show ¬m + 2 + (-1 : ℤ) ≤ (g : ℤ) by omega, ↓reduceIte, sub_zero, mul_zero]

/-- Ensemble ratio `R(g, m) = 2(m + 1)(2g + 3) / ((g + m + 2)(g + m + 3))`
(`\eqref{newindex-def}`). -/
@[expose] noncomputable def ensembleRatio (g : ℕ) (m : ℤ) : ℝ :=
  2 * ((m : ℝ) + 1) * (2 * (g : ℝ) + 3) / (((g : ℝ) + m + 2) * ((g : ℝ) + m + 3))

/-- Definitional unfolding of `ensembleRatio`. -/
theorem ensembleRatio_def (g : ℕ) (m : ℤ) :
    ensembleRatio g m =
      2 * ((m : ℝ) + 1) * (2 * (g : ℝ) + 3) / (((g : ℝ) + m + 2) * ((g : ℝ) + m + 3)) := rfl

private lemma ensembleRatio_rat_pos_le_one {g : ℕ} {m : ℤ} (hm : 0 ≤ m) (hmg : m - 1 ≤ (g : ℤ)) :
    (0 : ℚ) < 2 * ((m : ℚ) + 1) * (2 * (g : ℚ) + 3) / (((g : ℚ) + m + 2) * ((g : ℚ) + m + 3)) ∧
    2 * ((m : ℚ) + 1) * (2 * (g : ℚ) + 3) / (((g : ℚ) + m + 2) * ((g : ℚ) + m + 3)) ≤ 1 := by
  have hm0 : (0 : ℚ) ≤ (m : ℚ) := Int.cast_nonneg hm
  have hg0 : (0 : ℚ) ≤ (g : ℚ) := Nat.cast_nonneg g
  have hden : (0 : ℚ) < ((g : ℚ) + m + 2) * ((g : ℚ) + m + 3) := by positivity
  have hdiff : (0 : ℚ) ≤ ((g : ℚ) - m) * ((g : ℚ) - m + 1) := by
    by_cases hgm : (g : ℤ) = m - 1
    · rw [show (g : ℚ) = m - 1 by exact_mod_cast hgm]; ring_nf; exact le_rfl
    · have : (m : ℚ) ≤ (g : ℚ) := by exact_mod_cast (show m ≤ (g : ℤ) by omega)
      nlinarith
  exact ⟨by positivity, (div_le_one hden).mpr (by linarith)⟩

/-- Bounds `0 < R(g, m) ≤ 1` for `m ≥ 0` and `g ≥ m - 1`. -/
theorem ensembleRatio_pos_le_one {g : ℕ} {m : ℤ} (hm : 0 ≤ m) (hmg : m - 1 ≤ (g : ℤ)) :
    0 < ensembleRatio g m ∧ ensembleRatio g m ≤ 1 := by
  obtain ⟨h1, h2⟩ := ensembleRatio_rat_pos_le_one hm hmg
  rw [ensembleRatio_def]; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Monotonicity `R(g₂, m) ≤ R(g₁, m)` for `0 ≤ m ≤ g₁ ≤ g₂`. -/
theorem ensembleRatio_antitone {m : ℤ} {g₁ g₂ : ℕ} (hm : 0 ≤ m) (h1 : m ≤ (g₁ : ℤ))
    (h12 : g₁ ≤ g₂) : ensembleRatio g₂ m ≤ ensembleRatio g₁ m := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Int.cast_nonneg hm
  have hg1 : (m : ℝ) ≤ (g₁ : ℝ) := by exact_mod_cast h1
  have hg12 : (g₁ : ℝ) ≤ (g₂ : ℝ) := Nat.cast_le.mpr h12
  rw [ensembleRatio_def, ensembleRatio_def,
    div_le_div_iff₀ (by positivity)
      (by positivity : 0 < ((g₁ : ℝ) + m + 2) * ((g₁ : ℝ) + m + 3))]
  have hpos : 0 ≤ 2 * (g₁ : ℝ) * g₂ + 3 * (g₁ + g₂) - 2 * m ^ 2 - 4 * m + 3 := by
    nlinarith [sq_nonneg ((g₁ : ℝ) - m)]
  nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 2 * ((m : ℝ) + 1) by linarith)
    (sub_nonneg.mpr hg12)) hpos]

/-- Nonnegativity and domination `0 ≤ Ω̃_{5D}(d, m) ≤ Ω_{5D}(d, m)` for `m ≥ 0`, `GV ≥ 0`. -/
theorem tildeOmega5D_nonneg_le_omega5D (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) {m : ℤ}
    (hm : 0 ≤ m) (hgv : ∀ g ≤ gmax d, 0 ≤ gv d g) :
    0 ≤ tildeOmega5D gmax gv d m ∧ tildeOmega5D gmax gv d m ≤ omega5D gmax gv d m := by
  have hm0 : (0 : ℚ) ≤ (m : ℚ) := Int.cast_nonneg hm
  have hq : (0 : ℚ) ≤ (tildeOmega5D gmax gv d m : ℚ) ∧
      (tildeOmega5D gmax gv d m : ℚ) ≤ (omega5D gmax gv d m : ℚ) := by
    rw [tildeOmega5D_eq_sum_rat gmax gv d hm, omega5D_def, ptShellSum_def,
      Int.natAbs_of_nonneg hm]; push_cast
    refine ⟨mul_nonneg (by linarith) (Finset.sum_nonneg fun g hg ↦ ?_), ?_⟩
    · rw [Finset.mem_range] at hg
      split_ifs with hmg
      · have hg0 : (0 : ℚ) ≤ g := Nat.cast_nonneg g
        exact mul_nonneg (mul_nonneg (Int.cast_nonneg (hgv g (by omega))) (Nat.cast_nonneg _))
          (div_nonneg (by positivity) (by positivity))
      · exact le_rfl
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun g hg ↦ ?_; rw [Finset.mem_range] at hg
    by_cases hmg : m - 1 ≤ (g : ℤ)
    · simp only [hmg, show m + (-1 : ℤ) ≤ (g : ℤ) by omega, ↓reduceIte,
        show Int.toNat (2 * ((g : ℤ) - (-1))) = 2 * g + 2 by omega,
        show Int.toNat ((g : ℤ) - (-1) - m) = Int.toNat ((g : ℤ) - m + 1) by omega]
      have hw : (0 : ℚ) ≤ (gv d g : ℚ) *
          (Nat.choose (2 * g + 2) (Int.toNat ((g : ℤ) - m + 1)) : ℚ) :=
        mul_nonneg (Int.cast_nonneg (hgv g (by omega))) (Nat.cast_nonneg _)
      calc 2 * ((m : ℚ) + 1) * ((gv d g : ℚ) * _ * _)
          = ((gv d g : ℚ) * (Nat.choose (2 * g + 2) (Int.toNat ((g : ℤ) - m + 1)) : ℚ)) *
              (2 * ((m : ℚ) + 1) * (2 * (g : ℚ) + 3) /
                (((g : ℚ) + m + 2) * ((g : ℚ) + m + 3))) := by ring
        _ ≤ _ := by
          simpa using mul_le_mul_of_nonneg_left (ensembleRatio_rat_pos_le_one hm hmg).2 hw
    · simp only [hmg, show ¬m + (-1 : ℤ) ≤ (g : ℤ) by omega, ↓reduceIte, mul_zero, le_rfl]
  exact ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩

/-! ### 2. Analytic Bounds, Static BMPV Limit, and Log Corrections (§3.2–3.3) -/

private lemma abs_sqrt_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.sqrt (1 + x) - (1 + x / 2)| ≤ x ^ 2 := by
  have hp : 0 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have hsum : 3 / 4 ≤ Real.sqrt (1 + x) + (1 + x / 2) := by
    linarith [Real.sqrt_nonneg (1 + x), (abs_le.mp hx).1]
  have hdiff : (Real.sqrt (1 + x) - (1 + x / 2)) * (Real.sqrt (1 + x) + (1 + x / 2)) =
      -(x ^ 2 / 4) := by
    have := Real.mul_self_sqrt hp
    linarith [show (Real.sqrt (1 + x) - (1 + x / 2)) * (Real.sqrt (1 + x) + (1 + x / 2)) =
      Real.sqrt (1 + x) * Real.sqrt (1 + x) - (1 + x / 2) ^ 2 by ring]
  rw [eq_div_of_mul_eq (by linarith) hdiff, abs_div, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 4), abs_of_pos (by linarith),
    div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg x]

private lemma abs_one_add_rpow_three_halves_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |(1 + x) ^ (3 / 2 : ℝ) - (1 + 3 / 2 * x + 3 / 8 * x ^ 2)| ≤ |x| ^ 3 := by
  have hp : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  set a := (1 + x) * Real.sqrt (1 + x); set b := 1 + 3 / 2 * x + 3 / 8 * x ^ 2
  rw [show 1 + (1 + 1 / 2) * x + 3 / 8 * x ^ 2 = b by dsimp only [b]; ring]
  have hb0 : 1 / 4 ≤ b := by dsimp only [b]; nlinarith [(abs_le.mp hx).1]
  have hsum : 1 / 4 ≤ a + b := by linarith [mul_nonneg hp.le (Real.sqrt_nonneg (1 + x))]
  have hdiff : (a - b) * (a + b) = -(1 / 8 * x ^ 3 + 9 / 64 * x ^ 4) := by
    have ha2 : a ^ 2 = (1 + x) ^ 3 := by dsimp only [a]; rw [mul_pow, Real.sq_sqrt hp.le]; ring
    have h1 : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
    have h2 : (1 + x) ^ 3 - b ^ 2 = -(1 / 8 * x ^ 3 + 9 / 64 * x ^ 4) := by dsimp only [b]; ring
    rw [h1, ha2, h2]
  rw [eq_div_of_mul_eq (by linarith) hdiff, abs_div, abs_neg,
    abs_of_pos (by linarith : 0 < a + b), div_le_iff₀ (by linarith)]
  have h4 : |x| ^ 4 ≤ 1 / 2 * |x| ^ 3 := by
    rw [show |x| ^ 4 = |x| * |x| ^ 3 by ring]
    exact mul_le_mul_of_nonneg_right hx (pow_nonneg (abs_nonneg x) 3)
  calc |1 / 8 * x ^ 3 + 9 / 64 * x ^ 4| ≤ |1 / 8 * x ^ 3| + |9 / 64 * x ^ 4| := abs_add_le _ _
    _ = 1 / 8 * |x| ^ 3 + 9 / 64 * |x| ^ 4 := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
          abs_of_pos (by norm_num : (0 : ℝ) < 9 / 64)]
    _ ≤ 1 / 8 * |x| ^ 3 + 9 / 64 * (1 / 2 * |x| ^ 3) := by gcongr
    _ ≤ |x| ^ 3 * (a + b) := by nlinarith [pow_nonneg (abs_nonneg x) 3]

private lemma abs_one_add_inv_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |(1 + x)⁻¹ - (1 - x)| ≤ 2 * x ^ 2 := by
  have hx1 : 1 / 2 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  rw [show (1 + x)⁻¹ - (1 - x) = x ^ 2 / (1 + x) by field_simp; ring,
    abs_div, abs_of_nonneg (sq_nonneg x), abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg x]

/-- Shared helper `rpow_isBigO_rpow_of_le`. -/
private lemma rpow_isBigO_rpow_of_le {a b : ℝ} (h : a ≤ b) :
    (fun d : ℝ ↦ d ^ a) =O[atTop] (fun d : ℝ ↦ d ^ b) := by
  refine IsBigO.of_bound 1 ?_; filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hd h

/-- Shared helper `isBigO_rpow_mul`. -/
private lemma isBigO_rpow_mul {f g : ℝ → ℝ} {a b c : ℝ} (h : a + b = c)
    (hf : f =O[atTop] (fun d : ℝ ↦ d ^ a)) (hg : g =O[atTop] (fun d : ℝ ↦ d ^ b)) :
    (fun d ↦ f d * g d) =O[atTop] (fun d : ℝ ↦ d ^ c) := by
  subst h; refine (hf.mul hg).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
  rw [← Real.rpow_add hd, Real.norm_eq_abs, one_mul]

private lemma isBigO_d_rpow_one : (fun d : ℝ ↦ d) =O[atTop] (fun d : ℝ ↦ d ^ (1 : ℝ)) :=
  IsBigO.of_bound 1 (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with d _; simp)

/-- Shared helper `isBigO_const_div_pow`. -/
private lemma isBigO_const_div_pow (c : ℝ) (k : ℕ) :
    (fun d : ℝ ↦ c / d ^ k) =O[atTop] (fun d : ℝ ↦ d ^ (-(k : ℝ))) := by
  refine IsBigO.of_bound |c| ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hd k),
    abs_of_pos (Real.rpow_pos_of_pos hd _), Real.rpow_neg hd.le, Real.rpow_natCast, div_eq_mul_inv]

private lemma isBigO_const_div (c : ℝ) :
    (fun d : ℝ ↦ c / d) =O[atTop] (fun d : ℝ ↦ d ^ (-1 : ℝ)) := by
  simpa using isBigO_const_div_pow c 1

private lemma tendsto_const_div_atTop (c : ℝ) : Tendsto (fun d : ℝ ↦ c / d) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero.const_mul c).congr fun d ↦ (div_eq_mul_inv c d).symm

/-- Shared helper `rpow_neg_eventually_le`. -/
private lemma rpow_neg_eventually_le (c : ℝ) : ∀ᶠ d : ℝ in atTop, |c / d| ≤ 1 / 2 := by
  filter_upwards [eventually_ge_atTop (max 1 (2 * |c|))] with d hd
  have hd0 : 0 < d := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hd)
  rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]; linarith [(le_max_right _ _).trans hd]

/-- Shared helper `isBigO_one_add_of_tendsto_zero`. -/
private lemma isBigO_one_add_of_tendsto_zero {u : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    (fun d ↦ 1 + u d) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hu.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with d hd
  rw [dist_zero_right, Real.norm_eq_abs] at hd
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]; constructor <;> linarith [(abs_lt.mp hd).1,
    (abs_lt.mp hd).2]

/-- Shared helper `inv_one_add_isBigO_one`. -/
private lemma inv_one_add_isBigO_one {u : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    (fun d ↦ (1 + u d)⁻¹) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hu.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with d hd
  rw [dist_zero_right, Real.norm_eq_abs] at hd
  have h1 : 1 / 2 ≤ 1 + u d := by linarith [(abs_lt.mp hd).1]
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_inv, abs_of_pos (by linarith),
    inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith

/-- Shared helper `sqrt_one_add_sub_isBigO`. -/
private lemma sqrt_one_add_sub_isBigO {u : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hu : u =O[atTop] (fun d : ℝ ↦ d ^ (-k))) :
    (fun d ↦ Real.sqrt (1 + u d) - (1 + u d / 2)) =O[atTop] (fun d : ℝ ↦ d ^ (-(2 * k))) := by
  refine (IsBigO.of_bound 1 ?_).trans ((isBigO_rpow_mul (by ring : (-k) + (-k) = -(2 * k))
    hu hu).congr_left fun d ↦ (sq (u d)).symm)
  filter_upwards [(hu.trans_tendsto (tendsto_rpow_neg_atTop hk)).eventually
    (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with d hd
  rw [dist_zero_right, Real.norm_eq_abs] at hd
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (sq_nonneg (u d))]
  exact abs_sqrt_one_add_sub_le hd.le

/-- Shared helper `inv_one_add_sub_isBigO`. -/
private lemma inv_one_add_sub_isBigO {u : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hu : u =O[atTop] (fun d : ℝ ↦ d ^ (-k))) :
    (fun d ↦ (1 + u d)⁻¹ - (1 - u d)) =O[atTop] (fun d : ℝ ↦ d ^ (-(2 * k))) := by
  refine (IsBigO.of_bound 2 ?_).trans ((isBigO_rpow_mul (by ring : (-k) + (-k) = -(2 * k))
    hu hu).congr_left fun d ↦ (sq (u d)).symm)
  filter_upwards [(hu.trans_tendsto (tendsto_rpow_neg_atTop hk)).eventually
    (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with d hd
  rw [dist_zero_right, Real.norm_eq_abs] at hd
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u d))]
  exact abs_one_add_inv_sub_le hd.le

/-- Shared helper `tendsto_add_of_sub_mul_isBigO`. -/
private lemma tendsto_add_of_sub_mul_isBigO {f g : ℝ → ℝ} {L a b c : ℝ} (hab : a + b = c)
    (hc : c < 0) (hf : (fun d ↦ f d - L) =ᶠ[atTop] (fun d ↦ d ^ a * g d))
    (hg : g =O[atTop] (fun d : ℝ ↦ d ^ b)) : Tendsto f atTop (𝓝 L) := by
  have hpow : Tendsto (fun d : ℝ ↦ d ^ c) atTop (𝓝 0) := by
    simpa [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hc)
  simpa using ((hf.isBigO.trans (isBigO_rpow_mul hab (isBigO_refl _ _) hg)).trans_tendsto
    hpow).add_const L

/-- Shared helper `bmpvScaleW_pos`. -/
theorem bmpvScaleW_pos {kappa : ℝ} (hk : 0 < kappa) : 0 < bmpvScaleW kappa := by
  rw [bmpvScaleW_def]; exact Real.rpow_pos_of_pos (by positivity) _

/-- Shared helper `bmpvScaleW_pow_three`. -/
theorem bmpvScaleW_pow_three {kappa : ℝ} (hk : 0 < kappa) :
    (bmpvScaleW kappa) ^ 3 = 2 / (9 * kappa) := by
  rw [bmpvScaleW_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

private lemma bmpvScaleW_three_halves {kappa : ℝ} (hk : 0 < kappa) :
    (bmpvScaleW kappa) ^ (3 / 2 : ℝ) = 2 / (3 * Real.sqrt (2 * kappa)) := by
  rw [bmpvScaleW_def, ← Real.rpow_mul (by positivity)]; norm_num only
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by positivity : 0 ≤ 2 / (3 * Real.sqrt (2 * kappa)))]
  congr 1; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring

private lemma rpow_three_halves_sq {x : ℝ} (hx : 0 < x) : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

/-- Classical static BMPV entropy `S₀^{bh}(d, 0) = b₀ d^{3/2}` (`\eqref{Sbh}`). -/
theorem bmpvEntropy0_zero_spin {kappa d : ℝ} (hk : 0 < kappa) (hd : 0 ≤ d) :
    bmpvEntropy0 kappa d 0 = staticB0 kappa * d ^ (3 / 2 : ℝ) := by
  rw [bmpvEntropy0_def, bmpvChargeQ_def, bmpvSpinJ_def, zero_div, sq, mul_zero, sub_zero,
    mul_pow, bmpvScaleW_pow_three hk, Real.sqrt_mul (by positivity),
    show d ^ 3 = d ^ (2 : ℕ) * d by ring, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd]
  have hsqrt : Real.sqrt (2 / (9 * kappa)) = 2 / (3 * Real.sqrt (2 * kappa)) := by
    have := bmpvScaleW_three_halves hk; rw [bmpvScaleW_def, ← Real.rpow_mul (by positivity)] at this
    norm_num only at this; rwa [Real.sqrt_eq_rpow]
  have hrpow : d ^ (3 / 2 : ℝ) = d * Real.sqrt d := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hd (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hsqrt, hrpow, staticB0_def]; ring

/-- Every four-derivative profile satisfies `g(0) = 1`. -/
@[simp] theorem bmpvCorrectionG_zero (model : HigherDerivModel) : bmpvCorrectionG model 0 = 1 := by
  cases model <;> simp

/-- Static limit `m = 0` of `bmpvEntropyLin`: exact match with `b₀ d^{3/2} + b₁ d^{1/2}`
(`\eqref{coeff-b}`). -/
theorem bmpvEntropyLin_zero_spin (model : HigherDerivModel) {kappa c2 d : ℝ}
    (hk : 0 < kappa) (hd : 0 < d) :
    bmpvEntropyLin model kappa c2 d 0 =
      staticB0 kappa * d ^ (3 / 2 : ℝ) + staticB1 kappa c2 * d ^ (1 / 2 : ℝ) := by
  rw [bmpvEntropyLin_def]; dsimp only
  rw [bmpvChargeQ_def, bmpvOmega_def, zero_div, sq, mul_zero, sub_zero, Real.sqrt_one, mul_one,
    bmpvCorrectionG_zero, mul_one, Real.mul_rpow (bmpvScaleW_pos hk).le hd.le,
    bmpvScaleW_three_halves hk, staticB0_def, staticB1_def]
  have hw0 := (bmpvScaleW_pos hk).ne'
  have hd12 : d ^ (3 / 2 : ℝ) / d = d ^ (1 / 2 : ℝ) := by rw [← Real.rpow_sub_one hd.ne']; norm_num
  rw [← hd12]; field_simp; ring

/-- Sub-subleading coefficient `b₂ = 3 c₂² b₀ / 512` from `d ↦ d + c₂ / 8` (`\eqref{expOm5}`). -/
@[expose] noncomputable def staticB2 (kappa c2 : ℝ) : ℝ := 3 * c2 ^ 2 * staticB0 kappa / 512

/-- Definitional unfolding of `staticB2`. -/
theorem staticB2_def (kappa c2 : ℝ) :
    staticB2 kappa c2 = 3 * c2 ^ 2 * staticB0 kappa / 512 := rfl

/-- Asymptotic expansion of `b₀ (d + c₂ / 8)^{3/2}` to `O(d^{-3/2})` (`\eqref{coeff-b}`). -/
theorem staticShift_isBigO (kappa c2 : ℝ) :
    (fun d : ℝ ↦ staticB0 kappa * (d + c2 / 8) ^ (3 / 2 : ℝ) -
      (staticB0 kappa * d ^ (3 / 2 : ℝ) + staticB1 kappa c2 * d ^ (1 / 2 : ℝ) +
        staticB2 kappa c2 * d ^ (-1 / 2 : ℝ))) =O[atTop] (fun d : ℝ ↦ d ^ (-3 / 2 : ℝ)) := by
  have heq : (fun d : ℝ ↦ staticB0 kappa * (d + c2 / 8) ^ (3 / 2 : ℝ) -
      (staticB0 kappa * d ^ (3 / 2 : ℝ) + staticB1 kappa c2 * d ^ (1 / 2 : ℝ) +
        staticB2 kappa c2 * d ^ (-1 / 2 : ℝ))) =ᶠ[atTop]
      (fun d : ℝ ↦ staticB0 kappa * d ^ (3 / 2 : ℝ) * ((1 + (c2 / 8) / d) ^ (3 / 2 : ℝ) -
        (1 + 3 / 2 * ((c2 / 8) / d) + 3 / 8 * ((c2 / 8) / d) ^ 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), rpow_neg_eventually_le (c2 / 8)] with d hd hx
    have hp : (d + c2 / 8) ^ (3 / 2 : ℝ) = d ^ (3 / 2 : ℝ) * (1 + (c2 / 8) / d) ^ (3 / 2 : ℝ) := by
      rw [show d + c2 / 8 = d * (1 + (c2 / 8) / d) by field_simp,
        Real.mul_rpow hd.le (by linarith [(abs_le.mp hx).1])]
    have h12 : d ^ (3 / 2 : ℝ) / d = d ^ (1 / 2 : ℝ) := by rw [← Real.rpow_sub_one hd.ne']; norm_num
    have hm12 : d ^ (3 / 2 : ℝ) / d ^ 2 = d ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast d 2, ← Real.rpow_sub hd]; norm_num
    rw [hp, show staticB1 kappa c2 = staticB0 kappa * (3 / 2 * (c2 / 8)) by
        rw [staticB0_def, staticB1_def]; ring,
      show staticB2 kappa c2 = staticB0 kappa * (3 / 8 * ((c2 / 8) ^ 2)) by rw [staticB2_def]; ring,
      ← h12, ← hm12]; ring
  have hrem : (fun d : ℝ ↦ (1 + (c2 / 8) / d) ^ (3 / 2 : ℝ) -
      (1 + 3 / 2 * ((c2 / 8) / d) + 3 / 8 * ((c2 / 8) / d) ^ 2)) =O[atTop]
      (fun d : ℝ ↦ d ^ (-3 : ℝ)) := by
    refine IsBigO.of_bound (|c2 / 8| ^ 3) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), rpow_neg_eventually_le (c2 / 8)] with d hd hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hd _),
      Real.rpow_neg hd.le, show (3 : ℝ) = (3 : ℕ) by rfl, Real.rpow_natCast]
    exact (abs_one_add_rpow_three_halves_sub_le hx).trans_eq
      (by rw [abs_div, abs_of_pos hd, div_pow, div_eq_mul_inv])
  exact heq.isBigO.trans ((isBigO_rpow_mul (by norm_num : (3 / 2 : ℝ) + (-3) = -3 / 2)
    ((isBigO_refl (fun d : ℝ ↦ d ^ (3 / 2 : ℝ)) atTop).const_mul_left (staticB0 kappa))
    hrem).congr_right fun _ ↦ rfl)

/-- Exact `b₂ = 3 c₂² b₀ / 512` limit matching `d ↦ d + c₂ / 8` to `bmpvEntropyLin`. -/
theorem staticShift_sub_bmpvEntropyLin_tendsto_b2 (model : HigherDerivModel)
    {kappa : ℝ} (hk : 0 < kappa) (c2 : ℝ) :
    Tendsto (fun d : ℝ ↦ Real.sqrt d *
      (staticB0 kappa * (d + c2 / 8) ^ (3 / 2 : ℝ) - bmpvEntropyLin model kappa c2 d 0))
      atTop (𝓝 (staticB2 kappa c2)) := by
  refine tendsto_add_of_sub_mul_isBigO (by norm_num : (1 / 2 : ℝ) + (-3 / 2) = -1)
    (by norm_num) ?_ (staticShift_isBigO kappa c2)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
  rw [bmpvEntropyLin_zero_spin model hk hd, Real.sqrt_eq_rpow]
  have hsi : d ^ (1 / 2 : ℝ) * d ^ (-1 / 2 : ℝ) = 1 := by rw [← Real.rpow_add hd]; norm_num
  linear_combination staticB2 kappa c2 * hsi

/-- Static shift `d ↦ d + c₂ / 8` agrees with `bmpvEntropyLin` up to `O(d^{-1/2})`. -/
theorem staticShift_sub_bmpvEntropyLin_isBigO (model : HigherDerivModel)
    {kappa : ℝ} (hk : 0 < kappa) (c2 : ℝ) :
    (fun d : ℝ ↦ staticB0 kappa * (d + c2 / 8) ^ (3 / 2 : ℝ) -
      bmpvEntropyLin model kappa c2 d 0) =O[atTop] (fun d : ℝ ↦ d ^ (-1 / 2 : ℝ)) := by
  have heq : (fun d : ℝ ↦ staticB0 kappa * (d + c2 / 8) ^ (3 / 2 : ℝ) -
      bmpvEntropyLin model kappa c2 d 0) =ᶠ[atTop]
      (fun d : ℝ ↦ (staticB0 kappa * (d + c2 / 8) ^ (3 / 2 : ℝ) -
        (staticB0 kappa * d ^ (3 / 2 : ℝ) + staticB1 kappa c2 * d ^ (1 / 2 : ℝ) +
          staticB2 kappa c2 * d ^ (-1 / 2 : ℝ))) + staticB2 kappa c2 * d ^ (-1 / 2 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    rw [bmpvEntropyLin_zero_spin model hk hd]; ring
  exact heq.isBigO.trans (((staticShift_isBigO kappa c2).trans
    (rpow_isBigO_rpow_of_le (by norm_num))).add ((isBigO_refl _ _).const_mul_left _))

/-- Static nonlinear formula `\eqref{expOm5new}` matches `bmpvEntropyLin` at `m = 0` up to
`O(d^{-1/2})`. -/
theorem staticNonlin_sub_bmpvEntropyLin_isBigO (model : HigherDerivModel)
    {kappa : ℝ} (hk : 0 < kappa) (c2 : ℝ) :
    (fun d : ℝ ↦ staticB0 kappa * d ^ (3 / 2 : ℝ) * Real.sqrt (1 + 3 * c2 / (8 * d)) -
      bmpvEntropyLin model kappa c2 d 0) =O[atTop] (fun d : ℝ ↦ d ^ (-1 / 2 : ℝ)) := by
  have heq : (fun d : ℝ ↦ staticB0 kappa * d ^ (3 / 2 : ℝ) * Real.sqrt (1 + 3 * c2 / (8 * d)) -
      bmpvEntropyLin model kappa c2 d 0) =ᶠ[atTop]
      (fun d : ℝ ↦ staticB0 kappa * d ^ (3 / 2 : ℝ) *
        (Real.sqrt (1 + (3 * c2 / 8) / d) - (1 + ((3 * c2 / 8) / d) / 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    rw [bmpvEntropyLin_zero_spin model hk hd, show 3 * c2 / (8 * d) = (3 * c2 / 8) / d by ring,
      show staticB1 kappa c2 = staticB0 kappa * ((3 * c2 / 8) / 2) by
        rw [staticB0_def, staticB1_def]; ring,
      show d ^ (1 / 2 : ℝ) = d ^ (3 / 2 : ℝ) / d by rw [← Real.rpow_sub_one hd.ne']; norm_num]; ring
  have hsq := sqrt_one_add_sub_isBigO one_pos (isBigO_const_div (3 * c2 / 8)); norm_num only at hsq
  exact heq.isBigO.trans (isBigO_rpow_mul (by norm_num : (3 / 2 : ℝ) + (-2) = -1 / 2)
    ((isBigO_refl _ _).const_mul_left _) hsq)

/-- Logarithmic correction `α_{j^z, j} = -(n_V - 3 + 4γ) / 4` (`\eqref{alph-pred-2j}`). -/
@[expose] noncomputable def logCorrAlphaBoth (nV gamma : ℝ) : ℝ := -(nV - 3 + 4 * gamma) / 4

/-- Definitional unfolding of `logCorrAlphaBoth`. -/
theorem logCorrAlphaBoth_def (nV gamma : ℝ) :
    logCorrAlphaBoth nV gamma = -(nV - 3 + 4 * gamma) / 4 := rfl

/-- Fixed-projection logarithmic correction `α_{j^z} = (3 - n_V) / 4` (`\eqref{alph-pred-j}`). -/
@[expose] noncomputable def logCorrAlphaJz (nV : ℝ) : ℝ := (3 - nV) / 4

/-- Definitional unfolding of `logCorrAlphaJz`. -/
theorem logCorrAlphaJz_def (nV : ℝ) : logCorrAlphaJz nV = (3 - nV) / 4 := rfl

/-- Ensemble relation `α_{j^z, j} = α_{j^z} - γ` (`\eqref{alph-pred-diff}`). -/
theorem logCorrAlphaBoth_eq_sub (nV gamma : ℝ) :
    logCorrAlphaBoth nV gamma = logCorrAlphaJz nV - gamma := by
  rw [logCorrAlphaBoth_def, logCorrAlphaJz_def]; ring

/-- One-parameter prediction `n_V = 1 ⟹ α_{j^z} = 1 / 2` (`\eqref{alph-pred-j}`). -/
@[simp] theorem logCorrAlphaJz_one : logCorrAlphaJz 1 = 1 / 2 := by
  rw [logCorrAlphaJz_def]; norm_num

/-! ### 3. Slow-Spinning & Fast-Spinning BMPV Asymptotics (§3.2–3.3) -/

/-- First Taylor coefficient `g₁` in `g(ω) = 1 + g₁ ω² + O(ω⁴)` (`\eqref{Sexpq}`). -/
@[expose] noncomputable def HigherDerivModel.g1 : HigherDerivModel → ℝ
  | .guicaHuangLiStrominger => 1 / 3
  | .castroDavisKrausLarsen => 1
  | .deWitKatmadas => 0
  | .cassaniRuiperezTuretta => -1 / 3

/-- Value of `g₁` for `guicaHuangLiStrominger`. -/
@[simp] theorem HigherDerivModel.g1_guica :
    HigherDerivModel.g1 .guicaHuangLiStrominger = 1 / 3 := rfl

/-- Value of `g₁` for `castroDavisKrausLarsen`. -/
@[simp] theorem HigherDerivModel.g1_castro :
    HigherDerivModel.g1 .castroDavisKrausLarsen = 1 := rfl

/-- Value of `g₁` for `deWitKatmadas`. -/
@[simp] theorem HigherDerivModel.g1_deWit : HigherDerivModel.g1 .deWitKatmadas = 0 := rfl

/-- Value of `g₁` for `cassaniRuiperezTuretta`. -/
@[simp] theorem HigherDerivModel.g1_cassani :
    HigherDerivModel.g1 .cassaniRuiperezTuretta = -1 / 3 := rfl

private lemma bmpvCorrectionG_abs_le_two (model : HigherDerivModel) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |bmpvCorrectionG model u| ≤ 2 := by
  have hu2 : u ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg u) hu 2).trans (by norm_num)
  have hu0 : 0 ≤ u ^ 2 := sq_nonneg u
  cases model <;> simp only [bmpvCorrectionG_guica, bmpvCorrectionG_castro,
    bmpvCorrectionG_deWit, bmpvCorrectionG_cassani]
  · rw [abs_of_nonneg (by positivity)]; linarith
  · rw [abs_inv, abs_of_pos (by linarith), inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  · norm_num
  · rw [abs_div, abs_of_nonneg (by linarith), abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
    linarith

private lemma bmpvCorrectionG_sub_linear_bound (model : HigherDerivModel) {u : ℝ}
    (hu : |u| ≤ 1 / 2) : |bmpvCorrectionG model u - (1 + model.g1 * u ^ 2)| ≤ 2 * u ^ 4 := by
  have hu2 : u ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg u) hu 2).trans (by norm_num)
  have h1u : 1 - u ^ 2 ≠ 0 := by linarith
  cases model <;> simp only [bmpvCorrectionG_guica, bmpvCorrectionG_castro, bmpvCorrectionG_deWit,
    bmpvCorrectionG_cassani, HigherDerivModel.g1_guica, HigherDerivModel.g1_castro,
    HigherDerivModel.g1_deWit, HigherDerivModel.g1_cassani]
  · ring_nf; rw [abs_zero]; positivity
  · rw [show (1 - u ^ 2)⁻¹ - (1 + 1 * u ^ 2) = u ^ 4 / (1 - u ^ 2) by field_simp; ring,
      abs_div, abs_of_nonneg (by positivity), abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (u ^ 2)]
  · ring_nf; rw [abs_zero]; positivity
  · rw [show (1 - 4 / 3 * u ^ 2) / (1 - u ^ 2) - (1 + (-1 / 3) * u ^ 2) =
        -(1 / 3 * u ^ 4) / (1 - u ^ 2) by field_simp; ring, abs_div, abs_neg,
      abs_of_nonneg (by positivity), abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (u ^ 2)]

/-- Slow-spinning diagnostic `ρ_S(d, m) = (d^{3/2} / m²) (S(d, 0) - S(d, m))`
(`\eqref{exprho}`). -/
@[expose] noncomputable def slowSpinRho (S : ℝ → ℝ → ℝ) (d m : ℝ) : ℝ :=
  d ^ (3 / 2 : ℝ) / m ^ 2 * (S d 0 - S d m)

/-- Definitional unfolding of `slowSpinRho`. -/
theorem slowSpinRho_def (S : ℝ → ℝ → ℝ) (d m : ℝ) :
    slowSpinRho S d m = d ^ (3 / 2 : ℝ) / m ^ 2 * (S d 0 - S d m) := rfl

/-- Leading slow-spinning coefficient `p₀ = (3π / 4) √(κ / 2) = π / (4 w^{3/2})`
(`\eqref{allp}`). -/
@[expose] noncomputable def slowSpinP0 (kappa : ℝ) : ℝ := 3 * Real.pi / 4 * Real.sqrt (kappa / 2)

/-- Definitional unfolding of `slowSpinP0`. -/
theorem slowSpinP0_def (kappa : ℝ) :
    slowSpinP0 kappa = 3 * Real.pi / 4 * Real.sqrt (kappa / 2) := rfl

/-- Equivalence `p₀ = π / (4 w^{3/2})` (`\eqref{allp}`). -/
theorem slowSpinP0_eq_div_w {kappa : ℝ} (hk : 0 < kappa) :
    slowSpinP0 kappa = Real.pi / (4 * (bmpvScaleW kappa) ^ (3 / 2 : ℝ)) := by
  rw [slowSpinP0_def, bmpvScaleW_three_halves hk, show kappa / 2 = (2 * kappa) / 4 by ring,
    Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  field_simp

/-- Subleading slow-spinning coefficient `p₁ = (9π c₂ / 64) √(κ / 2) (1 - 2 g₁)`
(`\eqref{allp}`). -/
@[expose] noncomputable def slowSpinP1 (model : HigherDerivModel) (kappa c2 : ℝ) : ℝ :=
  9 * Real.pi * c2 / 64 * Real.sqrt (kappa / 2) * (1 - 2 * model.g1)

/-- Definitional unfolding of `slowSpinP1`. -/
theorem slowSpinP1_def (model : HigherDerivModel) (kappa c2 : ℝ) :
    slowSpinP1 model kappa c2 =
      9 * Real.pi * c2 / 64 * Real.sqrt (kappa / 2) * (1 - 2 * model.g1) := rfl

/-- Equivalence `p₁ = (3π c₂ / (64 w^{3/2})) (1 - 2 g₁)` (`\eqref{allp}`). -/
theorem slowSpinP1_eq_div_w (model : HigherDerivModel) {kappa : ℝ} (hk : 0 < kappa) (c2 : ℝ) :
    slowSpinP1 model kappa c2 =
      3 * Real.pi * c2 / (64 * (bmpvScaleW kappa) ^ (3 / 2 : ℝ)) * (1 - 2 * model.g1) := by
  have h0 := slowSpinP0_eq_div_w hk; rw [slowSpinP0_def] at h0; rw [slowSpinP1_def]
  rw [show 9 * Real.pi * c2 / 64 * Real.sqrt (kappa / 2) * (1 - 2 * model.g1) =
    (3 * c2 / 16) * (3 * Real.pi / 4 * Real.sqrt (kappa / 2)) * (1 - 2 * model.g1) by ring, h0]
  ring

/-- Sub-subleading slow-spinning coefficient `p_{3/2} = 3 α κ / 8 = α / (12 w³)`
(`\eqref{allp}`). -/
@[expose] noncomputable def slowSpinP32 (alpha kappa : ℝ) : ℝ := 3 * alpha * kappa / 8

/-- Definitional unfolding of `slowSpinP32`. -/
theorem slowSpinP32_def (alpha kappa : ℝ) :
    slowSpinP32 alpha kappa = 3 * alpha * kappa / 8 := rfl

/-- Equivalence `p_{3/2} = α / (12 w³)` (`\eqref{allp}`). -/
theorem slowSpinP32_eq_div_w (alpha : ℝ) {kappa : ℝ} (hk : 0 < kappa) :
    slowSpinP32 alpha kappa = alpha / (12 * (bmpvScaleW kappa) ^ 3) := by
  rw [slowSpinP32_def, bmpvScaleW_pow_three hk]; field_simp; ring

/-- Slow-spinning extractor `t̃₁(d) = (64 w^{3/2} / (π c₂)) d (ρ(d, 1) - p₀)`. -/
@[expose] noncomputable def slowSpinTildeS1 (S : ℝ → ℝ → ℝ) (kappa c2 d : ℝ) : ℝ :=
  64 * (bmpvScaleW kappa) ^ (3 / 2 : ℝ) / (Real.pi * c2) * d *
    (slowSpinRho S d 1 - slowSpinP0 kappa)

/-- Definitional unfolding of `slowSpinTildeS1`. -/
theorem slowSpinTildeS1_def (S : ℝ → ℝ → ℝ) (kappa c2 d : ℝ) :
    slowSpinTildeS1 S kappa c2 d =
      64 * (bmpvScaleW kappa) ^ (3 / 2 : ℝ) / (Real.pi * c2) * d *
        (slowSpinRho S d 1 - slowSpinP0 kappa) := rfl

private lemma omega_eventually_bound {kappa m : ℝ} (hk : 0 < kappa) :
    ∀ᶠ d : ℝ in atTop, |bmpvOmega kappa d m| ≤ 1 / 2 ∧
      (bmpvOmega kappa d m) ^ 2 = (m ^ 2 / (4 * (bmpvScaleW kappa) ^ 3)) / d ^ 3 ∧ 0 < d := by
  set w := bmpvScaleW kappa; have hw0 := bmpvScaleW_pos hk
  have hw32 : 0 < w ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hw0 _
  set K := |m| / (2 * w ^ (3 / 2 : ℝ))
  filter_upwards [eventually_ge_atTop (max 1 ((2 * K) ^ (2 / 3 : ℝ) + 1))] with d hd
  have hd0 : 0 < d := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hd)
  have hpow : 2 * K ≤ d ^ (3 / 2 : ℝ) := calc
    2 * K = ((2 * K) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ d ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity)
        (by linarith [(le_max_right _ _).trans hd]) (by norm_num)
  refine ⟨?_, ?_, hd0⟩
  · rw [bmpvOmega_def, bmpvChargeQ_def, Real.mul_rpow hw0.le hd0.le, abs_div,
      abs_of_pos (by positivity : 0 < 2 * (w ^ (3 / 2 : ℝ) * d ^ (3 / 2 : ℝ))),
      div_le_iff₀ (by positivity)]
    calc |m| = (2 * K) * w ^ (3 / 2 : ℝ) := by dsimp only [K]; field_simp
      _ ≤ d ^ (3 / 2 : ℝ) * w ^ (3 / 2 : ℝ) := by gcongr
      _ ≤ 1 / 2 * (2 * (w ^ (3 / 2 : ℝ) * d ^ (3 / 2 : ℝ))) := by linarith
  · rw [bmpvOmega_def, bmpvChargeQ_def, Real.mul_rpow hw0.le hd0.le, div_pow, mul_pow, mul_pow,
      rpow_three_halves_sq hw0, rpow_three_halves_sq hd0]; ring

/-- Slow-spinning asymptotic expansion `\eqref{exprho}` for `bmpvEntropyLin` to `O(d^{-3})`. -/
theorem slowSpinRho_bmpvEntropyLin_isBigO (model : HigherDerivModel)
    {kappa m : ℝ} (hk : 0 < kappa) (hm : m ≠ 0) (c2 : ℝ) :
    (fun d : ℝ ↦ slowSpinRho (bmpvEntropyLin model kappa c2) d m -
      (slowSpinP0 kappa + slowSpinP1 model kappa c2 / d)) =O[atTop] (fun d : ℝ ↦ d ^ (-3 : ℝ)) := by
  set w := bmpvScaleW kappa; have hw0 := bmpvScaleW_pos hk
  set A := m ^ 2 / (4 * w ^ 3); set K := 2 * Real.pi * w ^ (3 / 2 : ℝ) / m ^ 2
  set om := fun d ↦ bmpvOmega kappa d m; set eps := fun d ↦ 3 * c2 / (16 * d)
  have hom2O : (fun d ↦ -((om d) ^ 2)) =O[atTop] (fun d : ℝ ↦ d ^ (-3 : ℝ)) := by
    simpa using ((isBigO_const_div_pow A 3).congr'
      (by filter_upwards [omega_eventually_bound (m := m) hk] with d ⟨_, hsq, _⟩; exact hsq.symm)
      (Eventually.of_forall fun _ ↦ rfl)).neg_left
  have hrsO := sqrt_one_add_sub_isBigO (by norm_num : (0 : ℝ) < 3) hom2O; norm_num only at hrsO
  have hom4O : (fun d ↦ (om d) ^ 4) =O[atTop] (fun d : ℝ ↦ d ^ (-6 : ℝ)) :=
    (isBigO_rpow_mul (by norm_num : (-3 : ℝ) + (-3) = -6) (by simpa using hom2O.neg_left)
      (by simpa using hom2O.neg_left)).congr_left fun _ ↦ by ring
  have hrgO : (fun d ↦ bmpvCorrectionG model (om d) - (1 + model.g1 * (om d) ^ 2)) =O[atTop]
      (fun d : ℝ ↦ d ^ (-6 : ℝ)) := by
    refine (IsBigO.of_bound 2 ?_).trans hom4O
    filter_upwards [omega_eventually_bound (m := m) hk] with d ⟨hom, _⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (om d) ^ 4)]
    exact bmpvCorrectionG_sub_linear_bound model hom
  have h1eg : (fun d ↦ 1 + eps d * bmpvCorrectionG model (om d)) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [omega_eventually_bound (m := m) hk, rpow_neg_eventually_le (3 * c2 / 16)] with
      d ⟨hom, _⟩ heps
    have he' : |eps d| ≤ 1 / 2 := by rwa [show eps d = (3 * c2 / 16) / d by dsimp only [eps]; ring]
    rw [Real.norm_eq_abs, norm_one, mul_one]
    calc |1 + eps d * bmpvCorrectionG model (om d)|
        ≤ 1 + |eps d| * |bmpvCorrectionG model (om d)| := by
          simpa [abs_mul] using abs_add_le 1 (eps d * bmpvCorrectionG model (om d))
      _ ≤ 1 + (1 / 2) * 2 := by gcongr; exact bmpvCorrectionG_abs_le_two model hom
      _ = 2 := by norm_num
  have hepsO : eps =O[atTop] (fun d : ℝ ↦ d ^ (-1 : ℝ)) :=
    (isBigO_const_div (3 * c2 / 16)).congr_left fun d ↦ by dsimp only [eps]; ring
  have homO : (fun d ↦ 1 - (om d) ^ 2 / 2) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [omega_eventually_bound (m := m) hk] with d ⟨hom, _⟩
    have h2 : (om d) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hom 2).trans (by norm_num)
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_of_nonneg (by linarith [sq_nonneg (om d)])]
    linarith [sq_nonneg (om d)]
  have t1 := (hrsO.mul h1eg).congr_right fun _ ↦ mul_one _
  have t2 := (isBigO_rpow_mul (by norm_num : (-1 : ℝ) + (-6) = -7)
    (by simpa using hepsO.mul homO) hrgO).trans
    (rpow_isBigO_rpow_of_le (by norm_num : (-7 : ℝ) ≤ -6))
  have t3 : (fun d ↦ 1 / 2 * eps d * model.g1 * (om d) ^ 4) =O[atTop]
      (fun d : ℝ ↦ d ^ (-6 : ℝ)) :=
    (((isBigO_rpow_mul (by norm_num : (-1 : ℝ) + (-6) = -7) hepsO hom4O).const_mul_left
      (1 / 2 * model.g1)).trans (rpow_isBigO_rpow_of_le (by norm_num : (-7 : ℝ) ≤ -6))).congr_left
      fun _ ↦ by ring
  have hmid := (t1.add t2).sub t3
  have heq : (fun d : ℝ ↦ slowSpinRho (bmpvEntropyLin model kappa c2) d m -
      (slowSpinP0 kappa + slowSpinP1 model kappa c2 / d)) =ᶠ[atTop]
      (fun d ↦ -K * d ^ (3 : ℝ) * ((Real.sqrt (1 - (om d) ^ 2) - (1 - (om d) ^ 2 / 2)) *
        (1 + eps d * bmpvCorrectionG model (om d)) +
        eps d * (1 - (om d) ^ 2 / 2) *
          (bmpvCorrectionG model (om d) - (1 + model.g1 * (om d) ^ 2)) -
        1 / 2 * eps d * model.g1 * (om d) ^ 4)) := by
    filter_upwards [omega_eventually_bound (m := m) hk] with d ⟨_, hsq, hd0⟩
    rw [slowSpinRho_def, bmpvEntropyLin_def, bmpvEntropyLin_def]; dsimp only
    have hwne := hw0.ne'; have hdne := hd0.ne'
    have hcoeff : 2 * Real.pi * w ^ (3 / 2 : ℝ) * d ^ 3 / m ^ 2 *
        (1 / 2 + eps d * (1 / 2 - model.g1)) * (om d) ^ 2 =
        slowSpinP0 kappa + slowSpinP1 model kappa c2 / d := by
      rw [hsq, slowSpinP0_eq_div_w hk, slowSpinP1_eq_div_w model hk c2]
      have hw32 := (Real.rpow_pos_of_pos hw0 (3 / 2 : ℝ)).ne'
      dsimp only [A, eps, w] at *; field_simp; rw [rpow_three_halves_sq hw0]; ring
    rw [show bmpvOmega kappa d 0 = 0 by rw [bmpvOmega_def, zero_div], zero_pow two_ne_zero,
      sub_zero, Real.sqrt_one, mul_one, bmpvCorrectionG_zero, mul_one,
      bmpvChargeQ_def, Real.mul_rpow hw0.le hd0.le, ← hcoeff,
      show 3 * w * c2 / (16 * (w * d)) = eps d by dsimp only [eps, w] at *; field_simp,
      show (d ^ (3 : ℝ)) = d ^ 3 by norm_cast, ← rpow_three_halves_sq hd0]
    dsimp only [K, om]; ring
  exact heq.isBigO.trans ((isBigO_rpow_mul (by norm_num : (3 : ℝ) + (-6) = -3)
    ((isBigO_refl (fun d : ℝ ↦ d ^ (3 : ℝ)) atTop).const_mul_left (-K)) hmid).congr_left
    fun _ ↦ by simp only [sub_eq_add_neg, neg_div, mul_assoc])

/-- Logarithmic correction `(α / 3) log(Q³ - J²)` shifts `ρ` by `p_{3/2} d^{-3/2} + O(d^{-9/2})`
(`\eqref{allp}`). -/
theorem slowSpinRho_logTerm_isBigO (alpha : ℝ) {kappa m : ℝ} (hk : 0 < kappa) (hm : m ≠ 0) :
    (fun d : ℝ ↦ slowSpinRho
      (fun d' m' ↦ alpha / 3 * Real.log ((bmpvChargeQ kappa d') ^ 3 - (bmpvSpinJ m') ^ 2)) d m -
      slowSpinP32 alpha kappa / d ^ (3 / 2 : ℝ)) =O[atTop] (fun d : ℝ ↦ d ^ (-9 / 2 : ℝ)) := by
  set w := bmpvScaleW kappa; have hw0 := bmpvScaleW_pos hk; set A := m ^ 2 / (4 * w ^ 3)
  refine IsBigO.of_bound (2 * |alpha| * A ^ 2 / (3 * m ^ 2)) ?_
  filter_upwards [eventually_ge_atTop (max 1 ((2 * A) ^ (1 / 3 : ℝ) + 1))] with d hd
  have hd0 : 0 < d := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hd)
  have hd3_ge : 2 * A ≤ d ^ 3 := calc
    2 * A = ((2 * A) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ d ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity)
        (by linarith [(le_max_right _ _).trans hd]) 3
  set u := A / d ^ 3; have hu12 : u ≤ 1 / 2 := by
    dsimp only [u]; rw [div_le_iff₀ (by positivity)]; linarith
  have h1 : 0 < 1 - u := by linarith
  have hlog : Real.log ((bmpvChargeQ kappa d) ^ 3) -
      Real.log ((bmpvChargeQ kappa d) ^ 3 - (bmpvSpinJ m) ^ 2) = -Real.log (1 - u) := by
    have hsub : (bmpvChargeQ kappa d) ^ 3 - (bmpvSpinJ m) ^ 2 =
        (bmpvChargeQ kappa d) ^ 3 * (1 - u) := by
      rw [bmpvChargeQ_def, bmpvSpinJ_def, mul_pow]; dsimp only [u, A, w]; field_simp; ring
    rw [hsub, Real.log_mul (by rw [bmpvChargeQ_def]; positivity) h1.ne']; ring
  have hlog_bd : |-Real.log (1 - u) - u| ≤ 2 * u ^ 2 := by
    have hlog_le : Real.log (1 - u) ≤ -u := by linarith [Real.log_le_sub_one_of_pos h1]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1); rw [Real.log_inv] at hinv
    have hsub1 : (1 - u)⁻¹ - 1 ≤ u + 2 * u ^ 2 := by
      rw [show (1 - u)⁻¹ - 1 = u / (1 - u) by field_simp; ring, div_le_iff₀ h1]
      nlinarith [sq_nonneg u]
    rw [abs_le]; constructor <;> linarith
  have hcoeff : d ^ (3 / 2 : ℝ) / m ^ 2 * (alpha / 3 * u) =
      slowSpinP32 alpha kappa / d ^ (3 / 2 : ℝ) := by
    rw [slowSpinP32_eq_div_w alpha hk]; dsimp only [u, A, w]
    have hw0' := hw0.ne'; have hd32' := (Real.rpow_pos_of_pos hd0 (3 / 2 : ℝ)).ne'
    field_simp; rw [rpow_three_halves_sq hd0]; ring
  have hid : slowSpinRho
      (fun d' m' ↦ alpha / 3 * Real.log ((bmpvChargeQ kappa d') ^ 3 - (bmpvSpinJ m') ^ 2)) d m -
      slowSpinP32 alpha kappa / d ^ (3 / 2 : ℝ) =
      d ^ (3 / 2 : ℝ) / m ^ 2 * (alpha / 3) * (-Real.log (1 - u) - u) := by
    rw [slowSpinRho_def, show bmpvSpinJ 0 = 0 by rw [bmpvSpinJ_def, zero_div], zero_pow two_ne_zero,
      sub_zero, ← mul_sub, ← hcoeff, ← hlog]; ring
  have hd92 : d ^ (3 / 2 : ℝ) * u ^ 2 = A ^ 2 * d ^ (-9 / 2 : ℝ) := by
    dsimp only [u]; rw [div_pow, show (d ^ 3) ^ 2 = d ^ (6 : ℕ) by ring,
      div_eq_mul_inv (A ^ 2), ← Real.rpow_natCast d 6, ← Real.rpow_neg hd0.le,
      mul_left_comm, ← Real.rpow_add hd0]; norm_num
  rw [hid, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos hd0 _), abs_of_pos (sq_pos_of_ne_zero hm),
    abs_of_pos (by norm_num : (0 : ℝ) < 3), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hd0 _)]
  calc d ^ (3 / 2 : ℝ) / m ^ 2 * (|alpha| / 3) * |-Real.log (1 - u) - u|
      ≤ d ^ (3 / 2 : ℝ) / m ^ 2 * (|alpha| / 3) * (2 * u ^ 2) := by gcongr
    _ = 2 * |alpha| * A ^ 2 / (3 * m ^ 2) * d ^ (-9 / 2 : ℝ) := by
        rw [show d ^ (3 / 2 : ℝ) / m ^ 2 * (|alpha| / 3) * (2 * u ^ 2) =
          2 * |alpha| / (3 * m ^ 2) * (d ^ (3 / 2 : ℝ) * u ^ 2) by ring, hd92]; ring

/-- Exact limit of `t̃₁(d)` for any `HigherDerivModel` (`DTgrowthpap_v1.tex:2054`). -/
theorem slowSpinTildeS1_tendsto (model : HigherDerivModel)
    {kappa c2 : ℝ} (hk : 0 < kappa) (hc2 : c2 ≠ 0) :
    Tendsto (slowSpinTildeS1 (bmpvEntropyLin model kappa c2) kappa c2)
      atTop (𝓝 (3 * (1 - 2 * model.g1))) := by
  set K := 64 * (bmpvScaleW kappa) ^ (3 / 2 : ℝ) / (Real.pi * c2)
  have hK : K * slowSpinP1 model kappa c2 = 3 * (1 - 2 * model.g1) := by
    rw [slowSpinP1_eq_div_w model hk c2]; dsimp only [K]
    have hw32 := (Real.rpow_pos_of_pos (bmpvScaleW_pos hk) (3 / 2 : ℝ)).ne'
    have hpi := Real.pi_ne_zero; field_simp
  refine tendsto_add_of_sub_mul_isBigO (by norm_num : (1 : ℝ) + (-3) = -2) (by norm_num) ?_
    ((slowSpinRho_bmpvEntropyLin_isBigO model hk one_ne_zero c2).const_mul_left K)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d _
  rw [slowSpinTildeS1_def, ← hK, Real.rpow_one]; dsimp only [K]; field_simp; ring

/-- Guica–Huang–Li–Strominger limit `t̃₁(d) → 1`. -/
theorem slowSpinTildeS1_tendsto_guica {kappa c2 : ℝ} (hk : 0 < kappa) (hc2 : c2 ≠ 0) :
    Tendsto (slowSpinTildeS1 (bmpvEntropyLin .guicaHuangLiStrominger kappa c2) kappa c2)
      atTop (𝓝 1) := by
  have h := slowSpinTildeS1_tendsto .guicaHuangLiStrominger hk hc2
  rw [HigherDerivModel.g1_guica] at h; norm_num at h; exact h

/-- Castro–Davis–Kraus–Larsen limit `t̃₁(d) → -3`. -/
theorem slowSpinTildeS1_tendsto_castro {kappa c2 : ℝ} (hk : 0 < kappa) (hc2 : c2 ≠ 0) :
    Tendsto (slowSpinTildeS1 (bmpvEntropyLin .castroDavisKrausLarsen kappa c2) kappa c2)
      atTop (𝓝 (-3)) := by
  have h := slowSpinTildeS1_tendsto .castroDavisKrausLarsen hk hc2
  rw [HigherDerivModel.g1_castro] at h; norm_num at h; exact h

/-- de Wit–Katmadas limit `t̃₁(d) → 3`. -/
theorem slowSpinTildeS1_tendsto_deWit {kappa c2 : ℝ} (hk : 0 < kappa) (hc2 : c2 ≠ 0) :
    Tendsto (slowSpinTildeS1 (bmpvEntropyLin .deWitKatmadas kappa c2) kappa c2) atTop (𝓝 3) := by
  simpa using slowSpinTildeS1_tendsto .deWitKatmadas hk hc2

/-- Cassani–Ruipérez–Turetta limit `t̃₁(d) → 5`. -/
theorem slowSpinTildeS1_tendsto_cassani {kappa c2 : ℝ} (hk : 0 < kappa) (hc2 : c2 ≠ 0) :
    Tendsto (slowSpinTildeS1 (bmpvEntropyLin .cassaniRuiperezTuretta kappa c2) kappa c2)
      atTop (𝓝 5) := by
  have h := slowSpinTildeS1_tendsto .cassaniRuiperezTuretta hk hc2
  rw [HigherDerivModel.g1_cassani] at h; norm_num at h; exact h

/-- Exact algebraic factorization of the nonlinear BMPV radicand `\eqref{Sbhfull}` in terms of
`\eqref{Sexp4}` (`cassaniRuiperezTuretta`). -/
theorem bmpvEntropyNonlin_radicand_eq (kappa c2 d m : ℝ)
    (h1 : 1 - (bmpvOmega kappa d m) ^ 2 ≠ 0) :
    let Q := bmpvChargeQ kappa d; let w := bmpvScaleW kappa; let om := bmpvOmega kappa d m
    1 + 3 * w * c2 / (8 * Q) - (1 + w * c2 / (2 * Q)) * om ^ 2 =
      (1 - om ^ 2) * (1 + 3 * w * c2 / (8 * Q) *
        bmpvCorrectionG .cassaniRuiperezTuretta om) := by
  simp only [bmpvCorrectionG_cassani]; field_simp; ring

private lemma bmpvEntropyNonlin_sub_lin_abs_le {kappa c2 d m : ℝ} (hk : 0 < kappa) (hd : 0 < d)
    (hom : |bmpvOmega kappa d m| < 1)
    (hsmall : |3 * bmpvScaleW kappa * c2 / (8 * bmpvChargeQ kappa d) *
      bmpvCorrectionG .cassaniRuiperezTuretta (bmpvOmega kappa d m)| ≤ 1 / 2) :
    |bmpvEntropyNonlin kappa c2 d m - bmpvEntropyLin .cassaniRuiperezTuretta kappa c2 d m| ≤
      2 * Real.pi * (bmpvChargeQ kappa d) ^ (3 / 2 : ℝ) *
        Real.sqrt (1 - (bmpvOmega kappa d m) ^ 2) *
        (3 * bmpvScaleW kappa * c2 / (8 * bmpvChargeQ kappa d) *
          bmpvCorrectionG .cassaniRuiperezTuretta (bmpvOmega kappa d m)) ^ 2 := by
  set Q := bmpvChargeQ kappa d; set w := bmpvScaleW kappa; set om := bmpvOmega kappa d m
  set eps := 3 * w * c2 / (8 * Q) * bmpvCorrectionG .cassaniRuiperezTuretta om
  have hQ0 : 0 < Q := mul_pos (bmpvScaleW_pos hk) hd
  have h1m : 0 < 1 - om ^ 2 := sub_pos.mpr (by
    simpa [sq_abs] using pow_lt_pow_left₀ hom (abs_nonneg _) two_ne_zero)
  have hfac := bmpvEntropyNonlin_radicand_eq kappa c2 d m h1m.ne'; dsimp only at hfac
  have hnonlin : bmpvEntropyNonlin kappa c2 d m =
      2 * Real.pi * Q ^ (3 / 2 : ℝ) * Real.sqrt (1 - om ^ 2) * Real.sqrt (1 + eps) := by
    rw [bmpvEntropyNonlin_def]; dsimp only; rw [hfac, Real.sqrt_mul h1m.le]; ring
  have hlin : bmpvEntropyLin .cassaniRuiperezTuretta kappa c2 d m =
      2 * Real.pi * Q ^ (3 / 2 : ℝ) * Real.sqrt (1 - om ^ 2) * (1 + eps / 2) := by
    rw [bmpvEntropyLin_def]; dsimp only
    rw [show 3 * w * c2 / (16 * Q) * bmpvCorrectionG .cassaniRuiperezTuretta om = eps / 2 by
      dsimp only [eps]; ring]
  rw [hnonlin, hlin, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * Q ^ (3 / 2 : ℝ) * Real.sqrt (1 - om ^ 2))]
  exact mul_le_mul_of_nonneg_left (abs_sqrt_one_add_sub_le hsmall) (by positivity)

/-- Nonlinear-to-linear correspondence `\eqref{Sbhfull}` → `\eqref{Sexp}` + `\eqref{Sexp4}` as
`c₂ → 0` at fixed `d > 0` and `|ω| < 1`. -/
theorem bmpvEntropyNonlin_sub_lin_isBigO_c2 {kappa d m : ℝ} (hk : 0 < kappa) (hd : 0 < d)
    (hom : |bmpvOmega kappa d m| < 1) :
    (fun c2 : ℝ ↦ bmpvEntropyNonlin kappa c2 d m -
      bmpvEntropyLin .cassaniRuiperezTuretta kappa c2 d m) =O[𝓝 0] (fun c2 : ℝ ↦ c2 ^ 2) := by
  set Q := bmpvChargeQ kappa d
  set K := 3 * bmpvScaleW kappa / (8 * Q) *
    bmpvCorrectionG .cassaniRuiperezTuretta (bmpvOmega kappa d m)
  refine IsBigO.of_bound (2 * Real.pi * Q ^ (3 / 2 : ℝ) *
    Real.sqrt (1 - (bmpvOmega kappa d m) ^ 2) * K ^ 2) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < 1 / (2 * (|K| + 1)) by positivity)] with
    c2 hc2
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hc2
  have hKc : |K * c2| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |K| * |c2| ≤ (|K| + 1) * (1 / (2 * (|K| + 1))) := by gcongr; linarith
      _ = 1 / 2 := by field_simp
  have hsmall : |3 * bmpvScaleW kappa * c2 / (8 * Q) *
      bmpvCorrectionG .cassaniRuiperezTuretta (bmpvOmega kappa d m)| ≤ 1 / 2 := by
    rwa [show 3 * bmpvScaleW kappa * c2 / (8 * Q) *
      bmpvCorrectionG .cassaniRuiperezTuretta (bmpvOmega kappa d m) = K * c2 by
        dsimp only [K]; ring]
  have hbd := bmpvEntropyNonlin_sub_lin_abs_le hk hd hom hsmall
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c2)]
  exact hbd.trans_eq (by dsimp only [K]; ring)

/-- Nonlinear-to-linear correspondence `\eqref{Sbhfull}` → `\eqref{Sexp}` + `\eqref{Sexp4}` as
`d → ∞` (`c₂ / Q → 0`) at fixed spin ratio `ω` (`|ω| < 1`). -/
theorem bmpvEntropyNonlin_sub_lin_div_isBigO_atTop {kappa om : ℝ} (hk : 0 < kappa) (hom : |om| < 1)
    (c2 : ℝ) :
    (fun d : ℝ ↦ bmpvEntropyNonlin kappa c2 d (2 * (bmpvScaleW kappa * d) ^ (3 / 2 : ℝ) * om) -
      bmpvEntropyLin .cassaniRuiperezTuretta kappa c2 d
        (2 * (bmpvScaleW kappa * d) ^ (3 / 2 : ℝ) * om)) =O[atTop]
      (fun d : ℝ ↦ d ^ (-1 / 2 : ℝ)) := by
  have hw0 := bmpvScaleW_pos hk; set C := 3 * c2 * bmpvCorrectionG .cassaniRuiperezTuretta om / 8
  refine IsBigO.of_bound
    (2 * Real.pi * (bmpvScaleW kappa) ^ (3 / 2 : ℝ) * Real.sqrt (1 - om ^ 2) * C ^ 2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), rpow_neg_eventually_le C] with d hd hx
  have hom_eq : bmpvOmega kappa d (2 * (bmpvScaleW kappa * d) ^ (3 / 2 : ℝ) * om) = om := by
    rw [bmpvOmega_def, bmpvChargeQ_def]
    have hq := (Real.rpow_pos_of_pos (mul_pos hw0 hd) (3 / 2 : ℝ)).ne'; field_simp
  have hwne := hw0.ne'
  have hC : 3 * bmpvScaleW kappa * c2 / (8 * bmpvChargeQ kappa d) *
      bmpvCorrectionG .cassaniRuiperezTuretta om = C / d := by
    rw [bmpvChargeQ_def]; dsimp only [C]; field_simp
  have hbd :=
    bmpvEntropyNonlin_sub_lin_abs_le hk hd (by rwa [hom_eq]) (by rw [hom_eq, hC]; exact hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show d ^ (-1 / 2 : ℝ) = d ^ (-(1 / 2 : ℝ)) by ring_nf,
    abs_of_pos (Real.rpow_pos_of_pos hd _)]
  refine hbd.trans_eq ?_; rw [hom_eq, hC, bmpvChargeQ_def, Real.mul_rpow hw0.le hd.le, div_pow]
  have hd2 : d ^ (3 / 2 : ℝ) / d ^ 2 = d ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast d 2, ← Real.rpow_sub hd]; norm_num
  linear_combination (2 * Real.pi * (bmpvScaleW kappa) ^ (3 / 2 : ℝ) *
    Real.sqrt (1 - om ^ 2) * C ^ 2) * hd2

/-- Nonlinear entropy `\eqref{Sbhfull}` shares the `t̃₁(d) → 5` slow-spinning limit of
`\eqref{Sexp4}` (`cassaniRuiperezTuretta`). -/
theorem slowSpinTildeS1_nonlin_tendsto_five {kappa c2 : ℝ} (hk : 0 < kappa) (hc2 : c2 ≠ 0) :
    Tendsto (slowSpinTildeS1 (bmpvEntropyNonlin kappa c2) kappa c2) atTop (𝓝 5) := by
  set w := bmpvScaleW kappa; have hw0 := bmpvScaleW_pos hk
  set A := 1 / (4 * w ^ 3); set K := 64 * w ^ (3 / 2 : ℝ) / (Real.pi * c2)
  let a := fun d : ℝ ↦ 3 * c2 / (8 * d); let b := fun d : ℝ ↦ c2 / (2 * d)
  let z := fun d : ℝ ↦ ((1 + b d) / (1 + a d)) * (A / d ^ 3)
  have ha0 : Tendsto a atTop (𝓝 0) :=
    (tendsto_const_div_atTop (3 * c2 / 8)).congr fun d ↦ by dsimp only [a]; ring
  have hb0 : Tendsto b atTop (𝓝 0) :=
    (tendsto_const_div_atTop (c2 / 2)).congr fun d ↦ by dsimp only [b]; ring
  have haO : a =O[atTop] (fun d : ℝ ↦ d ^ (-1 : ℝ)) :=
    (isBigO_const_div (3 * c2 / 8)).congr_left fun d ↦ by dsimp only [a]; ring
  have hzO : z =O[atTop] (fun d : ℝ ↦ d ^ (-3 : ℝ)) := by
    simpa [z, div_eq_mul_inv] using
      ((isBigO_one_add_of_tendsto_zero hb0).mul (inv_one_add_isBigO_one ha0)).mul
        (isBigO_const_div_pow A 3)
  have hsqzO := sqrt_one_add_sub_isBigO (by norm_num : (0 : ℝ) < 3) hzO.neg_left
  norm_num only at hsqzO
  have hsqa_u0 : Tendsto (fun d ↦ Real.sqrt (1 + a d) - 1) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add ha0).sqrt.sub_const 1
  have hsqa_bd : (fun d ↦ Real.sqrt (1 + a d)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isBigO_one_add_of_tendsto_zero hsqa_u0).congr_left fun _ ↦ by ring
  have hsqa_inv : (fun d ↦ (Real.sqrt (1 + a d))⁻¹) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (inv_one_add_isBigO_one hsqa_u0).congr_left fun _ ↦ by ring
  have hsqaO := sqrt_one_add_sub_isBigO one_pos haO; norm_num only at hsqaO
  have hdiffO : (fun d ↦ (1 + b d) / Real.sqrt (1 + a d) - (1 + 5 * c2 / (16 * d))) =O[atTop]
      (fun d : ℝ ↦ d ^ (-2 : ℝ)) := by
    have h1 : (fun d ↦ (1 + 5 * c2 / (16 * d)) * (Real.sqrt (1 + a d) - (1 + a d / 2))) =O[atTop]
        (fun d : ℝ ↦ d ^ (-2 : ℝ)) :=
      ((isBigO_one_add_of_tendsto_zero ((tendsto_const_div_atTop (5 * c2 / 16)).congr
        fun d ↦ by ring)).mul hsqaO).congr_right fun _ ↦ one_mul _
    have h2 : (fun d ↦ 5 * c2 / (16 * d) * (a d / 2)) =O[atTop] (fun d : ℝ ↦ d ^ (-2 : ℝ)) :=
      isBigO_rpow_mul (by norm_num : (-1 : ℝ) + (-1) = -2)
        ((isBigO_const_div (5 * c2 / 16)).congr_left fun d ↦ by ring)
        ((haO.const_mul_left (1 / 2)).congr_left fun d ↦ by dsimp only [a]; ring)
    have hnum : (fun d ↦ (1 + b d) - (1 + 5 * c2 / (16 * d)) * Real.sqrt (1 + a d)) =O[atTop]
        (fun d : ℝ ↦ d ^ (-2 : ℝ)) :=
      (h1.add h2).neg_left.congr_left fun d ↦ by dsimp only [a, b]; ring
    refine (hnum.mul hsqa_inv).congr' ?_ (Eventually.of_forall fun _ ↦ mul_one _)
    have hsq1 : Tendsto (fun d ↦ Real.sqrt (1 + a d)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add ha0).sqrt
    filter_upwards [hsq1.eventually
      (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))] with d hd
    rw [Real.dist_eq, abs_lt] at hd; have hs : Real.sqrt (1 + a d) ≠ 0 := by linarith
    field_simp
  have ht2 : (fun d ↦ 2 * Real.pi * w ^ (3 / 2 : ℝ) * d ^ (3 : ℝ) * Real.sqrt (1 + a d) *
      (Real.sqrt (1 + (-z d)) - (1 + (-z d) / 2))) =O[atTop] (fun d : ℝ ↦ d ^ (-2 : ℝ)) := by
    have hpre : (fun d ↦ 2 * Real.pi * w ^ (3 / 2 : ℝ) * d ^ (3 : ℝ) * Real.sqrt (1 + a d))
        =O[atTop] (fun d : ℝ ↦ d ^ (3 : ℝ)) :=
      (((isBigO_refl (fun d : ℝ ↦ d ^ (3 : ℝ)) atTop).const_mul_left
        (2 * Real.pi * w ^ (3 / 2 : ℝ))).mul hsqa_bd).congr_right fun _ ↦ mul_one _
    exact ((isBigO_rpow_mul (by norm_num : (3 : ℝ) + (-6) = -3) hpre hsqzO).trans
      (rpow_isBigO_rpow_of_le (by norm_num : (-3 : ℝ) ≤ -2))).congr_left fun d ↦ by ring
  have hrhoO : (fun d ↦ slowSpinRho (bmpvEntropyNonlin kappa c2) d 1 -
      (slowSpinP0 kappa + slowSpinP1 .cassaniRuiperezTuretta kappa c2 / d)) =O[atTop]
      (fun d : ℝ ↦ d ^ (-2 : ℝ)) := by
    have heq : (fun d ↦ slowSpinRho (bmpvEntropyNonlin kappa c2) d 1 -
        (slowSpinP0 kappa + slowSpinP1 .cassaniRuiperezTuretta kappa c2 / d)) =ᶠ[atTop]
        (fun d ↦ slowSpinP0 kappa * ((1 + b d) / Real.sqrt (1 + a d) - (1 + 5 * c2 / (16 * d))) -
          2 * Real.pi * w ^ (3 / 2 : ℝ) * d ^ (3 : ℝ) * Real.sqrt (1 + a d) *
            (Real.sqrt (1 + (-z d)) - (1 + (-z d) / 2))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        ha0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with d hd0 ha
      rw [dist_zero_right, Real.norm_eq_abs] at ha
      have h1a : 0 < 1 + a d := by linarith [(abs_lt.mp ha).1]
      have hs0 : Real.sqrt (1 + a d) ≠ 0 := (Real.sqrt_pos.mpr h1a).ne'
      have hs_sq : Real.sqrt (1 + a d) ^ 2 = 1 + a d := Real.sq_sqrt h1a.le
      have hw32 := (Real.rpow_pos_of_pos hw0 (3 / 2 : ℝ)).ne'
      have hw3 := rpow_three_halves_sq hw0; have hd3 := rpow_three_halves_sq hd0
      have hwne := hw0.ne'; have hdne := hd0.ne'; have h1ane := h1a.ne'; have hpi := Real.pi_ne_zero
      have harg1 : 1 + 3 * bmpvScaleW kappa * c2 / (8 * (bmpvScaleW kappa * d)) -
          (1 + bmpvScaleW kappa * c2 / (2 * (bmpvScaleW kappa * d))) * (bmpvOmega kappa d 1) ^ 2 =
          (1 + a d) * (1 - z d) := by
        rw [bmpvOmega_def, bmpvChargeQ_def, Real.mul_rpow hw0.le hd0.le, div_pow, one_pow,
          mul_pow, mul_pow, hw3, hd3]
        dsimp only [z]; field_simp [h1ane]; dsimp only [a, b, A, w]; field_simp; ring
      have h1_eq : Real.sqrt (1 + a d) * (z d / 2) =
          (1 + b d) / Real.sqrt (1 + a d) * (A / (2 * d ^ 3)) := by
        dsimp only [z]; field_simp; rw [hs_sq]
      have hp0_eq : 2 * Real.pi * w ^ (3 / 2 : ℝ) * d ^ (3 : ℝ) * (A / (2 * d ^ 3)) =
          slowSpinP0 kappa := by
        rw [slowSpinP0_eq_div_w hk, show d ^ (3 : ℝ) = d ^ 3 by norm_cast]
        dsimp only [A, w]; field_simp; rw [hw3]
      have hp_eq : slowSpinP0 kappa + slowSpinP1 .cassaniRuiperezTuretta kappa c2 / d =
          slowSpinP0 kappa * (1 + 5 * c2 / (16 * d)) := by
        rw [slowSpinP0_eq_div_w hk, slowSpinP1_eq_div_w .cassaniRuiperezTuretta hk c2,
          HigherDerivModel.g1_cassani]; field_simp; ring
      rw [slowSpinRho_def, one_pow, div_one, bmpvEntropyNonlin_def, bmpvEntropyNonlin_def]
      simp only []
      rw [bmpvChargeQ_def, harg1,
        show 3 * bmpvScaleW kappa * c2 / (8 * (bmpvScaleW kappa * d)) = a d by
          dsimp only [a]; field_simp, show bmpvOmega kappa d 0 = 0 by
        rw [bmpvOmega_def, zero_div], zero_pow two_ne_zero, mul_zero, sub_zero,
        Real.mul_rpow hw0.le hd0.le, Real.sqrt_mul h1a.le, hp_eq,
        show (d ^ (3 : ℝ)) = d ^ 3 by norm_cast]
      have hmain : d ^ (3 / 2 : ℝ) * (2 * Real.pi * (w ^ (3 / 2 : ℝ) * d ^ (3 / 2 : ℝ)) *
            Real.sqrt (1 + a d) - 2 * Real.pi * (w ^ (3 / 2 : ℝ) * d ^ (3 / 2 : ℝ)) *
            (Real.sqrt (1 + a d) * Real.sqrt (1 - z d))) =
          2 * Real.pi * w ^ (3 / 2 : ℝ) * d ^ 3 * (Real.sqrt (1 + a d) * (z d / 2)) -
          2 * Real.pi * w ^ (3 / 2 : ℝ) * d ^ 3 * Real.sqrt (1 + a d) *
            (Real.sqrt (1 + (-z d)) - (1 + (-z d) / 2)) := by
        rw [← hd3, show 1 + (-z d) = 1 - z d by ring,
          show 1 + (-z d) / 2 = 1 - z d / 2 by ring]; ring
      rw [hmain, h1_eq,
        show 2 * Real.pi * w ^ (3 / 2 : ℝ) * d ^ 3 * ((1 + b d) / Real.sqrt (1 + a d) *
          (A / (2 * d ^ 3))) = (2 * Real.pi * w ^ (3 / 2 : ℝ) * d ^ (3 : ℝ) * (A / (2 * d ^ 3))) *
          ((1 + b d) / Real.sqrt (1 + a d)) by
          rw [show (d ^ (3 : ℝ)) = d ^ 3 by norm_cast]; ring,
        hp0_eq]
      dsimp only [w]; ring
    exact heq.isBigO.trans ((hdiffO.const_mul_left (slowSpinP0 kappa)).sub ht2)
  have hK : K * slowSpinP1 .cassaniRuiperezTuretta kappa c2 = 5 := by
    rw [slowSpinP1_eq_div_w .cassaniRuiperezTuretta hk c2, HigherDerivModel.g1_cassani]
    dsimp only [K]; have hw32 := (Real.rpow_pos_of_pos hw0 (3 / 2 : ℝ)).ne'
    have hpi := Real.pi_ne_zero; field_simp; ring
  refine tendsto_add_of_sub_mul_isBigO (by norm_num : (1 : ℝ) + (-2) = -1) (by norm_num) ?_
    (hrhoO.const_mul_left K)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d _
  rw [slowSpinTildeS1_def, ← hK, Real.rpow_one]; dsimp only [K]; field_simp; ring

/-- Real-argument continuation of `ensembleRatio` (`\eqref{newindex-def}`, `\eqref{2549}`):
`R(g, m) = 2(m + 1)(2g + 3) / ((g + m + 2)(g + m + 3))` for continuous saddle genus `g : ℝ`
and spin `m : ℝ`. -/
@[expose] noncomputable def ensembleRatioReal (g m : ℝ) : ℝ :=
  2 * (m + 1) * (2 * g + 3) / ((g + m + 2) * (g + m + 3))

/-- Definitional unfolding of `ensembleRatioReal`. -/
theorem ensembleRatioReal_def (g m : ℝ) :
    ensembleRatioReal g m = 2 * (m + 1) * (2 * g + 3) / ((g + m + 2) * (g + m + 3)) := rfl

/-- Exact agreement of `ensembleRatio` and `ensembleRatioReal` on `(g : ℕ)` and `(m : ℤ)`. -/
@[simp] theorem ensembleRatio_eq_real (g : ℕ) (m : ℤ) :
    ensembleRatio g m = ensembleRatioReal (g : ℝ) (m : ℝ) := rfl

/-- Classical spinning-to-static BMPV entropy ratio
`S₀^{bh}(d, m) / S₀^{bh}(d, 0) = √(1 - ω²)` (`\eqref{Sbh}`, `DTgrowthpap_v1.tex:1780`). -/
theorem bmpvEntropy0_div_zero_spin {kappa d m : ℝ} (hk : 0 < kappa) (hd : 0 < d)
    (hom : |bmpvOmega kappa d m| < 1) :
    bmpvEntropy0 kappa d m / bmpvEntropy0 kappa d 0 =
      Real.sqrt (1 - (bmpvOmega kappa d m) ^ 2) := by
  have hw0 := bmpvScaleW_pos hk
  have hQ0 : 0 < bmpvChargeQ kappa d := mul_pos hw0 hd
  have hQ3 : (bmpvChargeQ kappa d) ^ 3 = ((bmpvChargeQ kappa d) ^ (3 / 2 : ℝ)) ^ 2 :=
    (rpow_three_halves_sq hQ0).symm
  have hJ : bmpvSpinJ m = (bmpvChargeQ kappa d) ^ (3 / 2 : ℝ) * bmpvOmega kappa d m := by
    rw [bmpvOmega_def, bmpvSpinJ_def]
    have hq := (Real.rpow_pos_of_pos hQ0 (3 / 2 : ℝ)).ne'; field_simp
  have h1m : 0 < 1 - (bmpvOmega kappa d m) ^ 2 := sub_pos.mpr (by
    simpa [sq_abs] using pow_lt_pow_left₀ hom (abs_nonneg _) two_ne_zero)
  have hJ0 : bmpvSpinJ 0 = 0 := by rw [bmpvSpinJ_def, zero_div]
  rw [bmpvEntropy0_def, bmpvEntropy0_def, hJ0, zero_pow two_ne_zero, sub_zero,
    hJ, hQ3,
    show ((bmpvChargeQ kappa d) ^ (3 / 2 : ℝ)) ^ 2 -
        ((bmpvChargeQ kappa d) ^ (3 / 2 : ℝ) * bmpvOmega kappa d m) ^ 2 =
        ((bmpvChargeQ kappa d) ^ (3 / 2 : ℝ)) ^ 2 * (1 - (bmpvOmega kappa d m) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_pos_of_pos hQ0 (3 / 2 : ℝ)).le]
  have hq := (Real.rpow_pos_of_pos hQ0 (3 / 2 : ℝ)).ne'
  have hpi := Real.pi_ne_zero
  field_simp

/-- Static diagnostic sequence `s₀(d) = S(d) / (b₀ d^{3/2}) - 1` (`\eqref{defss}`,
`DTgrowthpap_v1.tex:1884`). -/
@[expose] noncomputable def staticDiagS0 (S : ℝ → ℝ) (kappa d : ℝ) : ℝ :=
  S d / (staticB0 kappa * d ^ (3 / 2 : ℝ)) - 1

/-- Definitional unfolding of `staticDiagS0`. -/
theorem staticDiagS0_def (S : ℝ → ℝ) (kappa d : ℝ) :
    staticDiagS0 S kappa d = S d / (staticB0 kappa * d ^ (3 / 2 : ℝ)) - 1 := rfl

/-- Static subleading diagnostic sequence `s₁(d) = (S(d) - b₀ d^{3/2}) / (b₁ d^{1/2}) - 1`
(`\eqref{defss}`, `DTgrowthpap_v1.tex:1886`). -/
@[expose] noncomputable def staticDiagS1 (S : ℝ → ℝ) (kappa c2 d : ℝ) : ℝ :=
  (S d - staticB0 kappa * d ^ (3 / 2 : ℝ)) / (staticB1 kappa c2 * d ^ (1 / 2 : ℝ)) - 1

/-- Definitional unfolding of `staticDiagS1`. -/
theorem staticDiagS1_def (S : ℝ → ℝ) (kappa c2 d : ℝ) :
    staticDiagS1 S kappa c2 d =
      (S d - staticB0 kappa * d ^ (3 / 2 : ℝ)) / (staticB1 kappa c2 * d ^ (1 / 2 : ℝ)) - 1 := rfl

/-- Static logarithmic diagnostic sequence
`s_{log}(d) = (S(d) - b₀ d^{3/2} - b₁ d^{1/2}) / log d` (`\eqref{def-slog}`,
`DTgrowthpap_v1.tex:1947`). -/
@[expose] noncomputable def staticDiagSLog (S : ℝ → ℝ) (kappa c2 d : ℝ) : ℝ :=
  (S d - staticB0 kappa * d ^ (3 / 2 : ℝ) - staticB1 kappa c2 * d ^ (1 / 2 : ℝ)) / Real.log d

/-- Definitional unfolding of `staticDiagSLog`. -/
theorem staticDiagSLog_def (S : ℝ → ℝ) (kappa c2 d : ℝ) :
    staticDiagSLog S kappa c2 d =
      (S d - staticB0 kappa * d ^ (3 / 2 : ℝ) - staticB1 kappa c2 * d ^ (1 / 2 : ℝ)) /
        Real.log d := rfl

/-- Ensemble-difference logarithmic diagnostic sequence
`s_{Δ log}(d) = (S₁(d) - S₂(d)) / log d` (`\eqref{def-sdlog}`, `DTgrowthpap_v1.tex:1990`). -/
@[expose] noncomputable def staticDiagSDLog (S₁ S₂ : ℝ → ℝ) (d : ℝ) : ℝ :=
  (S₁ d - S₂ d) / Real.log d

/-- Definitional unfolding of `staticDiagSDLog`. -/
theorem staticDiagSDLog_def (S₁ S₂ : ℝ → ℝ) (d : ℝ) :
    staticDiagSDLog S₁ S₂ d = (S₁ d - S₂ d) / Real.log d := rfl

/-- Convergence of the static diagnostics `s₀(d) → 0`, `s₁(d) → 0`, `s_{log}(d) → α`, and
`s_{Δ log}(d) → γ = 3/2` on the asymptotic static entropy ansatz
`\eqref{expOm5}`–`\eqref{def-sdlog}`. -/
theorem staticDiag_tendsto_limits {kappa c2 alpha beta beta' : ℝ} (hk : 0 < kappa) (hc2 : c2 ≠ 0) :
    let S := fun d : ℝ ↦
      staticB0 kappa * d ^ (3 / 2 : ℝ) + staticB1 kappa c2 * d ^ (1 / 2 : ℝ) +
        alpha * Real.log d + beta
    let Stilde := fun d : ℝ ↦
      staticB0 kappa * d ^ (3 / 2 : ℝ) + staticB1 kappa c2 * d ^ (1 / 2 : ℝ) +
        (alpha - 3 / 2) * Real.log d + beta'
    Tendsto (staticDiagS0 S kappa) atTop (𝓝 0) ∧
      Tendsto (staticDiagS1 S kappa c2) atTop (𝓝 0) ∧
      Tendsto (staticDiagSLog S kappa c2) atTop (𝓝 alpha) ∧
      Tendsto (staticDiagSDLog S Stilde) atTop (𝓝 (3 / 2 : ℝ)) := by
  intro S Stilde
  have hb0 : 0 < staticB0 kappa := by rw [staticB0_def]; positivity [Real.pi_pos]
  have hb1 : staticB1 kappa c2 ≠ 0 := by
    rw [staticB1_def]
    exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hc2)
      (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne')
  have hlog_div : ∀ p : ℝ, 0 < p → Tendsto (fun d : ℝ ↦ Real.log d / d ^ p) atTop (𝓝 0) :=
    fun p hp ↦ (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcon : staticDiagS0 S kappa =ᶠ[atTop] fun d : ℝ ↦
        (staticB1 kappa c2 / staticB0 kappa) * (d ^ (1 : ℝ))⁻¹ +
          (alpha / staticB0 kappa) * (Real.log d / d ^ (3 / 2 : ℝ)) +
          (beta / staticB0 kappa) * (d ^ (3 / 2 : ℝ))⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
      rw [staticDiagS0_def]; dsimp only [S]
      have hd12 : d ^ (1 / 2 : ℝ) / d ^ (3 / 2 : ℝ) = (d ^ (1 : ℝ))⁻¹ := by
        rw [← Real.rpow_sub hd, ← Real.rpow_neg hd.le]; norm_num
      have hb0_ne := hb0.ne'
      have hd32_ne := (Real.rpow_pos_of_pos hd (3 / 2 : ℝ)).ne'
      calc (staticB0 kappa * d ^ (3 / 2 : ℝ) + staticB1 kappa c2 * d ^ (1 / 2 : ℝ) +
              alpha * Real.log d + beta) / (staticB0 kappa * d ^ (3 / 2 : ℝ)) - 1
          = (staticB1 kappa c2 / staticB0 kappa) * (d ^ (1 / 2 : ℝ) / d ^ (3 / 2 : ℝ)) +
              (alpha / staticB0 kappa) * (Real.log d / d ^ (3 / 2 : ℝ)) +
              (beta / staticB0 kappa) * (d ^ (3 / 2 : ℝ))⁻¹ := by field_simp; ring
        _ = _ := by rw [hd12]
    exact (tendsto_congr' hcon).mpr (by
      simpa using (((tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        (tendsto_rpow_atTop zero_lt_one))).add
        (tendsto_const_nhds.mul (hlog_div (3 / 2) (by norm_num)))).add
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2))))))
  · have hcon : staticDiagS1 S kappa c2 =ᶠ[atTop] fun d : ℝ ↦
        (alpha / staticB1 kappa c2) * (Real.log d / d ^ (1 / 2 : ℝ)) +
          (beta / staticB1 kappa c2) * (d ^ (1 / 2 : ℝ))⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
      rw [staticDiagS1_def]; dsimp only [S]
      have hd12_ne := (Real.rpow_pos_of_pos hd (1 / 2 : ℝ)).ne'
      field_simp; ring
    exact (tendsto_congr' hcon).mpr (by
      simpa using (tendsto_const_nhds.mul (hlog_div (1 / 2) (by norm_num))).add
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)))))
  · have hcon : staticDiagSLog S kappa c2 =ᶠ[atTop] fun d : ℝ ↦ alpha + beta / Real.log d := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with d hd
      rw [staticDiagSLog_def]; dsimp only [S]
      have hl := (Real.log_pos hd).ne'; field_simp; ring
    exact (tendsto_congr' hcon).mpr (by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop))
  · have hcon : staticDiagSDLog S Stilde =ᶠ[atTop] fun d : ℝ ↦
        (3 / 2 : ℝ) + (beta - beta') / Real.log d := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with d hd
      rw [staticDiagSDLog_def]; dsimp only [S, Stilde]
      have hl := (Real.log_pos hd).ne'; field_simp; ring
    exact (tendsto_congr' hcon).mpr (by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop))

/-- First slow-spinning diagnostic sequence `s̃₀(d) = ρ(d, 1) / p₀ - 1`
(`\eqref{2047}`, `DTgrowthpap_v1.tex:2047`). -/
@[expose] noncomputable def slowSpinTildeS0 (S : ℝ → ℝ → ℝ) (kappa d : ℝ) : ℝ :=
  slowSpinRho S d 1 / slowSpinP0 kappa - 1

/-- Definitional unfolding of `slowSpinTildeS0`. -/
theorem slowSpinTildeS0_def (S : ℝ → ℝ → ℝ) (kappa d : ℝ) :
    slowSpinTildeS0 S kappa d = slowSpinRho S d 1 / slowSpinP0 kappa - 1 := rfl

/-- On every four-derivative model `bmpvEntropyLin model`, `slowSpinTildeS0 → 0` as `d → ∞`
(`DTgrowthpap_v1.tex:2047–2051`). -/
theorem slowSpinTildeS0_tendsto_zero (model : HigherDerivModel) {kappa : ℝ} (hk : 0 < kappa)
    (c2 : ℝ) :
    Tendsto (fun d : ℝ ↦ slowSpinTildeS0 (bmpvEntropyLin model kappa c2) kappa d)
      atTop (𝓝 0) := by
  have hp0 : 0 < slowSpinP0 kappa := by rw [slowSpinP0_def]; positivity [Real.pi_pos]
  have hrho : Tendsto (fun d : ℝ ↦ slowSpinRho (bmpvEntropyLin model kappa c2) d 1)
      atTop (𝓝 (slowSpinP0 kappa)) := by
    have hbig := (slowSpinRho_bmpvEntropyLin_isBigO model hk one_ne_zero c2).trans_tendsto
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3))
    have hc1 : Tendsto (fun d : ℝ ↦ slowSpinP0 kappa + slowSpinP1 model kappa c2 / d)
        atTop (𝓝 (slowSpinP0 kappa)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop (slowSpinP1 model kappa c2))
    simpa using (hc1.add hbig).congr fun d ↦ by ring
  simpa [slowSpinTildeS0_def, div_self hp0.ne'] using
    (hrho.div_const (slowSpinP0 kappa)).sub_const 1


end Papers.arxiv_2605_19552
