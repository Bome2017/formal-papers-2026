module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Winkle, "Minimal-Norm Extensions of
   Stationary Kernels on Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning",
   arXiv:2608.04853v1, https://arxiv.org/abs/2608.04853v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.Analysis.SumIntegralComparisons
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Periodic Series Bounds for Gaussian and Sobolev Spectral Densities

This module formalizes the periodic series summability and two-sided spectral-ratio bounds from
Appendix A (`appendix.tex`) and the two-dimensional lattice spectral-density summability used in
Section 4.3 (`examples.tex`) of Daniel Winkle, *"Minimal-Norm Extensions of Stationary Kernels on
Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning"* (`arXiv:2608.04853v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Nonnegative `ℓ¹` quadratic bound**: `summable_sq_of_nonneg`, `tsum_sq_le_sq_tsum`, and
   `tsum_sq_div_sq_tsum_le_one`.
2. **Gaussian periodic series and spectral ratio (`lem:Gaussianupperandlowerbound`)**:
   `gaussianPeriodSum`, `gaussianSpectralRatio`, summability, positivity, uniform upper bound
   `1 + √π * h` on `[0, 1/h]`, and two-sided bounds on `[0, 1/h)`.
3. **Sobolev periodic series and spectral ratio (`lem:Sobolevupperandlowerbound`)**:
   `sobolevPeriodSum`, `sobolevSpectralRatio`, summability for `τ > 1/2`, positivity, uniform
   upper bound `2 * (1 + Cτ * h)` on `[0, 1/h)`, and two-sided bounds on `[0, 1/h)`.
4. **Two-dimensional Sobolev lattice spectral density**: `sobolevSpectralDensity2D`, summability
   for `τ > 1` (hence `τ > 2`), and `MemLp` in `L¹` and `L∞` with respect to `Measure.count`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Real

namespace Papers.arxiv_2608_04853

/-! ### 1. General Nonnegative `ℓ¹` Quadratic-to-Square Bound -/

section NonnegL1Bound

/-- If `a : ι → ℝ` is nonnegative and summable, then `fun i ↦ a i ^ 2` is summable. -/
theorem summable_sq_of_nonneg {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hsum : Summable a) : Summable (fun i ↦ a i ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i ↦ sq_nonneg (a i)) (fun i ↦ ?_)
    (hsum.mul_left (∑' j, a j))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hsum.le_tsum i fun j _ ↦ ha j) (ha i)

/-- For any nonnegative summable sequence `a : ι → ℝ`, `∑' i, a i ^ 2 ≤ (∑' i, a i) ^ 2`. -/
theorem tsum_sq_le_sq_tsum {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hsum : Summable a) : (∑' i, a i ^ 2) ≤ (∑' i, a i) ^ 2 := by
  have hsq : Summable (fun i ↦ a i ^ 2) := summable_sq_of_nonneg ha hsum
  calc
    (∑' i, a i ^ 2) ≤ ∑' i, (∑' j, a j) * a i := by
      refine hsq.tsum_le_tsum (fun i ↦ ?_) (hsum.mul_left (∑' j, a j))
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hsum.le_tsum i fun j _ ↦ ha j) (ha i)
    _ = (∑' j, a j) * (∑' i, a i) := tsum_mul_left
    _ = (∑' i, a i) ^ 2 := by rw [sq]

/-- For any nonnegative summable sequence `a : ι → ℝ`,
`(∑' i, a i ^ 2) / (∑' i, a i) ^ 2 ≤ 1`. -/
theorem tsum_sq_div_sq_tsum_le_one {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hsum : Summable a) : (∑' i, a i ^ 2) / (∑' i, a i) ^ 2 ≤ 1 :=
  div_le_one_of_le₀ (tsum_sq_le_sq_tsum ha hsum) (sq_nonneg _)

end NonnegL1Bound

/-! ### 2. Integer Series Splitting and Integral Shift Helpers -/

section Helpers

private lemma summable_int_iff_nat {f : ℤ → ℝ} :
    Summable f ↔ Summable (fun n : ℕ ↦ f n) ∧ Summable (fun n : ℕ ↦ f (-(n + 1 : ℤ))) := by
  rw [← Equiv.summable_iff Equiv.intEquivNatSumNat.symm]
  have h1 : (f ∘ Equiv.intEquivNatSumNat.symm) ∘ Sum.inl = fun n : ℕ ↦ f n := by
    ext n; simp [Equiv.intEquivNatSumNat]
  have h2 : (f ∘ Equiv.intEquivNatSumNat.symm) ∘ Sum.inr = fun n : ℕ ↦ f (-(n + 1 : ℤ)) := by
    ext n; simp [Equiv.intEquivNatSumNat, Int.negSucc_eq]
  constructor
  · intro hf
    exact ⟨h1 ▸ hf.comp_injective Sum.inl_injective, h2 ▸ hf.comp_injective Sum.inr_injective⟩
  · rintro ⟨hpos, hneg⟩
    exact Summable.sum _ (h1 ▸ hpos) (h2 ▸ hneg)

private lemma tsum_int_eq_nat_add_neg {f : ℤ → ℝ} (hf : Summable f) :
    (∑' j : ℤ, f j) = (∑' n : ℕ, f n) + (∑' n : ℕ, f (-(n + 1 : ℤ))) := by
  obtain ⟨hpos, hneg⟩ := summable_int_iff_nat.mp hf
  have h1 : (f ∘ Equiv.intEquivNatSumNat.symm) ∘ Sum.inl = fun n : ℕ ↦ f n := by
    ext n; simp [Equiv.intEquivNatSumNat]
  have h2 : (f ∘ Equiv.intEquivNatSumNat.symm) ∘ Sum.inr = fun n : ℕ ↦ f (-(n + 1 : ℤ)) := by
    ext n; simp [Equiv.intEquivNatSumNat, Int.negSucc_eq]
  rw [← Equiv.tsum_eq Equiv.intEquivNatSumNat.symm, Summable.tsum_sum (h1 ▸ hpos) (h2 ▸ hneg)]
  simp [Equiv.intEquivNatSumNat, Int.negSucc_eq]

private lemma tsum_int_split_four {f : ℤ → ℝ} (hf : Summable f) :
    (∑' j : ℤ, f j) =
      f 0 + f (-1) + (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) +
        (∑' n : ℕ, f (-((n + 2 : ℕ) : ℤ))) := by
  obtain ⟨hpos, hneg⟩ := summable_int_iff_nat.mp hf
  rw [tsum_int_eq_nat_add_neg hf, hpos.tsum_eq_zero_add, hneg.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add]
  have h1 : ∀ n : ℕ, f (-(((n + 1 : ℕ) : ℤ) + 1)) = f (-((n + 2 : ℕ) : ℤ)) := fun n ↦ by
    congr 1
  simp_rw [h1]
  ring

private lemma integral_Ioi_add_left (g : ℝ → ℝ) (t : ℝ) :
    (∫ x in Ioi (0 : ℝ), g (t + x)) = ∫ u in Ioi t, g u := by
  have hpre : (fun x : ℝ ↦ t + x) ⁻¹' Ioi t = Ioi (0 : ℝ) := by
    ext x
    simp
  rw [← hpre]
  exact (measurePreserving_add_left volume t).setIntegral_preimage_emb
    (measurableEmbedding_addLeft t) g (Ioi t)

end Helpers

/-! ### 3. Gaussian Periodic Series and Spectral Ratio -/

section GaussianBounds

/-- Periodized Gaussian spectral sum `∑_{j ∈ ℤ} exp(-(t + j / h)^2)`. -/
@[expose] def gaussianPeriodSum (h t : ℝ) : ℝ :=
  ∑' j : ℤ, Real.exp (-(t + (j : ℝ) / h) ^ 2)

/-- Unapplied definitional equation for `gaussianPeriodSum`. -/
theorem gaussianPeriodSum_def (h : ℝ) :
    gaussianPeriodSum h = fun t ↦ ∑' j : ℤ, Real.exp (-(t + (j : ℝ) / h) ^ 2) :=
  rfl

/-- Applied definitional equation for `gaussianPeriodSum`. -/
theorem gaussianPeriodSum_apply (h t : ℝ) :
    gaussianPeriodSum h t = ∑' j : ℤ, Real.exp (-(t + (j : ℝ) / h) ^ 2) :=
  rfl

/-- Gaussian spectral conditioning ratio
`(∑_{j ∈ ℤ} exp(-2 (t + j / h)^2)) / (∑_{j ∈ ℤ} exp(-(t + j / h)^2))^2`. -/
@[expose] def gaussianSpectralRatio (h t : ℝ) : ℝ :=
  (∑' j : ℤ, Real.exp (-2 * (t + (j : ℝ) / h) ^ 2)) / (gaussianPeriodSum h t) ^ 2

/-- Unapplied definitional equation for `gaussianSpectralRatio`. -/
theorem gaussianSpectralRatio_def (h : ℝ) :
    gaussianSpectralRatio h =
      fun t ↦ (∑' j : ℤ, Real.exp (-2 * (t + (j : ℝ) / h) ^ 2)) / (gaussianPeriodSum h t) ^ 2 :=
  rfl

/-- Applied definitional equation for `gaussianSpectralRatio`. -/
theorem gaussianSpectralRatio_apply (h t : ℝ) :
    gaussianSpectralRatio h t =
      (∑' j : ℤ, Real.exp (-2 * (t + (j : ℝ) / h) ^ 2)) / (gaussianPeriodSum h t) ^ 2 :=
  rfl

private lemma antitoneOn_gaussian_shift {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    AntitoneOn (fun x : ℝ ↦ Real.exp (-(a + c * x) ^ 2)) (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  apply Real.exp_le_exp.mpr
  have h0 : 0 ≤ a + c * x := by nlinarith [mul_nonneg hc.le hx]
  have hle : a + c * x ≤ a + c * y := by nlinarith [mul_le_mul_of_nonneg_left hxy hc.le]
  nlinarith

private lemma integrableOn_Ioi_gaussian_shift {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(a + c * x) ^ 2)) (Ioi 0) := by
  have hint : Integrable (fun u : ℝ ↦ Real.exp (-1 * u ^ 2)) :=
    integrable_exp_neg_mul_sq zero_lt_one
  have hcomp : Integrable (fun x : ℝ ↦ Real.exp (-1 * (a + c * x) ^ 2)) :=
    (hint.comp_add_left a).comp_mul_left' hc.ne'
  refine hcomp.integrableOn.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  ring_nf

/-- For every `h > 0` and `t : ℝ`, the Gaussian periodic series terms are summable over `ℤ`. -/
theorem summable_gaussianPeriodTerm {h : ℝ} (hh : 0 < h) (t : ℝ) :
    Summable (fun j : ℤ ↦ Real.exp (-(t + (j : ℝ) / h) ^ 2)) := by
  rw [summable_int_iff_nat]
  have hc : 0 < 1 / h := one_div_pos.mpr hh
  constructor
  · obtain ⟨N, hN⟩ := exists_nat_ge (|t| * h)
    have hshift : Summable (fun n : ℕ ↦ Real.exp (-(t + ((n + N : ℕ) : ℝ) / h) ^ 2)) := by
      have ha : 0 ≤ t + (N : ℝ) / h := by
        have h1 : |t| ≤ (N : ℝ) / h := (le_div_iff₀ hh).mpr hN
        linarith [neg_abs_le t]
      have hanti := antitoneOn_gaussian_shift hc ha
      have hint := integrableOn_Ioi_gaussian_shift hc (t + (N : ℝ) / h)
      have hsum := hanti.summable_of_integrableOn_Ioi_zero hint
        (fun x _ ↦ (Real.exp_pos _).le)
      refine hsum.congr fun n ↦ ?_
      congr 1
      push_cast
      ring
    exact (summable_nat_add_iff N).mp hshift
  · obtain ⟨N, hN⟩ := exists_nat_ge (|t| * h)
    have hshift : Summable
        (fun n : ℕ ↦ Real.exp (-(t + (((-(((n + N : ℕ) : ℤ) + 1)) : ℤ) : ℝ) / h) ^ 2)) := by
      have ha : 0 ≤ -t + ((N + 1 : ℕ) : ℝ) / h := by
        have h1 : |t| ≤ (N : ℝ) / h := (le_div_iff₀ hh).mpr hN
        have h2 : (N : ℝ) / h ≤ ((N + 1 : ℕ) : ℝ) / h := by
          gcongr
          linarith
        linarith [le_abs_self t]
      have hanti := antitoneOn_gaussian_shift hc ha
      have hint := integrableOn_Ioi_gaussian_shift hc (-t + ((N + 1 : ℕ) : ℝ) / h)
      have hsum := hanti.summable_of_integrableOn_Ioi_zero hint
        (fun x _ ↦ (Real.exp_pos _).le)
      refine hsum.congr fun n ↦ ?_
      congr 1
      push_cast
      ring
    exact (summable_nat_add_iff N).mp hshift

/-- For every `h > 0` and `t : ℝ`, the squared Gaussian periodic series terms
`exp(-2 (t + j / h)^2)` are summable over `ℤ`. -/
theorem summable_gaussianPeriodTerm_sq {h : ℝ} (hh : 0 < h) (t : ℝ) :
    Summable (fun j : ℤ ↦ Real.exp (-2 * (t + (j : ℝ) / h) ^ 2)) := by
  refine (summable_sq_of_nonneg (fun j ↦ (Real.exp_pos _).le)
    (summable_gaussianPeriodTerm hh t)).congr fun j ↦ ?_
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- For every `h > 0` and `t : ℝ`, `gaussianPeriodSum h t > 0`. -/
theorem gaussianPeriodSum_pos {h : ℝ} (hh : 0 < h) (t : ℝ) :
    0 < gaussianPeriodSum h t := by
  have hsum := summable_gaussianPeriodTerm hh t
  exact lt_of_lt_of_le (Real.exp_pos _)
    (hsum.le_tsum (0 : ℤ) fun j _ ↦ (Real.exp_pos _).le)

private lemma gaussian_Ioc_sub_bound {h t : ℝ} (hh : 0 < h) (ht : t ∈ Icc 0 (1 / h)) :
    Real.exp (-t ^ 2) + Real.exp (-(t - 1 / h) ^ 2) -
      h * ∫ x in Ioc (t - 1 / h) t, Real.exp (-x ^ 2) ≤ 1 := by
  obtain ⟨ht0, hth⟩ := ht
  have ht1 : t - 1 / h ≤ 0 := sub_nonpos.mpr hth
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have hunion : Ioc (t - 1 / h) 0 ∪ Ioc 0 t = Ioc (t - 1 / h) t :=
    Ioc_union_Ioc_eq_Ioc ht1 ht0
  have hdisj : Disjoint (Ioc (t - 1 / h) 0) (Ioc 0 t) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  have hsplit : (∫ x in Ioc (t - 1 / h) t, Real.exp (-x ^ 2)) =
      (∫ x in Ioc (t - 1 / h) 0, Real.exp (-x ^ 2)) +
        (∫ x in Ioc 0 t, Real.exp (-x ^ 2)) := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
  have hleft : (1 / h - t) * Real.exp (-(t - 1 / h) ^ 2) ≤
      ∫ x in Ioc (t - 1 / h) 0, Real.exp (-x ^ 2) := by
    have hconst : (∫ _ in Ioc (t - 1 / h) 0, Real.exp (-(t - 1 / h) ^ 2)) =
        (1 / h - t) * Real.exp (-(t - 1 / h) ^ 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
      measurableSet_Ioc fun x hx ↦ ?_
    simp only [mem_Ioc] at hx
    apply Real.exp_le_exp.mpr
    nlinarith [hx.1, hx.2]
  have hright : t * Real.exp (-t ^ 2) ≤ ∫ x in Ioc 0 t, Real.exp (-x ^ 2) := by
    have hconst : (∫ _ in Ioc 0 t, Real.exp (-t ^ 2)) = t * Real.exp (-t ^ 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal ht0]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
      measurableSet_Ioc fun x hx ↦ ?_
    simp only [mem_Ioc] at hx
    apply Real.exp_le_exp.mpr
    nlinarith [hx.1, hx.2]
  have he1 : Real.exp (-t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he2 : Real.exp (-(t - 1 / h) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hht0 : 0 ≤ h * t := mul_nonneg hh.le ht0
  have hht1 : 0 ≤ 1 - h * t := by
    have : h * t ≤ h * (1 / h) := mul_le_mul_of_nonneg_left hth hh.le
    rw [mul_one_div_cancel hh.ne'] at this
    linarith
  have hmul : (1 - h * t) * Real.exp (-(t - 1 / h) ^ 2) + (h * t) * Real.exp (-t ^ 2) ≤
      h * ∫ x in Ioc (t - 1 / h) t, Real.exp (-x ^ 2) := by
    rw [hsplit, mul_add]
    have hl : (1 - h * t) * Real.exp (-(t - 1 / h) ^ 2) ≤
        h * ∫ x in Ioc (t - 1 / h) 0, Real.exp (-x ^ 2) := by
      calc
        (1 - h * t) * Real.exp (-(t - 1 / h) ^ 2) =
            h * ((1 / h - t) * Real.exp (-(t - 1 / h) ^ 2)) := by
          field_simp [hh.ne']
        _ ≤ h * ∫ x in Ioc (t - 1 / h) 0, Real.exp (-x ^ 2) :=
          mul_le_mul_of_nonneg_left hleft hh.le
    have hr : (h * t) * Real.exp (-t ^ 2) ≤ h * ∫ x in Ioc 0 t, Real.exp (-x ^ 2) := by
      calc
        (h * t) * Real.exp (-t ^ 2) = h * (t * Real.exp (-t ^ 2)) := by ring
        _ ≤ h * ∫ x in Ioc 0 t, Real.exp (-x ^ 2) :=
          mul_le_mul_of_nonneg_left hright hh.le
    linarith
  nlinarith

/-- Uniform upper bound `gaussianPeriodSum h t ≤ 1 + √π * h` for `h > 0` and `t ∈ [0, 1/h]`. -/
theorem gaussianPeriodSum_le_of_mem_Icc {h t : ℝ} (hh : 0 < h) (ht : t ∈ Icc 0 (1 / h)) :
    gaussianPeriodSum h t ≤ 1 + Real.sqrt Real.pi * h := by
  obtain ⟨ht0, hth⟩ := ht
  have hc : 0 < 1 / h := one_div_pos.mpr hh
  have hsum := summable_gaussianPeriodTerm hh t
  rw [gaussianPeriodSum_apply, tsum_int_split_four hsum]
  have hpos_tail :
      (∑' n : ℕ, Real.exp (-(t + (((n + 1 : ℕ) : ℤ) : ℝ) / h) ^ 2)) ≤
        h * ∫ x in Ioi t, Real.exp (-x ^ 2) := by
    have hanti : AntitoneOn (fun x : ℝ ↦ Real.exp (-(t + (1 / h) * x) ^ 2)) (Ici 0) :=
      antitoneOn_gaussian_shift hc ht0
    have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-(t + (1 / h) * x) ^ 2)) (Ioi 0) :=
      integrableOn_Ioi_gaussian_shift hc t
    have h1 := hanti.tsum_add_one_le_integral hint (fun x _ ↦ (Real.exp_pos _).le)
    have hscale : (∫ x in Ioi (0 : ℝ), Real.exp (-(t + (1 / h) * x) ^ 2)) =
        h * ∫ u in Ioi t, Real.exp (-u ^ 2) := by
      have hs := integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-(t + u) ^ 2)) 0 hc
      simp only [mul_zero, one_div, inv_inv, smul_eq_mul] at hs
      simp only [one_div]
      rw [hs, integral_Ioi_add_left (fun u : ℝ ↦ Real.exp (-u ^ 2)) t]
    calc
      (∑' n : ℕ, Real.exp (-(t + (((n + 1 : ℕ) : ℤ) : ℝ) / h) ^ 2)) =
          ∑' n : ℕ, Real.exp (-(t + (1 / h) * ((n + 1 : ℕ) : ℝ)) ^ 2) := by
        congr 1; ext n; congr 1; push_cast; ring
      _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-(t + (1 / h) * x) ^ 2) := h1
      _ = h * ∫ u in Ioi t, Real.exp (-u ^ 2) := hscale
  have hneg_tail :
      (∑' n : ℕ, Real.exp (-(t + (-((n + 2 : ℕ) : ℤ) : ℝ) / h) ^ 2)) ≤
        h * ∫ x in Iic (t - 1 / h), Real.exp (-x ^ 2) := by
    have ha : 0 ≤ -(t - 1 / h) := by linarith
    have hanti : AntitoneOn (fun x : ℝ ↦ Real.exp (-(-(t - 1 / h) + (1 / h) * x) ^ 2)) (Ici 0) :=
      antitoneOn_gaussian_shift hc ha
    have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-(-(t - 1 / h) + (1 / h) * x) ^ 2)) (Ioi 0) :=
      integrableOn_Ioi_gaussian_shift hc (-(t - 1 / h))
    have h1 := hanti.tsum_add_one_le_integral hint (fun x _ ↦ (Real.exp_pos _).le)
    have hscale : (∫ x in Ioi (0 : ℝ), Real.exp (-(-(t - 1 / h) + (1 / h) * x) ^ 2)) =
        h * ∫ u in Iic (t - 1 / h), Real.exp (-u ^ 2) := by
      have hs := integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ Real.exp (-(-(t - 1 / h) + u) ^ 2)) 0 hc
      simp only [mul_zero, one_div, inv_inv, smul_eq_mul] at hs
      have hneg := integral_comp_neg_Ioi (-(t - 1 / h)) (fun u : ℝ ↦ Real.exp (-u ^ 2))
      simp only [neg_sq, neg_neg] at hneg
      simp only [one_div] at hneg ⊢
      rw [hs, integral_Ioi_add_left (fun u : ℝ ↦ Real.exp (-u ^ 2)) (-(t - h⁻¹)), hneg]
    calc
      (∑' n : ℕ, Real.exp (-(t + (-((n + 2 : ℕ) : ℤ) : ℝ) / h) ^ 2)) =
          ∑' n : ℕ, Real.exp (-(-(t - 1 / h) + (1 / h) * ((n + 1 : ℕ) : ℝ)) ^ 2) := by
        congr 1; ext n; congr 1; push_cast; ring
      _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-(-(t - 1 / h) + (1 / h) * x) ^ 2) := h1
      _ = h * ∫ u in Iic (t - 1 / h), Real.exp (-u ^ 2) := hscale
  have hint_all : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have hfull : (∫ x in Iic (t - 1 / h), Real.exp (-x ^ 2)) +
      (∫ x in Ioc (t - 1 / h) t, Real.exp (-x ^ 2)) +
      (∫ x in Ioi t, Real.exp (-x ^ 2)) = Real.sqrt Real.pi := by
    have ht1 : t - 1 / h ≤ t := by linarith
    have hu1 : Iic (t - 1 / h) ∪ Ioc (t - 1 / h) t = Iic t := Iic_union_Ioc_eq_Iic ht1
    have hd1 : Disjoint (Iic (t - 1 / h)) (Ioc (t - 1 / h) t) := Iic_disjoint_Ioc le_rfl
    have h1 : (∫ x in Iic (t - 1 / h), Real.exp (-x ^ 2)) +
        (∫ x in Ioc (t - 1 / h) t, Real.exp (-x ^ 2)) =
        ∫ x in Iic t, Real.exp (-x ^ 2) := by
      rw [← hu1, setIntegral_union hd1 measurableSet_Ioc hint_all.integrableOn
        hint_all.integrableOn]
    have h2 : (∫ x in Iic t, Real.exp (-x ^ 2)) + (∫ x in Ioi t, Real.exp (-x ^ 2)) =
        ∫ x : ℝ, Real.exp (-x ^ 2) := by
      have hcpl : (Iic t)ᶜ = Ioi t := compl_Iic
      rw [← hcpl]
      exact integral_add_compl measurableSet_Iic hint_all
    have hg : (∫ x : ℝ, Real.exp (-x ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    linarith
  have h0 : Real.exp (-(t + ((0 : ℤ) : ℝ) / h) ^ 2) = Real.exp (-t ^ 2) := by simp
  have hm1 : Real.exp (-(t + ((-1 : ℤ) : ℝ) / h) ^ 2) = Real.exp (-(t - 1 / h) ^ 2) := by
    congr 2
    simp only [Int.cast_neg, Int.cast_one]
    ring
  rw [h0, hm1]
  have hsub := gaussian_Ioc_sub_bound hh ⟨ht0, hth⟩
  have hsum_int :
      h * (∫ x in Ioi t, Real.exp (-x ^ 2)) + h * (∫ x in Iic (t - 1 / h), Real.exp (-x ^ 2)) =
        Real.sqrt Real.pi * h - h * ∫ x in Ioc (t - 1 / h) t, Real.exp (-x ^ 2) := by
    calc
      h * (∫ x in Ioi t, Real.exp (-x ^ 2)) + h * (∫ x in Iic (t - 1 / h), Real.exp (-x ^ 2)) =
          h * ((∫ x in Iic (t - 1 / h), Real.exp (-x ^ 2)) +
            (∫ x in Ioi t, Real.exp (-x ^ 2))) := by ring
      _ = h * (Real.sqrt Real.pi - ∫ x in Ioc (t - 1 / h) t, Real.exp (-x ^ 2)) := by
          congr 1; linarith
      _ = Real.sqrt Real.pi * h - h * ∫ x in Ioc (t - 1 / h) t, Real.exp (-x ^ 2) := by ring
  simp only [Int.cast_neg]
  linarith

/-- Uniform upper bound `gaussianPeriodSum h t ≤ 1 + √π * h` for `h > 0` and `t ∈ [0, 1/h)`. -/
theorem gaussianPeriodSum_le_of_mem_Ico {h t : ℝ} (hh : 0 < h) (ht : t ∈ Ico 0 (1 / h)) :
    gaussianPeriodSum h t ≤ 1 + Real.sqrt Real.pi * h :=
  gaussianPeriodSum_le_of_mem_Icc hh (Ico_subset_Icc_self ht)

/-- The image of `[0, 1/h)` under `gaussianPeriodSum h` is bounded above for any `h > 0`. -/
theorem bddAbove_gaussianPeriodSum_Ico {h : ℝ} (hh : 0 < h) :
    BddAbove (gaussianPeriodSum h '' Ico 0 (1 / h)) :=
  ⟨1 + Real.sqrt Real.pi * h, by
    rintro _ ⟨t, ht, rfl⟩
    exact gaussianPeriodSum_le_of_mem_Ico hh ht⟩

/-- Finiteness of the supremum of `gaussianPeriodSum h` on `[0, 1/h)` for `h > 0`. -/
theorem exists_upper_bound_gaussianPeriodSum_Ico {h : ℝ} (hh : 0 < h) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 (1 / h), gaussianPeriodSum h t ≤ C :=
  ⟨1 + Real.sqrt Real.pi * h, fun _ ht ↦ gaussianPeriodSum_le_of_mem_Ico hh ht⟩

/-- Upper bound `gaussianSpectralRatio h t ≤ 1` for all `h > 0` and `t : ℝ`. -/
theorem gaussianSpectralRatio_le_one {h : ℝ} (hh : 0 < h) (t : ℝ) :
    gaussianSpectralRatio h t ≤ 1 := by
  rw [gaussianSpectralRatio_apply, gaussianPeriodSum_apply]
  have heq : (fun j : ℤ ↦ Real.exp (-2 * (t + (j : ℝ) / h) ^ 2)) =
      fun j : ℤ ↦ (Real.exp (-(t + (j : ℝ) / h) ^ 2)) ^ 2 := by
    ext j
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [heq]
  exact tsum_sq_div_sq_tsum_le_one (fun j ↦ (Real.exp_pos _).le)
    (summable_gaussianPeriodTerm hh t)

/-- Lower bound on `gaussianSpectralRatio h t` for `h > 0` and `t ∈ [0, 1/h)`. -/
theorem gaussianSpectralRatio_lower_bound {h t : ℝ} (hh : 0 < h) (ht : t ∈ Ico 0 (1 / h)) :
    Real.exp (-1 / (2 * h ^ 2)) / (1 + Real.sqrt Real.pi * h) ^ 2 ≤
      gaussianSpectralRatio h t := by
  obtain ⟨ht0, hth⟩ := ht
  have hsum_num := summable_gaussianPeriodTerm_sq hh t
  have hnum : Real.exp (-1 / (2 * h ^ 2)) ≤
      ∑' j : ℤ, Real.exp (-2 * (t + (j : ℝ) / h) ^ 2) := by
    by_cases hhalf : t ≤ 1 / (2 * h)
    · calc
        Real.exp (-1 / (2 * h ^ 2)) ≤ Real.exp (-2 * (t + ((0 : ℤ) : ℝ) / h) ^ 2) := by
          apply Real.exp_le_exp.mpr
          simp only [Int.cast_zero, zero_div, add_zero]
          have hsq : t ^ 2 ≤ (1 / (2 * h)) ^ 2 := by nlinarith
          have h2 : -1 / (2 * h ^ 2) = -2 * (1 / (2 * h)) ^ 2 := by ring
          linarith
        _ ≤ ∑' j : ℤ, Real.exp (-2 * (t + (j : ℝ) / h) ^ 2) :=
          hsum_num.le_tsum (0 : ℤ) fun j _ ↦ (Real.exp_pos _).le
    · push Not at hhalf
      calc
        Real.exp (-1 / (2 * h ^ 2)) ≤ Real.exp (-2 * (t + ((-1 : ℤ) : ℝ) / h) ^ 2) := by
          apply Real.exp_le_exp.mpr
          simp only [Int.cast_neg, Int.cast_one, neg_div]
          have hlo : -(1 / (2 * h)) ≤ t + -(1 / h) := by
            have : 1 / h = 2 * (1 / (2 * h)) := by ring
            linarith
          have hhi : t + -(1 / h) ≤ 0 := by linarith
          have hsq : (t + -(1 / h)) ^ 2 ≤ (1 / (2 * h)) ^ 2 := by nlinarith
          have h2 : -(1 / (2 * h ^ 2)) = -2 * (1 / (2 * h)) ^ 2 := by ring
          linarith
        _ ≤ ∑' j : ℤ, Real.exp (-2 * (t + (j : ℝ) / h) ^ 2) :=
          hsum_num.le_tsum (-1 : ℤ) fun j _ ↦ (Real.exp_pos _).le
  have hden_pos : 0 < (gaussianPeriodSum h t) ^ 2 := sq_pos_of_pos (gaussianPeriodSum_pos hh t)
  have hden_le : (gaussianPeriodSum h t) ^ 2 ≤ (1 + Real.sqrt Real.pi * h) ^ 2 := by
    have hle := gaussianPeriodSum_le_of_mem_Ico hh ⟨ht0, hth⟩
    have hpos := (gaussianPeriodSum_pos hh t).le
    nlinarith
  rw [gaussianSpectralRatio_apply]
  exact div_le_div₀ (tsum_nonneg fun j ↦ (Real.exp_pos _).le) hnum hden_pos hden_le

/-- Two-sided spectral ratio bounds for the Gaussian kernel on `[0, 1/h)`. -/
theorem gaussianSpectralRatio_bounds {h t : ℝ} (hh : 0 < h) (ht : t ∈ Ico 0 (1 / h)) :
    Real.exp (-1 / (2 * h ^ 2)) / (1 + Real.sqrt Real.pi * h) ^ 2 ≤
        gaussianSpectralRatio h t ∧ gaussianSpectralRatio h t ≤ 1 :=
  ⟨gaussianSpectralRatio_lower_bound hh ht, gaussianSpectralRatio_le_one hh t⟩

end GaussianBounds

/-! ### 4. Sobolev Periodic Series and Spectral Ratio -/

section SobolevBounds

/-- Periodized Sobolev spectral sum `∑_{j ∈ ℤ} (1 + (t + j / h)^2)^{-τ}`. -/
@[expose] def sobolevPeriodSum (τ h t : ℝ) : ℝ :=
  ∑' j : ℤ, (1 + (t + (j : ℝ) / h) ^ 2) ^ (-τ)

/-- Unapplied definitional equation for `sobolevPeriodSum`. -/
theorem sobolevPeriodSum_def (τ h : ℝ) :
    sobolevPeriodSum τ h = fun t ↦ ∑' j : ℤ, (1 + (t + (j : ℝ) / h) ^ 2) ^ (-τ) :=
  rfl

/-- Applied definitional equation for `sobolevPeriodSum`. -/
theorem sobolevPeriodSum_apply (τ h t : ℝ) :
    sobolevPeriodSum τ h t = ∑' j : ℤ, (1 + (t + (j : ℝ) / h) ^ 2) ^ (-τ) :=
  rfl

/-- Sobolev spectral conditioning ratio
`(∑_{j ∈ ℤ} (1 + (t + j / h)^2)^{-2τ}) / (∑_{j ∈ ℤ} (1 + (t + j / h)^2)^{-τ})^2`. -/
@[expose] def sobolevSpectralRatio (τ h t : ℝ) : ℝ :=
  (∑' j : ℤ, (1 + (t + (j : ℝ) / h) ^ 2) ^ (-2 * τ)) / (sobolevPeriodSum τ h t) ^ 2

/-- Unapplied definitional equation for `sobolevSpectralRatio`. -/
theorem sobolevSpectralRatio_def (τ h : ℝ) :
    sobolevSpectralRatio τ h =
      fun t ↦ (∑' j : ℤ, (1 + (t + (j : ℝ) / h) ^ 2) ^ (-2 * τ)) /
        (sobolevPeriodSum τ h t) ^ 2 :=
  rfl

/-- Applied definitional equation for `sobolevSpectralRatio`. -/
theorem sobolevSpectralRatio_apply (τ h t : ℝ) :
    sobolevSpectralRatio τ h t =
      (∑' j : ℤ, (1 + (t + (j : ℝ) / h) ^ 2) ^ (-2 * τ)) / (sobolevPeriodSum τ h t) ^ 2 :=
  rfl

private lemma sobolevTerm_nonneg (τ x : ℝ) : 0 ≤ (1 + x ^ 2) ^ (-τ) :=
  Real.rpow_nonneg (by linarith [sq_nonneg x]) _

private lemma sobolevTerm_pos (τ x : ℝ) : 0 < (1 + x ^ 2) ^ (-τ) :=
  Real.rpow_pos_of_pos (by linarith [sq_nonneg x]) _

private lemma sobolevTerm_le_one {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) :
    (1 + x ^ 2) ^ (-τ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg x]) (by linarith)

private lemma integrableOn_Ioi_sobolev_base {τ : ℝ} (hτ : 1 / 2 < τ) :
    IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2) ^ (-τ)) (Ioi 0) := by
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  refine IntegrableOn.union ?_ ?_
  · have hcont : ContinuousOn (fun x : ℝ ↦ (1 + x ^ 2) ^ (-τ)) (Icc 0 1) := by
      refine Continuous.continuousOn ?_
      exact (continuous_const.add (continuous_id.pow 2)).rpow_const fun x ↦ by
        simp only [Pi.add_apply, Pi.pow_apply, id_eq]
        exact Or.inl (by linarith [sq_nonneg x])
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (-2 * τ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      exact (continuous_const.add (continuous_id.pow 2)).rpow_const fun x ↦ by
        simp only [Pi.add_apply, Pi.pow_apply, id_eq]
        exact Or.inl (by linarith [sq_nonneg x])
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp only [mem_Ioi] at hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [Real.norm_of_nonneg (sobolevTerm_nonneg τ x)]
      have h1 : x ^ 2 ≤ 1 + x ^ 2 := by linarith
      have h2 : (1 + x ^ 2) ^ (-τ) ≤ (x ^ 2) ^ (-τ) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hx0) h1 (by linarith)
      have h3 : (x ^ 2) ^ (-τ) = x ^ (-2 * τ) := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]
        ring_nf
      linarith

/-- For `τ > 1 / 2`, `h > 0`, and `t : ℝ`, the Sobolev periodic series terms are summable
over `ℤ`. -/
theorem summable_sobolevPeriodTerm {τ h : ℝ} (hτ : 1 / 2 < τ) (hh : 0 < h) (t : ℝ) :
    Summable (fun j : ℤ ↦ (1 + (t + (j : ℝ) / h) ^ 2) ^ (-τ)) := by
  rw [summable_int_iff_nat]
  have hc : 0 < 1 / h := one_div_pos.mpr hh
  have h1 : Summable (fun n : ℕ ↦ (1 + ((n + 1 : ℝ) / h) ^ 2) ^ (-τ)) := by
    have hanti : AntitoneOn (fun x : ℝ ↦ (1 + ((x + 1) / h) ^ 2) ^ (-τ)) (Ici 0) := by
      intro x hx y hy hxy
      simp only [mem_Ici] at hx hy
      apply Real.rpow_le_rpow_of_nonpos (by linarith [sq_nonneg ((x + 1) / h)]) _ (by linarith)
      have hle : (x + 1) / h ≤ (y + 1) / h := div_le_div_of_nonneg_right (by linarith) hh.le
      have h0 : 0 ≤ (x + 1) / h := div_nonneg (by linarith) hh.le
      nlinarith
    have hint : IntegrableOn (fun x : ℝ ↦ (1 + ((x + 1) / h) ^ 2) ^ (-τ)) (Ioi 0) := by
      have hdom : IntegrableOn (fun x : ℝ ↦ (1 + ((1 / h) * x) ^ 2) ^ (-τ)) (Ioi 0) :=
        (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ (1 + u ^ 2) ^ (-τ)) 0 hc).mpr
          (by simpa using integrableOn_Ioi_sobolev_base hτ)
      refine hdom.mono' ?_ ?_
      · refine Continuous.aestronglyMeasurable ?_
        exact (continuous_const.add
          (((continuous_id.add continuous_const).div_const h).pow 2)).rpow_const fun x ↦ by
          simp only [Pi.add_apply, Pi.pow_apply, id_eq]
          exact Or.inl (by linarith [sq_nonneg ((x + 1) / h)])
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        simp only [mem_Ioi] at hx
        rw [Real.norm_of_nonneg (sobolevTerm_nonneg τ _)]
        apply Real.rpow_le_rpow_of_nonpos (by linarith [sq_nonneg ((1 / h) * x)]) _ (by linarith)
        have hle : (1 / h) * x ≤ (x + 1) / h := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right (by linarith) hh.le
        have h0 : 0 ≤ (1 / h) * x := mul_nonneg hc.le hx.le
        nlinarith
    exact (hanti.summable_of_integrableOn_Ioi_zero hint
      (fun x _ ↦ sobolevTerm_nonneg τ _)).congr fun n ↦ by simp
  obtain ⟨N, hN⟩ := exists_nat_ge (|t| * h + 1)
  have hNge : |t| + 1 / h ≤ (N : ℝ) / h := by
    rw [le_div_iff₀ hh]
    linarith [mul_one_div_cancel hh.ne']
  constructor
  · refine (summable_nat_add_iff N).mp ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ sobolevTerm_nonneg τ _) (fun n ↦ ?_) h1
    apply Real.rpow_le_rpow_of_nonpos (by linarith [sq_nonneg (((n : ℝ) + 1) / h)]) _
      (by linarith)
    have hle : ((n : ℝ) + 1) / h ≤ t + (((n + N : ℕ) : ℤ) : ℝ) / h := by
      have hneg : -|t| ≤ t := neg_abs_le t
      have h_eq1 : ((n : ℝ) + 1) / h = (n : ℝ) / h + 1 / h := by ring
      have h_eq2 : t + (((n + N : ℕ) : ℤ) : ℝ) / h = t + (n : ℝ) / h + (N : ℝ) / h := by
        push_cast; ring
      rw [h_eq1, h_eq2]
      linarith
    have h0 : 0 ≤ ((n : ℝ) + 1) / h := div_nonneg (by positivity) hh.le
    nlinarith
  · refine (summable_nat_add_iff N).mp ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ sobolevTerm_nonneg τ _) (fun n ↦ ?_) h1
    apply Real.rpow_le_rpow_of_nonpos (by linarith [sq_nonneg (((n : ℝ) + 1) / h)]) _
      (by linarith)
    have hle : ((n : ℝ) + 1) / h ≤
        -(t + (((-(((n + N : ℕ) : ℤ) + 1)) : ℤ) : ℝ) / h) := by
      have hpos_t : t ≤ |t| := le_abs_self t
      have h_eq1 : ((n : ℝ) + 1) / h = (n : ℝ) / h + 1 / h := by ring
      have h_eq2 : -(t + (((-(((n + N : ℕ) : ℤ) + 1)) : ℤ) : ℝ) / h) =
          -t + (n : ℝ) / h + (N : ℝ) / h + 1 / h := by
        push_cast; ring
      rw [h_eq1, h_eq2]
      linarith
    have h0 : 0 ≤ ((n : ℝ) + 1) / h := div_nonneg (by positivity) hh.le
    nlinarith

/-- For `τ > 1 / 2`, `h > 0`, and `t : ℝ`, the squared Sobolev periodic series terms
`(1 + (t + j / h)^2)^{-2τ}` are summable over `ℤ`. -/
theorem summable_sobolevPeriodTerm_sq {τ h : ℝ} (hτ : 1 / 2 < τ) (hh : 0 < h) (t : ℝ) :
    Summable (fun j : ℤ ↦ (1 + (t + (j : ℝ) / h) ^ 2) ^ (-2 * τ)) := by
  refine (summable_sq_of_nonneg (fun j ↦ sobolevTerm_nonneg τ _)
    (summable_sobolevPeriodTerm hτ hh t)).congr fun j ↦ ?_
  rw [← Real.rpow_natCast ((1 + (t + (j : ℝ) / h) ^ 2) ^ (-τ)) 2,
    ← Real.rpow_mul (by linarith [sq_nonneg (t + (j : ℝ) / h)])]
  congr 1
  push_cast
  ring

/-- For `τ > 1 / 2`, `h > 0`, and `t : ℝ`, `sobolevPeriodSum τ h t > 0`. -/
theorem sobolevPeriodSum_pos {τ h : ℝ} (hτ : 1 / 2 < τ) (hh : 0 < h) (t : ℝ) :
    0 < sobolevPeriodSum τ h t := by
  have hsum := summable_sobolevPeriodTerm hτ hh t
  exact lt_of_lt_of_le (sobolevTerm_pos τ _)
    (hsum.le_tsum (0 : ℤ) fun j _ ↦ sobolevTerm_nonneg τ _)

/-- Uniform upper bound `sobolevPeriodSum τ h t ≤ 2 * (1 + Cτ * h)` for `τ > 1 / 2`, `h > 0`,
and `t ∈ [0, 1/h)`. -/
theorem sobolevPeriodSum_uniform_upper_bound {τ : ℝ} (hτ : 1 / 2 < τ) :
    ∃ Cτ > 0, ∀ (h : ℝ), 0 < h → ∀ t ∈ Ico 0 (1 / h),
      sobolevPeriodSum τ h t ≤ 2 * (1 + Cτ * h) := by
  refine ⟨∫ u in Ioi (0 : ℝ), (1 + u ^ 2) ^ (-τ), ?_, fun h hh t ht ↦ ?_⟩
  · have hint := integrableOn_Ioi_sobolev_base hτ
    rw [gt_iff_lt, setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ sobolevTerm_nonneg τ u) hint]
    have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun u : ℝ ↦ (1 + u ^ 2) ^ (-τ)) ∩ Ioi 0 := by
      intro u hu
      exact ⟨ne_of_gt (sobolevTerm_pos τ u), hu.1⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  · obtain ⟨ht0, hth⟩ := ht
    have hτ0 : 0 ≤ τ := by linarith
    have hc : 0 < 1 / h := one_div_pos.mpr hh
    have hsum := summable_sobolevPeriodTerm hτ hh t
    rw [sobolevPeriodSum_apply, tsum_int_split_four hsum]
    have h0 : (1 + (t + ((0 : ℤ) : ℝ) / h) ^ 2) ^ (-τ) ≤ 1 := sobolevTerm_le_one hτ0 _
    have hm1 : (1 + (t + ((-1 : ℤ) : ℝ) / h) ^ 2) ^ (-τ) ≤ 1 := sobolevTerm_le_one hτ0 _
    have hbase_anti : AntitoneOn (fun x : ℝ ↦ (1 + ((1 / h) * x) ^ 2) ^ (-τ)) (Ici 0) := by
      intro x hx y hy hxy
      simp only [mem_Ici] at hx hy
      apply Real.rpow_le_rpow_of_nonpos (by linarith [sq_nonneg ((1 / h) * x)]) _ (by linarith)
      have hmul : (1 / h) * x ≤ (1 / h) * y := mul_le_mul_of_nonneg_left hxy hc.le
      have h0' : 0 ≤ (1 / h) * x := mul_nonneg hc.le hx
      nlinarith
    have hbase_int : IntegrableOn (fun x : ℝ ↦ (1 + ((1 / h) * x) ^ 2) ^ (-τ)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ ↦ (1 + u ^ 2) ^ (-τ)) 0 hc).mpr (by simpa using integrableOn_Ioi_sobolev_base hτ)
    have htsum_int :
        (∑' n : ℕ, (1 + ((1 / h) * ((n + 1 : ℕ) : ℝ)) ^ 2) ^ (-τ)) ≤
          (∫ u in Ioi (0 : ℝ), (1 + u ^ 2) ^ (-τ)) * h := by
      have h1 := hbase_anti.tsum_add_one_le_integral hbase_int (fun x _ ↦ sobolevTerm_nonneg τ _)
      have hscale := integral_comp_mul_left_Ioi (fun u : ℝ ↦ (1 + u ^ 2) ^ (-τ)) 0 hc
      simp only [mul_zero, one_div, inv_inv, smul_eq_mul] at hscale
      simp only [one_div] at h1 ⊢
      rw [hscale] at h1
      linarith [mul_comm h (∫ u in Ioi (0 : ℝ), (1 + u ^ 2) ^ (-τ))]
    have hsum0 : Summable (fun n : ℕ ↦ (1 + ((1 / h) * ((n + 1 : ℕ) : ℝ)) ^ 2) ^ (-τ)) :=
      (hbase_anti.summable_of_integrableOn_Ioi_zero hbase_int
        (fun x _ ↦ sobolevTerm_nonneg τ _)).comp_injective (add_left_injective 1)
    have hpos_tail :
        (∑' n : ℕ, (1 + (t + (((n + 1 : ℕ) : ℤ) : ℝ) / h) ^ 2) ^ (-τ)) ≤
          (∫ u in Ioi (0 : ℝ), (1 + u ^ 2) ^ (-τ)) * h := by
      have hsum_p := (summable_int_iff_nat.mp hsum).1
      have hsum_p' :
          Summable (fun n : ℕ ↦ (1 + (t + (((n + 1 : ℕ) : ℤ) : ℝ) / h) ^ 2) ^ (-τ)) := by
        simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hsum_p
      calc
        (∑' n : ℕ, (1 + (t + (((n + 1 : ℕ) : ℤ) : ℝ) / h) ^ 2) ^ (-τ)) ≤
            ∑' n : ℕ, (1 + ((1 / h) * ((n + 1 : ℕ) : ℝ)) ^ 2) ^ (-τ) := by
          refine hsum_p'.tsum_le_tsum (fun n ↦ ?_) hsum0
          apply Real.rpow_le_rpow_of_nonpos
            (by linarith [sq_nonneg ((1 / h) * ((n + 1 : ℕ) : ℝ))]) _ (by linarith)
          have hle : (1 / h) * ((n + 1 : ℕ) : ℝ) ≤ t + (((n + 1 : ℕ) : ℤ) : ℝ) / h := by
            have heq : (1 / h) * ((n + 1 : ℕ) : ℝ) = (((n + 1 : ℕ) : ℤ) : ℝ) / h := by
              push_cast; ring
            linarith
          have h0' : 0 ≤ (1 / h) * ((n + 1 : ℕ) : ℝ) := mul_nonneg hc.le (by positivity)
          nlinarith
        _ ≤ (∫ u in Ioi (0 : ℝ), (1 + u ^ 2) ^ (-τ)) * h := htsum_int
    have hneg_tail :
        (∑' n : ℕ, (1 + (t + ((-((n + 2 : ℕ) : ℤ)) : ℝ) / h) ^ 2) ^ (-τ)) ≤
          (∫ u in Ioi (0 : ℝ), (1 + u ^ 2) ^ (-τ)) * h := by
      have hsum_n := (summable_int_iff_nat.mp hsum).2
      have hsum_n' :
          Summable (fun n : ℕ ↦ (1 + (t + ((-((n + 2 : ℕ) : ℤ)) : ℝ) / h) ^ 2) ^ (-τ)) := by
        have := (summable_nat_add_iff 1).mpr hsum_n
        refine this.congr fun n ↦ ?_
        congr 2; push_cast; ring
      calc
        (∑' n : ℕ, (1 + (t + ((-((n + 2 : ℕ) : ℤ)) : ℝ) / h) ^ 2) ^ (-τ)) ≤
            ∑' n : ℕ, (1 + ((1 / h) * ((n + 1 : ℕ) : ℝ)) ^ 2) ^ (-τ) := by
          refine hsum_n'.tsum_le_tsum (fun n ↦ ?_) hsum0
          apply Real.rpow_le_rpow_of_nonpos
            (by linarith [sq_nonneg ((1 / h) * ((n + 1 : ℕ) : ℝ))]) _ (by linarith)
          have hle :
              (1 / h) * ((n + 1 : ℕ) : ℝ) ≤ -(t + ((-((n + 2 : ℕ) : ℤ)) : ℝ) / h) := by
            have hsimp : -(t + ((-((n + 2 : ℕ) : ℤ)) : ℝ) / h) =
                (1 / h - t) + (1 / h) * ((n + 1 : ℕ) : ℝ) := by
              push_cast; ring
            linarith
          have h0' : 0 ≤ (1 / h) * ((n + 1 : ℕ) : ℝ) := mul_nonneg hc.le (by positivity)
          nlinarith
        _ ≤ (∫ u in Ioi (0 : ℝ), (1 + u ^ 2) ^ (-τ)) * h := htsum_int
    simp only [Int.cast_neg]
    linarith

/-- The image of `[0, 1/h)` under `sobolevPeriodSum τ h` is bounded above for `τ > 1 / 2` and
`h > 0`. -/
theorem bddAbove_sobolevPeriodSum_Ico {τ h : ℝ} (hτ : 1 / 2 < τ) (hh : 0 < h) :
    BddAbove (sobolevPeriodSum τ h '' Ico 0 (1 / h)) := by
  obtain ⟨Cτ, _, hC⟩ := sobolevPeriodSum_uniform_upper_bound hτ
  exact ⟨2 * (1 + Cτ * h), by
    rintro _ ⟨t, ht, rfl⟩
    exact hC h hh t ht⟩

/-- Finiteness of the supremum of `sobolevPeriodSum τ h` on `[0, 1/h)` for `τ > 1 / 2` and
`h > 0`. -/
theorem exists_upper_bound_sobolevPeriodSum_Ico {τ h : ℝ} (hτ : 1 / 2 < τ) (hh : 0 < h) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 (1 / h), sobolevPeriodSum τ h t ≤ C := by
  obtain ⟨Cτ, _, hC⟩ := sobolevPeriodSum_uniform_upper_bound hτ
  exact ⟨2 * (1 + Cτ * h), hC h hh⟩

/-- Upper bound `sobolevSpectralRatio τ h t ≤ 1` for all `τ > 1 / 2`, `h > 0`, and `t : ℝ`. -/
theorem sobolevSpectralRatio_le_one {τ h : ℝ} (hτ : 1 / 2 < τ) (hh : 0 < h) (t : ℝ) :
    sobolevSpectralRatio τ h t ≤ 1 := by
  rw [sobolevSpectralRatio_apply, sobolevPeriodSum_apply]
  have heq : (fun j : ℤ ↦ (1 + (t + (j : ℝ) / h) ^ 2) ^ (-2 * τ)) =
      fun j : ℤ ↦ ((1 + (t + (j : ℝ) / h) ^ 2) ^ (-τ)) ^ 2 := by
    ext j
    rw [← Real.rpow_natCast ((1 + (t + (j : ℝ) / h) ^ 2) ^ (-τ)) 2,
      ← Real.rpow_mul (by linarith [sq_nonneg (t + (j : ℝ) / h)])]
    congr 1
    push_cast
    ring
  rw [heq]
  exact tsum_sq_div_sq_tsum_le_one (fun j ↦ sobolevTerm_nonneg τ _)
    (summable_sobolevPeriodTerm hτ hh t)

/-- Two-sided spectral ratio bounds for the Sobolev kernel on `[0, 1/h)`. -/
theorem sobolevSpectralRatio_bounds {τ : ℝ} (hτ : 1 / 2 < τ) :
    ∃ Cτ > 0, ∀ (h : ℝ), 0 < h → ∀ t ∈ Ico 0 (1 / h),
      (1 + 1 / (2 * h ^ 2)) ^ (-2 * τ) / (2 + 2 * Cτ * h) ^ 2 ≤
        sobolevSpectralRatio τ h t ∧ sobolevSpectralRatio τ h t ≤ 1 := by
  obtain ⟨Cτ, hCτ_pos, hCτ⟩ := sobolevPeriodSum_uniform_upper_bound hτ
  refine ⟨Cτ, hCτ_pos, fun h hh t ⟨ht0, hth⟩ ↦ ⟨?_, sobolevSpectralRatio_le_one hτ hh t⟩⟩
  have hsum_num := summable_sobolevPeriodTerm_sq hτ hh t
  have hterm_nn : ∀ j : ℤ, 0 ≤ (1 + (t + (j : ℝ) / h) ^ 2) ^ (-2 * τ) := fun j ↦
    Real.rpow_nonneg (by linarith [sq_nonneg (t + (j : ℝ) / h)]) _
  have hmid : (1 + 1 / (2 * h ^ 2)) ^ (-2 * τ) ≤ (1 + 1 / (4 * h ^ 2)) ^ (-2 * τ) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    have hpos : 0 < 1 / (4 * h ^ 2) := by positivity
    have h2 : 1 / (2 * h ^ 2) = 2 * (1 / (4 * h ^ 2)) := by ring
    linarith
  have hnum : (1 + 1 / (2 * h ^ 2)) ^ (-2 * τ) ≤
      ∑' j : ℤ, (1 + (t + (j : ℝ) / h) ^ 2) ^ (-2 * τ) := by
    by_cases hhalf : t ≤ 1 / (2 * h)
    · calc
        (1 + 1 / (2 * h ^ 2)) ^ (-2 * τ) ≤ (1 + 1 / (4 * h ^ 2)) ^ (-2 * τ) := hmid
        _ ≤ (1 + (t + ((0 : ℤ) : ℝ) / h) ^ 2) ^ (-2 * τ) := by
          apply Real.rpow_le_rpow_of_nonpos (by linarith [sq_nonneg (t + ((0 : ℤ) : ℝ) / h)]) _
            (by linarith)
          simp only [Int.cast_zero, zero_div, add_zero]
          have hsq : t ^ 2 ≤ (1 / (2 * h)) ^ 2 := by nlinarith
          have hsq' : (1 / (2 * h)) ^ 2 = 1 / (4 * h ^ 2) := by ring
          linarith
        _ ≤ ∑' j : ℤ, (1 + (t + (j : ℝ) / h) ^ 2) ^ (-2 * τ) :=
          hsum_num.le_tsum (0 : ℤ) fun j _ ↦ hterm_nn j
    · push Not at hhalf
      calc
        (1 + 1 / (2 * h ^ 2)) ^ (-2 * τ) ≤ (1 + 1 / (4 * h ^ 2)) ^ (-2 * τ) := hmid
        _ ≤ (1 + (t + ((-1 : ℤ) : ℝ) / h) ^ 2) ^ (-2 * τ) := by
          apply Real.rpow_le_rpow_of_nonpos (by linarith [sq_nonneg (t + ((-1 : ℤ) : ℝ) / h)]) _
            (by linarith)
          simp only [Int.cast_neg, Int.cast_one, neg_div]
          have hlo : -(1 / (2 * h)) ≤ t + -(1 / h) := by
            have : 1 / h = 2 * (1 / (2 * h)) := by ring
            linarith
          have hhi : t + -(1 / h) ≤ 0 := by linarith
          have hsq : (t + -(1 / h)) ^ 2 ≤ (1 / (2 * h)) ^ 2 := by nlinarith
          have hsq' : (1 / (2 * h)) ^ 2 = 1 / (4 * h ^ 2) := by ring
          linarith
        _ ≤ ∑' j : ℤ, (1 + (t + (j : ℝ) / h) ^ 2) ^ (-2 * τ) :=
          hsum_num.le_tsum (-1 : ℤ) fun j _ ↦ hterm_nn j
  have hden_pos : 0 < (sobolevPeriodSum τ h t) ^ 2 :=
    sq_pos_of_pos (sobolevPeriodSum_pos hτ hh t)
  have hden_le : (sobolevPeriodSum τ h t) ^ 2 ≤ (2 + 2 * Cτ * h) ^ 2 := by
    have hle := hCτ h hh t ⟨ht0, hth⟩
    have hpos := (sobolevPeriodSum_pos hτ hh t).le
    have h2 : 2 * (1 + Cτ * h) = 2 + 2 * Cτ * h := by ring
    nlinarith
  rw [sobolevSpectralRatio_apply]
  exact div_le_div₀ (tsum_nonneg hterm_nn) hnum hden_pos hden_le

end SobolevBounds

/-! ### 5. Two-Dimensional Sobolev Lattice Spectral Density -/

section Sobolev2D

/-- Two-dimensional lattice Sobolev spectral density `(1 + (m^2 + r^2))^{-τ}` on `ℤ × ℤ`. -/
@[expose] def sobolevSpectralDensity2D (τ : ℝ) (p : ℤ × ℤ) : ℝ :=
  (1 + ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ (-τ)

/-- Unapplied definitional equation for `sobolevSpectralDensity2D`. -/
theorem sobolevSpectralDensity2D_def (τ : ℝ) :
    sobolevSpectralDensity2D τ = fun p : ℤ × ℤ ↦ (1 + ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ (-τ) :=
  rfl

/-- Applied definitional equation for `sobolevSpectralDensity2D`. -/
theorem sobolevSpectralDensity2D_apply (τ : ℝ) (p : ℤ × ℤ) :
    sobolevSpectralDensity2D τ p = (1 + ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ (-τ) :=
  rfl

/-- Pointwise nonnegativity of `sobolevSpectralDensity2D`. -/
theorem sobolevSpectralDensity2D_nonneg (τ : ℝ) (p : ℤ × ℤ) :
    0 ≤ sobolevSpectralDensity2D τ p :=
  Real.rpow_nonneg (by positivity) _

/-- Pointwise upper bound `sobolevSpectralDensity2D τ p ≤ 1` for `τ ≥ 0`. -/
theorem sobolevSpectralDensity2D_le_one {τ : ℝ} (hτ : 0 ≤ τ) (p : ℤ × ℤ) :
    sobolevSpectralDensity2D τ p ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)])
    (by linarith)

private lemma summable_one_add_abs_rpow_int {τ : ℝ} (hτ : 1 < τ) :
    Summable (fun m : ℤ ↦ (1 + |(m : ℝ)|) ^ (-τ)) := by
  have hnat : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-τ)) := by
    have h0 := Real.summable_nat_rpow.mpr (by linarith : -τ < -1)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
  rw [summable_int_iff_nat]
  constructor
  · refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) (fun n ↦ ?_) hnat
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    simp only [Int.cast_natCast, Nat.abs_cast]
    linarith
  · refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) (fun n ↦ ?_) hnat
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    have habs : |(((-(n + 1 : ℤ)) : ℤ) : ℝ)| = (n : ℝ) + 1 := by
      simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_neg]
      exact abs_of_nonneg (by positivity)
    linarith

/-- Summability of `sobolevSpectralDensity2D τ` over `ℤ × ℤ` for all `τ > 1`. -/
theorem summable_sobolevSpectralDensity2D {τ : ℝ} (hτ : 1 < τ) :
    Summable (sobolevSpectralDensity2D τ) := by
  have h1 := summable_one_add_abs_rpow_int hτ
  have hprod : Summable (fun p : ℤ × ℤ ↦
      (2 : ℝ) ^ τ * ((1 + |(p.1 : ℝ)|) ^ (-τ) * (1 + |(p.2 : ℝ)|) ^ (-τ))) :=
    (h1.mul_of_nonneg h1 (fun _ ↦ Real.rpow_nonneg (by positivity) _)
      (fun _ ↦ Real.rpow_nonneg (by positivity) _)).mul_left ((2 : ℝ) ^ τ)
  refine Summable.of_nonneg_of_le (sobolevSpectralDensity2D_nonneg τ) (fun p ↦ ?_) hprod
  rw [sobolevSpectralDensity2D_apply]
  have hdom : ((1 + |(p.1 : ℝ)|) * (1 + |(p.2 : ℝ)|)) / 2 ≤
      1 + ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
    have h1x : 2 * |(p.1 : ℝ)| ≤ 1 + (p.1 : ℝ) ^ 2 := by
      have : 0 ≤ (|(p.1 : ℝ)| - 1) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (p.1 : ℝ)]
    have h1y : 2 * |(p.2 : ℝ)| ≤ 1 + (p.2 : ℝ) ^ 2 := by
      have : 0 ≤ (|(p.2 : ℝ)| - 1) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (p.2 : ℝ)]
    have hxy : 2 * (|(p.1 : ℝ)| * |(p.2 : ℝ)|) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
      have : 0 ≤ (|(p.1 : ℝ)| - |(p.2 : ℝ)|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (p.1 : ℝ), sq_abs (p.2 : ℝ)]
    have hexp : (1 + |(p.1 : ℝ)|) * (1 + |(p.2 : ℝ)|) =
        1 + |(p.1 : ℝ)| + |(p.2 : ℝ)| + |(p.1 : ℝ)| * |(p.2 : ℝ)| := by ring
    linarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
  have hpow : (1 + ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ (-τ) ≤
      (((1 + |(p.1 : ℝ)|) * (1 + |(p.2 : ℝ)|)) / 2) ^ (-τ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hdom (by linarith)
  have hsplit : (((1 + |(p.1 : ℝ)|) * (1 + |(p.2 : ℝ)|)) / 2) ^ (-τ) =
      (2 : ℝ) ^ τ * ((1 + |(p.1 : ℝ)|) ^ (-τ) * (1 + |(p.2 : ℝ)|) ^ (-τ)) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), neg_neg]
    ring
  linarith

/-- Summability of `sobolevSpectralDensity2D τ` over `ℤ × ℤ` for `τ > 2` (as used on `𝕋²`). -/
theorem summable_sobolevSpectralDensity2D_of_two_lt {τ : ℝ} (hτ : 2 < τ) :
    Summable (sobolevSpectralDensity2D τ) :=
  summable_sobolevSpectralDensity2D (by linarith)

/-- `L¹(ℤ × ℤ)` membership of `sobolevSpectralDensity2D τ` for `τ > 1` with respect to
`Measure.count`. -/
theorem memLp_one_sobolevSpectralDensity2D {τ : ℝ} (hτ : 1 < τ) :
    MemLp (sobolevSpectralDensity2D τ) 1 Measure.count := by
  rw [memLp_one_iff_integrable, integrable_count_iff]
  refine (summable_sobolevSpectralDensity2D hτ).congr fun p ↦ ?_
  rw [Real.norm_of_nonneg (sobolevSpectralDensity2D_nonneg τ p)]

/-- `L∞(ℤ × ℤ)` membership of `sobolevSpectralDensity2D τ` for `τ ≥ 0` with respect to
`Measure.count`. -/
theorem memLp_top_sobolevSpectralDensity2D {τ : ℝ} (hτ : 0 ≤ τ) :
    MemLp (sobolevSpectralDensity2D τ) ⊤ Measure.count := by
  refine memLp_top_of_bound (Measurable.aestronglyMeasurable (measurable_of_countable _)) 1 ?_
  refine Filter.Eventually.of_forall fun p ↦ ?_
  rw [Real.norm_of_nonneg (sobolevSpectralDensity2D_nonneg τ p)]
  exact sobolevSpectralDensity2D_le_one hτ p

end Sobolev2D

end Papers.arxiv_2608_04853
