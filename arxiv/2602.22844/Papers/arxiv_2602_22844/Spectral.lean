module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruzhansky, Sergo A. Episkoposian,
   Rafik Yeghoyan, "Compactness and Spectral Properties of Multiplier Operators in the Walsh
   System", arXiv:2602.22844, https://arxiv.org/abs/2602.22844. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22844.HausdorffYoung
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Spectral Properties of Walsh Multiplier Operators and Explicit Symbol Examples

This module develops the spectral theory of bounded and compact Walsh multiplier operators on
`Lp ℂ p unitIntervalVolume` together with concrete symbol constructions illustrating the compact and
non-compact regimes.

## Main declarations

* `Papers.«arxiv-2602.22844».IsWalshMultiplier.hasEigenvalue`,
  `Papers.«arxiv-2602.22844».IsWalshMultiplier.mem_spectrum`: point spectrum inclusion showing that
  each Walsh function `walshLp p n` is an eigenvector with eigenvalue `a n ∈ spectrum ℂ T`.
* `Papers.«arxiv-2602.22844».IsWalshMultiplier.mem_resolventSet_two_iff`,
  `Papers.«arxiv-2602.22844».IsWalshMultiplier.spectrum_two_eq_closure`,
  `Papers.«arxiv-2602.22844».IsWalshMultiplier.resolvent_two_eq`,
  `Papers.«arxiv-2602.22844».IsWalshMultiplier.norm_resolvent_two_eq`,
  `Papers.«arxiv-2602.22844».IsWalshMultiplier.norm_inv_sub_scalar_two_eq`: complete spectral and
  resolvent characterization for Walsh multipliers on `L^2[0, 1]`.
* `Papers.«arxiv-2602.22844».IsWalshMultiplier.closure_range_subset_spectrum`: lower spectral
  inclusion `closure (Set.range a) ⊆ spectrum ℂ T` for all `1 ≤ p ≤ ∞`.
* `Papers.«arxiv-2602.22844».IsCompactOperator.walsh_zero_mem_spectrum`,
  `Papers.«arxiv-2602.22844».compact_walshMultiplier_spectrum_properties`: Riesz–Schauder spectral
  structure of compact Walsh multipliers on `L^p[0, 1]`.
* `Papers.«arxiv-2602.22844».harmSymbol`, `Papers.«arxiv-2602.22844».harmMultiplier`,
  `Papers.«arxiv-2602.22844».harmMultiplierLpToL2`: compact harmonic Walsh multipliers with symbol
  `a_n = (n + 1)⁻¹`.
* `Papers.«arxiv-2602.22844».altSymbol`, `Papers.«arxiv-2602.22844».dyadicHalfShift`,
  `Papers.«arxiv-2602.22844».altMultiplier`, `Papers.«arxiv-2602.22844».altMultiplierLpToL2`:
  non-compact alternating Walsh multipliers with symbol `a_n = (-1)^n` realized via the
  measure-preserving dyadic half-shift on `(0, 1)`.

## Source correspondence

Formalizes Section 4 (`\label{sec:spectral}`, Proposition `\label{prop:point}`, Theorem
`\label{thm:spectrumL2}`, Theorem `\label{thm:incl}`, Proposition `\label{prop:compactSpectrum}`,
and the Remark after `\label{prop:compactSpectrum}`) and Section 5 (`\label{sec:examples}`) of
`Compactness_Walsh_System.tex` (`arXiv:2602.22844v1`).

In Theorem `\label{thm:incl}`, the source proof invokes Lemma `\label{lem:linftyMultiplier}` to
invert `T_a - λ I` for `λ ∉ closure (Set.range a)` when `p ≠ 2`, whereas bounded symbols do not in
general induce bounded Walsh multipliers for `p ≠ 2` (see `README.md#formalization-notes`). Here
`IsWalshMultiplier.closure_range_subset_spectrum` proves the inclusion directly for all
`1 ≤ p ≤ ∞` from `a n ∈ spectrum ℂ T` and closedness of the Banach-algebra spectrum.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Ring

namespace Papers.arxiv_2602_22844

/-! ### Section 4.1: Point spectrum -/

section PointSpectrum

/-- Each Walsh function `walshLp p n` is an eigenvector of a bounded Walsh multiplier `T` on
`L^p[0, 1]` (`1 ≤ p ≤ ∞`) with eigenvalue `a n` (`\label{prop:point}`). -/
theorem IsWalshMultiplier.hasEigenvector {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ℕ → ℂ}
    {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume}
    (hT : IsWalshMultiplier a T) (n : ℕ) :
    Module.End.HasEigenvector T.toLinearMap (a n) (walshLp p n) :=
  ⟨Module.End.mem_eigenspace_iff.mpr (hT.apply_walshLp n), walshLp_ne_zero p n⟩

/-- For any bounded Walsh multiplier `T` on `L^p[0, 1]` (`1 ≤ p ≤ ∞`), every symbol entry `a n`
belongs to the point spectrum of `T` (`\label{prop:point}`). -/
theorem IsWalshMultiplier.hasEigenvalue {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ℕ → ℂ}
    {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume}
    (hT : IsWalshMultiplier a T) (n : ℕ) :
    Module.End.HasEigenvalue T.toLinearMap (a n) :=
  Module.End.hasEigenvalue_of_hasEigenvector (hT.hasEigenvector n)

/-- Every symbol entry `a n` of a bounded Walsh multiplier `T` on `L^p[0, 1]` (`1 ≤ p ≤ ∞`) belongs
to `spectrum ℂ T` (`\label{prop:point}`). -/
theorem IsWalshMultiplier.mem_spectrum {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ℕ → ℂ}
    {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume}
    (hT : IsWalshMultiplier a T) (n : ℕ) :
    a n ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff]
  intro hu
  obtain ⟨u, hu_eq⟩ := hu
  have hzero : (algebraMap ℂ (Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume) (a n) - T)
      (walshLp p n) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self,
      hT.apply_walshLp n, sub_self]
  have h1 := DFunLike.congr_fun u.inv_mul (walshLp p n)
  rw [hu_eq, mul_apply_eq_comp, hzero, map_zero, one_apply_eq_self] at h1
  exact walshLp_ne_zero p n h1.symm

end PointSpectrum

/-! ### Section 4.2: Complete description of the spectrum on `L^2[0, 1]` -/

section SpectrumL2

private lemma bound_inv_sub_of_delta {a : ℕ → ℂ} {μ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ n : ℕ, δ ≤ ‖a n - μ‖) (n : ℕ) :
    ‖(μ - a n)⁻¹‖ ≤ δ⁻¹ := by
  rw [norm_inv, norm_sub_rev]
  exact inv_anti₀ hδ (hbound n)

private lemma isLeftRightInverse_walshMultiplierTwoOfBdd {a : ℕ → ℂ}
    {T : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume}
    (hT : IsWalshMultiplier a T) {μ : ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n : ℕ, ‖(μ - a n)⁻¹‖ ≤ M)
    (hne : ∀ n : ℕ, μ - a n ≠ 0) :
    (algebraMap ℂ (Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume) μ - T) *
        walshMultiplierTwoOfBdd (fun n ↦ (μ - a n)⁻¹) M hM hbound = 1 ∧
      walshMultiplierTwoOfBdd (fun n ↦ (μ - a n)⁻¹) M hM hbound *
        (algebraMap ℂ (Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume) μ - T) = 1 := by
  let R := walshMultiplierTwoOfBdd (fun n ↦ (μ - a n)⁻¹) M hM hbound
  have hR : IsWalshMultiplier (fun n ↦ (μ - a n)⁻¹) R :=
    isWalshMultiplier_walshMultiplierTwoOfBdd (fun n ↦ (μ - a n)⁻¹) M hM hbound
  have hid : IsWalshMultiplier (fun _ : ℕ ↦ (1 : ℂ))
      (1 : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume) := by
    rw [isWalshMultiplier_iff]
    intro n
    simp
  have h2_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  constructor
  · refine IsWalshMultiplier.eq_of_isWalshMultiplier h2_top ?_ hid
    rw [isWalshMultiplier_iff]
    intro n
    rw [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, hR.apply_walshLp n, map_smul,
      sub_apply, smul_apply, one_apply_eq_self, hT.apply_walshLp n, ← sub_smul, smul_smul,
      inv_mul_cancel₀ (hne n)]
  · refine IsWalshMultiplier.eq_of_isWalshMultiplier h2_top ?_ hid
    rw [isWalshMultiplier_iff]
    intro n
    rw [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, sub_apply, smul_apply,
      one_apply_eq_self, hT.apply_walshLp n, ← sub_smul, map_smul, hR.apply_walshLp n,
      smul_smul, mul_inv_cancel₀ (hne n)]

/-- Characterization of the resolvent set of a bounded Walsh multiplier on `L^2[0, 1]`:
`μ ∈ resolventSet ℂ T` if and only if `‖a n - μ‖` is uniformly bounded away from zero
(`\label{thm:spectrumL2}`). -/
theorem IsWalshMultiplier.mem_resolventSet_two_iff {a : ℕ → ℂ}
    {T : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume}
    (hT : IsWalshMultiplier a T) (μ : ℂ) :
    μ ∈ resolventSet ℂ T ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ ‖a n - μ‖ := by
  constructor
  · intro hμ
    rw [spectrum.mem_resolventSet_iff] at hμ
    let R : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume := ↑hμ.unit⁻¹
    let M : ℝ := max ‖R‖ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun n ↦ ?_⟩
    have h1 : R ((algebraMap ℂ _ μ - T) (walshLp 2 n)) = walshLp 2 n := by
      have hmul := DFunLike.congr_fun hμ.val_inv_mul (walshLp 2 n)
      simpa only [R, mul_apply_eq_comp, one_apply_eq_self] using hmul
    have hsub : (algebraMap ℂ (Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume) μ - T)
        (walshLp 2 n) = (μ - a n) • walshLp 2 n := by
      rw [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self,
        hT.apply_walshLp n, sub_smul]
    have hnorm : (1 : ℝ) ≤ M * ‖a n - μ‖ := by
      calc (1 : ℝ) = ‖walshLp 2 n‖ := (norm_walshLp 2 n).symm
        _ = ‖R ((μ - a n) • walshLp 2 n)‖ := by rw [← hsub, h1]
        _ ≤ ‖R‖ * ‖(μ - a n) • walshLp 2 n‖ := R.le_opNorm _
        _ = ‖R‖ * ‖a n - μ‖ := by rw [norm_smul, norm_walshLp, mul_one, norm_sub_rev]
        _ ≤ M * ‖a n - μ‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    exact (inv_le_iff_one_le_mul₀' hM_pos).mpr hnorm
  · rintro ⟨δ, hδ, hbound⟩
    have hne : ∀ n : ℕ, μ - a n ≠ 0 := fun n h0 ↦ by
      have hn : ‖a n - μ‖ = 0 := by rw [norm_sub_rev, h0, norm_zero]
      linarith [hbound n]
    have hinv := isLeftRightInverse_walshMultiplierTwoOfBdd hT (inv_nonneg.mpr hδ.le)
      (bound_inv_sub_of_delta hδ hbound) hne
    exact spectrum.mem_resolventSet_of_left_right_inverse hinv.1 hinv.2

/-- Complete description of the spectrum on `L^2[0, 1]`: for any bounded Walsh multiplier `T` with
symbol `a`, `spectrum ℂ T = closure (Set.range a)` (`\label{thm:spectrumL2}`). -/
theorem IsWalshMultiplier.spectrum_two_eq_closure {a : ℕ → ℂ}
    {T : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume}
    (hT : IsWalshMultiplier a T) :
    spectrum ℂ T = closure (Set.range a) := by
  ext μ
  rw [← not_iff_not, spectrum.notMem_iff, ← spectrum.mem_resolventSet_iff,
    hT.mem_resolventSet_two_iff μ, Metric.mem_closure_iff]
  push Not
  constructor
  · rintro ⟨δ, hδ, hbound⟩
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    rcases hz with ⟨n, rfl⟩
    rw [Complex.dist_eq, norm_sub_rev]
    exact hbound n
  · rintro ⟨δ, hδ, hdist⟩
    refine ⟨δ, hδ, fun n ↦ ?_⟩
    have h := hdist (a n) ⟨n, rfl⟩
    rwa [Complex.dist_eq, norm_sub_rev] at h

/-- Explicit multiplier representation of `resolvent T μ = (μ • 1 - T)⁻¹ʳ` on `L^2[0, 1]` for
`μ ∈ resolventSet ℂ T` (`\label{thm:spectrumL2}`). -/
theorem IsWalshMultiplier.resolvent_two_eq {a : ℕ → ℂ}
    {T : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume}
    (hT : IsWalshMultiplier a T) {μ : ℂ} (hμ : μ ∈ resolventSet ℂ T) :
    ∃ (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ n : ℕ, ‖(μ - a n)⁻¹‖ ≤ M),
      resolvent T μ = walshMultiplierTwoOfBdd (fun n ↦ (μ - a n)⁻¹) M hM hbound := by
  obtain ⟨δ, hδ, hbound_δ⟩ := (hT.mem_resolventSet_two_iff μ).mp hμ
  have hM : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  have hbound : ∀ n : ℕ, ‖(μ - a n)⁻¹‖ ≤ δ⁻¹ := bound_inv_sub_of_delta hδ hbound_δ
  have hne : ∀ n : ℕ, μ - a n ≠ 0 := fun n h0 ↦ by
    have hn : ‖a n - μ‖ = 0 := by rw [norm_sub_rev, h0, norm_zero]
    linarith [hbound_δ n]
  refine ⟨δ⁻¹, hM, hbound, ?_⟩
  have hinv := isLeftRightInverse_walshMultiplierTwoOfBdd hT hM hbound hne
  let u : (Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume)ˣ :=
    ⟨algebraMap ℂ _ μ - T, walshMultiplierTwoOfBdd (fun n ↦ (μ - a n)⁻¹) δ⁻¹ hM hbound,
      hinv.1, hinv.2⟩
  change Ring.inverse (u : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume) = _
  exact Ring.inverse_unit u

/-- Exact operator norm of the resolvent `resolvent T μ = (μ • 1 - T)⁻¹ʳ` of a bounded Walsh
multiplier on `L^2[0, 1]` (`\label{thm:spectrumL2}`). -/
theorem IsWalshMultiplier.norm_resolvent_two_eq {a : ℕ → ℂ}
    {T : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume}
    (hT : IsWalshMultiplier a T) {μ : ℂ} (hμ : μ ∈ resolventSet ℂ T) :
    ‖resolvent T μ‖ = ⨆ n : ℕ, ‖a n - μ‖⁻¹ := by
  obtain ⟨δ, hδ, hbound_δ⟩ := (hT.mem_resolventSet_two_iff μ).mp hμ
  have hb : BddAbove (Set.range fun n : ℕ ↦ ‖a n - μ‖⁻¹) :=
    ⟨δ⁻¹, by rintro _ ⟨n, rfl⟩; exact inv_anti₀ hδ (hbound_δ n)⟩
  have hM_nn : 0 ≤ ⨆ n : ℕ, ‖a n - μ‖⁻¹ :=
    le_trans (inv_nonneg.mpr (norm_nonneg (a 0 - μ))) (le_ciSup hb 0)
  have hle_sup : ∀ n : ℕ, ‖(μ - a n)⁻¹‖ ≤ ⨆ m : ℕ, ‖a m - μ‖⁻¹ := fun n ↦ by
    rw [norm_inv, norm_sub_rev]
    exact le_ciSup hb n
  have hne : ∀ n : ℕ, μ - a n ≠ 0 := fun n h0 ↦ by
    have hn : ‖a n - μ‖ = 0 := by rw [norm_sub_rev, h0, norm_zero]
    linarith [hbound_δ n]
  have hinv := isLeftRightInverse_walshMultiplierTwoOfBdd hT hM_nn hle_sup hne
  let R := walshMultiplierTwoOfBdd (fun n ↦ (μ - a n)⁻¹) (⨆ m : ℕ, ‖a m - μ‖⁻¹) hM_nn hle_sup
  let u : (Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume)ˣ :=
    ⟨algebraMap ℂ _ μ - T, R, hinv.1, hinv.2⟩
  have hres_eq : resolvent T μ = R := Ring.inverse_unit u
  rw [hres_eq]
  apply le_antisymm
  · exact norm_walshMultiplierTwoOfBdd_le _ _ hM_nn hle_sup
  · refine ciSup_le fun n ↦ ?_
    have hRn := (isWalshMultiplier_walshMultiplierTwoOfBdd
      (fun m ↦ (μ - a m)⁻¹) (⨆ m : ℕ, ‖a m - μ‖⁻¹) hM_nn hle_sup).norm_symbol_le n
    rwa [norm_inv, norm_sub_rev] at hRn

/-- Exact operator norm of `Ring.inverse (T - μ • 1)` on `L^2[0, 1]` matching the sign convention
`‖(T_a - λ I)⁻¹‖_{L^2 → L^2} = sup_{n ≥ 0} |a_n - λ|⁻¹` (`\label{thm:spectrumL2}`). -/
theorem IsWalshMultiplier.norm_inv_sub_scalar_two_eq {a : ℕ → ℂ}
    {T : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume}
    (hT : IsWalshMultiplier a T) {μ : ℂ} (hμ : μ ∈ resolventSet ℂ T) :
    ‖Ring.inverse (T - μ • (1 : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume))‖ =
      ⨆ n : ℕ, ‖a n - μ‖⁻¹ := by
  have hneg : T - μ • (1 : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume) =
      -(algebraMap ℂ (Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume) μ - T) := by
    rw [Algebra.algebraMap_eq_smul_one, neg_sub]
  have hu : IsUnit (algebraMap ℂ
      (Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume) μ - T) :=
    spectrum.mem_resolventSet_iff.mp hμ
  have hinv_neg : Ring.inverse
      (-(algebraMap ℂ (Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume) μ - T)) =
      -resolvent T μ := by
    let v : (Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume)ˣ :=
      ⟨-(algebraMap ℂ _ μ - T), -↑hu.unit⁻¹,
        by rw [neg_mul_neg]; exact hu.mul_val_inv,
        by rw [neg_mul_neg]; exact hu.val_inv_mul⟩
    change Ring.inverse (v : Lp ℂ 2 unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume) = _
    rw [Ring.inverse_unit v, spectrum.resolvent_eq hμ]
    rfl
  rw [hneg, hinv_neg, norm_neg, hT.norm_resolvent_two_eq hμ]

end SpectrumL2

/-! ### Section 4.3: Lower spectral estimate for all `1 ≤ p ≤ ∞` -/

section SpectralInclusion

/-- For every `1 ≤ p ≤ ∞` and every bounded Walsh multiplier `T` on `L^p[0, 1]` with symbol `a`,
`closure (Set.range a) ⊆ spectrum ℂ T` (`\label{thm:incl}`). -/
theorem IsWalshMultiplier.closure_range_subset_spectrum {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ℕ → ℂ}
    {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume}
    (hT : IsWalshMultiplier a T) :
    closure (Set.range a) ⊆ spectrum ℂ T :=
  (spectrum.isClosed T).closure_subset_iff.mpr (Set.range_subset_iff.mpr hT.mem_spectrum)

end SpectralInclusion

/-! ### Section 4.4: Compact Walsh multipliers and Riesz–Schauder spectrum -/

section CompactSpectrum

/-- For any compact operator `T` on `L^p[0, 1]` (`1 ≤ p ≤ ∞`), `0` belongs to `spectrum ℂ T`
because `L^p[0, 1]` is infinite-dimensional (`\label{prop:compactSpectrum}`). -/
theorem IsCompactOperator.walsh_zero_mem_spectrum {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume}
    (hcomp : IsCompactOperator T) :
    (0 : ℂ) ∈ spectrum ℂ T := by
  rw [spectrum.zero_mem_iff]
  rintro ⟨u, hu⟩
  have hid_eq : (1 : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume) =
      T.comp (↑u⁻¹ : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume) := by
    rw [← ContinuousLinearMap.mul_def, ← hu, Units.mul_inv]
  have hid_cpt : IsCompactOperator (_root_.id : Lp ℂ p unitIntervalVolume →
      Lp ℂ p unitIntervalVolume) := by
    change IsCompactOperator ⇑(1 : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume)
    rw [hid_eq]
    exact hcomp.comp_clm _
  exact not_finiteDimensional_Lp_unitIntervalVolume p
    (FiniteDimensional.of_isCompactOperator_id hid_cpt)

/-- Complete Riesz–Schauder spectral summary for a compact Walsh multiplier `T` on `L^p[0, 1]`
(`1 ≤ p ≤ ∞`), together with the symbol accumulation property (`\label{prop:compactSpectrum}` and
the subsequent Remark). -/
theorem compact_walshMultiplier_spectrum_properties {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ℕ → ℂ}
    {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume}
    (hT : IsWalshMultiplier a T) (hcomp : IsCompactOperator T) :
    (0 : ℂ) ∈ spectrum ℂ T ∧
      (spectrum ℂ T).Countable ∧
      (∀ ε : ℝ, 0 < ε → {μ ∈ spectrum ℂ T | ε ≤ ‖μ‖}.Finite) ∧
      (∀ μ ∈ spectrum ℂ T, μ ≠ 0 →
        Module.End.HasEigenvalue T.toLinearMap μ ∧
          FiniteDimensional ℂ (Module.End.eigenspace T.toLinearMap μ)) ∧
      (∀ μ : ℂ, AccPt μ (𝓟 (spectrum ℂ T)) → μ = 0) ∧
      (∀ n : ℕ, Module.End.HasEigenvalue T.toLinearMap (a n)) ∧
      (∀ μ : ℂ, AccPt μ (𝓟 (Set.range a)) → μ = 0) := by
  refine ⟨IsCompactOperator.walsh_zero_mem_spectrum hcomp, hcomp.countable_spectrum,
    fun _ hε ↦ hcomp.finite_spectrum_norm_ge hε,
    fun μ hμ hne ↦ ⟨(hcomp.hasEigenvalue_iff_mem_spectrum hne).mpr hμ,
      hcomp.finiteDimensional_eigenspace hne⟩,
    fun _ hacc ↦ hcomp.eq_zero_of_accPt_spectrum hacc,
    hT.hasEigenvalue, fun μ hacc ↦ ?_⟩
  have hsub : Set.range a ⊆ spectrum ℂ T := Set.range_subset_iff.mpr hT.mem_spectrum
  exact hcomp.eq_zero_of_accPt_spectrum (hacc.mono (principal_mono.mpr hsub))

end CompactSpectrum

/-! ### Section 5.1: Example 1 — Harmonic symbol `a_n = 1 / (n + 1)` -/

section HarmonicExample

/-- Harmonic Walsh multiplier symbol `a_n = (n + 1)⁻¹` (`\label{sec:examples}`). -/
noncomputable def harmSymbol (n : ℕ) : ℂ :=
  ((n : ℂ) + 1)⁻¹

/-- Unfolding lemma for `harmSymbol`. -/
theorem harmSymbol_def (n : ℕ) : harmSymbol n = ((n : ℂ) + 1)⁻¹ := by
  rw [harmSymbol]

@[simp]
theorem norm_harmSymbol (n : ℕ) : ‖harmSymbol n‖ = ((n : ℝ) + 1)⁻¹ := by
  rw [harmSymbol_def, norm_inv]
  have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Every entry of `harmSymbol` has norm at most `1`. -/
theorem norm_harmSymbol_le_one (n : ℕ) : ‖harmSymbol n‖ ≤ 1 := by
  rw [norm_harmSymbol]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- The harmonic symbol `harmSymbol n = (n + 1)⁻¹` tends to `0` as `n → ∞`. -/
theorem tendsto_harmSymbol_zero : Tendsto harmSymbol atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_harmSymbol, ← one_div]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- For every real `q > 1`, `harmSymbol` belongs to `ℓ^q`. -/
theorem memℓp_harmSymbol {q : ℝ} (hq : 1 < q) : Memℓp harmSymbol (ENNReal.ofReal q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  rw [memℓp_gen_iff (by rw [hqr]; exact hq0), hqr]
  have hsum := (Real.summable_one_div_nat_add_rpow 1 q).mpr hq
  refine hsum.congr fun n ↦ ?_
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  rw [norm_harmSymbol, Real.inv_rpow hpos.le, abs_of_pos hpos, one_div]

/-- Bundled `ℓ^p` element for `harmSymbol` when `1 < p < ∞`. -/
noncomputable def harmSymbolLp (p : ℝ≥0∞) (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    lp (fun _ : ℕ ↦ ℂ) p :=
  ⟨harmSymbol, by
    have hpr : 1 < p.toReal := by
      rw [← ENNReal.ofReal_lt_iff_lt_toReal one_pos.le hp_top, ENNReal.ofReal_one]
      exact hp1
    have heq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
    exact heq ▸ memℓp_harmSymbol hpr⟩

@[simp]
theorem coeFn_harmSymbolLp (p : ℝ≥0∞) (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ⇑(harmSymbolLp p hp1 hp_top) = harmSymbol := by
  rw [harmSymbolLp]

private lemma one_lt_two_ennreal : (1 : ℝ≥0∞) < 2 := by norm_num

/-- Bounded Walsh multiplier on `L^p[0, 1]` (`1 < p < ∞`) with harmonic symbol `a_n = (n + 1)⁻¹`,
constructed via `walshMultiplierOfMemℓp` for `1 < p ≤ 2` and `walshMultiplierOfMemℓ2` for
`2 < p < ∞` (`\label{sec:examples}`). -/
noncomputable def harmMultiplier (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume :=
  if hp2 : p ≤ 2 then
    let _ : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent Fact.out
    let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
    walshMultiplierOfMemℓp (q := p.conjExponent) hp2 (harmSymbolLp p hp1 hp_top)
  else
    walshMultiplierOfMemℓ2 p (le_of_not_ge hp2)
      (harmSymbolLp 2 one_lt_two_ennreal ENNReal.ofNat_ne_top)

/-- `harmMultiplier p hp1 hp_top` is a Walsh multiplier with symbol `harmSymbol`. -/
theorem isWalshMultiplier_harmMultiplier (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) :
    IsWalshMultiplier harmSymbol (harmMultiplier p hp1 hp_top) := by
  rw [harmMultiplier]
  split_ifs with hp2
  · let _ : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent Fact.out
    let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
    have h := isWalshMultiplier_walshMultiplierOfMemℓp (q := p.conjExponent) hp2
      (harmSymbolLp p hp1 hp_top)
    rwa [coeFn_harmSymbolLp] at h
  · have h := isWalshMultiplier_walshMultiplierOfMemℓ2 p (le_of_not_ge hp2)
      (harmSymbolLp 2 one_lt_two_ennreal ENNReal.ofNat_ne_top)
    rwa [coeFn_harmSymbolLp] at h

/-- For every `1 < p < ∞`, the harmonic Walsh multiplier `harmMultiplier` is a compact operator on
`L^p[0, 1]` (`\label{sec:examples}`). -/
theorem isCompactOperator_harmMultiplier (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) :
    IsCompactOperator (harmMultiplier p hp1 hp_top) := by
  rw [harmMultiplier]
  split_ifs with hp2
  · let _ : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent Fact.out
    let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
    exact isCompactOperator_walshMultiplierOfMemℓp (q := p.conjExponent) hp2
      (harmSymbolLp p hp1 hp_top)
  · exact isCompactOperator_walshMultiplierOfMemℓ2 p (le_of_not_ge hp2) hp_top
      (harmSymbolLp 2 one_lt_two_ennreal ENNReal.ofNat_ne_top)

/-- Exact spectrum of the harmonic Walsh multiplier on `L^2[0, 1]`:
`spectrum ℂ (harmMultiplier 2 ...) = insert 0 (Set.range harmSymbol)` (`\label{sec:examples}`). -/
theorem spectrum_harmMultiplier_two :
    spectrum ℂ (harmMultiplier 2 (by norm_num) ENNReal.ofNat_ne_top) =
      insert 0 (Set.range harmSymbol) := by
  have hmul := isWalshMultiplier_harmMultiplier 2 (by norm_num) ENNReal.ofNat_ne_top
  rw [hmul.spectrum_two_eq_closure]
  apply Subset.antisymm
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      exact Set.mem_insert 0 _
    · refine Set.mem_insert_of_mem 0 ?_
      have hpos : 0 < ‖z‖ / 2 := half_pos (norm_pos_iff.mpr hz0)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_harmSymbol_zero (‖z‖ / 2) hpos
      have hfin : (Finset.image harmSymbol (Finset.range N) : Set ℂ).Finite :=
        Finset.finite_toSet _
      have hclosed : IsClosed (Finset.image harmSymbol (Finset.range N) : Set ℂ) :=
        hfin.isClosed
      have hz_mem : z ∈ (Finset.image harmSymbol (Finset.range N) : Set ℂ) := by
        by_contra hnot
        have hopen : IsOpen ((Finset.image harmSymbol (Finset.range N) : Set ℂ)ᶜ) :=
          hclosed.isOpen_compl
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen z hnot
        let r := min (‖z‖ / 2) δ
        have hr_pos : 0 < r := lt_min hpos hδ
        obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.mp hz r hr_pos
        rcases hw with ⟨n, rfl⟩
        by_cases hnN : n < N
        · have hmem : harmSymbol n ∈ (Finset.image harmSymbol (Finset.range N) : Set ℂ) :=
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hnN))
          have hlt_δ : dist (harmSymbol n) z < δ := by
            rw [dist_comm]
            exact hzw.trans_le (min_le_right _ _)
          exact hball hlt_δ hmem
        · have h1 := hN n (not_lt.mp hnN)
          rw [dist_zero_right] at h1
          have hlt2 : ‖z - harmSymbol n‖ < ‖z‖ / 2 := by
            rw [← dist_eq_norm]
            exact hzw.trans_le (min_le_left _ _)
          have htri : ‖z‖ ≤ ‖z - harmSymbol n‖ + ‖harmSymbol n‖ := by
            simpa using norm_add_le (z - harmSymbol n) (harmSymbol n)
          linarith
      obtain ⟨n, _, hzn⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz_mem)
      exact ⟨n, hzn⟩
  · refine Set.insert_subset ?_ subset_closure
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_harmSymbol_zero ε hε
    refine ⟨harmSymbol N, ⟨N, rfl⟩, ?_⟩
    simpa [dist_comm] using hN N le_rfl

/-- Bounded harmonic Walsh multiplier `L^p[0, 1] →L[ℂ] L^2[0, 1]` for `2 ≤ p ≤ ∞`
(`\label{sec:examples}`). -/
noncomputable def harmMultiplierLpToL2 (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) :
    Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume :=
  walshMultiplierLpToL2OfBdd p hp2 harmSymbol 1 zero_le_one norm_harmSymbol_le_one

/-- `harmMultiplierLpToL2 p hp2` is a Walsh multiplier with symbol `harmSymbol`. -/
theorem isWalshMultiplier_harmMultiplierLpToL2 (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) :
    IsWalshMultiplier harmSymbol (harmMultiplierLpToL2 p hp2) :=
  isWalshMultiplier_walshMultiplierLpToL2OfBdd p hp2 harmSymbol 1 zero_le_one norm_harmSymbol_le_one

/-- For `2 ≤ p < ∞`, `harmMultiplierLpToL2 p hp2` is a compact operator from `L^p[0, 1]` to
`L^2[0, 1]` (`\label{sec:examples}`). -/
theorem isCompactOperator_harmMultiplierLpToL2 (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (hp_top : p ≠ ∞) :
    IsCompactOperator (harmMultiplierLpToL2 p hp2) := by
  have hM : ∀ N : ℕ, 0 ≤ ((N : ℝ) + 2)⁻¹ := fun _ ↦ by positivity
  have htail_le : ∀ (N n : ℕ), N < n → ‖harmSymbol n‖ ≤ ((N : ℝ) + 2)⁻¹ := fun N n hn ↦ by
    rw [norm_harmSymbol]
    have hle : (N : ℝ) + 2 ≤ (n : ℝ) + 1 := by
      have : (N + 1 : ℕ) ≤ n := hn
      have hcast : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr this
      push_cast at hcast
      linarith
    exact inv_anti₀ (by positivity) hle
  have hop_le : ∀ N : ℕ,
      ‖harmMultiplierLpToL2 p hp2 - walshMultiplierTrunc p 2 harmSymbol N‖ ≤ ((N : ℝ) + 2)⁻¹ := by
    intro N
    let tailSym : ℕ → ℂ := fun n ↦ if n ≤ N then 0 else harmSymbol n
    have htail_bdd : ∀ n : ℕ, ‖tailSym n‖ ≤ ((N : ℝ) + 2)⁻¹ := fun n ↦ by
      dsimp only [tailSym]
      split_ifs with hn
      · rw [norm_zero]; exact hM N
      · exact htail_le N n (not_le.mp hn)
    have hcomp_mul : IsWalshMultiplier tailSym
        ((walshMultiplierTwoOfBdd tailSym (((N : ℝ) + 2)⁻¹) (hM N) htail_bdd).comp
          (lpInclusionCLM p 2 hp2)) := by
      rw [isWalshMultiplier_iff]
      intro n
      rw [ContinuousLinearMap.comp_apply, lpInclusionCLM_walshLp]
      exact (isWalshMultiplier_walshMultiplierTwoOfBdd tailSym _ (hM N) htail_bdd).apply_walshLp n
    have hdiff : harmMultiplierLpToL2 p hp2 - walshMultiplierTrunc p 2 harmSymbol N =
        (walshMultiplierTwoOfBdd tailSym (((N : ℝ) + 2)⁻¹) (hM N) htail_bdd).comp
          (lpInclusionCLM p 2 hp2) := by
      refine IsWalshMultiplier.eq_of_isWalshMultiplier hp_top ?_ hcomp_mul
      rw [isWalshMultiplier_iff]
      intro n
      rw [sub_apply, (isWalshMultiplier_harmMultiplierLpToL2 p hp2).apply_walshLp n,
        walshMultiplierTrunc_apply]
      dsimp only [tailSym]
      simp only [walshCoeff_walshLp]
      split_ifs with hn
      · have hsum : ∑ m ∈ Finset.range (N + 1),
            (harmSymbol m * (if n = m then 1 else 0)) • walshLp 2 m =
            harmSymbol n • walshLp 2 n := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro m _ hmn; simp [hmn.symm]
          · intro hn_mem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hn_mem
        rw [hsum, sub_self, zero_smul]
      · have hsum : ∑ m ∈ Finset.range (N + 1),
            (harmSymbol m * (if n = m then 1 else 0)) • walshLp 2 m = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by
            have hnm : n ≠ m := fun h ↦ hn (Nat.le_of_lt_succ (h ▸ Finset.mem_range.mp hm))
            simp [hnm]
        rw [hsum, sub_zero]
    rw [hdiff]
    calc ‖(walshMultiplierTwoOfBdd tailSym (((N : ℝ) + 2)⁻¹) (hM N) htail_bdd).comp
            (lpInclusionCLM p 2 hp2)‖
        ≤ ‖walshMultiplierTwoOfBdd tailSym (((N : ℝ) + 2)⁻¹) (hM N) htail_bdd‖ *
            ‖lpInclusionCLM p 2 hp2‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ((N : ℝ) + 2)⁻¹ * 1 :=
          mul_le_mul (norm_walshMultiplierTwoOfBdd_le _ _ (hM N) htail_bdd)
            (norm_lpInclusionCLM_le p 2 hp2) (norm_nonneg _) (hM N)
      _ = ((N : ℝ) + 2)⁻¹ := mul_one _
  have hlim_zero : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simp_rw [← one_div]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun N ↦ ?_
    push_cast
    ring_nf
  have htend : Tendsto (fun N : ℕ ↦ walshMultiplierTrunc p 2 harmSymbol N) atTop
      (𝓝 (harmMultiplierLpToL2 p hp2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim_zero
    rw [norm_sub_rev]
    exact hop_le N
  exact isCompactOperator_of_tendsto htend
    (Eventually.of_forall fun N ↦ isCompactOperator_walshMultiplierTrunc p 2 harmSymbol N)

end HarmonicExample

/-! ### Section 5.2: Example 2 — Alternating symbol `a_n = (-1)^n` via dyadic half-shift -/

section AlternatingExample

/-- Alternating Walsh multiplier symbol `a_n = (-1)^n` (`\label{sec:examples}`). -/
def altSymbol (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n

/-- Unfolding lemma for `altSymbol`. -/
theorem altSymbol_def (n : ℕ) : altSymbol n = (-1 : ℂ) ^ n := by
  rw [altSymbol]

@[simp]
theorem altSymbol_mul_two (k : ℕ) : altSymbol (2 * k) = 1 := by
  rw [altSymbol_def, pow_mul]
  norm_num

@[simp]
theorem altSymbol_two_mul_add_one (k : ℕ) : altSymbol (2 * k + 1) = -1 := by
  rw [altSymbol_def, pow_add, pow_mul]
  norm_num

/-- Dyadic half-shift `x ↦ x ± 1/2` swapping `(0, 1/2)` and `(1/2, 1)`. -/
noncomputable def dyadicHalfShift (x : ℝ) : ℝ :=
  if x < 1 / 2 then x + 1 / 2 else x - 1 / 2

/-- Unfolding lemma for `dyadicHalfShift`. -/
theorem dyadicHalfShift_def (x : ℝ) :
    dyadicHalfShift x = if x < 1 / 2 then x + 1 / 2 else x - 1 / 2 := by
  rw [dyadicHalfShift]

/-- `dyadicHalfShift` is Borel-measurable on `ℝ`. -/
theorem measurable_dyadicHalfShift : Measurable dyadicHalfShift := by
  unfold dyadicHalfShift
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.add measurable_const) (measurable_id.sub measurable_const)

private lemma ae_unitInterval_not_half :
    ∀ᵐ x ∂unitIntervalVolume, x ∈ Set.Ioo (0 : ℝ) 1 ∧ x ≠ 1 / 2 := by
  have hIoo : ∀ᵐ x ∂unitIntervalVolume, x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [unitIntervalVolume_def]
    exact ae_restrict_mem measurableSet_Ioo
  have hnull : unitIntervalVolume ({(1 / 2 : ℝ)} : Set ℝ) = 0 := by
    rw [unitIntervalVolume_def]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton _)) bot_le
  have hne : ∀ᵐ x ∂unitIntervalVolume, x ≠ 1 / 2 := by
    rw [ae_iff]
    simpa using hnull
  filter_upwards [hIoo, hne] with x hx1 hx2
  exact ⟨hx1, hx2⟩

/-- `dyadicHalfShift` preserves `unitIntervalVolume` (Lebesgue measure restricted to `(0, 1)`). -/
theorem measurePreserving_dyadicHalfShift :
    MeasurePreserving dyadicHalfShift unitIntervalVolume unitIntervalVolume := by
  refine ⟨measurable_dyadicHalfShift, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_dyadicHalfShift hs, unitIntervalVolume_def,
    Measure.restrict_apply (measurable_dyadicHalfShift hs), Measure.restrict_apply hs]
  let A : Set ℝ := Set.Ioo (0 : ℝ) (1 / 2)
  let B : Set ℝ := Set.Ioo (1 / 2 : ℝ) 1
  have hBm : MeasurableSet B := measurableSet_Ioo
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_iff]
    rintro x ⟨hxA, hxB⟩
    linarith [hxA.2, hxB.1]
  have hae_union : (A ∪ B : Set ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 := by
    have hsub : A ∪ B = Set.Ioo (0 : ℝ) 1 \ {(1 / 2 : ℝ)} := by
      ext x
      simp only [A, B, Set.mem_union, Set.mem_Ioo, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h0, h12⟩ | ⟨h12, h1⟩)
        · exact ⟨⟨h0, by linarith⟩, by linarith⟩
        · exact ⟨⟨by linarith, h1⟩, by linarith⟩
      · rintro ⟨⟨h0, h1⟩, hne⟩
        rcases lt_trichotomy x (1 / 2) with hlt | heq | hgt
        · exact Or.inl ⟨h0, hlt⟩
        · exact absurd heq hne
        · exact Or.inr ⟨hgt, h1⟩
    rw [hsub]
    refine sdiff_ae_eq_self.mpr ?_
    exact le_antisymm ((measure_mono inter_subset_right).trans_eq (measure_singleton _)) bot_le
  have hlhs_ae : (dyadicHalfShift ⁻¹' s ∩ (A ∪ B) : Set ℝ) =ᵐ[volume]
      dyadicHalfShift ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1 :=
    hae_union.mono fun _ hx ↦ and_congr_right' hx
  have hrhs_ae : (s ∩ (A ∪ B) : Set ℝ) =ᵐ[volume] s ∩ Set.Ioo (0 : ℝ) 1 :=
    hae_union.mono fun _ hx ↦ and_congr_right' hx
  have hBm' : MeasurableSet (dyadicHalfShift ⁻¹' s ∩ B) :=
    (measurable_dyadicHalfShift hs).inter hBm
  rw [← measure_congr hlhs_ae, ← measure_congr hrhs_ae, Set.inter_union_distrib_left,
    Set.inter_union_distrib_left,
    measure_union (hdisj.mono inf_le_right inf_le_right) hBm',
    measure_union (hdisj.mono inf_le_right inf_le_right) (hs.inter hBm)]
  have hpreA : dyadicHalfShift ⁻¹' s ∩ A = (fun x : ℝ ↦ x + 1 / 2) ⁻¹' (s ∩ B) := by
    ext x
    simp only [A, B, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, dyadicHalfShift_def]
    constructor
    · rintro ⟨hxs, hx0, hx12⟩
      simp only [hx12, ↓reduceIte] at hxs
      exact ⟨hxs, by linarith, by linarith⟩
    · rintro ⟨hxs, hx1, hx2⟩
      have hx12 : x < 1 / 2 := by linarith
      refine ⟨?_, by linarith, hx12⟩
      simp only [hx12, ↓reduceIte]
      exact hxs
  have hpreB : dyadicHalfShift ⁻¹' s ∩ B = (fun x : ℝ ↦ x + (-(1 / 2) : ℝ)) ⁻¹' (s ∩ A) := by
    ext x
    simp only [A, B, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, dyadicHalfShift_def]
    constructor
    · rintro ⟨hxs, hx12, hx1⟩
      have hnot : ¬ (x < 1 / 2) := not_lt.mpr hx12.le
      simp only [hnot, ↓reduceIte] at hxs
      rw [← sub_eq_add_neg]
      exact ⟨hxs, by linarith, by linarith⟩
    · rintro ⟨hxs, hx0, hx12⟩
      have hgt : 1 / 2 < x := by linarith
      have hnot : ¬ (x < 1 / 2) := not_lt.mpr hgt.le
      simp only [hnot, ↓reduceIte]
      rw [← sub_eq_add_neg] at hxs
      exact ⟨hxs, hgt, by linarith⟩
  rw [hpreA, hpreB, measure_preimage_add_right, measure_preimage_add_right, add_comm]

private lemma rademacherFun_succ_dyadicHalfShift {i : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hne : x ≠ 1 / 2) :
    rademacherFun (i + 1) (dyadicHalfShift x) =
      (if i = 0 then -1 else 1) * rademacherFun (i + 1) x := by
  rw [rademacherFun_def, rademacherFun_def, dyadicHalfShift_def]
  rcases i with _ | j
  · simp only [zero_add, pow_one, ↓reduceIte]
    by_cases hlt : x < 1 / 2
    · have h1 : (2 : ℝ) * (x + 1 / 2) = 2 * x + 1 := by ring
      have hfl0 : ⌊(2 : ℝ) * x⌋ = 0 := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨by linarith [hx.1], by linarith⟩
      have hfl1 : ⌊(2 : ℝ) * (x + 1 / 2)⌋ = 1 := by
        rw [h1, Int.floor_add_one, hfl0, zero_add]
      simp only [hlt, ↓reduceIte, hfl1, hfl0]
      norm_num
    · have hgt : 1 / 2 < x := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      have h1 : (2 : ℝ) * (x - 1 / 2) = 2 * x - 1 := by ring
      have hfl1 : ⌊(2 : ℝ) * x⌋ = 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨by linarith, by linarith [hx.2]⟩
      have hfl0 : ⌊(2 : ℝ) * (x - 1 / 2)⌋ = 0 := by
        rw [h1, Int.floor_sub_one, hfl1, sub_self]
      simp only [hlt, ↓reduceIte, hfl0, hfl1]
      norm_num
  · have hj0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
    simp only [hj0, ↓reduceIte, one_mul]
    by_cases hlt : x < 1 / 2
    · simp only [hlt, ↓reduceIte]
      have hshift : (2 : ℝ) ^ (j + 2) * (x + 1 / 2) =
          (2 : ℝ) ^ (j + 2) * x + ((2 * 2 ^ j : ℕ) : ℤ) := by
        push_cast
        rw [pow_succ, pow_succ]
        ring
      rw [hshift, Int.floor_add_intCast, zpow_add₀ (by norm_num)]
      have heven : (-1 : ℝ) ^ ((2 * 2 ^ j : ℕ) : ℤ) = 1 := by
        rw [zpow_natCast, pow_mul]
        norm_num
      rw [heven, mul_one]
    · simp only [hlt, ↓reduceIte]
      have hshift : (2 : ℝ) ^ (j + 2) * (x - 1 / 2) =
          (2 : ℝ) ^ (j + 2) * x - ((2 * 2 ^ j : ℕ) : ℤ) := by
        push_cast
        rw [pow_succ, pow_succ]
        ring
      rw [hshift, Int.floor_sub_intCast, zpow_sub₀ (by norm_num)]
      have heven : (-1 : ℝ) ^ ((2 * 2 ^ j : ℕ) : ℤ) = 1 := by
        rw [zpow_natCast, pow_mul]
        norm_num
      rw [heven, div_one]

/-- Composing `walshFun n` with `dyadicHalfShift` multiplies it almost everywhere on `(0, 1)` by
`(-1)^n` (`\label{sec:examples}`). -/
theorem walshFun_dyadicHalfShift (n : ℕ) :
    (fun x ↦ walshFun n (dyadicHalfShift x)) =ᵐ[unitIntervalVolume]
      fun x ↦ (-1 : ℝ) ^ n * walshFun n x := by
  filter_upwards [ae_unitInterval_not_half] with x ⟨hx, hne⟩
  rw [walshFun_def, walshFun_def]
  have hprod : ∏ i ∈ Finset.range (Nat.log 2 n + 1),
      rademacherFun (i + 1) (dyadicHalfShift x) ^ ((n / 2 ^ i) % 2) =
      (∏ i ∈ Finset.range (Nat.log 2 n + 1),
        (if i = 0 then (-1 : ℝ) else 1) ^ ((n / 2 ^ i) % 2)) *
      (∏ i ∈ Finset.range (Nat.log 2 n + 1),
        rademacherFun (i + 1) x ^ ((n / 2 ^ i) % 2)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [rademacherFun_succ_dyadicHalfShift hx hne, mul_pow]
  rw [hprod]
  congr 1
  rw [Finset.prod_eq_single 0]
  · simp only [↓reduceIte, pow_zero, Nat.div_one]
    rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
    norm_num
  · intro i _ hi0
    simp only [hi0, ↓reduceIte, one_pow]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

/-- Bounded Walsh multiplier on `L^p[0, 1]` (`1 ≤ p ≤ ∞`) with alternating symbol `(-1)^n`,
realized isometrically via composition with `dyadicHalfShift` (`\label{sec:examples}`). -/
noncomputable def altMultiplier (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume :=
  (Lp.compMeasurePreservingₗᵢ ℂ dyadicHalfShift
    measurePreserving_dyadicHalfShift).toContinuousLinearMap

/-- `altMultiplier p` is a Walsh multiplier with symbol `altSymbol` for every `1 ≤ p ≤ ∞`. -/
theorem isWalshMultiplier_altMultiplier (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsWalshMultiplier altSymbol (altMultiplier p) := by
  rw [isWalshMultiplier_iff]
  intro n
  rw [Lp.ext_iff]
  have hcomp : (⇑(altMultiplier p (walshLp p n)) : ℝ → ℂ) =ᵐ[unitIntervalVolume]
      (walshLp p n : ℝ → ℂ) ∘ dyadicHalfShift :=
    Lp.coeFn_compMeasurePreserving (walshLp p n) measurePreserving_dyadicHalfShift
  have hshift_ae : ((walshLp p n : ℝ → ℂ) ∘ dyadicHalfShift) =ᵐ[unitIntervalVolume]
      (walshC n ∘ dyadicHalfShift) :=
    measurePreserving_dyadicHalfShift.quasiMeasurePreserving.ae_eq_comp (coeFn_walshLp p n)
  filter_upwards [hcomp, hshift_ae, walshFun_dyadicHalfShift n,
    Lp.coeFn_smul (altSymbol n) (walshLp p n), coeFn_walshLp p n] with x h1 h2 h3 h4 h5
  rw [h1, h2, Function.comp_apply, walshC_def, h3, h4, Pi.smul_apply, h5, walshC_def,
    altSymbol_def, smul_eq_mul]
  push_cast
  rfl

/-- For every `1 ≤ p ≤ ∞`, the alternating Walsh multiplier `altMultiplier p` is not compact on
`L^p[0, 1]` (`\label{sec:examples}`). -/
theorem not_isCompactOperator_altMultiplier (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ IsCompactOperator (altMultiplier p) := by
  intro hcomp
  let f : ℕ → Lp ℂ p unitIntervalVolume := fun k ↦ walshLp p (2 * k)
  have hf_norm : ∀ k : ℕ, ‖f k‖ ≤ 1 := fun k ↦ (norm_walshLp p (2 * k)).le
  have hTf : ∀ k : ℕ, altMultiplier p (f k) = walshLp p (2 * k) := fun k ↦ by
    dsimp only [f]
    rw [(isWalshMultiplier_altMultiplier p).apply_walshLp (2 * k), altSymbol_mul_two, one_smul]
  have hsep : ∀ {j k : ℕ}, j < k → (1 : ℝ) ≤ ‖altMultiplier p (f k) - altMultiplier p (f j)‖ := by
    intro j k hjk
    have hne : 2 * k ≠ 2 * j := by omega
    rw [hTf k, hTf j]
    by_cases htop : p = ∞
    · subst htop
      rw [norm_walshLp_sub_walshLp_top hne]
      norm_num
    · have hp1 : (1 : ℝ) ≤ p.toReal := by
        have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono htop Fact.out
        simpa using h1
      have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal htop
      rw [← hp_eq, norm_walshLp_sub_walshLp hp1 hne]
      have hexp : (0 : ℝ) ≤ 1 - 1 / p.toReal := by
        have hdiv : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
        linarith
      exact Real.one_le_rpow one_le_two hexp
  obtain ⟨j, k, hjk, hlt⟩ := hcomp.exists_dist_lt_of_norm_le hf_norm one_pos
  rw [dist_eq_norm'] at hlt
  exact (hsep hjk).not_gt hlt

/-- Exact spectrum of the alternating Walsh multiplier on `L^2[0, 1]`:
`spectrum ℂ (altMultiplier 2) = {1, -1}` (`\label{sec:examples}`). -/
theorem spectrum_altMultiplier_two :
    spectrum ℂ (altMultiplier 2) = {1, -1} := by
  rw [(isWalshMultiplier_altMultiplier 2).spectrum_two_eq_closure]
  have hrange : Set.range altSymbol = {1, -1} := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact Or.inl (altSymbol_mul_two k)
      · exact Or.inr (altSymbol_two_mul_add_one k)
    · rintro (rfl | rfl)
      · exact ⟨0, altSymbol_mul_two 0⟩
      · exact ⟨1, altSymbol_two_mul_add_one 0⟩
  rw [hrange]
  exact ((Set.finite_singleton (-1 : ℂ)).insert 1).isClosed.closure_eq

/-- Bounded alternating Walsh multiplier `L^p[0, 1] →L[ℂ] L^2[0, 1]` for `2 ≤ p ≤ ∞`
(`\label{sec:examples}`). -/
noncomputable def altMultiplierLpToL2 (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) :
    Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ 2 unitIntervalVolume :=
  (altMultiplier 2).comp (lpInclusionCLM p 2 hp2)

/-- `altMultiplierLpToL2 p hp2` is a Walsh multiplier with symbol `altSymbol`. -/
theorem isWalshMultiplier_altMultiplierLpToL2 (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) :
    IsWalshMultiplier altSymbol (altMultiplierLpToL2 p hp2) := by
  rw [isWalshMultiplier_iff]
  intro n
  simp only [altMultiplierLpToL2, ContinuousLinearMap.comp_apply, lpInclusionCLM_walshLp]
  exact (isWalshMultiplier_altMultiplier 2).apply_walshLp n

/-- For every `2 ≤ p ≤ ∞`, `altMultiplierLpToL2 p hp2` is not a compact operator from `L^p[0, 1]`
to `L^2[0, 1]` (`\label{sec:examples}`). -/
theorem not_isCompactOperator_altMultiplierLpToL2 (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) :
    ¬ IsCompactOperator (altMultiplierLpToL2 p hp2) := by
  intro hcomp
  let f : ℕ → Lp ℂ p unitIntervalVolume := fun k ↦ walshLp p (2 * k)
  have hf_norm : ∀ k : ℕ, ‖f k‖ ≤ 1 := fun k ↦ (norm_walshLp p (2 * k)).le
  have hTf : ∀ k : ℕ, altMultiplierLpToL2 p hp2 (f k) = walshLp 2 (2 * k) := fun k ↦ by
    dsimp only [f]
    rw [(isWalshMultiplier_altMultiplierLpToL2 p hp2).apply_walshLp (2 * k),
      altSymbol_mul_two, one_smul]
  have hsep : ∀ {j k : ℕ}, j < k →
      (1 : ℝ) ≤ ‖altMultiplierLpToL2 p hp2 (f k) - altMultiplierLpToL2 p hp2 (f j)‖ := by
    intro j k hjk
    have hne : 2 * k ≠ 2 * j := by omega
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [hTf k, hTf j, ← h2, norm_walshLp_sub_walshLp one_le_two hne]
    exact Real.one_le_rpow one_le_two (by norm_num)
  obtain ⟨j, k, hjk, hlt⟩ := hcomp.exists_dist_lt_of_norm_le hf_norm one_pos
  rw [dist_eq_norm'] at hlt
  exact (hsep hjk).not_gt hlt

end AlternatingExample

end Papers.arxiv_2602_22844

end
