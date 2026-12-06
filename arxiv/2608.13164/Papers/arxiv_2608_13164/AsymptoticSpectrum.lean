module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Szücs, Tamás Fülöp, "Exact
   analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat
   conduction with heat-transfer boundary condition", arXiv:2608.13164 (v1),
   https://arxiv.org/abs/2608.13164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_2608_13164.Eigenproblem
public import Papers.arxiv_2608_13164.RealSpectrum
import PaperLib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Asymptotic Complex Spectrum and Spectral Strip Behavior of the MCV Problem

This module formalizes the entire spectral extension, `ε = 0` divergence, real-root finiteness,
and Appendix A.3 Rouché asymptotic complex root distribution of Mátyás Szücs and Tamás Fülöp,
*Exact analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat
conduction with heat-transfer boundary condition* (`arXiv:2608.13164v1`, Section III and
Appendices A.2--A.3), re-exporting `Papers.arxiv_2608_13164.RealSpectrum`, verified under
standard Lean axioms:

* Entire extension `omegaEntire` via `Complex.sinc`, fixed-parameter real-root finiteness
  (`finite_realRoots`), and the `ε = 0` (`\hat{τ} Bi^2 = 1`) horizontal-strip finiteness and
  divergence `|\mathrm{Im}\, z_n| → ∞`.
* Exact real/imaginary asymptotic splitting (`omegaTranscendental_re_im_split`), uniform strip
  convergence (`tendsto_omegaTranscendental_strip_asym`), the leading-order asymptotic operator
  `omegaAsymFn`, and its explicit simple roots `asymptoticRoot`.
* Rouché existence, uniqueness, simplicity (`analyticOrderNatAt = 1`, `deriv ≠ 0`,
  `leftNormDenom ≠ 0`), conjugate pairing, and `O(1/k)` convergence of the complex eigenvalue roots
  around `asymptoticRoot`.

## Main declarations

* `Papers.arxiv_2608_13164.omegaEntire`, `finite_realRoots`, `finite_omegaEntire_zero_strip`,
  `tendsto_abs_im_of_injective_omegaTranscendental_zero`
* `Papers.arxiv_2608_13164.omegaTranscendental_re_im_split`,
  `tendsto_omegaTranscendental_strip_asym`, `omegaAsymFn`, `asymptoticRoot`
* `Papers.arxiv_2608_13164.asymptotic_spectrum_rouche`, `asymptoticRoot_conj_pair`,
  `tendsto_asymptoticRoot_sub`

## Source correspondence

* `mcv-dual.tex`, Section III (`sec:eigenvalues`), eqs. `ftp:omega`–`eq:tr-eq-ome-param` and
  items 1–3 (lines 1640–1718)
* `mcv-dual.tex`, Appendix A.2 (`Real eigenvalues`, lines 1833–1846; cf. `RealSpectrum`)
* `mcv-dual.tex`, Appendix A.3 (`Asymptotic behavior of the eigenvalues`), eqs.
  `eq:tr-eq-asym`–`eq:eig-asym` (lines 1848–1930)

## Formalization Notes

None in the spectral finiteness and asymptotic properties formalized in this module.
-/

public section

namespace Papers.arxiv_2608_13164

open Filter Metric Set
open scoped Topology

/-! ### Entire extension `omegaEntire` and `ε = 0` strip divergence -/

private theorem complex_sinc_star (z : ℂ) :
    PaperLib.Complex.sinc (star z) = star (PaperLib.Complex.sinc z) := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hsz : star z ≠ 0 := star_ne_zero.mpr hz
    rw [PaperLib.Complex.sinc_of_ne_zero hsz, PaperLib.Complex.sinc_of_ne_zero hz,
      RCLike.star_def, Complex.sin_conj, map_div₀]

/-- Entire extension of `omegaTranscendental Bi ε` across `ω = 0` via `Complex.sinc`. -/
@[nolint defsWithUnderscore]
noncomputable def omegaEntire (Bi ε : ℝ) (ω : ℂ) : ℂ :=
  (1 - (ε : ℂ) * Complex.cos ω) - (Bi : ℂ) * (1 + (ε : ℂ)) * PaperLib.Complex.sinc ω

/-- Unapplied function definition of `omegaEntire`. -/
theorem omegaEntire_def (Bi ε : ℝ) :
    omegaEntire Bi ε = fun ω ↦
      (1 - (ε : ℂ) * Complex.cos ω) - (Bi : ℂ) * (1 + (ε : ℂ)) * PaperLib.Complex.sinc ω := by
  rfl

/-- Evaluation formula for `omegaEntire`. -/
@[simp]
theorem omegaEntire_apply (Bi ε : ℝ) (ω : ℂ) :
    omegaEntire Bi ε ω =
      (1 - (ε : ℂ) * Complex.cos ω) - (Bi : ℂ) * (1 + (ε : ℂ)) * PaperLib.Complex.sinc ω := by
  rfl

/-- `omegaEntire Bi ε` agrees with `omegaTranscendental Bi ε` at every nonzero `ω`. -/
theorem omegaEntire_of_ne_zero (Bi ε : ℝ) {ω : ℂ} (hω : ω ≠ 0) :
    omegaEntire Bi ε ω = omegaTranscendental Bi ε ω := by
  rw [omegaEntire_apply, omegaTranscendental_apply, PaperLib.Complex.sinc_of_ne_zero hω]

/-- Real-axis restriction of `omegaEntire Bi ε` equals `realRootFn Bi ε`. -/
theorem omegaEntire_ofReal (Bi ε ω : ℝ) :
    omegaEntire Bi ε (ω : ℂ) = ((realRootFn Bi ε ω : ℝ) : ℂ) := by
  rw [omegaEntire_apply, realRootFn_apply, PaperLib.Complex.sinc_ofReal]
  push_cast
  simp

/-- Complex conjugation equivariance of `omegaEntire`. -/
theorem omegaEntire_star (Bi ε : ℝ) (ω : ℂ) :
    omegaEntire Bi ε (star ω) = star (omegaEntire Bi ε ω) := by
  rw [omegaEntire_apply, omegaEntire_apply, complex_sinc_star]
  simp [RCLike.star_def, Complex.cos_conj]

/-- Evenness `omegaEntire Bi ε (-ω) = omegaEntire Bi ε ω`. -/
theorem omegaEntire_neg (Bi ε : ℝ) (ω : ℂ) : omegaEntire Bi ε (-ω) = omegaEntire Bi ε ω := by
  simp [omegaEntire_apply, Complex.cos_neg, PaperLib.Complex.sinc_neg]

/-- `omegaEntire Bi ε` is complex analytic at every point of `ℂ`. -/
theorem analyticAt_omegaEntire (Bi ε : ℝ) (ω : ℂ) : AnalyticAt ℂ (omegaEntire Bi ε) ω := by
  rw [omegaEntire_def]
  exact (analyticAt_const.sub (analyticAt_const.mul Complex.analyticAt_cos)).sub
    (analyticAt_const.mul (PaperLib.Complex.analyticAt_sinc ω))

/-- `omegaEntire Bi ε` is entire (`AnalyticOnNhd ℂ` on `univ`). -/
theorem analyticOnNhd_omegaEntire (Bi ε : ℝ) : AnalyticOnNhd ℂ (omegaEntire Bi ε) univ :=
  fun ω _ ↦ analyticAt_omegaEntire Bi ε ω

/-- Away from `0`, `deriv (omegaEntire Bi ε) ω` agrees with `deriv (omegaTranscendental Bi ε) ω`. -/
theorem deriv_omegaEntire_of_ne_zero (Bi ε : ℝ) {ω : ℂ} (hω : ω ≠ 0) :
    deriv (omegaEntire Bi ε) ω = deriv (omegaTranscendental Bi ε) ω :=
  Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hω) fun _ hz ↦ omegaEntire_of_ne_zero Bi ε hz

/-- For any fixed `(Bi, ε)` with `Bi > 0` and `|ε| < 1`, `realRootFn Bi ε` has only finitely many
real roots. -/
theorem finite_realRoots {Bi ε : ℝ} (hBi : 0 < Bi) (hε : |ε| < 1) :
    {ω : ℝ | realRootFn Bi ε ω = 0}.Finite := by
  let R : ℝ := Bi * (1 + ε) / (1 - |ε|) + 1
  have h1ε : 0 < 1 - |ε| := sub_pos.mpr hε
  have h1pe : 0 < 1 + ε := by linarith [(abs_lt.mp hε).1]
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have ha_mem : ((R : ℝ) : ℂ) ∈ closedBall (0 : ℂ) R := by
    simp [mem_closedBall, dist_zero_right, Complex.norm_real, abs_of_pos hR_pos]
  have ha_ne : omegaEntire Bi ε (R : ℂ) ≠ 0 := by
    rw [omegaEntire_ofReal]
    intro h0
    have h0' : realRootFn Bi ε R = 0 := Complex.ofReal_eq_zero.mp h0
    have hle := realRoot_abs_le hBi hε h0'
    rw [abs_of_pos hR_pos] at hle
    dsimp [R] at hle
    linarith
  obtain ⟨S, hS, -⟩ :=
    ((analyticOnNhd_omegaEntire Bi ε).mono (subset_univ
      (closedBall (0 : ℂ) R))).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha_mem ha_ne
  have hsub : {ω : ℝ | realRootFn Bi ε ω = 0} ⊆ Complex.ofReal ⁻¹' (S : Set ℂ) := by
    intro ω hω
    change (ω : ℂ) ∈ S
    rw [hS, mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, omegaEntire_ofReal, hω,
      Complex.ofReal_zero]
    exact ⟨(realRoot_abs_le hBi hε hω).trans_lt (by dsimp [R]; linarith), rfl⟩
  exact (S.finite_toSet.preimage Complex.ofReal_injective.injOn).subset hsub

/-- Characterization `epsParam τHat Bi = 0 ↔ τHat * Bi ^ 2 = 1` for `\hat{τ} ≥ 0`. -/
theorem epsParam_eq_zero_iff {τHat Bi : ℝ} (hτ : 0 ≤ τHat) :
    epsParam τHat Bi = 0 ↔ τHat * Bi ^ 2 = 1 := by
  have hden : 1 + τHat * Bi ^ 2 ≠ 0 := by nlinarith [sq_nonneg Bi]
  rw [epsParam_apply, div_eq_zero_iff, or_iff_left hden, sub_eq_zero, eq_comm]

/-- Horizontal-strip norm bound at `ε = 0` (`\hat{τ} Bi^2 = 1`): any root of `omegaEntire Bi 0`
in `{z | |z.im| ≤ M}` satisfies `‖z‖ ≤ Bi * cosh M`. -/
theorem norm_le_of_omegaEntire_zero_eq_zero {Bi M : ℝ} (hBi : 0 < Bi) (hM : 0 ≤ M) {z : ℂ}
    (hz : omegaEntire Bi 0 z = 0) (him : |z.im| ≤ M) : ‖z‖ ≤ Bi * Real.cosh M := by
  by_cases hz0 : z = 0
  · subst hz0; simp only [norm_zero]; positivity
  · have hsin : z = (Bi : ℂ) * Complex.sin z := by
      have hz' := hz
      rw [omegaEntire_apply, Complex.ofReal_zero, zero_mul, sub_zero, add_zero, mul_one,
        PaperLib.Complex.sinc_of_ne_zero hz0] at hz'
      have h1 : (Bi : ℂ) * (Complex.sin z / z) = 1 := by linear_combination -hz'
      calc z = 1 * z := (one_mul z).symm
        _ = (Bi : ℂ) * (Complex.sin z / z) * z := by rw [h1]
        _ = (Bi : ℂ) * Complex.sin z := by field_simp
    calc ‖z‖ = ‖(Bi : ℂ) * Complex.sin z‖ := congrArg norm hsin
      _ = Bi * ‖Complex.sin z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBi]
      _ ≤ Bi * Real.cosh z.im :=
          mul_le_mul_of_nonneg_left (PaperLib.Complex.norm_sin_le_cosh_im z) hBi.le
      _ ≤ Bi * Real.cosh M := mul_le_mul_of_nonneg_left
          (Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg hM])) hBi.le

/-- At `ε = 0` (`\hat{τ} Bi^2 = 1`), every horizontal strip `{z | |z.im| ≤ M}` contains only
finitely many zeros of `omegaEntire Bi 0`. -/
theorem finite_omegaEntire_zero_strip {Bi : ℝ} (hBi : 0 < Bi) (M : ℝ) :
    {z : ℂ | |z.im| ≤ M ∧ omegaEntire Bi 0 z = 0}.Finite := by
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  let R : ℝ := max (Bi * Real.cosh M' + 1) 4
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hpi_mem : (Real.pi : ℂ) ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    exact (Real.pi_lt_four.le).trans (le_max_right _ _)
  have hpi_ne : omegaEntire Bi 0 (Real.pi : ℂ) ≠ 0 := by
    rw [omegaEntire_ofReal, realRootFn_apply, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi,
      zero_div, mul_zero, zero_mul, sub_zero, sub_zero, Complex.ofReal_one]
    exact one_ne_zero
  obtain ⟨S, hS, -⟩ :=
    ((analyticOnNhd_omegaEntire Bi 0).mono (subset_univ
      (closedBall (0 : ℂ) R))).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hpi_mem hpi_ne
  refine S.finite_toSet.subset fun z ⟨him, hz⟩ ↦ ?_
  rw [Finset.mem_coe, hS, mem_ball, dist_zero_right]
  have him' : |z.im| ≤ M' := him.trans (le_max_left M 0)
  have hnorm : ‖z‖ < R := (norm_le_of_omegaEntire_zero_eq_zero hBi hM' hz him').trans_lt
    (lt_of_lt_of_le (lt_add_one _) (le_max_left (Bi * Real.cosh M' + 1) 4))
  exact ⟨hnorm, hz⟩

/-- At `ε = 0` (`\hat{τ} Bi^2 = 1`), any injective sequence of zeros `z_n` of
`omegaTranscendental Bi 0` must diverge in the imaginary direction: `|Im z_n| → ∞`
(`mcv-dual.tex`, Figure `fig:ImRe-plot`, `ε = 0` panel). -/
theorem tendsto_abs_im_of_injective_omegaTranscendental_zero {Bi : ℝ} (hBi : 0 < Bi)
    {z : ℕ → ℂ} (hz_inj : Function.Injective z)
    (hz_root : ∀ n, z n ≠ 0 ∧ omegaTranscendental Bi 0 (z n) = 0) :
    Tendsto (fun n ↦ |(z n).im|) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  let S := {w : ℂ | |w.im| ≤ M ∧ omegaEntire Bi 0 w = 0}
  have hfin : (z ⁻¹' S).Finite :=
    (finite_omegaEntire_zero_strip hBi M).preimage hz_inj.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : n ∈ z ⁻¹' S := ⟨hlt.le, by
    rw [omegaEntire_of_ne_zero Bi 0 (hz_root n).1]
    exact (hz_root n).2⟩
  have hle : n ≤ N := hN hmem
  omega

/-! ### Appendix A.3: Asymptotic decomposition, leading operator, and Rouché simple pairs -/

/-- Exact real/imaginary asymptotic splitting of `(ω / α) * omegaTranscendental Bi ε ω` for
`ω = α + i β` with `α ≠ 0` (`mcv-dual.tex`, eq. `eq:tr-eq-asym`, lines 1852–1856). -/
theorem omegaTranscendental_re_im_split (Bi ε : ℝ) {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    let z : ℂ := (α : ℂ) + (β : ℂ) * Complex.I
    (z / (α : ℂ) * omegaTranscendental Bi ε z).re =
      1 - (ε * Real.cos α + Bi * (1 + ε) / α * Real.sin α) * Real.cosh β -
        β / α * ε * Real.sin α * Real.sinh β ∧
    (z / (α : ℂ) * omegaTranscendental Bi ε z).im =
      β / α + (ε * Real.sin α - Bi * (1 + ε) / α * Real.cos α) * Real.sinh β -
        β / α * ε * Real.cos α * Real.cosh β := by
  intro z
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hz : z ≠ 0 := fun h0 ↦ hα (by simpa [z] using congrArg Complex.re h0)
  have hz' : (α : ℂ) + (β : ℂ) * Complex.I ≠ 0 := hz
  have hre_z : z.re = α := by simp [z]
  have him_z : z.im = β := by simp [z]
  have hid : z / (α : ℂ) * omegaTranscendental Bi ε z =
      (1 + ((β / α : ℝ) : ℂ) * Complex.I) * (1 - (ε : ℂ) * Complex.cos z) -
        ((Bi * (1 + ε) / α : ℝ) : ℂ) * Complex.sin z := by
    rw [omegaTranscendental_apply]
    dsimp [z]
    push_cast
    field_simp [hαc, hz']
  have hcos : Complex.cos z =
      ((Real.cos α * Real.cosh β : ℝ) : ℂ) - ((Real.sin α * Real.sinh β : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cos_eq, hre_z, him_z]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
  have hsin : Complex.sin z =
      ((Real.sin α * Real.cosh β : ℝ) : ℂ) + ((Real.cos α * Real.sinh β : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sin_eq, hre_z, him_z]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
  rw [hid, hcos, hsin]
  constructor
  · simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
      Complex.sub_im, Complex.mul_im]
    ring
  · simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re,
      Complex.sub_re, Complex.mul_re]
    ring

/-- Explicit uniform `O(1 / |α|)` remainder bound on horizontal strips `|β| ≤ B` for the
asymptotic decomposition `eq:tr-eq-asym` (`mcv-dual.tex`, lines 1858–1870). -/
theorem norm_omegaTranscendental_strip_asym_sub_le (Bi ε : ℝ) {B : ℝ} (hB : 0 ≤ B)
    {α : ℝ} (hα : α ≠ 0) {β : ℝ} (hβ : |β| ≤ B) :
    ‖(((α : ℂ) + (β : ℂ) * Complex.I) / (α : ℂ)) *
        omegaTranscendental Bi ε ((α : ℂ) + (β : ℂ) * Complex.I) -
      (((1 - ε * Real.cos α * Real.cosh β : ℝ) : ℂ) +
        Complex.I * ((ε * Real.sin α * Real.sinh β : ℝ) : ℂ))‖ ≤
      (B * (1 + |ε| * Real.cosh B) + |Bi * (1 + ε)| * Real.cosh B) / |α| := by
  let z : ℂ := (α : ℂ) + (β : ℂ) * Complex.I
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hz : z ≠ 0 := fun h0 ↦ hα (by simpa [z] using congrArg Complex.re h0)
  have hz' : (α : ℂ) + (β : ℂ) * Complex.I ≠ 0 := hz
  have hre_z : z.re = α := by simp [z]
  have him_z : z.im = β := by simp [z]
  have hlead : (((1 - ε * Real.cos α * Real.cosh β : ℝ) : ℂ) +
      Complex.I * ((ε * Real.sin α * Real.sinh β : ℝ) : ℂ)) = 1 - (ε : ℂ) * Complex.cos z := by
    rw [Complex.cos_eq, hre_z, him_z]
    push_cast
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
    ring
  have hdiff : z / (α : ℂ) * omegaTranscendental Bi ε z - (1 - (ε : ℂ) * Complex.cos z) =
      ((β / α : ℝ) : ℂ) * Complex.I * (1 - (ε : ℂ) * Complex.cos z) -
        ((Bi * (1 + ε) / α : ℝ) : ℂ) * Complex.sin z := by
    rw [omegaTranscendental_apply]
    dsimp [z]
    push_cast
    field_simp [hαc, hz']
    ring
  have hcosh_le : Real.cosh β ≤ Real.cosh B :=
    Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg hB])
  have hcos_bd : ‖1 - (ε : ℂ) * Complex.cos z‖ ≤ 1 + |ε| * Real.cosh B := by
    calc ‖1 - (ε : ℂ) * Complex.cos z‖ ≤ ‖(1 : ℂ)‖ + ‖(ε : ℂ) * Complex.cos z‖ := norm_sub_le _ _
      _ = 1 + |ε| * ‖Complex.cos z‖ := by
          simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 + |ε| * Real.cosh z.im := by gcongr; exact PaperLib.Complex.norm_cos_le_cosh_im z
      _ ≤ 1 + |ε| * Real.cosh B := by rw [him_z]; gcongr
  have hsin_bd : ‖Complex.sin z‖ ≤ Real.cosh B :=
    (PaperLib.Complex.norm_sin_le_cosh_im z).trans (by rw [him_z]; exact hcosh_le)
  rw [show ((α : ℂ) + (β : ℂ) * Complex.I) = z from rfl, hlead, hdiff]
  calc ‖((β / α : ℝ) : ℂ) * Complex.I * (1 - (ε : ℂ) * Complex.cos z) -
        ((Bi * (1 + ε) / α : ℝ) : ℂ) * Complex.sin z‖
      ≤ ‖((β / α : ℝ) : ℂ) * Complex.I * (1 - (ε : ℂ) * Complex.cos z)‖ +
          ‖((Bi * (1 + ε) / α : ℝ) : ℂ) * Complex.sin z‖ := norm_sub_le _ _
    _ = (|β| / |α|) * ‖1 - (ε : ℂ) * Complex.cos z‖ +
          (|Bi * (1 + ε)| / |α|) * ‖Complex.sin z‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div]
    _ ≤ (B / |α|) * (1 + |ε| * Real.cosh B) + (|Bi * (1 + ε)| / |α|) * Real.cosh B := by
        gcongr
    _ = (B * (1 + |ε| * Real.cosh B) + |Bi * (1 + ε)| * Real.cosh B) / |α| := by ring

/-- Uniform strip convergence (`|α| → ∞`, `|β| ≤ B`) to the leading-order asymptotic equations
`eq:tr-eq-asym-re`–`eq:tr-eq-asym-im` (`mcv-dual.tex`, lines 1858–1870). -/
theorem tendsto_omegaTranscendental_strip_asym (Bi ε : ℝ) {B : ℝ} (hB : 0 < B) :
    ∀ δ > 0, ∃ A > 0, ∀ (α β : ℝ), A ≤ |α| → |β| ≤ B →
      ‖(((α : ℂ) + (β : ℂ) * Complex.I) / (α : ℂ)) *
          omegaTranscendental Bi ε ((α : ℂ) + (β : ℂ) * Complex.I) -
        (((1 - ε * Real.cos α * Real.cosh β : ℝ) : ℂ) +
          Complex.I * ((ε * Real.sin α * Real.sinh β : ℝ) : ℂ))‖ < δ := by
  intro δ hδ
  let C : ℝ := B * (1 + |ε| * Real.cosh B) + |Bi * (1 + ε)| * Real.cosh B
  have hC : 0 ≤ C := by positivity
  refine ⟨(C + 1) / δ, div_pos (by linarith) hδ, fun α β hα hβ ↦ ?_⟩
  have hA_pos : 0 < (C + 1) / δ := div_pos (by linarith) hδ
  have hα_pos : 0 < |α| := lt_of_lt_of_le hA_pos hα
  have hbd := norm_omegaTranscendental_strip_asym_sub_le Bi ε hB.le (abs_pos.mp hα_pos) hβ
  have hdiv : C / |α| < δ := by
    calc C / |α| ≤ C / ((C + 1) / δ) := div_le_div_of_nonneg_left hC hA_pos hα
      _ < (C + 1) / ((C + 1) / δ) := div_lt_div_of_pos_right (lt_add_one C) hA_pos
      _ = δ := by field_simp
  exact hbd.trans_lt hdiv

/-- Leading-order asymptotic root function `1 - ε \cos ω` (`mcv-dual.tex`, lines 1860–1870). -/
@[nolint defsWithUnderscore]
noncomputable def omegaAsymFn (ε : ℝ) (ω : ℂ) : ℂ :=
  1 - (ε : ℂ) * Complex.cos ω

/-- Unapplied function definition of `omegaAsymFn`. -/
theorem omegaAsymFn_def (ε : ℝ) : omegaAsymFn ε = fun ω ↦ 1 - (ε : ℂ) * Complex.cos ω := by
  rfl

/-- Evaluation formula for `omegaAsymFn`. -/
@[simp]
theorem omegaAsymFn_apply (ε : ℝ) (ω : ℂ) : omegaAsymFn ε ω = 1 - (ε : ℂ) * Complex.cos ω := by
  rfl

/-- Splitting `omegaEntire` into leading-order `omegaAsymFn` minus the `O(1/|ω|)` sinc term. -/
theorem omegaEntire_eq_omegaAsymFn_sub (Bi ε : ℝ) (ω : ℂ) :
    omegaEntire Bi ε ω =
      omegaAsymFn ε ω - (Bi : ℂ) * (1 + (ε : ℂ)) * PaperLib.Complex.sinc ω := by
  rfl

/-- Complex conjugation equivariance of `omegaAsymFn`. -/
theorem omegaAsymFn_star (ε : ℝ) (ω : ℂ) : omegaAsymFn ε (star ω) = star (omegaAsymFn ε ω) := by
  simp [omegaAsymFn_apply, RCLike.star_def, Complex.cos_conj]

/-- `omegaAsymFn ε` is analytic everywhere on `ℂ`. -/
theorem analyticAt_omegaAsymFn (ε : ℝ) (ω : ℂ) : AnalyticAt ℂ (omegaAsymFn ε) ω := by
  rw [omegaAsymFn_def]
  exact analyticAt_const.sub (analyticAt_const.mul Complex.analyticAt_cos)

/-- Complex derivative of `omegaAsymFn ε`. -/
theorem hasDerivAt_omegaAsymFn (ε : ℝ) (ω : ℂ) :
    HasDerivAt (omegaAsymFn ε) ((ε : ℂ) * Complex.sin ω) ω := by
  rw [omegaAsymFn_def]
  exact (((Complex.hasDerivAt_cos ω).const_mul (ε : ℂ)).const_sub 1).congr_deriv (by ring)

/-- Formula for `deriv (omegaAsymFn ε) ω`. -/
theorem deriv_omegaAsymFn (ε : ℝ) (ω : ℂ) :
    deriv (omegaAsymFn ε) ω = (ε : ℂ) * Complex.sin ω :=
  (hasDerivAt_omegaAsymFn ε ω).deriv

/-- Asymptotic eigenvalue root `ω_k^∞` (`mcv-dual.tex`, eq. `eq:eig-asym`, lines 1872–1879). -/
@[nolint defsWithUnderscore]
noncomputable def asymptoticRoot (ε : ℝ) (k : ℤ) (s : ℝ) : ℂ :=
  ((if 0 < ε then 2 * (k : ℝ) * Real.pi else Real.pi + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) +
    ((s * Real.arcosh (1 / |ε|) : ℝ) : ℂ) * Complex.I

/-- Evaluation formula for `asymptoticRoot`. -/
@[simp]
theorem asymptoticRoot_apply (ε : ℝ) (k : ℤ) (s : ℝ) :
    asymptoticRoot ε k s =
      ((if 0 < ε then 2 * (k : ℝ) * Real.pi else Real.pi + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) +
        ((s * Real.arcosh (1 / |ε|) : ℝ) : ℂ) * Complex.I := by
  rfl

/-- Real part of `asymptoticRoot`. -/
theorem asymptoticRoot_re (ε : ℝ) (k : ℤ) (s : ℝ) :
    (asymptoticRoot ε k s).re =
      if 0 < ε then 2 * (k : ℝ) * Real.pi else Real.pi + 2 * (k : ℝ) * Real.pi := by
  simp [asymptoticRoot_apply]

/-- Imaginary part of `asymptoticRoot`. -/
theorem asymptoticRoot_im (ε : ℝ) (k : ℤ) (s : ℝ) :
    (asymptoticRoot ε k s).im = s * Real.arcosh (1 / |ε|) := by
  simp [asymptoticRoot_apply]

/-- Conjugate relation `star (asymptoticRoot ε k 1) = asymptoticRoot ε k (-1)`. -/
theorem star_asymptoticRoot (ε : ℝ) (k : ℤ) :
    star (asymptoticRoot ε k 1) = asymptoticRoot ε k (-1) := by
  apply Complex.ext <;> simp

private theorem asymptoticRoot_trig (ε : ℝ) (hε0 : ε ≠ 0) (k : ℤ) :
    Real.sin (asymptoticRoot ε k 1).re = 0 ∧
      ε * Real.cos (asymptoticRoot ε k 1).re = |ε| := by
  rw [asymptoticRoot_re]
  split_ifs with hpos
  · have hsin := Real.sin_int_mul_pi (2 * k)
    have hcos := Real.cos_int_mul_pi (2 * k)
    push_cast at hsin hcos
    have hcos1 : Real.cos (2 * (k : ℝ) * Real.pi) = 1 := by
      rw [hcos, zpow_mul]
      norm_num
    have hsin0 : Real.sin (2 * (k : ℝ) * Real.pi) = 0 := by
      simpa [mul_assoc] using hsin
    rw [hsin0, hcos1, mul_one, abs_of_pos hpos]
    exact ⟨rfl, rfl⟩
  · have hneg : ε < 0 := lt_of_le_of_ne (not_lt.mp hpos) hε0
    have hsin := Real.sin_int_mul_pi (2 * k + 1)
    have hcos := Real.cos_int_mul_pi (2 * k + 1)
    push_cast at hsin hcos
    have h' : ((2 : ℝ) * (k : ℝ) + 1) * Real.pi = Real.pi + 2 * (k : ℝ) * Real.pi := by ring
    have hcos1 : Real.cos (Real.pi + 2 * (k : ℝ) * Real.pi) = -1 := by
      rw [h'] at hcos
      rw [hcos, zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    have hsin0 : Real.sin (Real.pi + 2 * (k : ℝ) * Real.pi) = 0 := by
      rw [h'] at hsin
      exact hsin
    rw [hsin0, hcos1, abs_of_neg hneg]
    exact ⟨rfl, by ring⟩

/-- `asymptoticRoot ε k s` is an exact root of `omegaAsymFn ε` for `0 < |ε| < 1` and
`s ∈ {-1, 1}`. -/
theorem omegaAsymFn_asymptoticRoot {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| < 1) (k : ℤ)
    {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) : omegaAsymFn ε (asymptoticRoot ε k s) = 0 := by
  have htrig := asymptoticRoot_trig ε hε0 k
  have hre : (asymptoticRoot ε k s).re = (asymptoticRoot ε k 1).re := by simp
  have him : (asymptoticRoot ε k s).im = s * Real.arcosh (1 / |ε|) := asymptoticRoot_im ε k s
  have hmem : |ε| ∈ Ioo (0 : ℝ) 1 := ⟨abs_pos.mpr hε0, hε1⟩
  have hcosh : Real.cosh (s * Real.arcosh (1 / |ε|)) = 1 / |ε| := by
    rcases hs with rfl | rfl
    · rw [neg_one_mul, Real.cosh_neg, one_div]; exact Real.cosh_arcosh_inv hmem
    · rw [one_mul, one_div]; exact Real.cosh_arcosh_inv hmem
  rw [omegaAsymFn_apply, Complex.cos_eq, hre, him, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, hcosh, htrig.1]
  have hcosε : ε * Real.cos (asymptoticRoot ε k 1).re = |ε| := htrig.2
  have hεabs : (|ε| : ℝ) ≠ 0 := abs_ne_zero.mpr hε0
  simp only [Complex.ofReal_zero, zero_mul, sub_zero]
  have hid : (ε : ℂ) * ((Real.cos (asymptoticRoot ε k 1).re : ℂ) * ((1 / |ε| : ℝ) : ℂ)) = 1 := by
    have : ε * (Real.cos (asymptoticRoot ε k 1).re * (1 / |ε|)) = 1 := by
      rw [← mul_assoc, hcosε]; field_simp
    exact_mod_cast this
  rw [hid, sub_self]

/-- Exact derivative of `omegaAsymFn ε` at `asymptoticRoot ε k s`. -/
theorem deriv_omegaAsymFn_asymptoticRoot {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| < 1) (k : ℤ)
    {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) :
    deriv (omegaAsymFn ε) (asymptoticRoot ε k s) =
      ((s * Real.sqrt (1 - ε ^ 2) : ℝ) : ℂ) * Complex.I := by
  have htrig := asymptoticRoot_trig ε hε0 k
  have hre : (asymptoticRoot ε k s).re = (asymptoticRoot ε k 1).re := by simp
  have him : (asymptoticRoot ε k s).im = s * Real.arcosh (1 / |ε|) := asymptoticRoot_im ε k s
  have hmem : |ε| ∈ Ioo (0 : ℝ) 1 := ⟨abs_pos.mpr hε0, hε1⟩
  have hsinh : Real.sinh (s * Real.arcosh (1 / |ε|)) = s * (Real.sqrt (1 - ε ^ 2) / |ε|) := by
    have hsh := Real.sinh_arcosh_inv hmem
    rw [sq_abs, ← one_div] at hsh
    rcases hs with rfl | rfl
    · rw [neg_one_mul, Real.sinh_neg, hsh]; ring
    · rw [one_mul, hsh]; ring
  rw [deriv_omegaAsymFn, Complex.sin_eq, hre, him, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, htrig.1, hsinh]
  simp only [Complex.ofReal_zero, zero_mul, zero_add]
  have hεabs : (|ε| : ℝ) ≠ 0 := abs_ne_zero.mpr hε0
  have hid : ε * (Real.cos (asymptoticRoot ε k 1).re *
      (s * (Real.sqrt (1 - ε ^ 2) / |ε|))) = s * Real.sqrt (1 - ε ^ 2) := by
    calc ε * (Real.cos (asymptoticRoot ε k 1).re * (s * (Real.sqrt (1 - ε ^ 2) / |ε|)))
        = (ε * Real.cos (asymptoticRoot ε k 1).re) * (s * (Real.sqrt (1 - ε ^ 2) / |ε|)) := by ring
      _ = |ε| * (s * (Real.sqrt (1 - ε ^ 2) / |ε|)) := by rw [htrig.2]
      _ = s * Real.sqrt (1 - ε ^ 2) := by field_simp
  calc (ε : ℂ) * (((Real.cos (asymptoticRoot ε k 1).re : ℝ) : ℂ) *
        ((s * (Real.sqrt (1 - ε ^ 2) / |ε|) : ℝ) : ℂ) * Complex.I)
      = ((ε * (Real.cos (asymptoticRoot ε k 1).re *
          (s * (Real.sqrt (1 - ε ^ 2) / |ε|))) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    _ = ((s * Real.sqrt (1 - ε ^ 2) : ℝ) : ℂ) * Complex.I := by rw [hid]

/-- Nonvanishing of `deriv (omegaAsymFn ε)` at `asymptoticRoot ε k s`. -/
theorem deriv_omegaAsymFn_asymptoticRoot_ne_zero {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| < 1)
    (k : ℤ) {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) :
    deriv (omegaAsymFn ε) (asymptoticRoot ε k s) ≠ 0 := by
  rw [deriv_omegaAsymFn_asymptoticRoot hε0 hε1 k hs]
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : 0 < 1 - ε ^ 2 := by nlinarith [sq_abs ε, hε1, abs_nonneg ε]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hs0 (Real.sqrt_pos.mpr hsq).ne'))
    Complex.I_ne_zero

/-- Simplicity (`analyticOrderNatAt = 1`) of `asymptoticRoot ε k s` as a zero of
`omegaAsymFn ε`. -/
theorem analyticOrderNatAt_omegaAsymFn_asymptoticRoot {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| < 1)
    (k : ℤ) {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) :
    analyticOrderNatAt (omegaAsymFn ε) (asymptoticRoot ε k s) = 1 := by
  have h1 : analyticOrderAt (fun z ↦ omegaAsymFn ε z - omegaAsymFn ε (asymptoticRoot ε k s))
      (asymptoticRoot ε k s) = 1 :=
    (analyticAt_omegaAsymFn ε (asymptoticRoot ε k s)).analyticOrderAt_sub_eq_one_iff_deriv_ne_zero
      |>.mpr (deriv_omegaAsymFn_asymptoticRoot_ne_zero hε0 hε1 k hs)
  rw [omegaAsymFn_asymptoticRoot hε0 hε1 k hs] at h1
  simp only [sub_zero] at h1
  change (analyticOrderAt (omegaAsymFn ε) (asymptoticRoot ε k s)).toNat = 1
  rw [h1]
  rfl

/-- Isolation radius `min (1/2) (arcosh (1 / |ε|) / 2)` around `asymptoticRoot ε k s`. -/
@[nolint defsWithUnderscore]
noncomputable def asymptoticRadius (ε : ℝ) : ℝ :=
  min (1 / 2) (Real.arcosh (1 / |ε|) / 2)

/-- Evaluation formula for `asymptoticRadius`. -/
@[simp]
theorem asymptoticRadius_apply (ε : ℝ) :
    asymptoticRadius ε = min (1 / 2) (Real.arcosh (1 / |ε|) / 2) := by
  rfl

/-- Positivity of `asymptoticRadius ε` when `0 < |ε| < 1`. -/
theorem asymptoticRadius_pos {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| < 1) : 0 < asymptoticRadius ε :=
  lt_min (by norm_num) (half_pos (Real.arcosh_pos (by
    simpa [one_div] using Real.one_lt_inv_of_mem_Ioo ⟨abs_pos.mpr hε0, hε1⟩)))

private theorem omegaAsymFn_eq_zero_iff_of_mem_closedBall {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| < 1)
    (k : ℤ) {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) {z : ℂ}
    (hz : z ∈ closedBall (asymptoticRoot ε k s) (asymptoticRadius ε)) :
    omegaAsymFn ε z = 0 ↔ z = asymptoticRoot ε k s := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ heq ▸ omegaAsymFn_asymptoticRoot hε0 hε1 k hs⟩
  have hr1 : asymptoticRadius ε ≤ 1 / 2 := min_le_left _ _
  have hr2 : asymptoticRadius ε ≤ Real.arcosh (1 / |ε|) / 2 := min_le_right _ _
  have hβ0_pos : 0 < Real.arcosh (1 / |ε|) := Real.arcosh_pos (by
    simpa [one_div] using Real.one_lt_inv_of_mem_Ioo ⟨abs_pos.mpr hε0, hε1⟩)
  have hdist : ‖z - asymptoticRoot ε k s‖ ≤ asymptoticRadius ε := mem_closedBall_iff_norm.mp hz
  have hre_dist : |z.re - (asymptoticRoot ε k s).re| ≤ 1 / 2 :=
    (Complex.abs_re_le_norm (z - asymptoticRoot ε k s)).trans (hdist.trans hr1)
  have him_dist : |z.im - s * Real.arcosh (1 / |ε|)| ≤ Real.arcosh (1 / |ε|) / 2 := by
    have := Complex.abs_im_le_norm (z - asymptoticRoot ε k s)
    rw [Complex.sub_im, asymptoticRoot_im] at this
    exact this.trans (hdist.trans hr2)
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsim_low : Real.arcosh (1 / |ε|) / 2 ≤ s * z.im := by
    have h1 : |s * z.im - Real.arcosh (1 / |ε|)| ≤ Real.arcosh (1 / |ε|) / 2 := by
      have hmul : s * z.im - Real.arcosh (1 / |ε|) = s * (z.im - s * Real.arcosh (1 / |ε|)) := by
        calc s * z.im - Real.arcosh (1 / |ε|)
            = s * z.im - s ^ 2 * Real.arcosh (1 / |ε|) := by rw [hs_sq, one_mul]
          _ = s * (z.im - s * Real.arcosh (1 / |ε|)) := by ring
      rw [hmul, abs_mul, (by rcases hs with rfl | rfl <;> norm_num : |s| = 1), one_mul]
      exact him_dist
    linarith [(abs_le.mp h1).1]
  have him_pos_s : 0 < s * z.im := lt_of_lt_of_le (half_pos hβ0_pos) hsim_low
  have him_ne : z.im ≠ 0 := fun h ↦ by simp [h] at him_pos_s
  have hsinh_ne : Real.sinh z.im ≠ 0 := Real.sinh_ne_zero.mpr him_ne
  have hcos_eq : (ε : ℂ) * Complex.cos z = 1 := by
    rw [omegaAsymFn_apply] at h0; linear_combination -h0
  have him_eq := congrArg Complex.im hcos_eq
  rw [Complex.cos_eq, Complex.one_im] at him_eq
  have hsin_prod : -(ε * Real.sin z.re * Real.sinh z.im) = 0 := by
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.I_re, Complex.I_im] at him_eq
    linarith
  have hsin_re : Real.sin z.re = 0 := by
    have h1 : ε * Real.sin z.re * Real.sinh z.im = 0 := neg_eq_zero.mp hsin_prod
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hsinh_ne)).resolve_left hε0
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_re
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hzre : z.re = (asymptoticRoot ε k s).re := by
    rw [asymptoticRoot_re]
    split_ifs with hpos
    · have hgap : |(m : ℝ) - 2 * (k : ℝ)| * Real.pi ≤ 1 / 2 := by
        have h' : |(m : ℝ) - 2 * (k : ℝ)| * Real.pi = |z.re - 2 * (k : ℝ) * Real.pi| := by
          calc |(m : ℝ) - 2 * (k : ℝ)| * Real.pi
              = |(m : ℝ) - 2 * (k : ℝ)| * |Real.pi| := by rw [abs_of_pos Real.pi_pos]
            _ = |((m : ℝ) - 2 * (k : ℝ)) * Real.pi| := (abs_mul _ _).symm
            _ = |z.re - 2 * (k : ℝ) * Real.pi| := by rw [← hm]; ring_nf
        rw [h']
        simpa [asymptoticRoot_re, hpos] using hre_dist
      have hm_lt : |m - 2 * k| < 1 := by
        have h1 : |(m : ℝ) - 2 * (k : ℝ)| < 1 := by
          nlinarith [abs_nonneg ((m : ℝ) - 2 * (k : ℝ))]
        exact_mod_cast h1
      have hmeq : m = 2 * k := by
        have := abs_lt.mp hm_lt
        omega
      rw [← hm, hmeq]; push_cast; ring
    · have hgap : |(m : ℝ) - (2 * (k : ℝ) + 1)| * Real.pi ≤ 1 / 2 := by
        have h' : |(m : ℝ) - (2 * (k : ℝ) + 1)| * Real.pi =
            |z.re - (Real.pi + 2 * (k : ℝ) * Real.pi)| := by
          calc |(m : ℝ) - (2 * (k : ℝ) + 1)| * Real.pi
              = |(m : ℝ) - (2 * (k : ℝ) + 1)| * |Real.pi| := by rw [abs_of_pos Real.pi_pos]
            _ = |((m : ℝ) - (2 * (k : ℝ) + 1)) * Real.pi| := (abs_mul _ _).symm
            _ = |z.re - (Real.pi + 2 * (k : ℝ) * Real.pi)| := by rw [← hm]; ring_nf
        rw [h']
        simpa [asymptoticRoot_re, hpos] using hre_dist
      have hm_lt : |m - (2 * k + 1)| < 1 := by
        have h1 : |(m : ℝ) - (2 * (k : ℝ) + 1)| < 1 := by
          nlinarith [abs_nonneg ((m : ℝ) - (2 * (k : ℝ) + 1))]
        exact_mod_cast h1
      have hmeq : m = 2 * k + 1 := by
        have := abs_lt.mp hm_lt
        omega
      rw [← hm, hmeq]; push_cast; ring
  have hre_eq := congrArg Complex.re hcos_eq
  rw [Complex.cos_eq, Complex.one_re, hzre] at hre_eq
  have htrig := asymptoticRoot_trig ε hε0 k
  have hre_k : (asymptoticRoot ε k s).re = (asymptoticRoot ε k 1).re := by simp
  have hprod : |ε| * Real.cosh z.im = 1 := by
    have h1 : ε * (Real.cos (asymptoticRoot ε k s).re * Real.cosh z.im) = 1 := by
      simpa [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
        ← Complex.ofReal_sinh] using hre_eq
    rwa [← mul_assoc, hre_k, htrig.2] at h1
  have hcosh_abs : Real.cosh |z.im| = 1 / |ε| := by
    rw [Real.cosh_abs]
    have hεabs : |ε| ≠ 0 := abs_ne_zero.mpr hε0
    field_simp at hprod ⊢; linarith
  have habs_im : |z.im| = Real.arcosh (1 / |ε|) := by
    rw [← hcosh_abs, Real.arcosh_cosh (abs_nonneg _)]
  have hzim : z.im = s * Real.arcosh (1 / |ε|) := by
    have hpos_eq : |z.im| = s * z.im := abs_of_pos him_pos_s ▸ by
      have : |s * z.im| = |z.im| := by
        rw [abs_mul, (by rcases hs with rfl | rfl <;> norm_num : |s| = 1), one_mul]
      rw [← this, abs_of_pos him_pos_s]
    calc z.im = s ^ 2 * z.im := by rw [hs_sq, one_mul]
      _ = s * (s * z.im) := by ring
      _ = s * |z.im| := by rw [← hpos_eq]
      _ = s * Real.arcosh (1 / |ε|) := by rw [habs_im]
  exact Complex.ext hzre (hzim.trans (asymptoticRoot_im ε k s).symm)

private theorem omegaAsymFn_periodic_shift (ε : ℝ) (k : ℤ) (w : ℂ) :
    omegaAsymFn ε (w + ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ)) = omegaAsymFn ε w := by
  rw [omegaAsymFn_apply, omegaAsymFn_apply]
  have h := Complex.cos_periodic.int_mul k w
  have heq : w + ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) = w + (k : ℂ) * (2 * (Real.pi : ℂ)) := by
    push_cast; ring
  rw [heq, h]

private theorem asymptoticRoot_shift (ε : ℝ) (k : ℤ) (s : ℝ) :
    asymptoticRoot ε k s = asymptoticRoot ε 0 s + ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) := by
  apply Complex.ext <;> simp
  split_ifs <;> ring

private theorem exists_shift_eq_norm_omegaAsymFn (ε : ℝ) (k : ℤ) {s : ℝ}
    (hs : s ∈ ({-1, 1} : Set ℝ)) (z : ℂ) :
    ∃ w : ℂ, ‖w‖ = ‖z - asymptoticRoot ε k s‖ ∧
      ‖omegaAsymFn ε z‖ = ‖omegaAsymFn ε (asymptoticRoot ε 0 1 + w)‖ := by
  rcases hs with rfl | rfl
  · refine ⟨star z - asymptoticRoot ε k 1, ?_, ?_⟩
    · have hstar_eq : star z - asymptoticRoot ε k 1 = star (z - asymptoticRoot ε k (-1)) := by
        rw [star_sub, ← star_asymptoticRoot, star_star]
      rw [hstar_eq, norm_star]
    · have hz_eq : asymptoticRoot ε 0 1 + (star z - asymptoticRoot ε k 1) +
          ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) = star z := by
        rw [asymptoticRoot_shift ε k 1]; ring
      conv_rhs => rw [← omegaAsymFn_periodic_shift ε k, hz_eq]
      rw [omegaAsymFn_star, norm_star]
  · refine ⟨z - asymptoticRoot ε k 1, rfl, ?_⟩
    have hz_eq : asymptoticRoot ε 0 1 + (z - asymptoticRoot ε k 1) +
        ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) = z := by
      rw [asymptoticRoot_shift ε k 1]; ring
    conv_rhs => rw [← omegaAsymFn_periodic_shift ε k, hz_eq]

private theorem exists_pos_lower_bounds_omegaAsymFn {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| < 1) :
    (∃ c₀ > 0, ∀ (k : ℤ) (s : ℝ), s ∈ ({-1, 1} : Set ℝ) →
      ∀ z ∈ sphere (asymptoticRoot ε k s) (asymptoticRadius ε), c₀ ≤ ‖omegaAsymFn ε z‖) ∧
    (∃ c₁ > 0, ∀ (k : ℤ) (s : ℝ), s ∈ ({-1, 1} : Set ℝ) →
      ∀ z ∈ closedBall (asymptoticRoot ε k s) (asymptoticRadius ε),
        c₁ * ‖z - asymptoticRoot ε k s‖ ≤ ‖omegaAsymFn ε z‖) := by
  let r := asymptoticRadius ε
  have hr : 0 < r := asymptoticRadius_pos hε0 hε1
  let c_base : ℂ := asymptoticRoot ε 0 1
  let f₀ : ℂ → ℂ := fun w ↦ omegaAsymFn ε (c_base + w)
  have hf₀_cont : Continuous f₀ :=
    continuous_const.sub (continuous_const.mul (Complex.continuous_cos.comp (continuous_const.add
      continuous_id)))
  have hne_sph : ∀ w ∈ sphere (0 : ℂ) r, 0 < ‖f₀ w‖ := fun w hw ↦ by
    rw [norm_pos_iff]
    intro h0
    have hmem : c_base + w ∈ closedBall c_base r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (mem_sphere_zero_iff_norm.mp hw).le
    have heq := (omegaAsymFn_eq_zero_iff_of_mem_closedBall hε0 hε1 0 (by simp) hmem).mp h0
    have hw0 : w = 0 := by linear_combination heq
    have hw_norm := mem_sphere_zero_iff_norm.mp hw
    rw [hw0, norm_zero] at hw_norm
    linarith
  have hne_sph' : (sphere (0 : ℂ) r).Nonempty :=
    ⟨(r : ℂ), by simp [abs_of_pos hr]⟩
  obtain ⟨w₀, hw₀, hmin₀⟩ :=
    (isCompact_sphere (0 : ℂ) r).exists_isMinOn hne_sph' hf₀_cont.continuousOn.norm
  let c₀ : ℝ := ‖f₀ w₀‖
  have hc₀ : 0 < c₀ := hne_sph w₀ hw₀
  let h : ℂ → ℂ := dslope f₀ 0
  have hf₀_diff : DifferentiableAt ℂ f₀ 0 :=
    (analyticAt_omegaAsymFn ε (c_base + 0)).differentiableAt.comp 0
      ((differentiableAt_const c_base).add differentiableAt_id)
  have hh_cont : ContinuousOn h (closedBall (0 : ℂ) r) :=
    (continuousOn_dslope (Metric.closedBall_mem_nhds 0 hr)).2
      ⟨hf₀_cont.continuousOn, hf₀_diff⟩
  have hne_ball : ∀ w ∈ closedBall (0 : ℂ) r, 0 < ‖h w‖ := fun w hw ↦ by
    rw [norm_pos_iff]
    by_cases hw0 : w = 0
    · subst hw0
      change dslope f₀ 0 0 ≠ 0
      rw [dslope_same]
      have hd : HasDerivAt f₀ (deriv (omegaAsymFn ε) c_base) 0 := by
        have h1 : HasDerivAt (omegaAsymFn ε) (deriv (omegaAsymFn ε) c_base) (c_base + 0) := by
          rw [add_zero, deriv_omegaAsymFn]; exact hasDerivAt_omegaAsymFn ε c_base
        have h2 := h1.comp 0 ((hasDerivAt_id 0).const_add c_base)
        rw [mul_one] at h2
        dsimp only [f₀]
        exact h2
      rw [hd.deriv]
      exact deriv_omegaAsymFn_asymptoticRoot_ne_zero hε0 hε1 0 (by simp)
    · intro hhw
      dsimp [h] at hhw
      have hf0_zero : f₀ 0 = 0 := by
        dsimp [f₀]; rw [add_zero]; exact omegaAsymFn_asymptoticRoot hε0 hε1 0 (by simp)
      have hmul := sub_smul_dslope_of_zero hf0_zero w
      rw [sub_zero, hhw, smul_zero] at hmul
      have hmem : c_base + w ∈ closedBall c_base r := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact mem_closedBall_zero_iff.mp hw
      have heq :=
        (omegaAsymFn_eq_zero_iff_of_mem_closedBall hε0 hε1 0 (by simp) hmem).mp hmul.symm
      exact hw0 (by linear_combination heq)
  obtain ⟨w₁, hw₁, hmin₁⟩ :=
    (isCompact_closedBall (0 : ℂ) r).exists_isMinOn ⟨0, mem_closedBall_self hr.le⟩ hh_cont.norm
  let c₁ : ℝ := ‖h w₁‖
  have hc₁ : 0 < c₁ := hne_ball w₁ hw₁
  have hc₁_bound : ∀ w ∈ closedBall (0 : ℂ) r, c₁ * ‖w‖ ≤ ‖f₀ w‖ := fun w hw ↦ by
    have hf0_zero : f₀ 0 = 0 := by
      dsimp [f₀]; rw [add_zero]; exact omegaAsymFn_asymptoticRoot hε0 hε1 0 (by simp)
    have hmul := sub_smul_dslope_of_zero hf0_zero w
    rw [sub_zero] at hmul
    calc c₁ * ‖w‖ ≤ ‖h w‖ * ‖w‖ := mul_le_mul_of_nonneg_right (hmin₁ hw) (norm_nonneg w)
      _ = ‖w • h w‖ := by rw [norm_smul, mul_comm]
      _ = ‖f₀ w‖ := by rw [hmul]
  refine ⟨⟨c₀, hc₀, fun k s hs z hz ↦ ?_⟩, ⟨c₁, hc₁, fun k s hs z hz ↦ ?_⟩⟩
  · obtain ⟨w, hwn, hfn⟩ := exists_shift_eq_norm_omegaAsymFn ε k hs z
    have hw_mem : w ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm, hwn]
      exact mem_sphere_iff_norm.mp hz
    rw [hfn]
    exact hmin₀ hw_mem
  · obtain ⟨w, hwn, hfn⟩ := exists_shift_eq_norm_omegaAsymFn ε k hs z
    have hw_mem : w ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, hwn]
      exact mem_closedBall_iff_norm.mp hz
    rw [← hwn, hfn]
    exact hc₁_bound w hw_mem

private theorem norm_perturbation_le_on_closedBall {Bi ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| < 1)
    {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) {z : ℂ}
    (hz : z ∈ closedBall (asymptoticRoot ε (k : ℤ) s) (asymptoticRadius ε)) :
    0 < z.re ∧ 0 < s * z.im ∧
      ‖-(Bi : ℂ) * (1 + (ε : ℂ)) * PaperLib.Complex.sinc z‖ ≤
        (|Bi * (1 + ε)| * Real.cosh (2 * Real.arcosh (1 / |ε|)) / Real.pi) / k := by
  let r := asymptoticRadius ε
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hr2 : r ≤ Real.arcosh (1 / |ε|) / 2 := min_le_right _ _
  have hβ0_pos : 0 < Real.arcosh (1 / |ε|) := Real.arcosh_pos (by
    simpa [one_div] using Real.one_lt_inv_of_mem_Ioo ⟨abs_pos.mpr hε0, hε1⟩)
  have hdist : ‖z - asymptoticRoot ε (k : ℤ) s‖ ≤ r := mem_closedBall_iff_norm.mp hz
  have hre_dist : |z.re - (asymptoticRoot ε (k : ℤ) s).re| ≤ 1 / 2 :=
    (Complex.abs_re_le_norm (z - asymptoticRoot ε (k : ℤ) s)).trans (hdist.trans hr1)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hre_base : 2 * (k : ℝ) * Real.pi ≤ (asymptoticRoot ε (k : ℤ) s).re := by
    rw [asymptoticRoot_re]
    push_cast
    split_ifs <;> linarith [Real.pi_pos]
  have hre_low : (k : ℝ) * Real.pi ≤ z.re := by
    have h1 := (abs_le.mp hre_dist).1
    nlinarith
  have hre_pos : 0 < z.re := lt_of_lt_of_le (by positivity) hre_low
  have hz_ne : z ≠ 0 := fun h0 ↦ hre_pos.ne' (by simp [h0])
  have him_dist : |z.im - s * Real.arcosh (1 / |ε|)| ≤ Real.arcosh (1 / |ε|) / 2 := by
    have := Complex.abs_im_le_norm (z - asymptoticRoot ε (k : ℤ) s)
    rw [Complex.sub_im, asymptoticRoot_im] at this
    exact this.trans (hdist.trans hr2)
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsim_low : Real.arcosh (1 / |ε|) / 2 ≤ s * z.im := by
    have h1 : |s * z.im - Real.arcosh (1 / |ε|)| ≤ Real.arcosh (1 / |ε|) / 2 := by
      have hmul : s * z.im - Real.arcosh (1 / |ε|) = s * (z.im - s * Real.arcosh (1 / |ε|)) := by
        calc s * z.im - Real.arcosh (1 / |ε|)
            = s * z.im - s ^ 2 * Real.arcosh (1 / |ε|) := by rw [hs_sq, one_mul]
          _ = s * (z.im - s * Real.arcosh (1 / |ε|)) := by ring
      rw [hmul, abs_mul, (by rcases hs with rfl | rfl <;> norm_num : |s| = 1), one_mul]
      exact him_dist
    linarith [(abs_le.mp h1).1]
  have him_abs : |z.im| ≤ 2 * Real.arcosh (1 / |ε|) := by
    have h1 : |z.im| - |s * Real.arcosh (1 / |ε|)| ≤ |z.im - s * Real.arcosh (1 / |ε|)| :=
      abs_sub_abs_le_abs_sub _ _
    have hs1 : |s * Real.arcosh (1 / |ε|)| = Real.arcosh (1 / |ε|) := by
      rw [abs_mul, (by rcases hs with rfl | rfl <;> norm_num : |s| = 1), one_mul,
        abs_of_pos hβ0_pos]
    linarith
  have hnorm_z : (k : ℝ) * Real.pi ≤ ‖z‖ :=
    hre_low.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
  have hsin_bd : ‖Complex.sin z‖ ≤ Real.cosh (2 * Real.arcosh (1 / |ε|)) :=
    (PaperLib.Complex.norm_sin_le_cosh_im z).trans
      (Real.cosh_le_cosh.mpr (him_abs.trans_eq (abs_of_pos (by positivity)).symm))
  have hsinc_bd :
      ‖PaperLib.Complex.sinc z‖ ≤
        Real.cosh (2 * Real.arcosh (1 / |ε|)) / ((k : ℝ) * Real.pi) := by
    rw [PaperLib.Complex.sinc_of_ne_zero hz_ne, norm_div]
    exact div_le_div₀ (Real.cosh_pos _).le hsin_bd (by positivity) hnorm_z
  refine ⟨hre_pos, lt_of_lt_of_le (half_pos hβ0_pos) hsim_low, ?_⟩
  calc ‖-(Bi : ℂ) * (1 + (ε : ℂ)) * PaperLib.Complex.sinc z‖
      = |Bi * (1 + ε)| * ‖PaperLib.Complex.sinc z‖ := by
        have : -(Bi : ℂ) * (1 + (ε : ℂ)) = ((-(Bi * (1 + ε)) : ℝ) : ℂ) := by push_cast; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    _ ≤ |Bi * (1 + ε)| * (Real.cosh (2 * Real.arcosh (1 / |ε|)) / ((k : ℝ) * Real.pi)) :=
        mul_le_mul_of_nonneg_left hsinc_bd (abs_nonneg _)
    _ = (|Bi * (1 + ε)| * Real.cosh (2 * Real.arcosh (1 / |ε|)) / Real.pi) / k := by ring

/-- Main Rouché theorem (`mcv-dual.tex`, Appendix A.3, eq. `eq:eig-asym`): whenever `Bi > 0`,
`\hat{τ} > 0`, and `\hat{τ} Bi^2 ≠ 1` (`ε ≠ 0`), for all sufficiently large `k ≥ k₀` and each
sign `s ∈ {-1, 1}`, there exists a unique root `ω_k` of `omegaTranscendental Bi ε` in
`ball (asymptoticRoot ε k s) (asymptoticRadius ε)`, which is simple (`analyticOrderNatAt = 1`,
`deriv ≠ 0`, `leftNormDenom ≠ 0`), places `ω_k / 2` in `InRootHalfPlane`, and satisfies
`‖ω_k - asymptoticRoot ε k s‖ ≤ C / k`. -/
theorem asymptotic_spectrum_rouche {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi)
    (hne : τHat * Bi ^ 2 ≠ 1) :
    let ε := epsParam τHat Bi
    let r := asymptoticRadius ε
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∃ C > 0, ∀ k : ℕ, k₀ ≤ k → ∀ s ∈ ({-1, 1} : Set ℝ),
      (∃! ω : ℂ, ω ∈ ball (asymptoticRoot ε (k : ℤ) s) r ∧
        omegaTranscendental Bi ε ω = 0) ∧
      ∀ ω ∈ ball (asymptoticRoot ε (k : ℤ) s) r, omegaTranscendental Bi ε ω = 0 →
        0 < ω.re ∧ 0 < s * ω.im ∧ InRootHalfPlane (ω / 2) ∧
          analyticOrderNatAt (omegaEntire Bi ε) ω = 1 ∧
          deriv (omegaTranscendental Bi ε) ω ≠ 0 ∧
          leftNormDenom τHat Bi (star (ω / 2)) ≠ 0 ∧
          ‖ω - asymptoticRoot ε (k : ℤ) s‖ ≤ C / k := by
  intro ε r
  have hε_bd := epsParam_bounds hτ hBi
  have hε0 : ε ≠ 0 := by
    intro h0; exact hne ((epsParam_eq_zero_iff hτ.le).mp h0)
  have hε1 : |ε| < 1 := abs_lt.mpr hε_bd
  have hr_pos : 0 < r := asymptoticRadius_pos hε0 hε1
  obtain ⟨⟨c₀, hc₀, hc₀_bd⟩, ⟨c₁, hc₁, hc₁_bd⟩⟩ := exists_pos_lower_bounds_omegaAsymFn hε0 hε1
  let K : ℝ := |Bi * (1 + ε)| * Real.cosh (2 * Real.arcosh (1 / |ε|)) / Real.pi
  have hK : 0 ≤ K := by positivity
  obtain ⟨k₀, hk₀_gt⟩ := exists_nat_gt (K / c₀)
  refine ⟨max k₀ 1, by positivity, (K + 1) / c₁, by positivity, fun k hk s hs ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_right k₀ 1).trans hk
  have hk_gt : K / c₀ < k := hk₀_gt.trans_le (by exact_mod_cast (le_max_left k₀ 1).trans hk)
  have hpert_lt : K / k < c₀ := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < k)]
    have := (div_lt_iff₀ hc₀).mp hk_gt
    linarith
  let c_k : ℂ := asymptoticRoot ε (k : ℤ) s
  let g : ℂ → ℂ := fun z ↦ -(Bi : ℂ) * (1 + (ε : ℂ)) * PaperLib.Complex.sinc z
  have hg_ball : ∀ z ∈ closedBall c_k r, 0 < z.re ∧ 0 < s * z.im ∧ ‖g z‖ ≤ K / k :=
    fun z hz ↦ norm_perturbation_le_on_closedBall hε0 hε1 hk1 hs hz
  have hrouche_hyp : ∀ z ∈ sphere c_k r, ‖g z‖ < ‖omegaAsymFn ε z‖ := fun z hz ↦
    (hg_ball z (sphere_subset_closedBall hz)).2.2.trans_lt (hpert_lt.trans_le (hc₀_bd k s hs z hz))
  have hf_ana : AnalyticOnNhd ℂ (omegaAsymFn ε) (closedBall c_k r) :=
    fun z _ ↦ analyticAt_omegaAsymFn ε z
  have hg_ana : AnalyticOnNhd ℂ g (closedBall c_k r) := fun z _ ↦
    ((analyticAt_const.mul (PaperLib.Complex.analyticAt_sinc z)))
  have hsum_eq := TauCeti.rouche_add hf_ana hg_ana hrouche_hyp
  have hsum_congr : (∑ᶠ z ∈ ball c_k r, analyticOrderNatAt (fun w ↦ omegaAsymFn ε w + g w) z) =
      ∑ᶠ z ∈ ball c_k r, analyticOrderNatAt (omegaEntire Bi ε) z := by
    have heq : (fun w ↦ omegaAsymFn ε w + g w) = omegaEntire Bi ε := by
      ext w; rw [omegaEntire_apply, omegaAsymFn_apply]; dsimp [g]; ring
    rw [heq]
  rw [hsum_congr] at hsum_eq
  have hlhs : (∑ᶠ z ∈ ball c_k r, analyticOrderNatAt (omegaAsymFn ε) z) = 1 := by
    have hfa : omegaAsymFn ε (c_k + (r : ℂ)) ≠ 0 := by
      have hmem : c_k + (r : ℂ) ∈ sphere c_k r := by
        rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr_pos]
      intro h0
      have := hpert_lt.trans_le (hc₀_bd k s hs _ hmem)
      rw [h0, norm_zero] at this
      exact not_lt_of_ge (by positivity : 0 ≤ K / k) this
    have hmem' : c_k + (r : ℂ) ∈ closedBall c_k r := sphere_subset_closedBall (by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos])
    obtain ⟨S₀, hS₀, hS₀_sum⟩ := hf_ana.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
      hmem' hfa
    have hS₀_eq : S₀ = {c_k} := by
      ext z
      rw [hS₀, Finset.mem_singleton]
      exact ⟨fun ⟨hzb, hz0⟩ ↦
        (omegaAsymFn_eq_zero_iff_of_mem_closedBall hε0 hε1 k hs
          (ball_subset_closedBall hzb)).mp hz0,
        fun heq ↦ by
          subst heq; exact ⟨mem_ball_self hr_pos, omegaAsymFn_asymptoticRoot hε0 hε1 k hs⟩⟩
    rw [hS₀_sum, hS₀_eq, Finset.sum_singleton]
    exact analyticOrderNatAt_omegaAsymFn_asymptoticRoot hε0 hε1 k hs
  have hent_ana : AnalyticOnNhd ℂ (omegaEntire Bi ε) (closedBall c_k r) :=
    (analyticOnNhd_omegaEntire Bi ε).mono (subset_univ _)
  have hent_sph : ∀ z ∈ sphere c_k r, omegaEntire Bi ε z ≠ 0 := fun z hz h0 ↦ by
    have hlt := hrouche_hyp z hz
    have heq : omegaEntire Bi ε z = omegaAsymFn ε z + g z := by
      rw [omegaEntire_apply, omegaAsymFn_apply]; dsimp [g]; ring
    have hneg : omegaAsymFn ε z = -g z := eq_neg_of_add_eq_zero_left (heq.symm.trans h0)
    rw [hneg, norm_neg] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨w_ne, hw_ne, hne_val⟩ :=
    TauCeti.exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero hr_pos.le hent_sph
  obtain ⟨S, hS, hS_sum⟩ :=
    hent_ana.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hw_ne hne_val
  have hS_sum_one : ∑ z ∈ S, analyticOrderNatAt (omegaEntire Bi ε) z = 1 :=
    hS_sum.symm.trans (hsum_eq.symm.trans hlhs)
  have hS_ge : ∀ z ∈ S, 1 ≤ analyticOrderNatAt (omegaEntire Bi ε) z := fun z hz ↦ by
    obtain ⟨hzb, hz0⟩ := (hS z).mp hz
    have htop : analyticOrderAt (omegaEntire Bi ε) z ≠ ⊤ :=
      hent_ana.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c_k r).isPreconnected
        hw_ne (ball_subset_closedBall hzb)
        (by simp [(hent_ana w_ne hw_ne).analyticOrderAt_eq_zero.2 hne_val])
    have hpos : analyticOrderAt (omegaEntire Bi ε) z ≠ 0 := by
      rw [ne_eq, (hent_ana z (ball_subset_closedBall hzb)).analyticOrderAt_eq_zero]
      exact fun hn ↦ hn hz0
    cases hord : analyticOrderAt (omegaEntire Bi ε) z with
    | top => exact absurd hord htop
    | coe n =>
      rcases n with _ | n
      · exact absurd hord hpos
      · rw [analyticOrderNatAt, hord, ENat.toNat_natCast]
        exact Nat.succ_pos n
  have hS_card : S.card = 1 := by
    have h1 : S.card ≤ 1 := by
      calc S.card = ∑ _z ∈ S, 1 := by simp
        _ ≤ ∑ z ∈ S, analyticOrderNatAt (omegaEntire Bi ε) z := Finset.sum_le_sum hS_ge
        _ = 1 := hS_sum_one
    have h2 : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hS_sum_one
    exact le_antisymm h1 (Finset.Nonempty.card_pos h2)
  obtain ⟨ω₀, hω₀_eq⟩ := Finset.card_eq_one.mp hS_card
  have huniq : ∃! ω : ℂ, ω ∈ ball c_k r ∧ omegaTranscendental Bi ε ω = 0 := by
    refine ⟨ω₀, ?_, fun ω' ⟨hω'_b, hω'_r⟩ ↦ ?_⟩
    · have hmem : ω₀ ∈ S := by rw [hω₀_eq]; exact Finset.mem_singleton_self ω₀
      obtain ⟨hb, hr0⟩ := (hS ω₀).mp hmem
      have hre_pos := (hg_ball ω₀ (ball_subset_closedBall hb)).1
      have hne0 : ω₀ ≠ 0 := fun h0 ↦ hre_pos.ne' (by simp [h0])
      exact ⟨hb, (omegaEntire_of_ne_zero Bi ε hne0).symm.trans hr0⟩
    · have hre_pos := (hg_ball ω' (ball_subset_closedBall hω'_b)).1
      have hne0 : ω' ≠ 0 := fun h0 ↦ hre_pos.ne' (by simp [h0])
      have hmem : ω' ∈ S := (hS ω').mpr ⟨hω'_b, (omegaEntire_of_ne_zero Bi ε hne0).trans hω'_r⟩
      rw [hω₀_eq, Finset.mem_singleton] at hmem
      exact hmem
  refine ⟨huniq, fun ω hω_ball hω_root ↦ ?_⟩
  obtain ⟨hre_pos, him_pos, hg_bd⟩ := hg_ball ω (ball_subset_closedBall hω_ball)
  have hω_ne : ω ≠ 0 := fun h0 ↦ hre_pos.ne' (by simp [h0])
  have hω_ent : omegaEntire Bi ε ω = 0 := (omegaEntire_of_ne_zero Bi ε hω_ne).trans hω_root
  have hω_memS : ω ∈ S := (hS ω).mpr ⟨hω_ball, hω_ent⟩
  rw [hω₀_eq, Finset.mem_singleton] at hω_memS
  have hord_nat : analyticOrderNatAt (omegaEntire Bi ε) ω = 1 := by
    have hsum1 := hS_sum_one
    rw [hω₀_eq, Finset.sum_singleton, ← hω_memS] at hsum1
    exact hsum1
  have hord_enat : analyticOrderAt (omegaEntire Bi ε) ω = 1 := by
    have htop : analyticOrderAt (omegaEntire Bi ε) ω ≠ ⊤ :=
      hent_ana.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c_k r).isPreconnected
        hw_ne (ball_subset_closedBall hω_ball)
        (by simp [(hent_ana w_ne hw_ne).analyticOrderAt_eq_zero.2 hne_val])
    have hcast := Nat.cast_analyticOrderNatAt htop
    rw [hord_nat, Nat.cast_one] at hcast
    exact hcast.symm
  have hderiv_ent : deriv (omegaEntire Bi ε) ω ≠ 0 := by
    have hfn : (fun z ↦ omegaEntire Bi ε z - omegaEntire Bi ε ω) = omegaEntire Bi ε := by
      ext z; rw [hω_ent, sub_zero]
    have h1 : analyticOrderAt (fun z ↦ omegaEntire Bi ε z - omegaEntire Bi ε ω) ω = 1 := by
      rw [hfn]; exact hord_enat
    exact (analyticAt_omegaEntire Bi ε ω).analyticOrderAt_sub_eq_one_iff_deriv_ne_zero.mp h1
  have hderiv_tr : deriv (omegaTranscendental Bi ε) ω ≠ 0 := by
    rwa [← deriv_omegaEntire_of_ne_zero Bi ε hω_ne]
  have hhalf_ne : ω / 2 ≠ 0 := div_ne_zero hω_ne two_ne_zero
  have htr : transcendentalEq τHat Bi (ω / 2) = 0 := by
    rw [← omegaTranscendental_two_mul_eq_zero_iff hτ.le hhalf_ne,
      show 2 * (ω / 2) = ω by ring]
    exact hω_root
  have hden : leftNormDenom τHat Bi (star (ω / 2)) ≠ 0 := by
    rw [leftNormDenom_star_ne_zero_iff hτ hBi hhalf_ne htr, show 2 * (ω / 2) = ω by ring]
    exact hderiv_tr
  have hasym_bd : ‖ω - c_k‖ ≤ ((K + 1) / c₁) / k := by
    have heq_asym : omegaAsymFn ε ω = -g ω := by
      have := omegaEntire_eq_omegaAsymFn_sub Bi ε ω
      rw [hω_ent] at this
      dsimp [g]
      linear_combination -this
    have h1 : c₁ * ‖ω - c_k‖ ≤ K / k := by
      calc c₁ * ‖ω - c_k‖ ≤ ‖omegaAsymFn ε ω‖ := hc₁_bd k s hs ω (ball_subset_closedBall hω_ball)
        _ = ‖g ω‖ := by rw [heq_asym, norm_neg]
        _ ≤ K / k := hg_bd
    have h2 : K / k ≤ (K + 1) / k := div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc ‖ω - c_k‖ ≤ (K / k) / c₁ := (le_div_iff₀ hc₁).mpr (by rw [mul_comm]; exact h1)
      _ ≤ ((K + 1) / k) / c₁ := div_le_div_of_nonneg_right h2 hc₁.le
      _ = ((K + 1) / c₁) / k := by ring
  refine ⟨hre_pos, him_pos,
    (inRootHalfPlane_iff (ω / 2)).mpr (Or.inl (by simpa using half_pos hre_pos)),
    hord_nat, hderiv_tr, hden, hasym_bd⟩

/-- Conjugate pairing of the asymptotic complex root branches: for `k ≥ 1`, if `ω⁺` and `ω⁻`
are the unique roots in the `s = 1` and `s = -1` asymptotic discs, then `ω⁻ = star ω⁺` and
`ω⁺ ≠ ω⁻`. -/
theorem asymptoticRoot_conj_pair {Bi ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| < 1) {k : ℕ} (hk : 1 ≤ k)
    {ω_pos ω_neg : ℂ}
    (hpos_ball : ω_pos ∈ ball (asymptoticRoot ε (k : ℤ) 1) (asymptoticRadius ε))
    (hpos_root : omegaTranscendental Bi ε ω_pos = 0)
    (hneg_uniq : ∃! ω : ℂ, ω ∈ ball (asymptoticRoot ε (k : ℤ) (-1)) (asymptoticRadius ε) ∧
      omegaTranscendental Bi ε ω = 0)
    (hneg_ball : ω_neg ∈ ball (asymptoticRoot ε (k : ℤ) (-1)) (asymptoticRadius ε))
    (hneg_root : omegaTranscendental Bi ε ω_neg = 0) :
    ω_neg = star ω_pos ∧ ω_pos ≠ ω_neg := by
  have hre_pos := (norm_perturbation_le_on_closedBall (Bi := Bi) hε0 hε1 hk
    (by simp : (1 : ℝ) ∈ ({-1, 1} : Set ℝ)) (ball_subset_closedBall hpos_ball)).1
  have him_pos := (norm_perturbation_le_on_closedBall (Bi := Bi) hε0 hε1 hk
    (by simp : (1 : ℝ) ∈ ({-1, 1} : Set ℝ)) (ball_subset_closedBall hpos_ball)).2.1
  have hpos_ne : ω_pos ≠ 0 := fun h0 ↦ hre_pos.ne' (by simp [h0])
  have hstar_ball : star ω_pos ∈ ball (asymptoticRoot ε (k : ℤ) (-1)) (asymptoticRadius ε) := by
    rw [mem_ball_iff_norm, ← star_asymptoticRoot, ← star_sub, norm_star]
    exact mem_ball_iff_norm.mp hpos_ball
  have hstar_root : omegaTranscendental Bi ε (star ω_pos) = 0 := by
    rw [← omegaEntire_of_ne_zero Bi ε (star_ne_zero.mpr hpos_ne), omegaEntire_star,
      omegaEntire_of_ne_zero Bi ε hpos_ne, hpos_root, star_zero]
  obtain ⟨_, ⟨-, huniq⟩⟩ := hneg_uniq
  have heq : ω_neg = star ω_pos := (huniq ω_neg ⟨hneg_ball, hneg_root⟩).trans
    (huniq (star ω_pos) ⟨hstar_ball, hstar_root⟩).symm
  have hne : ω_pos ≠ ω_neg := by
    intro h
    have him : ω_pos.im = (star ω_pos).im := by rw [← heq, h]
    simp only [RCLike.star_def, Complex.conj_im] at him
    linarith [show 0 < ω_pos.im by linarith]
  exact ⟨heq, hne⟩

/-- Asymptotic convergence `‖ω_k - asymptoticRoot ε k s‖ → 0` (at rate `O(1/k)`) for any
sequence of roots eventually lying in the asymptotic Rouché discs. -/
theorem tendsto_asymptoticRoot_sub {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi)
    (hne : τHat * Bi ^ 2 ≠ 1) {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) {ω : ℕ → ℂ}
    (hev : ∀ᶠ (k : ℕ) in atTop,
      ω k ∈ ball (asymptoticRoot (epsParam τHat Bi) (k : ℤ) s)
        (asymptoticRadius (epsParam τHat Bi)) ∧
      omegaTranscendental Bi (epsParam τHat Bi) (ω k) = 0) :
    Tendsto (fun k : ℕ ↦ ω k - asymptoticRoot (epsParam τHat Bi) (k : ℤ) s) atTop (𝓝 0) := by
  obtain ⟨k₀, hk₀_pos, C, hC, hrouche⟩ := asymptotic_spectrum_rouche hτ hBi hne
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (C / δ)
  refine ⟨max k₀ (max N₁ (N₂ + 1)), fun k hk ↦ ?_⟩
  have hk0 : k₀ ≤ k := (le_max_left _ _).trans hk
  have hk1 : N₁ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk2 : N₂ + 1 ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  obtain ⟨hball, hroot⟩ := hN₁ k hk1
  have hbd := ((hrouche k hk0 s hs).2 (ω k) hball hroot).2.2.2.2.2.2
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast lt_of_lt_of_le hk₀_pos hk0
  have hlt : C / k < δ := by
    rw [div_lt_iff₀ hk_pos]
    have hlt' : C / δ < k := hN₂.trans_le (by exact_mod_cast (by omega : N₂ ≤ k))
    linarith [(div_lt_iff₀ hδ).mp hlt']
  simpa [dist_zero_right] using hbd.trans_lt hlt

end Papers.arxiv_2608_13164

end
