module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, "A Modular Form Proof of
   the Irrationality of $ζ\left(3\right)$", arXiv:2607.17123, https://arxiv.org/abs/2607.17123.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2607_17123.AperyContinuation
public import Papers.arxiv_2607_17123.AperyNonExtension
public import Papers.arxiv_2607_17123.AperySeries
public import Papers.arxiv_2607_17123.BeukersCriterion
public import TauCeti.RingTheory.PowerSeries.Radius

/-!
# Apéry's Theorem: Irrationality of $\zeta(3)$

Combines the analytic continuation of `aperyHSeriesC` to `Metric.ball 0 ((√2 + 1)^4)`
(`le_radius_aperyHSeriesC`), the upper radius bound via Bol's identity and the nonvanishing
constant term `-2 / 3 ≠ 0` at the cusp `1/2` (`not_lt_radius_aperyHSeriesC`), the denominator
bounds `coeff_aperyF{0,1}SeriesR_den_dvd`, Beukers' irrationality criterion, and the numerical
inequality `exp_three_lt_tauOne_val` (`e^3 < (√2 + 1)^4`) to deduce Apéry's theorem: $\zeta(3)$
is irrational (`irrational_re_riemannZeta_three`, `irrational_tsum_inv_cube`,
`apery_riemannZeta_three_not_rat`), proved under standard Lean axioms.

## Source correspondence

- `main__2_.tex` (`arXiv:2607.17123v1`), Section 2, Theorem 2.5 (Apéry) and Proof
  (lines 711–749): `radius_aperyHSeriesC`, `infinite_coeff_ne_zero_aperyHSeries`,
  `irrational_re_riemannZeta_three`, `irrational_tsum_inv_cube`,
  `apery_riemannZeta_three_not_rat`.

## Formalization notes

See `README.md#formalization-notes` for the correction to `main__2_.tex:719` (`F` is not
a cusp form at `1/2`, formalized in `AperyForms.lean` as `aperyFGamma1_not_cuspForm`, with
non-extension resolved via the exact constant term `-2/3 ≠ 0`).
-/

public noncomputable section

open Complex Filter
open scoped ENNReal PowerSeries

namespace Papers.arxiv_2607_17123

/-- Exact radius of convergence of the complex power series `aperyHSeriesC`:
`ρ = (√2 + 1)^4 = 17 + 12√2`. -/
theorem radius_aperyHSeriesC :
    aperyHSeriesC.radius = ENNReal.ofReal ((Real.sqrt 2 + 1) ^ 4) :=
  le_antisymm (le_of_not_gt not_lt_radius_aperyHSeriesC) le_radius_aperyHSeriesC

/-- Exact radius of convergence of the real power series `f₀ + C (ζ(3).re) * f₁`:
`ρ = (√2 + 1)^4`. -/
theorem radius_aperyHSeriesR :
    (aperyF0SeriesR + PowerSeries.C (riemannZeta 3).re * aperyF1SeriesR).radius =
      ENNReal.ofReal ((Real.sqrt 2 + 1) ^ 4) := by
  rw [← aperyHSeriesC_radius_eq, radius_aperyHSeriesC]

/-- Because its radius of convergence `(√2 + 1)^4` is finite, `f₀ + C (ζ(3).re) * f₁` is not a
polynomial and has infinitely many nonzero Taylor coefficients. -/
theorem infinite_coeff_ne_zero_aperyHSeries :
    {n : ℕ |
      (aperyF0SeriesR + PowerSeries.C (riemannZeta 3).re * aperyF1SeriesR).coeff n ≠ 0}.Infinite :=
  by
  let S : PowerSeries ℝ := aperyF0SeriesR + PowerSeries.C (riemannZeta 3).re * aperyF1SeriesR
  intro hfin
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → S.coeff n = 0 := by
    rcases hfin.bddAbove with ⟨M, hM⟩
    refine ⟨M + 1, fun n hn ↦ by_contra fun hne ↦ ?_⟩
    have := hM hne
    omega
  let R : ℝ := (Real.sqrt 2 + 1) ^ 4 + 1
  have hR_pos : 0 < R := by positivity
  have hR_restr : S.IsRestricted R := by
    rw [PowerSeries.isRestricted_iff']
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ by
      simp [hN n hn]⟩)
  have hR_le : ENNReal.ofReal R ≤ S.radius := by
    have hle := PowerSeries.le_radius_of_isRestricted hR_restr
    simpa [R, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hR_pos.le] using hle
  rw [radius_aperyHSeriesR, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hR_le
  linarith

/-- **Apéry's theorem** (real part of `riemannZeta 3`): `Irrational (riemannZeta 3).re`. -/
theorem irrational_re_riemannZeta_three : Irrational (riemannZeta 3).re :=
  beukers_irrationality_criterion_one_of_radius_eq
    aperyF0SeriesR aperyF1SeriesR le_rfl 3
    coeff_aperyF0SeriesR_den_dvd coeff_aperyF1SeriesR_den_dvd
    (riemannZeta 3).re infinite_coeff_ne_zero_aperyHSeries radius_aperyHSeriesR
    (by simpa using exp_three_lt_tauOne_val)

/-- **Apéry's theorem** (`tsum` inverse-cube form over `ℕ`):
`Irrational (∑' n : ℕ, (n : ℝ)⁻¹ ^ 3)`. -/
theorem irrational_tsum_inv_cube : Irrational (∑' n : ℕ, (n : ℝ)⁻¹ ^ 3) := by
  have hre : (riemannZeta 3).re = ∑' n : ℕ, (n : ℝ)⁻¹ ^ 3 := by
    rw [riemannZeta_three_eq_ofReal_tsum, Complex.ofReal_re]
  simpa only [← hre] using irrational_re_riemannZeta_three

/-- **Apéry's theorem** (standard Dirichlet series form `∑' n : ℕ, 1 / (n : ℝ) ^ 3`):
`Irrational (∑' n : ℕ, 1 / (n : ℝ) ^ 3)`. -/
theorem irrational_tsum_one_div_cube : Irrational (∑' n : ℕ, 1 / (n : ℝ) ^ 3) := by
  have heq : (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) = fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 3 := funext fun n ↦ by
    rw [one_div, inv_pow]
  simpa only [heq] using irrational_tsum_inv_cube

/-- **Apéry's theorem** (`ℕ+` series form): `Irrational (∑' n : ℕ+, 1 / (n : ℝ) ^ 3)`. -/
theorem irrational_tsum_pnat_one_div_cube : Irrational (∑' n : ℕ+, 1 / (n : ℝ) ^ 3) := by
  have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)
  have hpnat : (∑' n : ℕ+, 1 / ((n : ℕ) : ℝ) ^ 3) = ∑' n : ℕ, 1 / (n : ℝ) ^ 3 := by
    have hs := (hasSum_nat_add_iff' 1).mpr hsum.hasSum
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      Finset.sum_range_one, sub_zero] at hs
    let e : ℕ+ ≃ ℕ :=
      { toFun := fun n ↦ (n : ℕ) - 1
        invFun := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
        left_inv := fun n ↦ PNat.coe_inj.mp (Nat.sub_add_cancel n.pos)
        right_inv := fun n ↦ Nat.add_sub_cancel n 1 }
    have hs' := (e.hasSum_iff).mpr hs
    exact (hs'.congr_fun fun n ↦ by
      have he : e n = (n : ℕ) - 1 := rfl
      rw [Function.comp_apply, he, Nat.sub_add_cancel n.pos]).tsum_eq
  simpa only [hpnat] using irrational_tsum_one_div_cube

/-- **Apéry's theorem** (complex `riemannZeta 3` form): `riemannZeta 3` is not rational. -/
theorem apery_riemannZeta_three_not_rat : ¬ ∃ q : ℚ, riemannZeta 3 = (q : ℂ) := by
  rintro ⟨q, hq⟩
  have hre : (riemannZeta 3).re = (q : ℝ) := by
    rw [hq, Complex.ratCast_re]
  exact irrational_re_riemannZeta_three ⟨q, hre.symm⟩

end Papers.arxiv_2607_17123
