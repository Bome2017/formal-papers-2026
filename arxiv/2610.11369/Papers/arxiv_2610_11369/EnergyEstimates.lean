module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer and Martin Fuchs,
   "Giaquinta's example revisited: the Liouville property for a class of nonuniformly elliptic
   equations in low dimensions", arXiv:2610.11369v1, https://arxiv.org/abs/2610.11369v1.
   Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11369.Defs
public import Papers.arxiv_2610_11369.CutoffPhi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Pointwise Young Bounds and Annular Caccioppoli Energy Estimates

This module establishes the 1D ellipticity growth and coercivity bounds, Young's inequality
helpers, the pointwise modifier estimate, the annular Caccioppoli gradient estimate, and the
annular energy growth bound under critical asymptotic growth.

## Main declarations

* `Papers.«arxiv-2610.11369».IsAnisotropicElliptic1D.abs_deriv_le` and
  `Papers.«arxiv-2610.11369».IsAnisotropicElliptic1D.le_deriv_mul_self`: 1D gradient growth and
  coercivity estimates implied by anisotropic power-type second-derivative bounds.
* `Papers.«arxiv-2610.11369».young_rpow_two` and `Papers.«arxiv-2610.11369».young_rpow_eps`:
  weighted Young's inequalities for real powers.
* `Papers.«arxiv-2610.11369».ak_pointwise_bound`: pointwise bound controlling
  `|uk|^{p₀ - 2} |un|² Φ(un)` by `2 (|uk|^{p₀} + |un|^{pₙ})`.
* `Papers.«arxiv-2610.11369».annular_gradient_rpow_bound`: annular Caccioppoli gradient estimate
  for entire solutions of the separated-variable divergence equation.
* `Papers.«arxiv-2610.11369».annular_energy_growth_bound`: annular gradient energy growth bound
  under critical asymptotic growth.

## Source correspondence

* `arXiv:2610.11369` (`Giaquinta.tex:174-205`): Section 2 pointwise bound `(2.7)`
  (`\label{eq:ak_bound}`, `ak_pointwise_bound`).
* `arXiv:2610.11369` (`Giaquinta.tex:210-241`): Section 2 annular Caccioppoli estimate `(2.9)`
  (`annular_gradient_rpow_bound`) and asymptotic annular growth bound
  (`annular_energy_growth_bound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_11369

open Filter _root_.MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

section Ellipticity1D

private lemma IsAnisotropicElliptic1D.contDiff_deriv {p lam Lam : ℝ} {g : ℝ → ℝ}
    (hg : IsAnisotropicElliptic1D p lam Lam g) :
    ContDiff ℝ 1 (deriv g) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp ((isAnisotropicElliptic1D_iff p lam Lam g).mp hg).1).2.2

private lemma IsAnisotropicElliptic1D.deriv_eq_integral {p lam Lam : ℝ} {g : ℝ → ℝ}
    (hg : IsAnisotropicElliptic1D p lam Lam g) (t : ℝ) :
    deriv g t = ∫ s in (0 : ℝ)..t, deriv (deriv g) s := by
  have hspec := (isAnisotropicElliptic1D_iff p lam Lam g).mp hg
  have hcd1 : ContDiff ℝ 1 (deriv g) := hg.contDiff_deriv
  have hdiff : Differentiable ℝ (deriv g) := hcd1.differentiable one_ne_zero
  have hcont2 : Continuous (deriv (deriv g)) :=
    (contDiff_one_iff_deriv.mp hcd1).2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (hdiff s).hasDerivAt) (hcont2.intervalIntegrable 0 t)
  rw [hspec.2.2.2.2.1, sub_zero] at hftc
  exact hftc.symm

private lemma integral_mul_rpow_sub_two {c p r : ℝ} (hp : 2 ≤ p) (_hr : 0 ≤ r) :
    ∫ s in (0 : ℝ)..r, c * s ^ (p - 2) = (c / (p - 1)) * r ^ (p - 1) := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hcont : Continuous fun s : ℝ ↦ c * s ^ (p - 2) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun x : ℝ ↦ (c / (p - 1)) * x ^ (p - 1)) (c * s ^ (p - 2)) s := by
    intro s _
    have h1 := (Real.hasDerivAt_rpow_const (x := s) (p := p - 1) (Or.inr (by linarith))).const_mul
      (c / (p - 1))
    refine h1.congr_deriv ?_
    have hexp : p - 1 - 1 = p - 2 := by ring
    rw [hexp]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 r),
    Real.zero_rpow hp1, mul_zero, sub_zero]

/-- Upper growth bound `|g'(t)| ≤ (Λ / (p - 1)) |t|^{p - 1}` for 1D anisotropic elliptic
densities with `g'(0) = 0`. -/
theorem IsAnisotropicElliptic1D.abs_deriv_le {p lam Lam : ℝ} {g : ℝ → ℝ}
    (hg : IsAnisotropicElliptic1D p lam Lam g) (t : ℝ) :
    |deriv g t| ≤ (Lam / (p - 1)) * |t| ^ (p - 1) := by
  have hspec := (isAnisotropicElliptic1D_iff p lam Lam g).mp hg
  have hp : 2 ≤ p := hspec.2.1
  have hcont2 : Continuous (deriv (deriv g)) :=
    (contDiff_one_iff_deriv.mp hg.contDiff_deriv).2
  rcases le_total 0 t with ht | ht
  · have hnn : 0 ≤ deriv g t := by
      rw [hg.deriv_eq_integral t]
      exact intervalIntegral.integral_nonneg ht fun s _ ↦ hg.second_deriv_nonneg s
    have hint_pos : IntervalIntegrable (fun s : ℝ ↦ Lam * s ^ (p - 2)) volume 0 t :=
      (continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).intervalIntegrable 0 t
    rw [abs_of_nonneg hnn, abs_of_nonneg ht, hg.deriv_eq_integral t,
      ← integral_mul_rpow_sub_two hp ht]
    refine intervalIntegral.integral_mono_on ht (hcont2.intervalIntegrable 0 t) hint_pos
      fun s hs ↦ ?_
    have h1 := (hspec.2.2.2.2.2 s).2
    rwa [abs_of_nonneg hs.1] at h1
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    have hrew : deriv g t = -∫ s in t..(0 : ℝ), deriv (deriv g) s := by
      rw [hg.deriv_eq_integral t, intervalIntegral.integral_symm]
    have hnn : 0 ≤ ∫ s in t..(0 : ℝ), deriv (deriv g) s :=
      intervalIntegral.integral_nonneg ht fun s _ ↦ hg.second_deriv_nonneg s
    have habs : |deriv g t| = ∫ s in t..(0 : ℝ), deriv (deriv g) s := by
      rw [hrew, abs_neg, abs_of_nonneg hnn]
    have hneg_int : ∫ s in (0 : ℝ)..(-t), Lam * s ^ (p - 2) =
        ∫ s in t..(0 : ℝ), Lam * (-s) ^ (p - 2) := by
      have h1 := intervalIntegral.integral_comp_neg (a := t) (b := 0)
        (fun s : ℝ ↦ Lam * s ^ (p - 2))
      simpa using h1.symm
    have hint_neg : IntervalIntegrable (fun s : ℝ ↦ Lam * (-s) ^ (p - 2)) volume t 0 :=
      (continuous_const.mul
        (continuous_neg.rpow_const fun _ ↦ Or.inr (by linarith))).intervalIntegrable t 0
    rw [habs, abs_of_nonpos ht, ← integral_mul_rpow_sub_two hp hnt, hneg_int]
    refine intervalIntegral.integral_mono_on ht (hcont2.intervalIntegrable t 0) hint_neg
      fun s hs ↦ ?_
    have h1 := (hspec.2.2.2.2.2 s).2
    rwa [abs_of_nonpos hs.2] at h1

/-- Coercivity lower bound `(λ / (p - 1)) |t|^p ≤ g'(t) t` for 1D anisotropic elliptic densities
with `g'(0) = 0`. -/
theorem IsAnisotropicElliptic1D.le_deriv_mul_self {p lam Lam : ℝ} {g : ℝ → ℝ}
    (hg : IsAnisotropicElliptic1D p lam Lam g) (t : ℝ) :
    (lam / (p - 1)) * |t| ^ p ≤ deriv g t * t := by
  have hspec := (isAnisotropicElliptic1D_iff p lam Lam g).mp hg
  have hp : 2 ≤ p := hspec.2.1
  have hp_sub : (p - 1) + 1 ≠ 0 := by linarith
  have hcont2 : Continuous (deriv (deriv g)) :=
    (contDiff_one_iff_deriv.mp hg.contDiff_deriv).2
  have hrpow_mul : ∀ r : ℝ, 0 ≤ r → r ^ p = r ^ (p - 1) * r := by
    intro r hr
    have hsplit : p = (p - 1) + 1 := by ring
    conv_lhs => rw [hsplit, Real.rpow_add' hr hp_sub, Real.rpow_one]
  rcases le_total 0 t with ht | ht
  · have hint_pos : IntervalIntegrable (fun s : ℝ ↦ lam * s ^ (p - 2)) volume 0 t :=
      (continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).intervalIntegrable 0 t
    rw [abs_of_nonneg ht, hrpow_mul t ht, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ ht
    rw [← integral_mul_rpow_sub_two hp ht, hg.deriv_eq_integral t]
    refine intervalIntegral.integral_mono_on ht hint_pos (hcont2.intervalIntegrable 0 t)
      fun s hs ↦ ?_
    have h1 := (hspec.2.2.2.2.2 s).1
    rwa [abs_of_nonneg hs.1] at h1
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    have hrew : -deriv g t = ∫ s in t..(0 : ℝ), deriv (deriv g) s := by
      rw [hg.deriv_eq_integral t, intervalIntegral.integral_symm, neg_neg]
    have hprod : deriv g t * t = (-deriv g t) * (-t) := by ring
    have hneg_int : ∫ s in (0 : ℝ)..(-t), lam * s ^ (p - 2) =
        ∫ s in t..(0 : ℝ), lam * (-s) ^ (p - 2) := by
      have h1 := intervalIntegral.integral_comp_neg (a := t) (b := 0)
        (fun s : ℝ ↦ lam * s ^ (p - 2))
      simpa using h1.symm
    have hint_neg : IntervalIntegrable (fun s : ℝ ↦ lam * (-s) ^ (p - 2)) volume t 0 :=
      (continuous_const.mul
        (continuous_neg.rpow_const fun _ ↦ Or.inr (by linarith))).intervalIntegrable t 0
    rw [abs_of_nonpos ht, hrpow_mul (-t) hnt, ← mul_assoc, hprod]
    refine mul_le_mul_of_nonneg_right ?_ hnt
    rw [← integral_mul_rpow_sub_two hp hnt, hneg_int, hrew]
    refine intervalIntegral.integral_mono_on ht hint_neg (hcont2.intervalIntegrable t 0)
      fun s hs ↦ ?_
    have h1 := (hspec.2.2.2.2.2 s).1
    rwa [abs_of_nonpos hs.2] at h1

end Ellipticity1D

section YoungInequalities

/-- Weighted Young inequality `a^{p - 2} b² ≤ a^p + b^p` for `a, b ≥ 0` and `p > 2`. -/
theorem young_rpow_two {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 2 < p) :
    a ^ (p - 2) * b ^ 2 ≤ a ^ p + b ^ p := by
  have hp0 : p ≠ 0 := by linarith
  have hw1 : 0 ≤ (p - 2) / p := div_nonneg (by linarith) (by linarith)
  have hw2 : 0 ≤ 2 / p := div_nonneg (by norm_num) (by linarith)
  have hw : (p - 2) / p + 2 / p = 1 := by field_simp; ring
  have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p) hw
  have h1 : (a ^ p) ^ ((p - 2) / p) = a ^ (p - 2) := by
    rw [← Real.rpow_mul ha, mul_div_cancel₀ _ hp0]
  have h2 : (b ^ p) ^ (2 / p) = b ^ 2 := by
    rw [← Real.rpow_mul hb, mul_div_cancel₀ _ hp0, Real.rpow_two]
  rw [h1, h2] at ham
  have hw1_le : (p - 2) / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hw2_le : 2 / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hap : 0 ≤ a ^ p := Real.rpow_nonneg ha p
  have hbp : 0 ≤ b ^ p := Real.rpow_nonneg hb p
  nlinarith

private lemma young_rpow_eps_uniform {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ (p - 1) * b ≤ ε * a ^ p + C * b ^ p := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hw1 : 0 ≤ (p - 1) / p := div_nonneg (by linarith) (by linarith)
  have hw2 : 0 ≤ 1 / p := div_nonneg zero_le_one (by linarith)
  have hw : (p - 1) / p + 1 / p = 1 := by field_simp; ring
  set δ : ℝ := (ε * p / (p - 1)) ^ (1 / p)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos (mul_pos hε (by linarith)) (by linarith)) _
  have hδ_pow : δ ^ p = ε * p / (p - 1) := by
    dsimp [δ]
    rw [← Real.rpow_mul (div_nonneg (mul_nonneg hε.le (by linarith)) (by linarith)),
      one_div_mul_cancel hp0, Real.rpow_one]
  refine ⟨(1 / p) * (δ ^ (-(p - 1))) ^ p, by positivity, fun {a b} ha hb ↦ ?_⟩
  have hp1_nn : 0 ≤ (δ * a) ^ p := Real.rpow_nonneg (mul_nonneg hδ_pos.le ha) p
  have hp2_nn : 0 ≤ (δ ^ (-(p - 1)) * b) ^ p :=
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hδ_pos.le (-(p - 1))) hb) p
  have ham := Real.geom_mean_le_arith_mean2_weighted
    (p₁ := (δ * a) ^ p) (p₂ := (δ ^ (-(p - 1)) * b) ^ p) hw1 hw2 hp1_nn hp2_nn hw
  have h1 : ((δ * a) ^ p) ^ ((p - 1) / p) = (δ * a) ^ (p - 1) := by
    rw [← Real.rpow_mul (mul_nonneg hδ_pos.le ha), mul_div_cancel₀ _ hp0]
  have h2 : ((δ ^ (-(p - 1)) * b) ^ p) ^ (1 / p) = δ ^ (-(p - 1)) * b := by
    rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hδ_pos.le (-(p - 1))) hb),
      mul_one_div_cancel hp0, Real.rpow_one]
  rw [h1, h2, Real.mul_rpow hδ_pos.le ha,
    Real.mul_rpow (Real.rpow_nonneg hδ_pos.le (-(p - 1))) hb] at ham
  have hcancel : δ ^ (p - 1) * δ ^ (-(p - 1)) = 1 := by
    rw [← Real.rpow_add hδ_pos, add_neg_cancel, Real.rpow_zero]
  have hlhs : δ ^ (p - 1) * a ^ (p - 1) * (δ ^ (-(p - 1)) * b) = a ^ (p - 1) * b := by
    calc δ ^ (p - 1) * a ^ (p - 1) * (δ ^ (-(p - 1)) * b)
        = (δ ^ (p - 1) * δ ^ (-(p - 1))) * (a ^ (p - 1) * b) := by ring
      _ = 1 * (a ^ (p - 1) * b) := by rw [hcancel]
      _ = a ^ (p - 1) * b := one_mul _
  rw [hlhs, Real.mul_rpow hδ_pos.le ha] at ham
  have hcoeff : (p - 1) / p * (δ ^ p * a ^ p) = ε * a ^ p := by
    rw [hδ_pow]
    calc (p - 1) / p * (ε * p / (p - 1) * a ^ p)
        = ((p - 1) / p * (ε * p / (p - 1))) * a ^ p := by ring
      _ = ε * a ^ p := by congr 1; field_simp
  calc a ^ (p - 1) * b
      ≤ (p - 1) / p * (δ ^ p * a ^ p) + 1 / p * ((δ ^ (-(p - 1))) ^ p * b ^ p) := ham
    _ = ε * a ^ p + (1 / p * (δ ^ (-(p - 1))) ^ p) * b ^ p := by
        rw [hcoeff]
        ring

/-- Weighted Young inequality with parameter `ε > 0`: `a^{p - 1} b ≤ ε a^p + C b^p`. -/
theorem young_rpow_eps {a b p ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ a ^ (p - 1) * b ≤ ε * a ^ p + C * b ^ p := by
  obtain ⟨C, hC, hbd⟩ := young_rpow_eps_uniform hp hε
  exact ⟨C, hC, hbd ha hb⟩

end YoungInequalities

section PointwiseBound

/-- Pointwise Young-type bound controlling `|uk|^{p₀ - 2} |un|² Φ(un)` by
`2 (|uk|^{p₀} + |un|^{pₙ})` when `2 ≤ p₀ ≤ pₙ ≤ (m + 1) p₀`. -/
theorem ak_pointwise_bound {p₀ pₙ : ℝ} (hp₀ : 2 ≤ p₀) (hp_le : p₀ ≤ pₙ)
    {m : ℕ} (hm : pₙ ≤ ((m : ℝ) + 1) * p₀) {Φ : ℝ → ℝ} (hΦ : IsCutoffPowPhi m Φ)
    (uk un : ℝ) :
    |uk| ^ (p₀ - 2) * |un| ^ 2 * Φ un ≤ 2 * (|uk| ^ p₀ + |un| ^ pₙ) := by
  have huk_p0 : 0 ≤ |uk| ^ p₀ := Real.rpow_nonneg (abs_nonneg uk) p₀
  have hun_pn : 0 ≤ |un| ^ pₙ := Real.rpow_nonneg (abs_nonneg un) pₙ
  have hpn_pos : 0 < pₙ := by linarith
  by_cases hun1 : |un| ≤ 1
  · have hΦ_spec := ((isCutoffPowPhi_iff m Φ).mp hΦ).2.1
    have hΦ_eq : Φ un = |un| ^ (2 * m) := by
      rw [hΦ_spec un (abs_le.mp hun1), pow_mul, ← sq_abs, ← pow_mul]
    rw [hΦ_eq]
    have hun_pow : |un| ^ 2 * |un| ^ (2 * m) = (|un| ^ (m + 1)) ^ 2 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    rcases eq_or_lt_of_le hp₀ with rfl | hp₀_gt
    · simp only [sub_self, Real.rpow_zero, one_mul]
      rw [hun_pow, ← pow_mul, ← Real.rpow_natCast]
      have hexp : pₙ ≤ ((m + 1) * 2 : ℕ) := by push_cast; linarith
      have hle : |un| ^ (((m + 1) * 2 : ℕ) : ℝ) ≤ |un| ^ pₙ := by
        rcases eq_or_lt_of_le (abs_nonneg un) with hun0 | hun_pos
        · rw [← hun0, Real.zero_rpow (by positivity), Real.zero_rpow hpn_pos.ne']
        · exact Real.rpow_le_rpow_of_exponent_ge hun_pos hun1 hexp
      linarith
    · rw [mul_assoc, hun_pow]
      have hy := young_rpow_two (abs_nonneg uk) (pow_nonneg (abs_nonneg un) (m + 1)) hp₀_gt
      have hpow_un : (|un| ^ (m + 1)) ^ p₀ = |un| ^ (((m + 1 : ℕ) : ℝ) * p₀) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg un)]
      rw [hpow_un] at hy
      have hexp : pₙ ≤ ((m + 1 : ℕ) : ℝ) * p₀ := by push_cast; linarith
      have hle : |un| ^ (((m + 1 : ℕ) : ℝ) * p₀) ≤ |un| ^ pₙ := by
        rcases eq_or_lt_of_le (abs_nonneg un) with hun0 | hun_pos
        · rw [← hun0, Real.zero_rpow (by positivity), Real.zero_rpow hpn_pos.ne']
        · exact Real.rpow_le_rpow_of_exponent_ge hun_pos hun1 hexp
      linarith
  · push Not at hun1
    have hΦ2 : Φ un ≤ 2 := hΦ.le_two un
    have hpre : 0 ≤ |uk| ^ (p₀ - 2) * |un| ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg uk) _) (sq_nonneg _)
    have hstep1 : |uk| ^ (p₀ - 2) * |un| ^ 2 * Φ un ≤ 2 * (|uk| ^ (p₀ - 2) * |un| ^ 2) := by
      nlinarith
    rcases eq_or_lt_of_le hp₀ with rfl | hp₀_gt
    · simp only [sub_self, Real.rpow_zero, one_mul] at hstep1 ⊢
      have hle : |un| ^ (2 : ℝ) ≤ |un| ^ pₙ :=
        Real.rpow_le_rpow_of_exponent_le hun1.le hp_le
      rw [Real.rpow_two] at hle
      linarith
    · have hy := young_rpow_two (abs_nonneg uk) (abs_nonneg un) hp₀_gt
      have hle : |un| ^ p₀ ≤ |un| ^ pₙ :=
        Real.rpow_le_rpow_of_exponent_le hun1.le hp_le
      linarith

end PointwiseBound

section AnnularCaccioppoli

private lemma hasCompactSupport_pow {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : HasCompactSupport f) {k : ℕ} (hk : k ≠ 0) :
    HasCompactSupport (fun x ↦ f x ^ k) :=
  hf.mono' fun x hx ↦ subset_closure (by
    simp only [Function.mem_support, ne_eq, pow_eq_zero_iff hk] at hx ⊢
    exact hx)

private lemma integral_sum_univ {n : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hg : ∀ i : Fin n, Integrable (g i)) :
    ∫ x, ∑ i : Fin n, g i x = ∑ i : Fin n, ∫ x, g i x := by
  have hints : ∀ s : Finset (Fin n), Integrable (fun x ↦ ∑ i ∈ s, g i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b t hb iht =>
      have hfun2 : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ insert b t, g i x) =
          fun x ↦ g b x + ∑ i ∈ t, g i x := by
        ext x
        exact Finset.sum_insert hb
      rw [hfun2]
      exact (hg b).add iht
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ insert a s, g i x) =
        fun x ↦ g a x + ∑ i ∈ s, g i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun, integral_add (hg a) (hints s), Finset.sum_insert ha, ih]

private lemma integral_partialDeriv_mul_eq_neg {n : ℕ} (i : Fin n)
    {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) :
    ∫ x, partialDeriv n i g x * h x = -∫ x, g x * partialDeriv n i h x := by
  let e := EuclideanSpace.single i (1 : ℝ)
  have hprod_cd : ContDiff ℝ 1 (fun x ↦ g x * h x) := hg.mul hh
  have hprod_supp : HasCompactSupport (fun x ↦ g x * h x) := hsupp.mul_left
  have hzero : ∫ x, fderiv ℝ (fun y ↦ g y * h y) x e = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hprod_cd hprod_supp e
  have hleib : ∀ x, fderiv ℝ (fun y ↦ g y * h y) x e =
      g x * partialDeriv n i h x + partialDeriv n i g x * h x := by
    intro x
    have hdg : HasFDerivAt g (fderiv ℝ g x) x := ((hg.differentiable one_ne_zero) x).hasFDerivAt
    have hdh : HasFDerivAt h (fderiv ℝ h x) x := ((hh.differentiable one_ne_zero) x).hasFDerivAt
    have hprod_fun : (fun y ↦ g y * h y) = g * h := rfl
    rw [hprod_fun, (hdg.mul hdh).fderiv, partialDeriv_def, partialDeriv_def]
    simp only [add_apply, smul_apply, smul_eq_mul, e]
    ring
  have hint1 : Integrable (fun x ↦ g x * partialDeriv n i h x) :=
    (hg.continuous.mul
      (contDiff_partialDeriv n i (m := 0) hh).continuous).integrable_of_hasCompactSupport
      ((hsupp.fderiv_apply (𝕜 := ℝ) e).mul_left)
  have hint2 : Integrable (fun x ↦ partialDeriv n i g x * h x) :=
    ((contDiff_partialDeriv n i (m := 0) hg).continuous.mul
      hh.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  simp_rw [hleib] at hzero
  rw [integral_add hint1 hint2] at hzero
  linarith

private lemma abs_partialDeriv_le_norm_gradient {n : ℕ} (i : Fin n)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |partialDeriv n i η x| ≤ ‖∇ η x‖ := by
  rw [← inner_gradient_single]
  calc |⟪∇ η x, EuclideanSpace.single i 1⟫_ℝ|
      ≤ ‖∇ η x‖ * ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ :=
        abs_real_inner_le_norm _ _
    _ = ‖∇ η x‖ * 1 := by simp [PiLp.norm_single]
    _ = ‖∇ η x‖ := mul_one _

/-- Annular Caccioppoli gradient estimate for entire `C²` solutions of the separated-variable
divergence equation under anisotropic ellipticity. -/
theorem annular_gradient_rpow_bound {n : ℕ} {p lam Lam : Fin n → ℝ} {f : Fin n → ℝ → ℝ}
    (hf : IsAnisotropicElliptic n p lam Lam f) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsEntireSeparableSolution n f u) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 < R →
      ∀ {η : EuclideanSpace ℝ (Fin n) → ℝ},
        ContDiff ℝ 1 η → HasCompactSupport η → (∀ x, η x ∈ Set.Icc 0 1) →
        (∀ x, ‖∇ η x‖ ≤ c₁ / R) →
        (∃ l : ℕ, 1 ≤ l ∧
          ∫ x in tsupport η, η x ^ (2 * l) * ∑ i : Fin n, |partialDeriv n i u x| ^ p i ≤
            C * ∑ i : Fin n, R ^ (-p i) * ∫ x in tsupport (∇ η), |u x| ^ p i) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ ⟨1, le_rfl, ?_⟩⟩
    simp
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have hfi : ∀ i : Fin n, IsAnisotropicElliptic1D (p i) (lam i) (Lam i) (f i) :=
    (isAnisotropicElliptic_iff n p lam Lam f).mp hf
  have hfis : ∀ i : Fin n, ContDiff ℝ 2 (f i) ∧ 2 ≤ p i ∧ 0 < lam i ∧ lam i ≤ Lam i ∧
      deriv (f i) 0 = 0 ∧ ∀ t : ℝ, lam i * |t| ^ (p i - 2) ≤ deriv (deriv (f i)) t ∧
        deriv (deriv (f i)) t ≤ Lam i * |t| ^ (p i - 2) :=
    fun i ↦ (isAnisotropicElliptic1D_iff (p i) (lam i) (Lam i) (f i)).mp (hfi i)
  have hus : ContDiff ℝ 2 u ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin n, partialDeriv n i (fun y ↦ deriv (f i) (partialDeriv n i u y)) x = 0 :=
    (isEntireSeparableSolution_iff n f u).mp hu
  let l : ℕ := (Finset.univ.sup fun i : Fin n ↦ Nat.ceil (p i)) + 1
  have hl1 : 1 ≤ l := Nat.le_add_left 1 _
  have hl_bound : ∀ i : Fin n, p i ≤ 2 * (l : ℝ) := by
    intro i
    have hceil : p i ≤ (Nat.ceil (p i) : ℝ) := Nat.le_ceil (p i)
    have hsup : Nat.ceil (p i) ≤ l :=
      (Finset.le_sup (f := fun j : Fin n ↦ Nat.ceil (p j)) (Finset.mem_univ i)).trans
        (Nat.le_add_right _ 1)
    have hsup_r : (Nat.ceil (p i) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hsup
    linarith
  let lam₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦ lam i / (p i - 1)
  have hlam₀_pos : 0 < lam₀ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact div_pos (hfis i).2.2.1 (by linarith [(hfis i).2.1])
  let K : Fin n → ℝ := fun i ↦ (2 * (l : ℝ)) * (Lam i / (p i - 1)) * c₁
  have hK_pos : ∀ i : Fin n, 0 < K i := by
    intro i
    have hl_pos : (0 : ℝ) < 2 * (l : ℝ) := by positivity
    have hLam_pos : 0 < Lam i := lt_of_lt_of_le (hfis i).2.2.1 (hfis i).2.2.2.1
    exact mul_pos (mul_pos hl_pos (div_pos hLam_pos (by linarith [(hfis i).2.1]))) hc₁
  choose C_y hC_y_nn hC_y using fun i : Fin n ↦
    young_rpow_eps_uniform (p := p i) (ε := lam₀ / (2 * K i))
      (by linarith [(hfis i).2.1]) (div_pos hlam₀_pos (mul_pos two_pos (hK_pos i)))
  let C_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ K i * C_y i
  have hC_max_nn : 0 ≤ C_max := by
    obtain ⟨i₀⟩ := hne
    exact (mul_nonneg (hK_pos i₀).le (hC_y_nn i₀)).trans
      (Finset.le_sup' (fun i : Fin n ↦ K i * C_y i) (Finset.mem_univ i₀))
  refine ⟨2 * (C_max + 1) / lam₀, by positivity, fun {R} hR {η} hη_cd hη_supp hη_rng hη_grad ↦ ?_⟩
  refine ⟨l, hl1, ?_⟩
  have hu1 : ContDiff ℝ 1 u := hus.1.of_le (by norm_num)
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ η x ^ (2 * l) * u x
  have hφ_cd : ContDiff ℝ 1 φ := (hη_cd.pow (2 * l)).mul hu1
  have hφ_supp : HasCompactSupport φ :=
    (hasCompactSupport_pow hη_supp (by omega : 2 * l ≠ 0)).mul_right
  have hg_cd : ∀ i : Fin n, ContDiff ℝ 1 (fun x ↦ deriv (f i) (partialDeriv n i u x)) := by
    intro i
    exact ((contDiff_succ_iff_deriv (n := 1)).mp (hfis i).1).2.2.comp
      (contDiff_partialDeriv n i (m := 1) hus.1)
  have hweak : ∑ i : Fin n,
      ∫ x, deriv (f i) (partialDeriv n i u x) * partialDeriv n i φ x = 0 := by
    have hsum0 : ∑ i : Fin n,
        ∫ x, partialDeriv n i (fun y ↦ deriv (f i) (partialDeriv n i u y)) x * φ x = 0 := by
      have hint_term : ∀ i : Fin n, Integrable
          (fun x ↦ partialDeriv n i (fun y ↦ deriv (f i) (partialDeriv n i u y)) x * φ x) := by
        intro i
        exact ((contDiff_partialDeriv n i (m := 0) (hg_cd i)).continuous.mul
          hφ_cd.continuous).integrable_of_hasCompactSupport hφ_supp.mul_left
      rw [← integral_sum_univ _ hint_term]
      have hpt : ∀ x, ∑ i : Fin n,
          partialDeriv n i (fun y ↦ deriv (f i) (partialDeriv n i u y)) x * φ x = 0 := by
        intro x
        rw [← Finset.sum_mul, hus.2 x, zero_mul]
      simp [hpt]
    have hibp : ∀ i : Fin n,
        ∫ x, partialDeriv n i (fun y ↦ deriv (f i) (partialDeriv n i u y)) x * φ x =
          -∫ x, deriv (f i) (partialDeriv n i u x) * partialDeriv n i φ x :=
      fun i ↦ integral_partialDeriv_mul_eq_neg i (hg_cd i) hφ_cd hφ_supp
    simp_rw [hibp, Finset.sum_neg_distrib, neg_eq_zero] at hsum0
    exact hsum0
  have hφ_deriv : ∀ i : Fin n, ∀ x,
      partialDeriv n i φ x = η x ^ (2 * l) * partialDeriv n i u x +
        (2 * (l : ℝ)) * η x ^ (2 * l - 1) * partialDeriv n i η x * u x := by
    intro i x
    have hd_pow : HasFDerivAt (fun y ↦ η y ^ (2 * l))
        ((((2 * l : ℕ) : ℝ) * η x ^ (2 * l - 1)) • fderiv ℝ η x) x := by
      have h1 := ((hasDerivAt_pow (2 * l) (η x)).hasFDerivAt).comp x
        (((hη_cd.differentiable one_ne_zero) x).hasFDerivAt)
      refine h1.congr_fderiv ?_
      ext v
      simp [smul_eq_mul, mul_comm]
    have hdu : HasFDerivAt u (fderiv ℝ u x) x := ((hu1.differentiable one_ne_zero) x).hasFDerivAt
    have hprod : φ = (fun y ↦ η y ^ (2 * l)) * u := rfl
    rw [partialDeriv_def, hprod, (hd_pow.mul hdu).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv_def, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hsplit_eq : ∑ i : Fin n,
      ∫ x, η x ^ (2 * l) * (deriv (f i) (partialDeriv n i u x) * partialDeriv n i u x) =
    -∑ i : Fin n, ∫ x, (2 * (l : ℝ)) * η x ^ (2 * l - 1) *
      deriv (f i) (partialDeriv n i u x) * partialDeriv n i η x * u x := by
    have h1 : ∀ i : Fin n,
        ∫ x, deriv (f i) (partialDeriv n i u x) * partialDeriv n i φ x =
          (∫ x, η x ^ (2 * l) * (deriv (f i) (partialDeriv n i u x) * partialDeriv n i u x)) +
          (∫ x, (2 * (l : ℝ)) * η x ^ (2 * l - 1) *
            deriv (f i) (partialDeriv n i u x) * partialDeriv n i η x * u x) := by
      intro i
      have hpt : ∀ x, deriv (f i) (partialDeriv n i u x) * partialDeriv n i φ x =
          η x ^ (2 * l) * (deriv (f i) (partialDeriv n i u x) * partialDeriv n i u x) +
          (2 * (l : ℝ)) * η x ^ (2 * l - 1) *
            deriv (f i) (partialDeriv n i u x) * partialDeriv n i η x * u x := by
        intro x
        rw [hφ_deriv i x]
        ring
      have hintA : Integrable (fun x ↦ η x ^ (2 * l) *
          (deriv (f i) (partialDeriv n i u x) * partialDeriv n i u x)) :=
        (((hη_cd.continuous.pow (2 * l)).mul ((hg_cd i).continuous.mul
          (contDiff_partialDeriv n i (m := 0) hu1).continuous))).integrable_of_hasCompactSupport
          (hasCompactSupport_pow hη_supp (by omega : 2 * l ≠ 0)).mul_right
      have hintB : Integrable (fun x ↦ (2 * (l : ℝ)) * η x ^ (2 * l - 1) *
          deriv (f i) (partialDeriv n i u x) * partialDeriv n i η x * u x) := by
        have hcontB : Continuous fun x ↦ (2 * (l : ℝ)) * η x ^ (2 * l - 1) *
            deriv (f i) (partialDeriv n i u x) * partialDeriv n i η x * u x :=
          ((((continuous_const.mul (hη_cd.continuous.pow (2 * l - 1))).mul (hg_cd i).continuous).mul
            (contDiff_partialDeriv n i (m := 0) hη_cd).continuous).mul hu1.continuous)
        have hsuppB : HasCompactSupport fun x ↦ (2 * (l : ℝ)) * η x ^ (2 * l - 1) *
            deriv (f i) (partialDeriv n i u x) * partialDeriv n i η x * u x :=
          ((hη_supp.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))).mul_left).mul_right
        exact hcontB.integrable_of_hasCompactSupport hsuppB
      simp_rw [hpt]
      exact integral_add hintA hintB
    simp_rw [h1, Finset.sum_add_distrib] at hweak
    linarith
  let S : ℝ := ∑ i : Fin n, ∫ x, η x ^ (2 * l) * |partialDeriv n i u x| ^ p i
  have hlhs_le : lam₀ * S ≤ ∑ i : Fin n,
      ∫ x, η x ^ (2 * l) * (deriv (f i) (partialDeriv n i u x) * partialDeriv n i u x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← integral_const_mul]
    have hintL : Integrable (fun x ↦ lam₀ * (η x ^ (2 * l) * |partialDeriv n i u x| ^ p i)) :=
      (continuous_const.mul ((hη_cd.continuous.pow (2 * l)).mul
        ((contDiff_partialDeriv n i (m := 0) hu1).continuous.abs.rpow_const fun _ ↦
          Or.inr (by linarith [(hfis i).2.1])))).integrable_of_hasCompactSupport
        ((hasCompactSupport_pow hη_supp (by omega : 2 * l ≠ 0)).mul_right.mul_left)
    have hintR : Integrable (fun x ↦ η x ^ (2 * l) *
        (deriv (f i) (partialDeriv n i u x) * partialDeriv n i u x)) :=
      (((hη_cd.continuous.pow (2 * l)).mul ((hg_cd i).continuous.mul
        (contDiff_partialDeriv n i (m := 0) hu1).continuous))).integrable_of_hasCompactSupport
        (hasCompactSupport_pow hη_supp (by omega : 2 * l ≠ 0)).mul_right
    refine integral_mono hintL hintR fun x ↦ ?_
    have hη_nn : 0 ≤ η x ^ (2 * l) := pow_nonneg (hη_rng x).1 _
    have hcoerc := (hfi i).le_deriv_mul_self (partialDeriv n i u x)
    have hlam : lam₀ ≤ lam i / (p i - 1) := Finset.inf'_le _ (Finset.mem_univ i)
    have hrpow_nn : 0 ≤ |partialDeriv n i u x| ^ p i := Real.rpow_nonneg (abs_nonneg _) _
    calc lam₀ * (η x ^ (2 * l) * |partialDeriv n i u x| ^ p i)
        = η x ^ (2 * l) * (lam₀ * |partialDeriv n i u x| ^ p i) := by ring
      _ ≤ η x ^ (2 * l) * ((lam i / (p i - 1)) * |partialDeriv n i u x| ^ p i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlam hrpow_nn) hη_nn
      _ ≤ η x ^ (2 * l) * (deriv (f i) (partialDeriv n i u x) * partialDeriv n i u x) :=
          mul_le_mul_of_nonneg_left hcoerc hη_nn
  let χ : EuclideanSpace ℝ (Fin n) → ℝ := (tsupport (∇ η)).indicator 1
  have hgrad_cpt : IsCompact (tsupport (∇ η)) := by
    have hsub : tsupport (∇ η) ⊆ tsupport η :=
      (closure_mono fun x hx ↦ by
        simp only [Function.mem_support, ne_eq, TauCeti.gradient_eq_zero_iff] at hx
        exact hx).trans (tsupport_fderiv_subset ℝ)
    exact hη_supp.of_isClosed_subset (isClosed_tsupport (∇ η)) hsub
  have hrhs_le : (-∑ i : Fin n, ∫ x, (2 * (l : ℝ)) * η x ^ (2 * l - 1) *
      deriv (f i) (partialDeriv n i u x) * partialDeriv n i η x * u x) ≤
    (lam₀ / 2) * S + C_max * ∑ i : Fin n, R ^ (-p i) * ∫ x in tsupport (∇ η), |u x| ^ p i := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpi2 : 2 ≤ p i := (hfis i).2.1
    have hpi1 : 0 < p i - 1 := by linarith
    have hexp_ge : 2 * (l : ℝ) ≤ (2 * (l : ℝ) - 1) * (p i / (p i - 1)) := by
      rw [← mul_div_assoc, le_div_iff₀ hpi1]
      nlinarith [hl_bound i]
    have hexp_pos : 0 < (2 * (l : ℝ) - 1) * (p i / (p i - 1)) := by
      have : (0 : ℝ) < 2 * (l : ℝ) := by positivity
      linarith
    have hint1 : Integrable (fun x ↦ -((2 * (l : ℝ)) * η x ^ (2 * l - 1) *
        deriv (f i) (partialDeriv n i u x) * partialDeriv n i η x * u x)) := by
      have hcontB : Continuous fun x ↦ (2 * (l : ℝ)) * η x ^ (2 * l - 1) *
          deriv (f i) (partialDeriv n i u x) * partialDeriv n i η x * u x :=
        ((((continuous_const.mul (hη_cd.continuous.pow (2 * l - 1))).mul (hg_cd i).continuous).mul
          (contDiff_partialDeriv n i (m := 0) hη_cd).continuous).mul hu1.continuous)
      have hsuppB : HasCompactSupport fun x ↦ (2 * (l : ℝ)) * η x ^ (2 * l - 1) *
          deriv (f i) (partialDeriv n i u x) * partialDeriv n i η x * u x :=
        ((hη_supp.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))).mul_left).mul_right
      exact hcontB.integrable_of_hasCompactSupport hsuppB |>.neg
    have hint_u : Integrable (fun x ↦ χ x * |u x| ^ p i) := by
      have hcont_u : Continuous fun x ↦ |u x| ^ p i :=
        hu1.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)
      have heq_ind : (fun x ↦ χ x * |u x| ^ p i) =
          (tsupport (∇ η)).indicator (fun x ↦ |u x| ^ p i) := by
        ext x
        by_cases hx : x ∈ tsupport (∇ η) <;> simp [χ, hx]
      rw [heq_ind]
      exact (hcont_u.continuousOn.integrableOn_compact hgrad_cpt).integrable_indicator
        (isClosed_tsupport (∇ η)).measurableSet
    have hint_L :
        Integrable (fun x ↦ (lam₀ / 2) * (η x ^ (2 * l) * |partialDeriv n i u x| ^ p i)) :=
      (continuous_const.mul ((hη_cd.continuous.pow (2 * l)).mul
        ((contDiff_partialDeriv n i (m := 0) hu1).continuous.abs.rpow_const fun _ ↦
          Or.inr (by linarith)))).integrable_of_hasCompactSupport
        ((hasCompactSupport_pow hη_supp (by omega : 2 * l ≠ 0)).mul_right.mul_left)
    have hint_R : Integrable (fun x ↦ (K i * C_y i) * R ^ (-p i) * (χ x * |u x| ^ p i)) :=
      hint_u.const_mul _
    have hpt_bound : ∀ x, -((2 * (l : ℝ)) * η x ^ (2 * l - 1) *
        deriv (f i) (partialDeriv n i u x) * partialDeriv n i η x * u x) ≤
      (lam₀ / 2) * (η x ^ (2 * l) * |partialDeriv n i u x| ^ p i) +
        (K i * C_y i) * R ^ (-p i) * (χ x * |u x| ^ p i) := by
      intro x
      have hη0 : 0 ≤ η x := (hη_rng x).1
      have hη1 : η x ≤ 1 := (hη_rng x).2
      have hgrad_pt : |partialDeriv n i η x| ≤ (c₁ / R) * χ x := by
        by_cases hx : x ∈ tsupport (∇ η)
        · simp only [χ, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
          exact (abs_partialDeriv_le_norm_gradient i η x).trans (hη_grad x)
        · have h0 : ∇ η x = 0 := image_eq_zero_of_notMem_tsupport hx
          simp [χ, Set.indicator_of_notMem hx, ← gradient_apply_coord, h0]
      have hderiv_f := (hfi i).abs_deriv_le (partialDeriv n i u x)
      have hLam_nn : 0 ≤ Lam i := le_trans (hfis i).2.2.1.le (hfis i).2.2.2.1
      have habs_step : -((2 * (l : ℝ)) * η x ^ (2 * l - 1) *
          deriv (f i) (partialDeriv n i u x) * partialDeriv n i η x * u x) ≤
        K i * ((η x ^ (2 * l - 1) * |partialDeriv n i u x| ^ (p i - 1)) *
          ((1 / R) * (χ x * |u x|))) := by
        calc -((2 * (l : ℝ)) * η x ^ (2 * l - 1) *
              deriv (f i) (partialDeriv n i u x) * partialDeriv n i η x * u x)
            ≤ |(2 * (l : ℝ)) * η x ^ (2 * l - 1) *
                deriv (f i) (partialDeriv n i u x) * partialDeriv n i η x * u x| := neg_le_abs _
          _ = (2 * (l : ℝ)) * η x ^ (2 * l - 1) * |deriv (f i) (partialDeriv n i u x)| *
                |partialDeriv n i η x| * |u x| := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
                abs_of_nonneg (pow_nonneg hη0 _)]
          _ ≤ (2 * (l : ℝ)) * η x ^ (2 * l - 1) *
                ((Lam i / (p i - 1)) * |partialDeriv n i u x| ^ (p i - 1)) *
                ((c₁ / R) * χ x) * |u x| := by
              gcongr
          _ = K i * ((η x ^ (2 * l - 1) * |partialDeriv n i u x| ^ (p i - 1)) *
                ((1 / R) * (χ x * |u x|))) := by
              dsimp [K]
              ring
      set a : ℝ := η x ^ ((2 * (l : ℝ) - 1) / (p i - 1)) * |partialDeriv n i u x|
      set b : ℝ := (1 / R) * (χ x * |u x|)
      have ha_nn : 0 ≤ a := mul_nonneg (Real.rpow_nonneg hη0 _) (abs_nonneg _)
      have hb_nn : 0 ≤ b := by
        have hχ_nn : 0 ≤ χ x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
        positivity
      have ha_pow1 : a ^ (p i - 1) = η x ^ (2 * l - 1) * |partialDeriv n i u x| ^ (p i - 1) := by
        dsimp [a]
        rw [Real.mul_rpow (Real.rpow_nonneg hη0 _) (abs_nonneg _), ← Real.rpow_mul hη0,
          div_mul_cancel₀ _ hpi1.ne', ← Real.rpow_natCast]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * l), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have ha_pow2 : a ^ p i ≤ η x ^ (2 * l) * |partialDeriv n i u x| ^ p i := by
        dsimp [a]
        rw [Real.mul_rpow (Real.rpow_nonneg hη0 _) (abs_nonneg _), ← Real.rpow_mul hη0]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
        have h_rpow_le : η x ^ ((2 * (l : ℝ) - 1) * (p i / (p i - 1))) ≤ η x ^ (2 * (l : ℝ)) := by
          rcases eq_or_lt_of_le hη0 with h0 | hpos
          · rw [← h0, Real.zero_rpow hexp_pos.ne', Real.zero_rpow (by positivity)]
          · exact Real.rpow_le_rpow_of_exponent_ge hpos hη1 hexp_ge
        rw [← mul_div_assoc] at h_rpow_le
        rw [div_mul_eq_mul_div]
        calc η x ^ ((2 * (l : ℝ) - 1) * p i / (p i - 1))
            ≤ η x ^ (2 * (l : ℝ)) := h_rpow_le
          _ = η x ^ (2 * l) := by rw [← Real.rpow_natCast]; push_cast; rfl
      have hb_pow : b ^ p i = R ^ (-p i) * (χ x * |u x| ^ p i) := by
        dsimp [b]
        have hχ_nn : 0 ≤ χ x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
        rw [Real.mul_rpow (by positivity) (mul_nonneg hχ_nn (abs_nonneg _)),
          Real.mul_rpow hχ_nn (abs_nonneg _), one_div, Real.inv_rpow hR.le,
          ← Real.rpow_neg hR.le]
        have hχ_pow : χ x ^ p i = χ x := by
          by_cases hx : x ∈ tsupport (∇ η)
          · simp [χ, hx, Real.one_rpow]
          · simp [χ, hx, Real.zero_rpow (by linarith : p i ≠ 0)]
        rw [hχ_pow]
      have hy := hC_y i ha_nn hb_nn
      rw [ha_pow1] at hy
      have hK_step : K i * ((η x ^ (2 * l - 1) * |partialDeriv n i u x| ^ (p i - 1)) * b) ≤
          (lam₀ / 2) * (η x ^ (2 * l) * |partialDeriv n i u x| ^ p i) +
            (K i * C_y i) * R ^ (-p i) * (χ x * |u x| ^ p i) := by
        have hmul := mul_le_mul_of_nonneg_left hy (hK_pos i).le
        have hcancel : K i * (lam₀ / (2 * K i)) = lam₀ / 2 := by
          have hKi_ne : K i ≠ 0 := (hK_pos i).ne'
          field_simp
        have hKiCy_nn : 0 ≤ K i * C_y i := mul_nonneg (hK_pos i).le (hC_y_nn i)
        calc K i * ((η x ^ (2 * l - 1) * |partialDeriv n i u x| ^ (p i - 1)) * b)
            ≤ K i * ((lam₀ / (2 * K i)) * a ^ p i + C_y i * b ^ p i) := hmul
          _ = (K i * (lam₀ / (2 * K i))) * a ^ p i + (K i * C_y i) * b ^ p i := by ring
          _ = (lam₀ / 2) * a ^ p i + (K i * C_y i) * b ^ p i := by rw [hcancel]
          _ ≤ (lam₀ / 2) * (η x ^ (2 * l) * |partialDeriv n i u x| ^ p i) +
                (K i * C_y i) * (R ^ (-p i) * (χ x * |u x| ^ p i)) := by
              rw [hb_pow]
              gcongr
          _ = (lam₀ / 2) * (η x ^ (2 * l) * |partialDeriv n i u x| ^ p i) +
                (K i * C_y i) * R ^ (-p i) * (χ x * |u x| ^ p i) := by ring
      exact habs_step.trans hK_step
    have hint_mono : ∫ x, -((2 * (l : ℝ)) * η x ^ (2 * l - 1) *
        deriv (f i) (partialDeriv n i u x) * partialDeriv n i η x * u x) ≤
      ∫ x, ((fun y ↦ (lam₀ / 2) * (η y ^ (2 * l) * |partialDeriv n i u y| ^ p i)) +
        (fun y ↦ (K i * C_y i) * R ^ (-p i) * (χ y * |u y| ^ p i))) x :=
      integral_mono hint1 (hint_L.add hint_R) hpt_bound
    simp only [Pi.add_apply] at hint_mono
    rw [integral_neg, integral_add hint_L hint_R, integral_const_mul,
      integral_const_mul] at hint_mono
    have hind_int : ∫ x, χ x * |u x| ^ p i = ∫ x in tsupport (∇ η), |u x| ^ p i := by
      have heq_ind : (fun x ↦ χ x * |u x| ^ p i) =
          (tsupport (∇ η)).indicator (fun x ↦ |u x| ^ p i) := by
        ext x
        by_cases hx : x ∈ tsupport (∇ η) <;> simp [χ, hx]
      rw [heq_ind, integral_indicator (isClosed_tsupport (∇ η)).measurableSet]
    rw [hind_int] at hint_mono
    have hCi : K i * C_y i ≤ C_max :=
      Finset.le_sup' (fun j : Fin n ↦ K j * C_y j) (Finset.mem_univ i)
    have hrest_nn : 0 ≤ R ^ (-p i) * ∫ x in tsupport (∇ η), |u x| ^ p i :=
      mul_nonneg (Real.rpow_nonneg hR.le _)
        (setIntegral_nonneg (isClosed_tsupport (∇ η)).measurableSet
          fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hmul_c : (K i * C_y i) * R ^ (-p i) * ∫ x in tsupport (∇ η), |u x| ^ p i ≤
        C_max * (R ^ (-p i) * ∫ x in tsupport (∇ η), |u x| ^ p i) := by
      calc (K i * C_y i) * R ^ (-p i) * ∫ x in tsupport (∇ η), |u x| ^ p i
          = (K i * C_y i) * (R ^ (-p i) * ∫ x in tsupport (∇ η), |u x| ^ p i) := by ring
        _ ≤ C_max * (R ^ (-p i) * ∫ x in tsupport (∇ η), |u x| ^ p i) :=
            mul_le_mul_of_nonneg_right hCi hrest_nn
    linarith
  have hS_eq :
      ∫ x in tsupport η, η x ^ (2 * l) * ∑ i : Fin n, |partialDeriv n i u x| ^ p i = S := by
    have hset : ∫ x in tsupport η, η x ^ (2 * l) * ∑ i : Fin n, |partialDeriv n i u x| ^ p i =
        ∫ x, η x ^ (2 * l) * ∑ i : Fin n, |partialDeriv n i u x| ^ p i := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      rw [image_eq_zero_of_notMem_tsupport hx, zero_pow (by omega : 2 * l ≠ 0), zero_mul]
    rw [hset]
    have hint_sum : ∀ i : Fin n,
        Integrable (fun x ↦ η x ^ (2 * l) * |partialDeriv n i u x| ^ p i) := by
      intro i
      exact ((hη_cd.continuous.pow (2 * l)).mul
        ((contDiff_partialDeriv n i (m := 0) hu1).continuous.abs.rpow_const fun _ ↦
          Or.inr (by linarith [(hfis i).2.1]))).integrable_of_hasCompactSupport
        ((hasCompactSupport_pow hη_supp (by omega : 2 * l ≠ 0)).mul_right)
    simp_rw [Finset.mul_sum]
    exact integral_sum_univ _ hint_sum
  have hS_bound : (lam₀ / 2) * S ≤
      C_max * ∑ i : Fin n, R ^ (-p i) * ∫ x in tsupport (∇ η), |u x| ^ p i := by
    linarith [hlhs_le, hsplit_eq, hrhs_le]
  have hsum_nn : 0 ≤ ∑ i : Fin n, R ^ (-p i) * ∫ x in tsupport (∇ η), |u x| ^ p i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg hR.le _)
      (setIntegral_nonneg (isClosed_tsupport (∇ η)).measurableSet fun x _ ↦
        Real.rpow_nonneg (abs_nonneg _) _)
  rw [hS_eq, div_mul_eq_mul_div, le_div_iff₀ hlam₀_pos]
  nlinarith

end AnnularCaccioppoli

section AnnularEnergyGrowth

/-- Annular gradient energy growth bound under critical asymptotic growth
`limsup_{|x| → ∞} |u(x)| / |x|^β < ∞` with exponent `β = (p_min + 2 - n) / p_min`. -/
theorem annular_energy_growth_bound {n : ℕ} (hn : 1 ≤ n) {p lam Lam : Fin n → ℝ}
    {f : Fin n → ℝ → ℝ} (hf : IsAnisotropicElliptic n p lam Lam f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireSeparableSolution n f u)
    (hgrowth : HasGrowthAtInfty n u (criticalGrowthExp n hn p)) :
    ∃ R₀ > 0, ∃ C > 0, ∀ {R : ℝ}, R₀ ≤ R →
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ Metric.ball 0 R,
        ∑ i : Fin n, |partialDeriv n i u x| ^ p i ≤
        C * ∑ i : Fin n, R ^ ((n : ℝ) - p i + p i * criticalGrowthExp n hn p) := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hfis : ∀ i : Fin n, ContDiff ℝ 2 (f i) ∧ 2 ≤ p i ∧ 0 < lam i ∧ lam i ≤ Lam i ∧
      deriv (f i) 0 = 0 ∧ ∀ t : ℝ, lam i * |t| ^ (p i - 2) ≤ deriv (deriv (f i)) t ∧
        deriv (deriv (f i)) t ≤ Lam i * |t| ^ (p i - 2) :=
    fun i ↦ (isAnisotropicElliptic1D_iff (p i) (lam i) (Lam i) (f i)).mp
      ((isAnisotropicElliptic_iff n p lam Lam f).mp hf i)
  have hus : ContDiff ℝ 2 u ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin n, partialDeriv n i (fun y ↦ deriv (f i) (partialDeriv n i u y)) x = 0 :=
    (isEntireSeparableSolution_iff n f u).mp hu
  set β : ℝ := criticalGrowthExp n hn p
  obtain ⟨c₁, hc₁, hcut⟩ := exists_annulus_cutoff n
  obtain ⟨C₁, hC₁, hcacc⟩ := annular_gradient_rpow_bound hf hu hc₁
  obtain ⟨R₁, hR₁, C₂, hC₂, hbd⟩ :=
    (hasGrowthBound_cocompact_iff u β).mp ((hasGrowthAtInfty_iff n u β).mp hgrowth)
  let Mβ : ℝ := max ((5 / 2 : ℝ) ^ β) ((1 / 2 : ℝ) ^ β)
  have hMβ_pos : 0 < Mβ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) β) (le_max_left _ _)
  let V₀ : ℝ := (5 / 2 : ℝ) ^ n * (√Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1))
  have hV₀_pos : 0 < V₀ := by
    have hgam : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    exact mul_pos (by positivity) (div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) n) hgam)
  let C_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ V₀ * (C₂ * Mβ) ^ p i
  have hC_max_nn : 0 ≤ C_max := by
    obtain ⟨i₀⟩ := hne
    exact (mul_nonneg hV₀_pos.le (Real.rpow_nonneg (mul_nonneg hC₂ hMβ_pos.le) _)).trans
      (Finset.le_sup' (fun i : Fin n ↦ V₀ * (C₂ * Mβ) ^ p i) (Finset.mem_univ i₀))
  refine ⟨max (2 * R₁) 1, by positivity, C₁ * (C_max + 1), by positivity, fun {R} hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hR)
  have hR1_le : R₁ ≤ R / 2 := by
    have h2 : 2 * R₁ ≤ R := (le_max_left _ _).trans hR
    linarith
  obtain ⟨η, hη_cd, hη_cpt, hη_rng, hη_one, _, hgrad_supp, hη_grad⟩ := hcut hR_pos
  obtain ⟨l, _, hcacc_R⟩ := hcacc hR_pos (hη_cd.of_le (by norm_num)) hη_cpt hη_rng hη_grad
  have hu1 : ContDiff ℝ 1 u := hus.1.of_le (by norm_num)
  have hsub_ann : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ Metric.ball 0 R ⊆
      tsupport η := by
    intro x hx
    refine subset_closure ?_
    simp only [Function.mem_support, hη_one hx, Pi.one_apply, ne_eq, one_ne_zero, not_false_eq_true]
  have hcont_sum : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, |partialDeriv n i u x| ^ p i := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦
          ∑ i ∈ insert a s, |partialDeriv n i u x| ^ p i) =
          fun x ↦ |partialDeriv n a u x| ^ p a + ∑ i ∈ s, |partialDeriv n i u x| ^ p i := by
        ext x; exact Finset.sum_insert ha
      rw [hfun]
      exact ((contDiff_partialDeriv n a (m := 0) hu1).continuous.abs.rpow_const fun _ ↦
        Or.inr (by linarith [(hfis a).2.1])).add ih
  have hcont_lhs : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      η x ^ (2 * l) * ∑ i : Fin n, |partialDeriv n i u x| ^ p i :=
    (hη_cd.continuous.pow (2 * l)).mul hcont_sum
  have hint_lhs : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      η x ^ (2 * l) * ∑ i : Fin n, |partialDeriv n i u x| ^ p i) (tsupport η) :=
    hcont_lhs.continuousOn.integrableOn_compact hη_cpt
  have hlhs_ann : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ Metric.ball 0 R,
      ∑ i : Fin n, |partialDeriv n i u x| ^ p i ≤
    ∫ x in tsupport η, η x ^ (2 * l) * ∑ i : Fin n, |partialDeriv n i u x| ^ p i := by
    have heq_on : Set.EqOn (fun x : EuclideanSpace ℝ (Fin n) ↦
          ∑ i : Fin n, |partialDeriv n i u x| ^ p i)
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          η x ^ (2 * l) * ∑ i : Fin n, |partialDeriv n i u x| ^ p i)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ Metric.ball 0 R) := by
      intro x hx
      simp [hη_one hx]
    rw [setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) heq_on]
    exact setIntegral_mono_set hint_lhs (Eventually.of_forall fun x ↦
      mul_nonneg (pow_nonneg (hη_rng x).1 _) (Finset.sum_nonneg fun i _ ↦
        Real.rpow_nonneg (abs_nonneg _) _)) hsub_ann.eventuallySubset
  have hgrad_sub_ball : tsupport (∇ η) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 2 * R) :=
    hgrad_supp.trans (Set.sdiff_subset.trans Metric.ball_subset_closedBall)
  have hgrad_cpt : IsCompact (tsupport (∇ η)) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 2 * R)).of_isClosed_subset
      (isClosed_tsupport (∇ η)) hgrad_sub_ball
  have hvol_le : volume.real (tsupport (∇ η)) ≤ V₀ * R ^ n := by
    have hmono : volume.real (tsupport (∇ η)) ≤
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 2 * R)) :=
      measureReal_mono hgrad_sub_ball measure_closedBall_lt_top.ne
    have hvol_ball : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 2 * R)) =
        (.ofReal (5 / 2 * R)) ^ n *
          .ofReal (√Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) := by
      simpa [Fintype.card_fin] using
        @EuclideanSpace.volume_closedBall (Fin n) hne _ 0 (5 / 2 * R)
    rw [measureReal_def, measureReal_def, hvol_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
        (Real.Gamma_nonneg_of_nonneg (by positivity))), mul_pow] at hmono
    have hassoc : (5 / 2 : ℝ) ^ n * R ^ n * (√Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) =
        V₀ * R ^ n := by
      dsimp [V₀]
      ring
    rwa [hassoc] at hmono
  have hrhs_bound : C₁ * ∑ i : Fin n, R ^ (-p i) * ∫ x in tsupport (∇ η), |u x| ^ p i ≤
      C₁ * (C_max + 1) * ∑ i : Fin n, R ^ ((n : ℝ) - p i + p i * β) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpi_pos : 0 < p i := by linarith [(hfis i).2.1]
    have hpt_u : ∀ x ∈ tsupport (∇ η), |u x| ^ p i ≤ (C₂ * Mβ) ^ p i * R ^ (p i * β) := by
      intro x hx
      have hx_ann := hgrad_supp hx
      have hx_upper : ‖x‖ ≤ 5 / 2 * R := by
        have hb := hx_ann.1
        rw [Metric.mem_ball, dist_zero_right] at hb
        exact hb.le
      have hx_lower : R / 2 < ‖x‖ := by
        have hb := hx_ann.2
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hb
        exact hb
      have hx_R1 : R₁ ≤ ‖x‖ := hR1_le.trans hx_lower.le
      have hu_x : |u x| ≤ C₂ * ‖x‖ ^ β := hbd x hx_R1
      have hnorm_β : ‖x‖ ^ β ≤ Mβ * R ^ β := by
        rcases le_or_gt 0 β with hβ | hβ
        · calc ‖x‖ ^ β ≤ (5 / 2 * R) ^ β :=
                Real.rpow_le_rpow (norm_nonneg x) hx_upper hβ
            _ = (5 / 2 : ℝ) ^ β * R ^ β := Real.mul_rpow (by norm_num) hR_pos.le
            _ ≤ Mβ * R ^ β :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR_pos.le _)
        · calc ‖x‖ ^ β ≤ (R / 2) ^ β :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hx_lower.le hβ.le
            _ = ((1 / 2 : ℝ) * R) ^ β := by ring_nf
            _ = (1 / 2 : ℝ) ^ β * R ^ β := Real.mul_rpow (by norm_num) hR_pos.le
            _ ≤ Mβ * R ^ β :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hR_pos.le _)
      have hu_x' : |u x| ≤ (C₂ * Mβ) * R ^ β := by
        calc |u x| ≤ C₂ * ‖x‖ ^ β := hu_x
          _ ≤ C₂ * (Mβ * R ^ β) := mul_le_mul_of_nonneg_left hnorm_β hC₂
          _ = (C₂ * Mβ) * R ^ β := by ring
      calc |u x| ^ p i ≤ ((C₂ * Mβ) * R ^ β) ^ p i :=
            Real.rpow_le_rpow (abs_nonneg _) hu_x' hpi_pos.le
        _ = (C₂ * Mβ) ^ p i * (R ^ β) ^ p i :=
            Real.mul_rpow (mul_nonneg hC₂ hMβ_pos.le) (Real.rpow_nonneg hR_pos.le _)
        _ = (C₂ * Mβ) ^ p i * R ^ (p i * β) := by
            rw [← Real.rpow_mul hR_pos.le, mul_comm β (p i)]
    have hint_u : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ |u x| ^ p i) (tsupport (∇ η)) :=
      (hu1.continuous.abs.rpow_const fun _ ↦ Or.inr hpi_pos.le).continuousOn.integrableOn_compact
        hgrad_cpt
    have hint_le : ∫ x in tsupport (∇ η), |u x| ^ p i ≤
        volume.real (tsupport (∇ η)) * ((C₂ * Mβ) ^ p i * R ^ (p i * β)) := by
      have hconst := setIntegral_mono_on hint_u
        (integrableOn_const (hs := hgrad_cpt.measure_lt_top.ne))
        (isClosed_tsupport (∇ η)).measurableSet hpt_u
      rwa [setIntegral_const, smul_eq_mul] at hconst
    have hcoeff_nn : 0 ≤ (C₂ * Mβ) ^ p i * R ^ (p i * β) :=
      mul_nonneg (Real.rpow_nonneg (mul_nonneg hC₂ hMβ_pos.le) _) (Real.rpow_nonneg hR_pos.le _)
    have hvol_step : volume.real (tsupport (∇ η)) * ((C₂ * Mβ) ^ p i * R ^ (p i * β)) ≤
        (V₀ * (C₂ * Mβ) ^ p i) * (R ^ n * R ^ (p i * β)) := by
      calc volume.real (tsupport (∇ η)) * ((C₂ * Mβ) ^ p i * R ^ (p i * β))
          ≤ (V₀ * R ^ n) * ((C₂ * Mβ) ^ p i * R ^ (p i * β)) :=
            mul_le_mul_of_nonneg_right hvol_le hcoeff_nn
        _ = (V₀ * (C₂ * Mβ) ^ p i) * (R ^ n * R ^ (p i * β)) := by ring
    have hR_exp : R ^ (-p i) * (R ^ n * R ^ (p i * β)) = R ^ ((n : ℝ) - p i + p i * β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
      congr 1
      ring
    have hCi : V₀ * (C₂ * Mβ) ^ p i ≤ C_max + 1 :=
      (Finset.le_sup' (fun j : Fin n ↦ V₀ * (C₂ * Mβ) ^ p j) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right zero_le_one)
    calc R ^ (-p i) * ∫ x in tsupport (∇ η), |u x| ^ p i
        ≤ R ^ (-p i) * ((V₀ * (C₂ * Mβ) ^ p i) * (R ^ n * R ^ (p i * β))) :=
          mul_le_mul_of_nonneg_left (hint_le.trans hvol_step) (Real.rpow_nonneg hR_pos.le _)
      _ = (V₀ * (C₂ * Mβ) ^ p i) * R ^ ((n : ℝ) - p i + p i * β) := by
          rw [← hR_exp]; ring
      _ ≤ (C_max + 1) * R ^ ((n : ℝ) - p i + p i * β) :=
          mul_le_mul_of_nonneg_right hCi (Real.rpow_nonneg hR_pos.le _)
  exact hlhs_ann.trans (hcacc_R.trans hrhs_bound)

end AnnularEnergyGrowth

end Papers.arxiv_2610_11369

end
