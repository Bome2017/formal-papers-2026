module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, Loucas
   Pillaud-Vivien, "Oscillating solutions to the mean-field Langevin descent-ascent flow",
   arXiv:2604.11134, https://arxiv.org/abs/2604.11134. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11134.MomentHelpers

import PaperLib.Analysis.PorousMedium.SineBasis1D
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Moment Propagation and Itô Power Identities for Polynomial-Drift Processes

Uniform-in-time $L^{2m}$ integrability, $(2m+2)$-order `timeMeasure × P` integrability, and
exact Itô integral/derivative identities for all powers $p \le 2m$ of one-dimensional Itô
processes with cubic-dissipative drift `polyDrift b c d Z` and diffusion $\sqrt{2\varepsilon}$.

## Main declarations

- `integrable_even_pow_of_polyDrift`: moment propagation up to order $2m$, $(2m+2)$-integrability
  on `timeMeasure T × P`, continuity, and exact Itô integral identity for $Z_t^{2m}$ via energy
  localization, Fatou's lemma, smooth spatial cutoffs (`PorousMedium.smoothCutoff`), and
  dominated convergence.
- `integral_pow_eq_of_polyDrift`: integrability, continuity, and exact Itô integral identities
  for all powers $p \le 2m$, plus a.e. $(2m+2)$-integrability.
- `hasDerivWithinAt_pow_of_polyDrift`: exact forward time derivative of
  $t \mapsto \mathbb{E}[Z_t^p]$ for all $2 \le p$ with $p + 2 \le 2m$.

## Source correspondence

- Equations `(3.1)–(3.6)` and proof machinery for Propositions 3.1–3.2 in Section 3 of
  `wasserstein_gda.tex`.

-/

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2604_11134

public section

private lemma deriv_mul_pow_smoothCutoff (n p : ℕ) (z : ℝ) :
    deriv (fun x : ℝ ↦ PorousMedium.smoothCutoff ((n : ℝ) + 1) x * x ^ p) z =
      deriv (PorousMedium.smoothCutoff ((n : ℝ) + 1)) z * z ^ p +
        PorousMedium.smoothCutoff ((n : ℝ) + 1) z * ((p : ℝ) * z ^ (p - 1)) := by
  let R : ℝ := (n : ℝ) + 1
  have hcd := PorousMedium.contDiff_smoothCutoff R
  have hd_cut : HasDerivAt (PorousMedium.smoothCutoff R)
      (deriv (PorousMedium.smoothCutoff R) z) z :=
    (hcd.differentiable (by simp) z).hasDerivAt
  have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ p) ((p : ℝ) * z ^ (p - 1)) z := by
    simpa using hasDerivAt_pow p z
  exact (hd_cut.mul hd_pow).deriv

private lemma deriv_deriv_mul_pow_smoothCutoff (n p : ℕ) (z : ℝ) :
    deriv (deriv (fun x : ℝ ↦ PorousMedium.smoothCutoff ((n : ℝ) + 1) x * x ^ p)) z =
      deriv (deriv (PorousMedium.smoothCutoff ((n : ℝ) + 1))) z * z ^ p +
        2 * deriv (PorousMedium.smoothCutoff ((n : ℝ) + 1)) z * ((p : ℝ) * z ^ (p - 1)) +
        PorousMedium.smoothCutoff ((n : ℝ) + 1) z *
          ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * z ^ (p - 2)) := by
  let R : ℝ := (n : ℝ) + 1
  have heq : deriv (fun x : ℝ ↦ PorousMedium.smoothCutoff R x * x ^ p) =
      fun x ↦ deriv (PorousMedium.smoothCutoff R) x * x ^ p +
        PorousMedium.smoothCutoff R x * ((p : ℝ) * x ^ (p - 1)) :=
    funext (deriv_mul_pow_smoothCutoff n p)
  rw [heq]
  have hcd := PorousMedium.contDiff_smoothCutoff R
  have hcd1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv (PorousMedium.smoothCutoff R)) :=
    PorousMedium.contDiff_deriv_of_contDiff_infty hcd
  have hd_cut : HasDerivAt (PorousMedium.smoothCutoff R)
      (deriv (PorousMedium.smoothCutoff R) z) z :=
    (hcd.differentiable (by simp) z).hasDerivAt
  have hd_cut2 : HasDerivAt (deriv (PorousMedium.smoothCutoff R))
      (deriv (deriv (PorousMedium.smoothCutoff R)) z) z :=
    (hcd1.differentiable (by simp) z).hasDerivAt
  have hd_pow1 : HasDerivAt (fun x : ℝ ↦ x ^ p) ((p : ℝ) * z ^ (p - 1)) z := by
    simpa using hasDerivAt_pow p z
  have hd_pow2 : HasDerivAt (fun x : ℝ ↦ (p : ℝ) * x ^ (p - 1))
      ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * z ^ (p - 2)) z := by
    have h := (hasDerivAt_pow (p - 1) z).const_mul (p : ℝ)
    have hsub : p - 1 - 1 = p - 2 := by omega
    rw [hsub] at h
    convert h using 1
    ring
  have hsum := ((hd_cut2.mul hd_pow1).fun_add (hd_cut.mul hd_pow2)).deriv
  change deriv (fun x ↦ deriv (PorousMedium.smoothCutoff R) x * x ^ p +
      PorousMedium.smoothCutoff R x * ((p : ℝ) * x ^ (p - 1))) z = _ at hsum
  rw [hsum]
  ring

private lemma smoothCutoff_deriv_eq_zero_of_abs_le {R z : ℝ} (hR : 0 < R) (hz : |z| ≤ R) :
    deriv (PorousMedium.smoothCutoff R) z = 0 ∧
    deriv (deriv (PorousMedium.smoothCutoff R)) z = 0 := by
  have hcd := PorousMedium.contDiff_smoothCutoff R
  have hcd1 := PorousMedium.contDiff_deriv_of_contDiff_infty hcd
  have hcd2 := PorousMedium.contDiff_deriv_of_contDiff_infty hcd1
  have hzero_open : ∀ y : ℝ, |y| < R →
      deriv (PorousMedium.smoothCutoff R) y = 0 ∧
      deriv (deriv (PorousMedium.smoothCutoff R)) y = 0 := by
    intro y hy
    have hnhds : PorousMedium.smoothCutoff R =ᶠ[𝓝 y] 1 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy] with w hw
      exact PorousMedium.smoothCutoff_eq_one_of_abs_le hR hw.le
    have hd1 : deriv (PorousMedium.smoothCutoff R) y = 0 := by
      simpa [deriv_const] using hnhds.deriv_eq
    have hnhds1 : deriv (PorousMedium.smoothCutoff R) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy] with w hw
      have hw_nhds : PorousMedium.smoothCutoff R =ᶠ[𝓝 w] 1 := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hw] with u hu
        exact PorousMedium.smoothCutoff_eq_one_of_abs_le hR hu.le
      simpa [deriv_const] using hw_nhds.deriv_eq
    exact ⟨hd1, by simpa [deriv_const] using hnhds1.deriv_eq⟩
  have hcont_zero {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ y, |y| < R → f y = 0) :
      f z = 0 := by
    rcases eq_or_lt_of_le hz with heq | hlt
    · have hc : ContinuousAt f z := hf.continuousAt
      have hseq : Tendsto (fun k : ℕ ↦ (1 - (1 : ℝ) / ((k : ℝ) + 2)) * z) atTop (𝓝 z) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
          refine tendsto_const_nhds.sub ?_
          have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)
          refine ht.congr fun k ↦ ?_
          dsimp [Function.comp]
          push_cast
          ring
        simpa using h1.mul_const z
      have hval : Tendsto (fun k : ℕ ↦ f ((1 - (1 : ℝ) / ((k : ℝ) + 2)) * z)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ by
          have hk : (0 : ℝ) < 1 - 1 / ((k : ℝ) + 2) := by
            have : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
              rw [div_lt_one (by positivity)]; linarith
            linarith
          have hk1 : 1 - (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
            have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
            linarith
          have habs : |(1 - (1 : ℝ) / ((k : ℝ) + 2)) * z| < R := by
            rw [abs_mul, abs_of_pos hk, heq]
            exact mul_lt_of_lt_one_left hR hk1
          exact (hf0 _ habs).symm)
      exact tendsto_nhds_unique (hc.tendsto.comp hseq) hval
    · exact hf0 z hlt
  exact ⟨hcont_zero hcd1.continuous fun y hy ↦ (hzero_open y hy).1,
    hcont_zero hcd2.continuous fun y hy ↦ (hzero_open y hy).2⟩

private lemma smoothCutoff_deriv_eq_zero_of_two_mul_le {R z : ℝ} (hR : 0 < R) (hz : 2 * R ≤ |z|) :
    deriv (PorousMedium.smoothCutoff R) z = 0 ∧
    deriv (deriv (PorousMedium.smoothCutoff R)) z = 0 := by
  have hcd := PorousMedium.contDiff_smoothCutoff R
  have hcd1 := PorousMedium.contDiff_deriv_of_contDiff_infty hcd
  have hcd2 := PorousMedium.contDiff_deriv_of_contDiff_infty hcd1
  have hzero_open : ∀ y : ℝ, 2 * R < |y| →
      deriv (PorousMedium.smoothCutoff R) y = 0 ∧
      deriv (deriv (PorousMedium.smoothCutoff R)) y = 0 := by
    intro y hy
    have hnhds : PorousMedium.smoothCutoff R =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with w hw
      exact PorousMedium.smoothCutoff_eq_zero_of_two_mul_le hR hw.le
    have hd1 : deriv (PorousMedium.smoothCutoff R) y = 0 := by
      simpa [deriv_const] using hnhds.deriv_eq
    have hnhds1 : deriv (PorousMedium.smoothCutoff R) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with w hw
      have hw_nhds : PorousMedium.smoothCutoff R =ᶠ[𝓝 w] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hw] with u hu
        exact PorousMedium.smoothCutoff_eq_zero_of_two_mul_le hR hu.le
      simpa [deriv_const] using hw_nhds.deriv_eq
    exact ⟨hd1, by simpa [deriv_const] using hnhds1.deriv_eq⟩
  have hcont_zero {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ y, 2 * R < |y| → f y = 0) :
      f z = 0 := by
    rcases eq_or_lt_of_le hz with heq | hlt
    · have hc : ContinuousAt f z := hf.continuousAt
      have hseq : Tendsto (fun k : ℕ ↦ (1 + (1 : ℝ) / ((k : ℝ) + 2)) * z) atTop (𝓝 z) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 + 0)) := by
          refine tendsto_const_nhds.add ?_
          have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)
          refine ht.congr fun k ↦ ?_
          dsimp [Function.comp]
          push_cast
          ring
        simpa using h1.mul_const z
      have hval : Tendsto (fun k : ℕ ↦ f ((1 + (1 : ℝ) / ((k : ℝ) + 2)) * z)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ by
          have hk1 : (1 : ℝ) < 1 + 1 / ((k : ℝ) + 2) := by
            have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
            linarith
          have habs : 2 * R < |(1 + (1 : ℝ) / ((k : ℝ) + 2)) * z| := by
            rw [abs_mul, abs_of_pos (by linarith), ← heq]
            exact lt_mul_of_one_lt_left (by positivity) hk1
          exact (hf0 _ habs).symm)
      exact tendsto_nhds_unique (hc.tendsto.comp hseq) hval
    · exact hf0 z hlt
  exact ⟨hcont_zero hcd1.continuous fun y hy ↦ (hzero_open y hy).1,
    hcont_zero hcd2.continuous fun y hy ↦ (hzero_open y hy).2⟩

private lemma polyPowDrift_smoothCutoff_unif (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hcut_bd : ∀ R : ℝ, 0 < R →
      (∀ x, |deriv (PorousMedium.smoothCutoff R) x| ≤ C₁ / R) ∧
      (∀ x, |deriv (deriv (PorousMedium.smoothCutoff R)) x| ≤ C₂ / R ^ 2))
    (n p : ℕ) (hp : 2 ≤ p) :
    (∀ z : ℝ, |PorousMedium.smoothCutoff ((n : ℝ) + 1) z * z ^ p| ≤ |z| ^ p) ∧
    (∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ z : ℝ,
      |deriv (fun x : ℝ ↦ PorousMedium.smoothCutoff ((n : ℝ) + 1) x * x ^ p) z| ≤ K₁) ∧
    (∀ z : ℝ,
      |deriv (fun x : ℝ ↦ PorousMedium.smoothCutoff ((n : ℝ) + 1) x * x ^ p) z| ≤
        (2 * C₁ + (p : ℝ)) * |z| ^ (p - 1)) ∧
    (∀ z : ℝ,
      |deriv (deriv (fun x : ℝ ↦ PorousMedium.smoothCutoff ((n : ℝ) + 1) x * x ^ p)) z| ≤
        (4 * C₂ + 4 * C₁ * (p : ℝ) + (p : ℝ) * ((p - 1 : ℕ) : ℝ)) * |z| ^ (p - 2)) := by
  let R : ℝ := (n : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨hd1_bd, hd2_bd⟩ := hcut_bd R hR_pos
  have hcut_nn (z : ℝ) : 0 ≤ PorousMedium.smoothCutoff R z := PorousMedium.smoothCutoff_nonneg R z
  have hcut_01 (z : ℝ) : |PorousMedium.smoothCutoff R z| ≤ 1 := by
    rw [abs_of_nonneg (hcut_nn z)]
    exact PorousMedium.smoothCutoff_le_one R z
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hpm1_nn : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_nonneg (p - 1)
  refine ⟨fun z ↦ ?_, ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [abs_mul, abs_pow]
    calc |PorousMedium.smoothCutoff R z| * |z| ^ p ≤ 1 * |z| ^ p :=
          mul_le_mul_of_nonneg_right (hcut_01 z) (pow_nonneg (abs_nonneg z) p)
      _ = |z| ^ p := one_mul _
  · refine ⟨(C₁ / R) * (2 * R) ^ p + (p : ℝ) * (2 * R) ^ (p - 1), by positivity, fun z ↦ ?_⟩
    rw [deriv_mul_pow_smoothCutoff n p z]
    by_cases hz : 2 * R ≤ |z|
    · obtain ⟨hd1_0, _⟩ := smoothCutoff_deriv_eq_zero_of_two_mul_le hR_pos hz
      rw [PorousMedium.smoothCutoff_eq_zero_of_two_mul_le hR_pos hz, hd1_0, zero_mul, zero_mul,
        add_zero, abs_zero]
      positivity
    · push Not at hz
      have hz_le : |z| ≤ 2 * R := hz.le
      calc |deriv (PorousMedium.smoothCutoff R) z * z ^ p +
            PorousMedium.smoothCutoff R z * ((p : ℝ) * z ^ (p - 1))|
        _ ≤ |deriv (PorousMedium.smoothCutoff R) z * z ^ p| +
            |PorousMedium.smoothCutoff R z * ((p : ℝ) * z ^ (p - 1))| := abs_add_le _ _
        _ = |deriv (PorousMedium.smoothCutoff R) z| * |z| ^ p +
            |PorousMedium.smoothCutoff R z| * ((p : ℝ) * |z| ^ (p - 1)) := by
            rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hp_nn]
        _ ≤ (C₁ / R) * (2 * R) ^ p + 1 * ((p : ℝ) * (2 * R) ^ (p - 1)) :=
            add_le_add
              (mul_le_mul (hd1_bd z) (pow_le_pow_left₀ (abs_nonneg z) hz_le p)
                (pow_nonneg (abs_nonneg z) p) (by positivity))
              (mul_le_mul (hcut_01 z)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz_le (p - 1)) hp_nn)
                (by positivity) zero_le_one)
        _ = (C₁ / R) * (2 * R) ^ p + (p : ℝ) * (2 * R) ^ (p - 1) := by ring
  · rw [deriv_mul_pow_smoothCutoff n p z]
    have h1 : |deriv (PorousMedium.smoothCutoff R) z * z ^ p| ≤ (2 * C₁) * |z| ^ (p - 1) := by
      by_cases hzR : |z| ≤ R
      · obtain ⟨hd1_0, _⟩ := smoothCutoff_deriv_eq_zero_of_abs_le hR_pos hzR
        rw [hd1_0, zero_mul, abs_zero]
        positivity
      · push Not at hzR
        by_cases hz2R : 2 * R ≤ |z|
        · obtain ⟨hd1_0, _⟩ := smoothCutoff_deriv_eq_zero_of_two_mul_le hR_pos hz2R
          rw [hd1_0, zero_mul, abs_zero]
          positivity
        · push Not at hz2R
          have hz_pos : 0 < |z| := lt_trans hR_pos hzR
          have hinv : 1 / R ≤ 2 / |z| := by
            rw [div_le_div_iff₀ hR_pos hz_pos]
            linarith
          have hpow : |z| ^ p = |z| * |z| ^ (p - 1) := by
            conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_add, pow_one, mul_comm]
          calc |deriv (PorousMedium.smoothCutoff R) z * z ^ p|
            _ = |deriv (PorousMedium.smoothCutoff R) z| * |z| ^ p := by rw [abs_mul, abs_pow]
            _ ≤ (C₁ / R) * |z| ^ p := mul_le_mul_of_nonneg_right (hd1_bd z) (by positivity)
            _ = C₁ * (1 / R) * (|z| * |z| ^ (p - 1)) := by rw [hpow]; ring
            _ ≤ C₁ * (2 / |z|) * (|z| * |z| ^ (p - 1)) := by gcongr
            _ = (2 * C₁) * |z| ^ (p - 1) := by field_simp [hz_pos.ne']
    have h2 : |PorousMedium.smoothCutoff R z * ((p : ℝ) * z ^ (p - 1))| ≤
        (p : ℝ) * |z| ^ (p - 1) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp_nn, abs_pow]
      calc |PorousMedium.smoothCutoff R z| * ((p : ℝ) * |z| ^ (p - 1))
        _ ≤ 1 * ((p : ℝ) * |z| ^ (p - 1)) := mul_le_mul_of_nonneg_right (hcut_01 z) (by positivity)
        _ = (p : ℝ) * |z| ^ (p - 1) := one_mul _
    calc |deriv (PorousMedium.smoothCutoff R) z * z ^ p +
          PorousMedium.smoothCutoff R z * ((p : ℝ) * z ^ (p - 1))|
      _ ≤ |deriv (PorousMedium.smoothCutoff R) z * z ^ p| +
          |PorousMedium.smoothCutoff R z * ((p : ℝ) * z ^ (p - 1))| := abs_add_le _ _
      _ ≤ (2 * C₁) * |z| ^ (p - 1) + (p : ℝ) * |z| ^ (p - 1) := add_le_add h1 h2
      _ = (2 * C₁ + (p : ℝ)) * |z| ^ (p - 1) := by ring
  · rw [deriv_deriv_mul_pow_smoothCutoff n p z]
    have h1 : |deriv (deriv (PorousMedium.smoothCutoff R)) z * z ^ p| ≤
        (4 * C₂) * |z| ^ (p - 2) := by
      by_cases hzR : |z| ≤ R
      · obtain ⟨_, hd2_0⟩ := smoothCutoff_deriv_eq_zero_of_abs_le hR_pos hzR
        rw [hd2_0, zero_mul, abs_zero]
        positivity
      · push Not at hzR
        by_cases hz2R : 2 * R ≤ |z|
        · obtain ⟨_, hd2_0⟩ := smoothCutoff_deriv_eq_zero_of_two_mul_le hR_pos hz2R
          rw [hd2_0, zero_mul, abs_zero]
          positivity
        · push Not at hz2R
          have hz_pos : 0 < |z| := lt_trans hR_pos hzR
          have hinv2 : 1 / R ^ 2 ≤ 4 / |z| ^ 2 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) (sq_pos_of_pos hz_pos)]
            nlinarith
          have hpow : |z| ^ p = |z| ^ 2 * |z| ^ (p - 2) := by
            conv_lhs => rw [show p = (p - 2) + 2 by omega, pow_add, mul_comm]
          calc |deriv (deriv (PorousMedium.smoothCutoff R)) z * z ^ p|
            _ = |deriv (deriv (PorousMedium.smoothCutoff R)) z| * |z| ^ p := by
                rw [abs_mul, abs_pow]
            _ ≤ (C₂ / R ^ 2) * |z| ^ p := mul_le_mul_of_nonneg_right (hd2_bd z) (by positivity)
            _ = C₂ * (1 / R ^ 2) * (|z| ^ 2 * |z| ^ (p - 2)) := by rw [hpow]; ring
            _ ≤ C₂ * (4 / |z| ^ 2) * (|z| ^ 2 * |z| ^ (p - 2)) := by gcongr
            _ = (4 * C₂) * |z| ^ (p - 2) := by field_simp [hz_pos.ne']
    have h2 : |2 * deriv (PorousMedium.smoothCutoff R) z * ((p : ℝ) * z ^ (p - 1))| ≤
        (4 * C₁ * (p : ℝ)) * |z| ^ (p - 2) := by
      by_cases hzR : |z| ≤ R
      · obtain ⟨hd1_0, _⟩ := smoothCutoff_deriv_eq_zero_of_abs_le hR_pos hzR
        rw [hd1_0, mul_zero, zero_mul, abs_zero]
        positivity
      · push Not at hzR
        by_cases hz2R : 2 * R ≤ |z|
        · obtain ⟨hd1_0, _⟩ := smoothCutoff_deriv_eq_zero_of_two_mul_le hR_pos hz2R
          rw [hd1_0, mul_zero, zero_mul, abs_zero]
          positivity
        · push Not at hz2R
          have hz_pos : 0 < |z| := lt_trans hR_pos hzR
          have hinv : 1 / R ≤ 2 / |z| := by
            rw [div_le_div_iff₀ hR_pos hz_pos]
            linarith
          have hpow : |z| ^ (p - 1) = |z| * |z| ^ (p - 2) := by
            conv_lhs => rw [show p - 1 = (p - 2) + 1 by omega, pow_add, pow_one, mul_comm]
          calc |2 * deriv (PorousMedium.smoothCutoff R) z * ((p : ℝ) * z ^ (p - 1))|
            _ = 2 * |deriv (PorousMedium.smoothCutoff R) z| * ((p : ℝ) * |z| ^ (p - 1)) := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                  abs_of_nonneg hp_nn, abs_pow]
            _ ≤ 2 * (C₁ / R) * ((p : ℝ) * |z| ^ (p - 1)) := by gcongr; exact hd1_bd z
            _ = 2 * C₁ * (p : ℝ) * (1 / R) * (|z| * |z| ^ (p - 2)) := by rw [hpow]; ring
            _ ≤ 2 * C₁ * (p : ℝ) * (2 / |z|) * (|z| * |z| ^ (p - 2)) := by gcongr
            _ = (4 * C₁ * (p : ℝ)) * |z| ^ (p - 2) := by field_simp [hz_pos.ne']; ring
    have h3 : |PorousMedium.smoothCutoff R z * ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * z ^ (p - 2))| ≤
        (p : ℝ) * ((p - 1 : ℕ) : ℝ) * |z| ^ (p - 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp_nn, abs_of_nonneg hpm1_nn, abs_pow]
      calc |PorousMedium.smoothCutoff R z| * ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * |z| ^ (p - 2))
        _ ≤ 1 * ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * |z| ^ (p - 2)) :=
            mul_le_mul_of_nonneg_right (hcut_01 z) (by positivity)
        _ = (p : ℝ) * ((p - 1 : ℕ) : ℝ) * |z| ^ (p - 2) := one_mul _
    calc |deriv (deriv (PorousMedium.smoothCutoff R)) z * z ^ p +
          2 * deriv (PorousMedium.smoothCutoff R) z * ((p : ℝ) * z ^ (p - 1)) +
          PorousMedium.smoothCutoff R z * ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * z ^ (p - 2))|
      _ ≤ |deriv (deriv (PorousMedium.smoothCutoff R)) z * z ^ p +
            2 * deriv (PorousMedium.smoothCutoff R) z * ((p : ℝ) * z ^ (p - 1))| +
          |PorousMedium.smoothCutoff R z * ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * z ^ (p - 2))| :=
          abs_add_le _ _
      _ ≤ (|deriv (deriv (PorousMedium.smoothCutoff R)) z * z ^ p| +
            |2 * deriv (PorousMedium.smoothCutoff R) z * ((p : ℝ) * z ^ (p - 1))|) +
          |PorousMedium.smoothCutoff R z * ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * z ^ (p - 2))| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (4 * C₂) * |z| ^ (p - 2) + (4 * C₁ * (p : ℝ)) * |z| ^ (p - 2) +
          (p : ℝ) * ((p - 1 : ℕ) : ℝ) * |z| ^ (p - 2) :=
          add_le_add (add_le_add h1 h2) h3
      _ = (4 * C₂ + 4 * C₁ * (p : ℝ) + (p : ℝ) * ((p - 1 : ℕ) : ℝ)) * |z| ^ (p - 2) := by ring

private lemma integral_timeMeasure_eq_setIntegral_local (t : ℝ≥0) (f : ℝ≥0 → ℝ) :
    ∫ s, f s ∂(timeMeasure t) = ∫ s in Ioc (0 : ℝ) t, f s.toNNReal := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hmap_coe : (timeMeasure t).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) t) := by
    rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc, hemb.map_comap,
      Measure.restrict_eq_self_of_ae_mem]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  symm
  rw [← hmap_coe, hemb.integral_map]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp [Real.toNNReal_coe]

private lemma polyPowDrift_eq_integral_of_higher_integrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {b c d : ℝ≥0 → ℝ} {ε : ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) (hε : 0 ≤ ε)
    (hZ : IsItoProcess ℱ W P Z (polyDrift b c d Z) (fun _ _ ↦ Real.sqrt (2 * ε)))
    {m p : ℕ} (hp : 2 ≤ p) (hpm : p ≤ 2 * m)
    (hint_t : ∀ t : ℝ≥0, Integrable (fun ω ↦ Z t ω ^ (2 * m)) P)
    (hint_prod : ∀ T : ℝ≥0,
      Integrable (fun q : ℝ≥0 × Ω ↦ Z q.1 q.2 ^ (2 * m + 2)) ((timeMeasure T).prod P)) :
    (∀ T : ℝ≥0, Integrable (Function.uncurry (polyPowDrift b c d ε p Z))
      ((timeMeasure T).prod P)) ∧
    (∀ t : ℝ≥0, ∫ ω, (Z t ω ^ p) ∂P =
      ∫ ω, (Z 0 ω ^ p) ∂P +
        ∫ s in Ioc (0 : ℝ) t, (∫ ω, polyPowDrift b c d ε p Z s.toNNReal ω ∂P)) := by
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hint_q (q : ℕ) (hq : q ≤ 2 * m) (s : ℝ≥0) : Integrable (fun ω ↦ Z s ω ^ q) P :=
    integrable_pow_of_even_bound hq
      (((hZ.isStronglyPredictable_X.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable)
      (hint_t s)
  have hZp := isItoProcess_pow hε hZ hp
  have hμp_int (T : ℝ≥0) :
      Integrable (Function.uncurry (polyPowDrift b c d ε p Z)) ((timeMeasure T).prod P) := by
    obtain ⟨B, hB1, hεB, hB⟩ := exists_bound_three_continuous hb hc hd ε T
    let C₁ : ℝ := (p : ℝ) * (3 * B + 1) + B * (p : ℝ) * ((p - 1 : ℕ) : ℝ)
    have haesm : AEStronglyMeasurable (Function.uncurry (polyPowDrift b c d ε p Z))
        ((timeMeasure T).prod P) :=
      (hZp.stronglyPredictable_drift.mono ℱ.predictable_le_prod).aestronglyMeasurable
    refine (((integrable_const (1 : ℝ)).add (hint_prod T)).const_mul (2 * C₁)).mono' haesm ?_
    have hT_ae : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
      rw [timeMeasure_def]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hT_ae] with ⟨s, ω⟩ hsT
    rw [Function.uncurry_apply_pair, polyPowDrift_apply, polyDrift_apply, Real.norm_eq_abs]
    obtain ⟨hBb', hBc', hBd'⟩ := hB s hsT
    have hpow := polyPowDrift_abs_le hp (by positivity : 0 ≤ B)
      hBb' hBc' hBd' hε hεB (Z s ω)
    have hmono : |Z s ω| ^ (p + 2) ≤ 1 + Z s ω ^ (2 * m + 2) := by
      have := abs_pow_le_one_add_even_pow (r := p + 2) (m := m + 1) (by omega) (Z s ω)
      rwa [show 2 * (m + 1) = 2 * m + 2 by omega] at this
    have hC₁ : 0 ≤ C₁ := by positivity
    have hnn : 0 ≤ Z s ω ^ (2 * m + 2) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega]
      exact even_pow_nonneg (m + 1) (Z s ω)
    calc |(p : ℝ) * Z s ω ^ (p - 1) * (b s + c s * Z s ω + d s * Z s ω ^ 2 - Z s ω ^ 3 / 3) +
            ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * Z s ω ^ (p - 2)|
      _ ≤ C₁ * (1 + |Z s ω| ^ (p + 2)) := hpow
      _ ≤ C₁ * (1 + (1 + Z s ω ^ (2 * m + 2))) := by gcongr
      _ ≤ (2 * C₁) * (1 + Z s ω ^ (2 * m + 2)) := by
          have h1p : 1 + (1 + Z s ω ^ (2 * m + 2)) ≤ 2 * (1 + Z s ω ^ (2 * m + 2)) := by linarith
          calc C₁ * (1 + (1 + Z s ω ^ (2 * m + 2)))
            _ ≤ C₁ * (2 * (1 + Z s ω ^ (2 * m + 2))) := mul_le_mul_of_nonneg_left h1p hC₁
            _ = (2 * C₁) * (1 + Z s ω ^ (2 * m + 2)) := by ring
  refine ⟨hμp_int, fun t ↦ ?_⟩
  obtain ⟨C₁, C₂, hC₁, hC₂, hcut_bd⟩ := PorousMedium.exists_bound_deriv_smoothCutoff
  let φR (n : ℕ) (z : ℝ) : ℝ := PorousMedium.smoothCutoff ((n : ℝ) + 1) z * z ^ p
  have hφR_cd2 (n : ℕ) : ContDiff ℝ 2 (φR n) :=
    ((PorousMedium.contDiff_smoothCutoff ((n : ℝ) + 1)).of_le (by simp)).mul
      (contDiff_id.pow p)
  let μn (n : ℕ) : ℝ≥0 → Ω → ℝ := fun s ω ↦
    deriv (φR n) (Z s ω) * polyDrift b c d Z s ω +
      (1 / 2) * deriv (deriv (φR n)) (Z s ω) * (Real.sqrt (2 * ε)) ^ 2
  have hito_φ (n : ℕ) := hZ.comp_contDiff (hφR_cd2 n)
  obtain ⟨B, hB1, hεB, hB⟩ := exists_bound_three_continuous hb hc hd ε t
  let D₁ : ℝ := 2 * C₁ + (p : ℝ)
  let D₂ : ℝ := 4 * C₂ + 4 * C₁ * (p : ℝ) + (p : ℝ) * ((p - 1 : ℕ) : ℝ)
  let C_unif : ℝ := D₁ * (3 * B + 1) + B * D₂
  have hC_unif_nn : 0 ≤ C_unif := by positivity
  have hμn_bound (n : ℕ) {s : ℝ≥0} (hs : s ≤ t) (ω : Ω) :
      |μn n s ω| ≤ 4 * C_unif * (1 + Z s ω ^ (2 * m + 2)) := by
    obtain ⟨hBb', hBc', hBd'⟩ := hB s hs
    have hpoly : |polyDrift b c d Z s ω| ≤ (3 * B + 1) * (1 + |Z s ω| ^ 3) := by
      rw [polyDrift_apply]
      have h1 : |Z s ω| ≤ 1 + |Z s ω| ^ 3 := by
        by_cases hx : |Z s ω| ≤ 1
        · linarith [pow_nonneg (abs_nonneg (Z s ω)) 3]
        · push Not at hx
          nlinarith [sq_abs (Z s ω)]
      have h2 : |Z s ω| ^ 2 ≤ 1 + |Z s ω| ^ 3 := by
        by_cases hx : |Z s ω| ≤ 1
        · exact (pow_le_one₀ (abs_nonneg _) hx).trans
            (by linarith [pow_nonneg (abs_nonneg (Z s ω)) 3])
        · push Not at hx
          nlinarith [sq_abs (Z s ω)]
      have h3 : |Z s ω| ^ 3 ≤ 1 + |Z s ω| ^ 3 := by linarith
      calc |b s + c s * Z s ω + d s * Z s ω ^ 2 - Z s ω ^ 3 / 3|
        _ ≤ |b s + c s * Z s ω + d s * Z s ω ^ 2| + |Z s ω ^ 3 / 3| := abs_sub _ _
        _ ≤ |b s + c s * Z s ω| + |d s * Z s ω ^ 2| + |Z s ω ^ 3 / 3| := by
            gcongr; exact abs_add_le _ _
        _ ≤ |b s| + |c s * Z s ω| + |d s * Z s ω ^ 2| + |Z s ω ^ 3 / 3| := by
            gcongr; exact abs_add_le _ _
        _ = |b s| + |c s| * |Z s ω| + |d s| * |Z s ω| ^ 2 + |Z s ω| ^ 3 / 3 := by
            rw [abs_mul, abs_mul, abs_pow, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        _ ≤ B + B * (1 + |Z s ω| ^ 3) + B * (1 + |Z s ω| ^ 3) + (1 + |Z s ω| ^ 3) := by
            have hd3 : |Z s ω| ^ 3 / 3 ≤ 1 + |Z s ω| ^ 3 := by
              linarith [pow_nonneg (abs_nonneg (Z s ω)) 3]
            gcongr
        _ ≤ (3 * B + 1) * (1 + |Z s ω| ^ 3) := by
            have hBz : B ≤ B * (1 + |Z s ω| ^ 3) :=
              le_mul_of_one_le_right (by positivity)
                (by linarith [pow_nonneg (abs_nonneg (Z s ω)) 3])
            linarith
    obtain ⟨_, _, hd1_unif, hd2_unif⟩ := polyPowDrift_smoothCutoff_unif C₁ C₂ hC₁ hC₂ hcut_bd n p hp
    have hpow_hi : |Z s ω| ^ (p - 1) * (1 + |Z s ω| ^ 3) ≤ 2 * (1 + Z s ω ^ (2 * m + 2)) := by
      have ha : |Z s ω| ^ (p - 1) ≤ 1 + Z s ω ^ (2 * m + 2) := by
        have := abs_pow_le_one_add_even_pow (r := p - 1) (m := m + 1) (by omega) (Z s ω)
        rwa [show 2 * (m + 1) = 2 * m + 2 by omega] at this
      have hb' : |Z s ω| ^ (p - 1) * |Z s ω| ^ 3 ≤ 1 + Z s ω ^ (2 * m + 2) := by
        rw [← pow_add, show p - 1 + 3 = p + 2 by omega]
        have := abs_pow_le_one_add_even_pow (r := p + 2) (m := m + 1) (by omega) (Z s ω)
        rwa [show 2 * (m + 1) = 2 * m + 2 by omega] at this
      rw [mul_add, mul_one]
      linarith
    have hpow_lo : |Z s ω| ^ (p - 2) ≤ 1 + Z s ω ^ (2 * m + 2) := by
      have := abs_pow_le_one_add_even_pow (r := p - 2) (m := m + 1) (by omega) (Z s ω)
      rwa [show 2 * (m + 1) = 2 * m + 2 by omega] at this
    have hterm1 : |deriv (φR n) (Z s ω) * polyDrift b c d Z s ω| ≤
        2 * D₁ * (3 * B + 1) * (1 + Z s ω ^ (2 * m + 2)) := by
      rw [abs_mul]
      calc |deriv (φR n) (Z s ω)| * |polyDrift b c d Z s ω|
        _ ≤ (D₁ * |Z s ω| ^ (p - 1)) * ((3 * B + 1) * (1 + |Z s ω| ^ 3)) :=
            mul_le_mul (hd1_unif (Z s ω)) hpoly (abs_nonneg _) (by positivity)
        _ = D₁ * (3 * B + 1) * (|Z s ω| ^ (p - 1) * (1 + |Z s ω| ^ 3)) := by ring
        _ ≤ D₁ * (3 * B + 1) * (2 * (1 + Z s ω ^ (2 * m + 2))) := by gcongr
        _ = 2 * D₁ * (3 * B + 1) * (1 + Z s ω ^ (2 * m + 2)) := by ring
    have hterm2 : |(1 / 2 : ℝ) * deriv (deriv (φR n)) (Z s ω) * (Real.sqrt (2 * ε)) ^ 2| ≤
        B * D₂ * (1 + Z s ω ^ (2 * m + 2)) := by
      rw [Real.sq_sqrt (by positivity)]
      have hhalf : (1 / 2 : ℝ) * deriv (deriv (φR n)) (Z s ω) * (2 * ε) =
          ε * deriv (deriv (φR n)) (Z s ω) := by ring
      rw [hhalf, abs_mul, abs_of_nonneg hε]
      calc ε * |deriv (deriv (φR n)) (Z s ω)|
        _ ≤ B * (D₂ * |Z s ω| ^ (p - 2)) :=
            mul_le_mul hεB (hd2_unif (Z s ω)) (abs_nonneg _) (by positivity)
        _ ≤ B * (D₂ * (1 + Z s ω ^ (2 * m + 2))) := by gcongr
        _ = B * D₂ * (1 + Z s ω ^ (2 * m + 2)) := by ring
    have hnn : 0 ≤ 1 + Z s ω ^ (2 * m + 2) := by
      have := even_pow_nonneg (m + 1) (Z s ω)
      rw [show 2 * (m + 1) = 2 * m + 2 by omega] at this
      linarith
    dsimp [μn]
    calc |deriv (φR n) (Z s ω) * polyDrift b c d Z s ω +
          1 / 2 * deriv (deriv (φR n)) (Z s ω) * Real.sqrt (2 * ε) ^ 2|
      _ ≤ |deriv (φR n) (Z s ω) * polyDrift b c d Z s ω| +
          |(1 / 2 : ℝ) * deriv (deriv (φR n)) (Z s ω) * Real.sqrt (2 * ε) ^ 2| := abs_add_le _ _
      _ ≤ 2 * D₁ * (3 * B + 1) * (1 + Z s ω ^ (2 * m + 2)) +
          B * D₂ * (1 + Z s ω ^ (2 * m + 2)) := add_le_add hterm1 hterm2
      _ ≤ 4 * C_unif * (1 + Z s ω ^ (2 * m + 2)) := by
          dsimp [C_unif]
          nlinarith [show 0 ≤ B * D₂ by positivity, show 0 ≤ D₁ * (3 * B + 1) by positivity]
  have hμn_int (n : ℕ) : Integrable (Function.uncurry (μn n)) ((timeMeasure t).prod P) := by
    have haesm : AEStronglyMeasurable (Function.uncurry (μn n)) ((timeMeasure t).prod P) :=
      ((hito_φ n).stronglyPredictable_drift.mono ℱ.predictable_le_prod).aestronglyMeasurable
    refine (((integrable_const (1 : ℝ)).add (hint_prod t)).const_mul (4 * C_unif)).mono' haesm ?_
    have hT_ae : ∀ᵐ s ∂(timeMeasure t), s ≤ t := by
      rw [timeMeasure_def]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hT_ae] with ⟨s, ω⟩ hst
    simpa only [Function.uncurry, Real.norm_eq_abs, Pi.add_apply, Pi.one_apply] using
      hμn_bound n hst ω
  have hσn_bi (n : ℕ) :
      BrownianIntegrable ℱ P (fun s ω ↦ deriv (φR n) (Z s ω) * Real.sqrt (2 * ε)) := by
    obtain ⟨_, ⟨K₁, hK₁, hK₁_bd⟩, _, _⟩ :=
      polyPowDrift_smoothCutoff_unif C₁ C₂ hC₁ hC₂ hcut_bd n p hp
    refine brownianIntegrable_of_abs_le (h1_bi.const_mul (K₁ * Real.sqrt (2 * ε)))
      (hito_φ n).locallyBrownianIntegrable_diff.isStronglyPredictable fun s ω ↦ ?_
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    dsimp only [Pi.mul_apply, Pi.one_apply]
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right (hK₁_bd (Z s ω)) (Real.sqrt_nonneg _)
  have hφ0_int (n : ℕ) : Integrable (fun ω ↦ φR n (Z 0 ω)) P := by
    have hdom : Integrable (fun ω ↦ 1 + Z 0 ω ^ (2 * m)) P :=
      (integrable_const (1 : ℝ)).add (hint_t 0)
    refine hdom.mono'
      (((hito_φ n).isStronglyPredictable_X.stronglyAdapted 0 |>.mono (ℱ.le 0)).aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    obtain ⟨hb_le, _, _, _⟩ := polyPowDrift_smoothCutoff_unif C₁ C₂ hC₁ hC₂ hcut_bd n p hp
    rw [Real.norm_eq_abs]
    exact (hb_le (Z 0 ω)).trans (abs_pow_le_one_add_even_pow hpm (Z 0 ω))
  have hid_n (n : ℕ) :
      ∫ ω, φR n (Z t ω) ∂P =
        ∫ ω, φR n (Z 0 ω) ∂P + ∫ q, Function.uncurry (μn n) q ∂((timeMeasure t).prod P) := by
    have h := (integrable_and_integral_eq_of_isItoProcess (hito_φ n) (hφ0_int n) t
      (hμn_int n) (hσn_bi n)).2
    have himg : ∫ s in Ioc (0 : ℝ) t, (∫ ω, μn n s.toNNReal ω ∂P) =
        ∫ s, (∫ ω, μn n s ω ∂P) ∂(timeMeasure t) := by
      have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
      have hmap_coe : (timeMeasure t).map ((↑) : ℝ≥0 → ℝ) =
          volume.restrict (Ioc (0 : ℝ) t) := by
        rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc, hemb.map_comap,
          Measure.restrict_eq_self_of_ae_mem]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
      rw [← hmap_coe, hemb.integral_map (fun s : ℝ ↦ ∫ ω, μn n s.toNNReal ω ∂P)]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      simp [Real.toNNReal_coe]
    rw [himg] at h
    change ∫ ω, φR n (Z t ω) ∂P =
      ∫ ω, φR n (Z 0 ω) ∂P + ∫ s, ∫ ω, Function.uncurry (μn n) (s, ω) ∂P ∂(timeMeasure t) at h
    rwa [← integral_prod (Function.uncurry (μn n)) (hμn_int n)] at h
  have h_ev_eq (z : ℝ) : ∃ N : ℕ, ∀ n ≥ N,
      φR n z = z ^ p ∧ deriv (φR n) z = (p : ℝ) * z ^ (p - 1) ∧
        deriv (deriv (φR n)) z = (p : ℝ) * ((p - 1 : ℕ) : ℝ) * z ^ (p - 2) := by
    obtain ⟨N, hN⟩ := exists_nat_gt |z|
    refine ⟨N, fun n hn ↦ ?_⟩
    have hN' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hz_lt : |z| < (n : ℝ) + 1 := by linarith
    have hnhds : φR n =ᶠ[𝓝 z] fun x : ℝ ↦ x ^ p := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hz_lt] with x hx
      have hcut : PorousMedium.smoothCutoff ((n : ℝ) + 1) x = 1 :=
        PorousMedium.smoothCutoff_eq_one_of_abs_le (by positivity) hx.le
      change PorousMedium.smoothCutoff ((n : ℝ) + 1) x * x ^ p = x ^ p
      rw [hcut, one_mul]
    have h0 : φR n z = z ^ p := hnhds.eq_of_nhds
    have h1 : deriv (φR n) z = (p : ℝ) * z ^ (p - 1) := by
      have hd := hnhds.deriv_eq
      rwa [(hasDerivAt_pow p z).deriv] at hd
    have hnhds1 : deriv (φR n) =ᶠ[𝓝 z] fun x : ℝ ↦ (p : ℝ) * x ^ (p - 1) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hz_lt] with x hx
      have hx_nhds : φR n =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ p := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
        have hcut : PorousMedium.smoothCutoff ((n : ℝ) + 1) y = 1 :=
          PorousMedium.smoothCutoff_eq_one_of_abs_le (by positivity) hy.le
        change PorousMedium.smoothCutoff ((n : ℝ) + 1) y * y ^ p = y ^ p
        rw [hcut, one_mul]
      have hd := hx_nhds.deriv_eq
      rwa [(hasDerivAt_pow p x).deriv] at hd
    have h2 : deriv (deriv (φR n)) z = (p : ℝ) * ((p - 1 : ℕ) : ℝ) * z ^ (p - 2) := by
      have hd := hnhds1.deriv_eq
      have h := ((hasDerivAt_pow (p - 1) z).const_mul (p : ℝ)).deriv
      have hsub : p - 1 - 1 = p - 2 := by omega
      rw [hsub] at h
      rw [hd, h]
      ring
    exact ⟨h0, h1, h2⟩
  have hlim_s (s : ℝ≥0) :
      Tendsto (fun n ↦ ∫ ω, φR n (Z s ω) ∂P) atTop (𝓝 (∫ ω, (Z s ω ^ p) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 1 + Z s ω ^ (2 * m))
      (fun n ↦ ((hito_φ n).isStronglyPredictable_X.stronglyAdapted s |>.mono
        (ℱ.le s)).aestronglyMeasurable)
      ((integrable_const (1 : ℝ)).add (hint_t s))
      (fun n ↦ .of_forall fun ω ↦ ?_)
      (.of_forall fun ω ↦ ?_)
    · obtain ⟨hb_le, _, _, _⟩ := polyPowDrift_smoothCutoff_unif C₁ C₂ hC₁ hC₂ hcut_bd n p hp
      rw [Real.norm_eq_abs]
      exact (hb_le (Z s ω)).trans (abs_pow_le_one_add_even_pow hpm (Z s ω))
    · obtain ⟨N, hN⟩ := h_ev_eq (Z s ω)
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (hN n hn).1.symm⟩)
  have hlim_prod :
      Tendsto (fun n ↦ ∫ q, Function.uncurry (μn n) q ∂((timeMeasure t).prod P)) atTop
        (𝓝 (∫ q, Function.uncurry (polyPowDrift b c d ε p Z) q ∂((timeMeasure t).prod P))) := by
    have hT_ae : ∀ᵐ s ∂(timeMeasure t), s ≤ t := by
      rw [timeMeasure_def]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2
    refine tendsto_integral_of_dominated_convergence
      (fun q : ℝ≥0 × Ω ↦ 4 * C_unif * (1 + Z q.1 q.2 ^ (2 * m + 2)))
      (fun n ↦ (((hito_φ n).stronglyPredictable_drift.mono
        ℱ.predictable_le_prod).aestronglyMeasurable))
      (((integrable_const (1 : ℝ)).add (hint_prod t)).const_mul (4 * C_unif))
      (fun n ↦ (Measure.quasiMeasurePreserving_fst.ae hT_ae).mono fun ⟨s, ω⟩ hst ↦ by
        simpa only [Function.uncurry, Real.norm_eq_abs] using hμn_bound n hst ω)
      (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    obtain ⟨N, hN⟩ := h_ev_eq (Z s ω)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    obtain ⟨_, hd1, hd2⟩ := hN n hn
    dsimp only [Function.uncurry, μn]
    rw [polyPowDrift_apply, hd1, hd2, Real.sq_sqrt (by positivity)]
    ring
  have hid_lim := tendsto_nhds_unique (hlim_s t)
    (((hlim_s 0).add hlim_prod).congr fun n ↦ (hid_n n).symm)
  have himg_rhs :
      ∫ s, (∫ ω, Function.uncurry (polyPowDrift b c d ε p Z) (s, ω) ∂P) ∂(timeMeasure t) =
        ∫ s in Ioc (0 : ℝ) t, (∫ ω, polyPowDrift b c d ε p Z s.toNNReal ω ∂P) := by
    have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
    have hmap_coe : (timeMeasure t).map ((↑) : ℝ≥0 → ℝ) =
        volume.restrict (Ioc (0 : ℝ) t) := by
      rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc, hemb.map_comap,
        Measure.restrict_eq_self_of_ae_mem]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
    symm
    rw [← hmap_coe, hemb.integral_map]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    simp [Function.uncurry, Real.toNNReal_coe]
  rw [hid_lim, integral_prod (Function.uncurry (polyPowDrift b c d ε p Z)) (hμp_int t), himg_rhs]

/-- Main moment propagation theorem for `polyDrift b c d Z`: if `Z 0 ^ (2 * m)` is integrable,
then `Z t ^ (2 * m)` is integrable uniformly bounded on `[0, T]`, `Z ^ (2 * m + 2)` is
integrable on `timeMeasure T × P`, and `t ↦ ∫ Z t ^ (2 * m)` is continuous and satisfies the
exact Itô integral identity. -/
lemma integrable_even_pow_of_polyDrift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {b c d : ℝ≥0 → ℝ} {ε : ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) (hε : 0 ≤ ε)
    (hZ : IsItoProcess ℱ W P Z (polyDrift b c d Z) (fun _ _ ↦ Real.sqrt (2 * ε)))
    {m : ℕ} (hm : 1 ≤ m) (hint0 : Integrable (fun ω ↦ Z 0 ω ^ (2 * m)) P) :
    (∀ t : ℝ≥0, Integrable (fun ω ↦ Z t ω ^ (2 * m)) P) ∧
      (∀ T : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∫ ω, (Z t ω ^ (2 * m)) ∂P ≤ M) ∧
      (∀ T : ℝ≥0, Integrable (fun q : ℝ≥0 × Ω ↦ Z q.1 q.2 ^ (2 * m + 2))
        ((timeMeasure T).prod P)) ∧
      Continuous (fun t : ℝ≥0 ↦ ∫ ω, (Z t ω ^ (2 * m)) ∂P) ∧
      (∀ t : ℝ≥0, ∫ ω, (Z t ω ^ (2 * m)) ∂P =
        ∫ ω, (Z 0 ω ^ (2 * m)) ∂P +
          ∫ s in Ioc (0 : ℝ) t, (∫ ω, polyPowDrift b c d ε (2 * m) Z s.toNNReal ω ∂P)) ∧
      (∀ T : ℝ≥0, IntegrableOn
        (fun s : ℝ ↦ ∫ ω, polyPowDrift b c d ε (2 * m) Z s.toNNReal ω ∂P) (Ioc (0 : ℝ) T)) := by
  have hZp := isItoProcess_pow hε hZ (by omega : 2 ≤ 2 * m)
  let H : ℝ≥0 → Ω → ℝ := fun t ω ↦ Z t ω ^ (2 * m + 2)
  have hH_loc : LocallyBrownianIntegrable ℱ P H :=
    locallyBrownianIntegrable_of_isStronglyPredictable_ae_continuous
      (hZ.isStronglyPredictable_X.pow (2 * m + 2))
      (hZ.ae_continuous_X.mono fun _ hcX ↦ hcX.pow (2 * m + 2))
  obtain ⟨τ, hτ_loc, hτ_mono, -, hτ_bi⟩ :=
    hH_loc.exists_isLocalizingSequence_brownianIntegrable
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hmain_T (T : ℝ≥0) :
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T,
        Integrable (fun ω ↦ Z t ω ^ (2 * m)) P ∧ ∫ ω, (Z t ω ^ (2 * m)) ∂P ≤ M) ∧
      Integrable (fun q : ℝ≥0 × Ω ↦ Z q.1 q.2 ^ (2 * m + 2)) ((timeMeasure T).prod P) := by
    obtain ⟨B, hB1, hεB, hB⟩ := exists_bound_three_continuous hb hc hd ε T
    obtain ⟨C₀, hC₀, hC₀_bound⟩ := polyPowDrift_even_damped_le_const hm hB1 hε hεB
    have hpoint_damped {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
        polyPowDrift b c d ε (2 * m) Z t ω + ((m : ℝ) / 3) * H t ω ≤ C₀ := by
      change polyPowDrift b c d ε (2 * m) Z t ω + ((m : ℝ) / 3) * Z t ω ^ (2 * m + 2) ≤ C₀
      rw [polyPowDrift_apply, polyDrift_apply]
      push_cast
      obtain ⟨hBb', hBc', hBd'⟩ := hB t ht
      exact hC₀_bound (b t) (c t) (d t) hBb' hBc' hBd' (Z t ω)
    let C₁ : ℝ := (2 * (m : ℝ)) * (3 * B + 1) + B * (2 * (m : ℝ)) * ((2 * m - 1 : ℕ) : ℝ)
    let C₂ : ℝ := (2 * (m : ℝ)) * Real.sqrt (2 * ε)
    let Hn (n : ℕ) : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then H s ω else 0
    let μn (n : ℕ) : ℝ≥0 → Ω → ℝ := fun s ω ↦
      if (s : WithTop ℝ≥0) ≤ τ n ω then polyPowDrift b c d ε (2 * m) Z s ω else 0
    have hμn_int (n : ℕ) (u : ℝ≥0) (hu : u ≤ T) :
        Integrable (Function.uncurry (μn n)) ((timeMeasure u).prod P) := by
      have hdom_int := integrable_of_brownianIntegrable ((h1_bi.add (hτ_bi n)).const_mul C₁) u
      have hstop := hZp.stoppedProcess (hτ_loc.isStoppingTime n)
      refine hdom_int.mono'
        ((hstop.stronglyPredictable_drift.mono ℱ.predictable_le_prod).aestronglyMeasurable) ?_
      have hu_ae : ∀ᵐ s ∂(timeMeasure u), s ≤ u := by
        rw [timeMeasure_def]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu_ae] with ⟨s, ω⟩ hsu
      dsimp only [Function.uncurry, μn, H, Pi.add_apply, Pi.one_apply]
      rw [Real.norm_eq_abs]
      by_cases hle : (s : WithTop ℝ≥0) ≤ τ n ω
      · rw [ite_eq_left hle, ite_eq_left hle]
        obtain ⟨hBb', hBc', hBd'⟩ := hB s (hsu.trans hu)
        have hpow := polyPowDrift_abs_le (by omega : 2 ≤ 2 * m) (by positivity : 0 ≤ B)
          hBb' hBc' hBd' hε hεB (Z s ω)
        have hev_abs : |Z s ω| ^ (2 * m + 2) = Z s ω ^ (2 * m + 2) := by
          rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, sq_abs, ← pow_mul]
        rw [hev_abs] at hpow
        change |polyPowDrift b c d ε (2 * m) Z s ω| ≤ C₁ * (1 + Z s ω ^ (2 * m + 2))
        rw [polyPowDrift_apply, polyDrift_apply]
        dsimp [C₁]
        push_cast at hpow ⊢
        exact hpow
      · rw [ite_eq_right hle, ite_eq_right hle, abs_zero]
        positivity
    have hstop_id (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
        Integrable (fun ω ↦ MeasureTheory.stoppedProcess (fun s ω' ↦ Z s ω' ^ (2 * m))
          (τ n) t ω) P ∧
        ∫ ω, MeasureTheory.stoppedProcess (fun s ω' ↦ Z s ω' ^ (2 * m)) (τ n) t ω ∂P =
          ∫ ω, (Z 0 ω ^ (2 * m)) ∂P + ∫ s in Ioc (0 : ℝ) t, (∫ ω, μn n s.toNNReal ω ∂P) := by
      have hstop := hZp.stoppedProcess (hτ_loc.isStoppingTime n)
      let σn : ℝ≥0 → Ω → ℝ := fun s ω ↦
        if (s : WithTop ℝ≥0) ≤ τ n ω then
          ((2 * m : ℕ) : ℝ) * Z s ω ^ (2 * m - 1) * Real.sqrt (2 * ε)
        else 0
      have hσn_bi : BrownianIntegrable ℱ P σn := by
        refine brownianIntegrable_of_abs_le ((h1_bi.add (hτ_bi n)).const_mul C₂)
          hstop.locallyBrownianIntegrable_diff.isStronglyPredictable fun s ω ↦ ?_
        dsimp only [σn, H, Pi.add_apply, Pi.one_apply]
        by_cases hle : (s : WithTop ℝ≥0) ≤ τ n ω
        · rw [ite_eq_left hle, ite_eq_left hle, abs_mul, abs_mul,
            abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _), abs_pow]
          have hpow := abs_pow_le_one_add_even_pow (r := 2 * m - 1) (m := m + 1)
            (by omega) (Z s ω)
          rw [show 2 * (m + 1) = 2 * m + 2 by omega] at hpow
          have hcast : (((2 * m : ℕ) : ℝ)) = 2 * (m : ℝ) := by push_cast; ring
          rw [hcast]
          dsimp [C₂]
          calc 2 * (m : ℝ) * |Z s ω| ^ (2 * m - 1) * Real.sqrt (2 * ε)
            _ = 2 * (m : ℝ) * Real.sqrt (2 * ε) * |Z s ω| ^ (2 * m - 1) := by ring
            _ ≤ 2 * (m : ℝ) * Real.sqrt (2 * ε) * (1 + Z s ω ^ (2 * m + 2)) := by gcongr
        · rw [ite_eq_right hle, ite_eq_right hle, abs_zero]
          positivity
      have hY0_eq : MeasureTheory.stoppedProcess (fun s ω' ↦ Z s ω' ^ (2 * m)) (τ n) 0 =
          fun ω ↦ Z 0 ω ^ (2 * m) := by ext ω; exact stoppedProcess_eq_of_le bot_le
      obtain ⟨hint_st, heq_st⟩ :=
        integrable_and_integral_eq_of_isItoProcess hstop (hY0_eq ▸ hint0) t (hμn_int n t ht) hσn_bi
      rw [hY0_eq] at heq_st
      exact ⟨hint_st, heq_st⟩
    let M : ℝ := max 0 (∫ ω, (Z 0 ω ^ (2 * m)) ∂P + (T : ℝ) * C₀)
    let M' : ℝ := max 0 (3 / (m : ℝ) * (∫ ω, (Z 0 ω ^ (2 * m)) ∂P + (T : ℝ) * C₀))
    have hM (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
        ∫ ω, MeasureTheory.stoppedProcess (fun s ω' ↦ Z s ω' ^ (2 * m)) (τ n) t ω ∂P ≤ M := by
      have hint_t := (hstop_id n t ht).2
      have hμ_ae : ∀ᵐ q : ℝ≥0 × Ω ∂((timeMeasure t).prod P), μn n q.1 q.2 ≤ C₀ := by
        have ht_ae : ∀ᵐ s ∂(timeMeasure t), s ≤ t := by
          rw [timeMeasure_def]
          exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht_ae] with ⟨s, ω⟩ hst
        dsimp only [μn]
        by_cases hle : (s : WithTop ℝ≥0) ≤ τ n ω
        · rw [ite_eq_left hle]
          have hHnn : 0 ≤ ((m : ℝ) / 3) * H s ω := by
            dsimp [H]; rw [show 2 * m + 2 = 2 * (m + 1) by omega]
            exact mul_nonneg (by positivity) (even_pow_nonneg (m + 1) _)
          linarith [hpoint_damped (hst.trans ht) ω]
        · rw [ite_eq_right hle]; exact hC₀
      have hprod_le :
          ∫ s in Ioc (0 : ℝ) t, (∫ ω, μn n s.toNNReal ω ∂P) ≤ (t : ℝ) * C₀ := by
        rw [← integral_timeMeasure_eq_setIntegral_local t (fun s ↦ ∫ ω, μn n s ω ∂P)]
        change ∫ s, ∫ ω, Function.uncurry (μn n) (s, ω) ∂P ∂(timeMeasure t) ≤ (t : ℝ) * C₀
        rw [← integral_prod (Function.uncurry (μn n)) (hμn_int n t ht)]
        calc ∫ q, Function.uncurry (μn n) q ∂((timeMeasure t).prod P)
          _ ≤ ∫ _ : ℝ≥0 × Ω, C₀ ∂((timeMeasure t).prod P) :=
              integral_mono_ae (hμn_int n t ht) (integrable_const C₀) hμ_ae
          _ = (t : ℝ) * C₀ := by simp [Measure.real, Measure.prod_apply, timeMeasure_univ]
      have ht_le : (t : ℝ) * C₀ ≤ (T : ℝ) * C₀ :=
        mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) hC₀
      linarith [le_max_right (0 : ℝ) (∫ ω, (Z 0 ω ^ (2 * m)) ∂P + (T : ℝ) * C₀)]
    have hM' (n : ℕ) : ∫ q, Hn n q.1 q.2 ∂((timeMeasure T).prod P) ≤ M' := by
      have hint_T := (hstop_id n T le_rfl).2
      have hYT_nn : 0 ≤ ∫ ω,
          MeasureTheory.stoppedProcess (fun s ω' ↦ Z s ω' ^ (2 * m)) (τ n) T ω ∂P := by
        refine integral_nonneg fun ω ↦ ?_
        by_cases hle : (T : WithTop ℝ≥0) ≤ τ n ω
        · rw [stoppedProcess_eq_of_le hle]; exact even_pow_nonneg m _
        · rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]; exact even_pow_nonneg m _
      have hHn_int : Integrable (Function.uncurry (Hn n)) ((timeMeasure T).prod P) :=
        integrable_of_brownianIntegrable (hτ_bi n) T
      have hsum_ae : ∀ᵐ q : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
          μn n q.1 q.2 + ((m : ℝ) / 3) * Hn n q.1 q.2 ≤ C₀ := by
        have hT_ae : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
          rw [timeMeasure_def]
          exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hT_ae] with ⟨s, ω⟩ hsT
        dsimp only [μn, Hn]
        by_cases hle : (s : WithTop ℝ≥0) ≤ τ n ω
        · rw [ite_eq_left hle, ite_eq_left hle]; exact hpoint_damped hsT ω
        · rw [ite_eq_right hle, ite_eq_right hle, mul_zero, add_zero]; exact hC₀
      have hprod_le :
          ∫ q, (μn n q.1 q.2 + ((m : ℝ) / 3) * Hn n q.1 q.2) ∂((timeMeasure T).prod P) ≤
            (T : ℝ) * C₀ := by
        calc ∫ q, (μn n q.1 q.2 + ((m : ℝ) / 3) * Hn n q.1 q.2) ∂((timeMeasure T).prod P)
          _ ≤ ∫ _ : ℝ≥0 × Ω, C₀ ∂((timeMeasure T).prod P) :=
              integral_mono_ae ((hμn_int n T le_rfl).add (hHn_int.const_mul _))
                (integrable_const C₀) hsum_ae
          _ = (T : ℝ) * C₀ := by simp [Measure.real, Measure.prod_apply, timeMeasure_univ]
      rw [integral_add (f := fun q : ℝ≥0 × Ω ↦ μn n q.1 q.2)
          (g := fun q : ℝ≥0 × Ω ↦ ((m : ℝ) / 3) * Hn n q.1 q.2)
          (hμn_int n T le_rfl) (hHn_int.const_mul _),
        integral_const_mul (r := (m : ℝ) / 3) (f := fun q : ℝ≥0 × Ω ↦ Hn n q.1 q.2)] at hprod_le
      have hμ_fub :
          ∫ q : ℝ≥0 × Ω, μn n q.1 q.2 ∂((timeMeasure T).prod P) =
            ∫ s in Ioc (0 : ℝ) T, (∫ ω, μn n s.toNNReal ω ∂P) := by
        change ∫ q, Function.uncurry (μn n) q ∂((timeMeasure T).prod P) =
          ∫ s in Ioc (0 : ℝ) T, (∫ ω, Function.uncurry (μn n) (s.toNNReal, ω) ∂P)
        rw [integral_prod (Function.uncurry (μn n)) (hμn_int n T le_rfl),
          integral_timeMeasure_eq_setIntegral_local T
            (fun s ↦ ∫ ω, Function.uncurry (μn n) (s, ω) ∂P)]
      have hm_pos : (0 : ℝ) < (m : ℝ) / 3 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hH_le : ((m : ℝ) / 3) * ∫ q, Hn n q.1 q.2 ∂((timeMeasure T).prod P) ≤
          ∫ ω, (Z 0 ω ^ (2 * m)) ∂P + (T : ℝ) * C₀ := by linarith
      have hdiv : ∫ q, Hn n q.1 q.2 ∂((timeMeasure T).prod P) ≤
          3 / (m : ℝ) * (∫ ω, (Z 0 ω ^ (2 * m)) ∂P + (T : ℝ) * C₀) := by
        have hmul := mul_le_mul_of_nonneg_left hH_le (show (0 : ℝ) ≤ 3 / (m : ℝ) by positivity)
        have hcancel : 3 / (m : ℝ) * (((m : ℝ) / 3) *
            ∫ q, Hn n q.1 q.2 ∂((timeMeasure T).prod P)) =
            ∫ q, Hn n q.1 q.2 ∂((timeMeasure T).prod P) := by field_simp
        linarith
      exact hdiv.trans (le_max_right _ _)
    refine ⟨⟨M, le_max_left _ _, fun t ht ↦ ?_⟩, ?_⟩
    · obtain ⟨hZt_int, hlint⟩ := integrable_of_liminf_enorm_le
        (((hZp.isStronglyPredictable_X.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable)
        (fun n ↦
          (((hZp.stoppedProcess (hτ_loc.isStoppingTime n)).isStronglyPredictable_X.stronglyAdapted
            t).mono (ℱ.le t)).measurable)
        (fun n ω ↦ by
          by_cases hle : (t : WithTop ℝ≥0) ≤ τ n ω
          · rw [stoppedProcess_eq_of_le hle]; exact even_pow_nonneg m _
          · rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]; exact even_pow_nonneg m _)
        (fun n ↦ (hstop_id n t ht).1) (fun n ↦ hM n t ht)
        (by
          filter_upwards [hτ_loc.tendsto_top] with ω htop
          have hev : ∀ᶠ n in atTop,
              ‖MeasureTheory.stoppedProcess (fun s ω' ↦ Z s ω' ^ (2 * m)) (τ n) t ω‖ₑ =
                ‖Z t ω ^ (2 * m)‖ₑ := by
            filter_upwards [htop.eventually (eventually_ge_nhds (WithTop.coe_lt_top t))] with n hn
            rw [stoppedProcess_eq_of_le hn]
          exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).liminf_eq)
      refine ⟨hZt_int, ?_⟩
      have hconv2 : ENNReal.ofReal (∫ ω, (Z t ω ^ (2 * m)) ∂P) =
          ∫⁻ ω, ‖Z t ω ^ (2 * m)‖ₑ ∂P := by
        rw [ofReal_integral_eq_lintegral_ofReal hZt_int (.of_forall fun ω ↦ even_pow_nonneg m _)]
        exact lintegral_congr fun ω ↦ (Real.eNorm_eq_ofReal (even_pow_nonneg m _)).symm
      exact (ENNReal.ofReal_le_ofReal_iff (le_max_left _ _)).mp (hconv2 ▸ hlint)
    · exact (integrable_of_liminf_enorm_le
        ((hH_loc.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable)
        (fun n ↦ ((hτ_bi n).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable)
        (fun n ⟨s, ω⟩ ↦ by
          change 0 ≤ Hn n s ω; dsimp only [Hn]
          by_cases hle : (s : WithTop ℝ≥0) ≤ τ n ω
          · rw [ite_eq_left hle]; dsimp [H]; rw [show 2 * m + 2 = 2 * (m + 1) by omega]
            exact even_pow_nonneg (m + 1) _
          · rw [ite_eq_right hle])
        (fun n ↦ integrable_of_brownianIntegrable (hτ_bi n) T)
        (fun n ↦ hM' n)
        (by
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae hτ_loc.tendsto_top] with ⟨s, ω⟩ htop
          have hev : ∀ᶠ n in atTop, ‖Hn n s ω‖ₑ = ‖Z s ω ^ (2 * m + 2)‖ₑ := by
            filter_upwards [htop.eventually (eventually_ge_nhds (WithTop.coe_lt_top s))] with n hn
            dsimp only [Hn]; rw [ite_eq_left hn]
          exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).liminf_eq)).1
  have hint_t (t : ℝ≥0) : Integrable (fun ω ↦ Z t ω ^ (2 * m)) P := by
    obtain ⟨⟨M, -, hM⟩, -⟩ := hmain_T t
    exact (hM t le_rfl).1
  have hint_bdd (T : ℝ≥0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∫ ω, (Z t ω ^ (2 * m)) ∂P ≤ M := by
    obtain ⟨⟨M, hM0, hM⟩, -⟩ := hmain_T T
    exact ⟨M, hM0, fun t ht ↦ (hM t ht).2⟩
  have hint_prod (T : ℝ≥0) :
      Integrable (fun q : ℝ≥0 × Ω ↦ Z q.1 q.2 ^ (2 * m + 2)) ((timeMeasure T).prod P) :=
    (hmain_T T).2
  obtain ⟨hdrift_int, h2m_eq⟩ := polyPowDrift_eq_integral_of_higher_integrable hb hc hd hε hZ
    (by omega : 2 ≤ 2 * m) le_rfl hint_t hint_prod
  have h2m_Ioc (T : ℝ≥0) :
      IntegrableOn (fun s : ℝ ↦ ∫ ω, polyPowDrift b c d ε (2 * m) Z s.toNNReal ω ∂P)
        (Ioc (0 : ℝ) T) :=
    integrableOn_Ioc_of_integrable_timeMeasure (hdrift_int T).integral_prod_left
  exact ⟨hint_t, hint_bdd, hint_prod, continuous_of_integral_Ioc h2m_Ioc h2m_eq, h2m_eq, h2m_Ioc⟩

/-- Moment propagation, continuity, and exact Itô integral formulas for all powers `p ≤ 2 * m`
under `polyDrift b c d Z`. -/
lemma integral_pow_eq_of_polyDrift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {b c d : ℝ≥0 → ℝ} {ε : ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) (hε : 0 ≤ ε)
    (hZ : IsItoProcess ℱ W P Z (polyDrift b c d Z) (fun _ _ ↦ Real.sqrt (2 * ε)))
    {m : ℕ} (hm : 1 ≤ m) (hint0 : Integrable (fun ω ↦ Z 0 ω ^ (2 * m)) P) :
    (∀ (q : ℕ), q ≤ 2 * m → ∀ t : ℝ≥0, Integrable (fun ω ↦ Z t ω ^ q) P) ∧
    (∀ t : ℝ≥0, ∫ ω, (Z t ω) ∂P =
      ∫ ω, (Z 0 ω) ∂P + ∫ s in Ioc (0 : ℝ) t, (∫ ω, polyDrift b c d Z s.toNNReal ω ∂P)) ∧
    (∀ (p : ℕ), 2 ≤ p → p ≤ 2 * m → ∀ t : ℝ≥0,
      ∫ ω, (Z t ω ^ p) ∂P =
        ∫ ω, (Z 0 ω ^ p) ∂P +
          ∫ s in Ioc (0 : ℝ) t, (∫ ω, polyPowDrift b c d ε p Z s.toNNReal ω ∂P)) ∧
    (∀ (q : ℕ), q ≤ 2 * m → Continuous (fun t : ℝ≥0 ↦ ∫ ω, (Z t ω ^ q) ∂P)) ∧
    (∀ (p : ℕ), 2 ≤ p → p ≤ 2 * m → ∀ T : ℝ≥0,
      IntegrableOn (fun s : ℝ ↦ ∫ ω, polyPowDrift b c d ε p Z s.toNNReal ω ∂P) (Ioc (0 : ℝ) T)) ∧
    (∀ᵐ (u : ℝ) ∂volume, 0 ≤ u → Integrable (fun ω ↦ Z u.toNNReal ω ^ (2 * m + 2)) P) ∧
    Continuous (fun t : ℝ≥0 ↦ ∫ ω, (Z t ω ^ (2 * m)) ∂P) ∧
    (∀ t : ℝ≥0, ∫ ω, (Z t ω ^ (2 * m)) ∂P =
      ∫ ω, (Z 0 ω ^ (2 * m)) ∂P +
        ∫ s in Ioc (0 : ℝ) t, (∫ ω, polyPowDrift b c d ε (2 * m) Z s.toNNReal ω ∂P)) ∧
    (∀ T : ℝ≥0, IntegrableOn
      (fun s : ℝ ↦ ∫ ω, polyPowDrift b c d ε (2 * m) Z s.toNNReal ω ∂P) (Ioc (0 : ℝ) T)) := by
  obtain ⟨hint_t, -, hint_prod, hcont2m, h2m_eq, h2m_Ioc⟩ :=
    integrable_even_pow_of_polyDrift hb hc hd hε hZ hm hint0
  have hint_q (q : ℕ) (hq : q ≤ 2 * m) (t : ℝ≥0) : Integrable (fun ω ↦ Z t ω ^ q) P :=
    integrable_pow_of_even_bound hq
      (((hZ.isStronglyPredictable_X.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable)
      (hint_t t)
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hdrift1_int (T : ℝ≥0) :
      Integrable (Function.uncurry (polyDrift b c d Z)) ((timeMeasure T).prod P) := by
    obtain ⟨B, hB1, -, hB⟩ := exists_bound_three_continuous hb hc hd ε T
    have haesm : AEStronglyMeasurable (Function.uncurry (polyDrift b c d Z))
        ((timeMeasure T).prod P) :=
      (hZ.stronglyPredictable_drift.mono ℱ.predictable_le_prod).aestronglyMeasurable
    refine (((integrable_const (1 : ℝ)).add (hint_prod T)).const_mul (3 * B + 1)).mono' haesm ?_
    have hT_ae : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
      rw [timeMeasure_def]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hT_ae] with ⟨s, ω⟩ hsT
    rw [Function.uncurry_apply_pair, polyDrift_apply, Real.norm_eq_abs]
    obtain ⟨hBb', hBc', hBd'⟩ := hB s hsT
    have h1 : |Z s ω| ≤ 1 + Z s ω ^ (2 * m + 2) := by
      simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using
        abs_pow_le_one_add_even_pow (r := 1) (m := m + 1) (by omega) (Z s ω)
    have h2 : |Z s ω| ^ 2 ≤ 1 + Z s ω ^ (2 * m + 2) :=
      abs_pow_le_one_add_even_pow (r := 2) (m := m + 1) (by omega) (Z s ω)
    have h3 : |Z s ω| ^ 3 ≤ 1 + Z s ω ^ (2 * m + 2) :=
      abs_pow_le_one_add_even_pow (r := 3) (m := m + 1) (by omega) (Z s ω)
    have hdiv3 : |Z s ω| ^ 3 / 3 ≤ 1 + Z s ω ^ (2 * m + 2) :=
      (by linarith [pow_nonneg (abs_nonneg (Z s ω)) 3] :
        |Z s ω| ^ 3 / 3 ≤ |Z s ω| ^ 3).trans h3
    calc |b s + c s * Z s ω + d s * Z s ω ^ 2 - Z s ω ^ 3 / 3|
      _ ≤ |b s + c s * Z s ω + d s * Z s ω ^ 2| + |Z s ω ^ 3 / 3| := abs_sub _ _
      _ ≤ |b s + c s * Z s ω| + |d s * Z s ω ^ 2| + |Z s ω ^ 3 / 3| := by
          gcongr; exact abs_add_le _ _
      _ ≤ |b s| + |c s * Z s ω| + |d s * Z s ω ^ 2| + |Z s ω ^ 3 / 3| := by
          gcongr; exact abs_add_le _ _
      _ = |b s| + |c s| * |Z s ω| + |d s| * |Z s ω| ^ 2 + |Z s ω| ^ 3 / 3 := by
          rw [abs_mul, abs_mul, abs_pow, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ B + B * (1 + Z s ω ^ (2 * m + 2)) + B * (1 + Z s ω ^ (2 * m + 2)) +
            (1 + Z s ω ^ (2 * m + 2)) := by gcongr
      _ ≤ (3 * B + 1) * (1 + Z s ω ^ (2 * m + 2)) := by
          have hnn : 0 ≤ 1 + Z s ω ^ (2 * m + 2) := by
            have := even_pow_nonneg (m + 1) (Z s ω)
            rw [show 2 * (m + 1) = 2 * m + 2 by omega] at this
            linarith
          have hB_le : B ≤ B * (1 + Z s ω ^ (2 * m + 2)) :=
            le_mul_of_one_le_right (by positivity) (by
              have := even_pow_nonneg (m + 1) (Z s ω)
              rw [show 2 * (m + 1) = 2 * m + 2 by omega] at this
              linarith)
          linarith
  have hσ1_bi : BrownianIntegrable ℱ P (fun _ _ ↦ Real.sqrt (2 * ε)) := by
    convert h1_bi.const_mul (Real.sqrt (2 * ε)) using 2; simp
  have hZ1_eq (t : ℝ≥0) :
      ∫ ω, (Z t ω) ∂P =
        ∫ ω, (Z 0 ω) ∂P + ∫ s in Ioc (0 : ℝ) t, (∫ ω, polyDrift b c d Z s.toNNReal ω ∂P) :=
    (integrable_and_integral_eq_of_isItoProcess hZ
      (by simpa using hint_q 1 (by omega) 0) t (hdrift1_int t) hσ1_bi).2
  have hZp_int_and_eq (p : ℕ) (hp : 2 ≤ p) (hpm : p ≤ 2 * m) :
      (∀ T : ℝ≥0, Integrable (Function.uncurry (polyPowDrift b c d ε p Z))
        ((timeMeasure T).prod P)) ∧
      (∀ t : ℝ≥0, ∫ ω, (Z t ω ^ p) ∂P =
        ∫ ω, (Z 0 ω ^ p) ∂P +
          ∫ s in Ioc (0 : ℝ) t, (∫ ω, polyPowDrift b c d ε p Z s.toNNReal ω ∂P)) :=
    polyPowDrift_eq_integral_of_higher_integrable hb hc hd hε hZ hp hpm hint_t hint_prod
  have hae_higher :
      ∀ᵐ (u : ℝ) ∂volume, 0 ≤ u → Integrable (fun ω ↦ Z u.toNNReal ω ^ (2 * m + 2)) P := by
    have hae_N (N : ℕ) :
        ∀ᵐ u ∂volume, u ∈ Ioc (0 : ℝ) ((N : ℝ≥0) : ℝ) →
          Integrable (fun ω ↦ Z u.toNNReal ω ^ (2 * m + 2)) P := by
      have hae_tm : ∀ᵐ s ∂(timeMeasure (N : ℝ≥0)),
          Integrable (fun ω ↦ Z s ω ^ (2 * m + 2)) P :=
        (hint_prod (N : ℝ≥0)).prod_right_ae
      obtain ⟨S, hsub, hS_meas, hS_null⟩ := exists_measurable_superset_of_null hae_tm
      have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
      have hmap_coe : (timeMeasure (N : ℝ≥0)).map ((↑) : ℝ≥0 → ℝ) =
          volume.restrict (Ioc (0 : ℝ) ((N : ℝ≥0) : ℝ)) := by
        rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc, hemb.map_comap,
          Measure.restrict_eq_self_of_ae_mem]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
      have himg_null : volume (Ioc (0 : ℝ) ((N : ℝ≥0) : ℝ) ∩ ((↑) : ℝ≥0 → ℝ) '' S) = 0 := by
        rw [inter_comm, ← Measure.restrict_apply (hemb.measurableSet_image.mpr hS_meas),
          ← hmap_coe, hemb.map_apply, hemb.injective.preimage_image S]
        exact hS_null
      rw [ae_iff]
      refine measure_mono_null (fun u hu ↦ ?_) himg_null
      simp only [mem_ofPred_eq, not_imp] at hu
      exact ⟨hu.1, ⟨u.toNNReal, hsub hu.2, Real.coe_toNNReal u hu.1.1.le⟩⟩
    rw [← ae_all_iff] at hae_N
    have hzero : volume ({(0 : ℝ)}) = 0 := Real.volume_singleton
    filter_upwards [hae_N, compl_mem_ae_iff.mpr hzero] with u huN hu0 hu_nn
    rcases eq_or_lt_of_le hu_nn with rfl | hu_pos
    · exact False.elim (hu0 rfl)
    · obtain ⟨N, hN⟩ := exists_nat_gt u
      have hN' : u < ((N : ℝ≥0) : ℝ) := by simpa using hN
      exact huN N ⟨hu_pos, hN'.le⟩
  refine ⟨fun q hq ↦ hint_q q hq, hZ1_eq, fun p hp hpm ↦ (hZp_int_and_eq p hp hpm).2,
    fun q hq1 ↦ ?_,
    fun p hp hpm T ↦
      integrableOn_Ioc_of_integrable_timeMeasure ((hZp_int_and_eq p hp hpm).1 T).integral_prod_left,
    hae_higher, hcont2m, h2m_eq, h2m_Ioc⟩
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt
  · exact hcont2m
  · rcases q with _ | _ | q
    · simp_rw [pow_zero]; exact continuous_const
    · have h1 : (fun t : ℝ≥0 ↦ ∫ ω, (Z t ω ^ 1) ∂P) = fun t ↦ ∫ ω, (Z t ω) ∂P := by ext t; simp
      rw [h1]
      exact continuous_of_integral_Ioc
        (fun T ↦ integrableOn_Ioc_of_integrable_timeMeasure (hdrift1_int T).integral_prod_left)
        hZ1_eq
    · exact continuous_of_integral_Ioc
        (fun T ↦ integrableOn_Ioc_of_integrable_timeMeasure
          ((hZp_int_and_eq (q + 2) (by omega) hq1).1 T).integral_prod_left)
        ((hZp_int_and_eq (q + 2) (by omega) hq1).2)

/-- Forward derivative on `[0, ∞)` of `t ↦ ∫ Z t ^ p ∂P` for `2 ≤ p` and `p + 2 ≤ 2 * m`. -/
lemma hasDerivWithinAt_pow_of_polyDrift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {b c d : ℝ≥0 → ℝ} {ε : ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) (hε : 0 ≤ ε)
    (hZ : IsItoProcess ℱ W P Z (polyDrift b c d Z) (fun _ _ ↦ Real.sqrt (2 * ε)))
    {m p : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p) (hp1 : p + 2 ≤ 2 * m)
    (hint0 : Integrable (fun ω ↦ Z 0 ω ^ (2 * m)) P) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ ω, (Z s.toNNReal ω ^ p) ∂P)
      (∫ ω, polyPowDrift b c d ε p Z t ω ∂P) (Ici 0) t := by
  obtain ⟨hint_q, -, hZp_eq, hcont_q, -, -, -, -, -⟩ :=
    integral_pow_eq_of_polyDrift hb hc hd hε hZ hm hint0
  have hdecomp (s : ℝ≥0) :
      ∫ ω, polyPowDrift b c d ε p Z s ω ∂P =
        (p : ℝ) * b s * (∫ ω, (Z s ω ^ (p - 1)) ∂P) +
        (p : ℝ) * c s * (∫ ω, (Z s ω ^ p) ∂P) +
        (p : ℝ) * d s * (∫ ω, (Z s ω ^ (p + 1)) ∂P) -
        ((p : ℝ) / 3) * (∫ ω, (Z s ω ^ (p + 2)) ∂P) +
        ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * (∫ ω, (Z s ω ^ (p - 2)) ∂P) := by
    have hpt (ω : Ω) :
        polyPowDrift b c d ε p Z s ω =
          (p : ℝ) * b s * Z s ω ^ (p - 1) +
          (p : ℝ) * c s * Z s ω ^ p +
          (p : ℝ) * d s * Z s ω ^ (p + 1) -
          ((p : ℝ) / 3) * Z s ω ^ (p + 2) +
          ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * Z s ω ^ (p - 2) := by
      have hp1' : Z s ω ^ (p - 1) * Z s ω = Z s ω ^ p := by
        conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_add, pow_one]
      have hp2' : Z s ω ^ (p - 1) * Z s ω ^ 2 = Z s ω ^ (p + 1) := by
        conv_rhs => rw [show p + 1 = (p - 1) + 2 by omega, pow_add]
      have hp3' : Z s ω ^ (p - 1) * Z s ω ^ 3 = Z s ω ^ (p + 2) := by
        conv_rhs => rw [show p + 2 = (p - 1) + 3 by omega, pow_add]
      calc polyPowDrift b c d ε p Z s ω
        _ = (p : ℝ) * b s * Z s ω ^ (p - 1) +
            (p : ℝ) * c s * (Z s ω ^ (p - 1) * Z s ω) +
            (p : ℝ) * d s * (Z s ω ^ (p - 1) * Z s ω ^ 2) -
            ((p : ℝ) / 3) * (Z s ω ^ (p - 1) * Z s ω ^ 3) +
            ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * Z s ω ^ (p - 2) := by
            rw [polyPowDrift_apply, polyDrift_apply]; ring
        _ = _ := by rw [hp1', hp2', hp3']
    simp_rw [hpt]
    have i1 := (hint_q (p - 1) (by omega) s).const_mul ((p : ℝ) * b s)
    have i2 := (hint_q p (by omega) s).const_mul ((p : ℝ) * c s)
    have i3 := (hint_q (p + 1) (by omega) s).const_mul ((p : ℝ) * d s)
    have i4 := (hint_q (p + 2) hp1 s).const_mul ((p : ℝ) / 3)
    have i5 := (hint_q (p - 2) (by omega) s).const_mul (ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ))
    rw [integral_add (f := fun ω ↦ (p : ℝ) * b s * Z s ω ^ (p - 1) +
          (p : ℝ) * c s * Z s ω ^ p + (p : ℝ) * d s * Z s ω ^ (p + 1) -
          ((p : ℝ) / 3) * Z s ω ^ (p + 2))
        (g := fun ω ↦ ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * Z s ω ^ (p - 2))
        (((i1.add i2).add i3).sub i4) i5,
      integral_sub (f := fun ω ↦ (p : ℝ) * b s * Z s ω ^ (p - 1) +
          (p : ℝ) * c s * Z s ω ^ p + (p : ℝ) * d s * Z s ω ^ (p + 1))
        (g := fun ω ↦ ((p : ℝ) / 3) * Z s ω ^ (p + 2)) ((i1.add i2).add i3) i4,
      integral_add (f := fun ω ↦ (p : ℝ) * b s * Z s ω ^ (p - 1) + (p : ℝ) * c s * Z s ω ^ p)
        (g := fun ω ↦ (p : ℝ) * d s * Z s ω ^ (p + 1)) (i1.add i2) i3,
      integral_add (f := fun ω ↦ (p : ℝ) * b s * Z s ω ^ (p - 1))
        (g := fun ω ↦ (p : ℝ) * c s * Z s ω ^ p) i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
  have hg_cont : Continuous (fun s : ℝ≥0 ↦ ∫ ω, polyPowDrift b c d ε p Z s ω ∂P) := by
    simp_rw [hdecomp]
    exact (((((continuous_const.mul hb).mul (hcont_q (p - 1) (by omega))).add
      ((continuous_const.mul hc).mul (hcont_q p (by omega)))).add
      ((continuous_const.mul hd).mul (hcont_q (p + 1) (by omega)))).sub
      (continuous_const.mul (hcont_q (p + 2) hp1))).add
      (continuous_const.mul (hcont_q (p - 2) (by omega)))
  exact hasDerivWithinAt_of_integral_Ioc hg_cont (hZp_eq p hp (by omega)) t

end

end Papers.arxiv_2604_11134
