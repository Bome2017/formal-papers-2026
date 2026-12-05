module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, "Landau-type
   theorems for $K$-quasiregular harmonic mappings", arXiv:2607.04377,
   https://arxiv.org/abs/2607.04377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic
public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.HarmonicMapping.Elliptic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.HarmonicMapping.Bloch
import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Foundations: Dai--Pan Estimates, Bounded-Stretch Univalence, and Hyperbolic Rescaling

This module develops, under standard Lean axioms, the Section 2 preliminary lemmas and the
hyperbolic-growth rescaling engine underlying the Landau-type theorems for $K$-quasiregular
harmonic mappings in `arXiv:2607.04377`:

1. **Dai--Pan higher-order Schwarz--Pick and Wiener estimates**: normalized higher-derivative
   bounds $|h^{(n)}(z)/n!| \le (1 - |h(z)|^2)/((1 - |z|)^{n-1}(1 - |z|^2))$, Wiener's
   Maclaurin coefficient bound $|a_n| \le 1 - |a_0|^2$, scaled first-derivative estimates
   $|h'(z)| \le M(1 - |h(z)/M|^2)/(1 - |z|^2) \le M/(1 - |z|^2)$ for $|h| \le M$, and concrete
   counterexamples to the printed exponent-placement typo $(1 - |z|^{n-1})$.
2. **Quasiregular harmonic distortion helpers**: Wirtinger formulas on decomposed mappings
   $f = h + \overline{g}$, dilatation bounds
   $|\partial_{\bar z} f| \le \frac{K-1}{K+1}|\partial_z f|$ and
   $\Lambda_f \le \frac{2K}{K+1}|\partial_z f|$, and the Jacobian lower stretch bound
   $\lambda_f(0) \ge 1/\sqrt{K}$ when $J_f(0) = 1$.
3. **Huang (2014) / Liu--Chen (2018) sharp bounded-stretch lemma**:
   - Part (i) ($\Lambda_f \le 1$, $\lambda_f(0) = 1$): rotational/conjugate-rotational rigidity
     $f(z) = e^{i\theta} z$ or $f(z) = e^{i\theta}\overline{z}$, global univalence on $\mathbb{D}$,
     and sharpness of the unit schlicht disk.
   - Part (ii) ($\Lambda_f < M$ or $M > 1$ with $\Lambda_f \le M$): univalence on
     $\mathbb{D}_{1/M}$, radial sphere lower bound `boundedStretchSphereLowerBound M s`, and
     covering of the schlicht disk of radius $\sigma(M) = M + (M^3 - M)\log(1 - 1/M^2)$.

## Main declarations

* Dai--Pan estimates and typo witnesses:
  `Papers.arxiv_2607_04377.norm_iteratedDeriv_div_factorial_le_and_norm_coeff_le_of_hasSum`,
  `Papers.arxiv_2607_04377.norm_iteratedDeriv_div_factorial_le_of_norm_le_one`,
  `Papers.arxiv_2607_04377.norm_taylorCoeffAtZero_le_of_norm_le_one`,
  `Papers.arxiv_2607_04377.norm_deriv_le_mul_one_sub_sq_div_of_norm_le`,
  `Papers.arxiv_2607_04377.norm_deriv_le_div_one_sub_norm_sq_of_norm_le`,
  `Papers.arxiv_2607_04377.dai_pan_literal_typo_denom_eq_zero_at_one`,
  `Papers.arxiv_2607_04377.dai_pan_literal_typo_counterexample_three`.
* Bounded-stretch radii and Lemma 2.2:
  `Papers.arxiv_2607_04377.boundedStretchSchlichtRadius`,
  `Papers.arxiv_2607_04377.boundedStretchSphereLowerBound`,
  `Papers.arxiv_2607_04377.rigidity_of_maxDirectionalStretch_le_one`,
  `Papers.arxiv_2607_04377.eq_exp_mul_id_of_isSensePreservingOn_of_maxDirectionalStretch_le_one`,
  `Papers.arxiv_2607_04377.injOn_and_isSchlichtDisk_of_maxDirectionalStretch_le_one`,
  `Papers.arxiv_2607_04377.injOn_ball_inv_of_maxDirectionalStretch_le`,
  `isSchlichtDisk_boundedStretchSchlichtRadius_of_maxDirectionalStretch_le`,
  `Papers.arxiv_2607_04377.one_lt_and_injOn_and_isSchlichtDisk_of_maxDirectionalStretch_lt`.

## Source correspondence

In `P17_Allu_Biswas.tex`:
* Section 2, Lemma 2.1 (`\label{lem0}`, lines 165--167) and eq. (3.3) (`\label{a2a}`, lines
  230--232): Dai--Pan higher-order Schwarz--Pick inequality, Wiener coefficient bound, and scaled
  `M`-bounded derivative corollary.
* Section 2, Lemma 2.2 (`\label{lem14}`, lines 168--176): `boundedStretchSchlichtRadius`, Part (i)
  rigidity and unit-disk covering, and Part (ii) univalence on $\mathbb{D}_{1/M}$ and
  schlicht-disk covering.

## Formalization Notes

* **Section 2, Lemma 2.1 (`\label{lem0}`, line 166 of `arXiv:2607.04377`)**: The denominator is
  printed as $(1 - |z|^{n-1})(1 - |z|^2)$ instead of Dai--Pan's $(1 - |z|)^{n-1}(1 - |z|^2)$. At
  $n = 1$ the printed factor $1 - |z|^0 = 0$ vanishes identically (whereas line 231 applies the
  $n = 1$ case with denominator $1 - |z|^2$, corresponding to $(1 - |z|)^0 = 1$), and at $n = 3$,
  $z = 4/5$ the disk automorphism $h(w) = \frac{4/5 - w}{1 - (4/5)w}$ has positive printed
  denominator $(1 - (4/5)^2)^2 = 81/625 > 0$ yet satisfies $|h'''(4/5)/3!| = 10000/729 > 625/81 =
  (1 - |h(4/5)|^2)/((1 - |4/5|^2)(1 - |4/5|^2))$ (`dai_pan_literal_typo_counterexample_three`).
-/

public section

namespace Papers.arxiv_2607_04377

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Section 1: Dai--Pan Higher-Order Schwarz--Pick Inequality and Scaled Corollaries -/

section DaiPan

/-- Sharp Dai--Pan higher-order Schwarz--Pick bound and Wiener coefficient bound for a holomorphic
function $h(z) = \sum_{n=0}^\infty a_n z^n$ on the open unit disk with $|h(z)| \le 1$. -/
theorem norm_iteratedDeriv_div_factorial_le_and_norm_coeff_le_of_hasSum
    {h : ℂ → ℂ} {a : ℕ → ℂ} {n : ℕ} {z : ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1))
    (ha : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * w ^ k) (h w))
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ 1)
    (hn : 1 ≤ n) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖iteratedDeriv n h z / (n.factorial : ℂ)‖ ≤
        (1 - ‖h z‖ ^ 2) / ((1 - ‖z‖) ^ (n - 1) * (1 - ‖z‖ ^ 2)) ∧
      ‖a n‖ ≤ 1 - ‖a 0‖ ^ 2 := by
  have hschur : IsDiskSchur h := isDiskSchur_iff.mpr ⟨hh, hbound⟩
  have hderiv : ‖iteratedDeriv n h z / (n.factorial : ℂ)‖ ≤
      (1 - ‖h z‖ ^ 2) / ((1 - ‖z‖) ^ (n - 1) * (1 - ‖z‖ ^ 2)) := by
    rw [norm_div, Complex.norm_natCast]
    exact hschur.norm_iteratedDeriv_div_factorial_le hn hz
  have han : a n = taylorCoeffZero h n :=
    (taylorCoeffZero_eq_of_hasSum_on_ball ha n).symm
  have ha0 : a 0 = taylorCoeffZero h 0 :=
    (taylorCoeffZero_eq_of_hasSum_on_ball ha 0).symm
  rw [han, ha0]
  exact ⟨hderiv, hschur.norm_taylorCoeffZero_le hn⟩

/-- Sharp Dai--Pan higher-order Schwarz--Pick estimate on `Metric.ball (0 : ℂ) 1` for functions
holomorphic and bounded in norm by `1`. -/
theorem norm_iteratedDeriv_div_factorial_le_of_norm_le_one
    {h : ℂ → ℂ} {n : ℕ} {z : ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1))
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ 1)
    (hn : 1 ≤ n) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖iteratedDeriv n h z / (n.factorial : ℂ)‖ ≤
      (1 - ‖h z‖ ^ 2) / ((1 - ‖z‖) ^ (n - 1) * (1 - ‖z‖ ^ 2)) := by
  rw [norm_div, Complex.norm_natCast]
  exact (isDiskSchur_iff.mpr ⟨hh, hbound⟩).norm_iteratedDeriv_div_factorial_le hn hz

/-- Wiener's Maclaurin coefficient estimate
`‖taylorCoeffAtZero h n‖ ≤ 1 - ‖taylorCoeffAtZero h 0‖ ^ 2` for `1 ≤ n` when `h` is holomorphic
on `Metric.ball 0 1` with `‖h w‖ ≤ 1`. -/
theorem norm_taylorCoeffAtZero_le_of_norm_le_one
    {h : ℂ → ℂ} {n : ℕ}
    (hh : DifferentiableOn ℂ h (ball 0 1))
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ 1) (hn : 1 ≤ n) :
    ‖taylorCoeffAtZero h n‖ ≤ 1 - ‖taylorCoeffAtZero h 0‖ ^ 2 := by
  have heq : ∀ k : ℕ, taylorCoeffAtZero h k = taylorCoeffZero h k := fun k ↦ by
    rw [taylorCoeffAtZero_def, taylorCoeffZero_def, div_eq_inv_mul, mul_comm]
  rw [heq n, heq 0]
  exact (isDiskSchur_iff.mpr ⟨hh, hbound⟩).norm_taylorCoeffZero_le hn

/-- Scaled first-order Schwarz--Pick inequality: if `h` is holomorphic on `Metric.ball 0 1` with
`‖h w‖ ≤ M` (`0 < M`), then `‖deriv h z‖ ≤ M * (1 - ‖h z / M‖ ^ 2) / (1 - ‖z‖ ^ 2)` on
`Metric.ball 0 1`. -/
theorem norm_deriv_le_mul_one_sub_sq_div_of_norm_le
    {h : ℂ → ℂ} {M : ℝ} {z : ℂ} (hM : 0 < M)
    (hh : DifferentiableOn ℂ h (ball 0 1))
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ M)
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv h z‖ ≤ M * (1 - ‖h z / (M : ℂ)‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
  let q : ℂ → ℂ := fun w ↦ h w / (M : ℂ)
  have hq_schur : IsDiskSchur q := by
    rw [isDiskSchur_iff]
    refine ⟨hh.div_const (M : ℂ), fun w hw ↦ ?_⟩
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_le_one hM]
    exact hbound w hw
  have hderiv_q : deriv q z = deriv h z / (M : ℂ) := by
    have hhz : HasDerivAt h (deriv h z) z :=
      (hh.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hhz.div_const (M : ℂ)).deriv
  have hsp := hq_schur.norm_deriv_le hz
  rw [hderiv_q, norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le,
    div_le_iff₀ hM] at hsp
  calc
    ‖deriv h z‖ ≤ (1 - ‖q z‖ ^ 2) / (1 - ‖z‖ ^ 2) * M := hsp
    _ = M * (1 - ‖h z / (M : ℂ)‖ ^ 2) / (1 - ‖z‖ ^ 2) := by dsimp only [q]; ring

/-- Hyperbolic first-derivative growth estimate `‖deriv h z‖ ≤ M / (1 - ‖z‖ ^ 2)` on
`Metric.ball 0 1` from `‖h w‖ ≤ M` (holding without any prior positivity assumption on `M`). -/
theorem norm_deriv_le_div_one_sub_norm_sq_of_norm_le
    {h : ℂ → ℂ} {M : ℝ} {z : ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1))
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ M)
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv h z‖ ≤ M / (1 - ‖z‖ ^ 2) := by
  have hM_nn : 0 ≤ M := (norm_nonneg (h 0)).trans (hbound 0 (mem_ball_self zero_lt_one))
  rcases hM_nn.eq_or_lt with rfl | hM_pos
  · have hzero : EqOn h 0 (ball 0 1) := fun w hw ↦
      norm_le_zero_iff.mp (hbound w hw)
    have hev : h =ᶠ[𝓝 z] (0 : ℂ → ℂ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hzero
    rw [hev.deriv_eq, Pi.zero_def, deriv_const, norm_zero, zero_div]
  · have h1 := norm_deriv_le_mul_one_sub_sq_div_of_norm_le hM_pos hh hbound hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hden : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    refine h1.trans ?_
    refine div_le_div_of_nonneg_right ?_ hden.le
    nlinarith [sq_nonneg ‖h z / (M : ℂ)‖]

/-- At `n = 1`, the literal factor `1 - ‖z‖ ^ (n - 1)` vanishes identically for every `z : ℂ`,
making the unparenthesized denominator zero and falsifying the literal inequality on `id` at `0`. -/
theorem dai_pan_literal_typo_denom_eq_zero_at_one :
    (∀ z : ℂ, 1 - ‖z‖ ^ (1 - 1 : ℕ) = 0) ∧
      DifferentiableOn ℂ (id : ℂ → ℂ) (ball 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖(id : ℂ → ℂ) w‖ ≤ 1) ∧
      (1 - ‖(id : ℂ → ℂ) 0‖ ^ 2) /
          ((1 - ‖(0 : ℂ)‖ ^ (1 - 1 : ℕ)) * (1 - ‖(0 : ℂ)‖ ^ 2)) <
        ‖iteratedDeriv 1 (id : ℂ → ℂ) 0 / ((1 : ℕ).factorial : ℂ)‖ := by
  refine ⟨fun z ↦ by simp, differentiableOn_id,
    fun w hw ↦ (mem_ball_zero_iff.mp hw).le, ?_⟩
  simp [iteratedDeriv_one]

/-- Non-degenerate counterexample (`n = 3`, `z = 4 / 5`) to the literal `(1 - |z|^{n-1})`
denominator: `h = Complex.diskMoebiusSub (4 / 5)` is holomorphic on `Metric.ball 0 1` with
convergent Maclaurin series and `‖h w‖ ≤ 1`, the literal denominator at `z = 4 / 5` is strictly
positive (`81 / 625 > 0`), yet `‖h'''(4 / 5) / 3!‖ = 10000 / 729 > 625 / 81`. -/
theorem dai_pan_literal_typo_counterexample_three :
    let h : ℂ → ℂ := diskMoebiusSub (4 / 5)
    let z : ℂ := ((4 / 5 : ℝ) : ℂ)
    DifferentiableOn ℂ h (ball 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ 1) ∧
      (∃ a : ℕ → ℂ, ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * w ^ k) (h w)) ∧
      z ∈ ball (0 : ℂ) 1 ∧
      0 < (1 - ‖z‖ ^ (3 - 1 : ℕ)) * (1 - ‖z‖ ^ 2) ∧
      (1 - ‖h z‖ ^ 2) / ((1 - ‖z‖ ^ (3 - 1 : ℕ)) * (1 - ‖z‖ ^ 2)) <
        ‖iteratedDeriv 3 h z / ((3 : ℕ).factorial : ℂ)‖ := by
  intro h z
  have ha_Icc : (4 / 5 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have ha_Ioo : (4 / 5 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have ha_Ico : (4 / 5 : ℝ) ∈ Ico (0 : ℝ) 1 := by constructor <;> norm_num
  have hschur : IsDiskSchur h := isDiskSchur_diskMoebiusSub ha_Icc
  have hz_norm : ‖z‖ = 4 / 5 := by
    dsimp only [z]
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hz_mem : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; norm_num
  have hhz : h z = 0 := by
    dsimp only [h, z]
    rw [diskMoebiusSub_apply, sub_self, zero_div]
  have hval : ‖iteratedDeriv 3 h z / ((3 : ℕ).factorial : ℂ)‖ = 10000 / 729 := by
    rw [norm_div, Complex.norm_natCast]
    have h1 := norm_iteratedDeriv_diskMoebiusSub_div_factorial ha_Ico ha_Ico (n := 3) (by decide)
    dsimp only [h, z]
    rw [h1]
    norm_num
  refine ⟨hschur.differentiableOn, fun w hw ↦ hschur.norm_le_one hw,
    ⟨_, fun w hw ↦ hasSum_diskMoebiusSub ha_Ioo hw⟩, hz_mem, ?_, ?_⟩
  · rw [hz_norm]; norm_num
  · rw [hval, hhz, hz_norm]; norm_num

end DaiPan

/-! ### Section 2: Quasiregular Harmonic Stretch and Decomposition Helpers -/

section QuasiregularHelpers

/-- On an open set `Ω`, a mapping agreeing with `h + conj g` (where `h, g` are holomorphic on `Ω`)
has holomorphic Wirtinger derivative `deriv h`. -/
theorem planarWirtingerDeriv_eq_of_eqOn_add_conj {f h g : ℂ → ℂ} {Ω : Set ℂ} {z : ℂ}
    (hΩ : IsOpen Ω) (hh : DifferentiableOn ℂ h Ω) (hg : DifferentiableOn ℂ g Ω)
    (hfg : ∀ w ∈ Ω, f w = h w + conj (g w)) (hz : z ∈ Ω) :
    planarWirtingerDeriv f z = deriv h z := by
  have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
    Filter.eventually_of_mem (hΩ.mem_nhds hz) hfg
  rw [hev.planarWirtingerDeriv,
    planarWirtingerDeriv_add_conj (hh.differentiableAt (hΩ.mem_nhds hz))
      (hg.differentiableAt (hΩ.mem_nhds hz))]

/-- On an open set `Ω`, a mapping agreeing with `h + conj g` (where `h, g` are holomorphic on `Ω`)
has antiholomorphic Wirtinger derivative `conj (deriv g)`. -/
theorem planarWirtingerDerivBar_eq_of_eqOn_add_conj {f h g : ℂ → ℂ} {Ω : Set ℂ} {z : ℂ}
    (hΩ : IsOpen Ω) (hh : DifferentiableOn ℂ h Ω) (hg : DifferentiableOn ℂ g Ω)
    (hfg : ∀ w ∈ Ω, f w = h w + conj (g w)) (hz : z ∈ Ω) :
    planarWirtingerDerivBar f z = conj (deriv g z) := by
  have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
    Filter.eventually_of_mem (hΩ.mem_nhds hz) hfg
  rw [hev.planarWirtingerDerivBar,
    planarWirtingerDerivBar_add_conj (hh.differentiableAt (hΩ.mem_nhds hz))
      (hg.differentiableAt (hΩ.mem_nhds hz))]

/-- On an open set `Ω`, a mapping agreeing with `h + conj g` has maximal directional stretch
`‖deriv h z‖ + ‖deriv g z‖`. -/
theorem maxDirectionalStretch_eq_of_eqOn_add_conj {f h g : ℂ → ℂ} {Ω : Set ℂ} {z : ℂ}
    (hΩ : IsOpen Ω) (hh : DifferentiableOn ℂ h Ω) (hg : DifferentiableOn ℂ g Ω)
    (hfg : ∀ w ∈ Ω, f w = h w + conj (g w)) (hz : z ∈ Ω) :
    maxDirectionalStretch f z = ‖deriv h z‖ + ‖deriv g z‖ := by
  rw [maxDirectionalStretch_apply, planarWirtingerDeriv_eq_of_eqOn_add_conj hΩ hh hg hfg hz,
    planarWirtingerDerivBar_eq_of_eqOn_add_conj hΩ hh hg hfg hz, norm_conj]

/-- On an open set `Ω`, a mapping agreeing with `h + conj g` has minimal directional stretch
`|‖deriv h z‖ - ‖deriv g z‖|`. -/
theorem minDirectionalStretch_eq_of_eqOn_add_conj {f h g : ℂ → ℂ} {Ω : Set ℂ} {z : ℂ}
    (hΩ : IsOpen Ω) (hh : DifferentiableOn ℂ h Ω) (hg : DifferentiableOn ℂ g Ω)
    (hfg : ∀ w ∈ Ω, f w = h w + conj (g w)) (hz : z ∈ Ω) :
    minDirectionalStretch f z = |‖deriv h z‖ - ‖deriv g z‖| := by
  rw [minDirectionalStretch_apply, planarWirtingerDeriv_eq_of_eqOn_add_conj hΩ hh hg hfg hz,
    planarWirtingerDerivBar_eq_of_eqOn_add_conj hΩ hh hg hfg hz, norm_conj]

/-- Pointwise dilatation bound `‖∂_{\bar z} f z‖ ≤ ((K - 1) / (K + 1)) * ‖∂_z f z‖` for a
`K`-quasiregular harmonic mapping on `Ω`. -/
theorem norm_planarWirtingerDerivBar_le_of_isQuasiregularHarmonicOn
    {K : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ} {z : ℂ}
    (hqr : IsQuasiregularHarmonicOn K f Ω) (hz : z ∈ Ω) :
    ‖planarWirtingerDerivBar f z‖ ≤ ((K - 1) / (K + 1)) * ‖planarWirtingerDeriv f z‖ := by
  have hK : 1 ≤ K := hqr.1
  have hsense : ‖planarWirtingerDerivBar f z‖ < ‖planarWirtingerDeriv f z‖ := hqr.2.1 z hz
  have hstretch := hqr.2.2.2 z hz
  rw [maxDirectionalStretch_apply, minDirectionalStretch_apply,
    abs_of_nonneg (sub_nonneg.mpr hsense.le)] at hstretch
  have hK1 : 0 < K + 1 := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hK1]
  linarith

/-- Pointwise maximal-stretch bound `Λ_f(z) ≤ (2 * K / (K + 1)) * ‖∂_z f z‖` for a
`K`-quasiregular harmonic mapping on `Ω`. -/
theorem maxDirectionalStretch_le_two_mul_div_of_isQuasiregularHarmonicOn
    {K : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ} {z : ℂ}
    (hqr : IsQuasiregularHarmonicOn K f Ω) (hz : z ∈ Ω) :
    maxDirectionalStretch f z ≤ (2 * K / (K + 1)) * ‖planarWirtingerDeriv f z‖ := by
  have hbar := norm_planarWirtingerDerivBar_le_of_isQuasiregularHarmonicOn hqr hz
  have hK1 : 0 < K + 1 := by linarith [hqr.1]
  rw [maxDirectionalStretch_apply]
  calc
    ‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖
        ≤ ‖planarWirtingerDeriv f z‖ + ((K - 1) / (K + 1)) * ‖planarWirtingerDeriv f z‖ :=
          add_le_add_right hbar _
    _ = (2 * K / (K + 1)) * ‖planarWirtingerDeriv f z‖ := by
          field_simp [hK1.ne']; ring

/-- For any sense-preserving mapping `f` on `Ω`, `minDirectionalStretch f z ≤ ‖∂_z f z‖` at every
`z ∈ Ω`. -/
theorem minDirectionalStretch_le_norm_planarWirtingerDeriv
    {f : ℂ → ℂ} {Ω : Set ℂ} {z : ℂ}
    (hsense : IsSensePreservingOn f Ω) (hz : z ∈ Ω) :
    minDirectionalStretch f z ≤ ‖planarWirtingerDeriv f z‖ := by
  have hlt : ‖planarWirtingerDerivBar f z‖ < ‖planarWirtingerDeriv f z‖ := hsense z hz
  rw [minDirectionalStretch_apply, abs_of_nonneg (sub_nonneg.mpr hlt.le)]
  linarith [norm_nonneg (planarWirtingerDerivBar f z)]

/-- If `f` is `K`-quasiregular harmonic on `Ω` and `complexJacobian f z = 1` at `z ∈ Ω`, then
`1 / Real.sqrt K ≤ minDirectionalStretch f z`. -/
theorem one_div_sqrt_le_minDirectionalStretch_of_complexJacobian_eq_one
    {K : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ} {z : ℂ}
    (hqr : IsQuasiregularHarmonicOn K f Ω) (hz : z ∈ Ω) (hJ : complexJacobian f z = 1) :
    1 / Real.sqrt K ≤ minDirectionalStretch f z := by
  have hK_pos : 0 < K := by linarith [hqr.1]
  have hsqrt_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hprod : maxDirectionalStretch f z * minDirectionalStretch f z = 1 := by
    rw [maxDirectionalStretch_mul_minDirectionalStretch_eq_complexJacobian (by linarith), hJ]
  have hle : maxDirectionalStretch f z ≤ K * minDirectionalStretch f z := hqr.2.2.2 z hz
  have hlam_nn : 0 ≤ minDirectionalStretch f z := minDirectionalStretch_nonneg f z
  have hsq : 1 ≤ K * minDirectionalStretch f z ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hle hlam_nn]
  rw [div_le_iff₀ hsqrt_pos]
  have hsq' : 1 ^ 2 ≤ (minDirectionalStretch f z * Real.sqrt K) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK_pos.le]
    linarith
  simpa using (sq_le_sq₀ zero_le_one (mul_nonneg hlam_nn hsqrt_pos.le)).mp hsq'

/-- Decomposed dilatation bound `‖deriv g z‖ ≤ ((K - 1) / (K + 1)) * ‖deriv h z‖` for a
`K`-quasiregular harmonic mapping `f = h + conj g` on an open set `Ω`. -/
theorem norm_deriv_le_of_isQuasiregularHarmonicOn_add_conj
    {K : ℝ} {f h g : ℂ → ℂ} {Ω : Set ℂ} {z : ℂ}
    (hΩ : IsOpen Ω) (hqr : IsQuasiregularHarmonicOn K f Ω)
    (hh : DifferentiableOn ℂ h Ω) (hg : DifferentiableOn ℂ g Ω)
    (hfg : ∀ w ∈ Ω, f w = h w + conj (g w)) (hz : z ∈ Ω) :
    ‖deriv g z‖ ≤ ((K - 1) / (K + 1)) * ‖deriv h z‖ := by
  have hbar := norm_planarWirtingerDerivBar_le_of_isQuasiregularHarmonicOn hqr hz
  rwa [planarWirtingerDeriv_eq_of_eqOn_add_conj hΩ hh hg hfg hz,
    planarWirtingerDerivBar_eq_of_eqOn_add_conj hΩ hh hg hfg hz, norm_conj] at hbar

/-- Decomposed maximal-stretch bound `Λ_f(z) ≤ (2 * K / (K + 1)) * ‖deriv h z‖` for a
`K`-quasiregular harmonic mapping `f = h + conj g` on an open set `Ω`. -/
theorem maxDirectionalStretch_le_of_isQuasiregularHarmonicOn_add_conj
    {K : ℝ} {f h g : ℂ → ℂ} {Ω : Set ℂ} {z : ℂ}
    (hΩ : IsOpen Ω) (hqr : IsQuasiregularHarmonicOn K f Ω)
    (hh : DifferentiableOn ℂ h Ω) (hg : DifferentiableOn ℂ g Ω)
    (hfg : ∀ w ∈ Ω, f w = h w + conj (g w)) (hz : z ∈ Ω) :
    maxDirectionalStretch f z ≤ (2 * K / (K + 1)) * ‖deriv h z‖ := by
  have h := maxDirectionalStretch_le_two_mul_div_of_isQuasiregularHarmonicOn hqr hz
  rwa [planarWirtingerDeriv_eq_of_eqOn_add_conj hΩ hh hg hfg hz] at h

end QuasiregularHelpers

/-! ### Section 3: Huang (2014) / Liu--Chen (2018) Bounded-Stretch Univalence and Covering -/

section BoundedStretch

/-- Sharp schlicht-disk radius $\sigma(M) = M + (M^3 - M) \log(1 - 1 / M^2)$ for harmonic mappings
on the unit disk with `f 0 = 0`, `minDirectionalStretch f 0 = 1`, and
`maxDirectionalStretch f z ≤ M` (`1 < M`). -/
@[expose] noncomputable def boundedStretchSchlichtRadius (M : ℝ) : ℝ :=
  M + (M ^ 3 - M) * Real.log (1 - 1 / M ^ 2)

/-- Definitional formula for `boundedStretchSchlichtRadius`. -/
lemma boundedStretchSchlichtRadius_def (M : ℝ) :
    boundedStretchSchlichtRadius M = M + (M ^ 3 - M) * Real.log (1 - 1 / M ^ 2) := rfl

/-- Factored algebraic form `M * (1 + (M ^ 2 - 1) * Real.log (1 - 1 / M ^ 2))` of
`boundedStretchSchlichtRadius M`. -/
lemma boundedStretchSchlichtRadius_eq_mul (M : ℝ) :
    boundedStretchSchlichtRadius M =
      M * (1 + (M ^ 2 - 1) * Real.log (1 - 1 / M ^ 2)) := by
  rw [boundedStretchSchlichtRadius_def]; ring

/-- Radial sphere lower-bound profile `s + (M ^ 2 - 1) * (s + M * Real.log (1 - s / M))` for a
harmonic mapping on `Metric.sphere 0 s` (`0 < s ≤ 1 / M`, `1 < M`). -/
@[expose] noncomputable def boundedStretchSphereLowerBound (M s : ℝ) : ℝ :=
  s + (M ^ 2 - 1) * (s + M * Real.log (1 - s / M))

/-- Definitional formula for `boundedStretchSphereLowerBound`. -/
lemma boundedStretchSphereLowerBound_def (M s : ℝ) :
    boundedStretchSphereLowerBound M s =
      s + (M ^ 2 - 1) * (s + M * Real.log (1 - s / M)) := rfl

/-- At `s = 1 / M` (`M ≠ 0`), `boundedStretchSphereLowerBound M (1 / M)` coincides with
`boundedStretchSchlichtRadius M`. -/
theorem boundedStretchSphereLowerBound_inv_eq {M : ℝ} (hM : M ≠ 0) :
    boundedStretchSphereLowerBound M (1 / M) = boundedStretchSchlichtRadius M := by
  rw [boundedStretchSphereLowerBound_def, boundedStretchSchlichtRadius_def]
  have hlog : (1 / M) / M = 1 / M ^ 2 := by field_simp [hM]
  rw [hlog]
  field_simp [hM]; ring

private lemma hasDerivAt_boundedStretchSphereLowerBound {M t : ℝ}
    (hM : M ≠ 0) (ht : 1 - t / M ≠ 0) :
    HasDerivAt (boundedStretchSphereLowerBound M)
      (1 - M * (1 - (1 / M) ^ 2) * t / (1 - (1 / M) * t)) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u / M) (-(1 / M)) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).div_const M).const_sub 1
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u / M)) (-(1 / M) / (1 - t / M)) t :=
    hlin.log ht
  have hcomb : HasDerivAt (fun u : ℝ ↦ u + (M ^ 2 - 1) * (u + M * Real.log (1 - u / M)))
      (1 + (M ^ 2 - 1) * (1 + M * (-(1 / M) / (1 - t / M)))) t :=
    (hasDerivAt_id t).add (((hasDerivAt_id t).add (hlog.const_mul M)).const_mul (M ^ 2 - 1))
  refine hcomb.congr_deriv ?_
  have ht' : 1 - 1 / M * t ≠ 0 := by convert ht using 1; ring
  have hMt : M - t ≠ 0 := fun h0 ↦ ht (by
    have heq : t = M := (sub_eq_zero.mp h0).symm
    rw [heq, div_self hM, sub_self])
  have h1 : 1 - t / M = 1 - 1 / M * t := by ring
  rw [h1]
  field_simp [hM, ht']
  have hM2 : M * (M - t)⁻¹ + M ^ 2 - M ^ 3 * (M - t)⁻¹ -
      (1 - M ^ 2 * t * (M - t)⁻¹ + t * (M - t)⁻¹) =
      (M - t) * (1 + M * t) * ((M - t) * (M - t)⁻¹ - 1) := by
    field_simp [hMt]
    ring
  rw [mul_inv_cancel₀ hMt, sub_self, mul_zero] at hM2
  linarith

/-- Integral characterization of `boundedStretchSphereLowerBound M s` for `0 < M` and `s < M`. -/
theorem integral_eq_boundedStretchSphereLowerBound {M s : ℝ} (hM : 0 < M)
    (hs0 : 0 ≤ s) (hsM : s < M) :
    (∫ t in (0 : ℝ)..s, (1 - M * (1 - (1 / M) ^ 2) * t / (1 - (1 / M) * t))) =
      boundedStretchSphereLowerBound M s := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) s, 0 < 1 - t / M := fun t ht ↦ by
    have : t / M < 1 := (div_lt_one hM).mpr (ht.2.trans_lt hsM)
    linarith
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) s,
      HasDerivAt (boundedStretchSphereLowerBound M)
        (1 - M * (1 - (1 / M) ^ 2) * t / (1 - (1 / M) * t)) t := by
    intro t ht
    rw [uIcc_of_le hs0] at ht
    exact hasDerivAt_boundedStretchSphereLowerBound hM.ne' (hpos t ht).ne'
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 - M * (1 - (1 / M) ^ 2) * t / (1 - (1 / M) * t))
      (uIcc (0 : ℝ) s) := by
    rw [uIcc_of_le hs0]
    refine continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun t ht ↦ ?_)
    have h1 : 1 - 1 / M * t = 1 - t / M := by ring
    rw [h1]; exact (hpos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp [boundedStretchSphereLowerBound_def]

/-- Integral characterization of `boundedStretchSchlichtRadius M` for `1 < M`. -/
theorem integral_eq_boundedStretchSchlichtRadius {M : ℝ} (hM : 1 < M) :
    (∫ t in (0 : ℝ)..(1 / M), (1 - M * (1 - (1 / M) ^ 2) * t / (1 - (1 / M) * t))) =
      boundedStretchSchlichtRadius M := by
  have hM_pos : 0 < M := by linarith
  have hlt : 1 / M < M := by
    have : 1 / M < 1 := (div_lt_one hM_pos).mpr hM
    linarith
  rw [integral_eq_boundedStretchSphereLowerBound hM_pos (by positivity) hlt,
    boundedStretchSphereLowerBound_inv_eq hM_pos.ne']

/-- Linear lower bound `s / 2 ≤ boundedStretchSphereLowerBound M s` for `1 < M` and
`0 ≤ s ≤ 1 / M`. -/
theorem half_le_boundedStretchSphereLowerBound {M s : ℝ} (hM : 1 < M)
    (hs0 : 0 ≤ s) (hsM : s ≤ 1 / M) :
    s / 2 ≤ boundedStretchSphereLowerBound M s := by
  have hM_pos : 0 < M := by linarith
  have hs_lt_M : s < M := hsM.trans_lt (by
    have : 1 / M < 1 := (div_lt_one hM_pos).mpr hM
    linarith)
  rw [← integral_eq_boundedStretchSphereLowerBound hM_pos hs0 hs_lt_M]
  have hlin_int : (∫ t in (0 : ℝ)..s, (1 - M * t)) = s - M * s ^ 2 / 2 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun u : ℝ ↦ u - M * u ^ 2 / 2) (1 - M * t) t := fun t _ ↦ by
      have h1 := ((hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).const_mul M).div_const 2))
      exact h1.congr_deriv (by simp; ring)
    have hc : Continuous (fun t : ℝ ↦ 1 - M * t) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 s)]
    ring
  have hdom : ∀ t ∈ Icc (0 : ℝ) s,
      1 - M * t ≤ 1 - M * (1 - (1 / M) ^ 2) * t / (1 - (1 / M) * t) := by
    intro t ht
    have ht_inv : t ≤ 1 / M := ht.2.trans hsM
    have hden : 0 < 1 - (1 / M) * t := by
      have : (1 / M) * t < 1 := by
        have h1M : 1 / M < 1 := (div_lt_one hM_pos).mpr hM
        nlinarith [ht.1]
      linarith
    have hnum_le : (1 - (1 / M) ^ 2) * t ≤ (1 - (1 / M) * t) * t := by
      refine mul_le_mul_of_nonneg_right ?_ ht.1
      have : (1 / M) * t ≤ (1 / M) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left ht_inv (by positivity)
      linarith
    have hdiv_le : (1 - (1 / M) ^ 2) * t / (1 - (1 / M) * t) ≤ t :=
      (div_le_iff₀ hden).mpr (by linarith)
    have hmul_le : M * ((1 - (1 / M) ^ 2) * t / (1 - (1 / M) * t)) ≤ M * t :=
      mul_le_mul_of_nonneg_left hdiv_le hM_pos.le
    rw [mul_div_assoc', ← mul_assoc] at hmul_le
    linarith
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ 1 - M * (1 - (1 / M) ^ 2) * t / (1 - (1 / M) * t)) volume 0 s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs0]
    refine continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun t ht ↦ ?_)
    have : (1 / M) * t < 1 := by
      have h1M : 1 / M < 1 := (div_lt_one hM_pos).mpr hM
      nlinarith [ht.1, ht.2.trans hsM]
    linarith
  have hc : Continuous (fun t : ℝ ↦ 1 - M * t) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on hs0 (hc.intervalIntegrable 0 s) hint_rhs hdom
  rw [hlin_int] at hmono
  have hMs : M * s ≤ 1 := (le_div_iff₀' hM_pos).mp hsM
  nlinarith

/-- Strict positivity of `boundedStretchSphereLowerBound M s` for `1 < M` and `0 < s ≤ 1 / M`. -/
theorem boundedStretchSphereLowerBound_pos {M s : ℝ} (hM : 1 < M)
    (hs0 : 0 < s) (hsM : s ≤ 1 / M) :
    0 < boundedStretchSphereLowerBound M s :=
  (half_pos hs0).trans_le (half_le_boundedStretchSphereLowerBound hM hs0.le hsM)

/-- Lower bound `1 / (2 * M) ≤ boundedStretchSchlichtRadius M` for `1 < M`. -/
theorem half_inv_le_boundedStretchSchlichtRadius {M : ℝ} (hM : 1 < M) :
    1 / (2 * M) ≤ boundedStretchSchlichtRadius M := by
  have hM_pos : 0 < M := by linarith
  rw [← boundedStretchSphereLowerBound_inv_eq hM_pos.ne']
  exact (le_of_eq (by ring : 1 / (2 * M) = (1 / M) / 2)).trans
    (half_le_boundedStretchSphereLowerBound hM (by positivity) le_rfl)

/-- For `1 < M`, `boundedStretchSchlichtRadius M` is strictly positive. -/
theorem boundedStretchSchlichtRadius_pos {M : ℝ} (hM : 1 < M) :
    0 < boundedStretchSchlichtRadius M :=
  (div_pos one_pos (by linarith)).trans_le (half_inv_le_boundedStretchSchlichtRadius hM)

/-! #### Part (i): Rigidity and Unit-Disk Covering for `maxDirectionalStretch ≤ 1` -/

/-- Rotational or conjugate-rotational rigidity of harmonic mappings on `Metric.ball 0 1` with
`f 0 = 0`, `minDirectionalStretch f 0 = 1`, and `maxDirectionalStretch f z ≤ 1`. -/
theorem rigidity_of_maxDirectionalStretch_le_one {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ 1) :
    (∃ θ : ℝ, ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp ((θ : ℂ) * I) * z) ∨
      (∃ θ : ℝ, ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp ((θ : ℂ) * I) * conj z) := by
  obtain ⟨h, g, hh_an, hg_an, hg0, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  have hh : DifferentiableOn ℂ h (ball 0 1) := hh_an.differentiableOn
  have hg : DifferentiableOn ℂ g (ball 0 1) := hg_an.differentiableOn
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hh0 : h 0 = 0 := by
    have h0 := hfg 0 h0_mem
    rw [hf0, hg0, map_zero, add_zero] at h0
    exact h0.symm
  have hmin0 : |‖deriv h 0‖ - ‖deriv g 0‖| = 1 := by
    rw [← minDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh hg hfg h0_mem]
    exact hlam0
  have hsum_le : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ + ‖deriv g z‖ ≤ 1 := fun z hz ↦ by
    rw [← maxDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh hg hfg hz]
    exact hbound z hz
  have hsum0 := hsum_le 0 h0_mem
  rcases le_or_gt ‖deriv g 0‖ ‖deriv h 0‖ with hgh | hgh
  · left
    have hdh0_norm : ‖deriv h 0‖ = 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hgh)] at hmin0
      linarith [norm_nonneg (deriv g 0)]
    have hdh_schur : IsDiskSchur (deriv h) :=
      isDiskSchur_iff.mpr ⟨hh_an.deriv.differentiableOn, fun z hz ↦
        (le_add_of_nonneg_right (norm_nonneg _)).trans (hsum_le z hz)⟩
    have hdh_const := hdh_schur.eqOn_const_of_norm_eq_one h0_mem hdh0_norm
    have hdg_zero : ∀ z ∈ ball (0 : ℂ) 1, deriv g z = 0 := fun z hz ↦ by
      have hz_sum := hsum_le z hz
      have hdh_z : ‖deriv h z‖ = 1 := by rw [hdh_const hz, Function.const_apply, hdh0_norm]
      exact norm_le_zero_iff.mp (by linarith [norm_nonneg (deriv g z)])
    have hg_eq : ∀ z ∈ ball (0 : ℂ) 1, g z = 0 := fun z hz ↦ by
      have hc := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        hg hdg_zero hz h0_mem
      rwa [hg0] at hc
    have hh_eq : ∀ z ∈ ball (0 : ℂ) 1, h z = deriv h 0 * z := fun z hz ↦ by
      let φ : ℂ → ℂ := fun w ↦ h w - deriv h 0 * w
      have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) :=
        hh.sub (differentiableOn_id.const_mul (deriv h 0))
      have hφ_deriv : ∀ w ∈ ball (0 : ℂ) 1, deriv φ w = 0 := fun w hw ↦ by
        have hd : HasDerivAt (fun u : ℂ ↦ h u - deriv h 0 * u) (deriv h w - deriv h 0) w := by
          have hd1 := (hh.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
          have hd2 : HasDerivAt (fun u : ℂ ↦ deriv h 0 * u) (deriv h 0) w := by
            simpa using (hasDerivAt_id w).const_mul (deriv h 0)
          exact hd1.sub hd2
        change deriv (fun u : ℂ ↦ h u - deriv h 0 * u) w = 0
        rw [hd.deriv, hdh_const hw, Function.const_apply, sub_self]
      have hc := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        hφ_diff hφ_deriv hz h0_mem
      dsimp only [φ] at hc
      rw [hh0, mul_zero, sub_zero] at hc
      exact sub_eq_zero.mp hc
    refine ⟨(deriv h 0).arg, fun z hz ↦ ?_⟩
    rw [hfg z hz, hh_eq z hz, hg_eq z hz, map_zero, add_zero]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (deriv h 0)]
    rw [hdh0_norm, ofReal_one, one_mul]
  · right
    have hdg0_norm : ‖deriv g 0‖ = 1 := by
      rw [abs_of_neg (sub_neg.mpr hgh)] at hmin0
      linarith [norm_nonneg (deriv h 0)]
    have hdg_schur : IsDiskSchur (deriv g) :=
      isDiskSchur_iff.mpr ⟨hg_an.deriv.differentiableOn, fun z hz ↦
        (le_add_of_nonneg_left (norm_nonneg _)).trans (hsum_le z hz)⟩
    have hdg_const := hdg_schur.eqOn_const_of_norm_eq_one h0_mem hdg0_norm
    have hdh_zero : ∀ z ∈ ball (0 : ℂ) 1, deriv h z = 0 := fun z hz ↦ by
      have hz_sum := hsum_le z hz
      have hdg_z : ‖deriv g z‖ = 1 := by rw [hdg_const hz, Function.const_apply, hdg0_norm]
      exact norm_le_zero_iff.mp (by linarith [norm_nonneg (deriv h z)])
    have hh_eq : ∀ z ∈ ball (0 : ℂ) 1, h z = 0 := fun z hz ↦ by
      have hc := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        hh hdh_zero hz h0_mem
      rwa [hh0] at hc
    have hg_eq : ∀ z ∈ ball (0 : ℂ) 1, g z = deriv g 0 * z := fun z hz ↦ by
      let φ : ℂ → ℂ := fun w ↦ g w - deriv g 0 * w
      have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) :=
        hg.sub (differentiableOn_id.const_mul (deriv g 0))
      have hφ_deriv : ∀ w ∈ ball (0 : ℂ) 1, deriv φ w = 0 := fun w hw ↦ by
        have hd : HasDerivAt (fun u : ℂ ↦ g u - deriv g 0 * u) (deriv g w - deriv g 0) w := by
          have hd1 := (hg.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
          have hd2 : HasDerivAt (fun u : ℂ ↦ deriv g 0 * u) (deriv g 0) w := by
            simpa using (hasDerivAt_id w).const_mul (deriv g 0)
          exact hd1.sub hd2
        change deriv (fun u : ℂ ↦ g u - deriv g 0 * u) w = 0
        rw [hd.deriv, hdg_const hw, Function.const_apply, sub_self]
      have hc := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        hφ_diff hφ_deriv hz h0_mem
      dsimp only [φ] at hc
      rw [hg0, mul_zero, sub_zero] at hc
      exact sub_eq_zero.mp hc
    refine ⟨-(deriv g 0).arg, fun z hz ↦ ?_⟩
    rw [hfg z hz, hh_eq z hz, hg_eq z hz, zero_add, map_mul]
    have hconj_dg0 : conj (deriv g 0) = Complex.exp (((-(deriv g 0).arg : ℝ) : ℂ) * I) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I (deriv g 0)]
      rw [hdg0_norm, ofReal_one, one_mul, ← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg]
      ring_nf
    rw [hconj_dg0]

/-- Sense-preserving specialization of `rigidity_of_maxDirectionalStretch_le_one`: if `f` is also
sense-preserving on `Metric.ball 0 1`, then `f z = exp(θ * I) * z` on `Metric.ball 0 1`. -/
theorem eq_exp_mul_id_of_isSensePreservingOn_of_maxDirectionalStretch_le_one {f : ℂ → ℂ}
    (hsense : IsSensePreservingOn f (ball (0 : ℂ) 1))
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ 1) :
    ∃ θ : ℝ, ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp ((θ : ℂ) * I) * z := by
  rcases rigidity_of_maxDirectionalStretch_le_one hf hf0 hlam0 hbound with hrot | ⟨θ, hconj⟩
  · exact hrot
  · exfalso
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hev : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (0 : ℂ) + conj (Complex.exp (((-θ : ℝ) : ℂ) * I) * z) := by
      filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
      rw [hconj z hz, zero_add, map_mul, ← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg]
      ring_nf
    have hdz : planarWirtingerDeriv f 0 = 0 := by
      have h1 : planarWirtingerDeriv
          (fun z : ℂ ↦ (0 : ℂ) + conj (Complex.exp (((-θ : ℝ) : ℂ) * I) * z)) 0 = 0 := by
        have hp := planarWirtingerDeriv_add_conj (h := fun _ : ℂ ↦ (0 : ℂ))
          (g := fun w : ℂ ↦ Complex.exp (((-θ : ℝ) : ℂ) * I) * w)
          (differentiableAt_const _) (differentiableAt_id.const_mul _) (z := 0)
        simpa [deriv_const] using hp
      exact hev.planarWirtingerDeriv.trans h1
    have hlt := hsense 0 h0_mem
    rw [hdz, norm_zero] at hlt
    linarith [norm_nonneg (planarWirtingerDerivBar f 0)]

/-- Univalence, unit-disk surjectivity, and unit schlicht disk for harmonic mappings on
`Metric.ball 0 1` with `f 0 = 0`, `minDirectionalStretch f 0 = 1`, and
`maxDirectionalStretch f z ≤ 1`. -/
theorem injOn_and_isSchlichtDisk_of_maxDirectionalStretch_le_one {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ 1) :
    Set.InjOn f (ball (0 : ℂ) 1) ∧
      f '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 ∧
      IsSchlichtDisk f 0 1 := by
  rcases rigidity_of_maxDirectionalStretch_le_one hf hf0 hlam0 hbound with ⟨θ, hrot⟩ | ⟨θ, hconj⟩
  · set u : ℂ := Complex.exp ((θ : ℂ) * I)
    have hu_norm : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
    have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have hinj : Set.InjOn f (ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
      rw [hrot z₁ hz₁, hrot z₂ hz₂] at heq
      exact mul_left_cancel₀ hu_ne heq
    have himg : f '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩
        rw [hrot z hz, mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
        exact mem_ball_zero_iff.mp hz
      · intro hw
        have hz : u⁻¹ * w ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, norm_inv, hu_norm, inv_one, one_mul]
          exact mem_ball_zero_iff.mp hw
        exact ⟨u⁻¹ * w, hz, by rw [hrot _ hz, mul_inv_cancel_left₀ hu_ne]⟩
    exact ⟨hinj, himg, ⟨one_pos, ball 0 1, Subset.rfl, isOpen_ball, isConnected_ball one_pos,
      hinj, himg⟩⟩
  · set u : ℂ := Complex.exp ((θ : ℂ) * I)
    have hu_norm : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
    have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have hinj : Set.InjOn f (ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
      rw [hconj z₁ hz₁, hconj z₂ hz₂] at heq
      have hconj_eq := mul_left_cancel₀ hu_ne heq
      have h2 := congrArg conj hconj_eq
      simpa using h2
    have himg : f '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩
        rw [hconj z hz, mem_ball_zero_iff, norm_mul, norm_conj, hu_norm, one_mul]
        exact mem_ball_zero_iff.mp hz
      · intro hw
        have hz : conj (u⁻¹ * w) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_conj, norm_mul, norm_inv, hu_norm, inv_one, one_mul]
          exact mem_ball_zero_iff.mp hw
        exact ⟨conj (u⁻¹ * w), hz, by rw [hconj _ hz, conj_conj, mul_inv_cancel_left₀ hu_ne]⟩
    exact ⟨hinj, himg, ⟨one_pos, ball 0 1, Subset.rfl, isOpen_ball, isConnected_ball one_pos,
      hinj, himg⟩⟩

/-- Sharpness of unit-disk schlicht covering under `maxDirectionalStretch ≤ 1`: the identity map
satisfies all hypotheses, and has no schlicht disk of radius `R > 1`. -/
theorem not_hasSchlichtDisk_id_of_gt_one {R : ℝ} (hR : 1 < R) :
    ¬ HasSchlichtDisk id R := by
  rintro ⟨w₀, hw₀⟩
  have hsub : ball w₀ R ⊆ ball (0 : ℂ) 1 := by
    simpa [image_id] using hw₀.ball_subset_image
  set s : ℝ := (1 + R) / 2
  have hs_gt : 1 < s := by dsimp only [s]; linarith
  have hs_lt : s < R := by dsimp only [s]; linarith
  let e : ℂ := if w₀ = 0 then 1 else w₀ / (‖w₀‖ : ℂ)
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    split_ifs with hw0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w₀),
        div_self (norm_ne_zero_iff.mpr hw0)]
  have hw₀_eq : w₀ = (‖w₀‖ : ℂ) * e := by
    dsimp only [e]
    split_ifs with hw0
    · simp [hw0]
    · rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))]
  let y : ℂ := w₀ + (s : ℂ) * e
  have hy_mem : y ∈ ball w₀ R := by
    rw [mem_ball, dist_eq_norm]
    dsimp only [y]
    rw [add_sub_cancel_left, norm_mul, he_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact hs_lt
  have hy_ball : y ∈ ball (0 : ℂ) 1 := hsub hy_mem
  have hy_norm : ‖y‖ = ‖w₀‖ + s := by
    have hy_fac : y = ((‖w₀‖ + s : ℝ) : ℂ) * e := by
      dsimp only [y]
      conv_lhs => rw [hw₀_eq]
      rw [ofReal_add, add_mul]
    rw [hy_fac, norm_mul, he_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [norm_nonneg w₀])]
  have hlt1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy_ball
  linarith [norm_nonneg w₀]

/-! #### Part (ii): Univalence on `ball 0 (1 / M)` and Schlicht-Disk Covering (`1 < M`) -/

private lemma diskSchur_increment_le_of_re_ge {Φ : ℂ → ℂ} {a : ℝ} {w : ℂ}
    (hΦ : IsDiskSchur Φ) (ha0 : 0 < a) (ha1 : a < 1)
    (hre0 : a ≤ (Φ 0).re) (hw : ‖w‖ ≤ a) :
    ‖Φ w - Φ 0‖ ≤ (1 - a ^ 2) * ‖w‖ / (1 - a * ‖w‖) := by
  set b : ℝ := ‖Φ 0‖
  set r : ℝ := ‖w‖
  have hr_nn : 0 ≤ r := norm_nonneg w
  have hr_lt1 : r < 1 := hw.trans_lt ha1
  have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr_lt1
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hab : a ≤ b := hre0.trans (re_le_norm (Φ 0))
  have hb_le1 : b ≤ 1 := hΦ.norm_le_one h0_ball
  have h1ar : 0 < 1 - a * r := by nlinarith
  rcases hb_le1.eq_or_lt with hb_eq | hb_lt
  · have hconst := hΦ.eqOn_const_of_norm_eq_one h0_ball hb_eq hw_ball
    rw [hconst, Function.const_apply, sub_self, norm_zero]
    exact div_nonneg (mul_nonneg (by nlinarith) hr_nn) h1ar.le
  · have hmaps : MapsTo Φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      rcases hΦ.lt_one_or_eqOn_const with hlt | ⟨c, hc1, heq⟩
      · exact fun u hu ↦ mem_ball_zero_iff.mpr (hlt u hu)
      · exfalso
        have h0c : Φ 0 = c := heq h0_ball
        have : b = 1 := by dsimp only [b]; rw [h0c, hc1]
        linarith
    let ζ : ℂ := (Φ w - Φ 0) / (1 - conj (Φ 0) * Φ w)
    have hζ_le : ‖ζ‖ ≤ r := by
      have hsp := TauCeti.pseudoHyperbolicExpr_map_le hΦ.differentiableOn hmaps hw_ball h0_ball
      rwa [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_zero_right] at hsp
    have hden_ne : 1 - conj (Φ 0) * Φ w ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hmaps hw_ball) (hmaps h0_ball)
    have hid : (1 + conj (Φ 0) * ζ) * (Φ w - Φ 0) = ((1 - b ^ 2 : ℝ) : ℂ) * ζ := by
      have hζ_mul : ζ * (1 - conj (Φ 0) * Φ w) = Φ w - Φ 0 := div_mul_cancel₀ _ hden_ne
      have hconj_b : conj (Φ 0) * Φ 0 = ((b ^ 2 : ℝ) : ℂ) := by
        dsimp only [b]; rw [conj_mul', ofReal_pow]
      calc
        (1 + conj (Φ 0) * ζ) * (Φ w - Φ 0)
            = (Φ w - Φ 0) + conj (Φ 0) * ζ * (Φ w - Φ 0) := by ring
        _ = ζ * (1 - conj (Φ 0) * Φ w) + conj (Φ 0) * ζ * (Φ w - Φ 0) := by rw [← hζ_mul]
        _ = ζ * (1 - conj (Φ 0) * Φ 0) := by ring
        _ = ((1 - b ^ 2 : ℝ) : ℂ) * ζ := by rw [hconj_b]; push_cast; ring
    have h1br : 0 < 1 - b * r := by nlinarith
    have h1bζ : 1 - b * r ≤ ‖1 + conj (Φ 0) * ζ‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (-(conj (Φ 0) * ζ))
      rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, norm_conj] at hrev
      change 1 - b * ‖ζ‖ ≤ ‖1 + conj (Φ 0) * ζ‖ at hrev
      have hb_nn : 0 ≤ b := norm_nonneg _
      nlinarith
    have hnorm_id := congrArg norm hid
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith : 0 ≤ 1 - b ^ 2)] at hnorm_id
    have hstep1 : ‖Φ w - Φ 0‖ ≤ (1 - b ^ 2) * r / (1 - b * r) := by
      rw [le_div_iff₀' h1br]
      calc
        (1 - b * r) * ‖Φ w - Φ 0‖
            ≤ ‖1 + conj (Φ 0) * ζ‖ * ‖Φ w - Φ 0‖ :=
              mul_le_mul_of_nonneg_right h1bζ (norm_nonneg _)
        _ = (1 - b ^ 2) * ‖ζ‖ := hnorm_id
        _ ≤ (1 - b ^ 2) * r := mul_le_mul_of_nonneg_left hζ_le (by nlinarith)
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ h1br h1ar]
    have hpoly : (1 - a ^ 2) * r * (1 - b * r) - (1 - b ^ 2) * r * (1 - a * r) =
        r * (b - a) * (b * (1 - a ^ 2) + (a - r) * (1 + a * b)) := by ring
    have hpos_poly : 0 ≤ r * (b - a) * (b * (1 - a ^ 2) + (a - r) * (1 + a * b)) :=
      mul_nonneg (mul_nonneg hr_nn (sub_nonneg.mpr hab))
        (add_nonneg (mul_nonneg (ha0.le.trans hab) (by nlinarith))
          (mul_nonneg (sub_nonneg.mpr hw) (by nlinarith)))
    linarith

private lemma segment_integral_lower_bound_of_maxDirectionalStretch_le
    {h g : ℂ → ℂ} {M : ℝ} (hM : 1 < M)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hlam0 : |‖deriv h 0‖ - ‖deriv g 0‖| = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ + ‖deriv g z‖ ≤ M)
    {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂)
    (hz₁ : z₁ ∈ closedBall (0 : ℂ) (1 / M)) (hz₂ : z₂ ∈ closedBall (0 : ℂ) (1 / M)) :
    (‖z₁ - z₂‖ *
      ∫ t in (0 : ℝ)..1,
        (1 - M * (1 - (1 / M) ^ 2) * ‖z₂ + (t : ℂ) * (z₁ - z₂)‖ /
          (1 - (1 / M) * ‖z₂ + (t : ℂ) * (z₁ - z₂)‖))) ≤
      ‖(h z₁ + conj (g z₁)) - (h z₂ + conj (g z₂))‖ := by
  have hM_pos : 0 < M := by linarith
  have hMc_ne : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM_pos.ne'
  set a : ℝ := 1 / M
  have ha_pos : 0 < a := div_pos one_pos hM_pos
  have ha_lt1 : a < 1 := (div_lt_one hM_pos).mpr hM
  set δ : ℂ := z₁ - z₂
  have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let e : ℂ := δ / (‖δ‖ : ℂ)
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, div_self hδ_pos.ne']
  have hδ_eq : δ = (‖δ‖ : ℂ) * e := by
    dsimp only [e]
    rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr hδ_pos.ne')]
  let W₀ : ℂ := deriv h 0 * e + conj (deriv g 0 * e)
  have hW₀_ge : 1 ≤ ‖W₀‖ := by
    have hlb := abs_norm_sub_norm_mul_le_norm_add_conj_mul (deriv h 0) (deriv g 0) e
    rwa [hlam0, he_norm, mul_one] at hlb
  have hW₀_pos : 0 < ‖W₀‖ := zero_lt_one.trans_le hW₀_ge
  let v : ℂ := conj W₀ / (‖W₀‖ : ℂ)
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_div, norm_conj, Complex.norm_real, Real.norm_of_nonneg hW₀_pos.le,
      div_self hW₀_pos.ne']
  have hvW₀_re : (v * W₀).re = ‖W₀‖ := by
    have hvW₀ : v * W₀ = (‖W₀‖ : ℂ) := by
      dsimp only [v]
      rw [div_mul_eq_mul_div, conj_mul', sq,
        mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hW₀_pos.ne')]
    rw [hvW₀, ofReal_re]
  let Φ : ℂ → ℂ := fun w ↦ ((v * e) * deriv h w + (conj v * e) * deriv g w) / (M : ℂ)
  have hΦ_schur : IsDiskSchur Φ := by
    rw [isDiskSchur_iff]
    refine ⟨(((hh.deriv.differentiableOn.const_mul (v * e)).add
      (hg.deriv.differentiableOn.const_mul (conj v * e))).div_const (M : ℂ)), fun w hw ↦ ?_⟩
    dsimp only [Φ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le, div_le_one hM_pos]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_conj, hv_norm, he_norm, one_mul, one_mul,
      one_mul]
    exact hbound w hw
  have hΦ_re : ∀ w : ℂ, M * (Φ w).re = (v * (deriv h w * e + conj (deriv g w * e))).re := by
    intro w
    have hmul : (M : ℂ) * Φ w = (v * e) * deriv h w + (conj v * e) * deriv g w :=
      mul_div_cancel₀ _ hMc_ne
    have hre1 : ((M : ℂ) * Φ w).re = M * (Φ w).re := by simp [mul_re]
    rw [← hre1, hmul, add_re, mul_add, add_re]
    congr 1
    · ring_nf
    · rw [← conj_re (conj v * e * deriv g w)]
      simp only [map_mul, conj_conj]
      ring_nf
  have hΦ0_re : a ≤ (Φ 0).re := by
    rw [div_le_iff₀' hM_pos, hΦ_re 0]
    change 1 ≤ (v * W₀).re
    rw [hvW₀_re]; exact hW₀_ge
  let γ : ℝ → ℂ := fun t ↦ z₂ + (t : ℂ) * δ
  have hγ_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ a := fun t ht ↦ by
    have hconv := convex_closedBall (0 : ℂ) a hz₂ hz₁ (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    rw [mem_closedBall_zero_iff] at hconv
    have heq : (1 - t) • z₂ + t • z₁ = γ t := by
      simp only [γ, δ, Complex.real_smul, ofReal_sub, ofReal_one]; ring
    rwa [heq] at hconv
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := fun t ht ↦
    mem_ball_zero_iff.mpr ((hγ_norm t ht).trans_lt ha_lt1)
  have hpt_lb : ∀ t ∈ Icc (0 : ℝ) 1,
      1 - M * (1 - a ^ 2) * ‖γ t‖ / (1 - a * ‖γ t‖) ≤ M * (Φ (γ t)).re := by
    intro t ht
    have hinc := diskSchur_increment_le_of_re_ge hΦ_schur ha_pos ha_lt1 hΦ0_re (hγ_norm t ht)
    have hsub_re : (Φ 0).re - (Φ (γ t)).re ≤ ‖Φ (γ t) - Φ 0‖ := by
      have h1 : (Φ 0 - Φ (γ t)).re ≤ ‖Φ 0 - Φ (γ t)‖ := re_le_norm _
      rwa [sub_re, norm_sub_rev] at h1
    have h0 : 1 ≤ M * (Φ 0).re := (div_le_iff₀' hM_pos).mp hΦ0_re
    have h2 : M * ((Φ 0).re - (Φ (γ t)).re) ≤ M * ((1 - a ^ 2) * ‖γ t‖ / (1 - a * ‖γ t‖)) :=
      mul_le_mul_of_nonneg_left (hsub_re.trans hinc) hM_pos.le
    rw [mul_sub, mul_div_assoc', ← mul_assoc] at h2
    linarith
  let q : ℝ → ℂ := fun t ↦ v * (h (γ t) + conj (g (γ t)))
  have hq_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ (q u).re) (‖δ‖ * (M * (Φ (γ t)).re)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hseg : HasDerivAt γ δ t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * δ) δ t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).mul_const δ
      simpa [γ] using h1.const_add z₂
    have hdH : HasDerivAt (fun u : ℝ ↦ h (γ u)) (deriv h (γ t) * δ) t :=
      (((hh _ (hγ_ball t ht)).differentiableAt.hasDerivAt).scomp t hseg).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
    have hdG : HasDerivAt (fun u : ℝ ↦ g (γ u)) (deriv g (γ t) * δ) t :=
      (((hg _ (hγ_ball t ht)).differentiableAt.hasDerivAt).scomp t hseg).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
    have hdGc : HasDerivAt (fun u : ℝ ↦ conj (g (γ u))) (conj (deriv g (γ t) * δ)) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hdG
    have hdQ : HasDerivAt q (v * (deriv h (γ t) * δ + conj (deriv g (γ t) * δ))) t :=
      (hdH.add hdGc).const_mul v
    have hdQ_re : HasDerivAt (fun u : ℝ ↦ (q u).re)
        (v * (deriv h (γ t) * δ + conj (deriv g (γ t) * δ))).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdQ
    refine hdQ_re.congr_deriv ?_
    have hmul_δ : v * (deriv h (γ t) * δ + conj (deriv g (γ t) * δ)) =
        (‖δ‖ : ℂ) * (v * (deriv h (γ t) * e + conj (deriv g (γ t) * e))) := by
      conv_lhs => rw [hδ_eq]
      rw [map_mul]
      have hconj_r : conj ((‖δ‖ : ℂ) * e) = (‖δ‖ : ℂ) * conj e := by
        rw [map_mul, conj_ofReal]
      rw [hconj_r, map_mul]
      ring
    rw [hmul_δ, re_ofReal_mul, ← hΦ_re (γ t)]
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := by fun_prop
  have hcont_rhs : ContinuousOn (fun t : ℝ ↦ ‖δ‖ * (M * (Φ (γ t)).re)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hΦ_cont : ContinuousOn Φ (ball (0 : ℂ) 1) := hΦ_schur.differentiableOn.continuousOn
    exact continuousOn_const.mul (continuousOn_const.mul
      (Complex.continuous_re.comp_continuousOn (hΦ_cont.comp hγ_cont hγ_ball)))
  have hcont_lhs : ContinuousOn
      (fun t : ℝ ↦ ‖δ‖ * (1 - M * (1 - a ^ 2) * ‖γ t‖ / (1 - a * ‖γ t‖))) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hnorm_cont : ContinuousOn (fun t : ℝ ↦ ‖γ t‖) (Icc (0 : ℝ) 1) :=
      continuous_norm.comp_continuousOn hγ_cont
    refine continuousOn_const.mul (continuousOn_const.sub
      (((continuousOn_const.mul hnorm_cont).div
        (continuousOn_const.sub (continuousOn_const.mul hnorm_cont))) fun t ht ↦ ?_))
    have haγ : a * ‖γ t‖ ≤ a ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hγ_norm t ht) ha_pos.le
    have ha2 : a ^ 2 < 1 := pow_lt_one₀ ha_pos.le ha_lt1 two_ne_zero
    change 1 - a * ‖γ t‖ ≠ 0
    linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hq_deriv hcont_rhs.intervalIntegrable
  have hq_diff : (q 1).re - (q 0).re ≤ ‖(h z₁ + conj (g z₁)) - (h z₂ + conj (g z₂))‖ := by
    have hγ0 : γ 0 = z₂ := by simp [γ]
    have hγ1 : γ 1 = z₁ := by simp [γ, δ]
    have hq_sub : (q 1).re - (q 0).re =
        (v * ((h z₁ + conj (g z₁)) - (h z₂ + conj (g z₂)))).re := by
      simp only [q, hγ0, hγ1, mul_sub, sub_re]
    rw [hq_sub]
    calc
      (v * ((h z₁ + conj (g z₁)) - (h z₂ + conj (g z₂)))).re
          ≤ ‖v * ((h z₁ + conj (g z₁)) - (h z₂ + conj (g z₂)))‖ := re_le_norm _
      _ = ‖(h z₁ + conj (g z₁)) - (h z₂ + conj (g z₂))‖ := by
            rw [norm_mul, hv_norm, one_mul]
  have hcongr : ∫ t in (0 : ℝ)..1, ‖δ‖ * (1 - M * (1 - a ^ 2) * ‖γ t‖ / (1 - a * ‖γ t‖)) =
      ‖δ‖ * ∫ t in (0 : ℝ)..1, (1 - M * (1 - a ^ 2) * ‖γ t‖ / (1 - a * ‖γ t‖)) :=
    intervalIntegral.integral_const_mul _ _
  have hm : ∫ t in (0 : ℝ)..1, ‖δ‖ * (1 - M * (1 - a ^ 2) * ‖γ t‖ / (1 - a * ‖γ t‖)) ≤
      (q 1).re - (q 0).re := by
    rw [← hftc]
    exact intervalIntegral.integral_mono_on zero_le_one hcont_lhs.intervalIntegrable
      hcont_rhs.intervalIntegrable fun t ht ↦ mul_le_mul_of_nonneg_left (hpt_lb t ht) hδ_pos.le
  have hmain : ‖δ‖ * ∫ t in (0 : ℝ)..1, (1 - M * (1 - a ^ 2) * ‖γ t‖ / (1 - a * ‖γ t‖)) ≤
      ‖(h z₁ + conj (g z₁)) - (h z₂ + conj (g z₂))‖ :=
    (hcongr.symm.le.trans hm).trans hq_diff
  simpa only [a, δ, γ] using hmain

/-- **Bounded-stretch univalence (`1 < M`)**: if `f` is harmonic on `Metric.ball 0 1` with
`f 0 = 0`, `minDirectionalStretch f 0 = 1`, `1 < M`, and `maxDirectionalStretch f z ≤ M` for all
`z ∈ Metric.ball 0 1`, then `f` is injective on `Metric.ball 0 (1 / M)`. -/
theorem injOn_ball_inv_of_maxDirectionalStretch_le {f : ℂ → ℂ} {M : ℝ} (hM : 1 < M)
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ M) :
    Set.InjOn f (ball (0 : ℂ) (1 / M)) := by
  obtain ⟨h, g, hh_an, hg_an, _, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  have hh : DifferentiableOn ℂ h (ball 0 1) := hh_an.differentiableOn
  have hg : DifferentiableOn ℂ g (ball 0 1) := hg_an.differentiableOn
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hmin0 : |‖deriv h 0‖ - ‖deriv g 0‖| = 1 := by
    rw [← minDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh hg hfg h0_mem]
    exact hlam0
  have hsum_le : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ + ‖deriv g z‖ ≤ M := fun z hz ↦ by
    rw [← maxDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh hg hfg hz]
    exact hbound z hz
  have hM_pos : 0 < M := by linarith
  have ha_lt1 : 1 / M < 1 := (div_lt_one hM_pos).mpr hM
  intro z₁ hz₁ z₂ hz₂ heq
  by_contra hne
  have hz₁_lt : ‖z₁‖ < 1 / M := mem_ball_zero_iff.mp hz₁
  have hz₂_lt : ‖z₂‖ < 1 / M := mem_ball_zero_iff.mp hz₂
  set r : ℝ := max ‖z₁‖ ‖z₂‖
  have hr_nn : 0 ≤ r := le_max_of_le_left (norm_nonneg z₁)
  have hr_lt : r < 1 / M := max_lt hz₁_lt hz₂_lt
  have hseg_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖z₂ + (t : ℂ) * (z₁ - z₂)‖ ≤ r := fun t ht ↦ by
    have hconv := convex_closedBall (0 : ℂ) r (mem_closedBall_zero_iff.mpr (le_max_right _ _))
      (mem_closedBall_zero_iff.mpr (le_max_left _ _)) (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    rw [mem_closedBall_zero_iff] at hconv
    have heq' : (1 - t) • z₂ + t • z₁ = z₂ + (t : ℂ) * (z₁ - z₂) := by
      simp only [Complex.real_smul, ofReal_sub, ofReal_one]; ring
    rwa [heq'] at hconv
  have hε_pos : 0 < 1 - M * (1 - (1 / M) ^ 2) * r / (1 - (1 / M) * r) := by
    have hden : 0 < 1 - (1 / M) * r := by nlinarith
    have hMr : M * r < 1 := (lt_div_iff₀' hM_pos).mp hr_lt
    have hdiff : M * (1 - (1 / M) ^ 2) * r = M * r - r / M := by
      field_simp [hM_pos.ne']
    have hdiff2 : 1 - (1 / M) * r = 1 - r / M := by ring
    have hnum_lt : M * (1 - (1 / M) ^ 2) * r < 1 - (1 / M) * r := by linarith
    exact sub_pos.mpr ((div_lt_one hden).mpr hnum_lt)
  have hpt_pos : ∀ t ∈ Icc (0 : ℝ) 1,
      1 - M * (1 - (1 / M) ^ 2) * r / (1 - (1 / M) * r) ≤
        1 - M * (1 - (1 / M) ^ 2) * ‖z₂ + (t : ℂ) * (z₁ - z₂)‖ /
          (1 - (1 / M) * ‖z₂ + (t : ℂ) * (z₁ - z₂)‖) := by
    intro t ht
    set u : ℝ := ‖z₂ + (t : ℂ) * (z₁ - z₂)‖
    have hu_nn : 0 ≤ u := norm_nonneg _
    have hu_le : u ≤ r := hseg_norm t ht
    have h1au : 0 < 1 - (1 / M) * u := by nlinarith
    have h1ar : 0 < 1 - (1 / M) * r := by nlinarith
    have hdiv_le : u / (1 - (1 / M) * u) ≤ r / (1 - (1 / M) * r) := by
      rw [div_le_div_iff₀ h1au h1ar]
      nlinarith
    have hcoeff_nn : 0 ≤ M * (1 - (1 / M) ^ 2) := by
      have : (1 / M) ^ 2 < 1 := pow_lt_one₀ (by positivity) ha_lt1 two_ne_zero
      nlinarith
    have hmul : M * (1 - (1 / M) ^ 2) * (u / (1 - (1 / M) * u)) ≤
        M * (1 - (1 / M) ^ 2) * (r / (1 - (1 / M) * r)) :=
      mul_le_mul_of_nonneg_left hdiv_le hcoeff_nn
    rw [mul_div_assoc', mul_div_assoc'] at hmul
    linarith
  have hcont_seg : ContinuousOn (fun t : ℝ ↦
      1 - M * (1 - (1 / M) ^ 2) * ‖z₂ + (t : ℂ) * (z₁ - z₂)‖ /
        (1 - (1 / M) * ‖z₂ + (t : ℂ) * (z₁ - z₂)‖)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hnc : ContinuousOn (fun t : ℝ ↦ ‖z₂ + (t : ℂ) * (z₁ - z₂)‖) (Icc (0 : ℝ) 1) :=
      continuous_norm.comp_continuousOn (by fun_prop)
    refine continuousOn_const.sub ((continuousOn_const.mul hnc).div
      (continuousOn_const.sub (continuousOn_const.mul hnc)) fun t ht ↦ ?_)
    have h1 : (1 / M) * ‖z₂ + (t : ℂ) * (z₁ - z₂)‖ ≤ (1 / M) * r :=
      mul_le_mul_of_nonneg_left (hseg_norm t ht) (by positivity)
    have h2 : (1 / M) * r < 1 := by nlinarith
    change 1 - (1 / M) * ‖z₂ + (t : ℂ) * (z₁ - z₂)‖ ≠ 0
    linarith
  have hint_pos :
      1 - M * (1 - (1 / M) ^ 2) * r / (1 - (1 / M) * r) ≤
        ∫ t in (0 : ℝ)..1,
          (1 - M * (1 - (1 / M) ^ 2) * ‖z₂ + (t : ℂ) * (z₁ - z₂)‖ /
            (1 - (1 / M) * ‖z₂ + (t : ℂ) * (z₁ - z₂)‖)) := by
    have hm := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (μ := volume))
      hcont_seg.intervalIntegrable hpt_pos
    simpa using hm
  have hlb := segment_integral_lower_bound_of_maxDirectionalStretch_le hM hh_an hg_an hmin0
    hsum_le hne (ball_subset_closedBall hz₁) (ball_subset_closedBall hz₂)
  rw [← hfg z₁ (ball_subset_ball ha_lt1.le hz₁),
    ← hfg z₂ (ball_subset_ball ha_lt1.le hz₂), heq, sub_self, norm_zero] at hlb
  have hδ_pos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith [mul_pos hδ_pos hε_pos]

/-- Radial boundary lower bound for harmonic mappings on `Metric.ball 0 1` with `f 0 = 0`,
`minDirectionalStretch f 0 = 1`, `1 < M`, and `maxDirectionalStretch f z ≤ M`: for every
`0 < s ≤ 1 / M` and `z ∈ Metric.sphere 0 s`, `boundedStretchSphereLowerBound M s ≤ ‖f z‖`. -/
theorem boundedStretchSphereLowerBound_le_norm_of_maxDirectionalStretch_le
    {f : ℂ → ℂ} {M s : ℝ} (hM : 1 < M)
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ M)
    (hs0 : 0 < s) (hsM : s ≤ 1 / M) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) s) :
    boundedStretchSphereLowerBound M s ≤ ‖f z‖ := by
  obtain ⟨h, g, hh_an, hg_an, _, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  have hh : DifferentiableOn ℂ h (ball 0 1) := hh_an.differentiableOn
  have hg : DifferentiableOn ℂ g (ball 0 1) := hg_an.differentiableOn
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hmin0 : |‖deriv h 0‖ - ‖deriv g 0‖| = 1 := by
    rw [← minDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh hg hfg h0_mem]
    exact hlam0
  have hsum_le : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv h w‖ + ‖deriv g w‖ ≤ M := fun w hw ↦ by
    rw [← maxDirectionalStretch_eq_of_eqOn_add_conj isOpen_ball hh hg hfg hw]
    exact hbound w hw
  have hM_pos : 0 < M := by linarith
  have ha_lt1 : 1 / M < 1 := (div_lt_one hM_pos).mpr hM
  have hz_norm : ‖z‖ = s := mem_sphere_zero_iff_norm.mp hz
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_norm; linarith
  have hz_cb : z ∈ closedBall (0 : ℂ) (1 / M) := mem_closedBall_zero_iff.mpr (hz_norm.symm ▸ hsM)
  have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball ha_lt1 hz_cb
  have hlb := segment_integral_lower_bound_of_maxDirectionalStretch_le hM hh_an hg_an hmin0
    hsum_le hz_ne hz_cb (mem_closedBall_self (by positivity))
  rw [← hfg z hz_ball, ← hfg 0 h0_mem, hf0, sub_zero, sub_zero, hz_norm] at hlb
  have hnorm_t : ∀ t ∈ Icc (0 : ℝ) 1, ‖(0 : ℂ) + (t : ℂ) * z‖ = t * s := fun t ht ↦ by
    rw [zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hz_norm]
  let F : ℝ → ℝ := fun u ↦ 1 - M * (1 - (1 / M) ^ 2) * u / (1 - (1 / M) * u)
  have hhs_lt : s < M := hsM.trans_lt (ha_lt1.trans hM)
  have hscale :
      s * ∫ t in (0 : ℝ)..1, F ‖(0 : ℂ) + (t : ℂ) * z‖ = ∫ u in (0 : ℝ)..s, F u := by
    have heq_t : ∫ t in (0 : ℝ)..1, F ‖(0 : ℂ) + (t : ℂ) * z‖ =
        ∫ t in (0 : ℝ)..1, F (s * t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      rw [hnorm_t t ht, mul_comm t s]
    have hcomp := intervalIntegral.integral_comp_mul_left F hs0.ne' (a := (0 : ℝ)) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul, inv_mul_eq_div] at hcomp
    rw [heq_t, hcomp, mul_div_cancel₀ _ hs0.ne']
  rw [show ∫ t in (0 : ℝ)..1,
      (1 - M * (1 - (1 / M) ^ 2) * ‖(0 : ℂ) + (t : ℂ) * z‖ /
        (1 - (1 / M) * ‖(0 : ℂ) + (t : ℂ) * z‖)) =
      ∫ t in (0 : ℝ)..1, F ‖(0 : ℂ) + (t : ℂ) * z‖ from rfl,
    hscale, integral_eq_boundedStretchSphereLowerBound hM_pos hs0.le hhs_lt] at hlb
  exact hlb

/-- Covering of `Metric.ball 0 (boundedStretchSphereLowerBound M s)` by `f '' Metric.ball 0 s`
and schlicht-disk property for `0 < s ≤ 1 / M` (`1 < M`). -/
theorem ball_boundedStretchSphereLowerBound_subset_and_isSchlichtDisk
    {f : ℂ → ℂ} {M s : ℝ} (hM : 1 < M)
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ M)
    (hs0 : 0 < s) (hsM : s ≤ 1 / M) :
    ball (0 : ℂ) (boundedStretchSphereLowerBound M s) ⊆ f '' ball (0 : ℂ) s ∧
      IsSchlichtDisk f 0 (boundedStretchSphereLowerBound M s) := by
  have hM_pos : 0 < M := by linarith
  have hs1 : s < 1 := hsM.trans_lt ((div_lt_one hM_pos).mpr hM)
  have hcont : ContinuousOn f (closedBall (0 : ℂ) s) := fun z hz ↦
    (hf z (closedBall_subset_ball hs1 hz)).1.continuousAt.continuousWithinAt
  have hinj : Set.InjOn f (ball (0 : ℂ) s) :=
    (injOn_ball_inv_of_maxDirectionalStretch_le hM hf hlam0 hbound).mono (ball_subset_ball hsM)
  have hsphere : ∀ z ∈ sphere (0 : ℂ) s, boundedStretchSphereLowerBound M s ≤ ‖f z - f 0‖ :=
    fun z hz ↦ by
      rw [hf0, sub_zero]
      exact boundedStretchSphereLowerBound_le_norm_of_maxDirectionalStretch_le hM hf hf0 hlam0
        hbound hs0 hsM hz
  have hsub := ball_subset_image_ball_of_continuousOn_of_injOn hs0 hcont hinj hsphere
  have hsch := isSchlichtDisk_of_continuousOn_of_injOn_subdisc hs0 hs1.le
    (boundedStretchSphereLowerBound_pos hM hs0 hsM) hcont hinj hsphere
  rw [hf0] at hsub hsch
  exact ⟨hsub, hsch⟩

/-- **Bounded-stretch covering and schlicht disk (`1 < M`)**: if `f` is harmonic on
`Metric.ball 0 1` with `f 0 = 0`, `minDirectionalStretch f 0 = 1`, `1 < M`, and
`maxDirectionalStretch f z ≤ M` on `Metric.ball 0 1`, then `f` is injective on
`Metric.ball 0 (1 / M)`, `ball 0 (boundedStretchSchlichtRadius M) ⊆ f '' ball 0 (1 / M)`,
and `IsSchlichtDisk f 0 (boundedStretchSchlichtRadius M)`. -/
theorem isSchlichtDisk_boundedStretchSchlichtRadius_of_maxDirectionalStretch_le
    {f : ℂ → ℂ} {M : ℝ} (hM : 1 < M)
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ M) :
    Set.InjOn f (ball (0 : ℂ) (1 / M)) ∧
      ball (0 : ℂ) (boundedStretchSchlichtRadius M) ⊆ f '' ball (0 : ℂ) (1 / M) ∧
      IsSchlichtDisk f 0 (boundedStretchSchlichtRadius M) := by
  have hM_pos : 0 < M := by linarith
  have hinj := injOn_ball_inv_of_maxDirectionalStretch_le hM hf hlam0 hbound
  have ⟨hcov, hsch⟩ := ball_boundedStretchSphereLowerBound_subset_and_isSchlichtDisk hM hf hf0 hlam0
    hbound (div_pos one_pos hM_pos) le_rfl
  rw [boundedStretchSphereLowerBound_inv_eq hM_pos.ne'] at hcov hsch
  exact ⟨hinj, hcov, hsch⟩

/-- **Strict bounded-stretch univalence and schlicht disk (`Λ_f < M`)**: if `f` is harmonic on
`Metric.ball 0 1` with `f 0 = 0`, `minDirectionalStretch f 0 = 1`, and
`maxDirectionalStretch f z < M` for all `z ∈ Metric.ball 0 1`, then `1 < M`, `f` is injective on
`Metric.ball 0 (1 / M)`, `ball 0 (boundedStretchSchlichtRadius M) ⊆ f '' ball 0 (1 / M)`, and
`IsSchlichtDisk f 0 (boundedStretchSchlichtRadius M)`. -/
theorem one_lt_and_injOn_and_isSchlichtDisk_of_maxDirectionalStretch_lt
    {f : ℂ → ℂ} {M : ℝ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z < M) :
    1 < M ∧
      Set.InjOn f (ball (0 : ℂ) (1 / M)) ∧
      ball (0 : ℂ) (boundedStretchSchlichtRadius M) ⊆ f '' ball (0 : ℂ) (1 / M) ∧
      IsSchlichtDisk f 0 (boundedStretchSchlichtRadius M) := by
  have hM_gt : 1 < M := by
    have h0 := hbound 0 (mem_ball_self zero_lt_one)
    have hle : minDirectionalStretch f 0 ≤ maxDirectionalStretch f 0 := by
      rw [minDirectionalStretch_apply, maxDirectionalStretch_apply]
      exact abs_sub_le_iff.mpr ⟨by linarith [norm_nonneg (planarWirtingerDerivBar f 0)],
        by linarith [norm_nonneg (planarWirtingerDeriv f 0)]⟩
    linarith
  exact ⟨hM_gt, isSchlichtDisk_boundedStretchSchlichtRadius_of_maxDirectionalStretch_le hM_gt hf
    hf0 hlam0 fun z hz ↦ (hbound z hz).le⟩

/-- Decomposed bounded-stretch univalence and schlicht-disk theorem for `f = h + conj g`. -/
theorem isSchlichtDisk_boundedStretchSchlichtRadius_of_add_conj
    {h g : ℂ → ℂ} {M : ℝ} (hM : 1 < M)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg0 : h 0 + conj (g 0) = 0)
    (hlam0 : |‖deriv h 0‖ - ‖deriv g 0‖| = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ + ‖deriv g z‖ ≤ M) :
    let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
    Set.InjOn f (ball (0 : ℂ) (1 / M)) ∧
      ball (0 : ℂ) (boundedStretchSchlichtRadius M) ⊆ f '' ball (0 : ℂ) (1 / M) ∧
      IsSchlichtDisk f 0 (boundedStretchSchlichtRadius M) := by
  intro f
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1) := harmonicOnNhd_add_conj_of_analyticOnNhd hh hg
  have hmin0 : minDirectionalStretch f 0 = 1 := by
    rw [minDirectionalStretch_add_conj
      (hh.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0_mem))
      (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0_mem))]
    exact hlam0
  have hmax : ∀ z ∈ ball (0 : ℂ) 1, maxDirectionalStretch f z ≤ M := fun z hz ↦ by
    rw [maxDirectionalStretch_add_conj
      (hh.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
      (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))]
    exact hbound z hz
  exact isSchlichtDisk_boundedStretchSchlichtRadius_of_maxDirectionalStretch_le hM hf_harm hfg0
    hmin0 hmax

end BoundedStretch

end Papers.arxiv_2607_04377
