module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albrecht Böttcher, Ilya M. Spitkovsky, "The
   wanted extension of Fujii and Tsurumaru's formula for the spectral radius of the Bell-CHSH
   operator", arXiv:2601.09392, https://arxiv.org/abs/2601.09392. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Albrecht Böttcher, Ilya M. Spitkovsky,
"The wanted extension of Fujii and Tsurumaru's formula for the spectral radius of the Bell-CHSH
operator", arXiv:2601.09392 (v3), https://arxiv.org/abs/2601.09392. Original paper copyright (c)
2026 Albrecht Böttcher, Ilya M. Spitkovsky, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2601_09392/README.md.
-/

public import Papers.arxiv_2601_09392.BellChsh
public import Papers.arxiv_2601_09392.BlockToeplitzSpectrum
public import Papers.arxiv_2601_09392.BlockToeplitzSymbol
public import Papers.arxiv_2601_09392.OneShiftedOperators
public import Papers.arxiv_2601_09392.TwoAngleFiniteSection

import PaperLib.Analysis.Fredholm.EssentialSpectrum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Section 5: Pairs in One-Shifted Form with Two Constant Angles

This module formalizes Section 5 (, lines 840--979) of Böttcher--Spitkovsky
(`arXiv:2601.09392v3`) for the constant-angle pair (, Eq. 10)
$$A = \mathrm{diag}(r(\omega), r(\omega), r(\omega), \ldots) = \mathrm{constOneShiftedA}\ \omega,$$
$$B = \mathrm{diag}(1, r(\theta), r(\theta), r(\theta), \ldots) =
    \mathrm{constOneShiftedB}\ \theta,$$
with $\omega, \theta \in (0, \pi)$:

* **Lemma 8 (, lines 857--897)**: when $\theta \notin \{\omega, \pi - \omega\}$,
  $$\cos\theta - \cos\omega \notin \sigma_{\mathbb{R}}(A + B).$$
* **Remark (lines 901--906)**: equivalences between $\sin\theta \le \sin\omega$ and
  $\theta \in (0, \min(\omega, \pi - \omega)] \cup [\max(\omega, \pi - \omega), \pi)$, and between
  $\sin\theta < \sin\omega$ and $\cos\theta - \cos\omega \notin \sigma_{\mathbb{R}}(T(\tilde{a}))$
  (with $\cos\theta - \cos\omega \in \sigma_{\mathbb{R}}(T(\tilde{a}))$ for
  $\sin\omega \le \sin\theta$, including the boundary $\sin\theta = \sin\omega$ where
  $\cos\theta - \cos\omega = \pm\lambda_1$), and their complements.
* **Theorem 9 (, lines 908--917)**:
  $$\sigma_{\mathbb{R}}(A + B) = \begin{cases}
    \Lambda & \text{if } \sin\theta \le \sin\omega, \\
    \Lambda \setminus \{\cos\theta - \cos\omega\} & \text{if } \sin\theta > \sin\omega.
  \end{cases}$$
* **Theorem 10 (, lines 923--978)**: complete explicit piecewise formula for
  $\varrho([A, B])$ across all $\omega, \theta \in (0, \pi)$.

## Main declarations

* `Papers.arxiv_2601_09392.not_cos_sub_cos_mem_spectrum_real_constTwoAngle`: Lemma 8.
* `Papers.arxiv_2601_09392.sin_le_sin_iff_mem_Ioc_union_Ico`,
  `Papers.arxiv_2601_09392.sin_lt_sin_iff_not_mem_spectrum_real_blockToeplitzTildeA`, and
  `Papers.arxiv_2601_09392.sin_le_sin_iff_mem_spectrum_real_blockToeplitzTildeA`: Section 5
  Remark.
* `Papers.arxiv_2601_09392.spectrum_real_constTwoAngle_of_sin_le` and
  `Papers.arxiv_2601_09392.spectrum_real_constTwoAngle_of_sin_gt`: Theorem 9.
* `Papers.arxiv_2601_09392.spectralRadius_commutator_constTwoAngle_of_le_pi_div_two` and
  `Papers.arxiv_2601_09392.spectralRadius_commutator_constTwoAngle_of_ge_pi_div_two`:
  Theorem 10.

## Source correspondence

* `Fujii-Tsurumaru-v3-aXv.tex` (, lines 840--979):
  - Equation (10) (, lines 843--850): `constOneShiftedA`, `constOneShiftedB`, and
    `constTwoAngle_add_sub_blockToeplitzA`.
  - Lemma 8 (, lines 857--897):
    `not_cos_sub_cos_mem_spectrum_real_constTwoAngle`.
  - Remark (lines 901--906):
    `sin_le_sin_iff_mem_Ioc_union_Ico`,
    `sin_lt_sin_iff_not_mem_spectrum_real_blockToeplitzTildeA`,
    `sin_le_sin_iff_mem_spectrum_real_blockToeplitzTildeA`.
  - Theorem 9 (, lines 908--917):
    `spectrum_real_constTwoAngle_of_sin_le`, `spectrum_real_constTwoAngle_of_sin_gt`.
  - Theorem 10 (, lines 923--978):
    `spectralRadius_commutator_constTwoAngle_of_le_pi_div_two`,
    `spectralRadius_commutator_constTwoAngle_of_ge_pi_div_two`.

## Formalization Notes

* Lines 902--905 ( remark): states $s \le \delta \iff \theta \in (0, \omega] \cup
  [\pi - \omega, \pi) \iff c - \gamma \notin \sigma(T(\tilde{a}))$ and
  $s > \delta \iff \theta \in (\omega, \pi - \omega) \iff c - \gamma \in \sigma(T(\tilde{a}))$.
  When $\omega > \pi/2$, $\omega$ and $\pi - \omega$ must be replaced by
  $\min(\omega, \pi - \omega)$ and $\max(\omega, \pi - \omega)$
  (`not_sin_le_sin_of_three_pi_div_four_pi_div_two`). Moreover, at the boundary $s = \delta$
  ($\theta \in \{\omega, \pi - \omega\}$), $c - \gamma = \pm\lambda_1 \in \sigma(T(\tilde{a}))$
  (`cos_sub_cos_mem_spectrum_real_blockToeplitzTildeA_pi_div_four`), so
  $c - \gamma \notin \sigma(T(\tilde{a})) \iff s < \delta$.
* Line 933 (, second branch): writes $\varrho([A, B]) = 2\sin(\theta + \omega)$ for
  $\pi/2 \le \omega < \pi$ and $3\pi/2 - \omega \le \theta < \pi$, where $\theta + \omega \in
  [3\pi/2, 2\pi)$ so $\sin(\theta + \omega) < 0$ and the nonnegative spectral radius is
  $2|\sin(\theta + \omega)| = -2\sin(\theta + \omega)$
  (`not_spectralRadius_commutator_constTwoAngle_eq_two_sin_of_ge_pi_div_two`).
  See `README.md#formalization-notes`.
-/

public section

open Filter Set ContinuousLinearMap
open scoped Topology ENNReal InnerProductSpace lp

namespace Papers.arxiv_2601_09392

section Helpers

private lemma mem_spectrum_real_iff_complex''' (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (μ : ℝ) :
    μ ∈ spectrum ℝ T ↔ (μ : ℂ) ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  have hsmul : (μ : ℝ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) = (μ : ℂ) • 1 := by
    ext x i; rfl
  rw [hsmul]

private lemma spectralRadius_commutator_eq_sSup_lp'' {A B : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hA2 : A * A = 1) (hB2 : B * B = 1) :
    opSpectralRadius (A * B - B * A) =
      sSup ((fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) '' spectrum ℝ (A + B)) := by
  refine (spectralRadius_commutator_eq_sSup hA hB hA2 hB2).trans (congrArg sSup ?_)
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l, ?_, rfl⟩
    rw [mem_spectrum_real_iff_complex''', spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hl
    convert hl using 2
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l, ?_, rfl⟩
    rw [mem_spectrum_real_iff_complex''', spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hl
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    convert hl using 2

private lemma memℓp_two_iff_summable_norm_sq'''' {f : ℕ → ℂ} :
    Memℓp f 2 ↔ Summable fun i : ℕ ↦ ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]; norm_cast

private lemma tendsto_coord_zero_of_lp (x : ℓ²(ℕ, ℂ)) :
    Tendsto (fun n : ℕ ↦ x n) atTop (𝓝 0) := by
  have hsum : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 :=
    memℓp_two_iff_summable_norm_sq''''.mp (lp.memℓp x)
  have hsq : Tendsto (fun n : ℕ ↦ ‖x n‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.sqrt_zero ▸ hsq.sqrt)
  rw [Real.sqrt_sq (norm_nonneg _)]

private lemma norm_coord_le_norm_lp (x : ℓ²(ℕ, ℂ)) (n : ℕ) : ‖x n‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x n

private lemma constTwoAngle_add_apply_zero (ω θ : ℝ) (x : ℓ²(ℕ, ℂ)) :
    ((constOneShiftedA ω + constOneShiftedB θ) x) 0 =
      ((1 + Real.cos ω : ℝ) : ℂ) * x 0 + (Real.sin ω : ℂ) * x 1 := by
  have hA : (constOneShiftedA ω x) 0 = (Real.cos ω : ℂ) * x 0 + (Real.sin ω : ℂ) * x 1 := by
    simpa using constOneShiftedA_apply_even ω x 0
  rw [add_apply, lp.coeFn_add, Pi.add_apply, hA, constOneShiftedB_apply_zero, Complex.ofReal_add,
    Complex.ofReal_one]
  ring

private lemma constTwoAngle_add_apply_odd (ω θ : ℝ) (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    ((constOneShiftedA ω + constOneShiftedB θ) x) (2 * k + 1) =
      (Real.sin ω : ℂ) * x (2 * k) +
        ((Real.cos θ - Real.cos ω : ℝ) : ℂ) * x (2 * k + 1) +
        (Real.sin θ : ℂ) * x (2 * k + 2) := by
  rw [add_apply, lp.coeFn_add, Pi.add_apply, constOneShiftedA_apply_odd,
    constOneShiftedB_apply_odd, Complex.ofReal_sub]
  ring

private lemma constTwoAngle_add_apply_even_succ (ω θ : ℝ) (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    ((constOneShiftedA ω + constOneShiftedB θ) x) (2 * (k + 1)) =
      (Real.sin θ : ℂ) * x (2 * k + 1) +
        ((Real.cos ω - Real.cos θ : ℝ) : ℂ) * x (2 * k + 2) +
        (Real.sin ω : ℂ) * x (2 * k + 3) := by
  rw [add_apply, lp.coeFn_add, Pi.add_apply, constOneShiftedA_apply_even,
    show 2 * (k + 1) = 2 * k + 2 by omega, constOneShiftedB_apply_even_succ,
    Complex.ofReal_sub, show 2 * k + 2 + 1 = 2 * k + 3 by omega]
  ring

private lemma essentialSpectrum_constTwoAngle_add {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    essentialSpectrum ℂ (constOneShiftedA ω + constOneShiftedB θ) =
      Complex.ofReal '' (Set.Icc (-blockGapOuter ω θ) (-blockGapInner ω θ) ∪
        Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ)) := by
  have hA : constOneShiftedA ω = oneShiftedA (fun _ ↦ ω) := constOneShiftedA_def ω
  have hdecomp : constOneShiftedA ω + constOneShiftedB θ =
      blockToeplitzA ω θ + ((1 + Real.cos θ : ℝ) : ℂ) • truncProjection 1 := by
    rw [hA, ← constTwoAngle_add_sub_blockToeplitzA ω θ]
    abel
  rw [hdecomp, essentialSpectrum_add_of_isCompactOperator _
    ((isCompactOperator_truncProjection 1).smul ((1 + Real.cos θ : ℝ) : ℂ)),
    essentialSpectrum_blockToeplitzA hω hθ]

private lemma cos_ne_and_cos_ne_neg_of_ne {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (h1 : θ ≠ ω) (h2 : θ ≠ Real.pi - ω) :
    Real.cos θ ≠ Real.cos ω ∧ Real.cos θ ≠ -Real.cos ω := by
  refine ⟨fun hcos ↦ h1 (Real.strictAntiOn_cos.injOn ⟨hθ.1.le, hθ.2.le⟩
    ⟨hω.1.le, hω.2.le⟩ hcos), fun hcos ↦ h2 ?_⟩
  rw [← Real.cos_pi_sub ω] at hcos
  exact Real.strictAntiOn_cos.injOn ⟨hθ.1.le, hθ.2.le⟩
    ⟨by linarith [hω.2], by linarith [hω.1]⟩ hcos

private lemma abs_cos_sub_lt_blockGapInner_of_ne {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (h1 : θ ≠ ω) (h2 : θ ≠ Real.pi - ω) :
    |Real.cos θ - Real.cos ω| < blockGapInner ω θ := by
  obtain ⟨hc1, hc2⟩ := cos_ne_and_cos_ne_neg_of_ne hω hθ h1 h2
  have hsin_ne : Real.sin θ ≠ Real.sin ω := by
    intro hsin
    have hcsθ := Real.cos_sq_add_sin_sq θ
    have hcsω := Real.cos_sq_add_sin_sq ω
    have hsq : (Real.cos θ - Real.cos ω) * (Real.cos θ + Real.cos ω) = 0 := by
      linear_combination hcsθ - hcsω - (Real.sin θ + Real.sin ω) * hsin
    rcases mul_eq_zero.mp hsq with hsub | hadd
    · exact hc1 (sub_eq_zero.mp hsub)
    · exact hc2 (eq_neg_of_add_eq_zero_left hadd)
  have hlt_sq : |Real.cos θ - Real.cos ω| ^ 2 < blockGapInner ω θ ^ 2 := by
    rw [sq_abs, blockGapInner_sq]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hsin_ne)]
  by_contra! hle
  have hle_sq := pow_le_pow_left₀ (blockGapInner_nonneg ω θ) hle 2
  linarith

end Helpers

/-! ### Lemma 8, Section 5 Remark, and Theorem 9 -/

section LemmaEightAndTheoremNine

/-- **Lemma 8 (, lines 857--897)**: for $\omega, \theta \in (0, \pi)$ with
$\theta \notin \{\omega, \pi - \omega\}$,
$$\cos\theta - \cos\omega \notin \sigma_{\mathbb{R}}(A(\omega) + B(\theta)).$$ -/
theorem not_cos_sub_cos_mem_spectrum_real_constTwoAngle {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (h1 : θ ≠ ω) (h2 : θ ≠ Real.pi - ω) :
    Real.cos θ - Real.cos ω ∉ spectrum ℝ (constOneShiftedA ω + constOneShiftedB θ) := by
  intro hmem
  have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hδ_pos : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω.1 hω.2
  obtain ⟨hc_ne, _⟩ := cos_ne_and_cos_ne_neg_of_ne hω hθ h1 h2
  have h1c_pos : 0 < 1 + Real.cos θ := by
    have hgt : Real.cos Real.pi < Real.cos θ :=
      Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
    rw [Real.cos_pi] at hgt; linarith
  have h1γ_gt : -1 < Real.cos ω := by
    have hgt : Real.cos Real.pi < Real.cos ω :=
      Real.strictAntiOn_cos ⟨hω.1.le, hω.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hω.2
    rw [Real.cos_pi] at hgt; linarith
  have hc_lt1 : Real.cos θ < 1 := by
    have hlt : Real.cos θ < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
    rw [Real.cos_zero] at hlt; linarith
  have hnot_ess : ((Real.cos θ - Real.cos ω : ℝ) : ℂ) ∉
      essentialSpectrum ℂ (constOneShiftedA ω + constOneShiftedB θ) := by
    rw [essentialSpectrum_constTwoAngle_add hω hθ]
    rintro ⟨y, hy, hy_eq⟩
    have hyeq : y = Real.cos θ - Real.cos ω := Complex.ofReal_injective hy_eq
    subst hyeq
    have hlt := abs_cos_sub_lt_blockGapInner_of_ne hω hθ h1 h2
    rcases hy with ⟨_, hy2⟩ | ⟨hy1, _⟩
    · have := (abs_lt.mp hlt).1; linarith
    · have := (abs_lt.mp hlt).2; linarith
  have hspecC : ((Real.cos θ - Real.cos ω : ℝ) : ℂ) ∈
      spectrum ℂ (constOneShiftedA ω + constOneShiftedB θ) :=
    (mem_spectrum_real_iff_complex''' _ _).mp hmem
  obtain ⟨x_ker, y_ker, hxy_ne⟩ := nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum
    (IsSelfAdjoint.add (isSelfAdjoint_constOneShiftedA ω) (isSelfAdjoint_constOneShiftedB θ))
    ⟨hspecC, hnot_ess⟩
  set x : ℓ²(ℕ, ℂ) := x_ker.1 - y_ker.1
  have hx_ne : x ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy_ne)
  have hker : ((constOneShiftedA ω + constOneShiftedB θ -
      ((Real.cos θ - Real.cos ω : ℝ) : ℂ) • 1) x) = 0 := Submodule.sub_mem _ x_ker.2 y_ker.2
  rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at hker
  have hcoord : ∀ n : ℕ, ((constOneShiftedA ω + constOneShiftedB θ) x) n =
      ((Real.cos θ - Real.cos ω : ℝ) : ℂ) * x n := by
    intro n
    have h1 := congrArg (fun y : ℓ²(ℕ, ℂ) ↦ y n) hker
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
    exact h1
  have hrec0 : ((1 + 2 * Real.cos ω - Real.cos θ : ℝ) : ℂ) * x 0 +
      (Real.sin ω : ℂ) * x 1 = 0 := by
    have h0 := hcoord 0
    rw [constTwoAngle_add_apply_zero] at h0
    have h0' : ((1 + Real.cos ω : ℝ) : ℂ) * x 0 + (Real.sin ω : ℂ) * x 1 -
        ((Real.cos θ - Real.cos ω : ℝ) : ℂ) * x 0 = 0 := sub_eq_zero.mpr h0
    convert h0' using 1
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    ring
  have hrec_odd : ∀ k : ℕ, (Real.sin ω : ℂ) * x (2 * k) + (Real.sin θ : ℂ) * x (2 * k + 2) = 0 := by
    intro k
    have hk := hcoord (2 * k + 1)
    rw [constTwoAngle_add_apply_odd] at hk
    have hk' : (Real.sin ω : ℂ) * x (2 * k) +
        ((Real.cos θ - Real.cos ω : ℝ) : ℂ) * x (2 * k + 1) +
        (Real.sin θ : ℂ) * x (2 * k + 2) -
        ((Real.cos θ - Real.cos ω : ℝ) : ℂ) * x (2 * k + 1) = 0 := sub_eq_zero.mpr hk
    convert hk' using 1
    ring
  have hrec_even : ∀ k : ℕ,
      (Real.sin θ : ℂ) * x (2 * k + 1) +
        2 * ((Real.cos ω - Real.cos θ : ℝ) : ℂ) * x (2 * k + 2) +
        (Real.sin ω : ℂ) * x (2 * k + 3) = 0 := by
    intro k
    have hk := hcoord (2 * (k + 1))
    rw [constTwoAngle_add_apply_even_succ] at hk
    have hk' : (Real.sin θ : ℂ) * x (2 * k + 1) +
        ((Real.cos ω - Real.cos θ : ℝ) : ℂ) * x (2 * k + 2) +
        (Real.sin ω : ℂ) * x (2 * k + 3) -
        ((Real.cos θ - Real.cos ω : ℝ) : ℂ) * x (2 * (k + 1)) = 0 := sub_eq_zero.mpr hk
    rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hk'
    convert hk' using 1
    simp only [Complex.ofReal_sub]
    ring
  let q : ℝ := -Real.sin ω / Real.sin θ
  have hq_even : ∀ k : ℕ, x (2 * k) = ((q : ℝ) : ℂ) ^ k * x 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_succ']
      have h1 := hrec_odd k
      rw [ih] at h1
      have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hqC : (Real.sin θ : ℂ) * (q : ℂ) = -(Real.sin ω : ℂ) := by
        dsimp [q]; rw [Complex.ofReal_div, Complex.ofReal_neg, mul_div_cancel₀ _ hsC]
      apply mul_left_cancel₀ hsC
      calc
        (Real.sin θ : ℂ) * x (2 * k + 2) =
            -((Real.sin ω : ℂ) * (((q : ℝ) : ℂ) ^ k * x 0)) := eq_neg_of_add_eq_zero_right h1
        _ = (-(Real.sin ω : ℂ)) * (((q : ℝ) : ℂ) ^ k * x 0) := by ring
        _ = ((Real.sin θ : ℂ) * (q : ℂ)) * (((q : ℝ) : ℂ) ^ k * x 0) := by rw [hqC]
        _ = (Real.sin θ : ℂ) * ((q : ℂ) * ((q : ℝ) : ℂ) ^ k * x 0) := by ring
  have hx0_imp_zero : x 0 = 0 → False := by
    intro hx0
    have heven0 : ∀ k : ℕ, x (2 * k) = 0 := fun k ↦ by rw [hq_even k, hx0, mul_zero]
    have hodd0 : ∀ k : ℕ, x (2 * k + 1) = 0 := by
      intro k
      induction k with
      | zero =>
        have h1 := hrec0
        rw [hx0, mul_zero, zero_add] at h1
        exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hδ_pos.ne')
      | succ k ih =>
        have h1 := hrec_even k
        rw [ih, mul_zero, zero_add, show 2 * k + 2 = 2 * (k + 1) by omega, heven0 (k + 1),
          mul_zero, zero_add] at h1
        exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hδ_pos.ne')
    apply hx_ne; apply lp.ext; ext n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact heven0 k
    · exact hodd0 k
  by_cases hsin : Real.sin θ ≤ Real.sin ω
  · have hq_ge1 : 1 ≤ |q| := by
      dsimp [q]
      rw [abs_div, abs_neg, abs_of_pos hδ_pos, abs_of_pos hs_pos, one_le_div hs_pos]
      exact hsin
    have hlim : Tendsto (fun k : ℕ ↦ ‖x (2 * k)‖) atTop (𝓝 0) :=
      ((tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_coord_zero_of_lp x)).comp
        (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)))
    have hx0 : x 0 = 0 := by
      by_contra hx0_ne
      have hpos : 0 < ‖x 0‖ := norm_pos_iff.mpr hx0_ne
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (‖x 0‖ / 2) (by positivity)
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hq_even N, norm_mul,
        norm_pow, Complex.norm_real, Real.norm_eq_abs] at h1
      have hpow : 1 ≤ |q| ^ N := one_le_pow₀ hq_ge1
      nlinarith
    exact hx0_imp_zero hx0
  · push Not at hsin
    have hq_lt1 : |q| < 1 := by
      dsimp [q]
      rw [abs_div, abs_neg, abs_of_pos hδ_pos, abs_of_pos hs_pos, div_lt_one hs_pos]
      exact hsin
    have hq2_lt1 : ‖(q ^ 2 : ℝ)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_pow]
      nlinarith [abs_nonneg q]
    have htel : ∀ k : ℕ,
        (Real.sin θ : ℂ) * (((q : ℝ) : ℂ) ^ k * x (2 * k + 1) -
          ((q : ℝ) : ℂ) ^ (k + 1) * x (2 * k + 3)) +
        2 * ((Real.cos ω - Real.cos θ : ℝ) : ℂ) * (q : ℂ) *
          ((q ^ 2 : ℝ) : ℂ) ^ k * x 0 = 0 := by
      intro k
      have hk := hrec_even k
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, hq_even (k + 1)] at hk
      have hδC : (Real.sin ω : ℂ) = -(Real.sin θ : ℂ) * (q : ℂ) := by
        have h1 : Real.sin ω = -Real.sin θ * q := by
          dsimp [q]; field_simp [hs_pos.ne']
        exact_mod_cast h1
      have hmul := congrArg (fun z : ℂ ↦ ((q : ℝ) : ℂ) ^ k * z) hk
      simp only [mul_zero] at hmul
      rw [← hmul]
      rw [hδC, pow_succ', Complex.ofReal_pow]
      ring
    have hsumN : ∀ N : ℕ,
        (Real.sin θ : ℂ) * (x 1 - ((q : ℝ) : ℂ) ^ N * x (2 * N + 1)) +
        2 * ((Real.cos ω - Real.cos θ : ℝ) : ℂ) * (q : ℂ) *
          (∑ k ∈ Finset.range N, ((q ^ 2 : ℝ) : ℂ) ^ k) * x 0 = 0 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have hstep := htel N
        linear_combination ih + hstep
    have hq_lim : Tendsto (fun N : ℕ ↦ ((q : ℝ) : ℂ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
        simpa [Complex.norm_real, Real.norm_eq_abs] using hq_lt1)
    have htail_lim : Tendsto (fun N : ℕ ↦ ((q : ℝ) : ℂ) ^ N * x (2 * N + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hq_norm_mul : Tendsto (fun N : ℕ ↦ ‖((q : ℝ) : ℂ) ^ N‖ * ‖x‖) atTop (𝓝 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hq_lim).mul_const ‖x‖
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hq_norm_mul
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_coord_le_norm_lp x (2 * N + 1)) (norm_nonneg _)
    have hgeom_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((q ^ 2 : ℝ) : ℂ) ^ k) atTop
        (𝓝 (((1 - q ^ 2)⁻¹ : ℝ) : ℂ)) := by
      have h1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (q ^ 2) ^ k) atTop
          (𝓝 ((1 - q ^ 2)⁻¹)) :=
        (hasSum_geometric_of_norm_lt_one hq2_lt1).tendsto_sum_nat
      have h2 : Tendsto (fun N : ℕ ↦ ((∑ k ∈ Finset.range N, (q ^ 2) ^ k : ℝ) : ℂ)) atTop
          (𝓝 (((1 - q ^ 2)⁻¹ : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp h1
      simpa only [Complex.ofReal_sum, Complex.ofReal_pow] using h2
    have hlim_tot : Tendsto (fun N : ℕ ↦
        (Real.sin θ : ℂ) * (x 1 - ((q : ℝ) : ℂ) ^ N * x (2 * N + 1)) +
        2 * ((Real.cos ω - Real.cos θ : ℝ) : ℂ) * (q : ℂ) *
          (∑ k ∈ Finset.range N, ((q ^ 2 : ℝ) : ℂ) ^ k) * x 0) atTop
        (𝓝 ((Real.sin θ : ℂ) * (x 1 - 0) +
          2 * ((Real.cos ω - Real.cos θ : ℝ) : ℂ) * (q : ℂ) *
            (((1 - q ^ 2)⁻¹ : ℝ) : ℂ) * x 0)) :=
      ((tendsto_const_nhds.sub htail_lim).const_mul _).add
        (((hgeom_lim.const_mul _).mul_const _))
    have hlim0 : (Real.sin θ : ℂ) * x 1 +
        2 * ((Real.cos ω - Real.cos θ : ℝ) : ℂ) * (q : ℂ) *
          (((1 - q ^ 2)⁻¹ : ℝ) : ℂ) * x 0 = 0 := by
      have h0_seq : (fun N : ℕ ↦
          (Real.sin θ : ℂ) * (x 1 - ((q : ℝ) : ℂ) ^ N * x (2 * N + 1)) +
          2 * ((Real.cos ω - Real.cos θ : ℝ) : ℂ) * (q : ℂ) *
            (∑ k ∈ Finset.range N, ((q ^ 2 : ℝ) : ℂ) ^ k) * x 0) = fun _ ↦ 0 :=
        funext hsumN
      have hconst : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop (𝓝 0) := tendsto_const_nhds
      rw [← h0_seq] at hconst
      have heq := tendsto_nhds_unique hlim_tot hconst
      simpa using heq
    have halg : ((-(1 + Real.cos θ) * (Real.sin θ ^ 2 - Real.sin ω ^ 2) +
        2 * (Real.cos θ - Real.cos ω) * Real.sin θ ^ 2 : ℝ) : ℂ) * x 0 = 0 := by
      have hs2_sub_δ2 : Real.sin θ ^ 2 - Real.sin ω ^ 2 ≠ 0 := by nlinarith
      have h1q2 : 1 - q ^ 2 = (Real.sin θ ^ 2 - Real.sin ω ^ 2) / Real.sin θ ^ 2 := by
        dsimp [q]; field_simp [hs_pos.ne']
      have hq_inv : q * (1 - q ^ 2)⁻¹ = -Real.sin ω * Real.sin θ /
          (Real.sin θ ^ 2 - Real.sin ω ^ 2) := by
        rw [h1q2]; dsimp [q]; field_simp [hs_pos.ne', hs2_sub_δ2]
      have hq_invC : (q : ℂ) * (((1 - q ^ 2)⁻¹ : ℝ) : ℂ) =
          ((-Real.sin ω * Real.sin θ / (Real.sin θ ^ 2 - Real.sin ω ^ 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hq_inv]
      have hlim0' : (Real.sin θ : ℂ) * x 1 +
          2 * ((Real.cos ω - Real.cos θ : ℝ) : ℂ) *
            ((q : ℂ) * (((1 - q ^ 2)⁻¹ : ℝ) : ℂ)) * x 0 = 0 := by
        linear_combination hlim0
      rw [hq_invC] at hlim0'
      have hcomb : ((Real.sin ω * (2 * (Real.cos ω - Real.cos θ) *
          (-Real.sin ω * Real.sin θ / (Real.sin θ ^ 2 - Real.sin ω ^ 2))) -
          Real.sin θ * (1 + 2 * Real.cos ω - Real.cos θ) : ℝ) : ℂ) * x 0 = 0 := by
        have h1 : (Real.sin ω : ℂ) * ((Real.sin θ : ℂ) * x 1 +
            2 * ((Real.cos ω - Real.cos θ : ℝ) : ℂ) *
              ((-Real.sin ω * Real.sin θ / (Real.sin θ ^ 2 - Real.sin ω ^ 2) : ℝ) : ℂ) * x 0) -
            (Real.sin θ : ℂ) *
              (((1 + 2 * Real.cos ω - Real.cos θ : ℝ) : ℂ) * x 0 + (Real.sin ω : ℂ) * x 1) = 0 := by
          linear_combination (Real.sin ω : ℂ) * hlim0' - (Real.sin θ : ℂ) * hrec0
        convert h1 using 1
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      have hscale := congrArg (fun z : ℂ ↦
        ((Real.sin θ ^ 2 - Real.sin ω ^ 2 : ℝ) : ℂ) * z) hcomb
      simp only [mul_zero] at hscale
      have hreal_id : (Real.sin θ ^ 2 - Real.sin ω ^ 2) *
          (Real.sin ω * (2 * (Real.cos ω - Real.cos θ) *
            (-Real.sin ω * Real.sin θ / (Real.sin θ ^ 2 - Real.sin ω ^ 2))) -
            Real.sin θ * (1 + 2 * Real.cos ω - Real.cos θ)) =
          (-(1 + Real.cos θ) * (Real.sin θ ^ 2 - Real.sin ω ^ 2) +
            2 * (Real.cos θ - Real.cos ω) * Real.sin θ ^ 2) * Real.sin θ := by
        field_simp [hs2_sub_δ2]; ring
      have hscale' : (((-(1 + Real.cos θ) * (Real.sin θ ^ 2 - Real.sin ω ^ 2) +
          2 * (Real.cos θ - Real.cos ω) * Real.sin θ ^ 2) * Real.sin θ : ℝ) : ℂ) * x 0 = 0 := by
        rw [← hreal_id, Complex.ofReal_mul, mul_assoc]
        exact hscale
      rw [Complex.ofReal_mul, mul_right_comm] at hscale'
      exact (mul_eq_zero.mp hscale').resolve_right (Complex.ofReal_ne_zero.mpr hs_pos.ne')
    have hfactor : -(1 + Real.cos θ) * (Real.sin θ ^ 2 - Real.sin ω ^ 2) +
        2 * (Real.cos θ - Real.cos ω) * Real.sin θ ^ 2 =
        (Real.cos θ - Real.cos ω) * (1 + Real.cos θ) * (Real.cos ω - Real.cos θ + 2) := by
      have hcsθ := Real.cos_sq_add_sin_sq θ
      have hcsω := Real.cos_sq_add_sin_sq ω
      linear_combination (-1 + Real.cos θ - 2 * Real.cos ω) * hcsθ +
        (1 + Real.cos θ) * hcsω
    rcases mul_eq_zero.mp halg with hzero | hx0
    · have hreal0 : -(1 + Real.cos θ) * (Real.sin θ ^ 2 - Real.sin ω ^ 2) +
          2 * (Real.cos θ - Real.cos ω) * Real.sin θ ^ 2 = 0 :=
        Complex.ofReal_eq_zero.mp hzero
      rw [hfactor] at hreal0
      have h1 : Real.cos θ - Real.cos ω ≠ 0 := sub_ne_zero.mpr hc_ne
      have h2' : Real.cos ω - Real.cos θ + 2 = 0 :=
        ((mul_eq_zero.mp hreal0).resolve_left (mul_ne_zero h1 h1c_pos.ne'))
      linarith
    · exact hx0_imp_zero hx0

/-- **Section 5 Remark (lines 901--905, interval characterization)**: for all
$\omega, \theta \in (0, \pi)$, setting $\alpha = \min(\omega, \pi - \omega)$ and
$\beta = \max(\omega, \pi - \omega)$,
$$\sin\theta \le \sin\omega \iff \theta \in (0, \alpha] \cup [\beta, \pi), \qquad
\sin\omega < \sin\theta \iff \theta \in (\alpha, \beta).$$ -/
theorem sin_le_sin_iff_mem_Ioc_union_Ico {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (Real.sin θ ≤ Real.sin ω ↔
        θ ∈ Set.Ioc 0 (min ω (Real.pi - ω)) ∪ Set.Ico (max ω (Real.pi - ω)) Real.pi) ∧
      (Real.sin ω < Real.sin θ ↔
        θ ∈ Set.Ioo (min ω (Real.pi - ω)) (max ω (Real.pi - ω))) := by
  have hcos_sq_iff : Real.sin θ ≤ Real.sin ω ↔ Real.cos ω ^ 2 ≤ Real.cos θ ^ 2 := by
    have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hδ_pos : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω.1 hω.2
    have hcsθ := Real.cos_sq_add_sin_sq θ
    have hcsω := Real.cos_sq_add_sin_sq ω
    constructor
    · intro hle
      have hsq : Real.sin θ ^ 2 ≤ Real.sin ω ^ 2 :=
        pow_le_pow_left₀ hs_pos.le hle 2
      linarith
    · intro hle
      by_contra! hgt
      have hsq : Real.sin ω ^ 2 < Real.sin θ ^ 2 :=
        pow_lt_pow_left₀ hgt hδ_pos.le two_ne_zero
      linarith
  have habs_iff : Real.cos ω ^ 2 ≤ Real.cos θ ^ 2 ↔ |Real.cos ω| ≤ |Real.cos θ| := by
    constructor
    · intro hle
      by_contra! hgt
      have hsq := pow_lt_pow_left₀ hgt (abs_nonneg _) two_ne_zero
      rw [sq_abs, sq_abs] at hsq
      linarith
    · intro hle
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rwa [sq_abs, sq_abs] at hsq
  have hα : min ω (Real.pi - ω) ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_min hω.1 (by linarith [hω.2]), lt_of_le_of_lt (min_le_left _ _) hω.2⟩
  have hβ : max ω (Real.pi - ω) ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_lt_of_le hω.1 (le_max_left _ _), max_lt hω.2 (by linarith [hω.1])⟩
  have hcos_α : Real.cos (min ω (Real.pi - ω)) = |Real.cos ω| := by
    rcases le_or_gt ω (Real.pi / 2) with hle | hgt
    · have hmin : min ω (Real.pi - ω) = ω := min_eq_left (by linarith)
      rw [hmin, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hω.1], hle⟩)]
    · have hmin : min ω (Real.pi - ω) = Real.pi - ω := min_eq_right (by linarith)
      rw [hmin, Real.cos_pi_sub,
        abs_of_neg (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [hω.2]))]
  have hcos_β : Real.cos (max ω (Real.pi - ω)) = -|Real.cos ω| := by
    rcases le_or_gt ω (Real.pi / 2) with hle | hgt
    · have hmax : max ω (Real.pi - ω) = Real.pi - ω := max_eq_right (by linarith)
      rw [hmax, Real.cos_pi_sub,
        abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hω.1], hle⟩)]
    · have hmax : max ω (Real.pi - ω) = ω := max_eq_left (by linarith)
      rw [hmax, abs_of_neg (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [hω.2])),
        neg_neg]
  have hpart1 : Real.sin θ ≤ Real.sin ω ↔
      θ ∈ Set.Ioc 0 (min ω (Real.pi - ω)) ∪ Set.Ico (max ω (Real.pi - ω)) Real.pi := by
    rw [hcos_sq_iff, habs_iff]
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ico, hθ.1, hθ.2, true_and, and_true]
    constructor
    · intro habs
      rcases le_abs.mp habs with hpos | hneg
      · left; rw [← hcos_α] at hpos
        by_contra! hgt
        have hlt := Real.strictAntiOn_cos ⟨hα.1.le, hα.2.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hgt
        linarith
      · right
        have hneg' : Real.cos (max ω (Real.pi - ω)) ≥ Real.cos θ := by linarith
        by_contra! hlt
        have hgt := Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨hβ.1.le, hβ.2.le⟩ hlt
        linarith
    · rintro (hle | hge)
      · rw [← hcos_α]
        exact le_abs_self _ |>.trans'
          (Real.strictAntiOn_cos.antitoneOn ⟨hθ.1.le, hθ.2.le⟩ ⟨hα.1.le, hα.2.le⟩ hle)
      · have h1 := Real.strictAntiOn_cos.antitoneOn ⟨hβ.1.le, hβ.2.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hge
        exact neg_le_abs _ |>.trans' (by linarith)
  refine ⟨hpart1, ?_⟩
  rw [← not_iff_not]; push Not; rw [hpart1]
  simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ico, Set.mem_Ioo, hθ.1, hθ.2, true_and, and_true,
    not_and_or, not_lt]

/-- **Section 5 Remark (lines 902--905, spectral membership)**: for all
$\omega, \theta \in (0, \pi)$,
$$\sin\theta < \sin\omega \iff \cos\theta - \cos\omega \notin \sigma_{\mathbb{R}}(T(\tilde{a})).$$
-/
theorem sin_lt_sin_iff_not_mem_spectrum_real_blockToeplitzTildeA {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Real.sin θ < Real.sin ω ↔
      Real.cos θ - Real.cos ω ∉ spectrum ℝ (blockToeplitzTildeA ω θ) := by
  constructor
  · intro hsin hmem
    rw [spectrum_real_blockToeplitzTildeA_of_sin_le hω hθ hsin.le] at hmem
    have h1 : θ ≠ ω := fun h ↦ by subst h; linarith
    have h2 : θ ≠ Real.pi - ω := fun h ↦ by
      subst h; rw [Real.sin_pi_sub] at hsin; linarith
    have hlt := abs_cos_sub_lt_blockGapInner_of_ne hω hθ h1 h2
    rcases hmem with ⟨_, hle⟩ | ⟨hge, _⟩
    · have := (abs_lt.mp hlt).1; linarith
    · have := (abs_lt.mp hlt).2; linarith
  · intro hnot
    by_contra! hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · apply hnot
      rw [spectrum_real_blockToeplitzTildeA_of_sin_le hω hθ heq.symm.le]
      have habs : |Real.cos θ - Real.cos ω| = blockGapInner ω θ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (blockGapInner_nonneg ω θ)]
        congr 1
        rw [blockGapInner_sq, heq]
        ring
      have hle_outer : blockGapInner ω θ ≤ blockGapOuter ω θ :=
        (blockGapInner_lt_blockGapOuter hω hθ).le
      rcases le_or_gt 0 (Real.cos θ - Real.cos ω) with h0 | h0
      · rw [abs_of_nonneg h0] at habs
        exact Or.inr ⟨habs.ge, habs.le.trans hle_outer⟩
      · rw [abs_of_neg h0] at habs
        exact Or.inl ⟨by linarith, by linarith⟩
    · apply hnot
      rw [spectrum_real_blockToeplitzTildeA_of_sin_gt hω hθ hgt]
      exact Or.inr (Set.mem_singleton _)

/-- **Section 5 Remark (lines 904--906, spectral membership)**: for all
$\omega, \theta \in (0, \pi)$,
$$\sin\omega \le \sin\theta \iff \cos\theta - \cos\omega \in \sigma_{\mathbb{R}}(T(\tilde{a})).$$ -/
theorem sin_le_sin_iff_mem_spectrum_real_blockToeplitzTildeA {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Real.sin ω ≤ Real.sin θ ↔
      Real.cos θ - Real.cos ω ∈ spectrum ℝ (blockToeplitzTildeA ω θ) := by
  have h := sin_lt_sin_iff_not_mem_spectrum_real_blockToeplitzTildeA hω hθ
  rw [← not_iff_not]; push Not; exact h

/-- Counterexample to the literal interval orientation in lines 902--904 of `arXiv:2601.09392v3`
when $\omega > \pi/2$: for $\omega = 3\pi/4$ and $\theta = \pi/2$, $\sin\theta = 1 > \sqrt{2}/2 =
\sin\omega$, yet $\theta \in (0, \omega] \cup [\pi - \omega, \pi)$ and $(\omega, \pi - \omega) =
\emptyset$. -/
theorem not_sin_le_sin_of_three_pi_div_four_pi_div_two :
    Real.sin (3 * Real.pi / 4) < Real.sin (Real.pi / 2) ∧
      Real.pi / 2 ∈
        Set.Ioc 0 (3 * Real.pi / 4) ∪ Set.Ico (Real.pi - 3 * Real.pi / 4) Real.pi ∧
      Real.pi / 2 ∉ Set.Ioo (3 * Real.pi / 4) (Real.pi - 3 * Real.pi / 4) := by
  have hsin34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  have hlt1 : Real.sqrt 2 / 2 < 1 := by
    have h2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hsin34, Real.sin_pi_div_two]; exact hlt1
  · left; exact ⟨Real.pi_div_two_pos, by linarith [Real.pi_pos]⟩
  · simp only [Set.mem_Ioo, not_and_or, not_lt]
    exact Or.inl (by linarith [Real.pi_pos])

/-- Boundary counterexample to the literal non-strict inequality
$s \le \delta \implies c - \gamma \notin \sigma(T(\tilde{a}))$ in lines 902--903 of
`arXiv:2601.09392v3`: at $\omega = \theta = \pi/4$, $s = \delta$ yet
$\cos\theta - \cos\omega = 0 = \lambda_1 \in \sigma_{\mathbb{R}}(T(\tilde{a}))$. -/
theorem cos_sub_cos_mem_spectrum_real_blockToeplitzTildeA_pi_div_four :
    let ω := Real.pi / 4
    ω ∈ Set.Ioo 0 Real.pi ∧
      Real.cos ω - Real.cos ω ∈ spectrum ℝ (blockToeplitzTildeA ω ω) := by
  intro ω
  have hω : Real.pi / 4 ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨hω, (sin_le_sin_iff_mem_spectrum_real_blockToeplitzTildeA hω hω).mp le_rfl⟩

/-- **Theorem 9 (, part 1)**: for $\omega, \theta \in (0, \pi)$ with
$\sin\theta \le \sin\omega$,
$$\sigma_{\mathbb{R}}(A(\omega) + B(\theta)) = \Lambda.$$ -/
theorem spectrum_real_constTwoAngle_of_sin_le {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hsin : Real.sin θ ≤ Real.sin ω) :
    spectrum ℝ (constOneShiftedA ω + constOneShiftedB θ) =
      twoAngleLimitSpectrum ω θ (constOneShiftedA ω) (constOneShiftedB θ) := by
  have hA : constOneShiftedA ω = oneShiftedA (fun _ ↦ ω) := constOneShiftedA_def ω
  have hB : constOneShiftedB θ = oneShiftedB (fun _ ↦ θ) := constOneShiftedB_def θ
  rw [hA, hB, twoAngleLimitSpectrum_eq_spectrum_real_of_sin_le
    tendsto_const_nhds tendsto_const_nhds hω hθ hsin]

/-- **Theorem 9 (, part 2)**: for $\omega, \theta \in (0, \pi)$ with
$\sin\omega < \sin\theta$,
$$\sigma_{\mathbb{R}}(A(\omega) + B(\theta)) = \Lambda \setminus \{\cos\theta - \cos\omega\}.$$ -/
theorem spectrum_real_constTwoAngle_of_sin_gt {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hsin : Real.sin ω < Real.sin θ) :
    spectrum ℝ (constOneShiftedA ω + constOneShiftedB θ) =
      twoAngleLimitSpectrum ω θ (constOneShiftedA ω) (constOneShiftedB θ) \
        {Real.cos θ - Real.cos ω} := by
  have h1 : θ ≠ ω := fun h ↦ by subst h; linarith
  have h2 : θ ≠ Real.pi - ω := fun h ↦ by
    subst h; rw [Real.sin_pi_sub] at hsin; linarith
  have hnot_AB := not_cos_sub_cos_mem_spectrum_real_constTwoAngle hω hθ h1 h2
  have hA : constOneShiftedA ω = oneShiftedA (fun _ ↦ ω) := constOneShiftedA_def ω
  have hB : constOneShiftedB θ = oneShiftedB (fun _ ↦ θ) := constOneShiftedB_def θ
  have hdiff := twoAngleLimitSpectrum_diff_subset (ω := fun _ ↦ ω) (θ := fun _ ↦ θ)
    tendsto_const_nhds tendsto_const_nhds hω hθ
  rw [← hA, ← hB] at hdiff
  ext μ
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · intro hμ
    rw [twoAngleLimitSpectrum_def]
    exact ⟨Set.subset_union_left hμ, fun heq ↦ hnot_AB (heq ▸ hμ)⟩
  · rintro ⟨hμ_Λ, hμ_ne⟩
    by_contra hnot
    exact hμ_ne (Set.mem_singleton_iff.mp (hdiff ⟨hμ_Λ, hnot⟩))

end LemmaEightAndTheoremNine

/-! ### Theorem 10: Explicit commutator spectral radius for two constant angles
-/

section TheoremTen

private lemma exists_sub_unit_root_of_sum_gt_two {r : ℝ} (hr : 2 < |r|) :
    ∃ q₁ q₂ : ℝ, |q₁| < 1 ∧ 1 < |q₂| ∧ q₁ + q₂ = r ∧ q₁ * q₂ = 1 ∧ q₁ ^ 2 - r * q₁ + 1 = 0 := by
  have hr2 : 4 < r ^ 2 := by
    have h := pow_lt_pow_left₀ hr (by norm_num) two_ne_zero; rw [sq_abs] at h; linarith
  set d := Real.sqrt (r ^ 2 - 4)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hd_sq : d ^ 2 = r ^ 2 - 4 := Real.sq_sqrt (by linarith)
  let q₁ : ℝ := if 0 ≤ r then (r - d) / 2 else (r + d) / 2
  let q₂ : ℝ := if 0 ≤ r then (r + d) / 2 else (r - d) / 2
  have hsum : q₁ + q₂ = r := by dsimp [q₁, q₂]; split_ifs <;> ring
  have hprod : q₁ * q₂ = 1 := by dsimp [q₁, q₂]; split_ifs <;> linear_combination -hd_sq / 4
  have hq₂_gt : 1 < |q₂| := by
    dsimp [q₂]
    split_ifs with h0
    · rw [abs_of_nonneg h0] at hr
      rw [abs_of_pos (by linarith)]; linarith
    · push Not at h0
      rw [abs_of_neg h0] at hr
      rw [abs_of_neg (by linarith)]; linarith
  have hq₁_lt : |q₁| < 1 := by
    have habs_prod : |q₁| * |q₂| = 1 := by rw [← abs_mul, hprod, abs_one]
    have hq₂_pos : 0 < |q₂| := zero_lt_one.trans hq₂_gt
    nlinarith [abs_nonneg q₁]
  refine ⟨q₁, q₂, hq₁_lt, hq₂_gt, hsum, hprod, ?_⟩
  linear_combination q₁ * hsum - hprod

private lemma discrete_eigenvalue_constTwoAngle_mem_zero_two {ω θ μ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hμ_spec : μ ∈ spectrum ℝ (constOneShiftedA ω + constOneShiftedB θ))
    (hμ_band : μ ∉ Set.Icc (-blockGapOuter ω θ) (-blockGapInner ω θ) ∪
      Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ))
    (hμ_ne : μ ≠ Real.cos θ - Real.cos ω) :
    μ = 0 ∨ μ = 2 := by
  have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hδ_pos : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω.1 hω.2
  have h1c_pos : 0 < 1 + Real.cos θ := by
    have hgt : Real.cos Real.pi < Real.cos θ :=
      Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
    rw [Real.cos_pi] at hgt; linarith
  have hnot_ess : ((μ : ℂ) ∉ essentialSpectrum ℂ (constOneShiftedA ω + constOneShiftedB θ)) := by
    rw [essentialSpectrum_constTwoAngle_add hω hθ]
    rintro ⟨y, hy, hy_eq⟩
    exact hμ_band (Complex.ofReal_injective hy_eq ▸ hy)
  obtain ⟨x_ker, y_ker, hxy_ne⟩ := nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum
    (IsSelfAdjoint.add (isSelfAdjoint_constOneShiftedA ω) (isSelfAdjoint_constOneShiftedB θ))
    ⟨(mem_spectrum_real_iff_complex''' _ _).mp hμ_spec, hnot_ess⟩
  set x : ℓ²(ℕ, ℂ) := x_ker.1 - y_ker.1
  have hx_ne : x ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy_ne)
  have hker : ((constOneShiftedA ω + constOneShiftedB θ - (μ : ℂ) • 1) x) = 0 :=
    Submodule.sub_mem _ x_ker.2 y_ker.2
  rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at hker
  have hcoord : ∀ n : ℕ, ((constOneShiftedA ω + constOneShiftedB θ) x) n = (μ : ℂ) * x n := by
    intro n
    have h1 := congrArg (fun y : ℓ²(ℕ, ℂ) ↦ y n) hker
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
    exact h1
  set c := Real.cos θ
  set s := Real.sin θ
  set γ := Real.cos ω
  set δ := Real.sin ω
  have hrec0 : ((1 + γ - μ : ℝ) : ℂ) * x 0 + (δ : ℂ) * x 1 = 0 := by
    have h0 := hcoord 0; rw [constTwoAngle_add_apply_zero] at h0
    have h0' : ((1 + γ : ℝ) : ℂ) * x 0 + (δ : ℂ) * x 1 - (μ : ℂ) * x 0 = 0 := sub_eq_zero.mpr h0
    convert h0' using 1
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]; ring
  have hrec_odd : ∀ k : ℕ, (δ : ℂ) * x (2 * k) + ((c - γ - μ : ℝ) : ℂ) * x (2 * k + 1) +
      (s : ℂ) * x (2 * k + 2) = 0 := by
    intro k; have hk := hcoord (2 * k + 1); rw [constTwoAngle_add_apply_odd] at hk
    have hk' := sub_eq_zero.mpr hk
    convert hk' using 1
    simp only [Complex.ofReal_sub]; ring
  have hrec_even : ∀ k : ℕ, (s : ℂ) * x (2 * k + 1) + ((γ - c - μ : ℝ) : ℂ) * x (2 * k + 2) +
      (δ : ℂ) * x (2 * k + 3) = 0 := by
    intro k; have hk := hcoord (2 * (k + 1)); rw [constTwoAngle_add_apply_even_succ] at hk
    have hk' := sub_eq_zero.mpr hk
    rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hk'
    convert hk' using 1
    simp only [Complex.ofReal_sub]; ring
  have h_elim_odd : ∀ k : ℕ,
      (s : ℂ) * ((c - γ - μ : ℝ) : ℂ) * x (2 * k + 1) =
        -(δ * s : ℂ) * x (2 * k) - (s ^ 2 : ℂ) * x (2 * k + 2) := by
    intro k
    have hk := hrec_odd k
    linear_combination (s : ℂ) * hk
  have h_three_term : ∀ k : ℕ,
      (δ * s : ℂ) * x (2 * k) +
        ((s ^ 2 + δ ^ 2 + (c - γ) ^ 2 - μ ^ 2 : ℝ) : ℂ) * x (2 * k + 2) +
        (δ * s : ℂ) * x (2 * k + 4) = 0 := by
    intro k
    have he := hrec_even k
    have ho1 := h_elim_odd k
    have ho2 := h_elim_odd (k + 1)
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega,
      show 2 * k + 2 + 2 = 2 * k + 4 by omega] at ho2
    have hmul := congrArg (fun z : ℂ ↦ ((c - γ - μ : ℝ) : ℂ) * z) he
    simp only [mul_zero] at hmul
    have hneg0 : -((δ * s : ℂ) * x (2 * k) +
        ((s ^ 2 + δ ^ 2 + (c - γ) ^ 2 - μ ^ 2 : ℝ) : ℂ) * x (2 * k + 2) +
        (δ * s : ℂ) * x (2 * k + 4)) = 0 := by
      calc
        -((δ * s : ℂ) * x (2 * k) +
            ((s ^ 2 + δ ^ 2 + (c - γ) ^ 2 - μ ^ 2 : ℝ) : ℂ) * x (2 * k + 2) +
            (δ * s : ℂ) * x (2 * k + 4)) =
          (-(δ * s : ℂ) * x (2 * k) - (s ^ 2 : ℂ) * x (2 * k + 2)) +
            ((c - γ - μ : ℝ) : ℂ) * ((γ - c - μ : ℝ) : ℂ) * x (2 * k + 2) +
            ((δ : ℂ) / (s : ℂ)) *
              (-(δ * s : ℂ) * x (2 * k + 2) - (s ^ 2 : ℂ) * x (2 * k + 4)) := by
          have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
          field_simp [hsC]
          simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow]
          ring
        _ = ((s : ℂ) * ((c - γ - μ : ℝ) : ℂ) * x (2 * k + 1)) +
            ((c - γ - μ : ℝ) : ℂ) * ((γ - c - μ : ℝ) : ℂ) * x (2 * k + 2) +
            ((δ : ℂ) / (s : ℂ)) * ((s : ℂ) * ((c - γ - μ : ℝ) : ℂ) * x (2 * k + 3)) := by
          rw [← ho1, ← ho2]
        _ = ((c - γ - μ : ℝ) : ℂ) *
            ((s : ℂ) * x (2 * k + 1) + ((γ - c - μ : ℝ) : ℂ) * x (2 * k + 2) +
              (δ : ℂ) * x (2 * k + 3)) := by
          have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
          field_simp [hsC]
        _ = 0 := hmul
    exact neg_eq_zero.mp hneg0
  have hgap1_le_gap2 : blockGapInner ω θ ≤ blockGapOuter ω θ :=
    (blockGapInner_lt_blockGapOuter hω hθ).le
  have hμ_sq_ne : μ ^ 2 ≠ blockGapInner ω θ ^ 2 ∧ μ ^ 2 ≠ blockGapOuter ω θ ^ 2 := by
    simp only [Set.mem_union, Set.mem_Icc, not_or, not_and_or, not_le] at hμ_band
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have habs : |μ| = blockGapInner ω θ := by
        rw [← Real.sqrt_sq_eq_abs, heq, Real.sqrt_sq (blockGapInner_nonneg ω θ)]
      rcases le_or_gt 0 μ with h0 | h0
      · rw [abs_of_nonneg h0] at habs
        rcases hμ_band.2 with h1 | h2 <;> linarith
      · rw [abs_of_neg h0] at habs
        rcases hμ_band.1 with h1 | h2 <;> linarith
    · have habs : |μ| = blockGapOuter ω θ := by
        rw [← Real.sqrt_sq_eq_abs, heq, Real.sqrt_sq (blockGapOuter_nonneg ω θ)]
      rcases le_or_gt 0 μ with h0 | h0
      · rw [abs_of_nonneg h0] at habs
        rcases hμ_band.2 with h1 | h2 <;> linarith
      · rw [abs_of_neg h0] at habs
        rcases hμ_band.1 with h1 | h2 <;> linarith
  let M : ℝ := s ^ 2 + δ ^ 2 + (c - γ) ^ 2 - μ ^ 2
  let r : ℝ := -M / (δ * s)
  have hδs_pos : 0 < δ * s := mul_pos hδ_pos hs_pos
  have hr_gt2 : 2 < |r| := by
    have hdisc : 4 < r ^ 2 := by
      have h1 : r ^ 2 - 4 = (μ ^ 2 - blockGapInner ω θ ^ 2) * (μ ^ 2 - blockGapOuter ω θ ^ 2) /
          (δ * s) ^ 2 := by
        have hr_mul : r * (δ * s) = -M := div_mul_cancel₀ _ hδs_pos.ne'
        rw [eq_div_iff (sq_pos_of_pos hδs_pos).ne']
        have hsq_id : (r ^ 2 - 4) * (δ * s) ^ 2 = M ^ 2 - 4 * (δ * s) ^ 2 := by
          linear_combination (r * (δ * s) - M) * hr_mul
        rw [hsq_id, blockGapInner_sq, blockGapOuter_sq]
        dsimp [M, c, s, γ, δ]; ring
      have hprod_pos : 0 < (μ ^ 2 - blockGapInner ω θ ^ 2) * (μ ^ 2 - blockGapOuter ω θ ^ 2) := by
        rcases lt_or_gt_of_ne hμ_sq_ne.1 with h1' | h1'
        · have h2' : μ ^ 2 < blockGapOuter ω θ ^ 2 :=
            lt_of_lt_of_le h1' (pow_le_pow_left₀ (blockGapInner_nonneg ω θ) hgap1_le_gap2 2)
          nlinarith
        · rcases lt_or_gt_of_ne hμ_sq_ne.2 with h2' | h2'
          · exfalso
            have habs_ge : blockGapInner ω θ ≤ |μ| := by
              rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (blockGapInner_nonneg ω θ)]
              exact Real.sqrt_le_sqrt h1'.le
            have habs_le : |μ| ≤ blockGapOuter ω θ := by
              rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (blockGapOuter_nonneg ω θ)]
              exact Real.sqrt_le_sqrt h2'.le
            simp only [Set.mem_union, Set.mem_Icc, not_or, not_and_or, not_le] at hμ_band
            rcases le_or_gt 0 μ with h0 | h0
            · rw [abs_of_nonneg h0] at habs_ge habs_le
              rcases hμ_band.2 with h1'' | h2'' <;> linarith
            · rw [abs_of_neg h0] at habs_ge habs_le
              rcases hμ_band.1 with h1'' | h2'' <;> linarith
          · nlinarith
      have hdiv_pos := div_pos hprod_pos (sq_pos_of_pos hδs_pos)
      linarith
    by_contra! hle
    have hsq := pow_le_pow_left₀ (abs_nonneg r) hle 2
    rw [sq_abs] at hsq; linarith
  obtain ⟨q₁, q₂, hq₁_lt, hq₂_gt, hq_sum, hq_prod, hq₁_quad⟩ :=
    exists_sub_unit_root_of_sum_gt_two hr_gt2
  have hrec_q : ∀ k : ℕ, x (2 * k + 2) - (q₁ : ℂ) * x (2 * k) =
      (q₁ : ℂ) * (x (2 * k + 4) - (q₁ : ℂ) * x (2 * k + 2)) := by
    intro k
    have hk := h_three_term k
    have hδsC : (δ : ℂ) * (s : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ_pos.ne') (Complex.ofReal_ne_zero.mpr hs_pos.ne')
    have hMC : ((s ^ 2 + δ ^ 2 + (c - γ) ^ 2 - μ ^ 2 : ℝ) : ℂ) =
        -(δ * s : ℂ) * ((q₁ : ℂ) + (q₂ : ℂ)) := by
      have h1 : s ^ 2 + δ ^ 2 + (c - γ) ^ 2 - μ ^ 2 = -(δ * s) * (q₁ + q₂) := by
        have h2 : M = -(δ * s) * r := by dsimp [r]; field_simp [hδs_pos.ne']
        rw [← hq_sum] at h2; exact h2
      exact_mod_cast h1
    have hprodC : (q₁ : ℂ) * (q₂ : ℂ) = 1 := by exact_mod_cast hq_prod
    have h0 : (δ : ℂ) * (s : ℂ) * ((x (2 * k + 2) - (q₁ : ℂ) * x (2 * k)) -
        (q₁ : ℂ) * (x (2 * k + 4) - (q₁ : ℂ) * x (2 * k + 2))) = 0 := by
      calc
        (δ : ℂ) * (s : ℂ) * ((x (2 * k + 2) - (q₁ : ℂ) * x (2 * k)) -
            (q₁ : ℂ) * (x (2 * k + 4) - (q₁ : ℂ) * x (2 * k + 2))) =
          -(q₁ : ℂ) * ((δ * s : ℂ) * x (2 * k) +
            (-(δ * s : ℂ) * ((q₁ : ℂ) + (q₂ : ℂ))) * x (2 * k + 2) +
            (δ * s : ℂ) * x (2 * k + 4)) +
          (δ : ℂ) * (s : ℂ) * (1 - (q₁ : ℂ) * (q₂ : ℂ)) * x (2 * k + 2) := by
            ring
        _ = 0 := by rw [← hMC, hk, hprodC]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hδsC)
  have hstep1 : ∀ k : ℕ, x (2 * k + 2) = (q₁ : ℂ) * x (2 * k) := by
    intro k
    have hpow_step : ∀ m : ℕ, x (2 * k + 2) - (q₁ : ℂ) * x (2 * k) =
        ((q₁ : ℝ) : ℂ) ^ m * (x (2 * (k + m) + 2) - (q₁ : ℂ) * x (2 * (k + m))) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [ih, pow_succ, mul_assoc, hrec_q (k + m),
          show 2 * (k + (m + 1)) + 2 = 2 * (k + m) + 4 by omega,
          show 2 * (k + (m + 1)) = 2 * (k + m) + 2 by omega]
    have hlim_u : Tendsto (fun m : ℕ ↦ ‖x (2 * (k + m) + 2) - (q₁ : ℂ) * x (2 * (k + m))‖)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ x (2 * (k + m) + 2)) atTop (𝓝 0) :=
        (tendsto_coord_zero_of_lp x).comp (tendsto_atTop_atTop_of_monotone
          (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩))
      have h2 : Tendsto (fun m : ℕ ↦ x (2 * (k + m))) atTop (𝓝 0) :=
        (tendsto_coord_zero_of_lp x).comp (tendsto_atTop_atTop_of_monotone
          (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩))
      simpa using (h1.sub (h2.const_mul (q₁ : ℂ))).norm
    apply sub_eq_zero.mp
    by_contra hne
    have hpos : 0 < ‖x (2 * k + 2) - (q₁ : ℂ) * x (2 * k)‖ := norm_pos_iff.mpr hne
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hlim_u
      (‖x (2 * k + 2) - (q₁ : ℂ) * x (2 * k)‖ / 2) (by positivity)
    have hm1 := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm1
    have hnorm_eq := congrArg norm (hpow_step m)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at hnorm_eq
    have hpow_le : |q₁| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg q₁) hq₁_lt.le
    nlinarith [norm_nonneg (x (2 * (k + m) + 2) - (q₁ : ℂ) * x (2 * (k + m)))]
  have heven_q : ∀ k : ℕ, x (2 * k) = ((q₁ : ℝ) : ℂ) ^ k * x 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, hstep1 k, ih, pow_succ']; ring
  have hodd_q : ∀ k : ℕ,
      ((c - γ - μ : ℝ) : ℂ) * x (2 * k + 1) =
        -((δ + s * q₁ : ℝ) : ℂ) * ((q₁ : ℝ) : ℂ) ^ k * x 0 := by
    intro k
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have h1 := h_elim_odd k
    rw [heven_q k, show 2 * k + 2 = 2 * (k + 1) by omega, heven_q (k + 1),
      pow_succ' ((q₁ : ℝ) : ℂ) k] at h1
    apply mul_left_cancel₀ hsC
    calc
      (s : ℂ) * (((c - γ - μ : ℝ) : ℂ) * x (2 * k + 1)) =
          (s : ℂ) * ((c - γ - μ : ℝ) : ℂ) * x (2 * k + 1) := by ring
      _ = -(δ * s : ℂ) * (((q₁ : ℝ) : ℂ) ^ k * x 0) -
          (s ^ 2 : ℂ) * ((q₁ : ℂ) * (((q₁ : ℝ) : ℂ) ^ k * x 0)) := by
        linear_combination h1
      _ = (s : ℂ) * (-((δ + s * q₁ : ℝ) : ℂ) * ((q₁ : ℝ) : ℂ) ^ k * x 0) := by
          push_cast; ring
  have hcd_ne : ((c - γ - μ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hμ_ne.symm)
  have hx0_ne : x 0 ≠ 0 := by
    intro hx0
    apply hx_ne; apply lp.ext; ext n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [heven_q k, hx0, mul_zero]; rfl
    · have h1 := hodd_q k
      rw [hx0, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hcd_ne
  have hdisp0 : ((c - γ - μ : ℝ) : ℂ) * (((1 + γ - μ : ℝ) : ℂ) * x 0 + (δ : ℂ) * x 1) = 0 := by
    rw [hrec0, mul_zero]
  have hx1_eq : ((c - γ - μ : ℝ) : ℂ) * x 1 = -((δ + s * q₁ : ℝ) : ℂ) * x 0 := by
    simpa using hodd_q 0
  have hdisp_alg : (((1 + γ - μ) * (c - γ - μ) - δ * (δ + s * q₁) : ℝ) : ℂ) * x 0 = 0 := by
    calc
      (((1 + γ - μ) * (c - γ - μ) - δ * (δ + s * q₁) : ℝ) : ℂ) * x 0 =
          ((1 + γ - μ : ℝ) : ℂ) * ((c - γ - μ : ℝ) : ℂ) * x 0 +
            (δ : ℂ) * (((c - γ - μ : ℝ) : ℂ) * x 1) := by
        rw [hx1_eq]; push_cast; ring
      _ = ((c - γ - μ : ℝ) : ℂ) * (((1 + γ - μ : ℝ) : ℂ) * x 0 + (δ : ℂ) * x 1) := by ring
      _ = 0 := hdisp0
  have hdisp_real : (1 + γ - μ) * (c - γ - μ) - δ * (δ + s * q₁) = 0 :=
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdisp_alg).resolve_right hx0_ne)
  have hq₁_ne : q₁ ≠ 0 := by
    intro h0; rw [h0] at hq₁_quad; norm_num at hq₁_quad
  have hq₁_inv : δ * s * q₁ + δ * s / q₁ = -M := by
    have h1 : δ * s * (q₁ ^ 2 - r * q₁ + 1) = 0 := by rw [hq₁_quad, mul_zero]
    have h2 : δ * s * r = -M := by dsimp [r]; field_simp [hδs_pos.ne']
    field_simp [hq₁_ne]
    linear_combination h1 + q₁ * h2
  have h_inv_eq : δ * s / q₁ = (1 + c) * (μ + γ - 1) := by
    have hcsθ := Real.cos_sq_add_sin_sq θ
    dsimp [M, c, s, γ, δ] at hq₁_inv ⊢
    linear_combination hq₁_inv + hdisp_real - hcsθ
  have hpoly_prod :
      ((1 + c) * (μ + γ - 1)) * ((1 + γ - μ) * (c - γ - μ) - δ ^ 2) = δ ^ 2 * s ^ 2 := by
    calc
      ((1 + c) * (μ + γ - 1)) * ((1 + γ - μ) * (c - γ - μ) - δ ^ 2) =
          (δ * s / q₁) * (δ * s * q₁) := by
        rw [← h_inv_eq]; congr 1; linarith
      _ = δ ^ 2 * s ^ 2 := by field_simp [hq₁_ne]
  have hpoly_cancel :
      (μ + γ - 1) * ((1 + γ - μ) * (c - γ - μ) - δ ^ 2) - (1 - c) * (1 + γ) * (1 - γ) = 0 := by
    have hcsθ := Real.cos_sq_add_sin_sq θ
    have hcsω := Real.cos_sq_add_sin_sq ω
    have h1c_ne : 1 + c ≠ 0 := h1c_pos.ne'
    apply mul_left_cancel₀ h1c_ne
    have h_rhs : (1 + c) * ((1 - c) * (1 + γ) * (1 - γ)) = δ ^ 2 * s ^ 2 := by
      dsimp [c, s, γ, δ]
      linear_combination -(1 - Real.cos ω ^ 2) * hcsθ - Real.sin θ ^ 2 * hcsω
    linear_combination hpoly_prod - h_rhs
  have hcubic : μ * (μ - 2) * (μ - (c - γ)) = 0 := by
    have hcsω := Real.cos_sq_add_sin_sq ω
    dsimp [c, s, γ, δ] at hpoly_cancel ⊢
    linear_combination hpoly_cancel + (μ + Real.cos ω - 1) * hcsω
  rcases mul_eq_zero.mp hcubic with h02 | h_cg
  · rcases mul_eq_zero.mp h02 with h0 | h2
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h2)
  · exact False.elim (hμ_ne (sub_eq_zero.mp h_cg))

private lemma twoAngleLimitSpectrum_diff_cos_sub_subset {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    twoAngleLimitSpectrum ω θ (constOneShiftedA ω) (constOneShiftedB θ) \
        {Real.cos θ - Real.cos ω} ⊆
      Set.Icc (-blockGapOuter ω θ) (-blockGapInner ω θ) ∪
        Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ) ∪ {0, 2} := by
  rintro μ ⟨hμ_Λ, hμ_ne⟩
  rw [Set.mem_singleton_iff] at hμ_ne
  rw [twoAngleLimitSpectrum_def] at hμ_Λ
  rcases hμ_Λ with hμ_AB | hμ_tilde
  · by_cases hband : μ ∈ Set.Icc (-blockGapOuter ω θ) (-blockGapInner ω θ) ∪
        Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ)
    · exact Or.inl hband
    · exact Or.inr (discrete_eigenvalue_constTwoAngle_mem_zero_two hω hθ hμ_AB hband hμ_ne)
  · rw [mem_spectrum_real_blockToeplitzTildeA_iff hω hθ] at hμ_tilde
    rcases hμ_tilde with hband | ⟨_, heq⟩
    · exact Or.inl hband
    · exact False.elim (hμ_ne heq)

private lemma sqrt_blockGapOuter_sq_formula (ω θ : ℝ) :
    Real.sqrt (blockGapOuter ω θ ^ 2 * (4 - blockGapOuter ω θ ^ 2)) =
      2 * |Real.sin (θ + ω)| := by
  rw [blockGapOuter_eq_two_abs_sin]
  have hcs := Real.cos_sq_add_sin_sq ((θ + ω) / 2)
  have h2angle : Real.sin (θ + ω) =
      2 * Real.sin ((θ + ω) / 2) * Real.cos ((θ + ω) / 2) := by
    simpa [two_mul] using Real.sin_two_mul ((θ + ω) / 2)
  have hquad : (2 * |Real.sin ((θ + ω) / 2)|) ^ 2 * (4 - (2 * |Real.sin ((θ + ω) / 2)|) ^ 2) =
      (2 * Real.sin (θ + ω)) ^ 2 := by
    rw [mul_pow, sq_abs, h2angle]
    linear_combination -16 * Real.sin ((θ + ω) / 2) ^ 2 * hcs
  rw [hquad, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma sqrt_blockGapInner_sq_formula (ω θ : ℝ) :
    Real.sqrt (blockGapInner ω θ ^ 2 * (4 - blockGapInner ω θ ^ 2)) =
      2 * |Real.sin (θ - ω)| := by
  rw [blockGapInner_eq_two_abs_sin]
  have hcs := Real.cos_sq_add_sin_sq ((θ - ω) / 2)
  have h2angle : Real.sin (θ - ω) =
      2 * Real.sin ((θ - ω) / 2) * Real.cos ((θ - ω) / 2) := by
    simpa [two_mul] using Real.sin_two_mul ((θ - ω) / 2)
  have hquad : (2 * |Real.sin ((θ - ω) / 2)|) ^ 2 * (4 - (2 * |Real.sin ((θ - ω) / 2)|) ^ 2) =
      (2 * Real.sin (θ - ω)) ^ 2 := by
    rw [mul_pow, sq_abs, h2angle]
    linear_combination -16 * Real.sin ((θ - ω) / 2) ^ 2 * hcs
  rw [hquad, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma spectralRadius_commutator_constTwoAngle_of_sqrt_two_gt_blockGapOuter {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hgt : Real.sqrt 2 ∈ Set.Ioo (blockGapOuter ω θ) 2) :
    opSpectralRadius (constOneShiftedA ω * constOneShiftedB θ -
        constOneShiftedB θ * constOneShiftedA ω) = 2 * |Real.sin (θ + ω)| := by
  have hA : constOneShiftedA ω = oneShiftedA (fun _ ↦ ω) := constOneShiftedA_def ω
  have hB : constOneShiftedB θ = oneShiftedB (fun _ ↦ θ) := constOneShiftedB_def θ
  have hgap2_sq_lt2 : blockGapOuter ω θ ^ 2 < 2 := by
    calc
      blockGapOuter ω θ ^ 2 < Real.sqrt 2 ^ 2 :=
        pow_lt_pow_left₀ hgt.1 (blockGapOuter_nonneg ω θ) two_ne_zero
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hgap2_mem : blockGapOuter ω θ ∈
      twoAngleLimitSpectrum ω θ (constOneShiftedA ω) (constOneShiftedB θ) := by
    rw [hA, hB, twoAngleLimitSpectrum_def]
    exact Or.inr (by
      rw [mem_spectrum_real_blockToeplitzTildeA_iff hω hθ]
      exact Or.inl (Or.inr ⟨(blockGapInner_lt_blockGapOuter hω hθ).le, le_rfl⟩))
  have hgap2_min : ∀ l ∈ twoAngleLimitSpectrum ω θ (constOneShiftedA ω) (constOneShiftedB θ),
      |blockGapOuter ω θ ^ 2 - 2| ≤ |l ^ 2 - 2| := by
    intro l hl
    by_cases heq : l = Real.cos θ - Real.cos ω
    · subst heq
      have hc_le : (Real.cos θ - Real.cos ω) ^ 2 ≤ blockGapOuter ω θ ^ 2 := by
        rw [blockGapOuter_sq]; linarith [sq_nonneg (Real.sin θ + Real.sin ω)]
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
    · have hl' := twoAngleLimitSpectrum_diff_cos_sub_subset hω hθ ⟨hl, heq⟩
      rcases hl' with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (rfl | rfl)
      · have hl_sq : l ^ 2 ≤ blockGapOuter ω θ ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg (blockGapOuter_nonneg ω θ), abs_of_nonpos (by
            linarith [blockGapInner_nonneg ω θ])]
          linarith)
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      · have hl_sq : l ^ 2 ≤ blockGapOuter ω θ ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg (blockGapOuter_nonneg ω θ), abs_of_nonneg (by
            linarith [blockGapInner_nonneg ω θ])]
          linarith)
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; norm_num; linarith [sq_nonneg (blockGapOuter ω θ)]
      · rw [abs_of_neg (by linarith)]; norm_num; linarith [sq_nonneg (blockGapOuter ω θ)]
  rw [hA, hB] at hgap2_mem hgap2_min
  rw [hA, hB, spectralRadius_commutator_twoAngle_of_sqrt_two_gt_blockGapOuter
    tendsto_const_nhds tendsto_const_nhds hω hθ hgt hgap2_mem hgap2_min,
    sqrt_blockGapOuter_sq_formula]

private lemma spectralRadius_commutator_constTwoAngle_of_sqrt_two_lt_blockGapInner {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hlt : Real.sqrt 2 ∈ Set.Ioo 0 (blockGapInner ω θ)) :
    opSpectralRadius (constOneShiftedA ω * constOneShiftedB θ -
        constOneShiftedB θ * constOneShiftedA ω) = 2 * |Real.sin (θ - ω)| := by
  have hgap1_sq_gt2 : 2 < blockGapInner ω θ ^ 2 := by
    calc
      2 = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ < blockGapInner ω θ ^ 2 := pow_lt_pow_left₀ hlt.2 (Real.sqrt_nonneg 2) two_ne_zero
  have hgap1_AB : blockGapInner ω θ ∈
      spectrum ℝ (constOneShiftedA ω + constOneShiftedB θ) := by
    rw [mem_spectrum_real_iff_complex''']
    apply essentialSpectrum_subset_spectrum
    rw [essentialSpectrum_constTwoAngle_add hω hθ]
    exact ⟨blockGapInner ω θ, Or.inr ⟨le_rfl, (blockGapInner_lt_blockGapOuter hω hθ).le⟩, rfl⟩
  have hgap1_sq_le4 : blockGapInner ω θ ^ 2 ≤ 4 := by
    have h3 : blockGapInner ω θ ≤ 2 :=
      (blockGapInner_lt_blockGapOuter hω hθ).le.trans (blockGapOuter_le_two ω θ)
    nlinarith [blockGapInner_nonneg ω θ]
  have hbdd : ∀ y ∈ (fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) ''
      spectrum ℝ (constOneShiftedA ω + constOneShiftedB θ),
      y ≤ Real.sqrt (blockGapInner ω θ ^ 2 * (4 - blockGapInner ω θ ^ 2)) := by
    rintro _ ⟨l, hl, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    by_cases hl_eq_cos : l = Real.cos θ - Real.cos ω
    · subst hl_eq_cos
      by_cases hsin_eq : Real.sin θ = Real.sin ω
      · have hc_eq : (Real.cos θ - Real.cos ω) ^ 2 = blockGapInner ω θ ^ 2 := by
          rw [blockGapInner_sq, hsin_eq]; ring
        rw [hc_eq]
      · have h1 : θ ≠ ω := fun h ↦ hsin_eq (by subst h; rfl)
        have h2 : θ ≠ Real.pi - ω := fun h ↦ hsin_eq (by subst h; exact Real.sin_pi_sub ω)
        exact False.elim (not_cos_sub_cos_mem_spectrum_real_constTwoAngle hω hθ h1 h2 hl)
    · have hl_diff : l ∈ twoAngleLimitSpectrum ω θ (constOneShiftedA ω) (constOneShiftedB θ) \
          {Real.cos θ - Real.cos ω} := by
        rw [twoAngleLimitSpectrum_def]
        exact ⟨Set.subset_union_left hl, hl_eq_cos⟩
      have hl' := twoAngleLimitSpectrum_diff_cos_sub_subset hω hθ hl_diff
      rcases hl' with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (rfl | rfl)
      · have hl_sq : blockGapInner ω θ ^ 2 ≤ l ^ 2 := by
          rw [← neg_sq l]
          exact pow_le_pow_left₀ (blockGapInner_nonneg ω θ) (by linarith) 2
        have hl_le4 : l ^ 2 ≤ 4 := by
          have h3 := blockGapOuter_le_two ω θ
          have h4 : (-l) ^ 2 ≤ 2 ^ 2 :=
            pow_le_pow_left₀ (by linarith [blockGapInner_nonneg ω θ]) (by linarith) 2
          rw [neg_sq] at h4; linarith
        nlinarith
      · have hl_sq : blockGapInner ω θ ^ 2 ≤ l ^ 2 :=
          pow_le_pow_left₀ (blockGapInner_nonneg ω θ) h1 2
        have hl_le4 : l ^ 2 ≤ 4 := by
          have h3 := blockGapOuter_le_two ω θ
          have h4 : l ^ 2 ≤ 2 ^ 2 :=
            pow_le_pow_left₀ (by linarith [blockGapInner_nonneg ω θ]) (by linarith) 2
          linarith
        nlinarith
      · nlinarith [sq_nonneg (blockGapInner ω θ)]
      · nlinarith [sq_nonneg (blockGapInner ω θ)]
  have hne : ((fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) ''
      spectrum ℝ (constOneShiftedA ω + constOneShiftedB θ)).Nonempty :=
    ⟨_, ⟨blockGapInner ω θ, hgap1_AB, rfl⟩⟩
  have hb : BddAbove ((fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) ''
      spectrum ℝ (constOneShiftedA ω + constOneShiftedB θ)) :=
    ⟨Real.sqrt (blockGapInner ω θ ^ 2 * (4 - blockGapInner ω θ ^ 2)), hbdd⟩
  rw [spectralRadius_commutator_eq_sSup_lp'' (isSelfAdjoint_constOneShiftedA ω)
      (isSelfAdjoint_constOneShiftedB θ) (constOneShiftedA_mul_self ω)
      (constOneShiftedB_mul_self θ),
    le_antisymm (csSup_le hne hbdd) (le_csSup hb ⟨blockGapInner ω θ, hgap1_AB, rfl⟩),
    sqrt_blockGapInner_sq_formula]

private lemma blockGapInner_le_sqrt_two_of_abs_sub_le {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (habs : |(θ - ω) / 2| ≤ Real.pi / 4) :
    blockGapInner ω θ ≤ Real.sqrt 2 := by
  have _ := hω.1
  have _ := hθ.1
  rw [blockGapInner_eq_two_abs_sin]
  have hsin_le : |Real.sin ((θ - ω) / 2)| ≤ Real.sin (Real.pi / 4) := by
    rcases le_or_gt 0 ((θ - ω) / 2) with h0 | h0
    · rw [abs_of_nonneg h0] at habs
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [hθ.2, hω.1]))]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) habs
    · rw [abs_of_neg h0] at habs
      rw [abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h0 (by linarith [hθ.1, hω.2])),
        ← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) habs
  rw [Real.sin_pi_div_four] at hsin_le
  linarith

/-- **Theorem 10 (, part 1)**: let $A = \mathrm{constOneShiftedA}\ \omega$ and
$B = \mathrm{constOneShiftedB}\ \theta$ with $0 < \omega \le \pi/2$ and $\theta \in (0, \pi)$.
Then:
1. For $0 < \theta \le \pi/2 - \omega$: $\varrho([A, B]) = 2\sin(\theta + \omega)$.
2. For $\pi/2 - \omega \le \theta \le \pi/2 + \omega$: $\varrho([A, B]) = 2$.
3. For $\pi/2 + \omega \le \theta < \pi$: $\varrho([A, B]) = 2|\sin(\theta - \omega)|$. -/
theorem spectralRadius_commutator_constTwoAngle_of_le_pi_div_two {ω θ : ℝ}
    (hω : ω ∈ Set.Ioc 0 (Real.pi / 2)) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (θ ∈ Set.Ioc 0 (Real.pi / 2 - ω) →
        opSpectralRadius (constOneShiftedA ω * constOneShiftedB θ -
          constOneShiftedB θ * constOneShiftedA ω) = 2 * Real.sin (θ + ω)) ∧
      (θ ∈ Set.Icc (Real.pi / 2 - ω) (Real.pi / 2 + ω) →
        opSpectralRadius (constOneShiftedA ω * constOneShiftedB θ -
          constOneShiftedB θ * constOneShiftedA ω) = 2) ∧
      (θ ∈ Set.Ico (Real.pi / 2 + ω) Real.pi →
        opSpectralRadius (constOneShiftedA ω * constOneShiftedB θ -
          constOneShiftedB θ * constOneShiftedA ω) = 2 * |Real.sin (θ - ω)|) := by
  have hω_Ioo : ω ∈ Set.Ioo 0 Real.pi := ⟨hω.1, by linarith [hω.2, Real.pi_pos]⟩
  have hA : constOneShiftedA ω = oneShiftedA (fun _ ↦ ω) := constOneShiftedA_def ω
  have hB : constOneShiftedB θ = oneShiftedB (fun _ ↦ θ) := constOneShiftedB_def θ
  refine ⟨?_, ?_, ?_⟩
  · intro hθ1
    have hsum_pos : 0 < θ + ω := by linarith [hθ1.1, hω.1]
    have hsum_le : θ + ω ≤ Real.pi / 2 := by linarith [hθ1.2]
    have hsin_pos : 0 < Real.sin (θ + ω) :=
      Real.sin_pos_of_pos_of_lt_pi hsum_pos (by linarith [Real.pi_pos])
    rcases eq_or_lt_of_le hsum_le with heq | hlt
    · have hmem : Real.sqrt 2 ∈ Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ) := by
        refine ⟨blockGapInner_le_sqrt_two_of_abs_sub_le hω_Ioo hθ
          (abs_le.mpr ⟨by linarith [hθ1.1, hω.1, Real.pi_pos],
            by linarith [hθ1.1, hω.1, Real.pi_pos]⟩), ?_⟩
        rw [blockGapOuter_eq_two_abs_sin, heq,
          show Real.pi / 2 / 2 = Real.pi / 4 by ring,
          abs_of_pos (by rw [Real.sin_pi_div_four]; positivity), Real.sin_pi_div_four]
        linarith
      rw [hA, hB, spectralRadius_commutator_twoAngle_of_sqrt_two_mem_Icc
        tendsto_const_nhds tendsto_const_nhds hω_Ioo hθ hmem, heq, Real.sin_pi_div_two]
      ring
    · have hgt : Real.sqrt 2 ∈ Set.Ioo (blockGapOuter ω θ) 2 := by
        rw [sqrt_two_mem_Ioo_blockGapOuter_two_iff hω_Ioo hθ]
        exact Or.inl ⟨hsum_pos, hlt⟩
      rw [spectralRadius_commutator_constTwoAngle_of_sqrt_two_gt_blockGapOuter hω_Ioo hθ hgt,
        abs_of_pos hsin_pos]
  · intro hθ2
    have hmem : Real.sqrt 2 ∈ Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ) := by
      refine ⟨blockGapInner_le_sqrt_two_of_abs_sub_le hω_Ioo hθ
        (abs_le.mpr ⟨by linarith [hθ2.1, hω.2, Real.pi_pos],
          by linarith [hθ2.2, hω.2, Real.pi_pos]⟩), ?_⟩
      rw [blockGapOuter_eq_two_abs_sin]
      have hpos : 0 < (θ + ω) / 2 := by linarith [hθ.1, hω.1]
      have hlt : (θ + ω) / 2 < Real.pi := by linarith [hθ.2, hω.2]
      rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hpos hlt)]
      have hge : Real.sin (Real.pi / 4) ≤ Real.sin ((θ + ω) / 2) := by
        by_cases hhalf : (θ + ω) / 2 ≤ Real.pi / 2
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhalf
            (by linarith [hθ2.1])
        · rw [← Real.sin_pi_sub ((θ + ω) / 2)]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith) (by linarith [hθ2.2, hω.2])
      rw [Real.sin_pi_div_four] at hge; linarith
    rw [hA, hB, spectralRadius_commutator_twoAngle_of_sqrt_two_mem_Icc
      tendsto_const_nhds tendsto_const_nhds hω_Ioo hθ hmem]
  · intro hθ3
    rcases eq_or_lt_of_le hθ3.1 with heq | hlt
    · have hmem : Real.sqrt 2 ∈ Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ) := by
        refine ⟨?_, ?_⟩
        · rw [blockGapInner_eq_two_abs_sin, ← heq,
            show Real.pi / 2 + ω - ω = Real.pi / 2 by ring,
            show Real.pi / 2 / 2 = Real.pi / 4 by ring,
            abs_of_pos (by rw [Real.sin_pi_div_four]; positivity), Real.sin_pi_div_four]
          linarith
        · exact (blockGapInner_lt_blockGapOuter hω_Ioo hθ).le.trans' (by
            rw [blockGapInner_eq_two_abs_sin, ← heq,
              show Real.pi / 2 + ω - ω = Real.pi / 2 by ring,
              show Real.pi / 2 / 2 = Real.pi / 4 by ring,
              abs_of_pos (by rw [Real.sin_pi_div_four]; positivity), Real.sin_pi_div_four]
            linarith)
      rw [hA, hB, spectralRadius_commutator_twoAngle_of_sqrt_two_mem_Icc
        tendsto_const_nhds tendsto_const_nhds hω_Ioo hθ hmem, ← heq,
        show Real.pi / 2 + ω - ω = Real.pi / 2 by ring, Real.sin_pi_div_two, abs_one, mul_one]
    · have hlt_inner : Real.sqrt 2 ∈ Set.Ioo 0 (blockGapInner ω θ) := by
        rw [sqrt_two_mem_Ioo_zero_blockGapInner_iff hω_Ioo hθ]
        exact Or.inr ⟨by linarith, by linarith [hθ.2, hω.1]⟩
      exact spectralRadius_commutator_constTwoAngle_of_sqrt_two_lt_blockGapInner hω_Ioo hθ hlt_inner

/-- **Theorem 10 (, part 2, repaired)**: let $A = \mathrm{constOneShiftedA}\ \omega$
and $B = \mathrm{constOneShiftedB}\ \theta$ with $\pi/2 \le \omega < \pi$ and $\theta \in (0, \pi)$.
Then:
1. For $0 < \theta \le \omega - \pi/2$: $\varrho([A, B]) = 2|\sin(\theta - \omega)|$.
2. For $\omega - \pi/2 \le \theta \le 3\pi/2 - \omega$: $\varrho([A, B]) = 2$.
3. For $3\pi/2 - \omega \le \theta < \pi$: $\varrho([A, B]) = 2|\sin(\theta + \omega)|$
   ($= -2\sin(\theta + \omega)$, since $\theta + \omega \in [3\pi/2, 2\pi)$). -/
theorem spectralRadius_commutator_constTwoAngle_of_ge_pi_div_two {ω θ : ℝ}
    (hω : ω ∈ Set.Ico (Real.pi / 2) Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (θ ∈ Set.Ioc 0 (ω - Real.pi / 2) →
        opSpectralRadius (constOneShiftedA ω * constOneShiftedB θ -
          constOneShiftedB θ * constOneShiftedA ω) = 2 * |Real.sin (θ - ω)|) ∧
      (θ ∈ Set.Icc (ω - Real.pi / 2) (3 * Real.pi / 2 - ω) →
        opSpectralRadius (constOneShiftedA ω * constOneShiftedB θ -
          constOneShiftedB θ * constOneShiftedA ω) = 2) ∧
      (θ ∈ Set.Ico (3 * Real.pi / 2 - ω) Real.pi →
        opSpectralRadius (constOneShiftedA ω * constOneShiftedB θ -
          constOneShiftedB θ * constOneShiftedA ω) = 2 * |Real.sin (θ + ω)|) := by
  have hω_Ioo : ω ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hω.1, Real.pi_pos], hω.2⟩
  have hA : constOneShiftedA ω = oneShiftedA (fun _ ↦ ω) := constOneShiftedA_def ω
  have hB : constOneShiftedB θ = oneShiftedB (fun _ ↦ θ) := constOneShiftedB_def θ
  refine ⟨?_, ?_, ?_⟩
  · intro hθ1
    rcases eq_or_lt_of_le hθ1.2 with heq | hlt
    · have hmem : Real.sqrt 2 ∈ Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ) := by
        refine ⟨?_, ?_⟩
        · rw [blockGapInner_eq_two_abs_sin, heq,
            show ω - Real.pi / 2 - ω = -(Real.pi / 2) by ring,
            show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.sin_neg, abs_neg,
            abs_of_pos (by rw [Real.sin_pi_div_four]; positivity), Real.sin_pi_div_four]
          linarith
        · exact (blockGapInner_lt_blockGapOuter hω_Ioo hθ).le.trans' (by
            rw [blockGapInner_eq_two_abs_sin, heq,
              show ω - Real.pi / 2 - ω = -(Real.pi / 2) by ring,
              show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.sin_neg, abs_neg,
              abs_of_pos (by rw [Real.sin_pi_div_four]; positivity), Real.sin_pi_div_four]
            linarith)
      rw [hA, hB, spectralRadius_commutator_twoAngle_of_sqrt_two_mem_Icc
        tendsto_const_nhds tendsto_const_nhds hω_Ioo hθ hmem, heq,
        show ω - Real.pi / 2 - ω = -(Real.pi / 2) by ring, Real.sin_neg, abs_neg,
        Real.sin_pi_div_two, abs_one, mul_one]
    · have hlt_inner : Real.sqrt 2 ∈ Set.Ioo 0 (blockGapInner ω θ) := by
        rw [sqrt_two_mem_Ioo_zero_blockGapInner_iff hω_Ioo hθ]
        exact Or.inl ⟨by linarith [hθ.1, hω.2, Real.pi_pos], by linarith⟩
      exact spectralRadius_commutator_constTwoAngle_of_sqrt_two_lt_blockGapInner hω_Ioo hθ hlt_inner
  · intro hθ2
    have hmem : Real.sqrt 2 ∈ Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ) := by
      refine ⟨blockGapInner_le_sqrt_two_of_abs_sub_le hω_Ioo hθ
        (abs_le.mpr ⟨by linarith [hθ2.1], by linarith [hθ2.2, hω.1]⟩), ?_⟩
      rw [blockGapOuter_eq_two_abs_sin]
      have hpos : 0 < (θ + ω) / 2 := by linarith [hθ.1, hω.1, Real.pi_pos]
      have hlt : (θ + ω) / 2 < Real.pi := by linarith [hθ.2, hω.2]
      rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hpos hlt)]
      have hge : Real.sin (Real.pi / 4) ≤ Real.sin ((θ + ω) / 2) := by
        by_cases hhalf : (θ + ω) / 2 ≤ Real.pi / 2
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhalf
            (by linarith [hθ2.1, hω.1])
        · rw [← Real.sin_pi_sub ((θ + ω) / 2)]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith) (by linarith [hθ2.2])
      rw [Real.sin_pi_div_four] at hge; linarith
    rw [hA, hB, spectralRadius_commutator_twoAngle_of_sqrt_two_mem_Icc
      tendsto_const_nhds tendsto_const_nhds hω_Ioo hθ hmem]
  · intro hθ3
    have hsum_gt : 3 * Real.pi / 2 ≤ θ + ω := by linarith [hθ3.1]
    have hsum_lt : θ + ω < 2 * Real.pi := by linarith [hθ3.2, hω.2]
    rcases eq_or_lt_of_le hsum_gt with heq | hgt_sum
    · have hmem : Real.sqrt 2 ∈ Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ) := by
        refine ⟨blockGapInner_le_sqrt_two_of_abs_sub_le hω_Ioo hθ
          (abs_le.mpr ⟨by linarith [hω.2], by linarith [hω.1]⟩), ?_⟩
        rw [blockGapOuter_eq_two_abs_sin, ← heq,
          show 3 * Real.pi / 2 / 2 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
          abs_of_pos (by rw [Real.sin_pi_div_four]; positivity), Real.sin_pi_div_four]
        linarith
      rw [hA, hB, spectralRadius_commutator_twoAngle_of_sqrt_two_mem_Icc
        tendsto_const_nhds tendsto_const_nhds hω_Ioo hθ hmem, ← heq,
        show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two, abs_neg, abs_one, mul_one]
    · have hgt : Real.sqrt 2 ∈ Set.Ioo (blockGapOuter ω θ) 2 := by
        rw [sqrt_two_mem_Ioo_blockGapOuter_two_iff hω_Ioo hθ]
        exact Or.inr ⟨hgt_sum, hsum_lt⟩
      exact spectralRadius_commutator_constTwoAngle_of_sqrt_two_gt_blockGapOuter hω_Ioo hθ hgt

/-- Counterexample to the literal unsigned formula $2\sin(\theta + \omega)$ in Theorem 10
(, line 933 of `arXiv:2601.09392v3`): for $\omega = \theta = 3\pi/4$,
$3\pi/2 - \omega \le \theta < \pi$, yet $\varrho([A, B]) = 2 \ne -2 = 2\sin(3\pi/4 + 3\pi/4)$. -/
theorem not_spectralRadius_commutator_constTwoAngle_eq_two_sin_of_ge_pi_div_two :
    let ω := 3 * Real.pi / 4
    let θ := 3 * Real.pi / 4
    ω ∈ Set.Ico (Real.pi / 2) Real.pi ∧
      θ ∈ Set.Ioo 0 Real.pi ∧
      θ ∈ Set.Ico (3 * Real.pi / 2 - ω) Real.pi ∧
      opSpectralRadius (constOneShiftedA ω * constOneShiftedB θ -
        constOneShiftedB θ * constOneShiftedA ω) ≠ 2 * Real.sin (θ + ω) := by
  intro ω θ
  have hω : 3 * Real.pi / 4 ∈ Set.Ico (Real.pi / 2) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hθ : 3 * Real.pi / 4 ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hθ3 : 3 * Real.pi / 4 ∈ Set.Ico (3 * Real.pi / 2 - 3 * Real.pi / 4) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hval := (spectralRadius_commutator_constTwoAngle_of_ge_pi_div_two hω hθ).2.2 hθ3
  have hsin : Real.sin (3 * Real.pi / 4 + 3 * Real.pi / 4) = -1 := by
    rw [show 3 * Real.pi / 4 + 3 * Real.pi / 4 = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  refine ⟨hω, hθ, hθ3, ?_⟩
  rw [hval, hsin, abs_neg, abs_one]
  norm_num

end TheoremTen

end Papers.arxiv_2601_09392

end
