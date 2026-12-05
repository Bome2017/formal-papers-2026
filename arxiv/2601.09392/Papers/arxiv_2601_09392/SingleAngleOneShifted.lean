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
public import Papers.arxiv_2601_09392.BlockToeplitzSymbol
public import Papers.arxiv_2601_09392.FiniteSectionConvergence
public import Papers.arxiv_2601_09392.OneShiftedOperators

import PaperLib.Analysis.Fredholm.EssentialSpectrum
import PaperLib.Analysis.Fredholm.DirectSumSpectrum

/-!
# Section 3: Spectrum and Commutator Spectral Radius of Single-Angle One-Shifted Pairs

This module formalizes the spectral analysis of constant-angle, convergent-angle, and
first-block perturbed one-shifted involution pairs from Section 3 of Böttcher--Spitkovsky
(`arXiv:2601.09392v3`):

* **Theorem 2**: for $\theta \in [0, \pi/2]$,
  $$\sigma_{\mathbb{R}}(A(\theta) + B(\theta)) = [-2\sin\theta, 2\sin\theta] \cup \{2\},$$
  and for $\theta \in [\pi/2, \pi]$,
  $$\sigma_{\mathbb{R}}(A(\theta) + B(\theta)) = [-2\sin\theta, 2\sin\theta].$$
* **Theorem 3**: exact piecewise formula for $\varrho([A(\theta), B(\theta)])$
  on $(0, \pi)$: $2\sin(2\theta)$ on $(0, \pi/4]$, $2$ on $[\pi/4, 3\pi/4]$, and
  $2|\sin(2\theta)|$ on $[3\pi/4, \pi)$.
* **Theorem 4**: for convergent angle sequences $\omega_j \to \theta_0$ and
  $\theta_j \to \theta_0$, the finite-section spectra $\sigma_{\mathbb{R}}(P_n (A + B) P_n)$
  converge in the Hausdorff metric to $\sigma_{\mathbb{R}}(A + B)$.
* **Section 3 Examples**: exact discrete outlier criterion for
  first-block perturbed one-shifted pairs $A = \mathrm{diag}(r(\omega), r(\theta), \dots)$,
  $B = \mathrm{diag}(1, r(\theta), \dots)$, the rational outlier witness $\omega = \pi/2$,
  $\theta = \arccos(-4/5)$ yielding $\sigma_{\mathbb{R}}(A + B) = [-6/5, 6/5] \cup \{-3/2, 3/2\}$
  and $\varrho([A, B]) = 3\sqrt{7}/4$, and the $\omega = \pi/2$ regimes.

## Main declarations

* `Papers.arxiv_2601_09392.mem_spectrum_real_firstPerturbedOneShifted_iff`: discrete outlier
  eigenvalue characterization.
* `Papers.arxiv_2601_09392.spectrum_real_constOneShifted_of_le_pi_div_two`,
  `Papers.arxiv_2601_09392.spectrum_constOneShifted_of_le_pi_div_two`,
  `Papers.arxiv_2601_09392.spectrum_real_constOneShifted_of_ge_pi_div_two`,
  `Papers.arxiv_2601_09392.spectrum_constOneShifted_of_ge_pi_div_two`: Theorem 2.
* `Papers.arxiv_2601_09392.spectralRadius_commutator_constOneShifted_of_le_pi_div_four`,
  `Papers.arxiv_2601_09392.spectralRadius_commutator_constOneShifted_of_ge_three_pi_div_four`,
  and the middle-regime constant-angle commutator radius formula (Theorem 3, ).
* `Papers.arxiv_2601_09392.tendsto_hausdorffDist_truncSection_convergentOneShifted`:
  Theorem 4.
* `Papers.arxiv_2601_09392.spectrum_real_firstPerturbedOneShifted_arccos_neg_four_fifths`
  and its commutator spectral radius and $\omega = \pi/2$ outlier regime
  (Section 3 outlier examples).

## Source correspondence

* `Fujii-Tsurumaru-v3-aXv.tex` (, lines 356--640):
  - Theorem 2 (, lines 356--461):
    `spectrum_real_constOneShifted_of_le_pi_div_two`, `spectrum_constOneShifted_of_le_pi_div_two`,
    `spectrum_real_constOneShifted_of_ge_pi_div_two`, `spectrum_constOneShifted_of_ge_pi_div_two`.
  - Theorem 3 (, lines 472--495):
    `spectralRadius_commutator_constOneShifted_of_le_pi_div_four`,
    `spectralRadius_commutator_constOneShifted_of_mem_pi_div_four_three_pi_div_four`,
    `spectralRadius_commutator_constOneShifted_of_ge_three_pi_div_four`.
  - Theorem 4 (, lines 510--513):
    `tendsto_hausdorffDist_truncSection_convergentOneShifted`.
  - Examples (, , lines 526--639):
    `mem_spectrum_real_firstPerturbedOneShifted_iff`,
    `spectrum_real_firstPerturbedOneShifted_arccos_neg_four_fifths`,
    `spectralRadius_commutator_firstPerturbedOneShifted_arccos_neg_four_fifths`,
    `spectralRadius_commutator_firstPerturbedOneShifted_pi_div_two_outlier_regime`.

## Formalization Notes

None in the results formalized in this file.
-/

public section

open Filter Set ContinuousLinearMap
open scoped Topology ENNReal InnerProductSpace lp

namespace Papers.arxiv_2601_09392

section Helpers

private lemma mem_spectrum_real_iff_complex' (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (μ : ℝ) :
    μ ∈ spectrum ℝ T ↔ (μ : ℂ) ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  have hsmul : (μ : ℝ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) = (μ : ℂ) • 1 := by
    ext x i; rfl
  rw [hsmul]

private lemma spectralRadius_commutator_eq_sSup_lp {A B : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hA2 : A * A = 1) (hB2 : B * B = 1) :
    opSpectralRadius (A * B - B * A) =
      sSup ((fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) '' spectrum ℝ (A + B)) := by
  refine (spectralRadius_commutator_eq_sSup hA hB hA2 hB2).trans (congrArg sSup ?_)
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l, ?_, rfl⟩
    rw [mem_spectrum_real_iff_complex', spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hl
    convert hl using 2
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l, ?_, rfl⟩
    rw [mem_spectrum_real_iff_complex', spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hl
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    convert hl using 2

private lemma spectrum_complex_eq_image_real' {T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)}
    (hT : IsSelfAdjoint T) :
    spectrum ℂ T = Complex.ofReal '' spectrum ℝ T := by
  ext z
  simp only [Set.mem_image, mem_spectrum_real_iff_complex']
  refine ⟨fun hz ↦ ⟨z.re, ?_, (hT.mem_spectrum_eq_re hz).symm⟩, ?_⟩
  · rw [← hT.mem_spectrum_eq_re hz]; exact hz
  · rintro ⟨x, hx, rfl⟩; exact hx

private lemma memℓp_two_iff_summable_norm_sq' {f : ℕ → ℂ} :
    Memℓp f 2 ↔ Summable fun i : ℕ ↦ ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]; norm_cast

private lemma isSelfAdjoint_add_clm' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {S T : E →L[ℂ] E} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (S + T) := by rw [isSelfAdjoint_iff, star_add, hS.star_eq, hT.star_eq]

private lemma truncProjection_mul_self' (n : ℕ) :
    truncProjection n * truncProjection n = truncProjection n :=
  truncProjection_mul_self n

end Helpers

/-! ### First-block perturbed one-shifted pairs and outlier equation -/

section FirstPerturbedSpectrum

/-- At coordinate `0`, `(firstPerturbedOneShiftedA ω θ + constOneShiftedB θ) x` evaluates to
$(1 + \cos\omega) x_0 + \sin\omega x_1$. -/
theorem firstPerturbedOneShifted_add_apply_zero (ω θ : ℝ) (x : ℓ²(ℕ, ℂ)) :
    ((firstPerturbedOneShiftedA ω θ + constOneShiftedB θ) x) 0 =
      ((1 + Real.cos ω : ℝ) : ℂ) * x 0 + (Real.sin ω : ℂ) * x 1 := by
  simp only [add_apply, lp.coeFn_add, Pi.add_apply, firstPerturbedOneShiftedA_apply_zero,
    constOneShiftedB_apply_zero, Complex.ofReal_add, Complex.ofReal_one]
  ring

/-- At coordinate `1`, `(firstPerturbedOneShiftedA ω θ + constOneShiftedB θ) x` evaluates to
$\sin\omega x_0 + (\cos\theta - \cos\omega) x_1 + \sin\theta x_2$. -/
theorem firstPerturbedOneShifted_add_apply_one (ω θ : ℝ) (x : ℓ²(ℕ, ℂ)) :
    ((firstPerturbedOneShiftedA ω θ + constOneShiftedB θ) x) 1 =
      (Real.sin ω : ℂ) * x 0 + ((Real.cos θ - Real.cos ω : ℝ) : ℂ) * x 1 +
        (Real.sin θ : ℂ) * x 2 := by
  have hB1 : (constOneShiftedB θ x) 1 = (Real.cos θ : ℂ) * x 1 + (Real.sin θ : ℂ) * x 2 := by
    simpa using constOneShiftedB_apply_odd θ x 0
  simp only [add_apply, lp.coeFn_add, Pi.add_apply, firstPerturbedOneShiftedA_apply_one, hB1,
    Complex.ofReal_sub]
  ring

/-- For every `m : ℕ`, at coordinate `m + 2` the diagonal terms cancel and
`(firstPerturbedOneShiftedA ω θ + constOneShiftedB θ) x` evaluates to
$\sin\theta x_{m+1} + \sin\theta x_{m+3}$. -/
theorem firstPerturbedOneShifted_add_apply_add_two (ω θ : ℝ) (x : ℓ²(ℕ, ℂ)) (m : ℕ) :
    ((firstPerturbedOneShiftedA ω θ + constOneShiftedB θ) x) (m + 2) =
      (Real.sin θ : ℂ) * x (m + 1) + (Real.sin θ : ℂ) * x (m + 3) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · have hA : (firstPerturbedOneShiftedA ω θ x) (2 * k + 2) =
        (Real.cos θ : ℂ) * x (2 * k + 2) + (Real.sin θ : ℂ) * x (2 * k + 3) := by
      have h1 := firstPerturbedOneShiftedA_apply_even_succ ω θ x k
      rwa [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega] at h1
    rw [add_apply, lp.coeFn_add, Pi.add_apply, hA, constOneShiftedB_apply_even_succ]; ring
  · have hA : (firstPerturbedOneShiftedA ω θ x) (2 * k + 1 + 2) =
        (Real.sin θ : ℂ) * x (2 * k + 2) - (Real.cos θ : ℂ) * x (2 * k + 3) := by
      have h1 := firstPerturbedOneShiftedA_apply_odd_succ ω θ x k
      rwa [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
        at h1
    have hB : (constOneShiftedB θ x) (2 * k + 1 + 2) =
        (Real.cos θ : ℂ) * x (2 * k + 3) + (Real.sin θ : ℂ) * x (2 * k + 1 + 3) := by
      have h2 := constOneShiftedB_apply_odd θ x (k + 1)
      rwa [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega,
        show 2 * (k + 1) + 2 = 2 * k + 1 + 3 by omega] at h2
    rw [add_apply, lp.coeFn_add, Pi.add_apply, hA, hB]
    rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega]; ring

/-- The difference between `firstPerturbedOneShiftedA ω θ + constOneShiftedB θ` and
`tridiagCosToeplitz (Real.sin θ)` is supported on `{0, 1}`, hence is compact. -/
theorem isCompactOperator_firstPerturbedOneShifted_sub_tridiag (ω θ : ℝ) :
    IsCompactOperator
      (firstPerturbedOneShiftedA ω θ + constOneShiftedB θ - tridiagCosToeplitz (Real.sin θ)) := by
  set K := firstPerturbedOneShiftedA ω θ + constOneShiftedB θ - tridiagCosToeplitz (Real.sin θ)
  have hK : K = truncProjection 2 ∘L K := by
    ext x i; rw [comp_apply, truncProjection_apply]
    split_ifs with hi
    · rfl
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      dsimp only [K]
      rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, firstPerturbedOneShifted_add_apply_add_two,
        tridiagCosToeplitz_apply_succ, sub_self]
  rw [hK]; exact (isCompactOperator_truncProjection 2).comp_clm K

/-- The Fredholm essential spectrum of `firstPerturbedOneShiftedA ω θ + constOneShiftedB θ`
over `ℂ` is $[-2|\sin\theta|, 2|\sin\theta|]$. -/
theorem essentialSpectrum_firstPerturbedOneShifted (ω θ : ℝ) :
    essentialSpectrum ℂ (firstPerturbedOneShiftedA ω θ + constOneShiftedB θ) =
      Complex.ofReal '' Set.Icc (-2 * |Real.sin θ|) (2 * |Real.sin θ|) := by
  let K := firstPerturbedOneShiftedA ω θ + constOneShiftedB θ - tridiagCosToeplitz (Real.sin θ)
  have hdecomp : firstPerturbedOneShiftedA ω θ + constOneShiftedB θ =
      tridiagCosToeplitz (Real.sin θ) + K := by dsimp [K]; abel
  rw [hdecomp, essentialSpectrum_add_of_isCompactOperator _
    (isCompactOperator_firstPerturbedOneShifted_sub_tridiag ω θ),
    essentialSpectrum_tridiagCosToeplitz]

/-- For `θ ∈ Set.Ioo 0 Real.pi` and any `ω : ℝ`, `Set.Icc (-2 * Real.sin θ) (2 * Real.sin θ)` is
contained in `spectrum ℝ (firstPerturbedOneShiftedA ω θ + constOneShiftedB θ)`. -/
theorem Icc_subset_spectrum_real_firstPerturbedOneShifted (ω : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Set.Icc (-2 * Real.sin θ) (2 * Real.sin θ) ⊆
      spectrum ℝ (firstPerturbedOneShiftedA ω θ + constOneShiftedB θ) := by
  intro μ hμ; rw [mem_spectrum_real_iff_complex']; apply essentialSpectrum_subset_spectrum
  rw [essentialSpectrum_firstPerturbedOneShifted,
    abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]
  exact ⟨μ, hμ, rfl⟩

/-- For all `ω θ : ℝ`, the real spectrum of `firstPerturbedOneShiftedA ω θ + constOneShiftedB θ`
lies in `Set.Icc (-2) 2`. -/
theorem spectrum_real_firstPerturbedOneShifted_subset_Icc (ω θ : ℝ) :
    spectrum ℝ (firstPerturbedOneShiftedA ω θ + constOneShiftedB θ) ⊆ Set.Icc (-2) 2 := by
  intro μ hμ
  have hle := spectrum.norm_le_norm_mul_of_mem ((mem_spectrum_real_iff_complex' _ μ).mp hμ)
  have h1 : ‖(1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))‖ ≤ 1 := norm_id_le
  have hnorm : ‖firstPerturbedOneShiftedA ω θ + constOneShiftedB θ‖ ≤ 2 :=
    (norm_add_le _ _).trans_eq
      (by rw [norm_firstPerturbedOneShiftedA, norm_constOneShiftedB]; norm_num)
  rw [Complex.norm_real, Real.norm_eq_abs] at hle
  exact abs_le.mp (by nlinarith [norm_nonneg (firstPerturbedOneShiftedA ω θ + constOneShiftedB θ)])

private lemma exists_sub_unit_root_of_abs_gt_two {r : ℝ} (hr : 2 < |r|) :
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
    dsimp [q₂]; split_ifs with hr0
    · have : 2 < r := by rwa [abs_of_nonneg hr0] at hr
      rw [abs_of_pos (by linarith)]; linarith
    · have : r < -2 := by rw [not_le] at hr0; rw [abs_of_neg hr0] at hr; linarith
      rw [abs_of_neg (by linarith)]; linarith
  have hq₁_lt : |q₁| < 1 := by
    have hmul : |q₁| * |q₂| = 1 := by rw [← abs_mul, hprod, abs_one]
    nlinarith [abs_nonneg q₁]
  exact ⟨q₁, q₂, hq₁_lt, hq₂_gt, hsum, hprod, by linear_combination q₁ * hsum - hprod⟩

private lemma geometric_of_three_term_recurrence_l2 {r q₁ q₂ : ℝ}
    (hq₂ : 1 < |q₂|) (hsum : q₁ + q₂ = r) (hprod : q₁ * q₂ = 1)
    {y : ℕ → ℂ} (hy : Summable fun m : ℕ ↦ ‖y m‖ ^ 2)
    (hrec : ∀ m : ℕ, y m - (r : ℂ) * y (m + 1) + y (m + 2) = 0) :
    ∀ m : ℕ, y m = (q₁ : ℂ) ^ m * y 0 := by
  let d : ℕ → ℂ := fun m ↦ y (m + 1) - (q₁ : ℂ) * y m
  have hd_step (m : ℕ) : d (m + 1) = (q₂ : ℂ) * d m := by
    dsimp [d]
    have hsumC : (q₁ : ℂ) + (q₂ : ℂ) = (r : ℂ) := mod_cast hsum
    have hprodC : (q₁ : ℂ) * (q₂ : ℂ) = 1 := mod_cast hprod
    linear_combination hrec m - y (m + 1) * hsumC + y m * hprodC
  have hd_pow (m : ℕ) : d m = (q₂ : ℂ) ^ m * d 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [hd_step m, ih, pow_succ', mul_assoc]
  have hy_lim : Tendsto (fun m : ℕ ↦ ‖y m‖) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hy.tendsto_atTop_zero
    rw [Real.sqrt_zero] at h1
    exact h1.congr fun m ↦ Real.sqrt_sq (norm_nonneg (y m))
  have hd0 : d 0 = 0 := by
    by_contra hne
    have hd0_pos : 0 < ‖d 0‖ := norm_pos_iff.mpr hne
    have hd_lim : Tendsto (fun m : ℕ ↦ ‖d m‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (norm_sub_le _ _).trans_eq
        (by simp [Complex.norm_real]))
        (((hy_lim.comp (tendsto_add_atTop_nat 1)).add
          (hy_lim.const_mul |q₁|)).trans_eq (by simp))
    have hd_ge (m : ℕ) : ‖d 0‖ ≤ ‖d m‖ := by
      rw [hd_pow m, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [one_le_pow₀ hq₂.le (n := m)]
    linarith [ge_of_tendsto' hd_lim hd_ge]
  have hd_zero (m : ℕ) : y (m + 1) = (q₁ : ℂ) * y m := by
    have hm := hd_pow m; rw [hd0, mul_zero] at hm; exact sub_eq_zero.mp hm
  intro m; induction m with
  | zero => simp
  | succ m ih => rw [hd_zero m, ih, pow_succ', mul_assoc]

/-- **Discrete outlier eigenvalue criterion**:
for `ω, θ ∈ Set.Ioo 0 Real.pi` and `μ : ℝ` outside `Set.Icc (-2 * Real.sin θ) (2 * Real.sin θ)`,
`μ` lies in `spectrum ℝ (firstPerturbedOneShiftedA ω θ + constOneShiftedB θ)` if and only if
there exists `q : ℝ` with `|q| < 1`, $q^2 - (\mu / \sin\theta) q + 1 = 0$, and
$\mu^2 - (\cos\theta + \sin\theta \cdot q + 1) \mu + (1 + \cos\omega)(\cos\theta + \sin\theta
\cdot q - 1) = 0$. -/
theorem mem_spectrum_real_firstPerturbedOneShifted_iff {ω θ μ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hμ : μ ∉ Set.Icc (-2 * Real.sin θ) (2 * Real.sin θ)) :
    μ ∈ spectrum ℝ (firstPerturbedOneShiftedA ω θ + constOneShiftedB θ) ↔
      ∃ q : ℝ, |q| < 1 ∧
        q ^ 2 - (μ / Real.sin θ) * q + 1 = 0 ∧
        μ ^ 2 - (Real.cos θ + Real.sin θ * q + 1) * μ +
          (1 + Real.cos ω) * (Real.cos θ + Real.sin θ * q - 1) = 0 := by
  let T := firstPerturbedOneShiftedA ω θ + constOneShiftedB θ
  have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hδ_pos : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω.1 hω.2
  have hsa : IsSelfAdjoint T :=
    isSelfAdjoint_add_clm' (isSelfAdjoint_firstPerturbedOneShiftedA ω θ)
      (isSelfAdjoint_constOneShiftedB θ)
  have hr_abs : 2 < |μ / Real.sin θ| := by
    rw [abs_div, abs_of_pos hs_pos, lt_div_iff₀ hs_pos, lt_abs]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hμ
    rcases hμ with h1 | h2
    · right; linarith
    · left; exact h2
  have hμ_not_ess : (μ : ℂ) ∉ essentialSpectrum ℂ T := by
    rw [essentialSpectrum_firstPerturbedOneShifted, abs_of_pos hs_pos,
      Complex.ofReal_injective.mem_set_image]
    exact hμ
  rw [mem_spectrum_real_iff_complex']
  constructor
  · intro hμc
    obtain ⟨⟨x, hx_ker⟩, ⟨y, hy_ker⟩, hxy⟩ :=
      nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum hsa ⟨hμc, hμ_not_ess⟩
    obtain ⟨v, hv_ne, hv_eq⟩ : ∃ v : ℓ²(ℕ, ℂ), v ≠ 0 ∧ T v = (μ : ℂ) • v := by
      by_cases hx0 : x = 0
      · exact ⟨y, fun hy0 ↦ hxy (Subtype.ext (hx0.trans hy0.symm)),
          sub_eq_zero.mp (LinearMap.mem_ker.mp hy_ker)⟩
      · exact ⟨x, hx0, sub_eq_zero.mp (LinearMap.mem_ker.mp hx_ker)⟩
    obtain ⟨q₁, q₂, hq₁_lt, hq₂_gt, hsum, hprod, hq₁_eq⟩ :=
      exists_sub_unit_root_of_abs_gt_two hr_abs
    have hrec (m : ℕ) :
        v (m + 1) - ((μ / Real.sin θ : ℝ) : ℂ) * v (m + 2) + v (m + 3) = 0 := by
      have hm := congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w (m + 2)) hv_eq
      rw [firstPerturbedOneShifted_add_apply_add_two, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul] at hm
      have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      apply mul_left_cancel₀ hsC
      rw [mul_zero, mul_add, mul_sub, ← mul_assoc, Complex.ofReal_div, mul_div_cancel₀ _ hsC]
      linear_combination hm
    have hv_l2 : Summable fun m : ℕ ↦ ‖v (m + 1)‖ ^ 2 :=
      (summable_nat_add_iff 1).mpr (memℓp_two_iff_summable_norm_sq'.mp (lp.memℓp v))
    have hgeom := geometric_of_three_term_recurrence_l2 hq₂_gt hsum hprod hv_l2
      (fun m ↦ by simpa [Nat.add_assoc] using hrec m)
    have hv0 := congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w 0) hv_eq
    rw [firstPerturbedOneShifted_add_apply_zero, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hv0
    have hv1 := congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w 1) hv_eq
    rw [firstPerturbedOneShifted_add_apply_one, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hv1
    have hv2_eq : v 2 = (q₁ : ℂ) * v 1 := by simpa using hgeom 1
    have hv1_ne : v 1 ≠ 0 := fun hv10 ↦ by
      have h1 : (Real.sin ω : ℂ) * v 0 = 0 := by rw [hv2_eq, hv10] at hv1; linear_combination hv1
      have hv00 := (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hδ_pos.ne')
      refine hv_ne (lp.ext <| funext fun n ↦ ?_)
      cases n with
      | zero => exact hv00
      | succ m => simpa [hv10] using hgeom m
    have hdetC :
        (((1 + Real.cos ω - μ) * (Real.cos θ - Real.cos ω - μ + Real.sin θ * q₁) -
            Real.sin ω ^ 2 : ℝ) : ℂ) * v 1 = 0 := by
      rw [hv2_eq] at hv1
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_one] at hv0 hv1 ⊢
      linear_combination (1 + (Real.cos ω : ℂ) - (μ : ℂ)) * hv1 - (Real.sin ω : ℂ) * hv0
    have hdet :
        (1 + Real.cos ω - μ) * (Real.cos θ - Real.cos ω - μ + Real.sin θ * q₁) -
          Real.sin ω ^ 2 = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdetC).resolve_right hv1_ne)
    exact ⟨q₁, hq₁_lt, hq₁_eq, by linear_combination hdet + Real.cos_sq_add_sin_sq ω⟩
  · rintro ⟨q, hq_lt, hq_quad, hμ_quad⟩
    have hdet :
        (1 + Real.cos ω - μ) * (Real.cos θ - Real.cos ω - μ + Real.sin θ * q) -
          Real.sin ω ^ 2 = 0 := by linear_combination hμ_quad - Real.cos_sq_add_sin_sq ω
    let f : ℕ → ℂ := fun n ↦
      match n with
      | 0 => ((-Real.sin ω : ℝ) : ℂ)
      | m + 1 => (((1 + Real.cos ω - μ) * q ^ m : ℝ) : ℂ)
    have hf_sum : Summable fun n : ℕ ↦ ‖f n‖ ^ 2 := by
      rw [← summable_nat_add_iff 1]
      refine ((summable_geometric_of_lt_one (sq_nonneg q)
        (by nlinarith [abs_lt.mp hq_lt])).mul_left ((1 + Real.cos ω - μ) ^ 2)).congr fun m ↦ ?_
      simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    let v : ℓ²(ℕ, ℂ) := ⟨f, memℓp_two_iff_summable_norm_sq'.mpr hf_sum⟩
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      have h0 : (-Real.sin ω : ℝ) = 0 :=
        Complex.ofReal_eq_zero.mp (congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w 0) hv0)
      linarith
    have hsq_eq : Real.sin θ * q ^ 2 - μ * q + Real.sin θ = 0 := by
      have h1 : Real.sin θ * (q ^ 2 - μ / Real.sin θ * q + 1) = 0 := by rw [hq_quad, mul_zero]
      field_simp [hs_pos.ne'] at h1; linarith
    have hv_eig : ((μ : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) - T) v = 0 := by
      apply lp.ext; ext n
      rw [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_zero,
        Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_eq_zero]
      cases n with
      | zero =>
        rw [firstPerturbedOneShifted_add_apply_zero]
        change (μ : ℂ) * ((-Real.sin ω : ℝ) : ℂ) =
          ((1 + Real.cos ω : ℝ) : ℂ) * ((-Real.sin ω : ℝ) : ℂ) +
            (Real.sin ω : ℂ) * (((1 + Real.cos ω - μ) * q ^ 0 : ℝ) : ℂ)
        simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
          Complex.ofReal_one, pow_zero]
        ring
      | succ k =>
        cases k with
        | zero =>
          rw [firstPerturbedOneShifted_add_apply_one]
          change (μ : ℂ) * (((1 + Real.cos ω - μ) * q ^ 0 : ℝ) : ℂ) =
            (Real.sin ω : ℂ) * ((-Real.sin ω : ℝ) : ℂ) +
              ((Real.cos θ - Real.cos ω : ℝ) : ℂ) * (((1 + Real.cos ω - μ) * q ^ 0 : ℝ) : ℂ) +
              (Real.sin θ : ℂ) * (((1 + Real.cos ω - μ) * q ^ 1 : ℝ) : ℂ)
          exact_mod_cast (by linear_combination -hdet :
            μ * ((1 + Real.cos ω - μ) * q ^ 0) =
              Real.sin ω * (-Real.sin ω) +
                (Real.cos θ - Real.cos ω) * ((1 + Real.cos ω - μ) * q ^ 0) +
                Real.sin θ * ((1 + Real.cos ω - μ) * q ^ 1))
        | succ m =>
          rw [firstPerturbedOneShifted_add_apply_add_two]
          change (μ : ℂ) * (((1 + Real.cos ω - μ) * q ^ (m + 1) : ℝ) : ℂ) =
            (Real.sin θ : ℂ) * (((1 + Real.cos ω - μ) * q ^ m : ℝ) : ℂ) +
              (Real.sin θ : ℂ) * (((1 + Real.cos ω - μ) * q ^ (m + 2) : ℝ) : ℂ)
          exact_mod_cast (by linear_combination -(1 + Real.cos ω - μ) * q ^ m * hsq_eq :
            μ * ((1 + Real.cos ω - μ) * q ^ (m + 1)) =
              Real.sin θ * ((1 + Real.cos ω - μ) * q ^ m) +
                Real.sin θ * ((1 + Real.cos ω - μ) * q ^ (m + 2)))
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    exact fun hunit ↦ hv_ne ((isUnit_iff_bijective.mp hunit).1 (hv_eig.trans (map_zero _).symm))

end FirstPerturbedSpectrum

/-! ### Theorem 2: Spectrum of constant-angle one-shifted pairs -/

section ConstantAngleSpectrum

/-- At coordinate `0`, `(constOneShiftedA θ + constOneShiftedB θ) x` evaluates to
$(1 + \cos\theta) x_0 + \sin\theta x_1$. -/
theorem constOneShifted_add_apply_zero (θ : ℝ) (x : ℓ²(ℕ, ℂ)) :
    ((constOneShiftedA θ + constOneShiftedB θ) x) 0 =
      ((1 + Real.cos θ : ℝ) : ℂ) * x 0 + (Real.sin θ : ℂ) * x 1 := by
  rw [← firstPerturbedOneShiftedA_self θ]; exact firstPerturbedOneShifted_add_apply_zero θ θ x

/-- At every positive coordinate `m + 1`, `(constOneShiftedA θ + constOneShiftedB θ) x` evaluates
to $\sin\theta x_m + \sin\theta x_{m+2}$. -/
theorem constOneShifted_add_apply_succ (θ : ℝ) (x : ℓ²(ℕ, ℂ)) (m : ℕ) :
    ((constOneShiftedA θ + constOneShiftedB θ) x) (m + 1) =
      (Real.sin θ : ℂ) * x m + (Real.sin θ : ℂ) * x (m + 2) := by
  rw [← firstPerturbedOneShiftedA_self θ]
  cases m with
  | zero => simpa [sub_self] using firstPerturbedOneShifted_add_apply_one θ θ x
  | succ k => exact firstPerturbedOneShifted_add_apply_add_two θ θ x k

/-- `(constOneShiftedA θ + constOneShiftedB θ) - tridiagCosToeplitz (Real.sin θ)` is compact. -/
theorem isCompactOperator_constOneShifted_sub_tridiag (θ : ℝ) :
    IsCompactOperator
      (constOneShiftedA θ + constOneShiftedB θ - tridiagCosToeplitz (Real.sin θ)) := by
  rw [← firstPerturbedOneShiftedA_self θ]
  exact isCompactOperator_firstPerturbedOneShifted_sub_tridiag θ θ

/-- The Fredholm essential spectrum of `constOneShiftedA θ + constOneShiftedB θ` over `ℂ` is
$[-2|\sin\theta|, 2|\sin\theta|]$. -/
theorem essentialSpectrum_constOneShifted (θ : ℝ) :
    essentialSpectrum ℂ (constOneShiftedA θ + constOneShiftedB θ) =
      Complex.ofReal '' Set.Icc (-2 * |Real.sin θ|) (2 * |Real.sin θ|) := by
  rw [← firstPerturbedOneShiftedA_self θ]; exact essentialSpectrum_firstPerturbedOneShifted θ θ

private lemma const_angle_outlier_q_eq {θ μ q : ℝ} (hs_pos : 0 < Real.sin θ)
    (hq_quad : q ^ 2 - (μ / Real.sin θ) * q + 1 = 0)
    (hμ_quad : μ ^ 2 - (Real.cos θ + Real.sin θ * q + 1) * μ +
      (1 + Real.cos θ) * (Real.cos θ + Real.sin θ * q - 1) = 0) :
    Real.sin θ * q ^ 2 - μ * q + Real.sin θ = 0 ∧ (1 + Real.cos θ) * q = Real.sin θ := by
  have hsq_eq : Real.sin θ * q ^ 2 - μ * q + Real.sin θ = 0 := by
    have h1 : Real.sin θ * (q ^ 2 - μ / Real.sin θ * q + 1) = 0 := by rw [hq_quad, mul_zero]
    field_simp [hs_pos.ne'] at h1; linarith
  have hrel : Real.sin θ * (Real.sin θ - (1 + Real.cos θ) * q) = 0 := by
    linear_combination
      q ^ 2 * hμ_quad +
        (μ * q + Real.sin θ * (q ^ 2 + 1) - (Real.cos θ + Real.sin θ * q + 1) * q) * hsq_eq -
        q ^ 2 * Real.cos_sq_add_sin_sq θ
  exact ⟨hsq_eq, by linarith [(mul_eq_zero.mp hrel).resolve_left hs_pos.ne']⟩

/-- At the endpoint $\theta = 0$, $A(0) + B(0) = \mathrm{diag}(2, 0, 0, \dots)$ has real spectrum
`{0, 2}`. -/
theorem spectrum_real_constOneShifted_zero :
    spectrum ℝ (constOneShiftedA 0 + constOneShiftedB 0) = {0, 2} := by
  have heq : constOneShiftedA 0 + constOneShiftedB 0 = (2 : ℂ) • truncProjection 1 := by
    ext x i; cases i with
    | zero =>
      rw [constOneShifted_add_apply_zero, smul_apply, lp.coeFn_smul, Pi.smul_apply,
        truncProjection_apply]
      simp only [Real.cos_zero, Real.sin_zero, Nat.zero_lt_one, ↓reduceIte, Complex.ofReal_zero,
        zero_mul, add_zero, smul_eq_mul]
      push_cast; ring
    | succ m =>
      rw [constOneShifted_add_apply_succ, smul_apply, lp.coeFn_smul, Pi.smul_apply,
        truncProjection_apply]
      simp [show ¬ (m + 1 < 1) by omega, Real.sin_zero]
  ext μ; rw [mem_spectrum_real_iff_complex', Set.mem_insert_iff, Set.mem_singleton_iff, heq]
  set P := truncProjection 1
  have hP : P * P = P := truncProjection_mul_self' 1
  have hP1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have h1P : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have h11 : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hP, sub_self, sub_zero]
  constructor
  · intro hμ; by_contra! hne
    have hμ0c : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne.1
    have hμ2c : (μ : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (mod_cast hne.2)
    have hrw : (μ : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) - (2 : ℂ) • P =
        ((μ : ℂ) - 2) • P + (μ : ℂ) • (1 - P) := by
      ext x i
      simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_add,
        lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hprod (a₁ b₁ a₂ b₂ : ℂ) :
        (a₁ • P + b₁ • (1 - P)) * (a₂ • P + b₂ • (1 - P)) =
          (a₁ * a₂) • P + (b₁ * b₂) • (1 - P) := by
      rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
        smul_mul_smul_comm, smul_mul_smul_comm, hP, hP1, h1P, h11]
      ext x i; simp
    let invOp := ((μ : ℂ) - 2)⁻¹ • P + (μ : ℂ)⁻¹ • (1 - P)
    refine (spectrum.mem_iff.mp hμ) ?_
    rw [Algebra.algebraMap_eq_smul_one, hrw]
    exact ⟨⟨_, invOp, by rw [hprod, mul_inv_cancel₀ hμ2c, mul_inv_cancel₀ hμ0c, one_smul, one_smul,
        add_sub_cancel],
      by rw [hprod, inv_mul_cancel₀ hμ2c, inv_mul_cancel₀ hμ0c, one_smul, one_smul,
        add_sub_cancel]⟩, rfl⟩
  · rintro (rfl | rfl)
    · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hunit
      have he1_ne : (lp.single 2 1 (1 : ℂ) : ℓ²(ℕ, ℂ)) ≠ 0 := fun h0 ↦ by
        simpa using congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w 1) h0
      refine he1_ne ((isUnit_iff_bijective.mp hunit).1 ?_)
      apply lp.ext; ext i
      rw [sub_apply, smul_apply, smul_apply, one_apply_eq_self, map_zero, lp.coeFn_sub,
        lp.coeFn_smul, lp.coeFn_smul, lp.coeFn_zero, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
        Pi.zero_apply, truncProjection_apply, lp.single_apply]
      rcases eq_or_ne i 1 with rfl | hi1
      · simp
      · simp [Pi.single_eq_of_ne hi1]
    · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hunit
      have he0_ne : (lp.single 2 0 (1 : ℂ) : ℓ²(ℕ, ℂ)) ≠ 0 := fun h0 ↦ by
        simpa using congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w 0) h0
      refine he0_ne ((isUnit_iff_bijective.mp hunit).1 ?_)
      apply lp.ext; ext i
      rw [sub_apply, smul_apply, smul_apply, one_apply_eq_self, map_zero, lp.coeFn_sub,
        lp.coeFn_smul, lp.coeFn_smul, lp.coeFn_zero, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
        Pi.zero_apply, truncProjection_apply, lp.single_apply]
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · simp [Pi.single_eq_of_ne hi0, show ¬ (i < 1) by omega]

/-- At the endpoint $\theta = \pi$, $A(\pi) + B(\pi) = 0$ has real spectrum `{0}`. -/
theorem spectrum_real_constOneShifted_pi :
    spectrum ℝ (constOneShiftedA Real.pi + constOneShiftedB Real.pi) = {0} := by
  have heq : constOneShiftedA Real.pi + constOneShiftedB Real.pi = 0 := by
    ext x i; cases i with
    | zero => rw [constOneShifted_add_apply_zero, Real.cos_pi, Real.sin_pi]; simp
    | succ m => rw [constOneShifted_add_apply_succ, Real.sin_pi]; simp
  have : Nontrivial (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) :=
    ⟨1, 0, fun h ↦ by
      simpa using congrArg (fun T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) ↦ T (lp.single 2 0 (1 : ℂ)) 0) h⟩
  rw [heq, spectrum.zero_eq]

/-- **Theorem 2 (, $\theta \le \pi/2$, real form)**:
$\sigma_{\mathbb{R}}(A(\theta) + B(\theta)) = [-2\sin\theta, 2\sin\theta] \cup \{2\}$. -/
theorem spectrum_real_constOneShifted_of_le_pi_div_two {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    spectrum ℝ (constOneShiftedA θ + constOneShiftedB θ) =
      Set.Icc (-2 * Real.sin θ) (2 * Real.sin θ) ∪ {2} := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · rw [spectrum_real_constOneShifted_zero]; ext x; simp [Real.sin_zero, or_comm]
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
  · rw [Real.sin_pi_div_two, mul_one, mul_one,
      Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr (by norm_num : (2 : ℝ) ∈ Set.Icc (-2) 2))]
    refine Subset.antisymm ?_ ?_
    · rw [← firstPerturbedOneShiftedA_self (Real.pi / 2)]
      exact spectrum_real_firstPerturbedOneShifted_subset_Icc (Real.pi / 2) (Real.pi / 2)
    · simpa [Real.sin_pi_div_two] using
        Icc_subset_spectrum_real_firstPerturbedOneShifted (Real.pi / 2)
          ⟨Real.pi_div_two_pos, div_lt_self Real.pi_pos one_lt_two⟩
  have hθ_Ioo : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ_pos, hθ_lt.trans (div_lt_self Real.pi_pos one_lt_two)⟩
  have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_Ioo.1 hθ_Ioo.2
  have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hcs := Real.cos_sq_add_sin_sq θ
  ext μ
  by_cases hμ_in : μ ∈ Set.Icc (-2 * Real.sin θ) (2 * Real.sin θ)
  · simp only [Set.mem_union, hμ_in, true_or, iff_true]
    rw [← firstPerturbedOneShiftedA_self θ]
    exact Icc_subset_spectrum_real_firstPerturbedOneShifted θ hθ_Ioo hμ_in
  · simp only [Set.mem_union, hμ_in, false_or, Set.mem_singleton_iff]
    rw [← firstPerturbedOneShiftedA_self θ,
      mem_spectrum_real_firstPerturbedOneShifted_iff hθ_Ioo hθ_Ioo hμ_in]
    constructor
    · rintro ⟨q, -, hq_quad, hμ_quad⟩
      obtain ⟨hsq_eq, hq_val⟩ := const_angle_outlier_q_eq hs_pos hq_quad hμ_quad
      have h1c_pos : 0 < 1 + Real.cos θ := by linarith
      have hq_sq : (1 + Real.cos θ) ^ 2 * q ^ 2 = Real.sin θ ^ 2 := by
        linear_combination ((1 + Real.cos θ) * q + Real.sin θ) * hq_val
      have hμ_calc : Real.sin θ * (1 + Real.cos θ) * (2 - μ) = 0 := by
        linear_combination
          (1 + Real.cos θ) ^ 2 * hsq_eq - Real.sin θ * hq_sq +
            μ * (1 + Real.cos θ) * hq_val - Real.sin θ * hcs
      have hfac_ne := mul_ne_zero hs_pos.ne' h1c_pos.ne'
      linarith [(mul_eq_zero.mp hμ_calc).resolve_left hfac_ne]
    · rintro rfl
      have h1c_pos : 0 < 1 + Real.cos θ := by linarith
      refine ⟨Real.sin θ / (1 + Real.cos θ), ?_, ?_, ?_⟩
      · rw [abs_of_pos (div_pos hs_pos h1c_pos), div_lt_one h1c_pos]
        have hdiff : Real.sin θ ^ 2 - (1 + Real.cos θ) ^ 2 =
            -2 * Real.cos θ * (1 + Real.cos θ) := by linear_combination hcs
        nlinarith
      · field_simp [hs_pos.ne', h1c_pos.ne']; linear_combination hcs
      · field_simp [h1c_pos.ne']; linear_combination (Real.cos θ - 1) * hcs

/-- **Theorem 2 (, $\theta \le \pi/2$, complex form)**:
$\sigma_{\mathbb{C}}(A(\theta) + B(\theta)) = [-2\sin\theta, 2\sin\theta] \cup \{2\}$. -/
theorem spectrum_constOneShifted_of_le_pi_div_two {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    spectrum ℂ (constOneShiftedA θ + constOneShiftedB θ) =
      Complex.ofReal '' Set.Icc (-2 * Real.sin θ) (2 * Real.sin θ) ∪ {2} := by
  rw [spectrum_complex_eq_image_real'
      (isSelfAdjoint_add_clm' (isSelfAdjoint_constOneShiftedA θ)
        (isSelfAdjoint_constOneShiftedB θ)),
    spectrum_real_constOneShifted_of_le_pi_div_two hθ, Set.image_union, Set.image_singleton]
  rfl

/-- **Theorem 2 (, $\theta \ge \pi/2$, real form)**:
$\sigma_{\mathbb{R}}(A(\theta) + B(\theta)) = [-2\sin\theta, 2\sin\theta]$. -/
theorem spectrum_real_constOneShifted_of_ge_pi_div_two {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) Real.pi) :
    spectrum ℝ (constOneShiftedA θ + constOneShiftedB θ) =
      Set.Icc (-2 * Real.sin θ) (2 * Real.sin θ) := by
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt_pi
  · rw [spectrum_real_constOneShifted_pi]; ext x; simp [Real.sin_pi]
  rcases eq_or_lt_of_le hθ.1 with hpi2 | hθ_gt
  · rw [← hpi2, spectrum_real_constOneShifted_of_le_pi_div_two ⟨Real.pi_div_two_pos.le, le_rfl⟩,
      Real.sin_pi_div_two, mul_one, mul_one]
    exact Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr (by norm_num))
  have hθ_Ioo : θ ∈ Set.Ioo 0 Real.pi := ⟨Real.pi_div_two_pos.trans hθ_gt, hθ_lt_pi⟩
  have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_Ioo.1 hθ_Ioo.2
  have hc_neg : Real.cos θ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hθ_gt (by linarith [Real.pi_pos])
  have hc_gt_neg1 : -1 < Real.cos θ := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hθ_Ioo.1.le, hθ_lt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ_lt_pi
  ext μ
  by_cases hμ_in : μ ∈ Set.Icc (-2 * Real.sin θ) (2 * Real.sin θ)
  · simp only [hμ_in, iff_true]
    rw [← firstPerturbedOneShiftedA_self θ]
    exact Icc_subset_spectrum_real_firstPerturbedOneShifted θ hθ_Ioo hμ_in
  · simp only [hμ_in, iff_false]
    rw [← firstPerturbedOneShiftedA_self θ,
      mem_spectrum_real_firstPerturbedOneShifted_iff hθ_Ioo hθ_Ioo hμ_in]
    rintro ⟨q, hq_lt, hq_quad, hμ_quad⟩
    obtain ⟨_, hq_val⟩ := const_angle_outlier_q_eq hs_pos hq_quad hμ_quad
    have hdiff : Real.sin θ ^ 2 - (1 + Real.cos θ) ^ 2 =
        -2 * Real.cos θ * (1 + Real.cos θ) := by linear_combination Real.cos_sq_add_sin_sq θ
    have hs_gt : 1 + Real.cos θ < Real.sin θ := by nlinarith
    rw [← hq_val] at hs_gt
    have hq_gt_one : 1 < q := by nlinarith
    linarith [abs_lt.mp hq_lt]

/-- **Theorem 2 (, $\theta \ge \pi/2$, complex form)**:
$\sigma_{\mathbb{C}}(A(\theta) + B(\theta)) = [-2\sin\theta, 2\sin\theta]$. -/
theorem spectrum_constOneShifted_of_ge_pi_div_two {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) Real.pi) :
    spectrum ℂ (constOneShiftedA θ + constOneShiftedB θ) =
      Complex.ofReal '' Set.Icc (-2 * Real.sin θ) (2 * Real.sin θ) := by
  rw [spectrum_complex_eq_image_real'
      (isSelfAdjoint_add_clm' (isSelfAdjoint_constOneShiftedA θ)
        (isSelfAdjoint_constOneShiftedB θ)),
    spectrum_real_constOneShifted_of_ge_pi_div_two hθ]

end ConstantAngleSpectrum

/-! ### Theorem 3: Commutator spectral radius for constant-angle pairs -/

section ConstantAngleCommutator

private lemma sqrt_four_s_sq_formula (θ : ℝ) :
    Real.sqrt ((2 * Real.sin θ) ^ 2 * (4 - (2 * Real.sin θ) ^ 2)) = 2 * |Real.sin (2 * θ)| := by
  have hcs := Real.cos_sq_add_sin_sq θ
  have hquad : (2 * Real.sin θ) ^ 2 * (4 - (2 * Real.sin θ) ^ 2) = (2 * Real.sin (2 * θ)) ^ 2 := by
    rw [Real.sin_two_mul]
    linear_combination -16 * Real.sin θ ^ 2 * hcs
  rw [hquad, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma sSup_interval_sqrt_le_sqrt_two {s : ℝ} (hs0 : 0 < s) (hs : 2 * s ≤ Real.sqrt 2) :
    sSup ((fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) '' Set.Icc (-2 * s) (2 * s)) =
      Real.sqrt ((2 * s) ^ 2 * (4 - (2 * s) ^ 2)) := by
  have h4s2 : (2 * s) ^ 2 ≤ 2 := by
    calc
      (2 * s) ^ 2 ≤ Real.sqrt 2 ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hne : ((fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) '' Set.Icc (-2 * s) (2 * s)).Nonempty :=
    ⟨_, ⟨2 * s, ⟨by linarith, le_rfl⟩, rfl⟩⟩
  refine le_antisymm (csSup_le hne ?_)
    (le_csSup ⟨Real.sqrt ((2 * s) ^ 2 * (4 - (2 * s) ^ 2)), ?_⟩
      ⟨2 * s, ⟨by linarith, le_rfl⟩, rfl⟩)
  · rintro _ ⟨l, hl, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    obtain ⟨hl1, hl2⟩ := hl
    have hl_sq : l ^ 2 ≤ (2 * s) ^ 2 := by nlinarith
    nlinarith
  · rintro _ ⟨l, hl, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    obtain ⟨hl1, hl2⟩ := hl
    have hl_sq : l ^ 2 ≤ (2 * s) ^ 2 := by nlinarith
    nlinarith

private lemma two_sin_le_sqrt_two_of_le_pi_div_four {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 4)) : 2 * Real.sin θ ≤ Real.sqrt 2 := by
  have hle : Real.sin θ ≤ Real.sin (Real.pi / 4) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos])
      (by linarith [Real.pi_pos]) hθ.2
  rw [Real.sin_pi_div_four] at hle
  calc
    2 * Real.sin θ ≤ 2 * (Real.sqrt 2 / 2) := by linarith
    _ = Real.sqrt 2 := by ring

private lemma two_sin_le_sqrt_two_of_ge_three_pi_div_four {θ : ℝ}
    (hθ : θ ∈ Set.Icc (3 * Real.pi / 4) Real.pi) : 2 * Real.sin θ ≤ Real.sqrt 2 := by
  have hle : Real.sin θ ≤ Real.sin (Real.pi / 4) := by
    rw [← Real.sin_pi_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.2, Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [hθ.1])
  rw [Real.sin_pi_div_four] at hle
  calc
    2 * Real.sin θ ≤ 2 * (Real.sqrt 2 / 2) := by linarith
    _ = Real.sqrt 2 := by ring

private lemma sqrt_two_le_two_sin_of_mem_pi_div_four_three_pi_div_four {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4)) : Real.sqrt 2 ≤ 2 * Real.sin θ := by
  have hge : Real.sin (Real.pi / 4) ≤ Real.sin θ := by
    by_cases hhalf : θ ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhalf hθ.1
    · rw [← Real.sin_pi_sub θ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.2, Real.pi_pos])
        (by linarith) (by linarith [hθ.2])
  rw [Real.sin_pi_div_four] at hge
  calc
    Real.sqrt 2 = 2 * (Real.sqrt 2 / 2) := by ring
    _ ≤ 2 * Real.sin θ := by linarith

/-- **Theorem 3 (, part 1)**: for $0 < \theta \le \pi / 4$,
$$\varrho([A(\theta), B(\theta)]) = 2 \sin(2\theta).$$ -/
theorem spectralRadius_commutator_constOneShifted_of_le_pi_div_four {θ : ℝ}
    (hθ : θ ∈ Set.Ioc 0 (Real.pi / 4)) :
    opSpectralRadius (constOneShiftedA θ * constOneShiftedB θ -
        constOneShiftedB θ * constOneShiftedA θ) = 2 * Real.sin (2 * θ) := by
  have hθ_le : θ ∈ Set.Icc 0 (Real.pi / 2) := ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩
  rw [spectralRadius_commutator_eq_sSup_lp (isSelfAdjoint_constOneShiftedA θ)
      (isSelfAdjoint_constOneShiftedB θ) (constOneShiftedA_mul_self θ)
      (constOneShiftedB_mul_self θ),
    spectrum_real_constOneShifted_of_le_pi_div_two hθ_le, Set.image_union, Set.image_singleton]
  have h2 : Real.sqrt ((2 : ℝ) ^ 2 * (4 - (2 : ℝ) ^ 2)) = 0 := by norm_num
  rw [h2]
  have hs0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hs_le : 2 * Real.sin θ ≤ Real.sqrt 2 :=
    two_sin_le_sqrt_two_of_le_pi_div_four ⟨hθ.1.le, hθ.2⟩
  have hsup := sSup_interval_sqrt_le_sqrt_two hs0 hs_le
  have hne : ((fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) ''
      Set.Icc (-2 * Real.sin θ) (2 * Real.sin θ)).Nonempty :=
    ⟨_, ⟨0, ⟨by linarith, by linarith⟩, rfl⟩⟩
  have hbdd : ∀ y ∈ (fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) ''
      Set.Icc (-2 * Real.sin θ) (2 * Real.sin θ), y ≤ 2 := by
    rintro _ ⟨l, _, rfl⟩
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (l ^ 2 - 2)]⟩
  rw [csSup_union ⟨2, hbdd⟩ hne bddAbove_singleton ⟨0, Set.mem_singleton 0⟩, hsup, csSup_singleton,
    sqrt_four_s_sq_formula, max_eq_left (by positivity)]
  have h2θ_pos : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  rw [abs_of_pos h2θ_pos]

/-- **Theorem 3 (, part 2)**: for $\pi / 4 \le \theta \le 3\pi / 4$,
$$\varrho([A(\theta), B(\theta)]) = 2.$$ -/
theorem spectralRadius_commutator_constOneShifted_of_mem_pi_div_four_three_pi_div_four {θ : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4)) :
    opSpectralRadius (constOneShiftedA θ * constOneShiftedB θ -
        constOneShiftedB θ * constOneShiftedA θ) = 2 := by
  have hθ_Ioo : θ ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hsub : Set.Icc (-2 * Real.sin θ) (2 * Real.sin θ) ⊆
      spectrum ℝ (constOneShiftedA θ + constOneShiftedB θ) := by
    rw [← firstPerturbedOneShiftedA_self θ]
    exact Icc_subset_spectrum_real_firstPerturbedOneShifted θ hθ_Ioo
  have hsqrt2_mem : Real.sqrt 2 ∈ spectrum ℝ (constOneShiftedA θ + constOneShiftedB θ) := by
    apply hsub
    have hge := sqrt_two_le_two_sin_of_mem_pi_div_four_three_pi_div_four hθ
    exact ⟨by linarith [Real.sqrt_nonneg 2], hge⟩
  rw [spectralRadius_commutator_eq_sSup_lp (isSelfAdjoint_constOneShiftedA θ)
      (isSelfAdjoint_constOneShiftedB θ) (constOneShiftedA_mul_self θ)
      (constOneShiftedB_mul_self θ)]
  refine le_antisymm (csSup_le ⟨_, ⟨Real.sqrt 2, hsqrt2_mem, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨l, _, rfl⟩
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (l ^ 2 - 2)]⟩
  · have hval : Real.sqrt (Real.sqrt 2 ^ 2 * (4 - Real.sqrt 2 ^ 2)) = 2 := by
      rw [Real.sq_sqrt (by norm_num), show (2 : ℝ) * (4 - 2) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [← hval]
    exact le_csSup ⟨2, by rintro _ ⟨l, _, rfl⟩; exact Real.sqrt_le_iff.mpr ⟨by norm_num,
      by nlinarith [sq_nonneg (l ^ 2 - 2)]⟩⟩ ⟨Real.sqrt 2, hsqrt2_mem, rfl⟩

/-- **Theorem 3 (, part 3)**: for $3\pi / 4 \le \theta < \pi$,
$$\varrho([A(\theta), B(\theta)]) = 2 |\sin(2\theta)|.$$ -/
theorem spectralRadius_commutator_constOneShifted_of_ge_three_pi_div_four {θ : ℝ}
    (hθ : θ ∈ Set.Ico (3 * Real.pi / 4) Real.pi) :
    opSpectralRadius (constOneShiftedA θ * constOneShiftedB θ -
        constOneShiftedB θ * constOneShiftedA θ) = 2 * |Real.sin (2 * θ)| := by
  have hθ_ge : θ ∈ Set.Icc (Real.pi / 2) Real.pi :=
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
  rw [spectralRadius_commutator_eq_sSup_lp (isSelfAdjoint_constOneShiftedA θ)
      (isSelfAdjoint_constOneShiftedB θ) (constOneShiftedA_mul_self θ)
      (constOneShiftedB_mul_self θ),
    spectrum_real_constOneShifted_of_ge_pi_div_two hθ_ge]
  have hs0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, Real.pi_pos]) hθ.2
  have hs_le : 2 * Real.sin θ ≤ Real.sqrt 2 :=
    two_sin_le_sqrt_two_of_ge_three_pi_div_four ⟨hθ.1, hθ.2.le⟩
  rw [sSup_interval_sqrt_le_sqrt_two hs0 hs_le, sqrt_four_s_sq_formula]

end ConstantAngleCommutator

/-! ### Section 3 Examples: Rational outlier and $\omega = \pi/2$ regimes -/

section RationalOutlierExample

/-- The angle $\theta = \arccos(-4/5)$ lies strictly in $(0, \pi)$. -/
theorem arccos_neg_four_fifths_mem_Ioo : Real.arccos (-4 / 5) ∈ Set.Ioo 0 Real.pi :=
  ⟨Real.arccos_pos.mpr (by norm_num), Real.arccos_lt_pi.mpr (by norm_num)⟩

private lemma cos_arccos_neg_four_fifths : Real.cos (Real.arccos (-4 / 5)) = -4 / 5 :=
  Real.cos_arccos (by norm_num) (by norm_num)

/-- $\sin(\arccos(-4/5)) = 3/5$. -/
theorem sin_arccos_neg_four_fifths : Real.sin (Real.arccos (-4 / 5)) = 3 / 5 := by
  rw [Real.sin_arccos, show (1 : ℝ) - (-4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- **Exact rational outlier spectrum (Section 3, line 595)**: for $\omega = \pi/2$ and
$\theta = \arccos(-4/5)$,
$$\sigma_{\mathbb{R}}(A + B) = [-6/5, 6/5] \cup \{-3/2, 3/2\}.$$ -/
theorem spectrum_real_firstPerturbedOneShifted_arccos_neg_four_fifths :
    spectrum ℝ
        (firstPerturbedOneShiftedA (Real.pi / 2) (Real.arccos (-4 / 5)) +
          constOneShiftedB (Real.arccos (-4 / 5))) =
      Set.Icc (-6 / 5) (6 / 5) ∪ {-3 / 2, 3 / 2} := by
  set θ := Real.arccos (-4 / 5)
  have hω : Real.pi / 2 ∈ Set.Ioo 0 Real.pi :=
    ⟨Real.pi_div_two_pos, div_lt_self Real.pi_pos one_lt_two⟩
  have hθ : θ ∈ Set.Ioo 0 Real.pi := arccos_neg_four_fifths_mem_Ioo
  have hc : Real.cos θ = -4 / 5 := cos_arccos_neg_four_fifths
  have hs : Real.sin θ = 3 / 5 := sin_arccos_neg_four_fifths
  have h2s : 2 * Real.sin θ = 6 / 5 := by rw [hs]; norm_num
  have hneg2s : -2 * Real.sin θ = -6 / 5 := by rw [hs]; norm_num
  ext μ
  by_cases hμ_in : μ ∈ Set.Icc (-6 / 5 : ℝ) (6 / 5)
  · simp only [Set.mem_union, hμ_in, true_or, iff_true]
    exact Icc_subset_spectrum_real_firstPerturbedOneShifted (Real.pi / 2) hθ
      (by rwa [hneg2s, h2s])
  · simp only [Set.mem_union, hμ_in, false_or, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hμ_out : μ ∉ Set.Icc (-2 * Real.sin θ) (2 * Real.sin θ) := by rwa [hneg2s, h2s]
    rw [mem_spectrum_real_firstPerturbedOneShifted_iff hω hθ hμ_out]
    simp only [hc, hs, Real.cos_pi_div_two, add_zero, one_mul]
    constructor
    · rintro ⟨q, hq_lt, hq_quad, hμ_quad⟩
      have hq1 : 3 * q ^ 2 - 5 * μ * q + 3 = 0 := by linarith
      have hq2 : 5 * μ ^ 2 - (1 + 3 * q) * μ + (3 * q - 9) = 0 := by linarith
      have hcubic : 3 * (2 * q - 1) * (2 * q + 1) * (q - 3) = 0 := by
        linear_combination
          (5 * μ * q + 3 * (q ^ 2 + 1) - (1 + 3 * q) * q) * hq1 + 5 * q ^ 2 * hq2
      have hq3_ne : q - 3 ≠ 0 := by linarith [(abs_lt.mp hq_lt).2]
      have hquad_q : (2 * q - 1) * (2 * q + 1) = 0 := by
        linarith [(mul_eq_zero.mp hcubic).resolve_right hq3_ne]
      rcases mul_eq_zero.mp hquad_q with hpos | hneg
      · right; have hq_val : q = 1 / 2 := by linarith
        rw [hq_val] at hq1; linarith
      · left; have hq_val : q = -1 / 2 := by linarith
        rw [hq_val] at hq1; linarith
    · rintro (rfl | rfl)
      · exact ⟨-1 / 2, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨1 / 2, by norm_num, by norm_num, by norm_num⟩

/-- **Exact rational outlier commutator spectral radius (Section 3, line 598)**: for
$\omega = \pi/2$ and $\theta = \arccos(-4/5)$, the outlier $\lambda = \pm 3/2$ dominates $2s = 6/5$,
yielding $\varrho([A, B]) = \sqrt{(3/2)^2 (4 - (3/2)^2)} = 3\sqrt{7}/4$. -/
theorem spectralRadius_commutator_firstPerturbedOneShifted_arccos_neg_four_fifths :
    opSpectralRadius
        (firstPerturbedOneShiftedA (Real.pi / 2) (Real.arccos (-4 / 5)) *
            constOneShiftedB (Real.arccos (-4 / 5)) -
          constOneShiftedB (Real.arccos (-4 / 5)) *
            firstPerturbedOneShiftedA (Real.pi / 2) (Real.arccos (-4 / 5))) =
      3 * Real.sqrt 7 / 4 := by
  set θ := Real.arccos (-4 / 5)
  rw [spectralRadius_commutator_eq_sSup_lp (isSelfAdjoint_firstPerturbedOneShiftedA (Real.pi / 2) θ)
      (isSelfAdjoint_constOneShiftedB θ) (firstPerturbedOneShiftedA_mul_self (Real.pi / 2) θ)
      (constOneShiftedB_mul_self θ),
    spectrum_real_firstPerturbedOneShifted_arccos_neg_four_fifths, Set.image_union,
    Set.image_insert_eq, Set.image_singleton]
  have hval : Real.sqrt ((3 / 2 : ℝ) ^ 2 * (4 - (3 / 2 : ℝ) ^ 2)) = 3 * Real.sqrt 7 / 4 := by
    rw [show (3 / 2 : ℝ) ^ 2 * (4 - (3 / 2 : ℝ) ^ 2) = (3 / 4) ^ 2 * 7 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hval_neg : Real.sqrt ((-3 / 2 : ℝ) ^ 2 * (4 - (-3 / 2 : ℝ) ^ 2)) = 3 * Real.sqrt 7 / 4 := by
    rw [show (-3 / 2 : ℝ) ^ 2 * (4 - (-3 / 2 : ℝ) ^ 2) = (3 / 2 : ℝ) ^ 2 * (4 - (3 / 2 : ℝ) ^ 2) by
      norm_num, hval]
  rw [hval, hval_neg]
  have hne : ((fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) '' Set.Icc (-6 / 5) (6 / 5)).Nonempty :=
    ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hbdd : ∀ y ∈ (fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) '' Set.Icc (-6 / 5) (6 / 5),
      y ≤ 3 * Real.sqrt 7 / 4 := by
    rintro _ ⟨l, hl, rfl⟩
    rw [← hval]
    refine Real.sqrt_le_sqrt ?_
    obtain ⟨hl1, hl2⟩ := hl
    nlinarith [sq_nonneg (l ^ 2 - (6 / 5 : ℝ) ^ 2)]
  have hbdd2 : BddAbove ({3 * Real.sqrt 7 / 4, 3 * Real.sqrt 7 / 4} : Set ℝ) :=
    ⟨3 * Real.sqrt 7 / 4, by rintro _ (rfl | rfl) <;> exact le_rfl⟩
  rw [csSup_union ⟨3 * Real.sqrt 7 / 4, hbdd⟩ hne hbdd2
    ⟨3 * Real.sqrt 7 / 4, Set.mem_insert _ _⟩]
  have hle1 : sSup ((fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) '' Set.Icc (-6 / 5) (6 / 5)) ≤
      3 * Real.sqrt 7 / 4 := csSup_le hne hbdd
  have heq2 : sSup ({3 * Real.sqrt 7 / 4, 3 * Real.sqrt 7 / 4} : Set ℝ) = 3 * Real.sqrt 7 / 4 := by
    rw [Set.pair_eq_singleton, csSup_singleton]
  rw [heq2, max_eq_right hle1]

/-- **Section 3 $\omega = \pi/2$ outlier regime (line 637)**: for $\omega = \pi/2$ and any
$\theta \in [3\pi/4, \pi)$, if an outlier $\lambda_{\mathrm{out}} \in \sigma_{\mathbb{R}}(A + B)$
minimizes $|\lambda^2 - 2|$ on $\sigma_{\mathbb{R}}(A + B)$, then
$\varrho([A, B]) = \sqrt{\lambda_{\mathrm{out}}^2(4 - \lambda_{\mathrm{out}}^2)}$. -/
theorem spectralRadius_commutator_firstPerturbedOneShifted_pi_div_two_outlier_regime
    {θ lout : ℝ}
    (hlout_mem : lout ∈ spectrum ℝ (firstPerturbedOneShiftedA (Real.pi / 2) θ +
      constOneShiftedB θ))
    (hlout_closest : ∀ l ∈ spectrum ℝ (firstPerturbedOneShiftedA (Real.pi / 2) θ +
      constOneShiftedB θ), |lout ^ 2 - 2| ≤ |l ^ 2 - 2|) :
    opSpectralRadius (firstPerturbedOneShiftedA (Real.pi / 2) θ * constOneShiftedB θ -
        constOneShiftedB θ * firstPerturbedOneShiftedA (Real.pi / 2) θ) =
      Real.sqrt (lout ^ 2 * (4 - lout ^ 2)) := by
  have hbdd : ∀ y ∈ (fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) ''
      spectrum ℝ (firstPerturbedOneShiftedA (Real.pi / 2) θ + constOneShiftedB θ),
      y ≤ Real.sqrt (lout ^ 2 * (4 - lout ^ 2)) := by
    rintro _ ⟨l, hl, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    have hsq := sq_le_sq.mpr (hlout_closest l hl)
    linarith [show l ^ 2 * (4 - l ^ 2) = 4 - (l ^ 2 - 2) ^ 2 by ring,
      show lout ^ 2 * (4 - lout ^ 2) = 4 - (lout ^ 2 - 2) ^ 2 by ring]
  rw [spectralRadius_commutator_eq_sSup_lp (isSelfAdjoint_firstPerturbedOneShiftedA (Real.pi / 2) θ)
      (isSelfAdjoint_constOneShiftedB θ) (firstPerturbedOneShiftedA_mul_self (Real.pi / 2) θ)
      (constOneShiftedB_mul_self θ)]
  exact le_antisymm (csSup_le ⟨_, ⟨lout, hlout_mem, rfl⟩⟩ hbdd)
    (le_csSup ⟨Real.sqrt (lout ^ 2 * (4 - lout ^ 2)), hbdd⟩ ⟨lout, hlout_mem, rfl⟩)

end RationalOutlierExample

/-! ### Theorem 4: Finite-section spectral convergence for convergent angles -/

section ConvergentAngleFiniteSection

private lemma revSectionEquiv_conj_truncSection_tridiagCosToeplitz (s : ℝ) (n : ℕ) :
    (revSectionEquiv n).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      truncSection (tridiagCosToeplitz s) n ∘L
      (revSectionEquiv n).toContinuousLinearEquiv.toContinuousLinearMap =
    truncSection (tridiagCosToeplitz s) n := by
  ext x j
  have hlhs : ((revSectionEquiv n).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      truncSection (tridiagCosToeplitz s) n ∘L
      (revSectionEquiv n).toContinuousLinearEquiv.toContinuousLinearMap) x j =
    tridiagCosToeplitz s (truncInclusion n (revSectionEquiv n x)) (n - 1 - j.1) := by
    simp [comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv, revSectionEquiv_apply,
      truncSection_apply]
  rw [hlhs, truncSection_apply]
  have hk_lt : n - 1 - j.1 < n := by omega
  rcases hk_eq : n - 1 - j.1 with _ | m
  · rcases hj_val : j.1 with _ | r
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [tridiagCosToeplitz_apply_zero, truncInclusion_apply]
    · rw [tridiagCosToeplitz_apply_zero, tridiagCosToeplitz_apply_succ, truncInclusion_apply,
        dite_eq_left (by omega : 1 < n), revSectionEquiv_apply,
        truncInclusion_apply, dite_eq_left (by omega : r < n),
        truncInclusion_apply, dite_eq_right (by omega : ¬ (r + 2 < n))]
      have hidx : n - 1 - 1 = r := by omega
      simp [hidx]
  · rcases hj_val : j.1 with _ | r
    · rw [tridiagCosToeplitz_apply_succ, tridiagCosToeplitz_apply_zero,
        truncInclusion_apply, dite_eq_left (by omega : m < n),
        truncInclusion_apply, dite_eq_right (by omega : ¬ (m + 2 < n)),
        truncInclusion_apply, dite_eq_left (by omega : 1 < n),
        revSectionEquiv_apply]
      have hidx : n - 1 - m = 1 := by omega
      simp [hidx]
    · rw [tridiagCosToeplitz_apply_succ, tridiagCosToeplitz_apply_succ,
        truncInclusion_apply, dite_eq_left (by omega : m < n),
        truncInclusion_apply, dite_eq_left (by omega : m + 2 < n),
        truncInclusion_apply, dite_eq_left (by omega : r < n),
        truncInclusion_apply, dite_eq_left (by omega : r + 2 < n),
        revSectionEquiv_apply, revSectionEquiv_apply]
      have hidx1 : n - 1 - m = r + 2 := by omega
      have hidx2 : n - 1 - (m + 2) = r := by omega
      simp [hidx1, hidx2]
      ring

private lemma tridiagCosToeplitz_truncInclusion_at_n (s : ℝ) (n : ℕ) (hn : 0 < n)
    (x : EuclideanSpace ℂ (Fin n)) :
    tridiagCosToeplitz s (truncInclusion n x) n =
      (s : ℂ) * revSectionEquiv n x ⟨0, hn⟩ := by
  have happly := tridiagCosToeplitz_apply_succ s (truncInclusion n x) (n - 1)
  rw [show (n - 1) + 1 = n by omega] at happly
  rw [happly]
  have h1 : n - 1 < n := by omega
  have h2 : ¬ ((n - 1) + 2 < n) := by omega
  rw [truncInclusion_apply, dite_eq_left h1, truncInclusion_apply, dite_eq_right h2,
    revSectionEquiv_apply]
  have hidx : n - 1 - 0 = n - 1 := by omega
  simp

private lemma tridiagCosToeplitz_truncInclusion_gt_n (s : ℝ) (n : ℕ)
    (x : EuclideanSpace ℂ (Fin n)) (i : ℕ) (hi : n < i) :
    tridiagCosToeplitz s (truncInclusion n x) i = 0 := by
  have hi_succ : i = (i - 1) + 1 := by omega
  rw [hi_succ, tridiagCosToeplitz_apply_succ]
  have h1 : ¬ (i - 1 < n) := by omega
  have h2 : ¬ ((i - 1) + 2 < n) := by omega
  rw [truncInclusion_apply, dite_eq_right h1, truncInclusion_apply, dite_eq_right h2]
  ring

private lemma spectrum_real_union_tridiagCosToeplitz_eq
    {T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)} {s : ℝ}
    (hK : IsCompactOperator (T - tridiagCosToeplitz s)) :
    spectrum ℝ T ∪ spectrum ℝ (tridiagCosToeplitz s) = spectrum ℝ T := by
  refine Set.union_eq_left.mpr fun μ hμ ↦ ?_
  rw [spectrum_real_tridiagCosToeplitz s] at hμ
  rw [mem_spectrum_real_iff_complex']
  apply essentialSpectrum_subset_spectrum
  have hess : essentialSpectrum ℂ T = essentialSpectrum ℂ (tridiagCosToeplitz s) := by
    have hTeq : T = tridiagCosToeplitz s + (T - tridiagCosToeplitz s) :=
      (add_sub_cancel _ _).symm
    rw [hTeq]
    exact essentialSpectrum_add_of_isCompactOperator (tridiagCosToeplitz s) hK
  rw [hess, essentialSpectrum_tridiagCosToeplitz s]
  exact ⟨μ, hμ, rfl⟩

/-- **Theorem 4 (, lines 510--513)**: if $\omega_j \to \theta_0$ and
$\theta_j \to \theta_0$ as $j \to \infty$, then $\sigma_{\mathbb{R}}(A_n + B_n) \to
\sigma_{\mathbb{R}}(A + B)$ in the Hausdorff metric as $n \to \infty$. -/
theorem tendsto_hausdorffDist_truncSection_convergentOneShifted
    {ω θ : ℕ → ℝ} {θ₀ : ℝ}
    (hω : Tendsto ω atTop (𝓝 θ₀)) (hθ : Tendsto θ atTop (𝓝 θ₀)) :
    Tendsto (fun n : ℕ ↦
      Metric.hausdorffDist
        (spectrum ℝ (truncSection (oneShiftedA ω + oneShiftedB θ) n))
        (spectrum ℝ (oneShiftedA ω + oneShiftedB θ)))
      atTop (𝓝 0) := by
  set T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := oneShiftedA ω + oneShiftedB θ
  set T₀ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := tridiagCosToeplitz (Real.sin θ₀)
  have hT : IsSelfAdjoint T := (isSelfAdjoint_oneShiftedA ω).add (isSelfAdjoint_oneShiftedB θ)
  have hT₀ : IsSelfAdjoint T₀ := isSelfAdjoint_tridiagCosToeplitz (Real.sin θ₀)
  have hK : IsCompactOperator (T - T₀) := by
    change IsCompactOperator
      (oneShiftedA ω + oneShiftedB θ - tridiagCosToeplitz (Real.sin θ₀))
    rw [← blockToeplitzA_diag_eq_tridiagCosToeplitz θ₀]
    exact isCompactOperator_oneShifted_add_sub_blockToeplitzA hω hθ
  have hconv := tendsto_hausdorffDist_truncSection_of_compact_pert hT hT₀ hK
    (N := id) strictMono_id revSectionEquiv revSectionEquiv_self
    (revSectionEquiv_conj_truncSection_tridiagCosToeplitz (Real.sin θ₀))
    (tendsto_truncInclusion_revSectionEquiv strictMono_id)
    ⟨1, ‖(Real.sin θ₀ : ℂ)‖, norm_nonneg _,
      norm_sub_smul_truncInclusion_le_of_boundary_one T₀ (Real.sin θ₀ : ℂ)
        (tridiagCosToeplitz_truncInclusion_at_n (Real.sin θ₀))
        (tridiagCosToeplitz_truncInclusion_gt_n (Real.sin θ₀))⟩
  rw [spectrum_real_union_tridiagCosToeplitz_eq hK] at hconv
  exact hconv

end ConvergentAngleFiniteSection

end Papers.arxiv_2601_09392

end
