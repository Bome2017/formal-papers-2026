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
public import Papers.arxiv_2601_09392.FiniteSectionConvergence
public import Papers.arxiv_2601_09392.OneShiftedOperators

import PaperLib.Analysis.Fredholm.DirectSumSpectrum
import PaperLib.Analysis.Fredholm.EssentialSpectrum
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Section 4: Two-Angle Limit Spectrum, Theorem 6, and Theorem 7

This module formalizes the two-angle finite-section spectral convergence and spectral radius
theorems from Section 4 of Böttcher--Spitkovsky (`arXiv:2601.09392v3`):

* **Equation (8) (, lines 687--690) and finite-section lower semicontinuity**:
  $\Lambda = \sigma_{\mathbb{R}}(A + B) \cup \sigma_{\mathbb{R}}(T(\tilde{a}))$, Hausdorff
  convergence $\mathrm{hausdorffDist}(\sigma_{\mathbb{R}}(P_{2n}(A+B)P_{2n}), \Lambda) \to 0$
  (and on $P_{2(n+1)}$), together with $\sigma_{\mathbb{R}}(T) \subseteq \Lambda$ whenever
  $\mathrm{hausdorffDist}(\sigma_{\mathbb{R}}(P_{2(n+1)} T P_{2(n+1)}), \Lambda) \to 0$.
* **Theorem 6 (, lines 766--774)**: if $\lambda_0 \in \Lambda$ minimizes
  $|\lambda^2 - 2|$ on $\Lambda$, then $\varrho([A, B]) = \sqrt{\lambda_0^2(4 - \lambda_0^2)}$
  whenever $\lambda_0 \ne \cos\theta - \cos\omega$, whereas if $\lambda_0 = \cos\theta - \cos\omega$
  and $\lambda_* \in \Lambda \setminus \{\cos\theta - \cos\omega\}$ minimizes $|\lambda^2 - 2|$
  thereon, then
  $$\sqrt{\lambda_*^2(4 - \lambda_*^2)} \le \varrho([A, B]) \le
      \sqrt{\lambda_0^2(4 - \lambda_0^2)}.$$
* **Section 4 Remark (lines 793--796) and Theorem 7 (, lines 799--812)**:
  regimes (a) $\sqrt{2} \in (\lambda_2, 2)$, (b) $\sqrt{2} \in [\lambda_1, \lambda_2]$, and
  (c) $\sqrt{2} \in (0, \lambda_1)$.

## Main declarations

* `Papers.arxiv_2601_09392.twoAngleLimitSpectrum`,
  `Papers.arxiv_2601_09392.tendsto_hausdorffDist_truncSection_twoAngle_two_mul`,
  `Papers.arxiv_2601_09392.tendsto_hausdorffDist_truncSection_twoAngle`,
  `Papers.arxiv_2601_09392.spectrum_real_sub_of_tendsto_hausdorffDist`: two-angle limit set
  , Hausdorff finite-section spectral convergence (Eq. 8), and spectral inclusion.
* `Papers.arxiv_2601_09392.spectralRadius_commutator_twoAngle_of_min_ne`,
  `Papers.arxiv_2601_09392.spectralRadius_commutator_twoAngle_bounds_of_min_eq`: Theorem 6.
* `Papers.arxiv_2601_09392.spectralRadius_commutator_twoAngle_of_sqrt_two_gt_blockGapOuter`,
  `Papers.arxiv_2601_09392.spectralRadius_commutator_twoAngle_of_sqrt_two_mem_Icc`,
  `Papers.arxiv_2601_09392
    .spectralRadius_commutator_twoAngle_bounds_of_sqrt_two_lt_blockGapInner`:
  Theorem 7 (, parts (a), (b), (c)).

## Source correspondence

* `Fujii-Tsurumaru-v3-aXv.tex` (, lines 684--838):
  - Equation (8) (, lines 687--690): `twoAngleLimitSpectrum`,
    `tendsto_hausdorffDist_truncSection_twoAngle_two_mul`,
    `tendsto_hausdorffDist_truncSection_twoAngle`,
    `spectrum_real_sub_of_tendsto_hausdorffDist`.
  - Theorem 6 (, lines 766--774): `spectralRadius_commutator_twoAngle_of_min_ne`,
    `spectralRadius_commutator_twoAngle_bounds_of_min_eq`.
  - Remark & Theorem 7 (, lines 793--812):
    `sqrt_two_mem_Ioo_blockGapOuter_two_iff`, `sqrt_two_mem_Ioo_zero_blockGapInner_iff`,
    `not_sqrt_two_mem_Ioo_zero_blockGapInner_pi_div_two`,
    `spectralRadius_commutator_twoAngle_of_sqrt_two_gt_blockGapOuter`,
    `spectralRadius_commutator_twoAngle_of_sqrt_two_mem_Icc`,
    `spectralRadius_commutator_twoAngle_bounds_of_sqrt_two_lt_blockGapInner`.

## Formalization Notes

* Line 795 ( remark): states $\sqrt{2} \in (0, \lambda_1) \iff \theta - \omega \in
  (-\pi/2, \pi/2)$. Since $\lambda_1 = 2|\sin((\theta - \omega)/2)|$, for $\omega, \theta \in
  (0, \pi)$ one has $\sqrt{2} \in (0, \lambda_1) \iff \theta - \omega \in (-\pi, -\pi/2) \cup
  (\pi/2, \pi)$ (`sqrt_two_mem_Ioo_zero_blockGapInner_iff`); at $\omega = \theta = \pi/2$,
  $\theta - \omega = 0 \in (-\pi/2, \pi/2)$ yet $\lambda_1 = 0 < \sqrt{2}$
  (`not_sqrt_two_mem_Ioo_zero_blockGapInner_pi_div_two`). See `README.md#formalization-notes`.
-/

public section

open Filter Set ContinuousLinearMap
open scoped Topology ENNReal InnerProductSpace lp

namespace Papers.arxiv_2601_09392

section Helpers

private lemma spectralRadius_commutator_eq_sSup_lp' {A B : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hA2 : A * A = 1) (hB2 : B * B = 1) :
    opSpectralRadius (A * B - B * A) =
      sSup ((fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) '' spectrum ℝ (A + B)) := by
  refine (spectralRadius_commutator_eq_sSup hA hB hA2 hB2).trans (congrArg sSup ?_)
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l, ?_, rfl⟩
    rw [mem_spectrum_real_iff_complex, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hl
    convert hl using 2
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l, ?_, rfl⟩
    rw [mem_spectrum_real_iff_complex, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hl
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    convert hl using 2

end Helpers

/-! ### Two-angle limit spectrum and finite-section spectral inclusion -/

section FiniteSectionLimit

/-- The two-angle finite-section limit set $\Lambda := \sigma_{\mathbb{R}}(A + B) \cup
\sigma_{\mathbb{R}}(T(\tilde{a}))$ from Section 4 (, line 688). -/
noncomputable def twoAngleLimitSpectrum (ω₀ θ₀ : ℝ) (A B : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) : Set ℝ :=
  spectrum ℝ (A + B) ∪ spectrum ℝ (blockToeplitzTildeA ω₀ θ₀)

/-- Definitional unfolding of `twoAngleLimitSpectrum`. -/
theorem twoAngleLimitSpectrum_def (ω₀ θ₀ : ℝ) (A B : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) :
    twoAngleLimitSpectrum ω₀ θ₀ A B =
      spectrum ℝ (A + B) ∪ spectrum ℝ (blockToeplitzTildeA ω₀ θ₀) := (rfl)

private lemma exists_norm_sub_lt_of_mem_spectrum_real' {T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)}
    (hT : IsSelfAdjoint T) {μ : ℝ} (hμ : μ ∈ spectrum ℝ T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℓ²(ℕ, ℂ), v ≠ 0 ∧ ‖(T - (μ : ℂ) • 1) v‖ < δ * ‖v‖ := by
  by_contra! hbound
  set S : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := T - (μ : ℂ) • 1
  have hSsa : IsSelfAdjoint S := by
    rw [isSelfAdjoint_iff, star_sub, star_smul, hT.star_eq, star_one, Complex.star_def,
      Complex.conj_ofReal]
  have hinj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]; intro v hv
    by_contra hv0; have h1 := hbound v hv0; rw [hv, norm_zero] at h1
    linarith [mul_pos hδ (norm_pos_iff.mpr hv0)]
  have hclosed : IsClosed (Set.range S) := by
    rw [← isSeqClosed_iff_isClosed]; rintro u y hu hlim
    choose x hx using hu
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (δ * ε) (mul_pos hδ hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      by_cases hmn : x m - x n = 0
      · rw [dist_eq_norm, hmn, norm_zero]; exact hε
      · have h1 : δ * dist (x m) (x n) ≤ dist (u m) (u n) := by
          rw [dist_eq_norm, dist_eq_norm, ← hx m, ← hx n, ← map_sub]
          exact hbound (x m - x n) hmn
        exact (mul_lt_mul_iff_of_pos_left hδ).mp (lt_of_le_of_lt h1 (hN m hm n hn))
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨v, tendsto_nhds_unique ((S.continuous.tendsto v).comp hv) ?_⟩
    simpa [Function.comp_def, hx] using hlim
  have horth : (LinearMap.range (S : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)))ᗮ = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    have h1 : ⟪S (S y), y⟫_ℂ = 0 := hy (S (S y)) ⟨S y, rfl⟩
    have hSy0 : S y = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      have h2 : ⟪S y, S y⟫_ℂ = ⟪y, S (S y)⟫_ℂ := by
        calc ⟪S y, S y⟫_ℂ = ⟪y, adjoint S (S y)⟫_ℂ := (adjoint_inner_right S y (S y)).symm
          _ = ⟪y, S (S y)⟫_ℂ := by rw [hSsa.adjoint_eq]
      rw [h2, ← inner_conj_symm, h1, map_zero]
    exact hinj (hSy0.trans (map_zero S).symm)
  have htop : LinearMap.range (S : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) = ⊤ := by
    have hcl : IsClosed (LinearMap.range (S : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) : Set (ℓ²(ℕ, ℂ))) := hclosed
    have : CompleteSpace (LinearMap.range (S : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ))) := hcl.completeSpace_coe
    have hbot : (⊥ : Submodule ℂ (ℓ²(ℕ, ℂ)))ᗮ = ⊤ := by ext z; simp
    rw [← (LinearMap.range (S : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ))).orthogonal_orthogonal, horth, hbot]
  have hker : LinearMap.ker (S : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  let e := ContinuousLinearEquiv.ofBijective S hker htop
  have hunit : IsUnit S :=
    ⟨⟨(e : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)), (e.symm : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)),
      by ext x i; exact congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w i) (e.apply_symm_apply x),
      by ext x i; exact congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w i) (e.symm_apply_apply x)⟩, rfl⟩
  have hunit' : IsUnit ((μ : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) - T) := by
    simpa [S] using hunit.neg
  rw [mem_spectrum_real_iff_complex, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  exact hμ hunit'

/-- **Strong-convergence finite-section spectral inclusion**: if $T$ is self-adjoint on
`ℓ²(ℕ, ℂ)` and $\Lambda \subseteq \mathbb{R}$ is a nonempty compact (closed and bounded) set
such that $\mathrm{hausdorffDist}(\sigma_{\mathbb{R}}(P_{2(n+1)} T P_{2(n+1)}), \Lambda) \to 0$,
then $\sigma_{\mathbb{R}}(T) \subseteq \Lambda$. -/
theorem spectrum_real_sub_of_tendsto_hausdorffDist {T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)}
    (hT : IsSelfAdjoint T) {Λ : Set ℝ} (hΛ : IsClosed Λ) (hΛ_ne : Λ.Nonempty)
    (hΛ_bdd : Bornology.IsBounded Λ)
    (hlim : Tendsto
      (fun n : ℕ ↦ Metric.hausdorffDist (spectrum ℝ (truncSection T (2 * (n + 1)))) Λ)
      atTop (𝓝 0)) :
    spectrum ℝ T ⊆ Λ := by
  intro μ hμ
  rw [← hΛ.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨v, hv_ne, hv_approx⟩ :=
    exists_norm_sub_lt_of_mem_spectrum_real' hT hμ (δ := ε / 4) (by positivity)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hmono : Monotone (fun n : ℕ ↦ 2 * (n + 1)) := fun a b h ↦ by dsimp only; omega
  have hcof : ∀ b : ℕ, ∃ n : ℕ, b ≤ 2 * (n + 1) := fun b ↦ ⟨b, by omega⟩
  have hPv : Tendsto (fun n : ℕ ↦ truncProjection (2 * (n + 1)) v) atTop (𝓝 v) :=
    (tendsto_truncProjection v).comp (tendsto_atTop_atTop_of_monotone hmono hcof)
  have hTPv : Tendsto
      (fun n : ℕ ↦ truncProjection (2 * (n + 1)) (T (truncProjection (2 * (n + 1)) v)))
      atTop (𝓝 (T v)) := by
    have h1 : Tendsto (fun n : ℕ ↦ T (truncProjection (2 * (n + 1)) v) - T v) atTop (𝓝 0) := by
      simpa using ((T.continuous.tendsto v).comp hPv).sub_const (T v)
    have h1_norm : Tendsto (fun n : ℕ ↦ ‖T (truncProjection (2 * (n + 1)) v) - T v‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp h1
    have h2 : Tendsto (fun n : ℕ ↦
        truncProjection (2 * (n + 1)) (T (truncProjection (2 * (n + 1)) v)) -
          truncProjection (2 * (n + 1)) (T v)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h1_norm
      rw [← map_sub]
      exact (le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_truncProjection_le _))
    simpa using h2.add ((tendsto_truncProjection (T v)).comp
      (tendsto_atTop_atTop_of_monotone hmono hcof))
  have hres := hTPv.sub (hPv.const_smul (μ : ℂ))
  have hev_norm : ∀ᶠ n : ℕ in atTop, ‖v‖ / 2 ≤ ‖truncProjection (2 * (n + 1)) v‖ := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((continuous_norm.tendsto v).comp hPv)
      (‖v‖ / 2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 := hN n hn; dsimp only [Function.comp_apply] at h1
    rw [Real.dist_eq, abs_lt] at h1; linarith
  have hev_res : ∀ᶠ n : ℕ in atTop,
      ‖truncProjection (2 * (n + 1)) (T (truncProjection (2 * (n + 1)) v)) -
        (μ : ℂ) • truncProjection (2 * (n + 1)) v‖ < (ε / 2) * (‖v‖ / 2) := by
    have hTv_eq : ‖T v - (μ : ℂ) • v‖ = ‖(T - (μ : ℂ) • 1) v‖ := rfl
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((continuous_norm.tendsto _).comp hres)
      ((ε / 2) * (‖v‖ / 2) - ‖T v - (μ : ℂ) • v‖) (by linarith [hv_approx])
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 := hN n hn; dsimp only [Function.comp_apply] at h1
    rw [Real.dist_eq, abs_lt] at h1; linarith
  have hev_hd : ∀ᶠ n : ℕ in atTop,
      Metric.hausdorffDist (spectrum ℝ (truncSection T (2 * (n + 1)))) Λ < ε / 2 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at h1
  obtain ⟨n, hn_norm, hn_res, hn_hd⟩ := (hev_norm.and (hev_res.and hev_hd)).exists
  let m := 2 * (n + 1)
  let vn : EuclideanSpace ℂ (Fin m) := truncCutoff m v
  have hvn_norm : ‖vn‖ = ‖truncProjection m v‖ := by
    rw [truncProjection_def, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      (truncInclusion m).norm_map]
  have hvn_ne : vn ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hvn_norm; linarith
  have hvn_res : ‖(truncSection T m - (μ : ℂ) • 1) vn‖ < (ε / 2) * ‖vn‖ := by
    have heq : ‖(truncSection T m - (μ : ℂ) • 1) vn‖ =
        ‖truncProjection m (T (truncProjection m v)) - (μ : ℂ) • truncProjection m v‖ := by
      rw [← (truncInclusion m).norm_map]; congr 1; apply lp.ext; ext i
      rw [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, truncProjection_apply]
      by_cases hi : i < m
      · simp [hi, vn, truncSection_apply, truncProjection_def, truncCutoff_apply]
      · simp [hi, vn, truncProjection_def]
    rw [heq, hvn_norm]; nlinarith [hn_res, hn_norm]
  obtain ⟨μn, hμn_spec, hμn_dist⟩ :=
    (isSelfAdjoint_truncSection hT m).exists_mem_spectrum_real_mul_norm_le (l := μ) hvn_ne
  have hμn_specR : μn ∈ spectrum ℝ (truncSection T m) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμn_spec ⊢
    have hsmul : (μn : ℝ) • (1 : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) =
        (μn : ℂ) • 1 := by ext w i; rfl
    rwa [hsmul]
  have hμn_lt : |μn - μ| < ε / 2 :=
    (mul_lt_mul_iff_of_pos_right (norm_pos_iff.mpr hvn_ne)).mp (lt_of_le_of_lt hμn_dist hvn_res)
  have hfin : Metric.hausdorffEDist (spectrum ℝ (truncSection T m)) Λ ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨μn, hμn_specR⟩ hΛ_ne
      (spectrum.isCompact (truncSection T m)).isBounded hΛ_bdd
  obtain ⟨y, hy_mem, hy_dist⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt hμn_specR hn_hd hfin
  refine ⟨y, hy_mem, ?_⟩
  rw [Real.dist_eq] at hy_dist ⊢
  calc |μ - y| ≤ |μ - μn| + |μn - y| := abs_sub_le μ μn y
    _ = |μn - μ| + |μn - y| := by rw [abs_sub_comm]
    _ < ε / 2 + ε / 2 := add_lt_add hμn_lt hy_dist
    _ = ε := add_halves ε

end FiniteSectionLimit

/-! ### Theorem 6 and Theorem 7 -/

section TwoAngleSpectralRadius

private lemma isSelfAdjoint_oneShifted_add (ω θ : ℕ → ℝ) :
    IsSelfAdjoint (oneShiftedA ω + oneShiftedB θ) := by
  rw [isSelfAdjoint_iff, star_add, (isSelfAdjoint_oneShiftedA ω).star_eq,
    (isSelfAdjoint_oneShiftedB θ).star_eq]

private lemma essentialSpectrum_oneShifted_add_of_tendsto {ω θ : ℕ → ℝ} {ω₀ θ₀ : ℝ}
    (hω : Tendsto ω atTop (𝓝 ω₀)) (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hω₀ : ω₀ ∈ Set.Ioo 0 Real.pi) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) :
    essentialSpectrum ℂ (oneShiftedA ω + oneShiftedB θ) =
      Complex.ofReal ''
        (Set.Icc (-blockGapOuter ω₀ θ₀) (-blockGapInner ω₀ θ₀) ∪
          Set.Icc (blockGapInner ω₀ θ₀) (blockGapOuter ω₀ θ₀)) := by
  have hdecomp : oneShiftedA ω + oneShiftedB θ =
      blockToeplitzA ω₀ θ₀ + (oneShiftedA ω + oneShiftedB θ - blockToeplitzA ω₀ θ₀) := by abel
  rw [hdecomp, essentialSpectrum_add_of_isCompactOperator _
    (isCompactOperator_oneShifted_add_sub_blockToeplitzA hω hθ),
    essentialSpectrum_blockToeplitzA hω₀ hθ₀]

/-- For converging angles $\omega_j \to \omega_0 \in (0, \pi)$ and $\theta_j \to \theta_0 \in
(0, \pi)$, the bands $[-\lambda_2, -\lambda_1] \cup [\lambda_1, \lambda_2]$ lie inside
$\sigma_{\mathbb{R}}(A + B)$. -/
theorem blockGap_bands_subset_spectrum_real_oneShifted_add {ω θ : ℕ → ℝ} {ω₀ θ₀ : ℝ}
    (hω : Tendsto ω atTop (𝓝 ω₀)) (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hω₀ : ω₀ ∈ Set.Ioo 0 Real.pi) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) :
    Set.Icc (-blockGapOuter ω₀ θ₀) (-blockGapInner ω₀ θ₀) ∪
      Set.Icc (blockGapInner ω₀ θ₀) (blockGapOuter ω₀ θ₀) ⊆
      spectrum ℝ (oneShiftedA ω + oneShiftedB θ) := by
  intro μ hμ
  rw [mem_spectrum_real_iff_complex]
  apply essentialSpectrum_subset_spectrum
  rw [essentialSpectrum_oneShifted_add_of_tendsto hω hθ hω₀ hθ₀]
  exact ⟨μ, hμ, rfl⟩

/-- The real spectrum $\sigma_{\mathbb{R}}(A + B)$ of any one-shifted pair lies in $[-2, 2]$. -/
theorem spectrum_real_oneShifted_add_subset_Icc (ω θ : ℕ → ℝ) :
    spectrum ℝ (oneShiftedA ω + oneShiftedB θ) ⊆ Set.Icc (-2) 2 := by
  intro μ hμ
  have hle := spectrum.norm_le_norm_mul_of_mem (mem_spectrum_real_iff_complex.mp hμ)
  have h1 : ‖(1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))‖ ≤ 1 := norm_id_le
  have hnorm : ‖oneShiftedA ω + oneShiftedB θ‖ ≤ 2 :=
    (norm_add_le _ _).trans_eq (by rw [norm_oneShiftedA, norm_oneShiftedB]; norm_num)
  rw [Complex.norm_real, Real.norm_eq_abs] at hle
  exact abs_le.mp (by nlinarith [norm_nonneg (oneShiftedA ω + oneShiftedB θ)])

/-- Every point of $\Lambda = \sigma_{\mathbb{R}}(A + B) \cup \sigma_{\mathbb{R}}(T(\tilde{a}))$
differs from $\sigma_{\mathbb{R}}(A + B)$ by at most $\{\cos\theta_0 - \cos\omega_0\}$. -/
theorem twoAngleLimitSpectrum_diff_subset {ω θ : ℕ → ℝ} {ω₀ θ₀ : ℝ}
    (hω : Tendsto ω atTop (𝓝 ω₀)) (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hω₀ : ω₀ ∈ Set.Ioo 0 Real.pi) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) :
    twoAngleLimitSpectrum ω₀ θ₀ (oneShiftedA ω) (oneShiftedB θ) \
      spectrum ℝ (oneShiftedA ω + oneShiftedB θ) ⊆ {Real.cos θ₀ - Real.cos ω₀} := by
  rintro μ ⟨hμ_Λ, hμ_not⟩
  rcases hμ_Λ with hμ_AB | hμ_tilde
  · exact False.elim (hμ_not hμ_AB)
  · rw [mem_spectrum_real_blockToeplitzTildeA_iff hω₀ hθ₀] at hμ_tilde
    rcases hμ_tilde with hband | ⟨_, rfl⟩
    · exact False.elim
        (hμ_not (blockGap_bands_subset_spectrum_real_oneShifted_add hω hθ hω₀ hθ₀ hband))
    · exact Set.mem_singleton _

/-- When $\sin\theta_0 \le \sin\omega_0$, the two-angle limit set coincides with
$\sigma_{\mathbb{R}}(A + B)$. -/
theorem twoAngleLimitSpectrum_eq_spectrum_real_of_sin_le {ω θ : ℕ → ℝ} {ω₀ θ₀ : ℝ}
    (hω : Tendsto ω atTop (𝓝 ω₀)) (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hω₀ : ω₀ ∈ Set.Ioo 0 Real.pi) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hsin : Real.sin θ₀ ≤ Real.sin ω₀) :
    twoAngleLimitSpectrum ω₀ θ₀ (oneShiftedA ω) (oneShiftedB θ) =
      spectrum ℝ (oneShiftedA ω + oneShiftedB θ) := by
  rw [twoAngleLimitSpectrum_def, spectrum_real_blockToeplitzTildeA_of_sin_le hω₀ hθ₀ hsin]
  exact Set.union_eq_left.mpr
    (blockGap_bands_subset_spectrum_real_oneShifted_add hω hθ hω₀ hθ₀)

private lemma sqrt_mul_four_sub_le_of_abs_sq_sub_two_le {l₀ l : ℝ} (_hl : l ^ 2 ≤ 4)
    (hclose : |l₀ ^ 2 - 2| ≤ |l ^ 2 - 2|) :
    Real.sqrt (l ^ 2 * (4 - l ^ 2)) ≤ Real.sqrt (l₀ ^ 2 * (4 - l₀ ^ 2)) := by
  refine Real.sqrt_le_sqrt ?_
  have hsq : (l₀ ^ 2 - 2) ^ 2 ≤ (l ^ 2 - 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hclose 2
    rwa [sq_abs, sq_abs] at h1
  nlinarith

/-- **Theorem 6 (, first part)**: let $\Lambda = \sigma_{\mathbb{R}}(A + B) \cup
\sigma_{\mathbb{R}}(T(\tilde{a}))$ for converging angles $\omega_j \to \omega_0 \in (0, \pi)$
and $\theta_j \to \theta_0 \in (0, \pi)$. If $\lambda_0 \in \Lambda$ minimizes $|\lambda^2 - 2|$
on $\Lambda$ and $\lambda_0 \ne \cos\theta_0 - \cos\omega_0$, then
$$\varrho([A, B]) = \sqrt{\lambda_0^2(4 - \lambda_0^2)}.$$ -/
theorem spectralRadius_commutator_twoAngle_of_min_ne {ω θ : ℕ → ℝ} {ω₀ θ₀ l₀ : ℝ}
    (hω : Tendsto ω atTop (𝓝 ω₀)) (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hω₀ : ω₀ ∈ Set.Ioo 0 Real.pi) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hl₀_mem : l₀ ∈ twoAngleLimitSpectrum ω₀ θ₀ (oneShiftedA ω) (oneShiftedB θ))
    (hl₀_min : ∀ l ∈ twoAngleLimitSpectrum ω₀ θ₀ (oneShiftedA ω) (oneShiftedB θ),
      |l₀ ^ 2 - 2| ≤ |l ^ 2 - 2|)
    (hl₀_ne : l₀ ≠ Real.cos θ₀ - Real.cos ω₀) :
    opSpectralRadius (oneShiftedA ω * oneShiftedB θ - oneShiftedB θ * oneShiftedA ω) =
      Real.sqrt (l₀ ^ 2 * (4 - l₀ ^ 2)) := by
  have hl₀_AB : l₀ ∈ spectrum ℝ (oneShiftedA ω + oneShiftedB θ) := by
    by_contra hnot
    have h1 := twoAngleLimitSpectrum_diff_subset hω hθ hω₀ hθ₀ ⟨hl₀_mem, hnot⟩
    exact hl₀_ne (Set.mem_singleton_iff.mp h1)
  rw [spectralRadius_commutator_eq_sSup_lp' (isSelfAdjoint_oneShiftedA ω)
      (isSelfAdjoint_oneShiftedB θ) (oneShiftedA_mul_self ω) (oneShiftedB_mul_self θ)]
  refine le_antisymm (csSup_le ⟨_, ⟨l₀, hl₀_AB, rfl⟩⟩ ?_)
    (le_csSup ⟨Real.sqrt (l₀ ^ 2 * (4 - l₀ ^ 2)), ?_⟩ ⟨l₀, hl₀_AB, rfl⟩)
  · rintro _ ⟨l, hl, rfl⟩
    obtain ⟨hl1, hl2⟩ := spectrum_real_oneShifted_add_subset_Icc ω θ hl
    exact sqrt_mul_four_sub_le_of_abs_sq_sub_two_le (by nlinarith) (hl₀_min l (Or.inl hl))
  · rintro _ ⟨l, hl, rfl⟩
    obtain ⟨hl1, hl2⟩ := spectrum_real_oneShifted_add_subset_Icc ω θ hl
    exact sqrt_mul_four_sub_le_of_abs_sq_sub_two_le (by nlinarith) (hl₀_min l (Or.inl hl))

/-- **Theorem 6 (, second part)**: if $\lambda_0 = \cos\theta_0 - \cos\omega_0$
minimizes $|\lambda^2 - 2|$ on $\Lambda$ and $\lambda_* \in \Lambda \setminus
\{\cos\theta_0 - \cos\omega_0\}$ minimizes $|\lambda^2 - 2|$ on $\Lambda \setminus
\{\cos\theta_0 - \cos\omega_0\}$, then
$$\sqrt{\lambda_*^2(4 - \lambda_*^2)} \le \varrho([A, B]) \le
\sqrt{\lambda_0^2(4 - \lambda_0^2)}.$$ -/
theorem spectralRadius_commutator_twoAngle_bounds_of_min_eq {ω θ : ℕ → ℝ} {ω₀ θ₀ l₀ l_star : ℝ}
    (hω : Tendsto ω atTop (𝓝 ω₀)) (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hω₀ : ω₀ ∈ Set.Ioo 0 Real.pi) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hl₀_min : ∀ l ∈ twoAngleLimitSpectrum ω₀ θ₀ (oneShiftedA ω) (oneShiftedB θ),
      |l₀ ^ 2 - 2| ≤ |l ^ 2 - 2|)
    (hl_star_mem : l_star ∈
      twoAngleLimitSpectrum ω₀ θ₀ (oneShiftedA ω) (oneShiftedB θ) \ {Real.cos θ₀ - Real.cos ω₀})
    (_hl_star_min : ∀ l ∈
      twoAngleLimitSpectrum ω₀ θ₀ (oneShiftedA ω) (oneShiftedB θ) \ {Real.cos θ₀ - Real.cos ω₀},
      |l_star ^ 2 - 2| ≤ |l ^ 2 - 2|) :
    Real.sqrt (l_star ^ 2 * (4 - l_star ^ 2)) ≤
        opSpectralRadius (oneShiftedA ω * oneShiftedB θ - oneShiftedB θ * oneShiftedA ω) ∧
      opSpectralRadius (oneShiftedA ω * oneShiftedB θ - oneShiftedB θ * oneShiftedA ω) ≤
        Real.sqrt (l₀ ^ 2 * (4 - l₀ ^ 2)) := by
  have hl_star_AB : l_star ∈ spectrum ℝ (oneShiftedA ω + oneShiftedB θ) := by
    by_contra hnot
    have h1 := twoAngleLimitSpectrum_diff_subset hω hθ hω₀ hθ₀ ⟨hl_star_mem.1, hnot⟩
    exact hl_star_mem.2 h1
  rw [spectralRadius_commutator_eq_sSup_lp' (isSelfAdjoint_oneShiftedA ω)
      (isSelfAdjoint_oneShiftedB θ) (oneShiftedA_mul_self ω) (oneShiftedB_mul_self θ)]
  have hbdd : BddAbove ((fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) ''
      spectrum ℝ (oneShiftedA ω + oneShiftedB θ)) :=
    ⟨Real.sqrt (l₀ ^ 2 * (4 - l₀ ^ 2)), by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨hl1, hl2⟩ := spectrum_real_oneShifted_add_subset_Icc ω θ hl
      exact sqrt_mul_four_sub_le_of_abs_sq_sub_two_le (by nlinarith) (hl₀_min l (Or.inl hl))⟩
  refine ⟨le_csSup hbdd ⟨l_star, hl_star_AB, rfl⟩,
    csSup_le ⟨_, ⟨l_star, hl_star_AB, rfl⟩⟩ ?_⟩
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨hl1, hl2⟩ := spectrum_real_oneShifted_add_subset_Icc ω θ hl
  exact sqrt_mul_four_sub_le_of_abs_sq_sub_two_le (by nlinarith) (hl₀_min l (Or.inl hl))

/-- **Section 4 Remark (line 794)**: for $\omega_0, \theta_0 \in (0, \pi)$,
$$\sqrt{2} \in (\lambda_2, 2) \iff \theta_0 + \omega_0 \in (0, \pi/2) \cup (3\pi/2, 2\pi).$$ -/
theorem sqrt_two_mem_Ioo_blockGapOuter_two_iff {ω₀ θ₀ : ℝ}
    (hω₀ : ω₀ ∈ Set.Ioo 0 Real.pi) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) :
    Real.sqrt 2 ∈ Set.Ioo (blockGapOuter ω₀ θ₀) 2 ↔
      θ₀ + ω₀ ∈ Set.Ioo 0 (Real.pi / 2) ∪ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi) := by
  have hlt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [Set.mem_Ioo, and_iff_left hlt2, blockGapOuter_eq_two_abs_sin]
  have hsum_pos : 0 < θ₀ + ω₀ := by linarith [hω₀.1, hθ₀.1]
  have hsum_lt : θ₀ + ω₀ < 2 * Real.pi := by linarith [hω₀.2, hθ₀.2]
  have hsin_pos : 0 < Real.sin ((θ₀ + ω₀) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [abs_of_pos hsin_pos]
  simp only [Set.mem_union, Set.mem_Ioo, hsum_pos, hsum_lt, true_and, and_true]
  constructor
  · intro hlt
    by_contra! hmid
    have hge : Real.sin (Real.pi / 4) ≤ Real.sin ((θ₀ + ω₀) / 2) := by
      by_cases hhalf : (θ₀ + ω₀) / 2 ≤ Real.pi / 2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhalf
          (by linarith [hmid.1])
      · rw [← Real.sin_pi_sub ((θ₀ + ω₀) / 2)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith) (by linarith [hmid.2])
    rw [Real.sin_pi_div_four] at hge
    linarith
  · rintro (hlo | hhi)
    · have hlt : Real.sin ((θ₀ + ω₀) / 2) < Real.sin (Real.pi / 4) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) (by linarith)
      rw [Real.sin_pi_div_four] at hlt
      linarith
    · have hlt : Real.sin ((θ₀ + ω₀) / 2) < Real.sin (Real.pi / 4) := by
        rw [← Real.sin_pi_sub ((θ₀ + ω₀) / 2)]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) (by linarith)
      rw [Real.sin_pi_div_four] at hlt
      linarith

/-- **Section 4 Remark (line 795, repaired)**: for $\omega_0, \theta_0 \in (0, \pi)$,
$$\sqrt{2} \in (0, \lambda_1) \iff \theta_0 - \omega_0 \in (-\pi, -\pi/2) \cup (\pi/2, \pi).$$ -/
theorem sqrt_two_mem_Ioo_zero_blockGapInner_iff {ω₀ θ₀ : ℝ}
    (hω₀ : ω₀ ∈ Set.Ioo 0 Real.pi) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) :
    Real.sqrt 2 ∈ Set.Ioo 0 (blockGapInner ω₀ θ₀) ↔
      θ₀ - ω₀ ∈ Set.Ioo (-Real.pi) (-Real.pi / 2) ∪ Set.Ioo (Real.pi / 2) Real.pi := by
  rw [Set.mem_Ioo, and_iff_right (Real.sqrt_pos.mpr (by norm_num)), blockGapInner_eq_two_abs_sin]
  have hdiff_gt : -Real.pi < θ₀ - ω₀ := by linarith [hω₀.2, hθ₀.1]
  have hdiff_lt : θ₀ - ω₀ < Real.pi := by linarith [hω₀.1, hθ₀.2]
  simp only [Set.mem_union, Set.mem_Ioo, hdiff_gt, hdiff_lt, true_and, and_true]
  constructor
  · intro hlt
    by_contra! hmid
    have habs_le : |(θ₀ - ω₀) / 2| ≤ Real.pi / 4 := abs_le.mpr ⟨by linarith [hmid.1],
      by linarith [hmid.2]⟩
    have hsin_abs : |Real.sin ((θ₀ - ω₀) / 2)| ≤ Real.sin (Real.pi / 4) := by
      rcases le_or_gt 0 ((θ₀ - ω₀) / 2) with hnonneg | hneg
      · rw [abs_of_nonneg hnonneg] at habs_le
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnonneg (by linarith))]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) habs_le
      · rw [abs_of_neg hneg] at habs_le
        rw [abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith)), ← Real.sin_neg]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) habs_le
    rw [Real.sin_pi_div_four] at hsin_abs
    linarith
  · rintro (hlo | hhi)
    · have hneg : (θ₀ - ω₀) / 2 < 0 := by linarith [Real.pi_pos]
      rw [abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith))]
      have hlt : Real.sin (Real.pi / 4) < Real.sin (-((θ₀ - ω₀) / 2)) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
          (by linarith)
      rw [Real.sin_neg, Real.sin_pi_div_four] at hlt
      linarith
    · have hpos : 0 < (θ₀ - ω₀) / 2 := by linarith [Real.pi_pos]
      rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith))]
      have hlt : Real.sin (Real.pi / 4) < Real.sin ((θ₀ - ω₀) / 2) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
          (by linarith)
      rw [Real.sin_pi_div_four] at hlt
      linarith

/-- Counterexample to the literal equivalence on line 795 of `arXiv:2601.09392v3`: at
$\omega_0 = \theta_0 = \pi/2$, $\theta_0 - \omega_0 = 0 \in (-\pi/2, \pi/2)$ yet
$\lambda_1 = 0$, so $\sqrt{2} \notin (0, \lambda_1)$. -/
theorem not_sqrt_two_mem_Ioo_zero_blockGapInner_pi_div_two :
    Real.pi / 2 - Real.pi / 2 ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      Real.sqrt 2 ∉ Set.Ioo (0 : ℝ) (blockGapInner (Real.pi / 2) (Real.pi / 2)) := by
  refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, fun h ↦ ?_⟩
  rw [blockGapInner_def, sub_self, sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_zero,
    Set.mem_Ioo] at h
  linarith [h.1, h.2]

/-- **Theorem 7 (, part (a))**: if $\sqrt{2} \in (\lambda_2, 2)$ and
$\lambda_0 \in \Lambda$ minimizes $|\lambda^2 - 2|$ on $\Lambda$, then
$$\varrho([A, B]) = \sqrt{\lambda_0^2(4 - \lambda_0^2)}.$$ -/
theorem spectralRadius_commutator_twoAngle_of_sqrt_two_gt_blockGapOuter {ω θ : ℕ → ℝ}
    {ω₀ θ₀ l₀ : ℝ}
    (hω : Tendsto ω atTop (𝓝 ω₀)) (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hω₀ : ω₀ ∈ Set.Ioo 0 Real.pi) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hgt : Real.sqrt 2 ∈ Set.Ioo (blockGapOuter ω₀ θ₀) 2)
    (hl₀_mem : l₀ ∈ twoAngleLimitSpectrum ω₀ θ₀ (oneShiftedA ω) (oneShiftedB θ))
    (hl₀_min : ∀ l ∈ twoAngleLimitSpectrum ω₀ θ₀ (oneShiftedA ω) (oneShiftedB θ),
      |l₀ ^ 2 - 2| ≤ |l ^ 2 - 2|) :
    opSpectralRadius (oneShiftedA ω * oneShiftedB θ - oneShiftedB θ * oneShiftedA ω) =
      Real.sqrt (l₀ ^ 2 * (4 - l₀ ^ 2)) := by
  refine spectralRadius_commutator_twoAngle_of_min_ne hω hθ hω₀ hθ₀ hl₀_mem hl₀_min ?_
  intro heq
  subst heq
  have hl₂_mem : blockGapOuter ω₀ θ₀ ∈
      twoAngleLimitSpectrum ω₀ θ₀ (oneShiftedA ω) (oneShiftedB θ) :=
    Or.inl (blockGap_bands_subset_spectrum_real_oneShifted_add hω hθ hω₀ hθ₀
      (Or.inr ⟨blockGapInner_lt_blockGapOuter hω₀ hθ₀ |>.le, le_rfl⟩))
  have hmin := hl₀_min (blockGapOuter ω₀ θ₀) hl₂_mem
  have hc_le : (Real.cos θ₀ - Real.cos ω₀) ^ 2 ≤ blockGapOuter ω₀ θ₀ ^ 2 := by
    rw [blockGapOuter_sq]; linarith [sq_nonneg (Real.sin θ₀ + Real.sin ω₀)]
  have hl₂_sq_lt2 : blockGapOuter ω₀ θ₀ ^ 2 < 2 := by
    calc
      blockGapOuter ω₀ θ₀ ^ 2 < Real.sqrt 2 ^ 2 :=
        pow_lt_pow_left₀ hgt.1 (blockGapOuter_nonneg ω₀ θ₀) two_ne_zero
      _ = 2 := Real.sq_sqrt (by norm_num)
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith), blockGapOuter_sq] at hmin
  have hsin_sum0 : Real.sin θ₀ + Real.sin ω₀ = 0 :=
    sq_eq_zero_iff.mp (by linarith [sq_nonneg (Real.sin θ₀ + Real.sin ω₀)])
  linarith [Real.sin_pos_of_pos_of_lt_pi hω₀.1 hω₀.2, Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2]

/-- **Theorem 7 (, part (b))**: if $\sqrt{2} \in [\lambda_1, \lambda_2]$, then
$$\varrho([A, B]) = 2.$$ -/
theorem spectralRadius_commutator_twoAngle_of_sqrt_two_mem_Icc {ω θ : ℕ → ℝ} {ω₀ θ₀ : ℝ}
    (hω : Tendsto ω atTop (𝓝 ω₀)) (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hω₀ : ω₀ ∈ Set.Ioo 0 Real.pi) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hmem : Real.sqrt 2 ∈ Set.Icc (blockGapInner ω₀ θ₀) (blockGapOuter ω₀ θ₀)) :
    opSpectralRadius (oneShiftedA ω * oneShiftedB θ - oneShiftedB θ * oneShiftedA ω) = 2 := by
  have hsqrt2_AB : Real.sqrt 2 ∈ spectrum ℝ (oneShiftedA ω + oneShiftedB θ) :=
    blockGap_bands_subset_spectrum_real_oneShifted_add hω hθ hω₀ hθ₀ (Or.inr hmem)
  rw [spectralRadius_commutator_eq_sSup_lp' (isSelfAdjoint_oneShiftedA ω)
      (isSelfAdjoint_oneShiftedB θ) (oneShiftedA_mul_self ω) (oneShiftedB_mul_self θ)]
  refine le_antisymm (csSup_le ⟨_, ⟨Real.sqrt 2, hsqrt2_AB, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨l, _, rfl⟩
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (l ^ 2 - 2)]⟩
  · have hval : Real.sqrt (Real.sqrt 2 ^ 2 * (4 - Real.sqrt 2 ^ 2)) = 2 := by
      rw [Real.sq_sqrt (by norm_num), show (2 : ℝ) * (4 - 2) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [← hval]
    exact le_csSup ⟨2, by rintro _ ⟨l, _, rfl⟩; exact Real.sqrt_le_iff.mpr ⟨by norm_num,
      by nlinarith [sq_nonneg (l ^ 2 - 2)]⟩⟩ ⟨Real.sqrt 2, hsqrt2_AB, rfl⟩

/-- **Theorem 7 (, part (c))**: if $\sqrt{2} \in (0, \lambda_1)$, then
$$\sqrt{\lambda_1^2(4 - \lambda_1^2)} \le \varrho([A, B]) \le 2.$$ -/
theorem spectralRadius_commutator_twoAngle_bounds_of_sqrt_two_lt_blockGapInner {ω θ : ℕ → ℝ}
    {ω₀ θ₀ : ℝ}
    (hω : Tendsto ω atTop (𝓝 ω₀)) (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hω₀ : ω₀ ∈ Set.Ioo 0 Real.pi) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (_hlt : Real.sqrt 2 ∈ Set.Ioo 0 (blockGapInner ω₀ θ₀)) :
    Real.sqrt (blockGapInner ω₀ θ₀ ^ 2 * (4 - blockGapInner ω₀ θ₀ ^ 2)) ≤
        opSpectralRadius (oneShiftedA ω * oneShiftedB θ - oneShiftedB θ * oneShiftedA ω) ∧
      opSpectralRadius (oneShiftedA ω * oneShiftedB θ - oneShiftedB θ * oneShiftedA ω) ≤ 2 := by
  have hl₁_AB : blockGapInner ω₀ θ₀ ∈ spectrum ℝ (oneShiftedA ω + oneShiftedB θ) :=
    blockGap_bands_subset_spectrum_real_oneShifted_add hω hθ hω₀ hθ₀
      (Or.inr ⟨le_rfl, (blockGapInner_lt_blockGapOuter hω₀ hθ₀).le⟩)
  rw [spectralRadius_commutator_eq_sSup_lp' (isSelfAdjoint_oneShiftedA ω)
      (isSelfAdjoint_oneShiftedB θ) (oneShiftedA_mul_self ω) (oneShiftedB_mul_self θ)]
  have hbdd : BddAbove ((fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) ''
      spectrum ℝ (oneShiftedA ω + oneShiftedB θ)) :=
    ⟨2, by rintro _ ⟨l, _, rfl⟩; exact Real.sqrt_le_iff.mpr ⟨by norm_num,
      by nlinarith [sq_nonneg (l ^ 2 - 2)]⟩⟩
  refine ⟨le_csSup hbdd ⟨blockGapInner ω₀ θ₀, hl₁_AB, rfl⟩,
    csSup_le ⟨_, ⟨blockGapInner ω₀ θ₀, hl₁_AB, rfl⟩⟩ ?_⟩
  rintro _ ⟨l, _, rfl⟩
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (l ^ 2 - 2)]⟩

end TwoAngleSpectralRadius

/-! ### Equation (8): Two-angle finite-section Hausdorff convergence -/

section TwoAngleFiniteSectionConvergence

private noncomputable def hardySwapEquiv :
    WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) ≃ₗᵢ[ℂ]
      WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) where
  toFun p := WithLp.toLp 2 (p.snd, p.fst)
  invFun p := WithLp.toLp 2 (p.snd, p.fst)
  left_inv _ := WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  right_inv _ := WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  map_smul' _ _ := WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  norm_map' p := by
    change ‖WithLp.toLp 2 (p.snd, p.fst)‖ = ‖p‖
    have hsq : ‖WithLp.toLp 2 (p.snd, p.fst)‖ ^ 2 = ‖p‖ ^ 2 := by
      simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg p), hsq]

private noncomputable def swapOddEvenIsometry : ℓ²(ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ) :=
  hardyBlockIsometry.symm.trans (hardySwapEquiv.trans hardyBlockIsometry)

private lemma swapOddEvenIsometry_apply_even (y : ℓ²(ℕ, ℂ)) (k : ℕ) :
    swapOddEvenIsometry y (2 * k) = y (2 * k + 1) := by
  simp [swapOddEvenIsometry, hardyBlockIsometry_apply_even, hardySwapEquiv,
    hardyBlockIsometry_symm_apply_snd, oddSubseq_apply]

private lemma swapOddEvenIsometry_apply_odd (y : ℓ²(ℕ, ℂ)) (k : ℕ) :
    swapOddEvenIsometry y (2 * k + 1) = y (2 * k) := by
  simp [swapOddEvenIsometry, hardyBlockIsometry_apply_odd, hardySwapEquiv,
    hardyBlockIsometry_symm_apply_fst, evenSubseq_apply]

private lemma swapOddEvenIsometry_symm_apply (y : ℓ²(ℕ, ℂ)) :
    swapOddEvenIsometry.symm y = swapOddEvenIsometry y := by
  have hsymm : hardySwapEquiv.symm (hardyBlockIsometry.symm y) =
      hardySwapEquiv (hardyBlockIsometry.symm y) := rfl
  apply lp.ext; ext i
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i <;> simp [swapOddEvenIsometry, hsymm]

private noncomputable def swappedBlockToeplitzTildeA (ω₀ θ₀ : ℝ) :
    ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  swapOddEvenIsometry.conjStarAlgEquiv (blockToeplitzTildeA ω₀ θ₀)

private lemma isSelfAdjoint_swappedBlockToeplitzTildeA (ω₀ θ₀ : ℝ) :
    IsSelfAdjoint (swappedBlockToeplitzTildeA ω₀ θ₀) := by
  rw [swappedBlockToeplitzTildeA, isSelfAdjoint_iff']
  refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  calc
    ⟪swapOddEvenIsometry ((blockToeplitzTildeA ω₀ θ₀) (swapOddEvenIsometry.symm x)), y⟫_ℂ =
        ⟪swapOddEvenIsometry ((blockToeplitzTildeA ω₀ θ₀) (swapOddEvenIsometry.symm x)),
          swapOddEvenIsometry (swapOddEvenIsometry.symm y)⟫_ℂ := by
      rw [swapOddEvenIsometry.apply_symm_apply]
    _ = ⟪(blockToeplitzTildeA ω₀ θ₀) (swapOddEvenIsometry.symm x),
          swapOddEvenIsometry.symm y⟫_ℂ :=
      swapOddEvenIsometry.inner_map_map _ _
    _ = ⟪swapOddEvenIsometry.symm x,
          (blockToeplitzTildeA ω₀ θ₀) (swapOddEvenIsometry.symm y)⟫_ℂ := by
      rw [← adjoint_inner_left,
        (isSelfAdjoint_iff'.mp (isSelfAdjoint_blockToeplitzTildeA ω₀ θ₀))]
    _ = ⟪swapOddEvenIsometry (swapOddEvenIsometry.symm x),
          swapOddEvenIsometry ((blockToeplitzTildeA ω₀ θ₀) (swapOddEvenIsometry.symm y))⟫_ℂ :=
      (swapOddEvenIsometry.inner_map_map _ _).symm
    _ = ⟪x, swapOddEvenIsometry ((blockToeplitzTildeA ω₀ θ₀) (swapOddEvenIsometry.symm y))⟫_ℂ := by
      rw [swapOddEvenIsometry.apply_symm_apply]

private lemma spectrum_real_swappedBlockToeplitzTildeA (ω₀ θ₀ : ℝ) :
    spectrum ℝ (swappedBlockToeplitzTildeA ω₀ θ₀) =
      spectrum ℝ (blockToeplitzTildeA ω₀ θ₀) := by
  ext μ
  rw [mem_spectrum_real_iff_complex, mem_spectrum_real_iff_complex,
    swappedBlockToeplitzTildeA, AlgEquiv.spectrum_eq swapOddEvenIsometry.conjStarAlgEquiv]

private lemma swappedBlockToeplitzTildeA_apply_zero (ω₀ θ₀ : ℝ) (y : ℓ²(ℕ, ℂ)) :
    swappedBlockToeplitzTildeA ω₀ θ₀ y 0 =
      (Real.cos θ₀ - Real.cos ω₀ : ℂ) * y 0 + (Real.sin ω₀ : ℂ) * y 1 := by
  have h0 : swappedBlockToeplitzTildeA ω₀ θ₀ y 0 =
      swappedBlockToeplitzTildeA ω₀ θ₀ y (2 * 0) := rfl
  have he0 := swapOddEvenIsometry_apply_even y 0
  rw [mul_zero] at he0
  have ho0 := swapOddEvenIsometry_apply_odd y 0
  rw [mul_zero, zero_add] at ho0
  rw [h0, swappedBlockToeplitzTildeA, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    swapOddEvenIsometry_apply_even, swapOddEvenIsometry_symm_apply,
    blockToeplitzTildeA_apply_one, he0, ho0]
  ring

private lemma swappedBlockToeplitzTildeA_apply_even_succ (ω₀ θ₀ : ℝ) (y : ℓ²(ℕ, ℂ)) (r : ℕ) :
    swappedBlockToeplitzTildeA ω₀ θ₀ y (2 * (r + 1)) =
      (Real.sin θ₀ : ℂ) * y (2 * r + 1) +
        (Real.cos θ₀ - Real.cos ω₀ : ℂ) * y (2 * r + 2) +
        (Real.sin ω₀ : ℂ) * y (2 * r + 3) := by
  have he1 := swapOddEvenIsometry_apply_even y (r + 1)
  rw [show 2 * (r + 1) = 2 * r + 2 by omega, show 2 * r + 2 + 1 = 2 * r + 3 by omega] at he1
  have ho1 := swapOddEvenIsometry_apply_odd y (r + 1)
  rw [show 2 * (r + 1) + 1 = 2 * r + 3 by omega, show 2 * (r + 1) = 2 * r + 2 by omega] at ho1
  rw [swappedBlockToeplitzTildeA, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    swapOddEvenIsometry_apply_even, swapOddEvenIsometry_symm_apply,
    blockToeplitzTildeA_apply_odd_succ, swapOddEvenIsometry_apply_even, he1, ho1]
  ring

private lemma swappedBlockToeplitzTildeA_apply_odd (ω₀ θ₀ : ℝ) (y : ℓ²(ℕ, ℂ)) (k : ℕ) :
    swappedBlockToeplitzTildeA ω₀ θ₀ y (2 * k + 1) =
      (Real.sin ω₀ : ℂ) * y (2 * k) +
        (Real.cos ω₀ - Real.cos θ₀ : ℂ) * y (2 * k + 1) +
        (Real.sin θ₀ : ℂ) * y (2 * k + 2) := by
  have ho1 := swapOddEvenIsometry_apply_odd y (k + 1)
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, show 2 * (k + 1) = 2 * k + 2 by omega] at ho1
  rw [swappedBlockToeplitzTildeA, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    swapOddEvenIsometry_apply_odd, swapOddEvenIsometry_symm_apply,
    blockToeplitzTildeA_apply_even, swapOddEvenIsometry_apply_even,
    swapOddEvenIsometry_apply_odd, ho1]
  ring

private lemma revSectionEquiv_conj_truncSection_blockToeplitzA (ω₀ θ₀ : ℝ) (n : ℕ) :
    (revSectionEquiv (2 * n)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      truncSection (blockToeplitzA ω₀ θ₀) (2 * n) ∘L
      (revSectionEquiv (2 * n)).toContinuousLinearEquiv.toContinuousLinearMap =
    truncSection (swappedBlockToeplitzTildeA ω₀ θ₀) (2 * n) := by
  ext x j
  have hlhs : ((revSectionEquiv (2 * n)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      truncSection (blockToeplitzA ω₀ θ₀) (2 * n) ∘L
      (revSectionEquiv (2 * n)).toContinuousLinearEquiv.toContinuousLinearMap) x j =
    blockToeplitzA ω₀ θ₀ (truncInclusion (2 * n) (revSectionEquiv (2 * n) x))
      (2 * n - 1 - j.1) := by
    simp [comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv, revSectionEquiv_apply,
      truncSection_apply]
  rw [hlhs, truncSection_apply]
  obtain ⟨k, hj_eq | hj_eq⟩ := Nat.even_or_odd' j.1
  · have hk_lt : k < n := by have := j.2; omega
    have hrev : 2 * n - 1 - j.1 = 2 * (n - 1 - k) + 1 := by omega
    rw [hrev, blockToeplitzA_apply_odd]
    rcases k with _ | r
    · rw [hj_eq, mul_zero, swappedBlockToeplitzTildeA_apply_zero]
      have h1 : 2 * (n - 1 - 0) < 2 * n := by omega
      have h2 : 2 * (n - 1 - 0) + 1 < 2 * n := by omega
      have h3 : ¬ (2 * (n - 1 - 0) + 2 < 2 * n) := by omega
      rw [truncInclusion_apply, dite_eq_left h1, truncInclusion_apply, dite_eq_left h2,
        truncInclusion_apply, dite_eq_right h3, truncInclusion_apply,
        dite_eq_left (by omega : 0 < 2 * n), truncInclusion_apply,
        dite_eq_left (by omega : 1 < 2 * n), revSectionEquiv_apply, revSectionEquiv_apply]
      have hx1 : x ⟨2 * n - 1 - 2 * (n - 1 - 0), by omega⟩ = x ⟨1, by omega⟩ :=
        congrArg x (Fin.ext (by dsimp; omega))
      have hx0 : x ⟨2 * n - 1 - (2 * (n - 1 - 0) + 1), by omega⟩ = x ⟨0, by omega⟩ :=
        congrArg x (Fin.ext (by dsimp; omega))
      rw [hx1, hx0]
      ring
    · rw [hj_eq, swappedBlockToeplitzTildeA_apply_even_succ]
      have h1 : 2 * (n - 1 - (r + 1)) < 2 * n := by omega
      have h2 : 2 * (n - 1 - (r + 1)) + 1 < 2 * n := by omega
      have h3 : 2 * (n - 1 - (r + 1)) + 2 < 2 * n := by omega
      rw [truncInclusion_apply, dite_eq_left h1, truncInclusion_apply, dite_eq_left h2,
        truncInclusion_apply, dite_eq_left h3,
        truncInclusion_apply, dite_eq_left (by omega : 2 * r + 1 < 2 * n),
        truncInclusion_apply, dite_eq_left (by omega : 2 * r + 2 < 2 * n),
        truncInclusion_apply, dite_eq_left (by omega : 2 * r + 3 < 2 * n),
        revSectionEquiv_apply, revSectionEquiv_apply, revSectionEquiv_apply]
      have hx1 : x ⟨2 * n - 1 - 2 * (n - 1 - (r + 1)), by omega⟩ = x ⟨2 * r + 3, by omega⟩ :=
        congrArg x (Fin.ext (by dsimp; omega))
      have hx2 : x ⟨2 * n - 1 - (2 * (n - 1 - (r + 1)) + 1), by omega⟩ =
          x ⟨2 * r + 2, by omega⟩ := congrArg x (Fin.ext (by dsimp; omega))
      have hx3 : x ⟨2 * n - 1 - (2 * (n - 1 - (r + 1)) + 2), by omega⟩ =
          x ⟨2 * r + 1, by omega⟩ := congrArg x (Fin.ext (by dsimp; omega))
      rw [hx1, hx2, hx3]
      ring
  · have hk_lt : k < n := by have := j.2; omega
    have hrev : 2 * n - 1 - j.1 = 2 * (n - 1 - k) := by omega
    rw [hrev, hj_eq, swappedBlockToeplitzTildeA_apply_odd]
    rcases hmk : n - 1 - k with _ | m
    · rw [mul_zero, blockToeplitzA_apply_zero]
      have h1 : 2 * k < 2 * n := by omega
      have h2 : 2 * k + 1 < 2 * n := by omega
      have h3 : ¬ (2 * k + 2 < 2 * n) := by omega
      rw [truncInclusion_apply, dite_eq_left (by omega : 0 < 2 * n),
        truncInclusion_apply, dite_eq_left (by omega : 1 < 2 * n),
        truncInclusion_apply, dite_eq_left h1, truncInclusion_apply, dite_eq_left h2,
        truncInclusion_apply, dite_eq_right h3, revSectionEquiv_apply, revSectionEquiv_apply]
      have hx1 : x ⟨2 * n - 1 - 0, by omega⟩ = x ⟨2 * k + 1, by omega⟩ :=
        congrArg x (Fin.ext (by dsimp; omega))
      have hx2 : x ⟨2 * n - 1 - 1, by omega⟩ = x ⟨2 * k, by omega⟩ :=
        congrArg x (Fin.ext (by dsimp; omega))
      rw [hx1, hx2]
      ring
    · rw [blockToeplitzA_apply_even_succ]
      have h1 : 2 * m + 1 < 2 * n := by omega
      have h2 : 2 * m + 2 < 2 * n := by omega
      have h3 : 2 * m + 3 < 2 * n := by omega
      rw [truncInclusion_apply, dite_eq_left h1, truncInclusion_apply, dite_eq_left h2,
        truncInclusion_apply, dite_eq_left h3,
        truncInclusion_apply, dite_eq_left (by omega : 2 * k < 2 * n),
        truncInclusion_apply, dite_eq_left (by omega : 2 * k + 1 < 2 * n),
        truncInclusion_apply, dite_eq_left (by omega : 2 * k + 2 < 2 * n),
        revSectionEquiv_apply, revSectionEquiv_apply, revSectionEquiv_apply]
      have hx1 : x ⟨2 * n - 1 - (2 * m + 1), by omega⟩ = x ⟨2 * k + 2, by omega⟩ :=
        congrArg x (Fin.ext (by dsimp; omega))
      have hx2 : x ⟨2 * n - 1 - (2 * m + 2), by omega⟩ = x ⟨2 * k + 1, by omega⟩ :=
        congrArg x (Fin.ext (by dsimp; omega))
      have hx3 : x ⟨2 * n - 1 - (2 * m + 3), by omega⟩ = x ⟨2 * k, by omega⟩ :=
        congrArg x (Fin.ext (by dsimp; omega))
      rw [hx1, hx2, hx3]
      ring

private lemma blockToeplitzA_truncInclusion_at_even_n (ω₀ θ₀ : ℝ) (n : ℕ) (hn : 0 < 2 * n)
    (x : EuclideanSpace ℂ (Fin (2 * n))) :
    blockToeplitzA ω₀ θ₀ (truncInclusion (2 * n) x) (2 * n) =
      (Real.sin θ₀ : ℂ) * revSectionEquiv (2 * n) x ⟨0, hn⟩ := by
  have happly := blockToeplitzA_apply_even_succ ω₀ θ₀ (truncInclusion (2 * n) x) (n - 1)
  rw [show 2 * ((n - 1) + 1) = 2 * n by omega] at happly
  rw [happly]
  have h1 : 2 * (n - 1) + 1 < 2 * n := by omega
  have h2 : ¬ (2 * (n - 1) + 2 < 2 * n) := by omega
  have h3 : ¬ (2 * (n - 1) + 3 < 2 * n) := by omega
  rw [truncInclusion_apply, dite_eq_left h1, truncInclusion_apply, dite_eq_right h2,
    truncInclusion_apply, dite_eq_right h3, revSectionEquiv_apply]
  have hx : x ⟨2 * (n - 1) + 1, h1⟩ = x ⟨2 * n - 1 - 0, by omega⟩ :=
    congrArg x (Fin.ext (by dsimp; omega))
  rw [hx]
  ring

private lemma blockToeplitzA_truncInclusion_gt_n (ω₀ θ₀ : ℝ) (n : ℕ)
    (x : EuclideanSpace ℂ (Fin n)) (i : ℕ) (hi : n < i) :
    blockToeplitzA ω₀ θ₀ (truncInclusion n x) i = 0 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    rw [blockToeplitzA_apply_even_succ]
    rw [truncInclusion_apply, dite_eq_right (by omega : ¬ (2 * r + 1 < n)),
      truncInclusion_apply, dite_eq_right (by omega : ¬ (2 * r + 2 < n)),
      truncInclusion_apply, dite_eq_right (by omega : ¬ (2 * r + 3 < n))]
    ring
  · rw [blockToeplitzA_apply_odd]
    rw [truncInclusion_apply, dite_eq_right (by omega : ¬ (2 * k < n)),
      truncInclusion_apply, dite_eq_right (by omega : ¬ (2 * k + 1 < n)),
      truncInclusion_apply, dite_eq_right (by omega : ¬ (2 * k + 2 < n))]
    ring

private lemma norm_sub_smul_truncInclusion_blockToeplitzA_even_le
    (ω₀ θ₀ : ℝ) (n : ℕ) (μ : ℝ) (x : EuclideanSpace ℂ (Fin (2 * n))) :
    ‖(blockToeplitzA ω₀ θ₀ - (μ : ℂ) • 1) (truncInclusion (2 * n) x)‖ ≤
      ‖(truncSection (blockToeplitzA ω₀ θ₀) (2 * n) - (μ : ℂ) • 1) x‖ +
        ‖(Real.sin θ₀ : ℂ)‖ * ∑ j : Fin (min 1 (2 * n)),
          ‖revSectionEquiv (2 * n) x ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩‖ := by
  let u : ℓ²(ℕ, ℂ) := (blockToeplitzA ω₀ θ₀ - (μ : ℂ) • 1) (truncInclusion (2 * n) x)
  let v : ℓ²(ℕ, ℂ) :=
    truncInclusion (2 * n) ((truncSection (blockToeplitzA ω₀ θ₀) (2 * n) - (μ : ℂ) • 1) x)
  have htri : ‖u‖ ≤ ‖v‖ + ‖u - v‖ := by
    calc
      ‖u‖ = ‖v + (u - v)‖ := by congr 1; abel
      _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le v (u - v)
  rw [(truncInclusion (2 * n)).norm_map] at htri
  suffices hdiff : ‖u - v‖ ≤ ‖(Real.sin θ₀ : ℂ)‖ * ∑ j : Fin (min 1 (2 * n)),
      ‖revSectionEquiv (2 * n) x ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩‖ by
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h0 : truncInclusion (2 * 0) x = 0 := by apply lp.ext; ext i; simp
    have hu0 : u = 0 := by simp [u, h0]
    have hv0 : v = 0 := by apply lp.ext; ext i; simp [v]
    rw [hu0, hv0, sub_self, norm_zero]
    positivity
  · have hn : 0 < 2 * n := by omega
    have huv : u - v = lp.single 2 (2 * n)
        ((Real.sin θ₀ : ℂ) * revSectionEquiv (2 * n) x ⟨0, hn⟩) := by
      apply lp.ext; ext i
      rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply]
      have hu_i : u i = blockToeplitzA ω₀ θ₀ (truncInclusion (2 * n) x) i -
          (μ : ℂ) * truncInclusion (2 * n) x i := rfl
      rcases lt_trichotomy i (2 * n) with hi_lt | hi_eq | hi_gt
      · have hv_i : v i = blockToeplitzA ω₀ θ₀ (truncInclusion (2 * n) x) i -
            (μ : ℂ) * x ⟨i, hi_lt⟩ := by
          simp [v, truncInclusion_apply, hi_lt, truncSection_apply]
        rw [hu_i, hv_i, truncInclusion_apply, dite_eq_left hi_lt,
          Pi.single_eq_of_ne hi_lt.ne, sub_self]
      · rw [hi_eq] at hu_i ⊢
        have hnot : ¬ (2 * n < 2 * n) := lt_irrefl (2 * n)
        have hv_i : v (2 * n) = 0 := by simp [v, truncInclusion_apply]
        rw [hu_i, hv_i, truncInclusion_apply, dite_eq_right hnot,
          blockToeplitzA_truncInclusion_at_even_n ω₀ θ₀ n hn x, Pi.single_eq_same]
        ring
      · have hnot : ¬ (i < 2 * n) := not_lt.mpr hi_gt.le
        have hv_i : v i = 0 := by simp [v, truncInclusion_apply, hnot]
        rw [hu_i, hv_i, truncInclusion_apply, dite_eq_right hnot,
          blockToeplitzA_truncInclusion_gt_n ω₀ θ₀ (2 * n) x i hi_gt,
          Pi.single_eq_of_ne hi_gt.ne']
        ring
    rw [huv, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_mul]
    have h0lt : 0 < min 1 (2 * n) := lt_min Nat.zero_lt_one hn
    have hsum : (∑ j : Fin (min 1 (2 * n)),
        ‖revSectionEquiv (2 * n) x ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩‖) =
        ‖revSectionEquiv (2 * n) x ⟨0, hn⟩‖ :=
      Finset.sum_eq_single ⟨0, h0lt⟩
        (fun j _ hj ↦ False.elim (hj (Fin.ext (by have := j.2; omega))))
        (fun h ↦ False.elim (h (Finset.mem_univ _)))
    rw [hsum]

/-- **Equation (8) (, lines 687--690), even-section form**: for
$\omega_j \to \omega_0$ and $\theta_j \to \theta_0$, the $2n \times 2n$ finite-section spectra
$\sigma_{\mathbb{R}}(P_{2n}(A + B)P_{2n})$ converge in the Hausdorff metric to
$\Lambda = \sigma_{\mathbb{R}}(A + B) \cup \sigma_{\mathbb{R}}(T(\tilde{a}))$. -/
theorem tendsto_hausdorffDist_truncSection_twoAngle_two_mul
    {ω θ : ℕ → ℝ} {ω₀ θ₀ : ℝ}
    (hω : Tendsto ω atTop (𝓝 ω₀)) (hθ : Tendsto θ atTop (𝓝 θ₀)) :
    Tendsto (fun n : ℕ ↦
      Metric.hausdorffDist
        (spectrum ℝ (truncSection (oneShiftedA ω + oneShiftedB θ) (2 * n)))
        (twoAngleLimitSpectrum ω₀ θ₀ (oneShiftedA ω) (oneShiftedB θ)))
      atTop (𝓝 0) := by
  set T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := oneShiftedA ω + oneShiftedB θ
  set T₀ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := blockToeplitzA ω₀ θ₀
  set TildeT₀ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := swappedBlockToeplitzTildeA ω₀ θ₀
  have hT : IsSelfAdjoint T := (isSelfAdjoint_oneShiftedA ω).add (isSelfAdjoint_oneShiftedB θ)
  have hTildeT₀ : IsSelfAdjoint TildeT₀ := isSelfAdjoint_swappedBlockToeplitzTildeA ω₀ θ₀
  have hK : IsCompactOperator (T - T₀) :=
    isCompactOperator_oneShifted_add_sub_blockToeplitzA hω hθ
  have hN_mono : StrictMono (fun n : ℕ ↦ 2 * n) := fun _ _ hab ↦ by dsimp; omega
  have hconv := tendsto_hausdorffDist_truncSection_of_compact_pert hT hTildeT₀ hK
    hN_mono (fun n ↦ revSectionEquiv (2 * n)) (fun n x ↦ revSectionEquiv_self (2 * n) x)
    (revSectionEquiv_conj_truncSection_blockToeplitzA ω₀ θ₀)
    (tendsto_truncInclusion_revSectionEquiv hN_mono)
    ⟨1, ‖(Real.sin θ₀ : ℂ)‖, norm_nonneg _,
      norm_sub_smul_truncInclusion_blockToeplitzA_even_le ω₀ θ₀⟩
  rw [twoAngleLimitSpectrum_def, ← spectrum_real_swappedBlockToeplitzTildeA ω₀ θ₀]
  exact hconv

/-- **Equation (8) (, lines 687--690), nonempty $2(n+1) \times 2(n+1)$ form**:
for $\omega_j \to \omega_0$ and $\theta_j \to \theta_0$, the finite-section spectra
$\sigma_{\mathbb{R}}(P_{2(n+1)}(A + B)P_{2(n+1)})$ converge in the Hausdorff metric to
$\Lambda = \sigma_{\mathbb{R}}(A + B) \cup \sigma_{\mathbb{R}}(T(\tilde{a}))$. -/
theorem tendsto_hausdorffDist_truncSection_twoAngle
    {ω θ : ℕ → ℝ} {ω₀ θ₀ : ℝ}
    (hω : Tendsto ω atTop (𝓝 ω₀)) (hθ : Tendsto θ atTop (𝓝 θ₀)) :
    Tendsto (fun n : ℕ ↦
      Metric.hausdorffDist
        (spectrum ℝ (truncSection (oneShiftedA ω + oneShiftedB θ) (2 * (n + 1))))
        (twoAngleLimitSpectrum ω₀ θ₀ (oneShiftedA ω) (oneShiftedB θ)))
      atTop (𝓝 0) :=
  (tendsto_hausdorffDist_truncSection_twoAngle_two_mul hω hθ).comp
    (StrictMono.tendsto_atTop fun _ _ hab ↦ by omega)

end TwoAngleFiniteSectionConvergence

end Papers.arxiv_2601_09392

end
