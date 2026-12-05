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

public import Papers.arxiv_2601_09392.BlockToeplitzSymbol
public import Papers.arxiv_2601_09392.OneShiftedOperators

import PaperLib.Analysis.Fredholm.DirectSumSpectrum
import PaperLib.Analysis.Fredholm.EssentialSpectrum
import PaperLib.Analysis.InnerProductSpace.BlockOperator

/-!
# Section 4 (Lemma 5): Essential and Full Spectra of $T(a)$ and $T(\tilde{a})$

This module formalizes Lemma 5 (, lines 702--758) of Böttcher--Spitkovsky
(`arXiv:2601.09392v3`): for $\omega, \theta \in (0, \pi)$,
$$\sigma_{\mathrm{ess}}(T(a)) = \sigma_{\mathrm{ess}}(T(\tilde{a})) =
    [-\lambda_2, -\lambda_1] \cup [\lambda_1, \lambda_2],$$
and
$$\sigma_{\mathbb{R}}(T(\tilde{a})) = \begin{cases}
  [-\lambda_2, -\lambda_1] \cup [\lambda_1, \lambda_2] & \text{if } \sin\theta \le \sin\omega, \\
  [-\lambda_2, -\lambda_1] \cup [\lambda_1, \lambda_2] \cup \{\cos\theta - \cos\omega\} &
    \text{if } \sin\theta > \sin\omega.
\end{cases}$$

## Main declarations

* `Papers.arxiv_2601_09392.essentialSpectrum_blockToeplitzA`,
  `Papers.arxiv_2601_09392.essentialSpectrum_blockToeplitzTildeA`: essential spectra of $T(a)$
  and $T(\tilde{a})$.
* `Papers.arxiv_2601_09392.mem_spectrum_real_blockToeplitzTildeA_iff`,
  `Papers.arxiv_2601_09392.spectrum_real_blockToeplitzTildeA_of_sin_le`,
  `Papers.arxiv_2601_09392.spectrum_real_blockToeplitzTildeA_of_sin_gt`: full real spectrum of
  $T(\tilde{a})$.

## Source correspondence

* `Fujii-Tsurumaru-v3-aXv.tex` (, lines 702--758):
  - Lemma 5: `essentialSpectrum_blockToeplitzA`,
    `essentialSpectrum_blockToeplitzTildeA`, `mem_spectrum_real_blockToeplitzTildeA_iff`,
    `spectrum_real_blockToeplitzTildeA_of_sin_le`, `spectrum_real_blockToeplitzTildeA_of_sin_gt`.

## Formalization Notes

None.
-/

public section

open Filter Set ContinuousLinearMap
open scoped Topology ENNReal InnerProductSpace lp

namespace Papers.arxiv_2601_09392

section LemmaFiveEssentialSpectrum

private lemma memℓp_two_iff_summable_norm_sq''' {f : ℕ → ℂ} :
    Memℓp f 2 ↔ Summable fun i : ℕ ↦ ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]; norm_cast

private lemma essentialSpectrum_conjStarAlgEquiv'' {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : H ≃ₗᵢ[ℂ] K) (T : H →L[ℂ] H) :
    essentialSpectrum ℂ (e.conjStarAlgEquiv T) = essentialSpectrum ℂ T := by
  ext μ; rw [mem_essentialSpectrum_iff, mem_essentialSpectrum_iff, not_iff_not]
  have hconj : e.conjStarAlgEquiv T - μ • 1 =
      (e.toContinuousLinearEquiv : H →L[ℂ] K).comp
        ((T - μ • 1).comp (e.symm.toContinuousLinearEquiv : K →L[ℂ] H)) := by
    rw [show e.conjStarAlgEquiv T - μ • 1 = e.conjStarAlgEquiv (T - μ • 1) by
      rw [map_sub, map_smul, map_one], LinearIsometryEquiv.conjStarAlgEquiv_apply]
  rw [hconj]
  refine ⟨fun hF ↦ ?_, fun hF ↦ (hF.comp_equiv e.symm.toContinuousLinearEquiv).equiv_comp
    e.toContinuousLinearEquiv⟩
  have h1 := (hF.equiv_comp e.symm.toContinuousLinearEquiv).comp_equiv e.toContinuousLinearEquiv
  have heq : ((e.symm.toContinuousLinearEquiv : K →L[ℂ] H).comp
      ((e.toContinuousLinearEquiv : H →L[ℂ] K).comp
        ((T - μ • 1).comp (e.symm.toContinuousLinearEquiv : K →L[ℂ] H)))).comp
          (e.toContinuousLinearEquiv : H →L[ℂ] K) = T - μ • 1 := by ext x; simp
  rwa [heq] at h1

private lemma isFredholm_blockOp_diag_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : H →L[ℂ] H) :
    (ContinuousLinearMap.blockOp S 0 0 (1 : H →L[ℂ] H)).IsFredholm ↔ S.IsFredholm := by
  rw [isFredholm_iff_exists_isQuasiInverse, isFredholm_iff_exists_isQuasiInverse]
  constructor
  · rintro ⟨W, hW₁, hW₂⟩
    refine ⟨W.blockEntry11, ?_, ?_⟩
    · rw [LinearMap.IsLeftQuasiInverse, LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange]
      rw [LinearMap.IsLeftQuasiInverse, LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange] at hW₁
      have h1 : ((W.blockEntry11 : H →ₗ[ℂ] H) ∘ₗ (S : H →ₗ[ℂ] H) - LinearMap.id) =
          (WithLp.fstL 2 ℂ H H : WithLp 2 (H × H) →ₗ[ℂ] H) ∘ₗ
            (((W : WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) ∘ₗ
              (ContinuousLinearMap.blockOp S 0 0 (1 : H →L[ℂ] H) :
                WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) - LinearMap.id) ∘ₗ
              (WithLp.inlL 2 ℂ H H : H →ₗ[ℂ] WithLp 2 (H × H))) := by
        ext x; simp [ContinuousLinearMap.blockOp_apply]
      rw [h1]; exact (hW₁.comp_right _).comp_left _
    · rw [LinearMap.IsRightQuasiInverse, LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange]
      rw [LinearMap.IsRightQuasiInverse,
        LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange] at hW₂
      have h2 : ((S : H →ₗ[ℂ] H) ∘ₗ (W.blockEntry11 : H →ₗ[ℂ] H) - LinearMap.id) =
          (WithLp.fstL 2 ℂ H H : WithLp 2 (H × H) →ₗ[ℂ] H) ∘ₗ
            (((ContinuousLinearMap.blockOp S 0 0 (1 : H →L[ℂ] H) :
              WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) ∘ₗ
              (W : WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) - LinearMap.id) ∘ₗ
              (WithLp.inlL 2 ℂ H H : H →ₗ[ℂ] WithLp 2 (H × H))) := by
        ext x; simp [ContinuousLinearMap.blockOp_apply]
      rw [h2]; exact (hW₂.comp_right _).comp_left _
  · rintro ⟨V, hV₁, hV₂⟩
    refine ⟨ContinuousLinearMap.blockOp V 0 0 (1 : H →L[ℂ] H), ?_, ?_⟩
    · rw [LinearMap.IsLeftQuasiInverse, LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange]
      rw [LinearMap.IsLeftQuasiInverse, LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange] at hV₁
      have h1 : ((ContinuousLinearMap.blockOp V 0 0 (1 : H →L[ℂ] H) :
            WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) ∘ₗ
          (ContinuousLinearMap.blockOp S 0 0 (1 : H →L[ℂ] H) :
            WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) - LinearMap.id) =
          (WithLp.inlL 2 ℂ H H : H →ₗ[ℂ] WithLp 2 (H × H)) ∘ₗ
            (((V : H →ₗ[ℂ] H) ∘ₗ (S : H →ₗ[ℂ] H) - LinearMap.id) ∘ₗ
              (WithLp.fstL 2 ℂ H H : WithLp 2 (H × H) →ₗ[ℂ] H)) := by
        ext p; apply WithLp.ofLp_injective 2; ext <;> simp [ContinuousLinearMap.blockOp_apply]
      rw [h1]; exact (hV₁.comp_right _).comp_left _
    · rw [LinearMap.IsRightQuasiInverse, LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange]
      rw [LinearMap.IsRightQuasiInverse,
        LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange] at hV₂
      have h2 : ((ContinuousLinearMap.blockOp S 0 0 (1 : H →L[ℂ] H) :
            WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) ∘ₗ
          (ContinuousLinearMap.blockOp V 0 0 (1 : H →L[ℂ] H) :
            WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) - LinearMap.id) =
          (WithLp.inlL 2 ℂ H H : H →ₗ[ℂ] WithLp 2 (H × H)) ∘ₗ
            (((S : H →ₗ[ℂ] H) ∘ₗ (V : H →ₗ[ℂ] H) - LinearMap.id) ∘ₗ
              (WithLp.fstL 2 ℂ H H : WithLp 2 (H × H) →ₗ[ℂ] H)) := by
        ext p; apply WithLp.ofLp_injective 2; ext <;> simp [ContinuousLinearMap.blockOp_apply]
      rw [h2]; exact (hV₂.comp_right _).comp_left _

private lemma isFredholm_blockOp_one_diag {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (D : H →L[ℂ] H) :
    (ContinuousLinearMap.blockOp (1 : H →L[ℂ] H) 0 0 D).IsFredholm ↔ D.IsFredholm := by
  let swapEquiv : WithLp 2 (H × H) ≃L[ℂ] WithLp 2 (H × H) :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.blockOp 0 1 1 0) (ContinuousLinearMap.blockOp 0 1 1 0)
      (fun p ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp))
      (fun p ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp))
  have hconj : ContinuousLinearMap.blockOp (1 : H →L[ℂ] H) 0 0 D =
      (swapEquiv : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ∘L
        ContinuousLinearMap.blockOp D 0 0 (1 : H →L[ℂ] H) ∘L
        (swapEquiv : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) := by
    ext p; apply WithLp.ofLp_injective 2; ext <;> simp [swapEquiv]
  rw [hconj, isFredholm_equiv_comp, isFredholm_comp_equiv, isFredholm_blockOp_diag_one]

private lemma isFredholm_blockOp_diag_scalar {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : H →L[ℂ] H) {c : ℂ} (hc : c ≠ 0) :
    (ContinuousLinearMap.blockOp S 0 0 (c • (1 : H →L[ℂ] H))).IsFredholm ↔ S.IsFredholm := by
  let dEquiv : WithLp 2 (H × H) ≃L[ℂ] WithLp 2 (H × H) :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.blockOp 1 0 0 (c • 1))
      (ContinuousLinearMap.blockOp 1 0 0 (c⁻¹ • 1))
      (fun p ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp)
        (by simp [smul_smul, mul_inv_cancel₀ hc]))
      (fun p ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp)
        (by simp [smul_smul, inv_mul_cancel₀ hc]))
  have hfac : ContinuousLinearMap.blockOp S 0 0 (c • (1 : H →L[ℂ] H)) =
      ContinuousLinearMap.blockOp S 0 0 (1 : H →L[ℂ] H) ∘L
        (dEquiv : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) := by
    ext p; apply WithLp.ofLp_injective 2; ext <;> simp [dEquiv]
  rw [hfac, isFredholm_comp_equiv, isFredholm_blockOp_diag_one]

private lemma isFredholm_blockOp_scalar_diag {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {c : ℂ} (hc : c ≠ 0) (D : H →L[ℂ] H) :
    (ContinuousLinearMap.blockOp (c • (1 : H →L[ℂ] H)) 0 0 D).IsFredholm ↔ D.IsFredholm := by
  let aEquiv : WithLp 2 (H × H) ≃L[ℂ] WithLp 2 (H × H) :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.blockOp (c • 1) 0 0 1)
      (ContinuousLinearMap.blockOp (c⁻¹ • 1) 0 0 1)
      (fun p ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (by simp [smul_smul, mul_inv_cancel₀ hc]) (by simp))
      (fun p ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (by simp [smul_smul, inv_mul_cancel₀ hc]) (by simp))
  have hfac : ContinuousLinearMap.blockOp (c • (1 : H →L[ℂ] H)) 0 0 D =
      (aEquiv : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ∘L
        ContinuousLinearMap.blockOp (1 : H →L[ℂ] H) 0 0 D := by
    ext p; apply WithLp.ofLp_injective 2; ext <;> simp [aEquiv]
  rw [hfac, isFredholm_equiv_comp, isFredholm_blockOp_one_diag]

private noncomputable def symUp (ω θ : ℝ) : C(UnitAddCircle, ℂ) :=
  (Real.sin ω : ℂ) • 1 + (Real.sin θ : ℂ) • fourier (T := 1) 1

private noncomputable def symLo (ω θ : ℝ) : C(UnitAddCircle, ℂ) :=
  (Real.sin ω : ℂ) • 1 + (Real.sin θ : ℂ) • fourier (T := 1) (-1)

private lemma symUp_mul_symLo_eval (ω θ x : ℝ) :
    (symUp ω θ * symLo ω θ) (x : UnitAddCircle) =
      ((Real.sin ω ^ 2 + Real.sin θ ^ 2 +
        2 * Real.sin ω * Real.sin θ * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
  simp only [ContinuousMap.mul_apply, symUp, symLo, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, fourier_coe_apply]
  have hexp1 : (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑x / (1 : ℝ) : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hexp2 : (2 * ↑Real.pi * Complex.I * ↑(-1 : ℤ) * ↑x / (1 : ℝ) : ℂ) =
      ((- (2 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp1, hexp2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    Real.cos_neg, Real.sin_neg]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  have hcsC : ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ) ^ 2 +
      ((Real.sin (2 * Real.pi * x) : ℝ) : ℂ) ^ 2 = 1 :=
    mod_cast Real.cos_sq_add_sin_sq (2 * Real.pi * x)
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (Real.sin θ : ℂ) ^ 2 * hcsC -
    (Real.sin θ : ℂ) ^ 2 * ((Real.sin (2 * Real.pi * x) : ℝ) : ℂ) ^ 2 * hi2

private lemma exists_symUp_mul_symLo_eq_zero_iff {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (∃ t : UnitAddCircle, (symUp ω θ * symLo ω θ) t = 0) ↔ Real.sin θ = Real.sin ω := by
  have hδ : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω.1 hω.2
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [symUp_mul_symLo_eval, Complex.ofReal_eq_zero] at ht
    have hcos : -1 ≤ Real.cos (2 * Real.pi * x) := Real.neg_one_le_cos _
    have hsq : (Real.sin θ - Real.sin ω) ^ 2 ≤ 0 := by nlinarith [mul_pos hδ hs]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · intro hsin
    refine ⟨((1 / 2 : ℝ) : UnitAddCircle), ?_⟩
    rw [symUp_mul_symLo_eval, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi,
      hsin, Complex.ofReal_eq_zero]
    ring

private lemma exists_symUp_eq_zero_iff {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (∃ t : UnitAddCircle, symUp ω θ t = 0) ↔ Real.sin θ = Real.sin ω := by
  constructor
  · rintro ⟨t, ht⟩
    exact (exists_symUp_mul_symLo_eq_zero_iff hω hθ).mp ⟨t, by simp [ht]⟩
  · intro hsin
    refine ⟨((1 / 2 : ℝ) : UnitAddCircle), ?_⟩
    rw [symUp, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, smul_eq_mul, fourier_coe_apply]
    have hexp : (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑(1 / 2 : ℝ) / (1 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_pi_mul_I, hsin]
    ring

private lemma exists_symLo_eq_zero_iff {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (∃ t : UnitAddCircle, symLo ω θ t = 0) ↔ Real.sin θ = Real.sin ω := by
  constructor
  · rintro ⟨t, ht⟩
    exact (exists_symUp_mul_symLo_eq_zero_iff hω hθ).mp ⟨t, by simp [ht]⟩
  · intro hsin
    refine ⟨((1 / 2 : ℝ) : UnitAddCircle), ?_⟩
    rw [symLo, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, smul_eq_mul, show (-1 : ℤ) = -(1 : ℤ) from rfl,
      fourier_neg, fourier_coe_apply]
    have hexp : (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑(1 / 2 : ℝ) / (1 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_pi_mul_I]
    simp [hsin]

private lemma mem_Icc_blockGap_iff_sq (ω θ μ : ℝ) :
    μ ∈ Set.Icc (-blockGapOuter ω θ) (-blockGapInner ω θ) ∪
      Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ) ↔
      μ ^ 2 ∈ Set.Icc (blockGapInner ω θ ^ 2) (blockGapOuter ω θ ^ 2) := by
  have h1 := blockGapInner_nonneg ω θ
  have h2 := blockGapOuter_nonneg ω θ
  simp only [Set.mem_union, Set.mem_Icc]
  constructor
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨ha, hb⟩
    by_cases hμ : 0 ≤ μ
    · right; exact ⟨by nlinarith, by nlinarith⟩
    · left; exact ⟨by nlinarith, by nlinarith⟩

private lemma complex_sq_eq_real_iff {z : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    z ^ 2 = (r : ℂ) ↔ ∃ μ : ℝ, z = (μ : ℂ) ∧ μ ^ 2 = r := by
  constructor
  · intro hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
    have him' : z.re * z.im = 0 := by linarith
    have him0 : z.im = 0 := by
      rcases mul_eq_zero.mp him' with h1 | h2
      · rw [h1] at hre; nlinarith [sq_nonneg z.im]
      · exact h2
    refine ⟨z.re, Complex.ext rfl him0, ?_⟩
    rw [him0] at hre; linarith
  · rintro ⟨μ, rfl, hμ⟩; exact_mod_cast hμ

private lemma mem_essentialSpectrum_hardyBlock_diag2_zero_diag1_ne {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (u l : C(UnitAddCircle, ℂ))
    (hul : u * l = symUp ω θ * symLo ω θ)
    (hdiag1 : (Real.cos ω - Real.cos θ : ℂ) - ((Real.cos θ : ℂ) - (Real.cos ω : ℂ)) ≠ 0) :
    ¬ (ContinuousLinearMap.blockOp
        (((Real.cos ω - Real.cos θ : ℂ) - ((Real.cos θ : ℂ) - (Real.cos ω : ℂ))) •
          (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace))
        (TauCeti.continuousToeplitz u)
        (TauCeti.continuousToeplitz l)
        0).IsFredholm ↔ Real.sin θ = Real.sin ω := by
  set a₁ := (Real.cos ω - Real.cos θ : ℂ) - ((Real.cos θ : ℂ) - (Real.cos ω : ℂ))
  have hA₁ : (a₁ • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) ∘L
      (a₁⁻¹ • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) = 1 := by
    apply ContinuousLinearMap.ext; intro x; simp [smul_smul, inv_mul_cancel₀ hdiag1]
  have hA₂ : (a₁⁻¹ • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) ∘L
      (a₁ • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) = 1 := by
    apply ContinuousLinearMap.ext; intro x; simp [smul_smul, mul_inv_cancel₀ hdiag1]
  rw [ContinuousLinearMap.blockOp_eq_aitken_ldu _ _ _ hA₁ hA₂, isFredholm_equiv_comp,
    isFredholm_comp_equiv, isFredholm_blockOp_scalar_diag hdiag1]
  have hS11 : opSchurComplement11 (a₁⁻¹ • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace))
      (TauCeti.continuousToeplitz u) (TauCeti.continuousToeplitz l) 0 =
      (-a₁⁻¹) • (TauCeti.continuousToeplitz l ∘L TauCeti.continuousToeplitz u) := by
    apply ContinuousLinearMap.ext; intro x; simp [opSchurComplement11_apply]
  rw [hS11]
  have hcompK : IsCompactOperator
      ((-a₁⁻¹) • (TauCeti.continuousToeplitz l ∘L TauCeti.continuousToeplitz u) -
        TauCeti.continuousToeplitz ((-a₁⁻¹) • (l * u))) := by
    rw [map_smul, ← smul_sub]
    exact (TauCeti.isCompactOperator_continuousToeplitz_comp_sub l u).smul (-a₁⁻¹)
  have hess_iff : ¬ ((-a₁⁻¹) • (TauCeti.continuousToeplitz l ∘L
      TauCeti.continuousToeplitz u)).IsFredholm ↔
      ∃ t, (symUp ω θ * symLo ω θ) t = 0 := by
    have h0 : (0 : ℂ) ∈ essentialSpectrum ℂ
        ((-a₁⁻¹) • (TauCeti.continuousToeplitz l ∘L TauCeti.continuousToeplitz u)) ↔
        ¬ ((-a₁⁻¹) • (TauCeti.continuousToeplitz l ∘L
          TauCeti.continuousToeplitz u)).IsFredholm := by
      rw [mem_essentialSpectrum_iff, zero_smul, sub_zero]
    have hadd : (-a₁⁻¹) • (TauCeti.continuousToeplitz l ∘L TauCeti.continuousToeplitz u) =
        TauCeti.continuousToeplitz ((-a₁⁻¹) • (l * u)) +
          ((-a₁⁻¹) • (TauCeti.continuousToeplitz l ∘L TauCeti.continuousToeplitz u) -
            TauCeti.continuousToeplitz ((-a₁⁻¹) • (l * u))) := by
      apply ContinuousLinearMap.ext; intro x; simp
    rw [← h0, hadd,
      essentialSpectrum_add_of_isCompactOperator
        (TauCeti.continuousToeplitz ((-a₁⁻¹) • (l * u))) hcompK,
      TauCeti.essentialSpectrum_continuousToeplitz]
    simp [Set.mem_range, hdiag1.symm, mul_comm l u, hul, eq_comm]
  rw [hess_iff, exists_symUp_mul_symLo_eq_zero_iff hω hθ]

private lemma mem_essentialSpectrum_hardyBlock_diag2_zero {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (u l : C(UnitAddCircle, ℂ))
    (hul : u * l = symUp ω θ * symLo ω θ)
    (hu_zero : (∃ t, u t = 0) ↔ Real.sin θ = Real.sin ω)
    (hl_zero : (∃ t, l t = 0) ↔ Real.sin θ = Real.sin ω) :
    ((Real.cos θ - Real.cos ω : ℝ) : ℂ) ∈ essentialSpectrum ℂ
        (ContinuousLinearMap.blockOp
          ((Real.cos ω - Real.cos θ : ℂ) • 1)
          (TauCeti.continuousToeplitz u)
          (TauCeti.continuousToeplitz l)
          ((Real.cos θ - Real.cos ω : ℂ) • 1)) ↔
      ((Real.cos θ - Real.cos ω : ℝ) : ℂ) ∈ Complex.ofReal ''
        (Set.Icc (-blockGapOuter ω θ) (-blockGapInner ω θ) ∪
          Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ)) := by
  rw [mem_essentialSpectrum_iff]
  have hMsub : ContinuousLinearMap.blockOp
        ((Real.cos ω - Real.cos θ : ℂ) • 1)
        (TauCeti.continuousToeplitz u)
        (TauCeti.continuousToeplitz l)
        ((Real.cos θ - Real.cos ω : ℂ) • 1) -
      ((Real.cos θ - Real.cos ω : ℝ) : ℂ) • 1 =
      ContinuousLinearMap.blockOp
        (((Real.cos ω - Real.cos θ : ℂ) - ((Real.cos θ - Real.cos ω : ℝ) : ℂ)) • 1)
        (TauCeti.continuousToeplitz u)
        (TauCeti.continuousToeplitz l)
        (((Real.cos θ - Real.cos ω : ℂ) - ((Real.cos θ - Real.cos ω : ℝ) : ℂ)) • 1) := by
    ext p; apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [sub_smul]; abel_nf
  rw [hMsub]
  have hu_iff : (TauCeti.continuousToeplitz u).IsFredholm ↔ Real.sin θ ≠ Real.sin ω := by
    have h1 : (0 : ℂ) ∈ essentialSpectrum ℂ (TauCeti.continuousToeplitz u) ↔
        ¬ (TauCeti.continuousToeplitz u).IsFredholm := by
      rw [mem_essentialSpectrum_iff, zero_smul, sub_zero]
    rw [TauCeti.essentialSpectrum_continuousToeplitz] at h1
    have h2 : (∃ t, u t = 0) ↔ ¬ (TauCeti.continuousToeplitz u).IsFredholm := by
      simp [eq_comm] at h1 ⊢
    rw [← not_iff_not, not_not, ← hu_zero]
    exact h2.symm
  have hl_iff : (TauCeti.continuousToeplitz l).IsFredholm ↔ Real.sin θ ≠ Real.sin ω := by
    have h1 : (0 : ℂ) ∈ essentialSpectrum ℂ (TauCeti.continuousToeplitz l) ↔
        ¬ (TauCeti.continuousToeplitz l).IsFredholm := by
      rw [mem_essentialSpectrum_iff, zero_smul, sub_zero]
    rw [TauCeti.essentialSpectrum_continuousToeplitz] at h1
    have h2 : (∃ t, l t = 0) ↔ ¬ (TauCeti.continuousToeplitz l).IsFredholm := by
      simp [eq_comm] at h1 ⊢
    rw [← not_iff_not, not_not, ← hl_zero]
    exact h2.symm
  have hdiag2 : ((Real.cos θ : ℂ) - (Real.cos ω : ℂ) -
      ((Real.cos θ - Real.cos ω : ℝ) : ℂ)) •
      (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) = 0 := by
    rw [Complex.ofReal_sub, sub_self, zero_smul]
  rw [hdiag2]
  have hmem_rhs : ((Real.cos θ - Real.cos ω : ℝ) : ℂ) ∈ Complex.ofReal ''
      (Set.Icc (-blockGapOuter ω θ) (-blockGapInner ω θ) ∪
        Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ)) ↔
      Real.sin θ = Real.sin ω := by
    rw [Complex.ofReal_injective.mem_set_image, mem_Icc_blockGap_iff_sq, blockGapInner_sq,
      blockGapOuter_sq, Set.mem_Icc]
    constructor
    · rintro ⟨hlo, _⟩
      have hsq0 : (Real.sin θ - Real.sin ω) ^ 2 ≤ 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
    · intro hsin
      rw [hsin, sub_self, zero_pow two_ne_zero, add_zero]
      exact ⟨le_rfl, by linarith [sq_nonneg (Real.sin ω + Real.sin ω)]⟩
  rw [hmem_rhs, Complex.ofReal_sub]
  by_cases hdiag1 : (Real.cos ω - Real.cos θ : ℂ) - ((Real.cos θ : ℂ) - (Real.cos ω : ℂ)) = 0
  · have h0 : (((Real.cos ω - Real.cos θ : ℂ) - ((Real.cos θ : ℂ) - (Real.cos ω : ℂ))) •
        (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) = 0 := by rw [hdiag1, zero_smul]
    rw [h0]
    let swapEquiv : WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) ≃L[ℂ]
        WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) :=
      ContinuousLinearEquiv.equivOfInverse
        (ContinuousLinearMap.blockOp 0 1 1 0) (ContinuousLinearMap.blockOp 0 1 1 0)
        (fun p ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp))
        (fun p ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp))
    have hfac : ContinuousLinearMap.blockOp (0 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
        (TauCeti.continuousToeplitz u) (TauCeti.continuousToeplitz l) 0 =
        (ContinuousLinearMap.blockOp (TauCeti.continuousToeplitz u) 0 0 1 ∘L
          ContinuousLinearMap.blockOp 1 0 0 (TauCeti.continuousToeplitz l)) ∘L
          (swapEquiv : WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) →L[ℂ]
            WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace)) := by
      ext p; apply WithLp.ofLp_injective 2; ext <;> simp [swapEquiv]
    rw [hfac, isFredholm_comp_equiv]
    constructor
    · intro hnot; by_contra hne
      exact hnot (((isFredholm_blockOp_diag_one _).mpr (hu_iff.mpr hne)).comp
        ((isFredholm_blockOp_one_diag _).mpr (hl_iff.mpr hne)))
    · intro heq hF
      rw [isFredholm_iff_exists_isQuasiInverse] at hF
      rcases hF with ⟨W, hW₁, hW₂⟩
      have huF : (TauCeti.continuousToeplitz u).IsFredholm := by
        rw [isFredholm_iff_exists_isQuasiInverse]
        refine ⟨W.blockEntry11, ?_, ?_⟩
        · rw [LinearMap.IsLeftQuasiInverse,
            LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange] at hW₁ ⊢
          have h1 : ((W.blockEntry11 : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) ∘ₗ
              (TauCeti.continuousToeplitz u : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) -
              LinearMap.id) =
              (WithLp.fstL 2 ℂ TauCeti.HardySpace TauCeti.HardySpace :
                WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) →ₗ[ℂ] TauCeti.HardySpace) ∘ₗ
                (((W : WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) →ₗ[ℂ]
                  WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace)) ∘ₗ
                  ((ContinuousLinearMap.blockOp (TauCeti.continuousToeplitz u) 0 0
                      (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) ∘L
                    ContinuousLinearMap.blockOp
                      (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) 0 0
                      (TauCeti.continuousToeplitz l)) :
                    WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) →ₗ[ℂ]
                      WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace)) - LinearMap.id) ∘ₗ
                  (WithLp.inlL 2 ℂ TauCeti.HardySpace TauCeti.HardySpace :
                    TauCeti.HardySpace →ₗ[ℂ]
                      WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace))) := by
            ext x; simp [ContinuousLinearMap.blockOp_apply]
          rw [h1]; exact (hW₁.comp_right _).comp_left _
        · rw [LinearMap.IsRightQuasiInverse,
            LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange] at hW₂ ⊢
          have h2 : ((TauCeti.continuousToeplitz u : TauCeti.HardySpace →ₗ[ℂ]
              TauCeti.HardySpace) ∘ₗ
              (W.blockEntry11 : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) - LinearMap.id) =
              (WithLp.fstL 2 ℂ TauCeti.HardySpace TauCeti.HardySpace :
                WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) →ₗ[ℂ] TauCeti.HardySpace) ∘ₗ
                ((((ContinuousLinearMap.blockOp (TauCeti.continuousToeplitz u) 0 0
                      (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) ∘L
                    ContinuousLinearMap.blockOp
                      (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) 0 0
                      (TauCeti.continuousToeplitz l)) :
                  WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) →ₗ[ℂ]
                    WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace)) ∘ₗ
                  (W : WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) →ₗ[ℂ]
                    WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace)) - LinearMap.id) ∘ₗ
                  (WithLp.inlL 2 ℂ TauCeti.HardySpace TauCeti.HardySpace :
                    TauCeti.HardySpace →ₗ[ℂ]
                      WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace))) := by
            ext x; simp [ContinuousLinearMap.blockOp_apply]
          rw [h2]; exact (hW₂.comp_right _).comp_left _
      exact hu_iff.mp huF heq
  · exact mem_essentialSpectrum_hardyBlock_diag2_zero_diag1_ne hω hθ u l hul hdiag1

private lemma mem_essentialSpectrum_hardyBlock_iff {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (u l : C(UnitAddCircle, ℂ))
    (hul : u * l = symUp ω θ * symLo ω θ)
    (hu_zero : (∃ t, u t = 0) ↔ Real.sin θ = Real.sin ω)
    (hl_zero : (∃ t, l t = 0) ↔ Real.sin θ = Real.sin ω) (μ : ℂ) :
    μ ∈ essentialSpectrum ℂ
        (ContinuousLinearMap.blockOp
          ((Real.cos ω - Real.cos θ : ℂ) • 1)
          (TauCeti.continuousToeplitz u)
          (TauCeti.continuousToeplitz l)
          ((Real.cos θ - Real.cos ω : ℂ) • 1)) ↔
      μ ∈ Complex.ofReal ''
        (Set.Icc (-blockGapOuter ω θ) (-blockGapInner ω θ) ∪
          Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ)) := by
  by_cases hd2 : (Real.cos θ - Real.cos ω : ℂ) - μ = 0
  · have hμ_eq : μ = ((Real.cos θ - Real.cos ω : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub]; linear_combination -hd2
    subst hμ_eq
    exact mem_essentialSpectrum_hardyBlock_diag2_zero hω hθ u l hul hu_zero hl_zero
  · rw [mem_essentialSpectrum_iff]
    have hMsub : ContinuousLinearMap.blockOp
          ((Real.cos ω - Real.cos θ : ℂ) • 1)
          (TauCeti.continuousToeplitz u)
          (TauCeti.continuousToeplitz l)
          ((Real.cos θ - Real.cos ω : ℂ) • 1) - μ • 1 =
        ContinuousLinearMap.blockOp
          (((Real.cos ω - Real.cos θ : ℂ) - μ) • 1)
          (TauCeti.continuousToeplitz u)
          (TauCeti.continuousToeplitz l)
          (((Real.cos θ - Real.cos ω : ℂ) - μ) • 1) := by
      ext p; apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp [sub_smul] <;> abel_nf
    rw [hMsub]
    set d₂ := (Real.cos θ - Real.cos ω : ℂ) - μ
    have hD₁ : (d₂ • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) ∘L
        (d₂⁻¹ • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) = 1 := by
      apply ContinuousLinearMap.ext; intro x; simp [smul_smul, inv_mul_cancel₀ hd2]
    have hD₂ : (d₂⁻¹ • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) ∘L
        (d₂ • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) = 1 := by
      apply ContinuousLinearMap.ext; intro x; simp [smul_smul, mul_inv_cancel₀ hd2]
    rw [ContinuousLinearMap.blockOp_eq_aitken_udl _ _ _ hD₁ hD₂, isFredholm_equiv_comp,
      isFredholm_comp_equiv, isFredholm_blockOp_diag_scalar _ hd2]
    let d_sym : C(UnitAddCircle, ℂ) :=
      ContinuousMap.const UnitAddCircle ((Real.cos ω - Real.cos θ : ℂ) - μ) - d₂⁻¹ • (u * l)
    have hS22 : opSchurComplement22 (((Real.cos ω - Real.cos θ : ℂ) - μ) • 1)
        (TauCeti.continuousToeplitz u) (TauCeti.continuousToeplitz l) (d₂⁻¹ • 1) =
        TauCeti.continuousToeplitz d_sym +
          (-d₂⁻¹) • (TauCeti.continuousToeplitz u ∘L TauCeti.continuousToeplitz l -
            TauCeti.continuousToeplitz (u * l)) := by
      apply ContinuousLinearMap.ext; intro x
      simp [d_sym, opSchurComplement22_apply, map_smul, sub_eq_add_neg]; abel
    have h0 : (0 : ℂ) ∈ essentialSpectrum ℂ
        (opSchurComplement22 (((Real.cos ω - Real.cos θ : ℂ) - μ) • 1)
          (TauCeti.continuousToeplitz u) (TauCeti.continuousToeplitz l) (d₂⁻¹ • 1)) ↔
        ¬ (opSchurComplement22 (((Real.cos ω - Real.cos θ : ℂ) - μ) • 1)
          (TauCeti.continuousToeplitz u) (TauCeti.continuousToeplitz l) (d₂⁻¹ • 1)).IsFredholm := by
      rw [mem_essentialSpectrum_iff, zero_smul, sub_zero]
    rw [← h0, hS22,
      essentialSpectrum_add_of_isCompactOperator (TauCeti.continuousToeplitz d_sym)
        ((TauCeti.isCompactOperator_continuousToeplitz_comp_sub u l).smul (-d₂⁻¹)),
      TauCeti.essentialSpectrum_continuousToeplitz, Set.mem_range]
    have hδ : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω.1 hω.2
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
      have ht' : d₂ * d_sym (x : UnitAddCircle) = 0 := by rw [ht, mul_zero]
      rw [ContinuousMap.sub_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply,
        smul_eq_mul, hul, symUp_mul_symLo_eval, mul_sub, ← mul_assoc, mul_inv_cancel₀ hd2,
        one_mul] at ht'
      have hsqC : μ ^ 2 = ((Real.cos θ - Real.cos ω) ^ 2 + Real.sin ω ^ 2 + Real.sin θ ^ 2 +
          2 * Real.sin ω * Real.sin θ * Real.cos (2 * Real.pi * x) : ℝ) := by
        have h1 : ((Real.cos ω - Real.cos θ : ℂ) - μ) * d₂ =
            μ ^ 2 - ((Real.cos θ - Real.cos ω : ℂ) ^ 2) := by dsimp [d₂]; ring
        push_cast at ht' h1 ⊢
        linear_combination ht' - h1
      have hsd_nonneg : 0 ≤ 2 * Real.sin ω * Real.sin θ := by positivity
      have hcos_bd1 : -2 * (Real.sin ω * Real.sin θ) ≤
          2 * Real.sin ω * Real.sin θ * Real.cos (2 * Real.pi * x) := by
        calc -2 * (Real.sin ω * Real.sin θ)
            = 2 * Real.sin ω * Real.sin θ * (-1) := by ring
          _ ≤ 2 * Real.sin ω * Real.sin θ * Real.cos (2 * Real.pi * x) :=
            mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2 * Real.pi * x)) hsd_nonneg
      have hcos_bd2 : 2 * Real.sin ω * Real.sin θ * Real.cos (2 * Real.pi * x) ≤
          2 * (Real.sin ω * Real.sin θ) := by
        calc 2 * Real.sin ω * Real.sin θ * Real.cos (2 * Real.pi * x)
            ≤ 2 * Real.sin ω * Real.sin θ * 1 :=
              mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * Real.pi * x)) hsd_nonneg
          _ = 2 * (Real.sin ω * Real.sin θ) := by ring
      have hnonneg : 0 ≤ (Real.cos θ - Real.cos ω) ^ 2 + Real.sin ω ^ 2 + Real.sin θ ^ 2 +
          2 * Real.sin ω * Real.sin θ * Real.cos (2 * Real.pi * x) := by
        linarith [sq_nonneg (Real.cos θ - Real.cos ω), sq_nonneg (Real.sin ω - Real.sin θ)]
      obtain ⟨r, rfl, hr_sq⟩ := (complex_sq_eq_real_iff hnonneg).mp hsqC
      refine ⟨r, ?_, rfl⟩
      rw [mem_Icc_blockGap_iff_sq, blockGapInner_sq, blockGapOuter_sq, Set.mem_Icc]
      exact ⟨by linarith [sq_nonneg (Real.sin θ - Real.sin ω)],
        by linarith [sq_nonneg (Real.sin θ + Real.sin ω)]⟩
    · rintro ⟨r, hr, rfl⟩
      rw [mem_Icc_blockGap_iff_sq, blockGapInner_sq, blockGapOuter_sq, Set.mem_Icc] at hr
      have hu_mem : (r ^ 2 - ((Real.cos θ - Real.cos ω) ^ 2 + Real.sin ω ^ 2 + Real.sin θ ^ 2)) /
          (2 * Real.sin ω * Real.sin θ) ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Set.mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      let x := Real.arccos ((r ^ 2 - ((Real.cos θ - Real.cos ω) ^ 2 + Real.sin ω ^ 2 +
        Real.sin θ ^ 2)) / (2 * Real.sin ω * Real.sin θ)) / (2 * Real.pi)
      refine ⟨(x : UnitAddCircle), ?_⟩
      apply mul_left_cancel₀ hd2
      rw [mul_zero]
      rw [ContinuousMap.sub_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply,
        smul_eq_mul, hul, symUp_mul_symLo_eval, mul_sub, ← mul_assoc, mul_inv_cancel₀ hd2,
        one_mul]
      have hcos_eq : Real.cos (2 * Real.pi * x) =
          (r ^ 2 - ((Real.cos θ - Real.cos ω) ^ 2 + Real.sin ω ^ 2 + Real.sin θ ^ 2)) /
            (2 * Real.sin ω * Real.sin θ) := by
        dsimp [x]
        rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
          Real.cos_arccos hu_mem.1 hu_mem.2]
      have hvalR : (Real.cos θ - Real.cos ω) ^ 2 + Real.sin ω ^ 2 + Real.sin θ ^ 2 +
          2 * Real.sin ω * Real.sin θ * Real.cos (2 * Real.pi * x) = r ^ 2 := by
        rw [hcos_eq, mul_div_cancel₀ _ (by positivity : 2 * Real.sin ω * Real.sin θ ≠ 0)]
        ring
      have hvalC : (((Real.cos θ - Real.cos ω) ^ 2 + Real.sin ω ^ 2 + Real.sin θ ^ 2 +
          2 * Real.sin ω * Real.sin θ * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) = (r : ℂ) ^ 2 := by
        exact_mod_cast hvalR
      dsimp [d₂]
      push_cast at hvalC ⊢
      linear_combination -hvalC

/-- **Lemma 5 (, essential spectrum of $T(a)$)**: for $\omega, \theta \in (0, \pi)$,
$$\sigma_{\mathrm{ess}}(T(a)) = [-\lambda_2, -\lambda_1] \cup [\lambda_1, \lambda_2].$$ -/
theorem essentialSpectrum_blockToeplitzA {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    essentialSpectrum ℂ (blockToeplitzA ω θ) =
      Complex.ofReal ''
        (Set.Icc (-blockGapOuter ω θ) (-blockGapInner ω θ) ∪
          Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ)) := by
  rw [blockToeplitzA_def, essentialSpectrum_conjStarAlgEquiv'']
  ext μ
  exact mem_essentialSpectrum_hardyBlock_iff hω hθ _ _ rfl
    (exists_symUp_eq_zero_iff hω hθ) (exists_symLo_eq_zero_iff hω hθ) μ

/-- **Lemma 5 (, essential spectrum of $T(\tilde{a})$)**: for
$\omega, \theta \in (0, \pi)$,
$$\sigma_{\mathrm{ess}}(T(\tilde{a})) = [-\lambda_2, -\lambda_1] \cup [\lambda_1, \lambda_2].$$ -/
theorem essentialSpectrum_blockToeplitzTildeA {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    essentialSpectrum ℂ (blockToeplitzTildeA ω θ) =
      Complex.ofReal ''
        (Set.Icc (-blockGapOuter ω θ) (-blockGapInner ω θ) ∪
          Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ)) := by
  rw [blockToeplitzTildeA_def, essentialSpectrum_conjStarAlgEquiv'']
  ext μ
  exact mem_essentialSpectrum_hardyBlock_iff hω hθ _ _ (mul_comm _ _)
    (exists_symLo_eq_zero_iff hω hθ) (exists_symUp_eq_zero_iff hω hθ) μ

end LemmaFiveEssentialSpectrum

/-! ### Lemma 5: Full real spectrum of $T(\tilde{a})$ -/

section LemmaFiveTildeSpectrum

private lemma exists_sub_unit_root_of_abs_gt_two' {r : ℝ} (hr : 2 < |r|) :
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

private lemma geometric_of_three_term_recurrence_l2' {r q₁ q₂ : ℝ}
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

/-- Pointwise membership characterization of $\sigma_{\mathbb{R}}(T(\tilde{a}))$. -/
theorem mem_spectrum_real_blockToeplitzTildeA_iff {ω θ μ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    μ ∈ spectrum ℝ (blockToeplitzTildeA ω θ) ↔
      μ ∈ Set.Icc (-blockGapOuter ω θ) (-blockGapInner ω θ) ∪
          Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ) ∨
        (Real.sin ω < Real.sin θ ∧ μ = Real.cos θ - Real.cos ω) := by
  have hδ : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω.1 hω.2
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsa : IsSelfAdjoint (blockToeplitzTildeA ω θ) := isSelfAdjoint_blockToeplitzTildeA ω θ
  by_cases hess : μ ∈ Set.Icc (-blockGapOuter ω θ) (-blockGapInner ω θ) ∪
      Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ)
  · simp only [hess, true_or, iff_true]
    rw [mem_spectrum_real_iff_complex]
    apply essentialSpectrum_subset_spectrum
    rw [essentialSpectrum_blockToeplitzTildeA hω hθ]
    exact ⟨μ, hess, rfl⟩
  · simp only [hess, false_or]
    have hμ_not_ess : (μ : ℂ) ∉ essentialSpectrum ℂ (blockToeplitzTildeA ω θ) := by
      rw [essentialSpectrum_blockToeplitzTildeA hω hθ, Complex.ofReal_injective.mem_set_image]
      exact hess
    have hsq_out : μ ^ 2 ∉ Set.Icc (blockGapInner ω θ ^ 2) (blockGapOuter ω θ ^ 2) := by
      rwa [mem_Icc_blockGap_iff_sq] at hess
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hsq_out
    by_cases hμc : μ = Real.cos θ - Real.cos ω
    · subst hμc
      have hsin_ne : Real.sin θ ≠ Real.sin ω := by
        intro hsin
        apply hess
        rw [Set.mem_union, Set.mem_Icc, Set.mem_Icc, blockGapInner_def, blockGapOuter_def, hsin,
          sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
        have hle_outer : |Real.cos θ - Real.cos ω| ≤
            Real.sqrt ((Real.cos θ - Real.cos ω) ^ 2 + (Real.sin ω + Real.sin ω) ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.sin ω + Real.sin ω)])
        rcases le_or_gt 0 (Real.cos θ - Real.cos ω) with hnn | hneg
        · right; rw [abs_of_nonneg hnn] at hle_outer
          exact ⟨by rw [abs_of_nonneg hnn], hle_outer⟩
        · left; rw [abs_of_neg hneg] at hle_outer
          exact ⟨by linarith, by rw [abs_of_neg hneg]; linarith⟩
      simp only [and_true]
      rw [mem_spectrum_real_iff_complex]
      constructor
      · intro hspec
        obtain ⟨⟨x, hx_ker⟩, ⟨y, hy_ker⟩, hxy⟩ :=
          nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum hsa ⟨hspec, hμ_not_ess⟩
        obtain ⟨v, hv_ne, hv_eq⟩ : ∃ v : ℓ²(ℕ, ℂ), v ≠ 0 ∧
            blockToeplitzTildeA ω θ v = ((Real.cos θ - Real.cos ω : ℝ) : ℂ) • v := by
          by_cases hx0 : x = 0
          · exact ⟨y, fun hy0 ↦ hxy (Subtype.ext (hx0.trans hy0.symm)),
              sub_eq_zero.mp (LinearMap.mem_ker.mp hy_ker)⟩
          · exact ⟨x, hx0, sub_eq_zero.mp (LinearMap.mem_ker.mp hx_ker)⟩
        have hv0 : v 0 = 0 := by
          have h1 := congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w 1) hv_eq
          rw [blockToeplitzTildeA_apply_one, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            Complex.ofReal_sub] at h1
          have h2 : (Real.sin ω : ℂ) * v 0 = 0 := by linear_combination h1
          exact (mul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr hδ.ne')
        have hveven (k : ℕ) : v (2 * k) = 0 := by
          induction k with
          | zero => exact hv0
          | succ m ih =>
            have h1 := congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w (2 * (m + 1) + 1)) hv_eq
            rw [blockToeplitzTildeA_apply_odd_succ, lp.coeFn_smul, Pi.smul_apply,
              smul_eq_mul, ih, mul_zero, zero_add, Complex.ofReal_sub] at h1
            have h2 : (Real.sin ω : ℂ) * v (2 * m + 2) = 0 := by linear_combination h1
            rw [show 2 * (m + 1) = 2 * m + 2 by omega]
            exact (mul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr hδ.ne')
        have hvodd (k : ℕ) : v (2 * k + 1) = ((-Real.sin ω / Real.sin θ : ℝ) : ℂ) ^ k * v 1 := by
          induction k with
          | zero => simp
          | succ m ih =>
            have h1 := congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w (2 * m)) hv_eq
            rw [blockToeplitzTildeA_apply_even, lp.coeFn_smul, Pi.smul_apply,
              smul_eq_mul, hveven m] at h1
            have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
            have hstep : v (2 * m + 3) = ((-Real.sin ω / Real.sin θ : ℝ) : ℂ) * v (2 * m + 1) := by
              apply mul_left_cancel₀ hsC
              rw [← mul_assoc, Complex.ofReal_div, Complex.ofReal_neg, mul_div_cancel₀ _ hsC]
              linear_combination h1
            rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, hstep, ih, pow_succ', mul_assoc]
        have hv1_ne : v 1 ≠ 0 := fun hv10 ↦ hv_ne <| lp.ext <| funext fun n ↦ by
          obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
          · exact hveven k
          · rw [hvodd k, hv10, mul_zero]; rfl
        have hv_odd_sum : Summable fun k : ℕ ↦ ‖v (2 * k + 1)‖ ^ 2 :=
          (memℓp_two_iff_summable_norm_sq'''.mp (lp.memℓp v)).comp_injective
            (fun _ _ h ↦ by omega)
        by_contra! hle
        have hq_ge : 1 ≤ (-Real.sin ω / Real.sin θ) ^ 2 := by
          rw [div_pow, neg_sq, one_le_div (sq_pos_of_pos hs)]
          nlinarith
        have hterm_ge (k : ℕ) : ‖v 1‖ ^ 2 ≤ ‖v (2 * k + 1)‖ ^ 2 := by
          rw [hvodd k, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow,
            ← pow_mul, mul_comm k 2, pow_mul, sq_abs, mul_comm]
          exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hq_ge)
        have hlim := hv_odd_sum.tendsto_atTop_zero
        have hv1_pos : 0 < ‖v 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv1_ne)
        linarith [ge_of_tendsto' hlim hterm_ge]
      · intro hgt
        let q : ℝ := -Real.sin ω / Real.sin θ
        have hq_abs : |q| < 1 := by
          dsimp [q]
          rw [abs_div, abs_neg, abs_of_pos hδ, abs_of_pos hs, div_lt_one hs]
          exact hgt
        let f : ℕ → ℂ := fun n ↦ if n % 2 = 0 then 0 else ((q ^ (n / 2) : ℝ) : ℂ)
        have hf_sum : Summable fun n : ℕ ↦ ‖f n‖ ^ 2 := by
          refine Summable.even_add_odd ?_ ?_
          · have hmod (k : ℕ) : (2 * k) % 2 = 0 := by omega
            simp [f, hmod]
          · have hmod (k : ℕ) : ¬ ((2 * k + 1) % 2 = 0) := by omega
            have hdiv (k : ℕ) : (2 * k + 1) / 2 = k := by omega
            refine ((summable_geometric_of_lt_one (sq_nonneg q)
              (by nlinarith [abs_lt.mp hq_abs])).congr fun k ↦ ?_)
            simp only [f, hmod, hdiv, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, norm_pow]
            calc (q ^ 2) ^ k = (|q| ^ 2) ^ k := by rw [sq_abs]
              _ = |q| ^ (2 * k) := (pow_mul _ 2 k).symm
              _ = |q| ^ (k * 2) := by rw [mul_comm]
              _ = (|q| ^ k) ^ 2 := pow_mul _ k 2
        let v : ℓ²(ℕ, ℂ) := ⟨f, memℓp_two_iff_summable_norm_sq'''.mpr hf_sum⟩
        have hv_ne : v ≠ 0 := fun hv0 ↦ by
          have h1 : f 1 = 0 := congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w 1) hv0
          dsimp only [f] at h1
          simp at h1
        have hv_eig : (((Real.cos θ - Real.cos ω : ℝ) : ℂ) •
            (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) - blockToeplitzTildeA ω θ) v = 0 := by
          apply lp.ext; ext n
          rw [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
            lp.coeFn_zero, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_eq_zero]
          obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
          · rw [blockToeplitzTildeA_apply_even]
            change ((Real.cos θ - Real.cos ω : ℝ) : ℂ) * f (2 * k) =
              ((Real.cos ω : ℂ) - (Real.cos θ : ℂ)) * f (2 * k) +
                (Real.sin ω : ℂ) * f (2 * k + 1) + (Real.sin θ : ℂ) * f (2 * k + 3)
            dsimp only [f]
            have hmod0 (m : ℕ) : (2 * m) % 2 = 0 := by omega
            have hmod1 (m : ℕ) : ¬ ((2 * m + 1) % 2 = 0) := by omega
            have hmod3 (m : ℕ) : ¬ ((2 * m + 3) % 2 = 0) := by omega
            have hdiv1 (m : ℕ) : (2 * m + 1) / 2 = m := by omega
            have hdiv3 (m : ℕ) : (2 * m + 3) / 2 = m + 1 := by omega
            simp only [hmod0, hmod1, hmod3, hdiv1, hdiv3, ↓reduceIte, mul_zero, zero_add,
              Complex.ofReal_pow, pow_succ', Complex.ofReal_mul]
            have hqC : (Real.sin θ : ℂ) * (q : ℂ) = -(Real.sin ω : ℂ) := by
              dsimp [q]; rw [Complex.ofReal_div, Complex.ofReal_neg,
                mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
            linear_combination -((q : ℂ) ^ k) * hqC
          · cases k with
            | zero =>
              rw [blockToeplitzTildeA_apply_one]
              change ((Real.cos θ - Real.cos ω : ℝ) : ℂ) * f 1 =
                (Real.sin ω : ℂ) * f 0 + ((Real.cos θ : ℂ) - (Real.cos ω : ℂ)) * f 1
              dsimp only [f]
              rw [Complex.ofReal_sub]
              simp
            | succ m =>
              rw [blockToeplitzTildeA_apply_odd_succ]
              change ((Real.cos θ - Real.cos ω : ℝ) : ℂ) * f (2 * (m + 1) + 1) =
                (Real.sin θ : ℂ) * f (2 * m) + (Real.sin ω : ℂ) * f (2 * m + 2) +
                  ((Real.cos θ : ℂ) - (Real.cos ω : ℂ)) * f (2 * m + 3)
              dsimp only [f]
              have hmod0 (j : ℕ) : (2 * j) % 2 = 0 := by omega
              have hmod1 (j : ℕ) : ¬ ((2 * j + 1) % 2 = 0) := by omega
              have hmod2 : (2 * m + 2) % 2 = 0 := by omega
              have hmod3 : ¬ ((2 * m + 3) % 2 = 0) := by omega
              have hdiv (j : ℕ) : (2 * j + 1) / 2 = j := by omega
              have hdiv3 : (2 * m + 3) / 2 = m + 1 := by omega
              simp only [hmod0, hmod1, hmod2, hmod3, hdiv, hdiv3, ↓reduceIte, mul_zero, zero_add,
                Complex.ofReal_sub]
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
        exact fun hunit ↦ hv_ne ((isUnit_iff_bijective.mp hunit).1 (hv_eig.trans (map_zero _).symm))
    · simp only [hμc, and_false, iff_false]
      rw [mem_spectrum_real_iff_complex]
      intro hspec
      obtain ⟨⟨x, hx_ker⟩, ⟨y, hy_ker⟩, hxy⟩ :=
        nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum hsa ⟨hspec, hμ_not_ess⟩
      obtain ⟨v, hv_ne, hv_eq⟩ : ∃ v : ℓ²(ℕ, ℂ), v ≠ 0 ∧
          blockToeplitzTildeA ω θ v = (μ : ℂ) • v := by
        by_cases hx0 : x = 0
        · exact ⟨y, fun hy0 ↦ hxy (Subtype.ext (hx0.trans hy0.symm)),
            sub_eq_zero.mp (LinearMap.mem_ker.mp hy_ker)⟩
        · exact ⟨x, hx0, sub_eq_zero.mp (LinearMap.mem_ker.mp hx_ker)⟩
      set d₂ : ℝ := Real.cos θ - Real.cos ω - μ
      have hd₂ : d₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμc)
      have hd₂C : (d₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₂
      have hd₂_eq : (d₂ : ℂ) = (Real.cos θ : ℂ) - (Real.cos ω : ℂ) - (μ : ℂ) := by
        dsimp [d₂]; rw [Complex.ofReal_sub, Complex.ofReal_sub]
      have hv1_rel : (Real.sin ω : ℂ) * v 0 + (d₂ : ℂ) * v 1 = 0 := by
        have h1 := congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w 1) hv_eq
        rw [blockToeplitzTildeA_apply_one, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
        rw [hd₂_eq]; linear_combination h1
      have hv_odd_rel (k : ℕ) :
          (Real.sin θ : ℂ) * v (2 * k) + (Real.sin ω : ℂ) * v (2 * k + 2) +
            (d₂ : ℂ) * v (2 * k + 3) = 0 := by
        have h1 := congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w (2 * (k + 1) + 1)) hv_eq
        rw [blockToeplitzTildeA_apply_odd_succ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
        rw [hd₂_eq]; linear_combination h1
      have hcsω := Real.cos_sq_add_sin_sq ω
      have hcsθ := Real.cos_sq_add_sin_sq θ
      let r : ℝ := -(2 - 2 * Real.cos θ * Real.cos ω - μ ^ 2) / (Real.sin θ * Real.sin ω)
      have hr_abs : 2 < |r| := by
        dsimp [r]
        rw [abs_div, abs_neg, abs_of_pos (mul_pos hs hδ), lt_div_iff₀ (mul_pos hs hδ), lt_abs]
        rcases hsq_out with hlt | hgt
        · left
          rw [blockGapInner_sq] at hlt
          have hid1 : (Real.cos θ - Real.cos ω) ^ 2 + (Real.sin θ - Real.sin ω) ^ 2 =
              2 - 2 * Real.cos θ * Real.cos ω - 2 * (Real.sin θ * Real.sin ω) := by
            linear_combination hcsθ + hcsω
          linarith
        · right
          rw [blockGapOuter_sq] at hgt
          have hid2 : (Real.cos θ - Real.cos ω) ^ 2 + (Real.sin θ + Real.sin ω) ^ 2 =
              2 - 2 * Real.cos θ * Real.cos ω + 2 * (Real.sin θ * Real.sin ω) := by
            linear_combination hcsθ + hcsω
          linarith
      obtain ⟨q₁, q₂, hq₁_lt, hq₂_gt, hsum, hprod, _⟩ :=
        exists_sub_unit_root_of_abs_gt_two' hr_abs
      have hrec (k : ℕ) : v (2 * k) - (r : ℂ) * v (2 * (k + 1)) + v (2 * (k + 2)) = 0 := by
        have hev := congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w (2 * (k + 1))) hv_eq
        rw [blockToeplitzTildeA_apply_even, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hev
        have hodd1 := hv_odd_rel k
        have hodd2 := hv_odd_rel (k + 1)
        have hcomb : (Real.sin θ * Real.sin ω : ℂ) * v (2 * k) +
            ((2 - 2 * Real.cos θ * Real.cos ω - μ ^ 2 : ℝ) : ℂ) * v (2 * (k + 1)) +
            (Real.sin θ * Real.sin ω : ℂ) * v (2 * (k + 2)) = 0 := by
          have hid : ((Real.cos ω - Real.cos θ - μ) * d₂ - (Real.sin ω ^ 2 + Real.sin θ ^ 2) : ℝ) =
              -(2 - 2 * Real.cos θ * Real.cos ω - μ ^ 2) := by
            dsimp [d₂]; linear_combination -hcsω - hcsθ
          have hidC : (((Real.cos ω - Real.cos θ : ℂ) - (μ : ℂ)) * (d₂ : ℂ) -
              ((Real.sin ω : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2)) =
              -((2 - 2 * Real.cos θ * Real.cos ω - μ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hid
          have hstep : (Real.sin θ : ℂ) * (Real.sin ω : ℂ) * v (2 * k) -
              (((Real.cos ω - Real.cos θ : ℂ) - (μ : ℂ)) * (d₂ : ℂ) -
                ((Real.sin ω : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2)) * v (2 * (k + 1)) +
              (Real.sin θ : ℂ) * (Real.sin ω : ℂ) * v (2 * (k + 2)) = 0 := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega,
              show 2 * k + 2 + 3 = 2 * k + 5 by omega] at hev
            have hev' : ((Real.cos ω : ℂ) - (Real.cos θ : ℂ) - (μ : ℂ)) * v (2 * k + 2) +
                (Real.sin ω : ℂ) * v (2 * k + 3) + (Real.sin θ : ℂ) * v (2 * k + 5) = 0 := by
              linear_combination hev
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * (k + 2) = 2 * k + 4 by omega]
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 + 2 = 2 * k + 4 by omega,
              show 2 * k + 2 + 3 = 2 * k + 5 by omega] at hodd2
            dsimp [d₂]
            rw [Complex.ofReal_sub, Complex.ofReal_sub]
            rw [hd₂_eq] at hodd1 hodd2
            linear_combination -((Real.cos θ : ℂ) - (Real.cos ω : ℂ) - (μ : ℂ)) * hev' +
              (Real.sin ω : ℂ) * hodd1 + (Real.sin θ : ℂ) * hodd2
          rw [hidC] at hstep
          linear_combination hstep
        have hsdC : (Real.sin θ : ℂ) * (Real.sin ω : ℂ) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (Complex.ofReal_ne_zero.mpr hδ.ne')
        apply mul_left_cancel₀ hsdC
        rw [mul_zero, mul_add, mul_sub, ← mul_assoc, Complex.ofReal_div, Complex.ofReal_neg,
          Complex.ofReal_mul, mul_div_cancel₀ _ hsdC]
        linear_combination hcomb
      have hu_l2 : Summable fun k : ℕ ↦ ‖v (2 * k)‖ ^ 2 :=
        (memℓp_two_iff_summable_norm_sq'''.mp (lp.memℓp v)).comp_injective (fun _ _ h ↦ by omega)
      have hgeom := geometric_of_three_term_recurrence_l2' hq₂_gt hsum hprod hu_l2 hrec
      have hev0 := congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w (2 * 0)) hv_eq
      rw [blockToeplitzTildeA_apply_even, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hev0
      simp only [Nat.mul_zero, Nat.zero_add] at hev0
      have hv2_eq : v 2 = (q₁ : ℂ) * v 0 := by simpa using hgeom 1
      have hv0_eq0 : v 0 = 0 := by
        have hodd0 := hv_odd_rel 0
        simp only [Nat.mul_zero, Nat.zero_add] at hodd0
        rw [hv2_eq] at hodd0
        have hq_rel : (Real.sin θ * Real.sin ω : ℝ) * (q₁ + q₂) =
            -(2 - 2 * Real.cos θ * Real.cos ω - μ ^ 2) := by
          rw [hsum]; dsimp [r]; rw [mul_div_cancel₀ _ (mul_pos hs hδ).ne']
        have hcomb0 : ((Real.sin θ * Real.sin ω * q₂ : ℝ) : ℂ) * v 0 = 0 := by
          have hid : ((Real.cos ω - Real.cos θ - μ) * d₂ - Real.sin ω ^ 2 -
              Real.sin θ ^ 2 - Real.sin θ * Real.sin ω * q₁ : ℝ) =
              Real.sin θ * Real.sin ω * q₂ := by
            dsimp [d₂]; linear_combination -hcsω - hcsθ - hq_rel
          have hidC : (((Real.cos ω - Real.cos θ : ℂ) - (μ : ℂ)) * (d₂ : ℂ) -
              (Real.sin ω : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 -
              (Real.sin θ : ℂ) * (Real.sin ω : ℂ) * (q₁ : ℂ)) =
              ((Real.sin θ * Real.sin ω * q₂ : ℝ) : ℂ) := by exact_mod_cast hid
          have hstep : (((Real.cos ω - Real.cos θ : ℂ) - (μ : ℂ)) * (d₂ : ℂ) -
              (Real.sin ω : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 -
              (Real.sin θ : ℂ) * (Real.sin ω : ℂ) * (q₁ : ℂ)) * v 0 = 0 := by
            rw [hd₂_eq] at hv1_rel hodd0 ⊢
            linear_combination ((Real.cos θ : ℂ) - (Real.cos ω : ℂ) - (μ : ℂ)) * hev0 -
              (Real.sin ω : ℂ) * hv1_rel - (Real.sin θ : ℂ) * hodd0
          rw [hidC] at hstep
          exact hstep
        have hq₂_ne : q₂ ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hq₂_gt; linarith
        exact (mul_eq_zero.mp hcomb0).resolve_left
          (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_pos hs hδ).ne' hq₂_ne))
      refine hv_ne (lp.ext <| funext fun n ↦ ?_)
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · rw [hgeom k, hv0_eq0, mul_zero]; rfl
      · cases k with
        | zero =>
          rw [hv0_eq0, mul_zero, zero_add] at hv1_rel
          exact (mul_eq_zero.mp hv1_rel).resolve_left hd₂C
        | succ m =>
          have hodd := hv_odd_rel m
          have hm0 : v (2 * m) = 0 := by rw [hgeom m, hv0_eq0, mul_zero]
          have hm2 : v (2 * m + 2) = 0 := by
            rw [show 2 * m + 2 = 2 * (m + 1) by omega, hgeom (m + 1), hv0_eq0, mul_zero]
          rw [hm0, hm2, mul_zero, mul_zero, add_zero, zero_add] at hodd
          rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
          exact (mul_eq_zero.mp hodd).resolve_left hd₂C

/-- **Lemma 5 (, spectrum of $T(\tilde{a})$ for $\sin\theta \le \sin\omega$)**:
for $\omega, \theta \in (0, \pi)$ with $\sin\theta \le \sin\omega$,
$$\sigma_{\mathbb{R}}(T(\tilde{a})) = [-\lambda_2, -\lambda_1] \cup [\lambda_1, \lambda_2].$$ -/
theorem spectrum_real_blockToeplitzTildeA_of_sin_le {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hsin : Real.sin θ ≤ Real.sin ω) :
    spectrum ℝ (blockToeplitzTildeA ω θ) =
      Set.Icc (-blockGapOuter ω θ) (-blockGapInner ω θ) ∪
        Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ) := by
  ext μ
  rw [mem_spectrum_real_blockToeplitzTildeA_iff hω hθ]
  simp [not_lt.mpr hsin]

/-- **Lemma 5 (, spectrum of $T(\tilde{a})$ for $\sin\theta > \sin\omega$)**:
for $\omega, \theta \in (0, \pi)$ with $\sin\theta > \sin\omega$,
$$\sigma_{\mathbb{R}}(T(\tilde{a})) =
  [-\lambda_2, -\lambda_1] \cup [\lambda_1, \lambda_2] \cup \{\cos\theta - \cos\omega\}.$$ -/
theorem spectrum_real_blockToeplitzTildeA_of_sin_gt {ω θ : ℝ}
    (hω : ω ∈ Set.Ioo 0 Real.pi) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hsin : Real.sin ω < Real.sin θ) :
    spectrum ℝ (blockToeplitzTildeA ω θ) =
      Set.Icc (-blockGapOuter ω θ) (-blockGapInner ω θ) ∪
        Set.Icc (blockGapInner ω θ) (blockGapOuter ω θ) ∪
        {Real.cos θ - Real.cos ω} := by
  ext μ
  rw [mem_spectrum_real_blockToeplitzTildeA_iff hω hθ]
  simp only [Set.mem_union, Set.mem_singleton_iff, hsin, true_and]

end LemmaFiveTildeSpectrum

end Papers.arxiv_2601_09392

end
