module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Sobolev Spaces and Their
   Applications to Partial Differential Equations", arXiv:2606.14994 (v1),
   https://arxiv.org/abs/2606.14994v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.Support
public import Papers.arxiv_2606_14994.Defs
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Topology.Separation.Regular
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

/-!
# Sobolev Embedding, Multipliers, Rellich's Theorem, and Local Sobolev Spaces (`arXiv:2606.14994v1`)

Sections 3–4 of Shihan Kanungo, *Sobolev Spaces and Their Applications to Partial Differential
Equations* (`arXiv:2606.14994v1`): Sobolev embedding $H^m(\mathbb{R}^n) \hookrightarrow
C_0^k(\mathbb{R}^n)$ ($m > k + n/2$), $H^\infty \subseteq C^\infty$ corollary, sharp $H^s$
multiplier theorem ($|s| \le a$), Rellich's compact embedding with a single diagonal subsequence
for all $s < m$, and the precompact vs. cutoff characterization of $H^m_{\mathrm{loc}}(U)$.

## Main declarations & source correspondence (`main.tex`)

* Lines 293–312 (Sobolev Embedding): `sobolevEmbeddingConst`, `sobolev_embedding_fourier_l1`,
  `sobolev_embedding_fourier_l1_normalized`, `sobolevEmbeddingCLM`, `sobolevEmbeddingCLM_injective`,
  `sobolevEmbeddingCLM_represents`, `sobolevEmbeddingCLM_ae_eq`, `norm_sobolevEmbeddingCLM_le`.
* Lines 319–324 ($H^\infty \subseteq C^\infty$): `exists_contDiff_of_forall_memSobolev_paper`.
* Lines 329–333 (Multiplier Theorem, repaired $H^s$): `sobolevMultiplierCLM`,
  `norm_sobolevMultiplierCLM_le`, `sobolevMultiplierCLM_toDistr_schwartz`,
  `sobolevMultiplierCLM_eq_smulLeftCLM`, `multiplier_bounded_on_Hs`,
  `schwartz_multiplier_bounded_on_Hs`.
* Lines 339–341 (Rellich's Theorem): `rellich_compact_embedding`.
* Lines 347–354 ($H^m_{\mathrm{loc}}(U)$): `memPrecompactLocalSobolev_iff_memLocalSobolev`.

## Formalization Notes (`README.md#formalization-notes`)

* `main.tex:296`: Part (1a) keeps the normalized constant `sobolevEmbeddingConst n (m - k)` with
  factor $(2\pi)^{-|\alpha|}$; Part (1b) gives the unnormalized $(2\pi)^k$-scaled bound.
* `main.tex:332`: Conclusion states $H^m$ instead of $H^s$ ($|s| \le a$); proved here on $H^s$.
-/

public section

noncomputable section

open Complex Filter FourierTransform Function MeasureTheory Module Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Convolution Distributions ENNReal NNReal Real
  SchwartzMap Topology ZeroAtInfty

namespace Papers.arxiv_2606_14994

/-! ### Private Auxiliary Lemmas -/

private lemma norm_pow_le_jap_rpow {n k j : ℕ} (hj : j ≤ k) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖ξ‖ ^ j ≤ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by
  have h1 : 1 ≤ √(1 + ‖ξ‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [norm_nonneg ξ])
  have hξ : ‖ξ‖ ≤ √(1 + ‖ξ‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  calc ‖ξ‖ ^ j ≤ √(1 + ‖ξ‖ ^ 2) ^ j := pow_le_pow_left₀ (norm_nonneg ξ) hξ j
    _ ≤ √(1 + ‖ξ‖ ^ 2) ^ k := pow_le_pow_right₀ h1 hj
    _ = (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring

private lemma eLpNorm_neg_rpow_eq_ofReal_const {n : ℕ} {d : ℝ} (hd : (n : ℝ) < 2 * d) :
    eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ (-d / 2)) 2 volume =
      ENNReal.ofReal ((∫ ξ : EuclideanSpace ℝ (Fin n), (1 + ‖ξ‖ ^ 2) ^ (-d)) ^ (1 / 2 : ℝ)) := by
  have hc : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ (-d / 2) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
      Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne'
  have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ (-d)) volume :=
    (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
      (r := 2 * d) (by simpa using hd)).congr (.of_forall fun ξ ↦ by dsimp only; congr 1; ring)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hc.aestronglyMeasurable]; simp only [ENNReal.toReal_ofNat]
  have hl : ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ‖(1 + ‖ξ‖ ^ 2) ^ (-d / 2)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ ξ : EuclideanSpace ℝ (Fin n), (1 + ‖ξ‖ ^ 2) ^ (-d)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun ξ ↦ ?_
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hpos.le _) zero_le_two,
      ← Real.rpow_mul hpos.le]; congr 2; ring
  rw [hl, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)]

private lemma eq_of_continuous_of_integral_schwartz_eq {n : ℕ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℂ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (h : ∀ η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ∫ x, η x * g₁ x = ∫ x, η x * g₂ x) : g₁ = g₂ := by
  refine (hg₁.ae_eq_iff_eq volume hg₂).1 (ae_eq_of_integral_contDiff_smul_eq
    hg₁.locallyIntegrable hg₂.locallyIntegrable fun ψ hψ hψc ↦ ?_)
  let η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    (hψc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψ)
  simpa only [show ∀ x, η x = (ψ x : ℂ) from fun _ ↦ rfl, Complex.real_smul, smul_eq_mul] using h η

private lemma integral_fourierInv_schwartz_mul {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : Integrable h volume) (η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ ξ, (𝓕⁻ η) ξ * h ξ = ∫ x, η x * 𝓕⁻ h x := by
  let w : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (memLp_one_iff_integrable.2 hh).toLp _
  have hw := Lp.fourierInv_toTemperedDistribution_apply w hh
    (memLp_one_iff_integrable.2 hh).coeFn_toLp η
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at hw
  have hl : ∫ ξ, (𝓕⁻ η) ξ • w ξ = ∫ ξ, (𝓕⁻ η) ξ * h ξ :=
    integral_congr_ae ((memLp_one_iff_integrable.2 hh).coeFn_toLp.mono fun ξ hξ ↦ by
      change (𝓕⁻ η) ξ • (memLp_one_iff_integrable.2 hh).toLp h ξ = _; rw [hξ, smul_eq_mul])
  simpa only [smul_eq_mul] using hl.symm.trans hw

/-! ### Section 1: The Sobolev Embedding Theorem (`main.tex:293-312`) -/

/-- The normalized Sobolev embedding constant
$C_{n,d} = \left(\int_{\mathbb{R}^n} (1 + |\xi|^2)^{-d}\, d\xi\right)^{1/2}$ depending only on
the dimension $n$ and the Sobolev excess $d = m - k$. -/
def sobolevEmbeddingConst (n : ℕ) (d : ℝ) : ℝ :=
  (∫ ξ : EuclideanSpace ℝ (Fin n), (1 + ‖ξ‖ ^ 2) ^ (-d)) ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `sobolevEmbeddingConst`. -/
theorem sobolevEmbeddingConst_def (n : ℕ) (d : ℝ) :
    sobolevEmbeddingConst n d =
      (∫ ξ : EuclideanSpace ℝ (Fin n), (1 + ‖ξ‖ ^ 2) ^ (-d)) ^ (1 / 2 : ℝ) := by rfl

/-- `sobolevEmbeddingConst` is always nonnegative. -/
theorem sobolevEmbeddingConst_nonneg (n : ℕ) (d : ℝ) : 0 ≤ sobolevEmbeddingConst n d := by
  rw [sobolevEmbeddingConst_def]; exact Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _

private lemma weighted_fourier_l1_bound {n k : ℕ} {m : ℝ} (hm : (k : ℝ) + (n : ℝ) / 2 < m)
    (f : H^{m}(EuclideanSpace ℝ (Fin n), ℂ))
    {v : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hv : 𝓕 f.toDistr = (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) * ‖v ξ‖) volume ∧
      ∫ ξ : EuclideanSpace ℝ (Fin n), (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) * ‖v ξ‖ ≤
        sobolevEmbeddingConst n (m - (k : ℝ)) * ‖f‖ := by
  have hf := f.memSobolev_toDistr
  have hf_eq : hf.toBesselPotentialSpace = f := BesselPotentialSpace.ext (by simp)
  have hd : (n : ℝ) < 2 * (m - (k : ℝ)) := by linarith
  have hw_L2 : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖ξ‖ ^ 2) ^ (-(m - (k : ℝ)) / 2)) 2 volume :=
    TauCeti.memLp_rpow_neg_one_add_norm_sq volume (s := m - (k : ℝ)) (by simpa using hd)
  have hwt_int : Integrable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) • v ξ) volume :=
    (memLp_one_iff_integrable.1 (hw_L2.smul (hf.memLp_one_add_norm_sq_rpow_smul hv))).congr
      (.of_forall fun ξ ↦ by
        dsimp only; rw [Pi.smul_apply', smul_smul, ← Real.rpow_add (by positivity)]; congr 2; ring)
  have hnorm_eq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) * ‖v ξ‖) =
      fun ξ ↦ ‖(1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) • v ξ‖ :=
    funext fun ξ ↦ by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine ⟨hnorm_eq ▸ hwt_int.norm, ?_⟩
  rw [hnorm_eq, integral_norm_eq_lintegral_eNorm hwt_int.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm hwt_int.aestronglyMeasurable]
  have hcs :=
    TauCeti.eLpNorm_one_le_eLpNorm_rpow_neg_one_add_norm_sq_mul_eLpNorm_one_add_norm_sq_rpow_smul
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (m - (k : ℝ))
      (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) • v ξ)
  have hcomb : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖ξ‖ ^ 2) ^ ((m - (k : ℝ)) / 2) • ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) • v ξ)) =
      fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (m / 2) • v ξ :=
    funext fun ξ ↦ by rw [smul_smul, ← Real.rpow_add (by positivity)]; congr 2; ring
  rw [hcomb, hf.eLpNorm_one_add_norm_sq_rpow_smul_eq_enorm_toBesselPotentialSpace hv, hf_eq,
    eLpNorm_neg_rpow_eq_ofReal_const hd, ← sobolevEmbeddingConst_def, ← ofReal_norm,
    ← ENNReal.ofReal_mul (sobolevEmbeddingConst_nonneg n (m - (k : ℝ)))] at hcs
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (sobolevEmbeddingConst_nonneg _ _) (norm_nonneg _)) hcs

/-- **Sobolev Embedding Theorem, Part (1a) (normalized form).** For $m > k + n/2$,
$f \in H^m(\mathbb{R}^n)$, and $|\alpha| \le k$, $\widehat{\partial^\alpha f}$ is represented by an
$L^1$ function $g$ with $(2\pi)^{-|\alpha|} \|g\|_{L^1} \le C_{n, m - k} \|f\|_{H^m}$. -/
theorem sobolev_embedding_fourier_l1_normalized {n k : ℕ} {m : ℝ}
    (hm : (k : ℝ) + (n : ℝ) / 2 < m) (f : H^{m}(EuclideanSpace ℝ (Fin n), ℂ))
    (α : MultiIndex n) (hα : multiIndexAbs α ≤ k) :
    ∃ g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      𝓕 (partialDerivTemperedCLM α f.toDistr) = (g : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ∧
        (2 * π) ^ (-(multiIndexAbs α : ℤ)) * ‖g‖ ≤
          sobolevEmbeddingConst n (m - (k : ℝ)) * ‖f‖ := by
  obtain ⟨v, hv⟩ := f.memSobolev_toDistr.fourier_memL1
    (by simp; linarith [k.cast_nonneg (α := ℝ)])
  obtain ⟨hwt_int, hwt_le⟩ := weighted_fourier_l1_bound hm f hv
  let M : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ complexSymbolMonomial ((2 * π) • ξ) α
  have hM_tg : M.HasTemperateGrowth := hasTemperateGrowth_complexSymbolMonomial_two_pi α
  have hpt : ∀ ξ, ‖M ξ * v ξ‖ ≤
      (2 * π) ^ multiIndexAbs α * ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) * ‖v ξ‖) := fun ξ ↦ by
    have hM : ‖M ξ‖ = (2 * π) ^ multiIndexAbs α * |multiIndexPow ξ α| := by
      dsimp only [M]; rw [complexSymbolMonomial_smul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_complexSymbolMonomial]
    rw [norm_mul, hM, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((abs_multiIndexPow_le_norm_pow ξ α).trans (norm_pow_le_jap_rpow hα ξ))
      (norm_nonneg _)) (by positivity)
  have hMv_int : Integrable (fun ξ ↦ M ξ * v ξ) volume :=
    (hwt_int.const_mul _).mono'
      (hM_tg.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) (.of_forall hpt)
  let g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (memLp_one_iff_integrable.2 hMv_int).toLp _
  refine ⟨g, ?_, ?_⟩
  · rw [fourier_partialDerivTemperedCLM α f.toDistr, hv]; ext η
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply hM_tg v η, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae ((memLp_one_iff_integrable.2 hMv_int).coeFn_toLp.mono fun ξ hξ ↦ by
      simp only [g, hξ, smul_eq_mul])
  · have hg_norm : ‖g‖ = ∫ ξ, ‖M ξ * v ξ‖ := by
      rw [L1.norm_eq_integral_norm]
      exact integral_congr_ae
        ((memLp_one_iff_integrable.2 hMv_int).coeFn_toLp.mono fun ξ hξ ↦ congrArg norm hξ)
    have hcancel : (2 * π) ^ (-(multiIndexAbs α : ℤ)) * (2 * π) ^ multiIndexAbs α = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos (by positivity : (0 : ℝ) < 2 * π) _).ne']
    rw [hg_norm]
    calc (2 * π) ^ (-(multiIndexAbs α : ℤ)) * ∫ ξ, ‖M ξ * v ξ‖
        ≤ (2 * π) ^ (-(multiIndexAbs α : ℤ)) *
            ∫ ξ, (2 * π) ^ multiIndexAbs α * ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) * ‖v ξ‖) :=
          mul_le_mul_of_nonneg_left (integral_mono hMv_int.norm (hwt_int.const_mul _) hpt)
            (by positivity)
      _ = ((2 * π) ^ (-(multiIndexAbs α : ℤ)) * (2 * π) ^ multiIndexAbs α) *
            ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) * ‖v ξ‖ := by rw [integral_const_mul, mul_assoc]
      _ ≤ sobolevEmbeddingConst n (m - (k : ℝ)) * ‖f‖ := by rwa [hcancel, one_mul]

/-- **Sobolev Embedding Theorem, Part (1b) (unnormalized $L^1$ bound).** For $m > k + n/2$, there
exists $C > 0$ such that $\|\widehat{\partial^\alpha f}\|_{L^1} \le C \|f\|_{H^m}$ for all
$f \in H^m(\mathbb{R}^n)$ and $|\alpha| \le k$. -/
theorem sobolev_embedding_fourier_l1 {n k : ℕ} {m : ℝ} (hm : (k : ℝ) + (n : ℝ) / 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : H^{m}(EuclideanSpace ℝ (Fin n), ℂ)) (α : MultiIndex n),
      multiIndexAbs α ≤ k →
        ∃ g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))),
          𝓕 (partialDerivTemperedCLM α f.toDistr) = (g : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ∧
            ‖g‖ ≤ C * ‖f‖ := by
  let C : ℝ := (2 * π) ^ k * max 1 (sobolevEmbeddingConst n (m - (k : ℝ)))
  have h2pi_ge : (1 : ℝ) ≤ 2 * π := by linarith [Real.one_le_pi_div_two]
  refine ⟨C, by positivity, fun f α hα ↦ ?_⟩
  obtain ⟨g, hg_eq, hg_bd⟩ := sobolev_embedding_fourier_l1_normalized hm f α hα
  have hcancel : (2 * π) ^ multiIndexAbs α * (2 * π) ^ (-(multiIndexAbs α : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_pos (by positivity : (0 : ℝ) < 2 * π) _).ne']
  refine ⟨g, hg_eq, ?_⟩
  calc ‖g‖ = (2 * π) ^ multiIndexAbs α * ((2 * π) ^ (-(multiIndexAbs α : ℤ)) * ‖g‖) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ ≤ (2 * π) ^ multiIndexAbs α * (sobolevEmbeddingConst n (m - (k : ℝ)) * ‖f‖) :=
        mul_le_mul_of_nonneg_left hg_bd (by positivity)
    _ ≤ (2 * π) ^ k * (max 1 (sobolevEmbeddingConst n (m - (k : ℝ))) * ‖f‖) :=
        mul_le_mul (pow_le_pow_right₀ h2pi_ge hα)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
          (mul_nonneg (sobolevEmbeddingConst_nonneg _ _) (norm_nonneg _)) (by positivity)
    _ = C * ‖f‖ := by ring

private lemma exists_c0k_rep {n k : ℕ} {m : ℝ} (hm : (k : ℝ) + (n : ℝ) / 2 < m)
    (f : H^{m}(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∃ g : C0kSpace n k,
      (∀ η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), f.toDistr η = ∫ x, η x * g x) ∧
      ‖g‖ ≤ (2 * π) ^ k * sobolevEmbeddingConst n (m - (k : ℝ)) * ‖f‖ := by
  obtain ⟨v, hv⟩ := f.memSobolev_toDistr.fourier_memL1
    (by simp; linarith [k.cast_nonneg (α := ℝ)])
  obtain ⟨hwt_int, hwt_le⟩ := weighted_fourier_l1_bound hm f hv
  let vneg : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ (v : EuclideanSpace ℝ (Fin n) → ℂ) (-ξ)
  have hvneg_int : Integrable vneg volume := (L1.integrable_coeFn v).comp_neg
  have hmom_v : ∀ j ≤ k, Integrable (fun ξ ↦ ‖ξ‖ ^ j * ‖v ξ‖) volume := fun j hj ↦
    hwt_int.mono' ((continuous_norm.pow j).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable v).norm) (.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (norm_pow_le_jap_rpow hj ξ) (norm_nonneg _))
  have hmom : ∀ (j : ℕ), (j : ℕ∞) ≤ (k : ℕ∞) →
      Integrable (fun ξ ↦ ‖ξ‖ ^ j * ‖vneg ξ‖) volume := fun j hj ↦ by
    simpa only [vneg, norm_neg] using (hmom_v j (by exact_mod_cast hj)).comp_neg
  have hinv_eq : 𝓕⁻ (v : EuclideanSpace ℝ (Fin n) → ℂ) = 𝓕 vneg :=
    Real.fourierInv_eq_fourier_comp_neg _
  have hderiv : ∀ j ≤ k, iteratedFDeriv ℝ j (𝓕⁻ (v : EuclideanSpace ℝ (Fin n) → ℂ)) =
      𝓕 (fun ξ ↦ VectorFourier.fourierPowSMulRight (innerSL ℝ) vneg ξ j) := fun j hj ↦
    hinv_eq ▸ Real.iteratedFDeriv_fourier hmom hvneg_int.aestronglyMeasurable (by exact_mod_cast hj)
  let g : C0kSpace n k :=
    { toFun := 𝓕⁻ (v : EuclideanSpace ℝ (Fin n) → ℂ)
      contDiff' := hinv_eq ▸ Real.contDiff_fourier (N := k) hmom
      zero_at_infty' := fun j hj ↦ hderiv j hj ▸ tendsto_integral_exp_inner_smul_cocompact _ }
  refine ⟨g, fun η ↦ ?_, ?_⟩
  · have hinv : f.toDistr = 𝓕⁻ (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
      rw [← hv, FourierTransform.fourierInv_fourier_eq]
    rw [hinv, Lp.fourierInv_toTemperedDistribution_apply v (L1.integrable_coeFn v) .rfl η]; rfl
  · have hC : 0 ≤ (2 * π) ^ k * sobolevEmbeddingConst n (m - (k : ℝ)) * ‖f‖ :=
      mul_nonneg (mul_nonneg (by positivity) (sobolevEmbeddingConst_nonneg _ _)) (norm_nonneg _)
    refine C0kSpace.norm_le_of_forall_iteratedFDeriv_le g hC fun j hj x ↦ ?_
    change ‖iteratedFDeriv ℝ j (𝓕⁻ (v : EuclideanSpace ℝ (Fin n) → ℂ)) x‖ ≤ _; rw [hderiv j hj]
    have h2pi_ge : (1 : ℝ) ≤ 2 * π := by linarith [Real.one_le_pi_div_two]
    have hF_int := VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ)
      (hmom j (by exact_mod_cast hj)) hvneg_int.aestronglyMeasurable
    have hnorm_le : ∀ ξ, ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) vneg ξ j‖ ≤
        (2 * π) ^ j * (‖ξ‖ ^ j * ‖vneg ξ‖) := fun ξ ↦ by
      refine (VectorFourier.norm_fourierPowSMulRight_le (innerSL ℝ) vneg ξ j).trans ?_
      rw [mul_pow, mul_assoc]
      have h1 : (2 * π) ^ j * ‖innerSL (E := EuclideanSpace ℝ (Fin n)) ℝ‖ ^ j ≤ (2 * π) ^ j := by
        simpa only [one_pow, mul_one] using mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_innerSL_le ℝ) j) (pow_nonneg (by positivity) j)
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    calc ‖𝓕 (fun ξ ↦ VectorFourier.fourierPowSMulRight (innerSL ℝ) vneg ξ j) x‖
        ≤ ∫ ξ, ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) vneg ξ j‖ :=
          Real.norm_fourier_le_integral_norm _ x
      _ ≤ ∫ ξ, (2 * π) ^ j * (‖ξ‖ ^ j * ‖vneg ξ‖) :=
          integral_mono hF_int.norm ((hmom j (by exact_mod_cast hj)).const_mul _) hnorm_le
      _ = (2 * π) ^ j * ∫ ξ, ‖ξ‖ ^ j * ‖v ξ‖ := by
          rw [integral_const_mul]; congr 1
          simpa only [vneg, norm_neg] using
            integral_neg_eq_self (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ j * ‖v ξ‖) volume
      _ ≤ (2 * π) ^ j * ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) * ‖v ξ‖ :=
          mul_le_mul_of_nonneg_left (integral_mono (hmom_v j hj) hwt_int fun ξ ↦
            mul_le_mul_of_nonneg_right (norm_pow_le_jap_rpow hj ξ) (norm_nonneg _)) (by positivity)
      _ ≤ (2 * π) ^ k * (sobolevEmbeddingConst n (m - (k : ℝ)) * ‖f‖) :=
          mul_le_mul (pow_le_pow_right₀ h2pi_ge hj) hwt_le
            (integral_nonneg fun _ ↦ by positivity) (by positivity)
      _ = (2 * π) ^ k * sobolevEmbeddingConst n (m - (k : ℝ)) * ‖f‖ := by ring

private lemma integrable_schwartz_mul_c0k {n k : ℕ}
    (η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (g : C0kSpace n k) :
    Integrable (fun x ↦ η x * g x) volume :=
  (η.integrable.norm.const_mul ‖g‖).mono'
    (η.continuous.aestronglyMeasurable.mul g.contDiff.continuous.aestronglyMeasurable)
    (.of_forall fun x ↦ by
      have hg0 : ‖g x‖ ≤ ‖g‖ := by
        simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
          LinearIsometryEquiv.norm_map] using g.norm_iteratedFDeriv_le (Nat.zero_le k) x
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hg0 (norm_nonneg _))

/-- **Sobolev Embedding Theorem, Part (2).** For $m > k + n/2$, the continuous linear embedding
$H^m(\mathbb{R}^n, \mathbb{C}) \hookrightarrow C_0^k(\mathbb{R}^n, \mathbb{C})$ sending each
Sobolev distribution $f$ to its unique $C_0^k$ representative. -/
def sobolevEmbeddingCLM {n k : ℕ} {m : ℝ} (hm : (k : ℝ) + (n : ℝ) / 2 < m) :
    H^{m}(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] C0kSpace n k :=
  LinearMap.mkContinuous
    { toFun f := (exists_c0k_rep hm f).choose
      map_add' f₁ f₂ := C0kSpace.ext <| congrFun <| eq_of_continuous_of_integral_schwartz_eq
        ((exists_c0k_rep hm (f₁ + f₂)).choose.contDiff.continuous)
        (((exists_c0k_rep hm f₁).choose + (exists_c0k_rep hm f₂).choose).contDiff.continuous)
        fun η ↦ by
          rw [← (exists_c0k_rep hm (f₁ + f₂)).choose_spec.1 η, BesselPotentialSpace.toDistr_add,
            add_apply, (exists_c0k_rep hm f₁).choose_spec.1 η,
            (exists_c0k_rep hm f₂).choose_spec.1 η]
          simp only [C0kSpace.coe_add, Pi.add_apply, mul_add]
          exact (integral_add (integrable_schwartz_mul_c0k η _)
            (integrable_schwartz_mul_c0k η _)).symm
      map_smul' c f := C0kSpace.ext <| congrFun <| eq_of_continuous_of_integral_schwartz_eq
        ((exists_c0k_rep hm (c • f)).choose.contDiff.continuous)
        ((c • (exists_c0k_rep hm f).choose).contDiff.continuous) fun η ↦ by
          rw [← (exists_c0k_rep hm (c • f)).choose_spec.1 η, BesselPotentialSpace.toDistr_smul,
            smul_apply, smul_eq_mul, (exists_c0k_rep hm f).choose_spec.1 η, ← integral_const_mul]
          exact integral_congr_ae (.of_forall fun x ↦ by
            simp only [RingHom.id_apply, C0kSpace.coe_smul, Pi.smul_apply, smul_eq_mul]; ring) }
    ((2 * π) ^ k * sobolevEmbeddingConst n (m - (k : ℝ)))
    fun f ↦ (exists_c0k_rep hm f).choose_spec.2

/-- The $C_0^k$ representative produced by `sobolevEmbeddingCLM` represents $f$ as a tempered
distribution: $\langle f, \eta \rangle = \int_{\mathbb{R}^n} \eta(x)\, g(x)\, dx$. -/
theorem sobolevEmbeddingCLM_represents {n k : ℕ} {m : ℝ} (hm : (k : ℝ) + (n : ℝ) / 2 < m)
    (f : H^{m}(EuclideanSpace ℝ (Fin n), ℂ)) (η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    f.toDistr η = ∫ x, η x * sobolevEmbeddingCLM hm f x :=
  (exists_c0k_rep hm f).choose_spec.1 η

/-- Quantitative operator norm bound for `sobolevEmbeddingCLM`. -/
theorem norm_sobolevEmbeddingCLM_le {n k : ℕ} {m : ℝ} (hm : (k : ℝ) + (n : ℝ) / 2 < m) :
    ‖sobolevEmbeddingCLM hm‖ ≤ (2 * π) ^ k * sobolevEmbeddingConst n (m - (k : ℝ)) :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (by positivity) (sobolevEmbeddingConst_nonneg _ _)) _

/-- The $C_0^k$ representative agrees almost everywhere with the underlying $L^2$ function of
$f \in H^m \subseteq H^0 = L^2$. -/
theorem sobolevEmbeddingCLM_ae_eq {n k : ℕ} {m : ℝ} (hm : (k : ℝ) + (n : ℝ) / 2 < m)
    (f : H^{m}(EuclideanSpace ℝ (Fin n), ℂ)) :
    (BesselPotentialSpace.inclusion
        (by linarith [k.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)] : (0 : ℝ) ≤ m) f).toLp
      =ᵐ[volume] sobolevEmbeddingCLM hm f := by
  set f₀ := BesselPotentialSpace.inclusion
    (by linarith [k.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)] : (0 : ℝ) ≤ m) f
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq f₀.toLp
    (sobolevEmbeddingCLM hm f).contDiff.continuous.locallyIntegrable fun η ↦ ?_
  have h0 : (f₀.toLp : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = f.toDistr := by
    rw [← f₀.bessel_toDistr_eq_toLp, TemperedDistribution.besselPotential_zero,
      ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_inclusion]
  rw [h0, sobolevEmbeddingCLM_represents hm f η]; rfl

/-- The Sobolev embedding `sobolevEmbeddingCLM` is injective. -/
theorem sobolevEmbeddingCLM_injective {n k : ℕ} {m : ℝ} (hm : (k : ℝ) + (n : ℝ) / 2 < m) :
    Function.Injective (sobolevEmbeddingCLM hm) := fun f₁ f₂ hEq ↦ by
  refine BesselPotentialSpace.ext ?_; ext η
  rw [sobolevEmbeddingCLM_represents hm f₁ η, sobolevEmbeddingCLM_represents hm f₂ η, hEq]

/-! ### Section 2: Smoothness Corollary (`main.tex:319-324`) -/

/-- **Corollary (`cor: infinite L2 differentiable implies Cinfty`).** If a tempered distribution $u$
belongs to $H^m(\mathbb{R}^n)$ for every $m \in \mathbb{R}$, then $u$ is represented by a smooth
function $g \in C^\infty(\mathbb{R}^n, \mathbb{C})$ whose derivatives of every order vanish at
infinity. -/
theorem exists_contDiff_of_forall_memSobolev_paper {n : ℕ}
    {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} (hu : ∀ m : ℝ, u.MemSobolev m 2) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ k : ℕ, Tendsto (iteratedFDeriv ℝ k g) (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0)) ∧
      ∀ η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), u η = ∫ x, η x * g x := by
  let gk (k : ℕ) : C0kSpace n k :=
    sobolevEmbeddingCLM (k := k) (m := (k : ℝ) + (n : ℝ) / 2 + 1) (by linarith)
      (hu ((k : ℝ) + (n : ℝ) / 2 + 1)).toBesselPotentialSpace
  have hrep (k : ℕ) (η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : u η = ∫ x, η x * gk k x := by
    simpa only [TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr] using
      sobolevEmbeddingCLM_represents (k := k) (m := (k : ℝ) + (n : ℝ) / 2 + 1) (by linarith)
        (hu ((k : ℝ) + (n : ℝ) / 2 + 1)).toBesselPotentialSpace η
  have hagree (k : ℕ) : (gk 0 : EuclideanSpace ℝ (Fin n) → ℂ) = gk k :=
    eq_of_continuous_of_integral_schwartz_eq (gk 0).contDiff.continuous (gk k).contDiff.continuous
      fun η ↦ by rw [← hrep 0 η, ← hrep k η]
  exact ⟨gk 0, contDiff_infty.2 fun k ↦ hagree k ▸ (gk k).contDiff,
    fun k ↦ hagree k ▸ (gk k).iteratedFDeriv_zero_at_infty le_rfl, hrep 0⟩

/-! ### Section 3: The Sobolev Multiplier Theorem (`main.tex:329-333`) -/

private def fourierWeightedLI (n : ℕ) (s : ℝ) :
    H^{s}(EuclideanSpace ℝ (Fin n), ℂ) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (BesselPotentialSpace.toLpₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ s 2).trans
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ)

private lemma fourierWeightedLI_apply (n : ℕ) (s : ℝ) (u : H^{s}(EuclideanSpace ℝ (Fin n), ℂ)) :
    fourierWeightedLI n s u = 𝓕 u.toLp := by
  rw [fourierWeightedLI, LinearIsometryEquiv.trans_apply, BesselPotentialSpace.toLpₗᵢ_apply]; rfl

private lemma rpow_neg_mul_rpow_self {n : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)),
    neg_div, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]

private lemma fourierWeightedLI_toBessel (n : ℕ) (s : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (fourierWeightedLI n s (SchwartzMap.toBesselPotentialSpaceCLM s 2 f) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * 𝓕 f ξ := by
  have hw : (fun x : EuclideanSpace ℝ (Fin n) ↦
      (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have h : fourierWeightedLI n s (SchwartzMap.toBesselPotentialSpaceCLM s 2 f) =
      (SchwartzMap.smulLeftCLM ℂ (fun x ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 f)).toLp 2 := by
    rw [fourierWeightedLI_apply, SchwartzMap.toLp_toBesselPotentialSpaceCLM,
      SchwartzMap.toLp_fourier_eq, SchwartzMap.fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq]
  rw [h]; filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.smulLeftCLM ℂ
    (fun x : EuclideanSpace ℝ (Fin n) ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
    (𝓕 f)) 2 volume] with ξ hξ
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hw, smul_eq_mul]

private def multKernel {n : ℕ} (s : ℝ) (φHat : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ η : EuclideanSpace ℝ (Fin n)) : ℂ →L[ℂ] ℂ :=
  ((((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * φHat (ξ - η)) •
    ContinuousLinearMap.id ℂ ℂ

private lemma norm_multKernel_le {n : ℕ} {a s : ℝ} (hs : |s| ≤ a)
    (φHat : EuclideanSpace ℝ (Fin n) → ℂ) (ξ η : EuclideanSpace ℝ (Fin n)) :
    ‖multKernel s φHat ξ η‖ ≤
      2 ^ (|s| / 2) * ((1 + ‖ξ - η‖ ^ 2) ^ (a / 2) * ‖φHat (ξ - η)‖) := by
  have hw : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖η‖ ^ 2) ^ (-s / 2) := by positivity
  refine (norm_smul_le _ (ContinuousLinearMap.id ℂ ℂ)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  have hP := TauCeti.one_add_norm_sq_rpow_mul_rpow_le_mul_sub_left s s ξ η
  simp only [sub_self, zero_div, Real.rpow_zero, mul_one] at hP
  have ha : (1 + ‖ξ - η‖ ^ 2) ^ (|s| / 2) ≤ (1 + ‖ξ - η‖ ^ 2) ^ (a / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ - η‖]) (by linarith)
  calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖η‖ ^ 2) ^ (-s / 2) * ‖φHat (ξ - η)‖
      ≤ 2 ^ (|s| / 2) * (1 + ‖ξ - η‖ ^ 2) ^ (|s| / 2) * ‖φHat (ξ - η)‖ := by gcongr
    _ ≤ 2 ^ (|s| / 2) * (1 + ‖ξ - η‖ ^ 2) ^ (a / 2) * ‖φHat (ξ - η)‖ := by gcongr
    _ = 2 ^ (|s| / 2) * ((1 + ‖ξ - η‖ ^ 2) ^ (a / 2) * ‖φHat (ξ - η)‖) := by ring

private lemma multKernel_aestronglyMeasurable {n : ℕ} (s : ℝ)
    {φHat : EuclideanSpace ℝ (Fin n) → ℂ} (hφHat : AEStronglyMeasurable φHat volume) :
    AEStronglyMeasurable (uncurry (multKernel s φHat)) (volume.prod volume) := by
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (((1 + ‖p.1‖ ^ 2) ^ (s / 2) * (1 + ‖p.2‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (((continuous_const.add (continuous_fst.norm.pow 2)).rpow_const fun p ↦
        Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖p.1‖)).ne').mul
      ((continuous_const.add (continuous_snd.norm.pow 2)).rpow_const fun p ↦
        Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖p.2‖)).ne'))
  exact (hc.aestronglyMeasurable.mul (hφHat.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_sub_of_right_invariant volume volume))).smul aestronglyMeasurable_const

private lemma multKernel_schur_bounds {n : ℕ} {a s : ℝ} (hs : |s| ≤ a)
    {φHat : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφHat_wt : Integrable (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (a / 2) * ‖φHat ξ‖) volume) :
    let M : ℝ≥0 := (2 ^ (|s| / 2) * ∫ ζ : EuclideanSpace ℝ (Fin n),
      (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖φHat ζ‖).toNNReal
    (∀ ξ, ∫⁻ η, ‖multKernel s φHat ξ η‖ₑ ≤ M) ∧ (∀ η, ∫⁻ ξ, ‖multKernel s φHat ξ η‖ₑ ≤ M) := by
  intro M
  let B (ζ : EuclideanSpace ℝ (Fin n)) : ℝ :=
    2 ^ (|s| / 2) * ((1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖φHat ζ‖)
  have hB_lint : ∫⁻ ζ, ENNReal.ofReal (B ζ) = (M : ℝ≥0∞) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hφHat_wt.const_mul _)
      (.of_forall fun _ ↦ by positivity)]
    simp only [M, integral_const_mul, ENNReal.ofReal]
  have hle (ξ η) : ‖multKernel s φHat ξ η‖ₑ ≤ ENNReal.ofReal (B (ξ - η)) := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_multKernel_le hs φHat ξ η)
  exact ⟨fun ξ ↦ (lintegral_mono (hle ξ)).trans_eq
      ((lintegral_sub_left_eq_self (fun ζ ↦ ENNReal.ofReal (B ζ)) ξ).trans hB_lint),
    fun η ↦ (lintegral_mono fun ξ ↦ hle ξ η).trans_eq
      ((lintegral_sub_right_eq_self (fun ζ ↦ ENNReal.ofReal (B ζ)) η).trans hB_lint)⟩

private def multOp {n : ℕ} {a s : ℝ} {φHat : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφHat_meas : AEStronglyMeasurable φHat volume)
    (hφHat_wt : Integrable (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (a / 2) * ‖φHat ξ‖) volume) (hs : |s| ≤ a) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  TauCeti.integralOperatorLp (multKernel s φHat) 2
    (multKernel_aestronglyMeasurable s hφHat_meas)
    (.of_forall (multKernel_schur_bounds hs hφHat_wt).1)
    (.of_forall (multKernel_schur_bounds hs hφHat_wt).2)

private lemma integrable_of_weighted_rpow {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {φHat : EuclideanSpace ℝ (Fin n) → ℂ} (hφHat_meas : AEStronglyMeasurable φHat volume)
    (hφHat_wt : Integrable (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (a / 2) * ‖φHat ξ‖) volume) :
    Integrable φHat volume :=
  hφHat_wt.mono' hφHat_meas (.of_forall fun ξ ↦ by
    have h1 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (a / 2) :=
      Real.one_le_rpow (by linarith [sq_nonneg ‖ξ‖]) (by positivity)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg (φHat ξ)))

private lemma eq_fourierInv_of_fourier_eq {n : ℕ} {φ : C₀(EuclideanSpace ℝ (Fin n), ℂ)}
    {φHat : EuclideanSpace ℝ (Fin n) → ℂ} (hφHat_int : Integrable φHat volume)
    (hφ_fourier : ∀ η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ∫ x, 𝓕 η x * φ x = ∫ ξ, η ξ * φHat ξ) :
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) = 𝓕⁻ φHat :=
  eq_of_continuous_of_integral_schwartz_eq φ.continuous hφHat_int.continuous_fourierInv fun ψ ↦ by
    have h1 := hφ_fourier (𝓕⁻ ψ); rw [FourierTransform.fourier_fourierInv_eq] at h1
    rw [h1, integral_fourierInv_schwartz_mul hφHat_int ψ]

/-- **Sobolev Multiplier Operator on $H^s(\mathbb{R}^n, \mathbb{C})$.** Given a frequency symbol
`φHat` with $\int (1 + |\xi|^2)^{a/2} |\widehat{\phi}(\xi)|\, d\xi < \infty$ and $|s| \le a$, this
constructs the bounded multiplication operator $f \mapsto \phi f$ on $H^s(\mathbb{R}^n, \mathbb{C})$
by conjugating the Fourier-side Schur integral operator by the weighted Fourier isometry. -/
def sobolevMultiplierCLM {n : ℕ} {a s : ℝ} {φHat : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφHat_meas : AEStronglyMeasurable φHat volume)
    (hφHat_wt : Integrable (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (a / 2) * ‖φHat ξ‖) volume) (hs : |s| ≤ a) :
    H^{s}(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] H^{s}(EuclideanSpace ℝ (Fin n), ℂ) :=
  ((fourierWeightedLI n s).symm.toContinuousLinearEquiv : _ →L[ℂ] _) ∘L
    multOp hφHat_meas hφHat_wt hs ∘L
    ((fourierWeightedLI n s).toContinuousLinearEquiv : _ →L[ℂ] _)

/-- Quantitative operator norm bound for `sobolevMultiplierCLM` via Peetre's inequality and
Schur's test:
$\|M_\phi\|_{H^s \to H^s} \le 2^{|s|/2} \int (1 + |\xi|^2)^{a/2} |\widehat{\phi}(\xi)|\, d\xi$. -/
theorem norm_sobolevMultiplierCLM_le {n : ℕ} {a s : ℝ} {φHat : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφHat_meas : AEStronglyMeasurable φHat volume)
    (hφHat_wt : Integrable (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (a / 2) * ‖φHat ξ‖) volume) (hs : |s| ≤ a) :
    ‖sobolevMultiplierCLM hφHat_meas hφHat_wt hs‖ ≤
      2 ^ (|s| / 2) * ∫ ξ : EuclideanSpace ℝ (Fin n), (1 + ‖ξ‖ ^ 2) ^ (a / 2) * ‖φHat ξ‖ := by
  have hM : 0 ≤ 2 ^ (|s| / 2) *
      ∫ ξ : EuclideanSpace ℝ (Fin n), (1 + ‖ξ‖ ^ 2) ^ (a / 2) * ‖φHat ξ‖ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hK : ‖multOp hφHat_meas hφHat_wt hs‖ ≤ 2 ^ (|s| / 2) *
      ∫ ξ : EuclideanSpace ℝ (Fin n), (1 + ‖ξ‖ ^ 2) ^ (a / 2) * ‖φHat ξ‖ :=
    TauCeti.norm_integralOperatorLp_le_max.trans_eq (by rw [max_self, Real.coe_toNNReal _ hM])
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u ↦ ?_
  calc ‖sobolevMultiplierCLM hφHat_meas hφHat_wt hs u‖
      = ‖multOp hφHat_meas hφHat_wt hs (fourierWeightedLI n s u)‖ :=
        (fourierWeightedLI n s).symm.norm_map _
    _ ≤ ‖multOp hφHat_meas hφHat_wt hs‖ * ‖u‖ := by
        simpa only [(fourierWeightedLI n s).norm_map] using
          (multOp hφHat_meas hφHat_wt hs).le_opNorm (fourierWeightedLI n s u)
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (norm_nonneg u)

private lemma sobolevMultiplierCLM_toDistr_of_inv {n : ℕ} {a s : ℝ}
    {φ : C₀(EuclideanSpace ℝ (Fin n), ℂ)} {φHat : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφHat_int : Integrable φHat volume) (hφ_inv : (φ : EuclideanSpace ℝ (Fin n) → ℂ) = 𝓕⁻ φHat)
    (hφHat_wt : Integrable (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (a / 2) * ‖φHat ξ‖) volume)
    (hs : |s| ≤ a) (f η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (sobolevMultiplierCLM hφHat_int.aestronglyMeasurable hφHat_wt hs
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 f)).toDistr η = ∫ x, η x * (φ x * f x) := by
  let u := sobolevMultiplierCLM hφHat_int.aestronglyMeasurable hφHat_wt hs
    (SchwartzMap.toBesselPotentialSpaceCLM s 2 f)
  let Fu : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := fourierWeightedLI n s u
  have hu_fw : Fu = multOp hφHat_int.aestronglyMeasurable hφHat_wt hs
      (fourierWeightedLI n s (SchwartzMap.toBesselPotentialSpaceCLM s 2 f)) :=
    (fourierWeightedLI n s).apply_symm_apply _
  let fHat : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕 f
  let conv : EuclideanSpace ℝ (Fin n) → ℂ :=
    φHat ⋆[ContinuousLinearMap.mul ℂ ℂ] (fHat : EuclideanSpace ℝ (Fin n) → ℂ)
  have hconv_int : Integrable conv volume :=
    hφHat_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) fHat.integrable
  have hu_ae : (Fu : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * conv ξ := by
    rw [hu_fw, multOp]
    filter_upwards [TauCeti.coeFn_integralOperatorLp (K := multKernel s φHat)
      (hK := multKernel_aestronglyMeasurable s hφHat_int.aestronglyMeasurable)
      (hA := .of_forall (multKernel_schur_bounds hs hφHat_wt).1)
      (hB := .of_forall (multKernel_schur_bounds hs hφHat_wt).2)
      (fourierWeightedLI n s (SchwartzMap.toBesselPotentialSpaceCLM s 2 f))] with ξ hξ
    have hconv_eq : conv ξ = ∫ y, φHat (ξ - y) * fHat y := by
      simp only [conv, MeasureTheory.convolution_eq_swap, ContinuousLinearMap.mul_apply']
    have hpull : (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * conv ξ =
        ∫ y, (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (φHat (ξ - y) * fHat y) := by
      rw [hconv_eq, integral_const_mul]
    rw [hξ, hpull]; refine integral_congr_ae ?_
    filter_upwards [fourierWeightedLI_toBessel n s f] with y hy
    rw [hy, multKernel, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    change (((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖y‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * φHat (ξ - y) *
        ((((1 + ‖y‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * fHat y) =
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (φHat (ξ - y) * fHat y)
    push_cast; linear_combination (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * φHat (ξ - y) * fHat y *
      rpow_neg_mul_rpow_self s y
  have hpos : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hneg : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hFu : 𝓕 u.toDistr = TemperedDistribution.smulLeftCLM ℂ
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ))
      (Fu : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    have h1 : TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u.toDistr) =
        (Fu : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
      rw [← TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        u.bessel_toDistr_eq_toLp, Lp.fourier_toTemperedDistribution_eq, ← fourierWeightedLI_apply]
    have hmul : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) =
        fun _ ↦ (1 : ℂ) := funext fun ξ ↦ by
      rw [Pi.mul_apply, mul_comm]; exact rpow_neg_mul_rpow_self s ξ
    rw [← h1, TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hpos hneg, hmul,
      TemperedDistribution.smulLeftCLM_const, one_smul]
  have hu_eval : u.toDistr η = ∫ ξ, (𝓕⁻ η) ξ * conv ξ := by
    let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ η
    have h1 : u.toDistr η = ∫ ξ, ψ ξ • (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) • Fu ξ := by
      have hη_eq : 𝓕 ψ = η := FourierTransform.fourier_fourierInv_eq η
      rw [← hη_eq, ← TemperedDistribution.fourier_apply, hFu,
        Lp.smulLeftCLM_toTemperedDistribution_apply hneg]
    rw [h1]; refine integral_congr_ae (hu_ae.mono fun ξ hξ ↦ ?_)
    dsimp only [ψ]; rw [hξ, smul_eq_mul, smul_eq_mul]
    linear_combination (𝓕⁻ η) ξ * conv ξ * rpow_neg_mul_rpow_self s ξ
  have hconv_inv (x : EuclideanSpace ℝ (Fin n)) : 𝓕⁻ conv x = φ x * f x := by
    have hcomp_neg : (fun ξ ↦ conv (-ξ)) =
        (fun t ↦ φHat (-t)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun t ↦ fHat (-t)) := by
      ext ξ; dsimp only [conv, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
      rw [← integral_neg_eq_self (fun t ↦ φHat t * fHat (-ξ - t)) volume]
      exact integral_congr_ae (.of_forall fun t ↦ by dsimp only; congr 2; abel)
    have hf_inv : 𝓕⁻ (fHat : EuclideanSpace ℝ (Fin n) → ℂ) x = f x := by
      rw [← SchwartzMap.fourierInv_coe fHat, FourierTransform.fourierInv_fourier_eq]
    rw [Real.fourierInv_eq_fourier_comp_neg, hcomp_neg,
      Real.fourier_mul_convolution_eq hφHat_int.comp_neg fHat.integrable.comp_neg x,
      ← Real.fourierInv_eq_fourier_comp_neg, ← Real.fourierInv_eq_fourier_comp_neg,
      ← hφ_inv, hf_inv]
  rw [hu_eval, integral_fourierInv_schwartz_mul hconv_int η]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hconv_inv x])

/-- On every Schwartz function $f \in \mathcal{S}(\mathbb{R}^n, \mathbb{C})$,
`sobolevMultiplierCLM` agrees with pointwise multiplication $x \mapsto \phi(x) f(x)$. -/
theorem sobolevMultiplierCLM_toDistr_schwartz {n : ℕ} {a s : ℝ}
    (φ : C₀(EuclideanSpace ℝ (Fin n), ℂ)) {φHat : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφHat_meas : AEStronglyMeasurable φHat volume)
    (hφ_fourier : ∀ η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ∫ x, 𝓕 η x * φ x = ∫ ξ, η ξ * φHat ξ)
    (hφHat_wt : Integrable (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (a / 2) * ‖φHat ξ‖) volume)
    (hs : |s| ≤ a) (f η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (sobolevMultiplierCLM hφHat_meas hφHat_wt hs
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 f)).toDistr η = ∫ x, η x * (φ x * f x) := by
  have hφHat_int := integrable_of_weighted_rpow ((abs_nonneg s).trans hs) hφHat_meas hφHat_wt
  exact sobolevMultiplierCLM_toDistr_of_inv hφHat_int
    (eq_fourierInv_of_fourier_eq hφHat_int hφ_fourier) hφHat_wt hs f η

/-- For a Schwartz function $\phi \in \mathcal{S}(\mathbb{R}^n, \mathbb{C})$, `sobolevMultiplierCLM`
coincides with `BesselPotentialSpace.smulLeftCLM`. -/
theorem sobolevMultiplierCLM_eq_smulLeftCLM {n : ℕ} {a s : ℝ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hs : |s| ≤ a) :
    sobolevMultiplierCLM (a := a) (s := s)
        (φHat := ((𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ))
        (𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).continuous.aestronglyMeasurable
        ((𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).integrable_one_add_norm_sq_rpow_mul_norm (a / 2))
        hs = BesselPotentialSpace.smulLeftCLM s φ := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun f ↦ ?_
  refine BesselPotentialSpace.ext ?_; ext η
  have hφ_fourier (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      ∫ x, 𝓕 ψ x * φ.toZeroAtInfty x = ∫ ξ, ψ ξ * (𝓕 φ) ξ := by
    have h := Lp.fourier_toTemperedDistribution_apply (φ.toLp 1 volume) φ.integrable
      (φ.coeFn_toLp 1 volume) ψ
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h
    have hl : ∫ x, 𝓕 ψ x • (φ.toLp 1 volume : EuclideanSpace ℝ (Fin n) → ℂ) x =
        ∫ x, 𝓕 ψ x * φ.toZeroAtInfty x :=
      integral_congr_ae ((φ.coeFn_toLp 1 volume).mono fun x hx ↦ by simp [hx])
    simpa only [smul_eq_mul, SchwartzMap.fourier_coe] using hl.symm.trans h
  rw [sobolevMultiplierCLM_toDistr_schwartz φ.toZeroAtInfty _ hφ_fourier _ hs f η,
    BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.coe_apply]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply (F := ℂ) φ.hasTemperateGrowth,
    SchwartzMap.toZeroAtInfty_apply, smul_eq_mul, smul_eq_mul]; ring

/-- **Multiplier Theorem (`thm: multiply by smooth functions`, repaired to $H^s$).** Suppose
$\phi \in C_0(\mathbb{R}^n, \mathbb{C})$ has distributional Fourier transform represented by a
measurable function $\widehat{\phi}$ satisfying
$\int (1 + |\xi|^2)^{a/2} |\widehat{\phi}(\xi)|\, d\xi < \infty$ for some $a > 0$. Then for every
$s \in \mathbb{R}$ with $|s| \le a$, multiplication by $\phi$ extends to a bounded linear operator
on $H^s(\mathbb{R}^n, \mathbb{C})$ with operator norm at most
$2^{|s|/2} \int (1 + |\xi|^2)^{a/2} |\widehat{\phi}(\xi)|\, d\xi$. -/
theorem multiplier_bounded_on_Hs {n : ℕ} {a : ℝ} (ha : 0 < a)
    (φ : C₀(EuclideanSpace ℝ (Fin n), ℂ)) (φHat : EuclideanSpace ℝ (Fin n) → ℂ)
    (hφHat_meas : AEStronglyMeasurable φHat volume)
    (hφ_fourier : ∀ η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ∫ x, 𝓕 η x * φ x = ∫ ξ, η ξ * φHat ξ)
    (hφHat_wt : Integrable (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (a / 2) * ‖φHat ξ‖) volume) :
    ∀ s : ℝ, |s| ≤ a →
      ∃ T : H^{s}(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] H^{s}(EuclideanSpace ℝ (Fin n), ℂ),
        ‖T‖ ≤ 2 ^ (|s| / 2) *
            ∫ ξ : EuclideanSpace ℝ (Fin n), (1 + ‖ξ‖ ^ 2) ^ (a / 2) * ‖φHat ξ‖ ∧
        ∀ (f η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
          (T (SchwartzMap.toBesselPotentialSpaceCLM s 2 f)).toDistr η =
            ∫ x, η x * (φ x * f x) := by
  have hφHat_int := integrable_of_weighted_rpow ha.le hφHat_meas hφHat_wt
  have hφ_inv := eq_fourierInv_of_fourier_eq hφHat_int hφ_fourier
  exact fun s hs ↦ ⟨sobolevMultiplierCLM hφHat_int.aestronglyMeasurable hφHat_wt hs,
    norm_sobolevMultiplierCLM_le hφHat_int.aestronglyMeasurable hφHat_wt hs,
    sobolevMultiplierCLM_toDistr_of_inv hφHat_int hφ_inv hφHat_wt hs⟩

/-- **Schwartz Multiplier Specialization.** Multiplication by any Schwartz function
$\phi \in \mathcal{S}(\mathbb{R}^n, \mathbb{C})$ is a bounded linear operator on
$H^s(\mathbb{R}^n, \mathbb{C})$ for every $s \in \mathbb{R}$, with operator norm bounded by
$2^{|s|/2} \int (1 + |\xi|^2)^{|s|/2} |\widehat{\phi}(\xi)|\, d\xi$. -/
theorem schwartz_multiplier_bounded_on_Hs {n : ℕ} (s : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ‖(BesselPotentialSpace.smulLeftCLM s φ :
        H^{s}(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] H^{s}(EuclideanSpace ℝ (Fin n), ℂ))‖ ≤
      2 ^ (|s| / 2) * ∫ ξ : EuclideanSpace ℝ (Fin n), (1 + ‖ξ‖ ^ 2) ^ (|s| / 2) * ‖𝓕 φ ξ‖ :=
  BesselPotentialSpace.norm_smulLeftCLM_le s φ

/-! ### Section 4: Rellich's Theorem (`main.tex:339-341`) -/

/-- **Rellich's Theorem.** Let $\{f_k\}$ be a bounded sequence in $H^m(\mathbb{R}^n, \mathbb{C})$
whose supports all lie in a fixed compact set $K \subset \mathbb{R}^n$. Then there exist a single
strictly monotone subsequence $\sigma : \mathbb{N} \to \mathbb{N}$ and a tempered distribution
$g \in \mathcal{S}'(\mathbb{R}^n, \mathbb{C})$ such that $f_{\sigma(j)} \to g$ in
$H^s(\mathbb{R}^n, \mathbb{C})$ simultaneously for every $s < m$. -/
theorem rellich_compact_embedding {n : ℕ} {m : ℝ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (f : ℕ → H^{m}(EuclideanSpace ℝ (Fin n), ℂ))
    (hsupp : ∀ k, Distribution.dsupport (f k).toDistr ⊆ K)
    (hbdd : Bornology.IsBounded (Set.range f)) :
    ∃ (σ : ℕ → ℕ) (g : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)), StrictMono σ ∧ ∀ {s : ℝ} (hs : s < m),
      ∃ hg : g.MemSobolev s 2, Tendsto (fun j ↦ BesselPotentialSpace.inclusion hs.le (f (σ j)))
        atTop (𝓝 hg.toBesselPotentialSpace) := by
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one
    (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) (n := ⊤) hK (subset_univ K)
  let χS : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    (TestFunction.toSchwartzOnCLM (⊤ : Opens (EuclideanSpace ℝ (Fin n))) χ).postcompCLM
      Complex.ofRealCLM
  have hfix : ∀ u ∈ Set.range f, BesselPotentialSpace.smulLeftCLM m χS u = u := by
    rintro _ ⟨k, rfl⟩; refine BesselPotentialSpace.ext ?_
    rw [BesselPotentialSpace.toDistr_smulLeftCLM,
      show (χS : EuclideanSpace ℝ (Fin n) → ℂ) = fun x ↦ (χ x : ℂ) from funext fun _ ↦ by
        simp [χS]]
    apply TemperedDistribution.toDistributionLM_injective
    rw [TemperedDistribution.toDistributionLM_smulLeftCLM_ofReal
      (χ.hasCompactSupport.hasTemperateGrowth χ.contDiff)]; ext φ
    rw [Distribution.smulLeftCLM_apply]
    refine Distribution.map_eq_map_of_eventuallyEq
      (TemperedDistribution.toDistributionLM (f k).toDistr) ?_
    filter_upwards [hχ1.filter_mono (nhdsSet_mono
      ((TemperedDistribution.dsupport_toDistributionLM_subset _).trans (hsupp k)))] with x hx
    simp [hx]
  let r (N : ℕ) : ℝ := m - 1 / ((N : ℝ) + 1)
  have hr (N : ℕ) : r N < m := by
    dsimp only [r]; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
  have hstep (N : ℕ) (φ : ℕ → ℕ) :
      ∃ (ψ : ℕ → ℕ) (L : H^{r N}(EuclideanSpace ℝ (Fin n), ℂ)), StrictMono ψ ∧
        Tendsto (fun j ↦ BesselPotentialSpace.inclusion (hr N).le (f (φ (ψ j)))) atTop (𝓝 L) := by
    obtain ⟨L, -, ψ, hψ_mono, hψ_lim⟩ :=
      (BesselPotentialSpace.isCompact_closure_image_inclusion_of_smulLeftCLM_eq
        (hr N) hbdd hfix).isSeqCompact fun j ↦ subset_closure ⟨f (φ j), mem_range_self _, rfl⟩
    exact ⟨ψ, L, hψ_mono, hψ_lim⟩
  let seq : ℕ → (ℕ → ℕ) :=
    Nat.rec (hstep 0 id).choose fun N prev ↦ prev ∘ (hstep (N + 1) prev).choose
  have hseq_mono (N : ℕ) : StrictMono (seq N) := by
    induction N with
    | zero => exact (hstep 0 id).choose_spec.choose_spec.1
    | succ N ih => exact ih.comp (hstep (N + 1) (seq N)).choose_spec.choose_spec.1
  have hseq_conv (N : ℕ) : ∃ L : H^{r N}(EuclideanSpace ℝ (Fin n), ℂ),
      Tendsto (fun j ↦ BesselPotentialSpace.inclusion (hr N).le (f (seq N j))) atTop (𝓝 L) := by
    cases N with
    | zero => exact ⟨(hstep 0 id).choose_spec.choose, (hstep 0 id).choose_spec.choose_spec.2⟩
    | succ N => exact ⟨(hstep (N + 1) (seq N)).choose_spec.choose,
        (hstep (N + 1) (seq N)).choose_spec.choose_spec.2⟩
  have hsub {N M : ℕ} (hNM : N ≤ M) : ∃ τ : ℕ → ℕ, StrictMono τ ∧ seq M = seq N ∘ τ := by
    induction M, hNM using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ M _ ih =>
      obtain ⟨τ, hτ_mono, hτ_eq⟩ := ih
      exact ⟨τ ∘ (hstep (M + 1) (seq M)).choose,
        hτ_mono.comp (hstep (M + 1) (seq M)).choose_spec.choose_spec.1,
        funext fun j ↦ congrFun hτ_eq ((hstep (M + 1) (seq M)).choose j)⟩
  let σ (j : ℕ) : ℕ := seq j j
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun j ↦
    hseq_mono j (lt_of_lt_of_le (Nat.lt_succ_self j)
      ((hstep (j + 1) (seq j)).choose_spec.choose_spec.1.id_le (j + 1)))
  choose L hL using hseq_conv
  have hdiag (N : ℕ) :
      Tendsto (fun j ↦ BesselPotentialSpace.inclusion (hr N).le (f (σ j))) atTop (𝓝 (L N)) := by
    let idx (j : ℕ) : ℕ := if h : N ≤ j then (hsub h).choose j else 0
    have hidx_top : Tendsto idx atTop atTop := tendsto_atTop_mono' atTop
      (eventually_ge_atTop N |>.mono fun j hj ↦ by
        simp only [idx, dite_eq_left hj]; exact (hsub hj).choose_spec.1.id_le j) tendsto_id
    refine ((hL N).comp hidx_top).congr' ?_
    filter_upwards [eventually_ge_atTop N] with j hj
    have hseq_eq : seq N ((hsub hj).choose j) = seq j j := (congrFun (hsub hj).choose_spec.2 j).symm
    simp only [Function.comp_apply, idx, dite_eq_left hj, σ, hseq_eq]
  let g : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) := (L 0).toDistr
  have hLN_toDistr (N : ℕ) : (L N).toDistr = g := by
    have h0N : r 0 ≤ r N := by
      dsimp only [r]; simp only [CharP.cast_eq_zero, zero_add]
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
        (by linarith [N.cast_nonneg (α := ℝ)] : (1 : ℝ) ≤ (N : ℝ) + 1)]
    have hconv0 : Tendsto (fun j ↦ BesselPotentialSpace.inclusion (hr 0).le (f (σ j))) atTop
        (𝓝 (BesselPotentialSpace.inclusion h0N (L N))) := by
      simpa only [Function.comp_def, BesselPotentialSpace.inclusion_inclusion] using
        ((BesselPotentialSpace.inclusion h0N).continuous.tendsto (L N)).comp (hdiag N)
    rw [← BesselPotentialSpace.toDistr_inclusion h0N (L N), tendsto_nhds_unique hconv0 (hdiag 0)]
  refine ⟨σ, g, hσ_mono, fun {s} hs ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
  have hsN : s ≤ r N := by dsimp only [r]; linarith
  let Ls := BesselPotentialSpace.inclusion hsN (L N)
  have hLs_distr : Ls.toDistr = g := by rw [BesselPotentialSpace.toDistr_inclusion, hLN_toDistr N]
  have hg : g.MemSobolev s 2 := hLs_distr ▸ Ls.memSobolev_toDistr
  refine ⟨hg, ?_⟩
  rw [show hg.toBesselPotentialSpace = Ls from BesselPotentialSpace.ext (by simp [hLs_distr])]
  simpa only [Function.comp_def, BesselPotentialSpace.inclusion_inclusion] using
    ((BesselPotentialSpace.inclusion hsN).continuous.tendsto (L N)).comp (hdiag N)

/-! ### Section 5: Localized Sobolev Space Characterization (`main.tex:347-354`) -/

/-- **Proposition (`prop: localized sobolev space`).** On any open subset $U$ of a
finite-dimensional real inner product space $E$, a distribution $f \in \mathcal{D}'(U, \mathbb{C})$
agrees on every precompact open $V \Subset U$ with some global $g \in H^m(E, \mathbb{C})$ if and
only if $\phi f \in H^m(E, \mathbb{C})$ for every compactly supported test function
$\phi \in \mathcal{D}(U, \mathbb{R})$. -/
theorem memPrecompactLocalSobolev_iff_memLocalSobolev {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (U : Opens E) (m : ℝ) (f : 𝓓'(U, ℂ)) :
    MemPrecompactLocalSobolev U m f ↔ Distribution.MemLocalSobolev U m f := by
  rw [memPrecompactLocalSobolev_iff, Distribution.memLocalSobolev_iff]; constructor
  · intro hf φ
    obtain ⟨V₀, hV₀_open, hsuppV₀, hclV₀_sub, hclV₀_comp⟩ :=
      exists_open_between_and_isCompact_closure φ.hasCompactSupport U.isOpen φ.tsupport_subset
    let V : Opens E := ⟨V₀, hV₀_open⟩
    have hVU : V ≤ U := subset_closure.trans hclV₀_sub
    obtain ⟨g, hg_mem, hg_eq⟩ := hf V hclV₀_comp hclV₀_sub
    have hcutoff_eq : Distribution.cutoffToTemperedCLM φ f =
        Distribution.cutoffToTemperedCLM φ (TemperedDistribution.toDistributionOnLM U g) := by
      have hreal (ψ : 𝓢(E, ℝ)) : f (Distribution.cutoffRealSchwartzCLM φ ψ) =
          TemperedDistribution.toDistributionOnLM U g (Distribution.cutoffRealSchwartzCLM φ ψ) := by
        let θ : 𝓓(U, ℝ) := Distribution.cutoffRealSchwartzCLM φ ψ
        let θV : 𝓓(V, ℝ) := ⟨θ, θ.contDiff, θ.hasCompactSupport,
          (Distribution.tsupport_cutoffRealSchwartzCLM_subset φ ψ).trans
            (inter_subset_left.trans hsuppV₀)⟩
        have hmono : TestFunction.monoCLM ℝ θV = θ :=
          TestFunction.ext fun x ↦ by simp [TestFunction.monoCLM_apply, hVU, θV]
        have hschwartz : TestFunction.toSchwartzOnCLM V θV = TestFunction.toSchwartzOnCLM U θ := by
          ext x; simp [θV]
        calc f θ = Distribution.restrictCLM (Ω' := V) f θV := by
              rw [← hmono, Distribution.restrictCLM_apply]
          _ = TemperedDistribution.toDistributionOnLM V g θV := by rw [hg_eq]
          _ = TemperedDistribution.toDistributionOnLM U g θ := by
              rw [TemperedDistribution.toDistributionOnLM_apply,
                TemperedDistribution.toDistributionOnLM_apply, hschwartz]
      ext η; rw [Distribution.cutoffToTemperedCLM_apply, Distribution.cutoffToTemperedCLM_apply,
        hreal _, hreal _]
    rw [hcutoff_eq]; exact hg_mem.memLocalSobolev_toDistributionOnLM U φ
  · intro hf V hV_comp hV_sub
    obtain ⟨φ, hφ1, -⟩ := TestFunction.exists_eventually_eq_one (Ω := U) (n := ⊤) hV_comp hV_sub
    have hVU : V ≤ U := subset_closure.trans hV_sub
    refine ⟨Distribution.cutoffToTemperedCLM φ f, hf φ, ?_⟩
    ext ψ; rw [TemperedDistribution.toDistributionOnLM_apply,
      Distribution.cutoffToTemperedCLM_apply_ofReal, Distribution.restrictCLM_apply]
    congr 1; ext x
    simp only [Distribution.cutoffRealSchwartzCLM_apply, TestFunction.toSchwartzOnCLM_apply,
      TestFunction.monoCLM_apply, hVU, le_refl, and_self, ↓reduceIte]
    by_cases hx : x ∈ tsupport (ψ : E → ℝ)
    · simp [hφ1.self_of_nhdsSet x (subset_closure (ψ.tsupport_subset hx))]
    · simp [image_eq_zero_of_notMem_tsupport hx]

end Papers.arxiv_2606_14994
