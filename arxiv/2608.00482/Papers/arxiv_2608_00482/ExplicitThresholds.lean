module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Besançon, Tung Quoc Le, "On the
   Iterate Convergence of AdaGrad for Generalized Smooth Convex Optimization",
   arXiv:2608.00482 (v1), https://arxiv.org/abs/2608.00482v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00482.Benchmarks
public import Papers.arxiv_2608_00482.GeneralizedSmooth

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Explicit Learning-Rate Thresholds and Benchmark Instantiations

Explicit `etaStarAdaDiag` and `etaStarAdaFull` learning-rate threshold convergence theorems for
`AdaDiag` and `AdaFull` under `(L₀, L₁)` generalized smoothness, together with concrete
intended-domain instantiations of the main sequential convergence theorems on the two-dimensional
benchmark functions `segTestFun` and `coshTestFun` and the `ℓ_p^p` objective `lpNormPowObj`, under
standard Lean axioms.

## Main declarations

- **Explicit `(L₀, L₁)` step-size thresholds**:
  `tendsto_adaDiag_of_le_etaStarAdaDiag`, `tendsto_adaFull_of_le_etaStarAdaFull`,
  `compactSuboptMax`, `compactGradSqMax`, `tendsto_adaDiag_compact_of_le_etaStarAdaDiag`,
  `tendsto_adaFull_compact_of_le_etaStarAdaFull`.
- **Concrete benchmark instantiations & joint non-vacuity**:
  `tendsto_adaGradIter_segTestFun`, `tendsto_adaNorm_coshTestFun`,
  `exists_eta_tendsto_adaDiag_coshTestFun`, `exists_eta_tendsto_adaFull_coshTestFun`,
  `convexOn_lpNormPowObj`, `argMinSet_lpNormPowObj_nonempty`, `tendsto_adaGradIter_lpNormPowObj`.

## Source correspondence

Anchored to `{adagrad_sequence_convergence,appendix}.tex`
(`arXiv:2608.00482v1`):
- Explicit `η⋆` Remark and Appendix D: `tendsto_adaDiag_of_le_etaStarAdaDiag`,
  `tendsto_adaFull_of_le_etaStarAdaFull`, `tendsto_adaDiag_compact_of_le_etaStarAdaDiag`,
  `tendsto_adaFull_compact_of_le_etaStarAdaFull`.
- Section 4 `\label{ex:Lp-norm-is-good}` and Section 5 `f^{\mathrm{seg}}` / `f^{\cosh}`
  convergence instantiations: `tendsto_adaGradIter_segTestFun`, `tendsto_adaNorm_coshTestFun`,
  `exists_eta_tendsto_adaDiag_coshTestFun`, `exists_eta_tendsto_adaFull_coshTestFun`,
  `tendsto_adaGradIter_lpNormPowObj`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset Set Topology
open scoped Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2608_00482

/-! ### 1. Explicit `etaStarAdaDiag` and `etaStarAdaFull` Convergence Theorems -/

private theorem nonneg_L0_of_genSmooth {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hsmooth : IsL0L1GenSmooth L₀ L₁ f)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ argMinSet f) : 0 ≤ L₀ := by
  have hmin_on : IsMinOn f Set.univ x_star := fun y _ ↦ mem_argMinSet_iff.mp hx_star y
  have hg0 : gradient f x_star = 0 :=
    TauCeti.gradient_eq_zero_iff.mpr (hmin_on.isLocalMin univ_mem).fderiv_eq_zero
  have hH := (isL0L1GenSmooth_iff.mp hsmooth).2 x_star
  rw [hg0, norm_zero, mul_zero, add_zero] at hH
  exact (norm_nonneg _).trans hH

/-- **Explicit learning-rate threshold convergence for `AdaDiag` under `(L₀, L₁)`-smoothness**:
if `0 < η ≤ etaStarAdaDiag n δ Δ B L₀ L₁`, where `Δ ≥ f x₀ - f x_star` and `B ≥ ‖∇ f x₀‖²`, then
the `AdaDiag` iterates converge to a global minimizer of `f`. -/
theorem tendsto_adaDiag_of_le_etaStarAdaDiag {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hsmooth : IsL0L1GenSmooth L₀ L₁ f) {x_star x₀ : EuclideanSpace ℝ (Fin n)}
    (hx_star : x_star ∈ argMinSet f) {δ Δ B η : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hL₁ : 0 < L₁) (hΔ : 0 ≤ Δ) (hB : 0 ≤ B) (hη_pos : 0 < η)
    (hf0 : f x₀ - f x_star ≤ Δ) (hg0 : ‖gradient f x₀‖ ^ 2 ≤ B)
    (hη_le : η ≤ etaStarAdaDiag n δ Δ B L₀ L₁) :
    ∃ z ∈ argMinSet f, Tendsto (adaGradIter .adaDiag f δ η x₀) atTop (𝓝 z) := by
  have hL₀ : 0 ≤ L₀ := nonneg_L0_of_genSmooth hsmooth hx_star
  have hlog : η ≤ Real.log 2 / (L₁ * Real.sqrt n) :=
    hη_le.trans (etaStarAdaDiag_le_log_two_div hn hδ hL₁ hL₀ hB)
  have hsep := ten_mul_s1_add_lt_s2_adaDiag hn hδ hL₁ hL₀ hB hη_pos hη_le
  rw [adaGradBarrierS1_def, adaGradSMin_def, adaGradBarrierS2AdaDiag_def] at hsep
  exact tendsto_adaDiag_of_barrier_sep hconv hsmooth hx_star hn hδ hL₁ hΔ hB hη_pos hf0 hg0
    hlog hsep

/-- **Explicit learning-rate threshold convergence for `AdaFull` under `(L₀, L₁)`-smoothness**:
if `0 < η ≤ etaStarAdaFull n δ Δ B L₀ L₁`, where `Δ ≥ f x₀ - f x_star` and `B ≥ ‖∇ f x₀‖²`, then
the `AdaFull` iterates converge to a global minimizer of `f`. -/
theorem tendsto_adaFull_of_le_etaStarAdaFull {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hsmooth : IsL0L1GenSmooth L₀ L₁ f) {x_star x₀ : EuclideanSpace ℝ (Fin n)}
    (hx_star : x_star ∈ argMinSet f) {δ Δ B η : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hL₁ : 0 < L₁) (hΔ : 0 ≤ Δ) (hB : 0 ≤ B) (hη_pos : 0 < η)
    (hf0 : f x₀ - f x_star ≤ Δ) (hg0 : ‖gradient f x₀‖ ^ 2 ≤ B)
    (hη_le : η ≤ etaStarAdaFull n δ Δ B L₀ L₁) :
    ∃ z ∈ argMinSet f, Tendsto (adaGradIter .adaFull f δ η x₀) atTop (𝓝 z) := by
  have hL₀ : 0 ≤ L₀ := nonneg_L0_of_genSmooth hsmooth hx_star
  have hlog : η ≤ Real.log 2 / L₁ :=
    hη_le.trans (etaStarAdaFull_le_log_two_div hn hδ hL₁ hL₀ hB)
  have hsep := ten_mul_s1_add_lt_s2_adaFull hn hδ hL₁ hL₀ hB hη_pos hη_le
  rw [adaGradBarrierS1_def, adaGradSMin_def, adaGradBarrierS2AdaFull_def] at hsep
  exact tendsto_adaFull_of_barrier_sep hconv hsmooth hx_star hn hδ hL₁ hΔ hB hη_pos hf0 hg0
    hlog hsep

/-- Maximum suboptimality `Δ(𝒞) = sup_{x ∈ 𝒞} (f x - f x_star)` over an initialization set `𝒞`. -/
def compactSuboptMax {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x_star : EuclideanSpace ℝ (Fin n)) (𝒞 : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup ((fun x ↦ f x - f x_star) '' 𝒞)

/-- Definitional unfolding of `compactSuboptMax`. -/
theorem compactSuboptMax_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x_star : EuclideanSpace ℝ (Fin n)) (𝒞 : Set (EuclideanSpace ℝ (Fin n))) :
    compactSuboptMax f x_star 𝒞 = sSup ((fun x ↦ f x - f x_star) '' 𝒞) := by
  rfl

/-- Maximum squared gradient norm `B(𝒞) = sup_{x ∈ 𝒞} ‖∇ f x‖²` over an initialization set `𝒞`. -/
def compactGradSqMax {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (𝒞 : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup ((fun x ↦ ‖gradient f x‖ ^ 2) '' 𝒞)

/-- Definitional unfolding of `compactGradSqMax`. -/
theorem compactGradSqMax_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (𝒞 : Set (EuclideanSpace ℝ (Fin n))) :
    compactGradSqMax f 𝒞 = sSup ((fun x ↦ ‖gradient f x‖ ^ 2) '' 𝒞) := by
  rfl

private theorem compact_max_bounds {n : ℕ} {L₀ L₁ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsmooth : IsL0L1GenSmooth L₀ L₁ f) {x_star : EuclideanSpace ℝ (Fin n)}
    (hx_star : x_star ∈ argMinSet f) {𝒞 : Set (EuclideanSpace ℝ (Fin n))}
    (h𝒞 : IsCompact 𝒞) (hne : 𝒞.Nonempty) :
    0 ≤ compactSuboptMax f x_star 𝒞 ∧ 0 ≤ compactGradSqMax f 𝒞 ∧
      (∀ x₀ ∈ 𝒞, f x₀ - f x_star ≤ compactSuboptMax f x_star 𝒞) ∧
      (∀ x₀ ∈ 𝒞, ‖gradient f x₀‖ ^ 2 ≤ compactGradSqMax f 𝒞) := by
  have hC2 := (isL0L1GenSmooth_iff.mp hsmooth).1
  have hcf : Continuous (fun x ↦ f x - f x_star) := hC2.continuous.sub continuous_const
  have hcg : Continuous (fun x ↦ ‖gradient f x‖ ^ 2) := by
    have hgrad_cont : Continuous (gradient f) :=
      (hasLocallyLipschitzGrad_iff.mp hsmooth.hasLocallyLipschitzGrad).2.continuous
    exact (continuous_norm.comp hgrad_cont).pow 2
  have hb1 : BddAbove ((fun x ↦ f x - f x_star) '' 𝒞) := (h𝒞.image hcf).bddAbove
  have hb2 : BddAbove ((fun x ↦ ‖gradient f x‖ ^ 2) '' 𝒞) := (h𝒞.image hcg).bddAbove
  obtain ⟨y₀, hy₀⟩ := hne
  have hΔ0 : 0 ≤ compactSuboptMax f x_star 𝒞 := by
    have hmin_y : 0 ≤ f y₀ - f x_star := sub_nonneg.mpr (mem_argMinSet_iff.mp hx_star y₀)
    exact hmin_y.trans (le_csSup hb1 ⟨y₀, hy₀, rfl⟩)
  have hB0 : 0 ≤ compactGradSqMax f 𝒞 :=
    (sq_nonneg _).trans (le_csSup hb2 ⟨y₀, hy₀, rfl⟩)
  exact ⟨hΔ0, hB0, fun x₀ hx₀ ↦ le_csSup hb1 ⟨x₀, hx₀, rfl⟩,
    fun x₀ hx₀ ↦ le_csSup hb2 ⟨x₀, hx₀, rfl⟩⟩

/-- Uniform convergence of `AdaDiag` from any `x₀ ∈ 𝒞` on a nonempty compact set `𝒞 ⊆ ℝⁿ` under the
explicit step-size threshold `η ≤ etaStarAdaDiag n δ (compactSuboptMax f x_star 𝒞)
(compactGradSqMax f 𝒞) L₀ L₁`. -/
theorem tendsto_adaDiag_compact_of_le_etaStarAdaDiag {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hsmooth : IsL0L1GenSmooth L₀ L₁ f) {x_star : EuclideanSpace ℝ (Fin n)}
    (hx_star : x_star ∈ argMinSet f) {𝒞 : Set (EuclideanSpace ℝ (Fin n))}
    (h𝒞 : IsCompact 𝒞) (hne : 𝒞.Nonempty) {δ η : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hL₁ : 0 < L₁) (hη_pos : 0 < η)
    (hη_le : η ≤ etaStarAdaDiag n δ (compactSuboptMax f x_star 𝒞) (compactGradSqMax f 𝒞) L₀ L₁)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ 𝒞) :
    ∃ z ∈ argMinSet f, Tendsto (adaGradIter .adaDiag f δ η x₀) atTop (𝓝 z) := by
  obtain ⟨hΔ0, hB0, hf0, hg0⟩ := compact_max_bounds hsmooth hx_star h𝒞 hne
  exact tendsto_adaDiag_of_le_etaStarAdaDiag hconv hsmooth hx_star hn hδ hL₁ hΔ0 hB0 hη_pos
    (hf0 x₀ hx₀) (hg0 x₀ hx₀) hη_le

/-- Uniform convergence of `AdaFull` from any `x₀ ∈ 𝒞` on a nonempty compact set `𝒞 ⊆ ℝⁿ` under the
explicit step-size threshold `η ≤ etaStarAdaFull n δ (compactSuboptMax f x_star 𝒞)
(compactGradSqMax f 𝒞) L₀ L₁`. -/
theorem tendsto_adaFull_compact_of_le_etaStarAdaFull {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hsmooth : IsL0L1GenSmooth L₀ L₁ f) {x_star : EuclideanSpace ℝ (Fin n)}
    (hx_star : x_star ∈ argMinSet f) {𝒞 : Set (EuclideanSpace ℝ (Fin n))}
    (h𝒞 : IsCompact 𝒞) (hne : 𝒞.Nonempty) {δ η : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hL₁ : 0 < L₁) (hη_pos : 0 < η)
    (hη_le : η ≤ etaStarAdaFull n δ (compactSuboptMax f x_star 𝒞) (compactGradSqMax f 𝒞) L₀ L₁)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ 𝒞) :
    ∃ z ∈ argMinSet f, Tendsto (adaGradIter .adaFull f δ η x₀) atTop (𝓝 z) := by
  obtain ⟨hΔ0, hB0, hf0, hg0⟩ := compact_max_bounds hsmooth hx_star h𝒞 hne
  exact tendsto_adaFull_of_le_etaStarAdaFull hconv hsmooth hx_star hn hδ hL₁ hΔ0 hB0 hη_pos
    (hf0 x₀ hx₀) (hg0 x₀ hx₀) hη_le

/-! ### 2. Concrete Intended-Domain Instantiations on Benchmark Objectives -/

/-- **Iterate convergence of all three AdaGrad variants on `segTestFun`**: for every `δ > 0`,
`η > 0`, and `x₀ ∈ ℝ²`, `adaGradIter variant segTestFun δ η x₀` converges to a point of the global
minimizer segment `[-1/2, 1/2] × {0}` (even though `segTestFun` is not `L`-smooth for any `L`). -/
theorem tendsto_adaGradIter_segTestFun (variant : AdaGradVariant) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ x_star : EuclideanSpace ℝ (Fin 2),
      (x_star 0 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ x_star 1 = 0) ∧
        Tendsto (adaGradIter variant segTestFun δ η x₀) atTop (𝓝 x_star) := by
  obtain ⟨x_star, hx_mem, hlim⟩ := tendsto_adaGradIter_of_isPolyModifiableSmooth
    convexOn_segTestFun isPolyModifiableSmooth_segTestFun nonempty_argMinSet_segTestFun
    variant hδ hη x₀
  rw [argMinSet_segTestFun] at hx_mem
  refine ⟨x_star, ?_, hlim⟩
  simpa [neg_div] using hx_mem

/-- **Iterate convergence of `AdaNorm` on `coshTestFun`**: there exists `L₁ > 0` such that for all
`δ > 0`, `0 < η ≤ 1 / (2 * L₁)`, and `x₀ ∈ ℝ²`, `adaGradIter .adaNorm coshTestFun δ η x₀` converges
to a global minimizer of `coshTestFun`. -/
theorem tendsto_adaNorm_coshTestFun :
    ∃ L₁ > 0, ∀ {δ η : ℝ}, 0 < δ → 0 < η → η ≤ 1 / (2 * L₁) →
      ∀ x₀ : EuclideanSpace ℝ (Fin 2),
        ∃ x_star ∈ argMinSet coshTestFun,
          Tendsto (adaGradIter .adaNorm coshTestFun δ η x₀) atTop (𝓝 x_star) := by
  obtain ⟨L₀, L₁, hL₁, hsmooth⟩ := exists_isL0L1GenSmooth_coshTestFun
  exact ⟨L₁, hL₁, fun hδ hη hη_le x₀ ↦ tendsto_adaNorm_of_isL0L1GenSmooth
    convexOn_coshTestFun hsmooth hL₁ nonempty_argMinSet_coshTestFun hδ hη hη_le x₀⟩

/-- **Iterate convergence of `AdaDiag` on `coshTestFun` from any compact set `𝒞 ⊆ ℝ²`**. -/
theorem exists_eta_tendsto_adaDiag_coshTestFun {δ : ℝ} (hδ : 0 < δ)
    {𝒞 : Set (EuclideanSpace ℝ (Fin 2))} (h𝒞 : IsCompact 𝒞) :
    ∃ η_star > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η_star → ∀ x₀ ∈ 𝒞,
      ∃ x_star ∈ argMinSet coshTestFun,
        Tendsto (adaGradIter .adaDiag coshTestFun δ η x₀) atTop (𝓝 x_star) := by
  obtain ⟨L₀, L₁, _, hsmooth⟩ := exists_isL0L1GenSmooth_coshTestFun
  exact exists_eta_tendsto_adaDiag_of_isL0L1GenSmooth convexOn_coshTestFun hsmooth
    nonempty_argMinSet_coshTestFun hδ h𝒞

/-- **Iterate convergence of `AdaFull` on `coshTestFun` from any compact set `𝒞 ⊆ ℝ²`**. -/
theorem exists_eta_tendsto_adaFull_coshTestFun {δ : ℝ} (hδ : 0 < δ)
    {𝒞 : Set (EuclideanSpace ℝ (Fin 2))} (h𝒞 : IsCompact 𝒞) :
    ∃ η_star > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η_star → ∀ x₀ ∈ 𝒞,
      ∃ x_star ∈ argMinSet coshTestFun,
        Tendsto (adaGradIter .adaFull coshTestFun δ η x₀) atTop (𝓝 x_star) := by
  obtain ⟨L₀, L₁, _, hsmooth⟩ := exists_isL0L1GenSmooth_coshTestFun
  exact exists_eta_tendsto_adaFull_of_isL0L1GenSmooth convexOn_coshTestFun hsmooth
    nonempty_argMinSet_coshTestFun hδ h𝒞

/-- Convexity of the `ℓ_p^p` objective `lpNormPowObj n p x = (1 / p) ∑_i |x_i|^p` for real
`p ≥ 2`. -/
theorem convexOn_lpNormPowObj (n : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    ConvexOn ℝ Set.univ (lpNormPowObj n p) := by
  have hp_pos : 0 < p := by linarith
  have h1d : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ p) := by
    have hpow : ConvexOn ℝ (Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ p) := convexOn_rpow (by linarith)
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hmid : |a • x + b • y| ≤ a • |x| + b • |y| := by
      calc |a • x + b • y| ≤ |a • x| + |b • y| := abs_add_le _ _
        _ = a • |x| + b • |y| := by
          simp [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hmono : |a • x + b • y| ^ p ≤ (a • |x| + b • |y|) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) hmid hp_pos.le
    exact hmono.trans (hpow.2 (abs_nonneg x) (abs_nonneg y) ha hb hab)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [lpNormPowObj_def, lpNormPowObj_def, lpNormPowObj_def]
  simp only [smul_eq_mul]
  have hsum_le : ∑ i : Fin n, |(a • x + b • y) i| ^ p ≤
      a * ∑ i : Fin n, |x i| ^ p + b * ∑ i : Fin n, |y i| ^ p := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      h1d.2 (x := x i) trivial (y := y i) trivial ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (1 / p))
  linarith

/-- The origin `0` is a global minimizer of `lpNormPowObj n p` (`p ≥ 2`), so `argMinSet` is
nonempty. -/
theorem argMinSet_lpNormPowObj_nonempty (n : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    (argMinSet (lpNormPowObj n p)).Nonempty := by
  refine ⟨0, mem_argMinSet_iff.mpr fun y ↦ ?_⟩
  have hp_pos : 0 < p := by linarith
  have h0 : lpNormPowObj n p 0 = 0 := by
    rw [lpNormPowObj_def]
    simp [Real.zero_rpow hp_pos.ne']
  rw [h0, lpNormPowObj_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)

/-- **Iterate convergence of all three AdaGrad variants on `lpNormPowObj n p` (`p ≥ 2`)** for
arbitrary step size `η > 0` and damping `δ > 0`. -/
theorem tendsto_adaGradIter_lpNormPowObj (n : ℕ) {p : ℝ} (hp : 2 ≤ p)
    (variant : AdaGradVariant) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x_star ∈ argMinSet (lpNormPowObj n p),
      Tendsto (adaGradIter variant (lpNormPowObj n p) δ η x₀) atTop (𝓝 x_star) :=
  tendsto_adaGradIter_of_isPolyModifiableSmooth (convexOn_lpNormPowObj n hp)
    (isPolyModifiableSmooth_lpNormPow n hp) (argMinSet_lpNormPowObj_nonempty n hp)
    variant hδ hη x₀

end Papers.arxiv_2608_00482

end
