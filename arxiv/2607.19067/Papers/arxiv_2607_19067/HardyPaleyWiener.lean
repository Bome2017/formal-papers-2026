module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kejun Liu, "Metric completion of the
   Bender--Brody--Müller Hamiltonian: dilation spectrum and missing eigenstates",
   arXiv:2607.19067 (v1), https://arxiv.org/abs/2607.19067. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.HalfPlaneHilbert
public import Papers.arxiv_2607_19067.MetricCompletion

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication

/-!
# Lower Half-Plane Paley--Wiener Hardy Representation and BBM Boundary Symbol

This module constructs the lower half-plane Hardy space `H²(ℂ⁻)` as the Fourier--Plancherel image
of `L²(ℝ₊)`, establishes its unitary Paley--Wiener identification with `H²(ℂ₊)` via `w = i z`
and its holomorphic extension to `ℂ⁻`, and proves that the natural Bender--Brody--Müller metric
`η₀ = Δ† Δ` acts in the Fourier boundary representation via the `2π`-periodic symbol
`η₀(k) = 2(1 - \cos k)` with trivial ambient `L²(ℝ, dk)` kernel (`arXiv:2607.19067v1`).

## Main declarations

* `Papers.«arxiv-2607.19067».lowerHalfPlaneSet`, `Papers.«arxiv-2607.19067».halfLineFourier`,
  `Papers.«arxiv-2607.19067».lowerHalfPlaneHardySubmodule`,
  `Papers.«arxiv-2607.19067».LowerHalfPlaneHardySpace`,
  `Papers.«arxiv-2607.19067».paleyWienerLowerEquiv`,
  `Papers.«arxiv-2607.19067».lowerToRightHardyEquiv`,
  `Papers.«arxiv-2607.19067».lowerHalfPlaneFun`: lower half-plane Hardy carrier `H²(ℂ⁻)`,
  unitary Paley--Wiener isomorphism `𝓕 : L²(ℝ₊) ≃ₗᵢ[ℂ] H²(ℂ⁻)`, unitary equivalence with
  `Complex.HalfPlaneHardySpace`, and holomorphic extension to `ℂ⁻`.
* `Papers.«arxiv-2607.19067».bbmBoundarySymbol`, `Papers.«arxiv-2607.19067».boundaryMetricForm`,
  `Papers.«arxiv-2607.19067».ambientSymbolMultiplier`,
  `Papers.«arxiv-2607.19067».ker_ambientSymbolMultiplier`: boundary symbol
  `η₀(k) = 2(1 - \cos k)`, intertwining of `Δ` with `1 - e^{-ik}`, boundary quadratic form, and
  triviality of the ambient `L²(ℝ, dk)` multiplier kernel.

## Source correspondence

* Lower half-plane Paley--Wiener representation (`main.tex` `eq:pw-main`; `supp.tex` `eq:S-PW`):
  `lowerHalfPlaneSet`, `halfLineFourier`, `LowerHalfPlaneHardySpace`, `paleyWienerLowerEquiv`,
  `lowerToRightHardyEquiv`, `lowerHalfPlaneFun`.
* Boundary symbol and multiplier kernel (`main.tex` `eq:eta-symbol`, L101--106, L132; `supp.tex`
  `eq:S-eta-symbol`, L114--123, Remark at L164): `bbmBoundarySymbol`,
  `norm_sq_one_sub_exp_neg_I_mul`, `bbmBoundarySymbol_eq_zero_iff`,
  `coeFn_halfLineFourier_shiftDiff`, `boundaryMetricForm`,
  `inner_bbmMetricOp_eq_boundaryMetricForm`, `ambientSymbolMultiplier`,
  `ker_ambientSymbolMultiplier`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_19067

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace ENNReal Topology BoundedContinuousFunction

/-! ### Lower half-plane Hardy space `H²(ℂ⁻)` and Paley--Wiener unitary equivalence -/

/-- The open lower half-plane `ℂ⁻ = {z ∈ ℂ | \mathrm{Im}\, z < 0}`. -/
def lowerHalfPlaneSet : Set ℂ := {z : ℂ | z.im < 0}

theorem lowerHalfPlaneSet_def : lowerHalfPlaneSet = {z : ℂ | z.im < 0} := (rfl)

@[simp]
theorem mem_lowerHalfPlaneSet_iff {z : ℂ} : z ∈ lowerHalfPlaneSet ↔ z.im < 0 := Iff.rfl

/-- The open lower half-plane `ℂ⁻` is open in `ℂ`. -/
theorem isOpen_lowerHalfPlaneSet : IsOpen lowerHalfPlaneSet :=
  isOpen_lt Complex.continuous_im continuous_const

/-- Multiplication by `i` maps `z ∈ ℂ⁻` bijectively into `Complex.openRightHalfPlane`. -/
theorem I_mul_mem_openRightHalfPlane_iff {z : ℂ} :
    Complex.I * z ∈ Complex.openRightHalfPlane ↔ z ∈ lowerHalfPlaneSet := by
  simp [Complex.mem_openRightHalfPlane_iff, mem_lowerHalfPlaneSet_iff]

private theorem measurePreserving_id_to_halfLineMeasure :
    MeasurePreserving (id : ℝ → ℝ)
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) halfLineMeasure := by
  rw [halfLineMeasure_def]; exact MeasurePreserving.id _

private theorem measurePreserving_id_from_halfLineMeasure :
    MeasurePreserving (id : ℝ → ℝ)
      halfLineMeasure ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
  rw [halfLineMeasure_def]; exact MeasurePreserving.id _

/-- Canonical unitary identification between `HalfLineL2` (`Lp ℂ 2 halfLineMeasure`) and
`Lp ℂ 2 (volume.restrict (Ioi 0))`. -/
def halfLineToRestrictL2 :
    HalfLineL2 ≃ₗᵢ[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_id_to_halfLineMeasure
    measurePreserving_id_from_halfLineMeasure (.of_eq rfl)

/-- `halfLineToRestrictL2 ψ` agrees almost everywhere on `(0, ∞)` with `ψ`. -/
theorem coeFn_halfLineToRestrictL2 (ψ : HalfLineL2) :
    (halfLineToRestrictL2 ψ : ℝ → ℂ) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))]
      (ψ : ℝ → ℂ) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ _ _ _ ψ

/-- `halfLineToRestrictL2.symm σ` agrees almost everywhere under `halfLineMeasure` with `σ`. -/
theorem coeFn_halfLineToRestrictL2_symm
    (σ : Lp ℂ 2 ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))) :
    (halfLineToRestrictL2.symm σ : ℝ → ℂ) =ᵐ[halfLineMeasure] (σ : ℝ → ℂ) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ _ _ _ σ

private theorem quasiMeasurePreserving_I_mul :
    QuasiMeasurePreserving (fun k : ℝ ↦ Complex.I * (k : ℂ)) (volume : Measure ℝ)
      Complex.imagAxisMeasure := by
  rw [← funext Complex.imagAxisParam_def]
  refine ⟨Complex.measurableEmbedding_imagAxisParam.measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_⟩
  have hc : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (inv_pos.2 Real.two_pi_pos)).ne'
  rw [Complex.imagAxisMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero] at hs
  exact hs.resolve_left hc

private theorem inner_Lp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F G : Lp ℂ 2 μ) : ⟪F, G⟫_ℂ = ∫ t : α, star (F t) * G t ∂μ :=
  (L2.inner_def F G).trans
    (integral_congr_ae (ae_of_all _ fun _ ↦ by simp [RCLike.inner_apply, mul_comm]))

private theorem integral_norm_sq_Lp_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (G : Lp ℂ 2 μ) : ∫ t : α, ‖G t‖ ^ 2 ∂μ = ‖G‖ ^ 2 := by
  have h := inner_Lp_eq_integral G G
  rw [inner_self_eq_norm_sq_to_K, show (fun t : α ↦ star (G t) * G t) =
      fun t : α ↦ ((‖G t‖ ^ 2 : ℝ) : ℂ) by ext t; simp [Complex.conj_mul'],
    integral_complex_ofReal] at h
  simp [← Complex.ofReal_pow] at h; exact h.symm

private theorem norm_inv_sqrt_two_pi_sq :
    ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)‖ ^ 2 = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt Real.two_pi_pos.le]

private theorem norm_sub_sq_le_two {u v : ℂ} : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := norm_sub_le u v
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u - v)]

private def imagAxisPullbackFun (F : ℂ → ℂ) (k : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * F (Complex.I * (k : ℂ))

private theorem memLp_imagAxisPullbackFun (F : Lp ℂ 2 Complex.imagAxisMeasure) :
    MemLp (imagAxisPullbackFun (F : ℂ → ℂ)) 2 (volume : Measure ℝ) := by
  have hmeas : AEStronglyMeasurable (fun k : ℝ ↦ (F : ℂ → ℂ) (Complex.I * (k : ℂ))) volume :=
    (Lp.aestronglyMeasurable F).comp_quasiMeasurePreserving quasiMeasurePreserving_I_mul
  have hint_re : Integrable (fun k : ℝ ↦ ‖(F : ℂ → ℂ) (Complex.I * (k : ℂ))‖ ^ 2) volume :=
    Complex.integrable_imagAxisMeasure_iff.1
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F))
  refine (memLp_two_iff_integrable_sq_norm (hmeas.const_mul _)).2 ?_
  have heq : (fun k : ℝ ↦ ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        (F : ℂ → ℂ) (Complex.I * (k : ℂ))‖ ^ 2) =
      fun k : ℝ ↦ (2 * Real.pi)⁻¹ * ‖(F : ℂ → ℂ) (Complex.I * (k : ℂ))‖ ^ 2 := by
    ext k; rw [norm_mul, mul_pow, norm_inv_sqrt_two_pi_sq]
  change Integrable (fun k : ℝ ↦ ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    (F : ℂ → ℂ) (Complex.I * (k : ℂ))‖ ^ 2) volume
  rw [heq]; exact hint_re.const_mul _

/-- Linear isometry pulling `Lp ℂ 2 Complex.imagAxisMeasure` back along `k ↦ i k` with the
unitary `(2π)^{-1/2}` normalization into `Lp ℂ 2 (volume : Measure ℝ)`. -/
def imagAxisToRealL2 :
    Lp ℂ 2 Complex.imagAxisMeasure →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun F := (memLp_imagAxisPullbackFun F).toLp (imagAxisPullbackFun (F : ℂ → ℂ))
  map_add' F G := by
    rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
    have hae : ∀ᵐ k : ℝ ∂volume,
        ((F + G : Lp ℂ 2 Complex.imagAxisMeasure) : ℂ → ℂ) (Complex.I * (k : ℂ)) =
          (F : ℂ → ℂ) (Complex.I * (k : ℂ)) + (G : ℂ → ℂ) (Complex.I * (k : ℂ)) :=
      QuasiMeasurePreserving.ae_eq_comp quasiMeasurePreserving_I_mul (Lp.coeFn_add F G)
    filter_upwards [hae] with k hk
    change imagAxisPullbackFun _ k = imagAxisPullbackFun _ k + imagAxisPullbackFun _ k
    dsimp only [imagAxisPullbackFun]; rw [hk, mul_add]
  map_smul' c F := by
    simp only [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
    have hae : ∀ᵐ k : ℝ ∂volume,
        ((c • F : Lp ℂ 2 Complex.imagAxisMeasure) : ℂ → ℂ) (Complex.I * (k : ℂ)) =
          c * (F : ℂ → ℂ) (Complex.I * (k : ℂ)) :=
      QuasiMeasurePreserving.ae_eq_comp quasiMeasurePreserving_I_mul (Lp.coeFn_smul c F)
    filter_upwards [hae] with k hk
    change imagAxisPullbackFun _ k = c • imagAxisPullbackFun _ k
    dsimp only [imagAxisPullbackFun]; rw [hk, smul_eq_mul]; ring
  norm_map' F := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    let u := (memLp_imagAxisPullbackFun F).toLp (imagAxisPullbackFun (F : ℂ → ℂ))
    change ‖u‖ ^ 2 = ‖F‖ ^ 2
    rw [← integral_norm_sq_Lp_eq u, ← integral_norm_sq_Lp_eq F,
      Complex.integral_imagAxisMeasure_eq, smul_eq_mul]
    have hu : (fun k : ℝ ↦ ‖u k‖ ^ 2) =ᵐ[volume]
        fun k : ℝ ↦ (2 * Real.pi)⁻¹ * ‖(F : ℂ → ℂ) (Complex.I * (k : ℂ))‖ ^ 2 := by
      filter_upwards [(memLp_imagAxisPullbackFun F).coeFn_toLp] with k hk
      rw [hk, imagAxisPullbackFun, norm_mul, mul_pow, norm_inv_sqrt_two_pi_sq]
    rw [integral_congr_ae hu, integral_const_mul]

/-- `imagAxisToRealL2 F` agrees almost everywhere on `ℝ` with `k ↦ (2π)^{-1/2} F(ik)`. -/
theorem coeFn_imagAxisToRealL2 (F : Lp ℂ 2 Complex.imagAxisMeasure) :
    (imagAxisToRealL2 F : ℝ → ℂ) =ᵐ[volume]
      fun k : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (F : ℂ → ℂ) (Complex.I * (k : ℂ)) :=
  (memLp_imagAxisPullbackFun F).coeFn_toLp

/-- Isometric half-line Fourier--Plancherel embedding `𝓕 : L²(ℝ₊) →ₗᵢ[ℂ] L²(ℝ, dk)` normalized
by `(2π)^{-1/2}`. -/
def halfLineFourier : HalfLineL2 →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  imagAxisToRealL2.comp (Complex.paleyWienerSub.comp halfLineToRestrictL2.toLinearIsometry)

theorem halfLineFourier_def :
    halfLineFourier =
      imagAxisToRealL2.comp (Complex.paleyWienerSub.comp halfLineToRestrictL2.toLinearIsometry) :=
  (rfl)

/-- `halfLineFourier` preserves the `L²` norm. -/
theorem norm_halfLineFourier (ψ : HalfLineL2) : ‖halfLineFourier ψ‖ = ‖ψ‖ :=
  halfLineFourier.norm_map ψ

/-- `halfLineFourier` preserves complex inner products. -/
theorem inner_halfLineFourier (φ ψ : HalfLineL2) :
    ⟪halfLineFourier φ, halfLineFourier ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  halfLineFourier.inner_map_map φ ψ

private theorem ae_halfPlaneLaplaceExt_congr {σ₁ σ₂ : ℝ → ℂ}
    (hσ₁ : MemLp σ₁ 2 ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))))
    (h : σ₁ =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))] σ₂) :
    (fun k : ℝ ↦ Complex.halfPlaneLaplaceExt σ₁ (Complex.I * (k : ℂ))) =ᵐ[volume]
      fun k : ℝ ↦ Complex.halfPlaneLaplaceExt σ₂ (Complex.I * (k : ℂ)) := by
  have hH₁ := Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt hσ₁
  have hH₂ := Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt (hσ₁.ae_eq h)
  set b₁ : ℝ → ℂ := fun k ↦ Complex.halfPlaneLaplaceExt σ₁ (Complex.I * (k : ℂ))
  set b₂ : ℝ → ℂ := fun k ↦ Complex.halfPlaneLaplaceExt σ₂ (Complex.I * (k : ℂ))
  have hint : Integrable (fun k ↦ ‖b₁ k - b₂ k‖ ^ 2) volume := by
    refine ((hH₁.integrable_sq_boundary.const_mul 2).add
      (hH₂.integrable_sq_boundary.const_mul 2)).mono'
      ((hH₁.aestronglyMeasurable_boundary.sub hH₂.aestronglyMeasurable_boundary).norm.pow 2) ?_
    filter_upwards with k
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    exact norm_sub_sq_le_two
  have hint_zero : ∫ k : ℝ, ‖b₁ k - b₂ k‖ ^ 2 = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      ((hH₁.tendsto_boundary.const_mul 2).add (hH₂.tendsto_boundary.const_mul 2) |>.trans_eq
        (by norm_num)) ?_) (integral_nonneg fun _ ↦ sq_nonneg _)
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hlap := Complex.halfPlaneLaplace_congr_ae h
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((hH₁.integrable_sq_sub_boundary hη).const_mul 2)
      ((hH₂.integrable_sq_sub_boundary hη).const_mul 2)]
    refine integral_mono hint (((hH₁.integrable_sq_sub_boundary hη).const_mul 2).add
      ((hH₂.integrable_sq_sub_boundary hη).const_mul 2)) fun k ↦ ?_
    have hmem : (η : ℂ) + Complex.I * (k : ℂ) ∈ Complex.openRightHalfPlane := by
      simp [Complex.mem_openRightHalfPlane_iff, hη]
    have hg_eq : Complex.halfPlaneLaplaceExt σ₁ ((η : ℂ) + Complex.I * (k : ℂ)) =
        Complex.halfPlaneLaplaceExt σ₂ ((η : ℂ) + Complex.I * (k : ℂ)) := by
      rw [Complex.halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hmem,
        Complex.halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hmem, hlap]
    set g := Complex.halfPlaneLaplaceExt σ₁ ((η : ℂ) + Complex.I * (k : ℂ))
    have h1 : b₁ k - b₂ k = (b₁ k - g) - (b₂ k - g) := by abel
    rw [h1, ← norm_sub_rev (b₁ k) g, ← hg_eq, ← norm_sub_rev (b₂ k) g]
    exact norm_sub_sq_le_two
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).1 hint_zero]
    with k hk
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hk))

/-- `halfLineFourier ψ` agrees almost everywhere on `ℝ` with `(2π)^{-1/2}` times the
imaginary-axis boundary trace `Complex.halfPlaneLaplaceExt ψ (i k)`. -/
theorem coeFn_halfLineFourier_eq_halfPlaneLaplaceExt (ψ : HalfLineL2) :
    (halfLineFourier ψ : ℝ → ℂ) =ᵐ[volume]
      fun k : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        Complex.halfPlaneLaplaceExt (ψ : ℝ → ℂ) (Complex.I * (k : ℂ)) := by
  let σ := halfLineToRestrictL2 ψ
  have h2 : ∀ᵐ k : ℝ ∂volume, (Complex.paleyWienerSub σ : ℂ → ℂ) (Complex.I * (k : ℂ)) =
      Complex.halfPlaneLaplaceExt (σ : ℝ → ℂ) (Complex.I * (k : ℂ)) :=
    QuasiMeasurePreserving.ae_eq_comp quasiMeasurePreserving_I_mul
      (Complex.paleyWienerSub_apply_ae σ)
  filter_upwards [coeFn_imagAxisToRealL2 (Complex.paleyWienerSub σ), h2,
    ae_halfPlaneLaplaceExt_congr (Lp.memLp σ) (coeFn_halfLineToRestrictL2 ψ)] with k hk1 hk2 hk3
  change (imagAxisToRealL2 (Complex.paleyWienerSub σ) : ℝ → ℂ) k = _
  rw [hk1, hk2, hk3]

/-- On `L¹(ℝ₊) ∩ L²(ℝ₊)`, `halfLineFourier ψ` is given almost everywhere on `ℝ` by the explicit
half-line Fourier integral `(2π)^{-1/2} ∫_{0}^{∞} e^{-i k x} ψ(x) dx`. -/
theorem coeFn_halfLineFourier_of_integrable {ψ : HalfLineL2}
    (hψ : Integrable (ψ : ℝ → ℂ) halfLineMeasure) :
    (halfLineFourier ψ : ℝ → ℂ) =ᵐ[volume]
      fun k : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (ψ : ℝ → ℂ) x := by
  have hψ_rest : Integrable (ψ : ℝ → ℂ) ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    rwa [← halfLineMeasure_def]
  have hH := Complex.isInHalfPlaneHardy_halfPlaneLaplaceExt
    (show MemLp (ψ : ℝ → ℂ) 2 ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) by
      rw [← halfLineMeasure_def]; exact Lp.memLp ψ)
  let b : ℝ → ℂ := fun k ↦ Complex.halfPlaneLaplaceExt (ψ : ℝ → ℂ) (Complex.I * (k : ℂ))
  let L : ℝ → ℂ := fun k ↦
    ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (ψ : ℝ → ℂ) x
  let η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hη_pos (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  have hη_nhds : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hη_within : Tendsto η atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within η hη_nhds
      (Filter.Eventually.of_forall hη_pos)
  let g : ℕ → ℝ → ℂ := fun n k ↦
    Complex.halfPlaneLaplaceExt (ψ : ℝ → ℂ) ((η n : ℂ) + Complex.I * (k : ℂ))
  have hg_pt (k : ℝ) : Tendsto (fun n ↦ g n k) atTop (𝓝 (L k)) := by
    have hg_eq (n : ℕ) : g n k = ∫ x in Set.Ioi (0 : ℝ),
        (ψ : ℝ → ℂ) x * Complex.exp (-((η n : ℂ) + Complex.I * (k : ℂ)) * (x : ℂ)) := by
      dsimp only [g]
      rw [Complex.halfPlaneLaplaceExt_of_mem_openRightHalfPlane _
        (by simp [Complex.mem_openRightHalfPlane_iff, hη_pos n]), Complex.halfPlaneLaplace_def]
    simp_rw [hg_eq]
    rw [show L k = ∫ x in Set.Ioi (0 : ℝ),
        (ψ : ℝ → ℂ) x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) from
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖(ψ : ℝ → ℂ) x‖)
      (fun _ ↦ hψ_rest.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
      hψ_rest.norm ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      rw [norm_mul, Complex.norm_exp, show (-((η n : ℂ) + Complex.I * (k : ℂ)) * (x : ℂ)).re =
        -η n * x by simp]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Real.exp_le_one_iff.2 (by nlinarith [hη_pos n]))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      have hc : Continuous (fun r : ℝ ↦
          (ψ : ℝ → ℂ) x * Complex.exp (-((r : ℂ) + Complex.I * (k : ℂ)) * (x : ℂ))) := by fun_prop
      exact ((hc.tendsto 0).comp hη_nhds).trans_eq (by congr 2; simp)
  have hL_meas : AEStronglyMeasurable L volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hH.continuous_vertical (hη_pos n)).aestronglyMeasurable)
      (Filter.Eventually.of_forall hg_pt)
  let fn : ℕ → ℝ → ℝ≥0∞ := fun n k ↦ ENNReal.ofReal (‖g n k - b k‖ ^ 2)
  have hfn_meas (n : ℕ) : AEMeasurable (fn n) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((hH.continuous_vertical (hη_pos n)).aestronglyMeasurable.sub
        hH.aestronglyMeasurable_boundary).norm.pow 2).aemeasurable)
  have hlint_tendsto : Tendsto (fun n ↦ ∫⁻ k : ℝ, fn n k) atTop (𝓝 0) := by
    have heq (n : ℕ) : ∫⁻ k : ℝ, fn n k = ENNReal.ofReal (∫ k : ℝ, ‖g n k - b k‖ ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal (hH.integrable_sq_sub_boundary (hη_pos n))
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    simp_rw [heq]; rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp (hH.tendsto_boundary.comp hη_within)
  have hfatou : ∫⁻ k : ℝ, ENNReal.ofReal (‖L k - b k‖ ^ 2) = 0 := by
    refine le_antisymm ?_ (by positivity)
    calc
      ∫⁻ k : ℝ, ENNReal.ofReal (‖L k - b k‖ ^ 2)
        = ∫⁻ k : ℝ, liminf (fun n ↦ fn n k) atTop := lintegral_congr fun k ↦
            (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (((hg_pt k).sub tendsto_const_nhds).norm.pow 2)).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ k : ℝ, fn n k) atTop := lintegral_liminf_le' hfn_meas
      _ = 0 := hlint_tendsto.liminf_eq
  have hbL : (fun k : ℝ ↦ ENNReal.ofReal (‖L k - b k‖ ^ 2)) =ᵐ[volume] 0 :=
    (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp_aemeasurable
      (((hL_meas.sub hH.aestronglyMeasurable_boundary).norm.pow 2).aemeasurable))).1 hfatou
  filter_upwards [coeFn_halfLineFourier_eq_halfPlaneLaplaceExt ψ, hbL] with k hk1 hk2
  have h0 : ‖L k - b k‖ ^ 2 = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 hk2) (sq_nonneg _)
  have hbeq : b k = L k := (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 h0))).symm
  rw [hk1]; exact congrArg (_ * ·) hbeq

/-- For every smooth compactly supported test function `ψ ∈ C_c^∞(0, ∞)`, `halfLineFourier`
evaluates almost everywhere on `ℝ` to `(2π)^{-1/2} ∫_ℝ e^{-i k x} ψ(x) dx`. -/
theorem coeFn_halfLineFourier_testDomain (ψ : TestDomain) :
    (halfLineFourier (testDomainToL2 ψ) : ℝ → ℂ) =ᵐ[volume]
      fun k : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ x : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * ψ x := by
  have hint_hl : Integrable (testDomainToL2 ψ : ℝ → ℂ) halfLineMeasure := by
    have hae := (coeFn_testDomainToL2 ψ).symm
    have hint_r : Integrable (ψ : ℝ → ℂ) halfLineMeasure := by
      rw [halfLineMeasure_def]
      exact (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).restrict
    exact hint_r.congr hae
  filter_upwards [coeFn_halfLineFourier_of_integrable hint_hl] with k hk
  rw [hk]; congr 1
  have hcongr : ∫ x in Set.Ioi (0 : ℝ),
      Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (testDomainToL2 ψ : ℝ → ℂ) x =
      ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * ψ x := by
    rw [← halfLineMeasure_def]
    exact integral_congr_ae ((coeFn_testDomainToL2 ψ).mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hcongr, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Set.Ioi (0 : ℝ)
  · simp [hx]
  · simp [hx, ψ.zero_on_compl (by simpa [coe_posHalfLineOpens] using hx)]

/-- The lower half-plane Hardy submodule `H²(ℂ⁻) ⊆ L²(ℝ, dk)`, defined as the range of
`halfLineFourier`. -/
def lowerHalfPlaneHardySubmodule : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  LinearMap.range halfLineFourier.toLinearMap

theorem lowerHalfPlaneHardySubmodule_def :
    lowerHalfPlaneHardySubmodule = LinearMap.range halfLineFourier.toLinearMap := (rfl)

@[simp]
theorem mem_lowerHalfPlaneHardySubmodule_iff {F : Lp ℂ 2 (volume : Measure ℝ)} :
    F ∈ lowerHalfPlaneHardySubmodule ↔ ∃ ψ : HalfLineL2, halfLineFourier ψ = F := Iff.rfl

/-- `lowerHalfPlaneHardySubmodule` is a closed subspace of `L²(ℝ, dk)`. -/
theorem isClosed_lowerHalfPlaneHardySubmodule :
    IsClosed (lowerHalfPlaneHardySubmodule : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
  halfLineFourier.isometry.isClosedEmbedding.isClosed_range

/-- The lower half-plane Hardy Hilbert space `H²(ℂ⁻)`, realized as
`lowerHalfPlaneHardySubmodule`. -/
abbrev LowerHalfPlaneHardySpace : Type := ↥lowerHalfPlaneHardySubmodule

/-- `LowerHalfPlaneHardySpace` is a complete complex Hilbert space. -/
instance instCompleteSpaceLowerHalfPlaneHardySpace : CompleteSpace LowerHalfPlaneHardySpace :=
  isClosed_lowerHalfPlaneHardySubmodule.completeSpace_coe

/-- Unitary Paley--Wiener isomorphism `𝓕 : L²(ℝ₊) ≃ₗᵢ[ℂ] H²(ℂ⁻)`. -/
def paleyWienerLowerEquiv : HalfLineL2 ≃ₗᵢ[ℂ] LowerHalfPlaneHardySpace where
  __ := LinearEquiv.ofBijective
    (halfLineFourier.toLinearMap.codRestrict lowerHalfPlaneHardySubmodule fun ψ ↦ ⟨ψ, rfl⟩)
    ⟨fun _ _ h ↦ halfLineFourier.injective (congrArg Subtype.val h),
      fun ⟨_, ψ, hψ⟩ ↦ ⟨ψ, Subtype.ext hψ⟩⟩
  norm_map' ψ := halfLineFourier.norm_map ψ

@[simp]
theorem coe_paleyWienerLowerEquiv (ψ : HalfLineL2) :
    ((paleyWienerLowerEquiv ψ : LowerHalfPlaneHardySpace) : Lp ℂ 2 (volume : Measure ℝ)) =
      halfLineFourier ψ := (rfl)

@[simp]
theorem paleyWienerLowerEquiv_symm_apply (ψ : HalfLineL2)
    (h : halfLineFourier ψ ∈ lowerHalfPlaneHardySubmodule) :
    paleyWienerLowerEquiv.symm ⟨halfLineFourier ψ, h⟩ = ψ :=
  paleyWienerLowerEquiv.symm_apply_eq.2 (Subtype.ext rfl)

@[simp]
theorem halfLineFourier_paleyWienerLowerEquiv_symm (F : LowerHalfPlaneHardySpace) :
    halfLineFourier (paleyWienerLowerEquiv.symm F) = (F : Lp ℂ 2 (volume : Measure ℝ)) := by
  simpa only [← coe_paleyWienerLowerEquiv] using
    congrArg Subtype.val (paleyWienerLowerEquiv.apply_symm_apply F)

/-- `LowerHalfPlaneHardySpace` contains nonzero states. -/
instance instNontrivialLowerHalfPlaneHardySpace : Nontrivial LowerHalfPlaneHardySpace :=
  paleyWienerLowerEquiv.toEquiv.injective.nontrivial

/-- Unitary isomorphism identifying `H²(ℂ⁻)` with `Complex.HalfPlaneHardySpace` via `w = i z`. -/
def lowerToRightHardyEquiv : LowerHalfPlaneHardySpace ≃ₗᵢ[ℂ] Complex.HalfPlaneHardySpace :=
  paleyWienerLowerEquiv.symm.trans (halfLineToRestrictL2.trans Complex.paleyWienerEquiv)

theorem lowerToRightHardyEquiv_def :
    lowerToRightHardyEquiv =
      paleyWienerLowerEquiv.symm.trans (halfLineToRestrictL2.trans Complex.paleyWienerEquiv) :=
  (rfl)

@[simp]
theorem lowerToRightHardyEquiv_paleyWienerLowerEquiv (ψ : HalfLineL2) :
    lowerToRightHardyEquiv (paleyWienerLowerEquiv ψ) =
      Complex.paleyWienerEquiv (halfLineToRestrictL2 ψ) := by
  simp [lowerToRightHardyEquiv_def]

/-- Holomorphic extension of `F ∈ H²(ℂ⁻)` to the open lower half-plane `ℂ⁻` (`0` outside `ℂ⁻`). -/
def lowerHalfPlaneFun (F : LowerHalfPlaneHardySpace) (z : ℂ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (lowerToRightHardyEquiv F).halfPlaneFunction (Complex.I * z)

theorem lowerHalfPlaneFun_def (F : LowerHalfPlaneHardySpace) (z : ℂ) :
    lowerHalfPlaneFun F z = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      (lowerToRightHardyEquiv F).halfPlaneFunction (Complex.I * z) := (rfl)

@[simp]
theorem lowerHalfPlaneFun_of_notMem (F : LowerHalfPlaneHardySpace) {z : ℂ}
    (hz : z ∉ lowerHalfPlaneSet) : lowerHalfPlaneFun F z = 0 := by
  rw [lowerHalfPlaneFun_def, Complex.HalfPlaneHardySpace.halfPlaneFunction_of_notMem _
    (mt I_mul_mem_openRightHalfPlane_iff.1 hz), mul_zero]

/-- For `F ∈ H²(ℂ⁻)`, `lowerHalfPlaneFun F` is holomorphic on `ℂ⁻`. -/
theorem differentiableOn_lowerHalfPlaneFun (F : LowerHalfPlaneHardySpace) :
    DifferentiableOn ℂ (lowerHalfPlaneFun F) lowerHalfPlaneSet :=
  ((lowerToRightHardyEquiv F).differentiableOn_halfPlaneFunction.comp
    ((differentiableOn_const Complex.I).mul differentiableOn_id)
    fun _ hz ↦ I_mul_mem_openRightHalfPlane_iff.2 hz).const_mul _

/-- Explicit Fourier--Laplace integral representation of `lowerHalfPlaneFun` on `ℂ⁻`. -/
theorem lowerHalfPlaneFun_paleyWienerLowerEquiv (ψ : HalfLineL2) {z : ℂ}
    (hz : z ∈ lowerHalfPlaneSet) :
    lowerHalfPlaneFun (paleyWienerLowerEquiv ψ) z =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ x in Set.Ioi (0 : ℝ), (ψ : ℝ → ℂ) x * Complex.exp (-Complex.I * z * (x : ℂ)) := by
  have hw : Complex.I * z ∈ Complex.openRightHalfPlane := I_mul_mem_openRightHalfPlane_iff.2 hz
  rw [lowerHalfPlaneFun_def, lowerToRightHardyEquiv_paleyWienerLowerEquiv,
    Complex.HalfPlaneHardySpace.halfPlaneFunction_paleyWienerEquiv _ hw,
    congrFun (Complex.halfPlaneLaplace_congr_ae (coeFn_halfLineToRestrictL2 ψ)) (Complex.I * z),
    Complex.halfPlaneLaplace_def]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_; congr 1; ring_nf

/-- Horizontal-slice `L²` norm convergence on `ℂ⁻`: as `η → 0+`,
`∫_ℝ ‖lowerHalfPlaneFun F (k - i η)‖² dk → ‖F‖²`. -/
theorem tendsto_integral_norm_lowerHalfPlaneFun_sq (F : LowerHalfPlaneHardySpace) :
    Tendsto (fun η : ℝ ↦ ∫ k : ℝ, ‖lowerHalfPlaneFun F ((k : ℂ) - Complex.I * (η : ℂ))‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (‖F‖ ^ 2)) := by
  let f := lowerToRightHardyEquiv F
  rw [show ‖F‖ ^ 2 = ‖f‖ ^ 2 by simp [f]]
  have heq (η : ℝ) :
      (∫ k : ℝ, ‖lowerHalfPlaneFun F ((k : ℂ) - Complex.I * (η : ℂ))‖ ^ 2) =
        (2 * Real.pi)⁻¹ * ∫ k : ℝ, ‖f.halfPlaneFunction ((η : ℂ) + Complex.I * (k : ℂ))‖ ^ 2 := by
    have hfun : (fun k : ℝ ↦ ‖lowerHalfPlaneFun F ((k : ℂ) - Complex.I * (η : ℂ))‖ ^ 2) =
        fun k : ℝ ↦ (2 * Real.pi)⁻¹ *
          ‖f.halfPlaneFunction ((η : ℂ) + Complex.I * (k : ℂ))‖ ^ 2 := by
      ext k
      have harg :
          Complex.I * ((k : ℂ) - Complex.I * (η : ℂ)) = (η : ℂ) + Complex.I * (k : ℂ) := by
        linear_combination (-(η : ℂ)) * Complex.I_sq
      rw [lowerHalfPlaneFun_def, harg, norm_mul, mul_pow, norm_inv_sqrt_two_pi_sq]
    rw [hfun, integral_const_mul]
  simp_rw [heq]; exact f.tendsto_integral_norm_halfPlaneFunction_sq

/-! ### Periodic boundary symbol `η₀(k) = 2(1 - \cos k)` and boundary quadratic form -/

/-- The `2π`-periodic boundary symbol `η₀(k) = 2(1 - \cos k)` of `η₀ = Δ† Δ`. -/
def bbmBoundarySymbol (k : ℝ) : ℝ := 2 * (1 - Real.cos k)

theorem bbmBoundarySymbol_def (k : ℝ) : bbmBoundarySymbol k = 2 * (1 - Real.cos k) := (rfl)

/-- Nonnegativity `0 ≤ η₀(k)` for all `k ∈ ℝ`. -/
theorem bbmBoundarySymbol_nonneg (k : ℝ) : 0 ≤ bbmBoundarySymbol k := by
  rw [bbmBoundarySymbol_def]; linarith [Real.cos_le_one k]

/-- Uniform upper bound `η₀(k) ≤ 4` for all `k ∈ ℝ`. -/
theorem bbmBoundarySymbol_le_four (k : ℝ) : bbmBoundarySymbol k ≤ 4 := by
  rw [bbmBoundarySymbol_def]; linarith [Real.neg_one_le_cos k]

/-- Continuity of `bbmBoundarySymbol` on `ℝ`. -/
theorem continuous_bbmBoundarySymbol : Continuous bbmBoundarySymbol := by
  rw [funext bbmBoundarySymbol_def]; fun_prop

/-- Periodicity `η₀(k + 2π) = η₀(k)` of the boundary symbol. -/
theorem bbmBoundarySymbol_add_two_pi (k : ℝ) :
    bbmBoundarySymbol (k + 2 * Real.pi) = bbmBoundarySymbol k := by
  rw [bbmBoundarySymbol_def, Real.cos_add_two_pi, bbmBoundarySymbol_def]

/-- Boundary symbol identity `‖1 - e^{-ik}‖² = 2(1 - \cos k)`. -/
theorem norm_sq_one_sub_exp_neg_I_mul (k : ℝ) :
    ‖1 - Complex.exp (-Complex.I * (k : ℂ))‖ ^ 2 = bbmBoundarySymbol k := by
  have hexp : Complex.exp (-Complex.I * (k : ℂ)) =
      (Real.cos k : ℂ) - (Real.sin k : ℂ) * Complex.I := by
    rw [show -Complex.I * (k : ℂ) = ((-k : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [← Complex.normSq_eq_norm_sq, show 1 - Complex.exp (-Complex.I * (k : ℂ)) =
    ((1 - Real.cos k : ℝ) : ℂ) + (Real.sin k : ℂ) * Complex.I by rw [hexp]; push_cast; ring,
    Complex.normSq_add_mul_I, bbmBoundarySymbol_def]
  linear_combination Real.cos_sq_add_sin_sq k

/-- Zero-locus characterization `η₀(k) = 0 ↔ k ∈ 2πℤ`. -/
theorem bbmBoundarySymbol_eq_zero_iff (k : ℝ) :
    bbmBoundarySymbol k = 0 ↔ ∃ n : ℤ, k = 2 * Real.pi * (n : ℝ) := by
  rw [bbmBoundarySymbol_def, mul_eq_zero, sub_eq_zero]
  simp only [OfNat.ofNat_ne_zero, false_or, eq_comm (a := (1 : ℝ)), Real.cos_eq_one_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, by linarith⟩, fun ⟨n, hn⟩ ↦ ⟨n, by linarith⟩⟩

private def oneSubExpBCF : ℝ →ᵇ (ℂ →L[ℂ] ℂ) :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun k : ℝ ↦ (1 - Complex.exp (-Complex.I * (k : ℂ))) • ContinuousLinearMap.id ℂ ℂ,
      by fun_prop⟩ 4 fun k₁ k₂ ↦ by
      have hle (k : ℝ) :
          ‖(1 - Complex.exp (-Complex.I * (k : ℂ))) • ContinuousLinearMap.id ℂ ℂ‖ ≤ 2 := by
        rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
        have hexp : ‖Complex.exp (-Complex.I * (k : ℂ))‖ = 1 := by
          rw [show -Complex.I * (k : ℂ) = ((-k : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I (-k)
        have htri := norm_sub_le (1 : ℂ) (Complex.exp (-Complex.I * (k : ℂ)))
        rw [norm_one, hexp] at htri; linarith
      refine (dist_le_norm_add_norm _ _).trans ?_
      dsimp only [ContinuousMap.coe_mk]; linarith [hle k₁, hle k₂]

/-- Under `halfLineFourier`, the half-line shift difference `Δ = I - Ŝ` becomes boundary
multiplication by `1 - e^{-ik}` on `L²(ℝ, dk)`. -/
theorem coeFn_halfLineFourier_shiftDiff (ψ : HalfLineL2) :
    (halfLineFourier (shiftDiff ψ) : ℝ → ℂ) =ᵐ[volume]
      fun k : ℝ ↦ (1 - Complex.exp (-Complex.I * (k : ℂ))) * (halfLineFourier ψ : ℝ → ℂ) k := by
  let M : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    oneSubExpBCF.mulLp (volume : Measure ℝ) 2 ENNReal.ofNat_ne_top
  have htest (φ : TestDomain) : halfLineFourier (shiftDiff (testDomainToL2 φ)) =
      M (halfLineFourier (testDomainToL2 φ)) := by
    rw [← testDomainToL2_testShiftDiff, Lp.ext_iff]
    filter_upwards [coeFn_halfLineFourier_testDomain (testShiftDiff φ),
      coeFn_halfLineFourier_testDomain φ,
      oneSubExpBCF.coeFn_mulLp (hp := ENNReal.ofNat_ne_top) (halfLineFourier (testDomainToL2 φ))]
      with k hk1 hk2 hkM
    rw [hk1, hkM]
    change ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        (∫ x : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * testShiftDiff φ x) =
      (1 - Complex.exp (-Complex.I * (k : ℂ))) * (halfLineFourier (testDomainToL2 φ) : ℝ → ℂ) k
    rw [hk2]
    have hint1 : Integrable
        (fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * φ x) volume :=
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_mul, Complex.norm_exp, show (-Complex.I * (k : ℂ) * (x : ℂ)).re = 0 by simp]
          simp)
    have hint2 : Integrable
        (fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * φ (x - 1)) volume :=
      ((testRightShift φ).continuous.integrable_of_hasCompactSupport
        (testRightShift φ).hasCompactSupport).norm.mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_mul, Complex.norm_exp, ← testRightShift_eq_sub,
            show (-Complex.I * (k : ℂ) * (x : ℂ)).re = 0 by simp]; simp)
    have hfun : (fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * testShiftDiff φ x) =
        fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * φ x -
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * φ (x - 1) := by
      ext x; rw [testShiftDiff_apply, shiftDiffFun_apply, ← testRightShift_apply,
        testRightShift_eq_sub, mul_sub]
    have hshift : (∫ x : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * φ (x - 1)) =
        Complex.exp (-Complex.I * (k : ℂ)) *
          ∫ u : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) * φ u := by
      have hcomp := integral_add_right_eq_self (μ := volume)
        (fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * φ (x - 1)) 1
      simp only [add_sub_cancel_right] at hcomp; rw [← hcomp]
      have hexp : (fun u : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * ((u + 1 : ℝ) : ℂ)) * φ u) =
          fun u : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ)) *
            (Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) * φ u) := by
        ext u; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hexp, integral_const_mul]
    rw [hfun, integral_sub hint1 hint2, hshift]; ring
  have heq : halfLineFourier (shiftDiff ψ) = M (halfLineFourier ψ) :=
    congrFun (denseRange_testDomainToL2.equalizer
      (halfLineFourier.continuous.comp shiftDiff.continuous)
      (M.continuous.comp halfLineFourier.continuous) (funext htest)) ψ
  rw [heq]
  exact oneSubExpBCF.coeFn_mulLp (hp := ENNReal.ofNat_ne_top) (halfLineFourier ψ)

/-- The boundary quadratic form `q₀[F] = ∫_ℝ η₀(k) ‖F(k)‖² dk` on `H²(ℂ⁻)`. -/
def boundaryMetricForm (F : LowerHalfPlaneHardySpace) : ℝ :=
  ∫ k : ℝ, bbmBoundarySymbol k * ‖(F : Lp ℂ 2 (volume : Measure ℝ)) k‖ ^ 2

theorem boundaryMetricForm_def (F : LowerHalfPlaneHardySpace) :
    boundaryMetricForm F =
      ∫ k : ℝ, bbmBoundarySymbol k * ‖(F : Lp ℂ 2 (volume : Measure ℝ)) k‖ ^ 2 := (rfl)

/-- Nonnegativity `0 ≤ boundaryMetricForm F` on `H²(ℂ⁻)`. -/
theorem boundaryMetricForm_nonneg (F : LowerHalfPlaneHardySpace) : 0 ≤ boundaryMetricForm F :=
  integral_nonneg fun k ↦ mul_nonneg (bbmBoundarySymbol_nonneg k) (sq_nonneg _)

/-- Upper bound `boundaryMetricForm F ≤ 4 ‖F‖²` on `H²(ℂ⁻)`. -/
theorem boundaryMetricForm_le_four_mul_norm_sq (F : LowerHalfPlaneHardySpace) :
    boundaryMetricForm F ≤ 4 * ‖F‖ ^ 2 := by
  let G : Lp ℂ 2 (volume : Measure ℝ) := F
  have hintG : Integrable (fun k : ℝ ↦ ‖G k‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).1 (Lp.memLp G)
  have hintF : Integrable (fun k : ℝ ↦ bbmBoundarySymbol k * ‖G k‖ ^ 2) volume := by
    refine (hintG.const_mul 4).mono'
      (continuous_bbmBoundarySymbol.aestronglyMeasurable.mul hintG.aestronglyMeasurable) ?_
    filter_upwards with k
    rw [Real.norm_of_nonneg (mul_nonneg (bbmBoundarySymbol_nonneg k) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (bbmBoundarySymbol_le_four k) (sq_nonneg _)
  have hnorm : ‖G‖ ^ 2 = ‖F‖ ^ 2 := rfl
  rw [boundaryMetricForm_def, ← hnorm, ← integral_norm_sq_Lp_eq G, ← integral_const_mul]
  exact integral_mono hintF (hintG.const_mul 4) fun k ↦
    mul_le_mul_of_nonneg_right (bbmBoundarySymbol_le_four k) (sq_nonneg _)

/-- Plancherel identity `boundaryMetricForm (𝓕 ψ) = ‖Δ ψ‖²` for every `ψ ∈ L²(ℝ₊)`. -/
theorem boundaryMetricForm_paleyWienerLowerEquiv (ψ : HalfLineL2) :
    boundaryMetricForm (paleyWienerLowerEquiv ψ) = ‖shiftDiff ψ‖ ^ 2 := by
  rw [← norm_halfLineFourier (shiftDiff ψ), ← integral_norm_sq_Lp_eq, boundaryMetricForm_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_halfLineFourier_shiftDiff ψ] with k hk
  rw [hk, norm_mul, mul_pow, norm_sq_one_sub_exp_neg_I_mul, coe_paleyWienerLowerEquiv]

/-- Boundary quadratic-form representation `⟪ψ, η₀ ψ⟫ = boundaryMetricForm (𝓕 ψ)` on `L²(ℝ₊)`. -/
theorem inner_bbmMetricOp_eq_boundaryMetricForm (ψ : HalfLineL2) :
    ⟪ψ, bbmMetricOp ψ⟫_ℂ = ((boundaryMetricForm (paleyWienerLowerEquiv ψ) : ℝ) : ℂ) := by
  rw [inner_bbmMetricOp_self, boundaryMetricForm_paleyWienerLowerEquiv]

private def bbmSymbolBCF : ℝ →ᵇ (ℂ →L[ℂ] ℂ) :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun k : ℝ ↦ (bbmBoundarySymbol k : ℂ) • ContinuousLinearMap.id ℂ ℂ,
      (Complex.continuous_ofReal.comp continuous_bbmBoundarySymbol).smul continuous_const⟩
    8 fun k₁ k₂ ↦ by
      have hle (k : ℝ) : ‖(bbmBoundarySymbol k : ℂ) • ContinuousLinearMap.id ℂ ℂ‖ ≤ 4 := by
        rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (bbmBoundarySymbol_nonneg k)]
        exact bbmBoundarySymbol_le_four k
      refine (dist_le_norm_add_norm _ _).trans ?_
      dsimp only [ContinuousMap.coe_mk]; linarith [hle k₁, hle k₂]

/-- Bounded multiplication operator `G(k) ↦ η₀(k) G(k)` on the ambient space `L²(ℝ, dk)`. -/
def ambientSymbolMultiplier : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  bbmSymbolBCF.mulLp (volume : Measure ℝ) 2 ENNReal.ofNat_ne_top

/-- `ambientSymbolMultiplier` acts almost everywhere on `ℝ` as multiplication by `η₀(k)`. -/
theorem coeFn_ambientSymbolMultiplier (G : Lp ℂ 2 (volume : Measure ℝ)) :
    (ambientSymbolMultiplier G : ℝ → ℂ) =ᵐ[volume]
      fun k : ℝ ↦ (bbmBoundarySymbol k : ℂ) * G k :=
  bbmSymbolBCF.coeFn_mulLp (hp := ENNReal.ofNat_ne_top) G

/-- `ambientSymbolMultiplier` is self-adjoint on `L²(ℝ, dk)`. -/
theorem isSelfAdjoint_ambientSymbolMultiplier : IsSelfAdjoint ambientSymbolMultiplier := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ambientSymbolMultiplier,
    BoundedContinuousFunction.adjoint_mulLp]
  congr 1; ext k
  simp [bbmSymbolBCF, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id]

/-- Operator-norm bound `‖ambientSymbolMultiplier‖ ≤ 4` on `L²(ℝ, dk)`. -/
theorem norm_ambientSymbolMultiplier_le_four : ‖ambientSymbolMultiplier‖ ≤ 4 := by
  refine (bbmSymbolBCF.norm_mulLp_le (μ := volume) (p := 2) (hp := ENNReal.ofNat_ne_top)).trans ?_
  refine (BoundedContinuousFunction.norm_le (by norm_num)).2 fun k ↦ ?_
  change ‖(bbmBoundarySymbol k : ℂ) • ContinuousLinearMap.id ℂ ℂ‖ ≤ 4
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (bbmBoundarySymbol_nonneg k)]
  exact bbmBoundarySymbol_le_four k

/-- Compatibility of `ambientSymbolMultiplier` with `boundaryMetricForm` on `H²(ℂ⁻)`. -/
theorem inner_ambientSymbolMultiplier_eq_boundaryMetricForm (F : LowerHalfPlaneHardySpace) :
    ⟪(F : Lp ℂ 2 (volume : Measure ℝ)),
      ambientSymbolMultiplier (F : Lp ℂ 2 (volume : Measure ℝ))⟫_ℂ =
      ((boundaryMetricForm F : ℝ) : ℂ) := by
  let G : Lp ℂ 2 (volume : Measure ℝ) := F
  rw [inner_Lp_eq_integral, boundaryMetricForm_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ambientSymbolMultiplier G] with k hk
  change star (G k) * (ambientSymbolMultiplier G : ℝ → ℂ) k =
    ((bbmBoundarySymbol k * ‖G k‖ ^ 2 : ℝ) : ℂ)
  have hstar : star (G k) * G k = ((‖G k‖ ^ 2 : ℝ) : ℂ) := by
    simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [hk, show star (G k) * ((bbmBoundarySymbol k : ℂ) * G k) =
    (bbmBoundarySymbol k : ℂ) * (star (G k) * G k) by ring, hstar, Complex.ofReal_mul]

/-- Because `{k ∈ ℝ | η₀(k) = 0} = 2πℤ` is countable and hence Lebesgue-null, multiplication by
`η₀(k)` on `L²(ℝ, dk)` has trivial kernel. -/
theorem ker_ambientSymbolMultiplier :
    LinearMap.ker ambientSymbolMultiplier.toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro G hG
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hG
  have hzero_set : {k : ℝ | bbmBoundarySymbol k = 0} =
      Set.range (fun n : ℤ ↦ 2 * Real.pi * (n : ℝ)) := by
    ext k; rw [Set.mem_ofPred_eq, bbmBoundarySymbol_eq_zero_iff, Set.mem_range]; simp [eq_comm]
  have hnull : (volume : Measure ℝ) {k : ℝ | bbmBoundarySymbol k = 0} = 0 := by
    rw [hzero_set]; exact (Set.countable_range _).measure_zero volume
  have hne_ae : ∀ᵐ k : ℝ ∂volume, bbmBoundarySymbol k ≠ 0 := ae_iff.2 (by simpa using hnull)
  have hae0 : (ambientSymbolMultiplier G : ℝ → ℂ) =ᵐ[volume] 0 := by
    rw [hG]; exact Lp.coeFn_zero ℂ 2 volume
  rw [Lp.ext_iff]; refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 volume).symm
  filter_upwards [coeFn_ambientSymbolMultiplier G, hae0, hne_ae] with k hk1 hk2 hkne
  rw [hk1, Pi.zero_apply, mul_eq_zero] at hk2
  exact hk2.resolve_left (Complex.ofReal_ne_zero.2 hkne)

end Papers.arxiv_2607_19067
