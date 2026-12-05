module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reznichenko E. A., Sadovnichiy Yu., "A New
   Approach to Universal Measurability", arXiv:2609.14414, https://arxiv.org/abs/2609.14414.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule

import Mathlib.MeasureTheory.VectorMeasure.Order
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness

/-!
# Signed Riesz–Markov–Kakutani Representation on Compact Hausdorff Spaces

Establishes the signed Riesz–Markov–Kakutani representation theorem on compact Hausdorff Borel
spaces `K` directly from `TauCeti`'s `VectorMeasure.regularSubmodule` and
`TauCeti.RealRMK.posPart`/`negPart`, providing:

- `variation_regular_iff_jordanParts_regular`: regularity of `μ.variation` iff both Jordan parts
  are regular.
- `integralContinuousMap_apply_eq_integral`: integral representation against Jordan parts.
- `norm_toDual_regularSubmodule`: exact total-variation isometry `‖toDual K ℝ μ‖ = ‖μ‖`.
- `signedRieszCompactEquiv`: linear isometric equivalence
  `VectorMeasure.regularSubmodule K ℝ ≃ₗᵢ[ℝ] StrongDual ℝ C(K, ℝ)`.
- `regular_signedMeasure_nonneg_iff`: positivity criterion on `C(K, ℝ)`.
- `integralContinuousMap_toSignedMeasure` and `integralContinuousMap_injective`.

This module uses standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_14414

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology CompactlySupported

section Regularity

variable {K : Type*} [TopologicalSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

/-- A signed Borel measure on a Hausdorff Borel space has regular variation if and only if both
parts of its Jordan decomposition are regular. -/
theorem variation_regular_iff_jordanParts_regular (μ : SignedMeasure K) :
    μ.variation.Regular ↔
      μ.toJordanDecomposition.posPart.Regular ∧ μ.toJordanDecomposition.negPart.Regular := by
  have hv : μ.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart = μ.variation :=
    SignedMeasure.totalVariation_eq_variation μ
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun ⟨_, _⟩ ↦ ?_⟩
  · exact (Measure.absolutelyContinuous_of_le (hv ▸ Measure.le_add_right le_rfl)).regular
  · exact (Measure.absolutelyContinuous_of_le (hv ▸ Measure.le_add_left le_rfl)).regular
  · rw [← hv]
    have : μ.toJordanDecomposition.posPart.InnerRegular := inferInstance
    have : μ.toJordanDecomposition.negPart.InnerRegular := inferInstance
    infer_instance

end Regularity

section IntegralBridge

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Integration of a continuous function `f : C(K, ℝ)` against a signed measure `μ` equals the
difference of its integrals against the positive and negative Jordan parts of `μ`. -/
theorem integralContinuousMap_apply_eq_integral (μ : SignedMeasure K) (f : C(K, ℝ)) :
    VectorMeasure.integralContinuousMap μ f =
      ∫ x, f x ∂μ.toJordanDecomposition.posPart -
        ∫ x, f x ∂μ.toJordanDecomposition.negPart := by
  rw [VectorMeasure.integralContinuousMap_apply]
  exact VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ
    (f.integrable μ.variation)

/-- Integration of `f : C(K, ℝ)` against `ν.toSignedMeasure` for a finite measure `ν` agrees
with Bochner integration against `ν`. -/
theorem integralContinuousMap_toSignedMeasure (ν : Measure K) [IsFiniteMeasure ν]
    (f : C(K, ℝ)) :
    VectorMeasure.integralContinuousMap ν.toSignedMeasure f = ∫ x, f x ∂ν := by
  rw [VectorMeasure.integralContinuousMap_apply, VectorMeasure.integral_mul_toSignedMeasure]

end IntegralBridge

section CompactT2

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]

omit [CompactSpace K] in
private lemma measureReal_sub_integral_le_of_compact {ρ : Measure K} [IsFiniteMeasure ρ]
    {S C : Set K} {h : K → ℝ} {ε : ℝ} (hε : 0 < ε) (hρS : ρ S = 0) (hC : IsCompact C)
    (hCρ : ρ (Sᶜ \ C) < ENNReal.ofReal (ε / 4)) (hi : Integrable h ρ)
    (hbd : ∀ x, |h x| ≤ 1) (hC1 : ∀ x ∈ C, 1 - h x = 0) :
    ρ.real univ - ∫ x, h x ∂ρ ≤ ε / 2 := by
  have huniv : Cᶜ ⊆ S ∪ (Sᶜ \ C) := fun x hx ↦
    (em (x ∈ S)).elim Or.inl fun hxS ↦ Or.inr ⟨hxS, hx⟩
  have hcompl : ρ.real Cᶜ ≤ ε / 4 := by
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
    calc ρ Cᶜ ≤ ρ (S ∪ (Sᶜ \ C)) := measure_mono huniv
      _ ≤ ρ S + ρ (Sᶜ \ C) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 4) := by rw [hρS, zero_add]; exact hCρ.le
  have hCm : MeasurableSet Cᶜ := hC.isClosed.measurableSet.compl
  have hind : Integrable (fun x ↦ (2 : ℝ) * Cᶜ.indicator 1 x) ρ :=
    (IntegrableOn.integrable_indicator integrableOn_const hCm).const_mul 2
  rw [show ρ.real univ - ∫ x, h x ∂ρ = ∫ x, (1 - h x) ∂ρ by
    rw [integral_sub (integrable_const 1) hi, integral_const, smul_eq_mul, mul_one]]
  calc ∫ x, (1 - h x) ∂ρ ≤ ∫ x, (2 : ℝ) * Cᶜ.indicator 1 x ∂ρ := by
        refine integral_mono ((integrable_const 1).sub hi) hind fun x ↦ ?_
        by_cases hx : x ∈ C
        · simp [hx, hC1 x hx]
        · rw [indicator_of_mem (show x ∈ Cᶜ from hx), Pi.one_apply, mul_one]
          linarith [(abs_le.mp (hbd x)).1]
    _ = 2 * ρ.real Cᶜ := by rw [integral_const_mul, integral_indicator_one hCm]
    _ ≤ ε / 2 := by linarith

/-- The integration map `VectorMeasure.regularSubmodule.toDual K ℝ` is an isometry. -/
theorem norm_toDual_regularSubmodule (μ : VectorMeasure.regularSubmodule K ℝ) :
    ‖VectorMeasure.regularSubmodule.toDual K ℝ μ‖ = ‖μ‖ := by
  refine le_antisymm (VectorMeasure.regularSubmodule.norm_toDual_le μ)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  let σ : SignedMeasure K := (μ : VectorMeasure K ℝ)
  set j := σ.toJordanDecomposition
  have hσreg : σ.variation.Regular := VectorMeasure.mem_regularSubmodule.mp μ.2
  have hjp := (variation_regular_iff_jordanParts_regular σ).mp hσreg
  have := hjp.1
  have := hjp.2
  obtain ⟨S, hS, hSpos, hSneg⟩ := j.mutuallySingular
  have hδpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨K₁, hK₁S, hK₁c, hK₁μ⟩ :=
    hS.compl.exists_isCompact_sdiff_lt (measure_ne_top j.posPart Sᶜ) hδpos.ne'
  obtain ⟨K₂, hK₂S, hK₂c, hK₂μ⟩ :=
    hS.exists_isCompact_sdiff_lt (measure_ne_top j.negPart S) hδpos.ne'
  have hdisj : Disjoint K₂ K₁ :=
    Set.disjoint_left.mpr fun x hx₂ hx₁ ↦ hK₁S hx₁ (hK₂S hx₂)
  obtain ⟨χ, hχ0, hχ1, hχ01⟩ :=
    exists_continuous_zero_one_of_isClosed hK₂c.isClosed hK₁c.isClosed hdisj
  let f : C(K, ℝ) := (2 : ℝ) • χ - 1
  have hf_val (x : K) : f x = 2 * χ x - 1 := rfl
  have hf_abs (x : K) : |f x| ≤ 1 := abs_le.mpr
    ⟨by linarith [hf_val x, (hχ01 x).1], by linarith [hf_val x, (hχ01 x).2]⟩
  have hfnorm : ‖f‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by simpa [Real.norm_eq_abs] using hf_abs x
  have h1p := measureReal_sub_integral_le_of_compact hε hSpos hK₁c hK₁μ
    (f.integrable j.posPart) hf_abs fun x hx ↦ by
      rw [hf_val, hχ1 hx, Pi.one_apply]
      ring
  have h1n : j.negPart.real univ + ∫ x, f x ∂j.negPart ≤ ε / 2 := by
    have h := measureReal_sub_integral_le_of_compact (h := fun x ↦ -f x) hε
      (by simpa using hSneg) hK₂c (by simpa using hK₂μ)
      (f.integrable j.negPart).neg (fun x ↦ by simpa using hf_abs x) fun x hx ↦ by
        simp only [hf_val, hχ0 hx, Pi.zero_apply]
        ring
    simpa [integral_neg, sub_neg_eq_add] using h
  have hnorm_μ : ‖μ‖ = j.posPart.real univ + j.negPart.real univ := by
    rw [VectorMeasure.regularSubmodule.norm_def, ← SignedMeasure.totalVariation_eq_variation σ,
      SignedMeasure.totalVariation, measureReal_add_apply]
  have hf_bound : VectorMeasure.regularSubmodule.toDual K ℝ μ f ≤
      ‖VectorMeasure.regularSubmodule.toDual K ℝ μ‖ :=
    (le_abs_self _).trans ((VectorMeasure.regularSubmodule.toDual K ℝ μ).le_opNorm f |>.trans
      (mul_le_of_le_one_right (norm_nonneg _) hfnorm))
  rw [VectorMeasure.regularSubmodule.toDual_apply, ← VectorMeasure.integralContinuousMap_apply,
    integralContinuousMap_apply_eq_integral] at hf_bound
  linarith

private def continuousMapToCompactlySupported : C(K, ℝ) →ₗ[ℝ] C_c(K, ℝ) where
  toFun f := ⟨f, HasCompactSupport.of_compactSpace f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma rieszMeasure_univ_le_of_dual (P : C_c(K, ℝ) →ₚ[ℝ] ℝ) {C : ℝ}
    (hP : ∀ g : C_c(K, ℝ), 0 ≤ g → (∀ x, g x ≤ 1) → P g ≤ C) :
    RealRMK.rieszMeasure P univ ≤ ENNReal.ofReal C := by
  let oneCc : C_c(K, ℝ) := ⟨1, HasCompactSupport.of_compactSpace 1⟩
  have hone0 : 0 ≤ oneCc := fun _ ↦ zero_le_one
  have hone1 : ∀ x, oneCc x ≤ 1 := fun _ ↦ le_rfl
  calc RealRMK.rieszMeasure P univ
      ≤ ENNReal.ofReal (P oneCc) :=
        RealRMK.rieszMeasure_le_of_eq_one P (fun _ ↦ zero_le_one) isCompact_univ fun _ _ ↦ rfl
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hP oneCc hone0 hone1)

private lemma toDual_regularSubmodule_surjective :
    Function.Surjective (VectorMeasure.regularSubmodule.toDual K ℝ) := by
  intro φ
  let Λ : C_c(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ φ g.toContinuousMap
      map_add' := fun g₁ g₂ ↦ φ.map_add g₁.toContinuousMap g₂.toContinuousMap
      map_smul' := fun c g ↦ φ.map_smul c g.toContinuousMap }
  have hΛ : ∀ f : C_c(K, ℝ), BddAbove (Λ '' Icc 0 f) := by
    intro f
    refine ⟨‖φ‖ * ‖f.toContinuousMap‖, ?_⟩
    rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
    have hgn : ‖g.toContinuousMap‖ ≤ ‖f.toContinuousMap‖ := by
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
      rw [Real.norm_eq_abs, show g.toContinuousMap x = g x from rfl, abs_of_nonneg (hg0 x)]
      exact (hgf x).trans ((le_abs_self (f x)).trans
        (by simpa [Real.norm_eq_abs] using f.toContinuousMap.norm_coe_le_norm x))
    calc Λ g = φ g.toContinuousMap := rfl
      _ ≤ |φ g.toContinuousMap| := le_abs_self _
      _ ≤ ‖φ‖ * ‖g.toContinuousMap‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * ‖f.toContinuousMap‖ := mul_le_mul_of_nonneg_left hgn (norm_nonneg φ)
  let P := TauCeti.RealRMK.posPart Λ hΛ
  let N := TauCeti.RealRMK.negPart Λ hΛ
  let μ₁ := RealRMK.rieszMeasure P
  let μ₂ := RealRMK.rieszMeasure N
  have hμ₁_univ : μ₁ univ ≤ ENNReal.ofReal ‖φ‖ := by
    refine rieszMeasure_univ_le_of_dual P fun f hf0 hf1 ↦ ?_
    refine TauCeti.RealRMK.posPart_apply_le hΛ hf0 fun g hg0 hgf ↦ ?_
    have hg_norm : ‖g.toContinuousMap‖ ≤ 1 :=
      (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
        rw [Real.norm_eq_abs, show g.toContinuousMap x = g x from rfl, abs_of_nonneg (hg0 x)]
        exact (hgf x).trans (hf1 x)
    calc Λ g ≤ |φ g.toContinuousMap| := le_abs_self _
      _ ≤ ‖φ‖ * ‖g.toContinuousMap‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hg_norm (norm_nonneg φ)
      _ = ‖φ‖ := mul_one _
  have hμ₂_univ : μ₂ univ ≤ ENNReal.ofReal ‖φ‖ := by
    refine rieszMeasure_univ_le_of_dual N fun f hf0 hf1 ↦ ?_
    refine TauCeti.RealRMK.negPart_apply_le hΛ hf0 fun g hg0 hgf ↦ ?_
    have hg_norm : ‖g.toContinuousMap‖ ≤ 1 :=
      (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
        rw [Real.norm_eq_abs, show g.toContinuousMap x = g x from rfl, abs_of_nonneg (hg0 x)]
        exact (hgf x).trans (hf1 x)
    calc -Λ g ≤ |φ g.toContinuousMap| := neg_le_abs _
      _ ≤ ‖φ‖ * ‖g.toContinuousMap‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hg_norm (norm_nonneg φ)
      _ = ‖φ‖ := mul_one _
  have : IsFiniteMeasure μ₁ := ⟨lt_of_le_of_lt hμ₁_univ ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μ₂ := ⟨lt_of_le_of_lt hμ₂_univ ENNReal.ofReal_lt_top⟩
  have hreg₁ : (μ₁.toSignedMeasure).variation.Regular := by
    rw [Measure.variation_toSignedMeasure]
    exact RealRMK.regular_rieszMeasure P
  have hreg₂ : (μ₂.toSignedMeasure).variation.Regular := by
    rw [Measure.variation_toSignedMeasure]
    exact RealRMK.regular_rieszMeasure N
  have hreg : (μ₁.toSignedMeasure - μ₂.toSignedMeasure).variation.Regular :=
    VectorMeasure.regular_variation_sub
  refine ⟨⟨μ₁.toSignedMeasure - μ₂.toSignedMeasure, VectorMeasure.mem_regularSubmodule.mpr hreg⟩,
    ?_⟩
  ext f
  let fc : C_c(K, ℝ) := continuousMapToCompactlySupported f
  rw [VectorMeasure.regularSubmodule.toDual_apply]
  change ∫ᵛ x, (fc x : ℝ) ∂[ContinuousLinearMap.mul ℝ ℝ;
      μ₁.toSignedMeasure - μ₂.toSignedMeasure] = Λ fc
  rw [VectorMeasure.integral_mul_toSignedMeasure_sub fc.integrable fc.integrable]
  exact TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart hΛ fc

/-- **Compact Signed Riesz–Markov–Kakutani Representation Theorem**: on any compact Hausdorff
Borel space `K`, integration induces a linear isometric equivalence between signed Borel measures
of regular variation (`VectorMeasure.regularSubmodule K ℝ`) and `StrongDual ℝ C(K, ℝ)`. -/
noncomputable def signedRieszCompactEquiv :
    VectorMeasure.regularSubmodule K ℝ ≃ₗᵢ[ℝ] StrongDual ℝ C(K, ℝ) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (VectorMeasure.regularSubmodule.toDual K ℝ).toLinearMap
      norm_map' := norm_toDual_regularSubmodule }
    toDual_regularSubmodule_surjective

/-- Evaluation of `signedRieszCompactEquiv` agrees with `VectorMeasure.integralContinuousMap`. -/
@[simp]
theorem signedRieszCompactEquiv_apply (μ : VectorMeasure.regularSubmodule K ℝ) (f : C(K, ℝ)) :
    signedRieszCompactEquiv μ f = VectorMeasure.integralContinuousMap (μ : SignedMeasure K) f := by
  rw [signedRieszCompactEquiv, LinearIsometryEquiv.coe_ofSurjective]
  dsimp
  rw [VectorMeasure.regularSubmodule.toDual_apply, VectorMeasure.integralContinuousMap_apply]

/-- Characterization of the inverse `signedRieszCompactEquiv.symm φ = μ`. -/
theorem signedRieszCompactEquiv_symm_eq_iff (φ : StrongDual ℝ C(K, ℝ))
    (μ : VectorMeasure.regularSubmodule K ℝ) :
    signedRieszCompactEquiv.symm φ = μ ↔
      VectorMeasure.integralContinuousMap (μ : SignedMeasure K) = φ := by
  rw [LinearIsometryEquiv.symm_apply_eq, eq_comm]
  constructor <;> intro h <;> ext f
  · simpa [signedRieszCompactEquiv_apply] using DFunLike.congr_fun h f
  · simpa [signedRieszCompactEquiv_apply] using DFunLike.congr_fun h f

/-- Two signed Borel measures of regular variation on a compact Hausdorff space coincide if they
induce the same functional on `C(K, ℝ)`. -/
theorem integralContinuousMap_injective {μ ν : SignedMeasure K}
    [μ.variation.Regular] [ν.variation.Regular]
    (h : VectorMeasure.integralContinuousMap μ = VectorMeasure.integralContinuousMap ν) :
    μ = ν :=
  VectorMeasure.ext_of_integral_eq_on_continuousMap fun f ↦ by
    simpa only [VectorMeasure.integralContinuousMap_apply] using DFunLike.congr_fun h f

/-- A signed Borel measure with compact-inner-regular Jordan parts on finite-measure sets is
nonnegative if and only if its pairing on `C(K, ℝ)` is nonnegative on nonnegative functions. -/
theorem regular_signedMeasure_nonneg_iff (μ : SignedMeasure K)
    [μ.toJordanDecomposition.posPart.InnerRegularCompactLTTop]
    [μ.toJordanDecomposition.negPart.InnerRegularCompactLTTop] :
    0 ≤ μ ↔ ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ VectorMeasure.integralContinuousMap μ f := by
  refine ⟨fun hμ f hf ↦ ?_, fun hpos ↦ ?_⟩
  · have hneg : μ.toJordanDecomposition.negPart = 0 := by
      have h0 : μ.toJordanDecomposition.posPart.toSignedMeasure -
          μ.toJordanDecomposition.negPart.toSignedMeasure = μ := by
        simpa [JordanDecomposition.toSignedMeasure] using μ.toSignedMeasure_toJordanDecomposition
      obtain ⟨S, hS, hSpos, hSneg⟩ := μ.toJordanDecomposition.mutuallySingular
      ext s hs
      have hμs := VectorMeasure.le_iff.mp hμ (s ∩ S) (hs.inter hS)
      rw [← h0, _root_.sub_apply, Measure.toSignedMeasure_apply_measurable (hs.inter hS),
        Measure.toSignedMeasure_apply_measurable (hs.inter hS)] at hμs
      have hp0 : μ.toJordanDecomposition.posPart (s ∩ S) = 0 :=
        measure_mono_null inter_subset_right hSpos
      have hn0 : μ.toJordanDecomposition.negPart.real (s ∩ S) = 0 := by
        have hle0 : μ.toJordanDecomposition.negPart.real (s ∩ S) ≤ 0 := by
          simpa [measureReal_def, hp0] using hμs
        exact le_antisymm hle0 measureReal_nonneg
      have hnS : μ.toJordanDecomposition.negPart.real s =
          μ.toJordanDecomposition.negPart.real (s ∩ S) := by
        have hsplit : s = (s ∩ S) ∪ (s ∩ Sᶜ) := (inter_union_compl s S).symm
        conv_lhs => rw [hsplit]
        rw [measureReal_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
          (hs.inter hS.compl), measureReal_def (s := s ∩ Sᶜ),
          measure_mono_null inter_subset_right hSneg, ENNReal.toReal_zero, add_zero]
      simp only [FunLike.coe_zero, Pi.zero_apply]
      rw [← measureReal_eq_zero_iff (measure_ne_top _ _), hnS, hn0]
    rw [integralContinuousMap_apply_eq_integral, hneg, integral_zero_measure, sub_zero]
    exact integral_nonneg hf
  · let Λ : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
      PositiveLinearMap.mk₀
        { toFun := fun g ↦ VectorMeasure.integralContinuousMap μ g.toContinuousMap
          map_add' := fun g₁ g₂ ↦ by
            have hadd : (g₁ + g₂).toContinuousMap = g₁.toContinuousMap + g₂.toContinuousMap := rfl
            rw [hadd, map_add]
          map_smul' := fun c g ↦ by
            have hsmul : (c • g).toContinuousMap = c • g.toContinuousMap := rfl
            rw [hsmul, map_smul, RingHom.id_apply] }
        fun g hg ↦ hpos g.toContinuousMap fun x ↦ hg x
    let ρ := RealRMK.rieszMeasure Λ
    have hρ_univ : ρ univ ≤ ENNReal.ofReal (Λ ⟨1, HasCompactSupport.of_compactSpace 1⟩) :=
      RealRMK.rieszMeasure_le_of_eq_one Λ (fun _ ↦ zero_le_one) isCompact_univ fun _ _ ↦ rfl
    have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ_univ ENNReal.ofReal_lt_top⟩
    have hρ_reg : (ρ.toSignedMeasure).variation.Regular := by
      rw [Measure.variation_toSignedMeasure]
      exact RealRMK.regular_rieszMeasure Λ
    have hμ_reg : μ.variation.Regular := by
      rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation]
      exact ⟨fun _ hU _ hr ↦ Measure.InnerRegular.innerRegular hU.measurableSet _ hr⟩
    have hρ_eq : VectorMeasure.integralContinuousMap ρ.toSignedMeasure =
        VectorMeasure.integralContinuousMap μ := by
      ext f
      let fc : C_c(K, ℝ) := continuousMapToCompactlySupported f
      rw [integralContinuousMap_toSignedMeasure, show (f : K → ℝ) = fc from rfl,
        RealRMK.integral_rieszMeasure Λ fc]
      rfl
    have hμ_eq : μ = ρ.toSignedMeasure := integralContinuousMap_injective hρ_eq.symm
    rw [hμ_eq]
    exact Measure.zero_le_toSignedMeasure ρ

end CompactT2

end Papers.arxiv_2609_14414
