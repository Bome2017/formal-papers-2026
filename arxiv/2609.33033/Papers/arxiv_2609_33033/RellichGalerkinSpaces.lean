module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "Formalization of the Galerkin
   Construction for the Two-Dimensional Navier--Stokes Equations in Lean", arXiv:2609.33033,
   https://arxiv.org/abs/2609.33033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Papers.arxiv_2609_33033.RellichGalerkin
public import Papers.arxiv_2609_33033.SpectralBases
public import Papers.arxiv_2609_33033.TransportClosures
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# General-Box Rellich Compactness, Gelfand Triple, and Spectral Galerkin Spaces

This module completes the rectangular Rellich compactness theorem and constructs the canonical
singular-value spectral Galerkin spaces on axis-aligned boxes
$Q = \prod_{i=1}^d [a_i, b_i] \subset \mathbb{R}^d$, proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_33033.isCompactOperator_boxScalarProj`,
  `Papers.arxiv_2609_33033.isCompactOperator_boxFullVelocityProj`,
  `Papers.arxiv_2609_33033.isCompactOperator_boxVelocityProj`: general-rectangle Rellich
  compactness of $S_Q : W_Q \to L^2(Q)$, $\widetilde{J}_Q : \widetilde{V}_Q \to
  L^2(Q; \mathbb{R}^d)$, and $J_Q : V_Q \to H_Q$ ($d \ge 1$) via affine rescaling to $[0, 1]^d$.
- `Papers.arxiv_2609_33033.norm_compLp_boxEnergySpace_sq`,
  `Papers.arxiv_2609_33033.memLp_boxGalerkinLift`,
  `Papers.arxiv_2609_33033.norm_toLp_boxGalerkinLift_le`,
  `Papers.arxiv_2609_33033.boxGelfandTriple_and_leray_bound`: compact Gelfand triple
  $V_Q \hookrightarrow H_Q \hookrightarrow V_Q'$, space--time Bochner $L^2(\nu; V_Q)$ graph norm
  identity, and lifted Galerkin energy bound.
- `Papers.arxiv_2609_33033.boxSpectralIndex`, `Papers.arxiv_2609_33033.boxEnergyBasis`,
  `Papers.arxiv_2609_33033.boxVelocityBasis`, `Papers.arxiv_2609_33033.boxSingularVal`,
  `Papers.arxiv_2609_33033.boxSpectralFinset`, `Papers.arxiv_2609_33033.boxScaledEnergyMode`,
  `Papers.arxiv_2609_33033.boxGalerkinSpace`, `Papers.arxiv_2609_33033.boxGalerkinLift`,
  `Papers.arxiv_2609_33033.boxGalerkinTestProj`,
  `Papers.arxiv_2609_33033.boxVelocityProj_boxGalerkinLift`,
  `Papers.arxiv_2609_33033.boxGalerkinLift_comp_boxGalerkinTestProj`,
  `Papers.arxiv_2609_33033.inner_boxGalerkinTestProj_scaledMode`,
  `Papers.arxiv_2609_33033.boxGalerkinDiffusionForm`,
  `Papers.arxiv_2609_33033.boxGalerkinConvectionForm`,
  `Papers.arxiv_2609_33033.boxGalerkinForcing`,
  `Papers.arxiv_2609_33033.isVariationalGalerkin_boxGalerkin`: canonical singular-value
  spectral Galerkin spaces $H_m$, continuous lifts $E_m$, test projections $Q_m$, and variational
  Galerkin forms on rectangular domains.

## Source correspondence

- `main.tex` (`arXiv:2609.33033`, Section 5.3, lines 1166–1352):
  Propositions 5.8 (`prop:box-scalar-rellich`, general rectangle rescaling), 5.9
  (`prop:box-gelfand-leray-bound`), and 5.11 (`prop:box-spectral-galerkin-spaces`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace NNReal Real Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2609_33033

/-! ### 1. General-Rectangle Rellich Compactness (Proposition 5.8) -/

section BoxGeneralRellich

private noncomputable def unitCubeZero (d : ℕ) : Fin d → ℝ := 0

private noncomputable def unitCubeOne (d : ℕ) : Fin d → ℝ := fun _ ↦ 1

private noncomputable def boxProdVolume {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, (b j - a j)

private theorem boxProdVolume_pos {d : ℕ} {a b : Fin d → ℝ} (hlt : ∀ j, a j < b j) :
    0 < boxProdVolume a b :=
  Finset.prod_pos fun j _ ↦ sub_pos.mpr (hlt j)

private noncomputable def boxAffineMap {d : ℕ} (a b : Fin d → ℝ) (y : EuclVec d) : EuclVec d :=
  WithLp.toLp 2 (fun j ↦ a j + (b j - a j) * y j)

private noncomputable def boxAffineInv {d : ℕ} (a b : Fin d → ℝ) (x : EuclVec d) : EuclVec d :=
  WithLp.toLp 2 (fun j ↦ (x j - a j) / (b j - a j))

@[simp]
private theorem boxAffineMap_apply {d : ℕ} (a b : Fin d → ℝ) (y : EuclVec d) (j : Fin d) :
    boxAffineMap a b y j = a j + (b j - a j) * y j := rfl

@[simp]
private theorem boxAffineInv_apply {d : ℕ} (a b : Fin d → ℝ) (x : EuclVec d) (j : Fin d) :
    boxAffineInv a b x j = (x j - a j) / (b j - a j) := rfl

private theorem boxAffineMap_boxAffineInv {d : ℕ} {a b : Fin d → ℝ} (hlt : ∀ j, a j < b j)
    (x : EuclVec d) :
    boxAffineMap a b (boxAffineInv a b x) = x := by
  ext j
  have hne : b j - a j ≠ 0 := (sub_pos.mpr (hlt j)).ne'
  simp [mul_div_cancel₀ _ hne]

private theorem boxAffineInv_boxAffineMap {d : ℕ} {a b : Fin d → ℝ} (hlt : ∀ j, a j < b j)
    (y : EuclVec d) :
    boxAffineInv a b (boxAffineMap a b y) = y := by
  ext j
  have hne : b j - a j ≠ 0 := (sub_pos.mpr (hlt j)).ne'
  simp [mul_div_cancel_left₀ _ hne]

private noncomputable def boxDiagScaleCLM {d : ℕ} (a b : Fin d → ℝ) :
    EuclVec d →L[ℝ] EuclVec d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin d ↦
      (b j - a j) • (EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ))

@[simp]
private theorem boxDiagScaleCLM_apply {d : ℕ} (a b : Fin d → ℝ) (y : EuclVec d) (j : Fin d) :
    boxDiagScaleCLM a b y j = (b j - a j) * y j := rfl

private theorem continuous_boxAffineMap {d : ℕ} (a b : Fin d → ℝ) :
    Continuous (boxAffineMap a b) := by
  have heq : boxAffineMap a b = fun y ↦ WithLp.toLp 2 a + boxDiagScaleCLM a b y := by
    ext y j; rfl
  rw [heq]
  exact continuous_const.add (boxDiagScaleCLM a b).continuous

private theorem continuous_boxAffineInv {d : ℕ} (a b : Fin d → ℝ) :
    Continuous (boxAffineInv a b) := by
  let L_inv : EuclVec d →L[ℝ] EuclVec d :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin d ↦
        (b j - a j)⁻¹ • (EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ))
  have heq : boxAffineInv a b = fun x ↦ L_inv (x - WithLp.toLp 2 a) := by
    ext x j
    simp [L_inv, div_eq_inv_mul]
  rw [heq]
  exact L_inv.continuous.comp (continuous_id.sub continuous_const)

private theorem hasFDerivAt_boxAffineMap {d : ℕ} (a b : Fin d → ℝ) (y : EuclVec d) :
    HasFDerivAt (boxAffineMap a b) (boxDiagScaleCLM a b) y := by
  have h1 : HasFDerivAt ((fun _ : EuclVec d ↦ WithLp.toLp 2 a) + ⇑(boxDiagScaleCLM a b))
      ((0 : EuclVec d →L[ℝ] EuclVec d) + boxDiagScaleCLM a b) y :=
    (hasFDerivAt_const (WithLp.toLp 2 a) y).add (boxDiagScaleCLM a b).hasFDerivAt
  rw [zero_add] at h1
  exact h1

private theorem boxAffineMap_mem_boxIcc_iff {d : ℕ} {a b : Fin d → ℝ} (hlt : ∀ j, a j < b j)
    (y : EuclVec d) :
    boxAffineMap a b y ∈ boxIcc a b ↔ y ∈ boxIcc (unitCubeZero d) (unitCubeOne d) := by
  simp only [mem_boxIcc_iff, boxAffineMap_apply, unitCubeZero, Pi.zero_apply, unitCubeOne]
  refine forall_congr' fun j ↦ ?_
  have hl : 0 < b j - a j := sub_pos.mpr (hlt j)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩

private theorem boxAffineMap_mem_boxInterior_iff {d : ℕ} {a b : Fin d → ℝ} (hlt : ∀ j, a j < b j)
    (y : EuclVec d) :
    boxAffineMap a b y ∈ boxInterior a b ↔ y ∈ boxInterior (unitCubeZero d) (unitCubeOne d) := by
  simp only [mem_boxInterior_iff, boxAffineMap_apply, unitCubeZero, Pi.zero_apply, unitCubeOne]
  refine forall_congr' fun j ↦ ?_
  have hl : 0 < b j - a j := sub_pos.mpr (hlt j)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩

private theorem boxAffineMap_mem_boxFaces_iff {d : ℕ} {a b : Fin d → ℝ} (hlt : ∀ j, a j < b j)
    (y : EuclVec d) :
    boxAffineMap a b y ∈ boxFaces a b ↔ y ∈ boxFaces (unitCubeZero d) (unitCubeOne d) := by
  rw [mem_boxFaces_iff_mem_boxIcc, mem_boxFaces_iff_mem_boxIcc, boxAffineMap_mem_boxIcc_iff hlt]
  refine and_congr_right fun _ ↦ exists_congr fun j ↦ ?_
  have hne : b j - a j ≠ 0 := (sub_pos.mpr (hlt j)).ne'
  simp only [boxAffineMap_apply, unitCubeZero, Pi.zero_apply, unitCubeOne]
  constructor
  · rintro (h0 | h1)
    · left
      have hmul : (b j - a j) * y.ofLp j = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hne
    · right
      have hmul : (b j - a j) * (y.ofLp j - 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
  · rintro (h0 | h1)
    · left; simp [h0]
    · right; simp [h1]

private theorem boxAffineMap_image_cube {d : ℕ} {a b : Fin d → ℝ} (hlt : ∀ j, a j < b j) :
    boxAffineMap a b '' boxIcc (unitCubeZero d) (unitCubeOne d) = boxIcc a b := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (boxAffineMap_mem_boxIcc_iff hlt y).mpr hy
  · intro hx
    refine ⟨boxAffineInv a b x, ?_, boxAffineMap_boxAffineInv hlt x⟩
    rw [← boxAffineMap_mem_boxIcc_iff hlt, boxAffineMap_boxAffineInv hlt]
    exact hx

private theorem map_boxAffineMap_volume {d : ℕ} {a b : Fin d → ℝ} (hlt : ∀ j, a j < b j) :
    Measure.map (boxAffineMap a b) (volume : Measure (EuclVec d)) =
      ENNReal.ofReal (boxProdVolume a b)⁻¹ • (volume : Measure (EuclVec d)) := by
  let eL := EuclideanSpace.equiv (Fin d) ℝ
  have h_of : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have h_to : MeasurePreserving eL.symm volume volume := PiLp.volume_preserving_toLp (Fin d)
  let φ_j : Fin d → ℝ → ℝ := fun j t ↦ a j + (b j - a j) * t
  let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun y j ↦ φ_j j (y j)
  have h_comp : boxAffineMap a b = eL.symm ∘ (φ ∘ eL) := by
    ext y j; rfl
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun j ↦
      (continuous_const.add (continuous_const.mul (continuous_apply j))).measurable
  have h_map_φ : Measure.map φ (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal (boxProdVolume a b)⁻¹ • (volume : Measure (Fin d → ℝ)) := by
    rw [volume_pi]
    have h1d : ∀ j : Fin d,
        Measure.map (φ_j j) (volume : Measure ℝ) =
          ENNReal.ofReal (b j - a j)⁻¹ • (volume : Measure ℝ) := by
      intro j
      have hdecomp : φ_j j = (fun s : ℝ ↦ a j + s) ∘ (fun t : ℝ ↦ (b j - a j) • t) := by
        ext t; simp [φ_j, smul_eq_mul]
      have hl : 0 < b j - a j := sub_pos.mpr (hlt j)
      have hadd_m : Measurable (fun s : ℝ ↦ a j + s) :=
        (continuous_const.add continuous_id).measurable
      have hmul_m : Measurable (fun t : ℝ ↦ (b j - a j) • t) :=
        (continuous_const_smul (b j - a j)).measurable
      have hmap_smul1 :
          Measure.map (fun s : ℝ ↦ a j + s)
              (ENNReal.ofReal (b j - a j)⁻¹ • (volume : Measure ℝ)) =
            ENNReal.ofReal (b j - a j)⁻¹ •
              Measure.map (fun s : ℝ ↦ a j + s) (volume : Measure ℝ) :=
        Measure.map_smul (ENNReal.ofReal (b j - a j)⁻¹) hadd_m.aemeasurable
      rw [hdecomp, ← Measure.map_map hadd_m hmul_m,
        Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) hl.ne',
        Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hl), hmap_smul1,
        (measurePreserving_add_left (volume : Measure ℝ) (a j)).map_eq]
    have hsf_smul : ∀ j : Fin d,
        SigmaFinite (ENNReal.ofReal (b j - a j)⁻¹ • (volume : Measure ℝ)) := by
      intro j
      have hl : 0 < b j - a j := sub_pos.mpr (hlt j)
      rw [ENNReal.ofReal_eq_coe_nnreal (inv_pos.mpr hl).le, ← ENNReal.smul_def]
      infer_instance
    have hsf_map : ∀ j : Fin d, SigmaFinite (Measure.map (φ_j j) (volume : Measure ℝ)) :=
      fun j ↦ by rw [h1d j]; exact hsf_smul j
    have hpi_map : Measure.map (fun (y : Fin d → ℝ) (j : Fin d) ↦ φ_j j (y j))
        (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) =
        Measure.pi fun j : Fin d ↦ Measure.map (φ_j j) (volume : Measure ℝ) :=
      Measure.pi_map_pi fun j ↦
        (continuous_const.add (continuous_const.mul continuous_id)).aemeasurable
    change Measure.map (fun (y : Fin d → ℝ) (j : Fin d) ↦ φ_j j (y j))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) = _
    rw [hpi_map]
    simp_rw [h1d]
    refine Measure.pi_eq fun s _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Measure.pi_pi _ s]
    congr 1
    rw [boxProdVolume,
      ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ inv_nonneg.mpr (sub_pos.mpr (hlt j)).le,
      Finset.prod_inv_distrib]
  have hmap_smul2 :
      Measure.map (⇑eL.symm)
          (ENNReal.ofReal (boxProdVolume a b)⁻¹ • (volume : Measure (Fin d → ℝ))) =
        ENNReal.ofReal (boxProdVolume a b)⁻¹ •
          Measure.map (⇑eL.symm) (volume : Measure (Fin d → ℝ)) :=
    Measure.map_smul (ENNReal.ofReal (boxProdVolume a b)⁻¹) h_to.measurable.aemeasurable
  rw [h_comp, ← Measure.map_map h_to.measurable (hφ_meas.comp h_of.measurable),
    ← Measure.map_map hφ_meas h_of.measurable,
    h_of.map_eq, h_map_φ, hmap_smul2, h_to.map_eq]

private noncomputable def boxVolNNReal {d : ℕ} {a b : Fin d → ℝ} (hlt : ∀ j, a j < b j) : ℝ≥0 :=
  ⟨boxProdVolume a b, (boxProdVolume_pos hlt).le⟩

private theorem boxVolNNReal_ne_zero {d : ℕ} {a b : Fin d → ℝ} (hlt : ∀ j, a j < b j) :
    boxVolNNReal hlt ≠ 0 :=
  NNReal.coe_ne_zero.mp (boxProdVolume_pos hlt).ne'

private theorem coe_boxVolNNReal_eq_ofReal {d : ℕ} {a b : Fin d → ℝ} (hlt : ∀ j, a j < b j) :
    ((boxVolNNReal hlt : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (boxProdVolume a b) :=
  (ENNReal.ofReal_eq_coe_nnreal (boxProdVolume_pos hlt).le).symm

private theorem measurePreserving_boxAffineMap {d : ℕ} {a b : Fin d → ℝ} (hlt : ∀ j, a j < b j) :
    MeasurePreserving (boxAffineMap a b)
      (((boxVolNNReal hlt : ℝ≥0) : ℝ≥0∞) • boxMeasure (unitCubeZero d) (unitCubeOne d))
      (boxMeasure a b) := by
  have hD : 0 < boxProdVolume a b := boxProdVolume_pos hlt
  rw [coe_boxVolNNReal_eq_ofReal hlt]
  have hvol : MeasurePreserving (boxAffineMap a b)
      (ENNReal.ofReal (boxProdVolume a b) • (volume : Measure (EuclVec d)))
      (volume : Measure (EuclVec d)) := by
    refine ⟨(continuous_boxAffineMap a b).measurable, ?_⟩
    have hmap_smul :
        Measure.map (boxAffineMap a b)
            (ENNReal.ofReal (boxProdVolume a b) • (volume : Measure (EuclVec d))) =
          ENNReal.ofReal (boxProdVolume a b) •
            Measure.map (boxAffineMap a b) (volume : Measure (EuclVec d)) :=
      Measure.map_smul (ENNReal.ofReal (boxProdVolume a b))
        (continuous_boxAffineMap a b).aemeasurable
    rw [hmap_smul, map_boxAffineMap_volume hlt, smul_smul,
      ← ENNReal.ofReal_mul hD.le, mul_inv_cancel₀ hD.ne', ENNReal.ofReal_one, one_smul]
  let hHomeo : EuclVec d ≃ₜ EuclVec d :=
    { toFun := boxAffineMap a b
      invFun := boxAffineInv a b
      left_inv := boxAffineInv_boxAffineMap hlt
      right_inv := boxAffineMap_boxAffineInv hlt
      continuous_toFun := continuous_boxAffineMap a b
      continuous_invFun := continuous_boxAffineInv a b }
  have hres := hvol.restrict_image_emb hHomeo.measurableEmbedding
    (boxIcc (unitCubeZero d) (unitCubeOne d))
  change MeasurePreserving (boxAffineMap a b)
    ((ENNReal.ofReal (boxProdVolume a b) • volume).restrict
      (boxIcc (unitCubeZero d) (unitCubeOne d)))
    (volume.restrict (boxAffineMap a b '' boxIcc (unitCubeZero d) (unitCubeOne d))) at hres
  rw [Measure.restrict_smul, boxAffineMap_image_cube hlt] at hres
  exact hres

private theorem measurePreserving_boxAffineInv {d : ℕ} {a b : Fin d → ℝ} (hlt : ∀ j, a j < b j) :
    MeasurePreserving (boxAffineInv a b)
      (boxMeasure a b)
      (((boxVolNNReal hlt : ℝ≥0) : ℝ≥0∞) • boxMeasure (unitCubeZero d) (unitCubeOne d)) := by
  refine ⟨(continuous_boxAffineInv a b).measurable, ?_⟩
  have hmp := measurePreserving_boxAffineMap hlt
  rw [← hmp.map_eq, Measure.map_map (continuous_boxAffineInv a b).measurable
    (continuous_boxAffineMap a b).measurable]
  have hid : boxAffineInv a b ∘ boxAffineMap a b = id := funext (boxAffineInv_boxAffineMap hlt)
  rw [hid, Measure.map_id]

private theorem inv_smul_nnreal_smul_measure {α : Type*} [MeasurableSpace α]
    (c : ℝ≥0) (hc : c ≠ 0) (μ : Measure α) :
    c⁻¹ • ((c : ℝ≥0∞) • μ) = μ := by
  ext s
  have hc_enn : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv hc, ← mul_assoc,
    ENNReal.inv_mul_cancel hc_enn ENNReal.coe_ne_top, one_mul]

private theorem ae_smul_measure_of_ae {α β : Type*} [MeasurableSpace α]
    {f g : α → β} {μ : Measure α} (c : ℝ≥0∞) (h : f =ᵐ[μ] g) :
    f =ᵐ[c • μ] g := by
  rw [Filter.EventuallyEq, ae_iff, smul_apply, ae_iff.mp h, smul_eq_mul, mul_zero]

private theorem ae_of_smul_measure {α β : Type*} [MeasurableSpace α]
    {f g : α → β} {μ : Measure α} {c : ℝ≥0∞} (hc : c ≠ 0) (h : f =ᵐ[c • μ] g) :
    f =ᵐ[μ] g := by
  have h0 : (c • μ) {x | f x ≠ g x} = 0 := ae_iff.mp h
  rw [smul_apply, smul_eq_mul, mul_eq_zero] at h0
  exact ae_iff.mpr (h0.resolve_left hc)

private noncomputable def lpOfSmulMeasure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ≥0) (hc : c ≠ 0) (μ : Measure α) :
    Lp E 2 ((c : ℝ≥0∞) • μ) →L[ℝ] Lp E 2 μ :=
  have hmem : ∀ f : Lp E 2 ((c : ℝ≥0∞) • μ), MemLp f 2 μ := fun f ↦ by
    have h1 := (Lp.memLp f).smul_measure_nnreal (c := c⁻¹)
    rwa [inv_smul_nnreal_smul_measure c hc μ] at h1
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp f
      map_add' := fun f g ↦ by
        apply Lp.ext
        have hc_enn : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc
        filter_upwards [(hmem (f + g)).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp f) ((hmem g).toLp g),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          ae_of_smul_measure hc_enn (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun r f ↦ by
        apply Lp.ext
        simp only [RingHom.id_apply]
        have hc_enn : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc
        filter_upwards [(hmem (r • f)).coeFn_toLp,
          Lp.coeFn_smul r ((hmem f).toLp f),
          (hmem f).coeFn_toLp,
          ae_of_smul_measure hc_enn (Lp.coeFn_smul r f)] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    (Real.sqrt (c : ℝ)⁻¹)
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, Lp.norm_def]
      have hc_enn : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc
      have he : eLpNorm ((hmem f).toLp f) 2 μ = eLpNorm f 2 μ :=
        eLpNorm_congr_ae (hmem f).coeFn_toLp
      rw [he, eLpNorm_smul_measure_of_ne_zero hc_enn f 2 μ, smul_eq_mul, ENNReal.toReal_mul,
        ← ENNReal.toReal_rpow, ENNReal.coe_toReal, ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat]
      have hpos : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
      have hpow : (c : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (c : ℝ) := (Real.sqrt_eq_rpow _).symm
      rw [hpow, Real.sqrt_inv, inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr hpos)]

private theorem coeFn_lpOfSmulMeasure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ≥0) (hc : c ≠ 0) (μ : Measure α) (f : Lp E 2 ((c : ℝ≥0∞) • μ)) :
    (lpOfSmulMeasure c hc μ f : α → E) =ᵐ[μ] f := by
  have h1 : MemLp f 2 μ := by
    have h := (Lp.memLp f).smul_measure_nnreal (c := c⁻¹)
    rwa [inv_smul_nnreal_smul_measure c hc μ] at h
  exact h1.coeFn_toLp

private noncomputable def lpToSmulMeasure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ≥0) (μ : Measure α) :
    Lp E 2 μ →L[ℝ] Lp E 2 ((c : ℝ≥0∞) • μ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).smul_measure_nnreal (c := c)).toLp f
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (f + g)).smul_measure_nnreal (c := c)).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).smul_measure_nnreal (c := c)).toLp f)
            (((Lp.memLp g).smul_measure_nnreal (c := c)).toLp g),
          ((Lp.memLp f).smul_measure_nnreal (c := c)).coeFn_toLp,
          ((Lp.memLp g).smul_measure_nnreal (c := c)).coeFn_toLp,
          ae_smul_measure_of_ae (c : ℝ≥0∞) (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun r f ↦ by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [((Lp.memLp (r • f)).smul_measure_nnreal (c := c)).coeFn_toLp,
          Lp.coeFn_smul r (((Lp.memLp f).smul_measure_nnreal (c := c)).toLp f),
          ((Lp.memLp f).smul_measure_nnreal (c := c)).coeFn_toLp,
          ae_smul_measure_of_ae (c : ℝ≥0∞) (Lp.coeFn_smul r f)] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    (Real.sqrt (c : ℝ))
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hc : c = 0
      · subst hc
        rw [Lp.norm_def]
        have he : eLpNorm (((Lp.memLp f).smul_measure_nnreal (c := 0)).toLp f) 2
            (((0 : ℝ≥0) : ℝ≥0∞) • μ) = 0 := by
          simp
        rw [he]
        simp
      · rw [Lp.norm_def, Lp.norm_def]
        have hc_enn : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc
        have he : eLpNorm (((Lp.memLp f).smul_measure_nnreal (c := c)).toLp f) 2
            ((c : ℝ≥0∞) • μ) = eLpNorm f 2 ((c : ℝ≥0∞) • μ) :=
          eLpNorm_congr_ae ((Lp.memLp f).smul_measure_nnreal (c := c)).coeFn_toLp
        rw [he, eLpNorm_smul_measure_of_ne_zero hc_enn f 2 μ, smul_eq_mul, ENNReal.toReal_mul,
          ← ENNReal.toReal_rpow, ENNReal.coe_toReal, ENNReal.toReal_div, ENNReal.toReal_one,
          ENNReal.toReal_ofNat]
        have hpow : (c : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (c : ℝ) := (Real.sqrt_eq_rpow _).symm
        rw [hpow]

private theorem coeFn_lpToSmulMeasure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ≥0) (μ : Measure α) (f : Lp E 2 μ) :
    (lpToSmulMeasure c μ f : α → E) =ᵐ[(c : ℝ≥0∞) • μ] f :=
  ((Lp.memLp f).smul_measure_nnreal (c := c)).coeFn_toLp

private noncomputable def boxPullbackLp {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : Fin d → ℝ} (hlt : ∀ j, a j < b j) :
    Lp E 2 (boxMeasure a b) →L[ℝ] Lp E 2 (boxMeasure (unitCubeZero d) (unitCubeOne d)) :=
  Real.sqrt (boxProdVolume a b) •
    ((lpOfSmulMeasure (boxVolNNReal hlt) (boxVolNNReal_ne_zero hlt)
      (boxMeasure (unitCubeZero d) (unitCubeOne d))).comp
      (Lp.compMeasurePreservingₗᵢ ℝ (boxAffineMap a b)
        (measurePreserving_boxAffineMap hlt)).toContinuousLinearMap)

private theorem coeFn_boxPullbackLp {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : Fin d → ℝ} (hlt : ∀ j, a j < b j)
    (f : Lp E 2 (boxMeasure a b)) :
    (boxPullbackLp hlt f : EuclVec d → E) =ᵐ[boxMeasure (unitCubeZero d) (unitCubeOne d)]
      fun y ↦ Real.sqrt (boxProdVolume a b) • f (boxAffineMap a b y) := by
  let c := boxVolNNReal hlt
  have hc := boxVolNNReal_ne_zero hlt
  have hc_enn : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc
  let g := Lp.compMeasurePreserving (boxAffineMap a b) (measurePreserving_boxAffineMap hlt) f
  have h1 := Lp.coeFn_smul (Real.sqrt (boxProdVolume a b))
    (lpOfSmulMeasure c hc (boxMeasure (unitCubeZero d) (unitCubeOne d)) g)
  have h2 := coeFn_lpOfSmulMeasure c hc (boxMeasure (unitCubeZero d) (unitCubeOne d)) g
  have h3_smul := Lp.coeFn_compMeasurePreserving f (measurePreserving_boxAffineMap hlt)
  have h3 : (g : EuclVec d → E) =ᵐ[boxMeasure (unitCubeZero d) (unitCubeOne d)]
      fun y ↦ f (boxAffineMap a b y) :=
    ae_of_smul_measure hc_enn h3_smul
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  change (Real.sqrt (boxProdVolume a b) •
    lpOfSmulMeasure c hc (boxMeasure (unitCubeZero d) (unitCubeOne d)) g) y = _
  rw [hy1, Pi.smul_apply, hy2, hy3]

private noncomputable def boxPushforwardLp {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : Fin d → ℝ} (hlt : ∀ j, a j < b j) :
    Lp E 2 (boxMeasure (unitCubeZero d) (unitCubeOne d)) →L[ℝ] Lp E 2 (boxMeasure a b) :=
  (Real.sqrt (boxProdVolume a b))⁻¹ •
    ((Lp.compMeasurePreservingₗᵢ ℝ (boxAffineInv a b)
      (measurePreserving_boxAffineInv hlt)).toContinuousLinearMap.comp
      (lpToSmulMeasure (boxVolNNReal hlt) (boxMeasure (unitCubeZero d) (unitCubeOne d))))

private theorem boxPushforwardLp_boxPullbackLp {d : ℕ} {a b : Fin d → ℝ}
    (hlt : ∀ j, a j < b j) (f : Lp ℝ 2 (boxMeasure a b)) :
    boxPushforwardLp hlt (boxPullbackLp hlt f) = f := by
  let c := boxVolNNReal hlt
  have hD : 0 < boxProdVolume a b := boxProdVolume_pos hlt
  have hsqrt_ne : Real.sqrt (boxProdVolume a b) ≠ 0 := Real.sqrt_ne_zero'.mpr hD
  apply Lp.ext
  let g := lpToSmulMeasure c (boxMeasure (unitCubeZero d) (unitCubeOne d)) (boxPullbackLp hlt f)
  have h1 := Lp.coeFn_smul (Real.sqrt (boxProdVolume a b))⁻¹
    (Lp.compMeasurePreserving (boxAffineInv a b) (measurePreserving_boxAffineInv hlt) g)
  have h2 := Lp.coeFn_compMeasurePreserving g (measurePreserving_boxAffineInv hlt)
  have h3 := (measurePreserving_boxAffineInv hlt).quasiMeasurePreserving.ae
    (coeFn_lpToSmulMeasure c (boxMeasure (unitCubeZero d) (unitCubeOne d)) (boxPullbackLp hlt f))
  have h4 := (measurePreserving_boxAffineInv hlt).quasiMeasurePreserving.ae
    (ae_smul_measure_of_ae (c : ℝ≥0∞) (coeFn_boxPullbackLp hlt f))
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  change ((Real.sqrt (boxProdVolume a b))⁻¹ •
    Lp.compMeasurePreserving (boxAffineInv a b) (measurePreserving_boxAffineInv hlt) g) x = f x
  rw [hx1, Pi.smul_apply, hx2, Function.comp_apply]
  dsimp only [g]
  rw [hx3, hx4, smul_eq_mul, smul_eq_mul,
    inv_mul_cancel_left₀ hsqrt_ne, boxAffineMap_boxAffineInv hlt]

private noncomputable def boxScalarPullbackAmbientCLM {d : ℕ} {a b : Fin d → ℝ}
    (hlt : ∀ j, a j < b j) :
    BoxL2ScalarGraph a b →L[ℝ] BoxL2ScalarGraph (unitCubeZero d) (unitCubeOne d) :=
  let fstComp : Lp ℝ 2 (boxMeasure a b) →L[ℝ]
      Lp ℝ 2 (boxMeasure (unitCubeZero d) (unitCubeOne d)) :=
    boxPullbackLp hlt
  let sndComp : BoxL2Vec a b →L[ℝ] BoxL2Vec (unitCubeZero d) (unitCubeOne d) :=
    ((boxDiagScaleCLM a b).compLpL 2 (boxMeasure (unitCubeZero d) (unitCubeOne d))).comp
      (boxPullbackLp hlt)
  let eOut :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (Lp ℝ 2 (boxMeasure (unitCubeZero d) (unitCubeOne d)))
      (BoxL2Vec (unitCubeZero d) (unitCubeOne d))).symm
  let eIn := WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 (boxMeasure a b)) (BoxL2Vec a b)
  eOut.toContinuousLinearMap.comp ((fstComp.prodMap sndComp).comp eIn.toContinuousLinearMap)

private theorem isBoxZeroTraceScalarCore_pullback {d : ℕ} {a b : Fin d → ℝ}
    (hlt : ∀ j, a j < b j) {f : EuclVec d → ℝ} {Df : EuclVec d → EuclVec d}
    (h : IsBoxZeroTraceScalarCore a b f Df) :
    IsBoxZeroTraceScalarCore (unitCubeZero d) (unitCubeOne d)
      (fun y ↦ Real.sqrt (boxProdVolume a b) * f (boxAffineMap a b y))
      (fun y ↦ Real.sqrt (boxProdVolume a b) • boxDiagScaleCLM a b (Df (boxAffineMap a b y))) := by
  obtain ⟨hf_cont, hf_diff, hf_face, hf_lp, hDf_lp⟩ := isBoxZeroTraceScalarCore_iff.mp h
  let sD := Real.sqrt (boxProdVolume a b)
  let c := boxVolNNReal hlt
  have hc := boxVolNNReal_ne_zero hlt
  have hmap_sub : MapsTo (boxAffineMap a b)
      (boxIcc (unitCubeZero d) (unitCubeOne d)) (boxIcc a b) := fun y hy ↦
    (boxAffineMap_mem_boxIcc_iff hlt y).mpr hy
  refine ⟨continuousOn_const.mul (hf_cont.comp (continuous_boxAffineMap a b).continuousOn hmap_sub),
    fun y hy ↦ ?_, fun y hy ↦ ?_, ?_, ?_⟩
  · have hAy : boxAffineMap a b y ∈ boxInterior a b :=
      (boxAffineMap_mem_boxInterior_iff hlt y).mpr hy
    have hcomp : HasFDerivAt (fun z ↦ f (boxAffineMap a b z))
        ((innerSL ℝ (Df (boxAffineMap a b y))).comp (boxDiagScaleCLM a b)) y :=
      (hf_diff (boxAffineMap a b y) hAy).comp y (hasFDerivAt_boxAffineMap a b y)
    refine (hcomp.const_mul sD).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      PiLp.smul_apply, boxDiagScaleCLM_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · have hAy : boxAffineMap a b y ∈ boxFaces a b :=
      (boxAffineMap_mem_boxFaces_iff hlt y).mpr hy
    simp [hf_face (boxAffineMap a b y) hAy]
  · have h1 : MemLp (fun y ↦ f (boxAffineMap a b y)) 2
        (((c : ℝ≥0) : ℝ≥0∞) • boxMeasure (unitCubeZero d) (unitCubeOne d)) :=
      hf_lp.comp_measurePreserving (measurePreserving_boxAffineMap hlt)
    have h2 : MemLp (fun y ↦ f (boxAffineMap a b y)) 2
        (boxMeasure (unitCubeZero d) (unitCubeOne d)) := by
      have h3 := h1.smul_measure_nnreal (c := c⁻¹)
      rwa [inv_smul_nnreal_smul_measure c hc _] at h3
    exact h2.const_mul sD
  · have h1 : MemLp (fun y ↦ Df (boxAffineMap a b y)) 2
        (((c : ℝ≥0) : ℝ≥0∞) • boxMeasure (unitCubeZero d) (unitCubeOne d)) :=
      hDf_lp.comp_measurePreserving (measurePreserving_boxAffineMap hlt)
    have h2 : MemLp (fun y ↦ Df (boxAffineMap a b y)) 2
        (boxMeasure (unitCubeZero d) (unitCubeOne d)) := by
      have h3 := h1.smul_measure_nnreal (c := c⁻¹)
      rwa [inv_smul_nnreal_smul_measure c hc _] at h3
    exact ((boxDiagScaleCLM a b).comp_memLp' h2).const_smul sD

private theorem boxScalarPullbackAmbientCLM_mem {d : ℕ} {a b : Fin d → ℝ}
    (hlt : ∀ j, a j < b j) {p : BoxL2ScalarGraph a b} (hp : p ∈ boxScalarEnergySpace a b) :
    boxScalarPullbackAmbientCLM hlt p ∈ boxScalarEnergySpace (unitCubeZero d) (unitCubeOne d) := by
  let Φ := boxScalarPullbackAmbientCLM hlt
  have hc_enn : ((boxVolNNReal hlt : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (boxVolNNReal_ne_zero hlt)
  have hspan : Submodule.map
      (Φ : BoxL2ScalarGraph a b →ₗ[ℝ] BoxL2ScalarGraph (unitCubeZero d) (unitCubeOne d))
      (Submodule.span ℝ (boxScalarGraphCoreSet a b)) ≤
      boxScalarEnergySpace (unitCubeZero d) (unitCubeOne d) := by
    rw [Submodule.map_span_le]
    rintro _ ⟨f, Df, h, rfl⟩
    have hpb := isBoxZeroTraceScalarCore_pullback hlt h
    have heq : Φ (WithLp.toLp 2 (h.memLp_val.toLp f, h.memLp_grad.toLp Df)) =
        WithLp.toLp 2 (hpb.memLp_val.toLp _, hpb.memLp_grad.toLp _) := by
      let eOut := WithLp.prodContinuousLinearEquiv 2 ℝ
        (Lp ℝ 2 (boxMeasure (unitCubeZero d) (unitCubeOne d)))
        (BoxL2Vec (unitCubeZero d) (unitCubeOne d))
      apply eOut.injective
      ext1
      · change boxPullbackLp hlt (h.memLp_val.toLp f) = hpb.memLp_val.toLp _
        apply Lp.ext
        have hcomp_val :
            (fun y ↦ (h.memLp_val.toLp f) (boxAffineMap a b y)) =ᵐ[
              boxMeasure (unitCubeZero d) (unitCubeOne d)]
              fun y ↦ f (boxAffineMap a b y) :=
          ae_of_smul_measure hc_enn
            ((measurePreserving_boxAffineMap hlt).quasiMeasurePreserving.ae
              h.memLp_val.coeFn_toLp)
        filter_upwards [coeFn_boxPullbackLp hlt (h.memLp_val.toLp f),
          hcomp_val, hpb.memLp_val.coeFn_toLp] with y hy1 hy2 hy3
        rw [hy1, hy2, hy3, smul_eq_mul]
      · change (boxDiagScaleCLM a b).compLpL 2 (boxMeasure (unitCubeZero d) (unitCubeOne d))
            (boxPullbackLp hlt (h.memLp_grad.toLp Df)) =
          hpb.memLp_grad.toLp _
        apply Lp.ext
        have hcomp_grad :
            (fun y ↦ (h.memLp_grad.toLp Df) (boxAffineMap a b y)) =ᵐ[
              boxMeasure (unitCubeZero d) (unitCubeOne d)]
              fun y ↦ Df (boxAffineMap a b y) :=
          ae_of_smul_measure hc_enn
            ((measurePreserving_boxAffineMap hlt).quasiMeasurePreserving.ae
              h.memLp_grad.coeFn_toLp)
        filter_upwards [(boxDiagScaleCLM a b).coeFn_compLpL
            (boxPullbackLp hlt (h.memLp_grad.toLp Df)),
          coeFn_boxPullbackLp hlt (h.memLp_grad.toLp Df),
          hcomp_grad, hpb.memLp_grad.coeFn_toLp] with y hy1 hy2 hy3 hy4
        rw [hy1, hy2, hy3, hy4, map_smul]
    change Φ (WithLp.toLp 2 (h.memLp_val.toLp f, h.memLp_grad.toLp Df)) ∈
      boxScalarEnergySpace (unitCubeZero d) (unitCubeOne d)
    rw [heq]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, _, hpb, rfl⟩)
  have hle : Submodule.span ℝ (boxScalarGraphCoreSet a b) ≤
      (boxScalarEnergySpace (unitCubeZero d) (unitCubeOne d)).comap
        (Φ : BoxL2ScalarGraph a b →ₗ[ℝ] BoxL2ScalarGraph (unitCubeZero d) (unitCubeOne d)) :=
    Submodule.map_le_iff_le_comap.mp hspan
  have hclosed : IsClosed
      (((boxScalarEnergySpace (unitCubeZero d) (unitCubeOne d)).comap
        (Φ : BoxL2ScalarGraph a b →ₗ[ℝ] BoxL2ScalarGraph (unitCubeZero d) (unitCubeOne d)) :
        Submodule ℝ (BoxL2ScalarGraph a b)) : Set (BoxL2ScalarGraph a b)) :=
    (Submodule.isClosed_topologicalClosure _).preimage Φ.continuous
  exact Submodule.topologicalClosure_minimal _ hle hclosed hp

/-- Proposition 5.8 (`prop:box-scalar-rellich`, general rectangular domain): for every $d \ge 1$
and every axis-aligned box $Q = \prod_{i=1}^d [a_i, b_i] \subset \mathbb{R}^d$, the scalar
energy-to-$L^2$ projection $S_Q : W_Q \to L^2(Q; \mathbb{R})$ is a compact linear operator. -/
theorem isCompactOperator_boxScalarProj {d : ℕ} [NeZero d] (a b : Fin d → ℝ) :
    IsCompactOperator (boxScalarProj a b) := by
  by_cases hlt : ∀ j, a j < b j
  · let Φ_W : boxScalarEnergySpace a b →L[ℝ]
        boxScalarEnergySpace (unitCubeZero d) (unitCubeOne d) :=
      ((boxScalarPullbackAmbientCLM hlt).comp (boxScalarEnergySpace a b).subtypeL).codRestrict
        (boxScalarEnergySpace (unitCubeZero d) (unitCubeOne d))
        fun w ↦ boxScalarPullbackAmbientCLM_mem hlt w.2
    have hfac : boxScalarProj a b =
        (boxPushforwardLp hlt).comp
          ((boxScalarProj (unitCubeZero d) (unitCubeOne d)).comp Φ_W) := by
      ext1 w
      change boxScalarProj a b w =
        boxPushforwardLp hlt (boxPullbackLp hlt (boxScalarProj a b w))
      exact (boxPushforwardLp_boxPullbackLp hlt (boxScalarProj a b w)).symm
    have hcube : IsCompactOperator (boxScalarProj (unitCubeZero d) (unitCubeOne d)) :=
      isCompactOperator_boxScalarProj_cube d
    rw [hfac]
    exact (hcube.comp_clm Φ_W).clm_comp (boxPushforwardLp hlt)
  · exact isCompactOperator_boxScalarProj_of_not_forall_lt hlt

/-- Proposition 5.8 (`prop:box-scalar-rellich`, full zero-trace vector space): for every $d \ge 1$
and every axis-aligned box $Q = \prod_{i=1}^d [a_i, b_i]$, the projection
$\widetilde{J}_Q : \widetilde{V}_Q \to L^2(Q; \mathbb{R}^d)$ is a compact linear operator. -/
theorem isCompactOperator_boxFullVelocityProj {d : ℕ} [NeZero d] (a b : Fin d → ℝ) :
    IsCompactOperator (boxFullVelocityProj a b) :=
  (isCompactOperator_full_and_solenoidal_of_scalar a b (isCompactOperator_boxScalarProj a b)).1

/-- Proposition 5.8 (`prop:box-scalar-rellich`, solenoidal energy space): for every $d \ge 1$ and
every axis-aligned box $Q = \prod_{i=1}^d [a_i, b_i]$, the solenoidal embedding
$J_Q : V_Q \to H_Q$ is a compact linear operator. -/
theorem isCompactOperator_boxVelocityProj {d : ℕ} [NeZero d] (a b : Fin d → ℝ) :
    IsCompactOperator (boxVelocityProj a b) :=
  (isCompactOperator_full_and_solenoidal_of_scalar a b (isCompactOperator_boxScalarProj a b)).2

end BoxGeneralRellich

/-! ### 2. Compact Gelfand Triple and Galerkin Energy Bound (Proposition 5.9) -/

section BoxGelfandAndLerayBound

/-- Space--time Bochner $L^2(\nu; V_Q)$ graph norm identity (`eq:box-time-graph-norm`):
$\|v\|_{L^2(\nu; V_Q)}^2 = \|J_Q v\|_{L^2(\nu; H_Q)}^2 + \|G_Q v\|_{L^2(\nu; \mathcal{G}_Q)}^2$. -/
theorem norm_compLp_boxEnergySpace_sq {d : ℕ} {α : Type*} [MeasurableSpace α]
    (a b : Fin d → ℝ) (ν : Measure α) (v : Lp (boxEnergySpace a b) 2 ν) :
    ‖v‖ ^ 2 = ‖(boxVelocityProj a b).compLp v‖ ^ 2 + ‖(boxGradProj a b).compLp v‖ ^ 2 := by
  have h1 : ‖v‖ ^ 2 = ∫ t, ⟪v t, v t⟫_ℝ ∂ν := by
    rw [← real_inner_self_eq_norm_sq]
    exact L2.inner_def v v
  have h2 : ‖(boxVelocityProj a b).compLp v‖ ^ 2 =
      ∫ t, ⟪((boxVelocityProj a b).compLp v) t, ((boxVelocityProj a b).compLp v) t⟫_ℝ ∂ν := by
    rw [← real_inner_self_eq_norm_sq]
    exact L2.inner_def ((boxVelocityProj a b).compLp v) ((boxVelocityProj a b).compLp v)
  have h3 : ‖(boxGradProj a b).compLp v‖ ^ 2 =
      ∫ t, ⟪((boxGradProj a b).compLp v) t, ((boxGradProj a b).compLp v) t⟫_ℝ ∂ν := by
    rw [← real_inner_self_eq_norm_sq]
    exact L2.inner_def ((boxGradProj a b).compLp v) ((boxGradProj a b).compLp v)
  rw [h1, h2, h3, ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [(boxVelocityProj a b).coeFn_compLp v,
    (boxGradProj a b).coeFn_compLp v] with t hJ hG
  rw [hJ, hG, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact norm_boxEnergySpace_sq a b (v t)

/-- Bochner $L^2([t_{\min}, t_{\max}]; V_Q)$ membership of a lifted continuous trajectory
$t \mapsto E(u(t))$. -/
theorem memLp_boxGalerkinLift {d : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (a b : Fin d → ℝ) (E : W →L[ℝ] boxEnergySpace a b)
    {tmin tmax : ℝ} (u : ℝ → W) (hu_cont : ContinuousOn u (Set.Icc tmin tmax)) :
    MemLp (fun t ↦ E (u t)) 2 (volume.restrict (Set.Icc tmin tmax)) :=
  memLp_Icc_of_continuousOn (E.continuous.comp_continuousOn hu_cont) 2

/-- Lifted Galerkin energy bound (`eq:box-galerkin-lift-bound`): if $E : W \to V_Q$ is a continuous
linear lift such that $J_Q \circ E$ is an isometry, $\sup_{t \in I} \|u(t)\|_W \le R$, and
$\int_I \langle G_Q E u(t), G_Q E u(t) \rangle_{\mathcal{G}_Q}\,dt \le \Delta^2$, then
$\|E u\|_{L^2(I; V_Q)} \le \sqrt{|I| R^2 + \Delta^2}$. -/
theorem norm_toLp_boxGalerkinLift_le {d : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (a b : Fin d → ℝ) (E : W →L[ℝ] boxEnergySpace a b)
    (hE_iso : ∀ x : W, ‖boxVelocityProj a b (E x)‖ = ‖x‖)
    {tmin tmax : ℝ} (ht : tmin ≤ tmax)
    (u : ℝ → W) (hu_cont : ContinuousOn u (Set.Icc tmin tmax))
    {R Δ : ℝ}
    (hu_bound : ∀ t ∈ Set.Icc tmin tmax, ‖u t‖ ≤ R)
    (hu_grad :
      (∫ t in Set.Icc tmin tmax,
        ⟪boxGradProj a b (E (u t)), boxGradProj a b (E (u t))⟫_ℝ) ≤ Δ ^ 2) :
    ‖(memLp_boxGalerkinLift a b E u hu_cont).toLp (fun t ↦ E (u t))‖ ≤
      Real.sqrt ((tmax - tmin) * R ^ 2 + Δ ^ 2) := by
  let μ := volume.restrict (Set.Icc tmin tmax)
  let hmem := memLp_boxGalerkinLift a b E u hu_cont
  let v := hmem.toLp (fun t ↦ E (u t))
  have hvel_le : ‖(boxVelocityProj a b).compLp v‖ ^ 2 ≤ (tmax - tmin) * R ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae :
        (fun t ↦ ⟪((boxVelocityProj a b).compLp v) t, ((boxVelocityProj a b).compLp v) t⟫_ℝ) =ᵐ[μ]
          fun t ↦ ‖u t‖ ^ 2 := by
      filter_upwards [(boxVelocityProj a b).coeFn_compLp v, hmem.coeFn_toLp] with t hJ hv
      rw [hJ, hv, real_inner_self_eq_norm_sq, hE_iso]
    rw [integral_congr_ae hae]
    have hint_u : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Set.Icc tmin tmax) := by
      have hcont_sq : ContinuousOn (fun t ↦ ‖u t‖ ^ 2) (Set.Icc tmin tmax) :=
        (hu_cont.norm).pow 2
      exact hcont_sq.integrableOn_compact isCompact_Icc
    have hint_R : IntegrableOn (fun _ : ℝ ↦ R ^ 2) (Set.Icc tmin tmax) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    calc
      (∫ t in Set.Icc tmin tmax, ‖u t‖ ^ 2) ≤ ∫ _ in Set.Icc tmin tmax, R ^ 2 := by
        refine setIntegral_mono_on hint_u hint_R measurableSet_Icc fun t ht_mem ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg (u t)) (hu_bound t ht_mem) 2
      _ = (tmax - tmin) * R ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le ht]
  have hgrad_le : ‖(boxGradProj a b).compLp v‖ ^ 2 ≤ Δ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun t ↦ ⟪((boxGradProj a b).compLp v) t, ((boxGradProj a b).compLp v) t⟫_ℝ) =ᵐ[μ]
        fun t ↦ ⟪boxGradProj a b (E (u t)), boxGradProj a b (E (u t))⟫_ℝ := by
      filter_upwards [(boxGradProj a b).coeFn_compLp v, hmem.coeFn_toLp] with t hG hv
      rw [hG, hv]
    rw [integral_congr_ae hae]
    exact hu_grad
  have hsq : ‖v‖ ^ 2 ≤ (tmax - tmin) * R ^ 2 + Δ ^ 2 := by
    rw [norm_compLp_boxEnergySpace_sq a b μ v]
    linarith
  calc
    ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
    _ ≤ Real.sqrt ((tmax - tmin) * R ^ 2 + Δ ^ 2) := Real.sqrt_le_sqrt hsq

/-- Proposition 5.9 (`prop:box-gelfand-leray-bound`): packaged compact Gelfand triple
$V_Q \xhookrightarrow{J_Q} H_Q \xhookrightarrow{\iota_Q} V_Q'$, pointwise and space--time graph
identities, and lifted Galerkin energy estimate on an axis-aligned box $Q$. -/
theorem boxGelfandTriple_and_leray_bound {d : ℕ} [NeZero d] (a b : Fin d → ℝ) :
    Function.Injective (boxVelocityProj a b) ∧
    DenseRange (boxVelocityProj a b) ∧
    IsCompactOperator (boxVelocityProj a b) ∧
    Function.Injective (boxPivotMap a b) ∧
    (∀ (h : boxVelocitySpace a b) (v : boxEnergySpace a b),
      boxPivotMap a b h v = ⟪h, boxVelocityProj a b v⟫_ℝ) ∧
    (∀ v : boxEnergySpace a b,
      ‖v‖ ^ 2 = ‖boxVelocityProj a b v‖ ^ 2 + ‖boxGradProj a b v‖ ^ 2) ∧
    (∀ {tmin tmax : ℝ} (v : Lp (boxEnergySpace a b) 2 (volume.restrict (Set.Icc tmin tmax))),
      ‖v‖ ^ 2 =
        ‖(boxVelocityProj a b).compLp v‖ ^ 2 + ‖(boxGradProj a b).compLp v‖ ^ 2) :=
  ⟨injective_boxVelocityProj a b,
   denseRange_boxVelocityProj a b,
   isCompactOperator_boxVelocityProj a b,
   injective_boxPivotMap a b,
   boxPivotMap_apply a b,
   norm_boxEnergySpace_sq a b,
   fun v ↦ norm_compLp_boxEnergySpace_sq a b _ v⟩

end BoxGelfandAndLerayBound

/-! ### 3. Spectral Galerkin Spaces on a Rectangular Domain (Proposition 5.11) -/

section BoxSpectralGalerkinSpaces

/-- Separability of the ambient vector field space $L^2(Q; \mathbb{R}^d)$. -/
instance instSeparableSpaceBoxL2Vec {d : ℕ} (a b : Fin d → ℝ) :
    TopologicalSpace.SeparableSpace (BoxL2Vec a b) := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.coe_ne_top⟩
  infer_instance

/-- Separability of the ambient matrix field space $L^2(Q; \mathbb{R}^{d \times d})$. -/
instance instSeparableSpaceBoxL2Mat {d : ℕ} (a b : Fin d → ℝ) :
    TopologicalSpace.SeparableSpace (BoxL2Mat a b) := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.coe_ne_top⟩
  infer_instance

/-- Separability of the ambient graph product space
$L^2(Q; \mathbb{R}^d) \times L^2(Q; \mathbb{R}^{d \times d})$. -/
instance instSeparableSpaceBoxL2Graph {d : ℕ} (a b : Fin d → ℝ) :
    TopologicalSpace.SeparableSpace (BoxL2Graph a b) := inferInstance

/-- Separability of the closed solenoidal velocity space $H_Q$. -/
instance instSeparableSpaceBoxVelocitySpace {d : ℕ} (a b : Fin d → ℝ) :
    TopologicalSpace.SeparableSpace (boxVelocitySpace a b) := inferInstance

/-- Separability of the closed solenoidal energy space $V_Q$. -/
instance instSeparableSpaceBoxEnergySpace {d : ℕ} (a b : Fin d → ℝ) :
    TopologicalSpace.SeparableSpace (boxEnergySpace a b) := inferInstance

/-- Existence of paired singular-value Hilbert bases for $J_Q : V_Q \to H_Q$. -/
theorem exists_boxSpectralData {d : ℕ} [NeZero d] (a b : Fin d → ℝ) :
    ∃ data :
      Σ' (K : Type) (_ : Countable K) (_ : HilbertBasis K ℝ (boxEnergySpace a b))
        (_ : HilbertBasis K ℝ (boxVelocitySpace a b)) (_ : K → ℝ), ℕ → Finset K,
      (∀ i : data.1, 0 < data.2.2.2.2.1 i ∧ data.2.2.2.2.1 i ≤ 1) ∧
      Monotone data.2.2.2.2.2 ∧
      (⋃ m, (data.2.2.2.2.2 m : Set data.1)) = Set.univ ∧
      (∀ i : data.1,
        boxVelocityProj a b (data.2.2.1 i) = data.2.2.2.2.1 i • data.2.2.2.1 i) ∧
      (∀ (v : boxEnergySpace a b) (i : data.1),
        ⟪boxVelocityProj a b v, data.2.2.2.1 i⟫_ℝ =
          data.2.2.2.2.1 i * ⟪v, data.2.2.1 i⟫_ℝ) ∧
      (∀ v : boxEnergySpace a b,
        Tendsto (fun m ↦ hilbertBasisProj data.2.2.1 data.2.2.2.2.2 m v) atTop (𝓝 v)) ∧
      (∀ h : boxVelocitySpace a b,
        Tendsto (fun m ↦ hilbertBasisProj data.2.2.2.1 data.2.2.2.2.2 m h) atTop (𝓝 h)) ∧
      Tendsto
        (fun m ↦
          ‖boxVelocityProj a b -
            (hilbertBasisProj data.2.2.2.1 data.2.2.2.2.2 m).comp (boxVelocityProj a b)‖)
        atTop (𝓝 0) := by
  obtain ⟨K, hK, e, f, σ, K_seq, hprop⟩ :=
    exists_singularValue_hilbertBases (boxVelocityProj a b)
      (isCompactOperator_boxVelocityProj a b)
      (injective_boxVelocityProj a b)
      (norm_boxVelocityProj_le a b)
      (denseRange_boxVelocityProj a b)
  exact ⟨⟨K, hK, e, f, σ, K_seq⟩, hprop⟩

/-- Canonical countable spectral index set $K$ for the compact embedding $J_Q : V_Q \to H_Q$. -/
noncomputable def boxSpectralIndex {d : ℕ} [NeZero d] (a b : Fin d → ℝ) : Type :=
  (Classical.choose (exists_boxSpectralData a b)).1

/-- Countability of the spectral index set $K$ for $J_Q : V_Q \to H_Q$. -/
noncomputable instance instCountableBoxSpectralIndex {d : ℕ} [NeZero d] (a b : Fin d → ℝ) :
    Countable (boxSpectralIndex a b) :=
  (Classical.choose (exists_boxSpectralData a b)).2.1

/-- Canonical orthonormal Hilbert basis $(e_i)_{i \in K}$ of the energy space $V_Q$. -/
noncomputable def boxEnergyBasis {d : ℕ} [NeZero d] (a b : Fin d → ℝ) :
    HilbertBasis (boxSpectralIndex a b) ℝ (boxEnergySpace a b) :=
  (Classical.choose (exists_boxSpectralData a b)).2.2.1

/-- Canonical orthonormal Hilbert basis $(f_i)_{i \in K}$ of the velocity space $H_Q$. -/
noncomputable def boxVelocityBasis {d : ℕ} [NeZero d] (a b : Fin d → ℝ) :
    HilbertBasis (boxSpectralIndex a b) ℝ (boxVelocitySpace a b) :=
  (Classical.choose (exists_boxSpectralData a b)).2.2.2.1

/-- Singular values $(\sigma_i)_{i \in K} \subset (0, 1]$ of $J_Q : V_Q \to H_Q$. -/
noncomputable def boxSingularVal {d : ℕ} [NeZero d] (a b : Fin d → ℝ) :
    boxSpectralIndex a b → ℝ :=
  (Classical.choose (exists_boxSpectralData a b)).2.2.2.2.1

/-- Nested exhausting finite index sets $(K_m)_{m \ge 0}$ of `boxSpectralIndex a b`. -/
noncomputable def boxSpectralFinset {d : ℕ} [NeZero d] (a b : Fin d → ℝ) :
    ℕ → Finset (boxSpectralIndex a b) :=
  (Classical.choose (exists_boxSpectralData a b)).2.2.2.2.2

/-- Positivity of the singular values $\sigma_i > 0$. -/
theorem boxSingularVal_pos {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (i : boxSpectralIndex a b) :
    0 < boxSingularVal a b i :=
  ((Classical.choose_spec (exists_boxSpectralData a b)).1 i).1

/-- Upper bound $\sigma_i \le 1$ on the singular values of $J_Q$. -/
theorem boxSingularVal_le_one {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (i : boxSpectralIndex a b) :
    boxSingularVal a b i ≤ 1 :=
  ((Classical.choose_spec (exists_boxSpectralData a b)).1 i).2

/-- Monotonicity of the finite spectral index sets $K_0 \subseteq K_1 \subseteq \cdots$. -/
theorem boxSpectralFinset_mono {d : ℕ} [NeZero d] (a b : Fin d → ℝ) :
    Monotone (boxSpectralFinset a b) :=
  (Classical.choose_spec (exists_boxSpectralData a b)).2.1

/-- Exhaustion $\bigcup_{m \ge 0} K_m = K$ of the spectral index set. -/
theorem iUnion_boxSpectralFinset {d : ℕ} [NeZero d] (a b : Fin d → ℝ) :
    (⋃ m, (boxSpectralFinset a b m : Set (boxSpectralIndex a b))) = Set.univ :=
  (Classical.choose_spec (exists_boxSpectralData a b)).2.2.1

/-- Singular-value relation $J_Q e_i = \sigma_i f_i$. -/
theorem boxVelocityProj_boxEnergyBasis {d : ℕ} [NeZero d] (a b : Fin d → ℝ)
    (i : boxSpectralIndex a b) :
    boxVelocityProj a b (boxEnergyBasis a b i) = boxSingularVal a b i • boxVelocityBasis a b i :=
  (Classical.choose_spec (exists_boxSpectralData a b)).2.2.2.1 i

/-- Adjoint singular-value pairing $\langle J_Q v, f_i \rangle_{H_Q} =
\sigma_i \langle v, e_i \rangle_{V_Q}$. -/
theorem inner_boxVelocityProj_boxVelocityBasis {d : ℕ} [NeZero d] (a b : Fin d → ℝ)
    (v : boxEnergySpace a b) (i : boxSpectralIndex a b) :
    ⟪boxVelocityProj a b v, boxVelocityBasis a b i⟫_ℝ =
      boxSingularVal a b i * ⟪v, boxEnergyBasis a b i⟫_ℝ :=
  (Classical.choose_spec (exists_boxSpectralData a b)).2.2.2.2.1 v i

/-- Strong convergence of the energy Galerkin projectors $P_m^V v \to v$ in $V_Q$. -/
theorem tendsto_hilbertBasisProj_boxEnergyBasis {d : ℕ} [NeZero d] (a b : Fin d → ℝ)
    (v : boxEnergySpace a b) :
    Tendsto (fun m ↦ hilbertBasisProj (boxEnergyBasis a b) (boxSpectralFinset a b) m v)
      atTop (𝓝 v) :=
  (Classical.choose_spec (exists_boxSpectralData a b)).2.2.2.2.2.1 v

/-- Strong convergence of the velocity Galerkin projectors $P_m^H h \to h$ in $H_Q$. -/
theorem tendsto_hilbertBasisProj_boxVelocityBasis {d : ℕ} [NeZero d] (a b : Fin d → ℝ)
    (h : boxVelocitySpace a b) :
    Tendsto (fun m ↦ hilbertBasisProj (boxVelocityBasis a b) (boxSpectralFinset a b) m h)
      atTop (𝓝 h) :=
  (Classical.choose_spec (exists_boxSpectralData a b)).2.2.2.2.2.2.1 h

/-- Operator-norm spectral tail convergence $\|J_Q - P_m^H J_Q\|_{V_Q \to H_Q} \to 0$. -/
theorem tendsto_opNorm_sub_boxVelocityProj {d : ℕ} [NeZero d] (a b : Fin d → ℝ) :
    Tendsto
      (fun m ↦
        ‖boxVelocityProj a b -
          (hilbertBasisProj (boxVelocityBasis a b) (boxSpectralFinset a b) m).comp
            (boxVelocityProj a b)‖)
      atTop (𝓝 0) :=
  (Classical.choose_spec (exists_boxSpectralData a b)).2.2.2.2.2.2.2

/-- Scaled energy mode $g_i := \sigma_i^{-1} e_i \in V_Q$. -/
noncomputable def boxScaledEnergyMode {d : ℕ} [NeZero d] (a b : Fin d → ℝ)
    (i : boxSpectralIndex a b) : boxEnergySpace a b :=
  (boxSingularVal a b i)⁻¹ • boxEnergyBasis a b i

/-- Definitional unfolding of `boxScaledEnergyMode`. -/
theorem boxScaledEnergyMode_def {d : ℕ} [NeZero d] (a b : Fin d → ℝ)
    (i : boxSpectralIndex a b) :
    boxScaledEnergyMode a b i = (boxSingularVal a b i)⁻¹ • boxEnergyBasis a b i := rfl

/-- Applying $J_Q$ to $g_i = \sigma_i^{-1} e_i$ recovers $f_i$. -/
@[simp, grind =]
theorem boxVelocityProj_boxScaledEnergyMode {d : ℕ} [NeZero d] (a b : Fin d → ℝ)
    (i : boxSpectralIndex a b) :
    boxVelocityProj a b (boxScaledEnergyMode a b i) = boxVelocityBasis a b i := by
  rw [boxScaledEnergyMode_def, map_smul, boxVelocityProj_boxEnergyBasis, smul_smul,
    inv_mul_cancel₀ (boxSingularVal_pos a b i).ne', one_smul]

/-- Spectral Galerkin subspace $H_m := \mathrm{span}\{f_i : i \in K_m\} \subset H_Q$. -/
noncomputable def boxGalerkinSpace {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ) :
    Submodule ℝ (boxVelocitySpace a b) :=
  hilbertBasisSubspace (boxVelocityBasis a b) (boxSpectralFinset a b) m

/-- Definitional unfolding of `boxGalerkinSpace`. -/
theorem boxGalerkinSpace_def {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ) :
    boxGalerkinSpace a b m =
      hilbertBasisSubspace (boxVelocityBasis a b) (boxSpectralFinset a b) m := rfl

/-- Each spectral Galerkin subspace $H_m$ is finite-dimensional. -/
instance instFiniteDimensionalBoxGalerkinSpace {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ) :
    FiniteDimensional ℝ (boxGalerkinSpace a b m) :=
  instFiniteDimensionalHilbertBasisSubspace (boxVelocityBasis a b) (boxSpectralFinset a b) m

/-- The spectral Galerkin subspaces $H_0 \subseteq H_1 \subseteq \cdots$ are nested. -/
theorem boxGalerkinSpace_mono {d : ℕ} [NeZero d] (a b : Fin d → ℝ) :
    Monotone (boxGalerkinSpace a b) :=
  hilbertBasisSubspace_mono (boxVelocityBasis a b) (boxSpectralFinset_mono a b)

/-- The union $\bigcup_{m \ge 0} H_m$ is dense in $H_Q$. -/
theorem dense_iUnion_boxGalerkinSpace {d : ℕ} [NeZero d] (a b : Fin d → ℝ) :
    Dense (⋃ m, (boxGalerkinSpace a b m : Set (boxVelocitySpace a b))) := by
  rw [Metric.dense_iff]
  intro h r hr
  obtain ⟨m, hm⟩ :=
    (Metric.tendsto_nhds.mp (tendsto_hilbertBasisProj_boxVelocityBasis a b h) r hr).exists
  refine ⟨hilbertBasisProj (boxVelocityBasis a b) (boxSpectralFinset a b) m h, hm, ?_⟩
  rw [Set.mem_iUnion]
  exact ⟨m, hilbertBasisProj_mem (boxVelocityBasis a b) (boxSpectralFinset a b) m h⟩

/-- Continuous linear Galerkin lift $E_m : H_m \to V_Q$ defined by
$E_m x = \sum_{i \in K_m} \langle x, f_i \rangle_{H_Q} g_i$. -/
noncomputable def boxGalerkinLift {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ) :
    boxGalerkinSpace a b m →L[ℝ] boxEnergySpace a b :=
  ∑ i ∈ boxSpectralFinset a b m,
    (ContinuousLinearMap.toSpanSingleton ℝ (boxScaledEnergyMode a b i)).comp
      ((innerSL ℝ (boxVelocityBasis a b i)).comp (boxGalerkinSpace a b m).subtypeL)

/-- Coordinate expansion of `boxGalerkinLift`:
$E_m x = \sum_{i \in K_m} \langle x, f_i \rangle_{H_Q} g_i$. -/
theorem boxGalerkinLift_apply {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ)
    (x : boxGalerkinSpace a b m) :
    boxGalerkinLift a b m x =
      ∑ i ∈ boxSpectralFinset a b m,
        ⟪(x : boxVelocitySpace a b), boxVelocityBasis a b i⟫_ℝ • boxScaledEnergyMode a b i := by
  dsimp only [boxGalerkinLift]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
  rw [real_inner_comm]

/-- Left-inverse property $J_Q (E_m x) = x$ in $H_Q$. -/
@[simp, grind =]
theorem boxVelocityProj_boxGalerkinLift {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ)
    (x : boxGalerkinSpace a b m) :
    boxVelocityProj a b (boxGalerkinLift a b m x) = (x : boxVelocitySpace a b) := by
  rw [boxGalerkinLift_apply, map_sum]
  simp_rw [map_smul, boxVelocityProj_boxScaledEnergyMode]
  rw [← hilbertBasisProj_apply_eq_sum' (boxVelocityBasis a b) (boxSpectralFinset a b) m
    (x : boxVelocitySpace a b), hilbertBasisProj_def]
  exact (hilbertBasisSubspace (boxVelocityBasis a b)
    (boxSpectralFinset a b) m).starProjection_eq_self_iff.mpr x.2

/-- Isometry property $\|J_Q (E_m x)\|_{H_Q} = \|x\|_{H_m}$ for $x \in H_m$. -/
theorem norm_boxVelocityProj_boxGalerkinLift {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ)
    (x : boxGalerkinSpace a b m) :
    ‖boxVelocityProj a b (boxGalerkinLift a b m x)‖ = ‖x‖ := by
  rw [boxVelocityProj_boxGalerkinLift]
  rfl

/-- Galerkin test projection $Q_m : V_Q \to H_m$ sending $v \in V_Q$ to the orthogonal
projection of $J_Q v$ onto $H_m$. -/
noncomputable def boxGalerkinTestProj {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ) :
    boxEnergySpace a b →L[ℝ] boxGalerkinSpace a b m :=
  (hilbertBasisProjOnto (boxVelocityBasis a b) (boxSpectralFinset a b) m).comp
    (boxVelocityProj a b)

/-- Coercing $Q_m v$ to $H_Q$ equals $P_m^H (J_Q v)$. -/
@[simp, grind =]
theorem coe_boxGalerkinTestProj_apply {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ)
    (v : boxEnergySpace a b) :
    (boxGalerkinTestProj a b m v : boxVelocitySpace a b) =
      hilbertBasisProj (boxVelocityBasis a b) (boxSpectralFinset a b) m
        (boxVelocityProj a b v) :=
  coe_hilbertBasisProjOnto_apply (boxVelocityBasis a b) (boxSpectralFinset a b) m
    (boxVelocityProj a b v)

/-- Energy test-projection identity (`eq:energy-test-projection`):
$E_m \circ Q_m = P_m^V$. -/
theorem boxGalerkinLift_comp_boxGalerkinTestProj {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ) :
    (boxGalerkinLift a b m).comp (boxGalerkinTestProj a b m) =
      hilbertBasisProj (boxEnergyBasis a b) (boxSpectralFinset a b) m := by
  ext1 v
  rw [ContinuousLinearMap.comp_apply, boxGalerkinLift_apply, coe_boxGalerkinTestProj_apply,
    hilbertBasisProj_apply_eq_sum' (boxEnergyBasis a b) (boxSpectralFinset a b) m v]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h_inner :
      ⟪hilbertBasisProj (boxVelocityBasis a b) (boxSpectralFinset a b) m (boxVelocityProj a b v),
          boxVelocityBasis a b i⟫_ℝ =
        boxSingularVal a b i * ⟪v, boxEnergyBasis a b i⟫_ℝ := by
    rw [inner_hilbertBasisProj_left_eq_right,
      hilbertBasisProj_basis_of_mem (boxVelocityBasis a b) (boxSpectralFinset a b) hi,
      inner_boxVelocityProj_boxVelocityBasis]
  rw [h_inner, boxScaledEnergyMode_def, smul_smul]
  have hscalar :
      (boxSingularVal a b i * ⟪v, boxEnergyBasis a b i⟫_ℝ) * (boxSingularVal a b i)⁻¹ =
        ⟪v, boxEnergyBasis a b i⟫_ℝ := by
    field_simp [(boxSingularVal_pos a b i).ne']
  rw [hscalar]

/-- Pointwise evaluation of $E_m (Q_m v) = P_m^V v$. -/
@[simp, grind =]
theorem boxGalerkinLift_boxGalerkinTestProj_apply {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ)
    (v : boxEnergySpace a b) :
    boxGalerkinLift a b m (boxGalerkinTestProj a b m v) =
      hilbertBasisProj (boxEnergyBasis a b) (boxSpectralFinset a b) m v :=
  DFunLike.congr_fun (boxGalerkinLift_comp_boxGalerkinTestProj a b m) v

/-- Strong convergence $E_m (Q_m v) \to v$ in $V_Q$ as $m \to \infty$. -/
theorem tendsto_boxGalerkinLift_boxGalerkinTestProj {d : ℕ} [NeZero d] (a b : Fin d → ℝ)
    (v : boxEnergySpace a b) :
    Tendsto (fun m ↦ boxGalerkinLift a b m (boxGalerkinTestProj a b m v)) atTop (𝓝 v) := by
  simp_rw [boxGalerkinLift_boxGalerkinTestProj_apply]
  exact tendsto_hilbertBasisProj_boxEnergyBasis a b v

/-- Contractivity $\|E_m (Q_m v)\|_{V_Q} \le \|v\|_{V_Q}$. -/
theorem norm_boxGalerkinLift_boxGalerkinTestProj_le {d : ℕ} [NeZero d] (a b : Fin d → ℝ)
    (m : ℕ) (v : boxEnergySpace a b) :
    ‖boxGalerkinLift a b m (boxGalerkinTestProj a b m v)‖ ≤ ‖v‖ := by
  rw [boxGalerkinLift_boxGalerkinTestProj_apply]
  exact norm_hilbertBasisProj_apply_le (boxEnergyBasis a b) (boxSpectralFinset a b) m v

/-- Spectral coordinate pairing identity (`eq:box-spectral-coordinate`):
$\langle x, Q_m g_i \rangle_{H_m} = \langle J_Q (E_m x), f_i \rangle_{H_Q}$ for all $x \in H_m$
and $i \in K$. -/
theorem inner_boxGalerkinTestProj_scaledMode {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ)
    (x : boxGalerkinSpace a b m) (i : boxSpectralIndex a b) :
    ⟪x, boxGalerkinTestProj a b m (boxScaledEnergyMode a b i)⟫_ℝ =
      ⟪boxVelocityProj a b (boxGalerkinLift a b m x), boxVelocityBasis a b i⟫_ℝ := by
  change ⟪(x : boxVelocitySpace a b),
      (boxGalerkinTestProj a b m (boxScaledEnergyMode a b i) : boxVelocitySpace a b)⟫_ℝ = _
  rw [coe_boxGalerkinTestProj_apply, boxVelocityProj_boxScaledEnergyMode,
    ← inner_hilbertBasisProj_left_eq_right, hilbertBasisProj_def]
  have hx_proj :
      (hilbertBasisSubspace (boxVelocityBasis a b) (boxSpectralFinset a b) m).starProjection
        (x : boxVelocitySpace a b) = (x : boxVelocitySpace a b) :=
    (hilbertBasisSubspace (boxVelocityBasis a b)
      (boxSpectralFinset a b) m).starProjection_eq_self_iff.mpr x.2
  rw [hx_proj, boxVelocityProj_boxGalerkinLift]

/-- Pullback of the gradient diffusion form $A_Q$ onto $H_m$:
$A_m(x, y) := A_Q(E_m x, E_m y)$. -/
noncomputable def boxGalerkinDiffusionForm {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ) :
    boxGalerkinSpace a b m →L[ℝ] boxGalerkinSpace a b m →L[ℝ] ℝ :=
  (boxDiffusionForm a b).bilinearComp (boxGalerkinLift a b m) (boxGalerkinLift a b m)

/-- Evaluation of `boxGalerkinDiffusionForm`. -/
@[simp, grind =]
theorem boxGalerkinDiffusionForm_apply {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ)
    (x y : boxGalerkinSpace a b m) :
    boxGalerkinDiffusionForm a b m x y =
      boxDiffusionForm a b (boxGalerkinLift a b m x) (boxGalerkinLift a b m y) := rfl

/-- Nonnegativity of `boxGalerkinDiffusionForm` on $H_m$. -/
theorem boxGalerkinDiffusionForm_self_nonneg {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ)
    (x : boxGalerkinSpace a b m) :
    0 ≤ boxGalerkinDiffusionForm a b m x x :=
  boxDiffusionForm_self_nonneg a b (boxGalerkinLift a b m x)

/-- Pullback of a continuous trilinear convection form $c : V_Q^3 \to \mathbb{R}$ onto $H_m$:
$b_m(x, y, z) := c(E_m x, E_m y, E_m z)$. -/
noncomputable def boxGalerkinConvectionForm {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ)
    (c : boxEnergySpace a b →L[ℝ] boxEnergySpace a b →L[ℝ] boxEnergySpace a b →L[ℝ] ℝ) :
    boxGalerkinSpace a b m →L[ℝ] boxGalerkinSpace a b m →L[ℝ] boxGalerkinSpace a b m →L[ℝ] ℝ :=
  let L := boxGalerkinLift a b m
  let compBil :
      (boxEnergySpace a b →L[ℝ] boxEnergySpace a b →L[ℝ] ℝ) →L[ℝ]
        (boxGalerkinSpace a b m →L[ℝ] boxGalerkinSpace a b m →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun (B : boxEnergySpace a b →L[ℝ] boxEnergySpace a b →L[ℝ] ℝ) ↦
          B.bilinearComp L L
        map_add' := fun B₁ B₂ ↦ by ext x y; simp
        map_smul' := fun r B ↦ by ext x y; simp }
      (‖L‖ * ‖L‖)
      fun B ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        change ‖B (L x) (L y)‖ ≤ ‖L‖ * ‖L‖ * ‖B‖ * ‖x‖ * ‖y‖
        calc
          ‖B (L x) (L y)‖ ≤ ‖B (L x)‖ * ‖L y‖ := (B (L x)).le_opNorm (L y)
          _ ≤ (‖B‖ * ‖L x‖) * (‖L‖ * ‖y‖) :=
            mul_le_mul (B.le_opNorm (L x)) (L.le_opNorm y) (norm_nonneg _) (by positivity)
          _ ≤ (‖B‖ * (‖L‖ * ‖x‖)) * (‖L‖ * ‖y‖) := by
            gcongr
            exact L.le_opNorm x
          _ = ‖L‖ * ‖L‖ * ‖B‖ * ‖x‖ * ‖y‖ := by ring
  compBil.comp (c.comp L)

/-- Evaluation of `boxGalerkinConvectionForm`. -/
@[simp, grind =]
theorem boxGalerkinConvectionForm_apply {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ)
    (c : boxEnergySpace a b →L[ℝ] boxEnergySpace a b →L[ℝ] boxEnergySpace a b →L[ℝ] ℝ)
    (x y z : boxGalerkinSpace a b m) :
    boxGalerkinConvectionForm a b m c x y z =
      c (boxGalerkinLift a b m x) (boxGalerkinLift a b m y) (boxGalerkinLift a b m z) := rfl

/-- Pullback of a forcing functional $F \in V_Q'$ onto $H_m$: $\mathcal{F}_m(x) := F(E_m x)$. -/
noncomputable def boxGalerkinForcing {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ)
    (F : StrongDual ℝ (boxEnergySpace a b)) :
    StrongDual ℝ (boxGalerkinSpace a b m) :=
  F.comp (boxGalerkinLift a b m)

/-- Evaluation of `boxGalerkinForcing`. -/
@[simp, grind =]
theorem boxGalerkinForcing_apply {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ)
    (F : StrongDual ℝ (boxEnergySpace a b)) (x : boxGalerkinSpace a b m) :
    boxGalerkinForcing a b m F x = F (boxGalerkinLift a b m x) := rfl

/-- Proposition 5.11 (`prop:box-spectral-galerkin-spaces`, variational Galerkin structure):
pulling back `boxDiffusionForm` and any skew-symmetric bounded trilinear form $c$ on $V_Q$ along
$E_m$ defines a finite-dimensional variational Galerkin system on $H_m$. -/
theorem isVariationalGalerkin_boxGalerkin {d : ℕ} [NeZero d] (a b : Fin d → ℝ) (m : ℕ)
    (c : boxEnergySpace a b →L[ℝ] boxEnergySpace a b →L[ℝ] boxEnergySpace a b →L[ℝ] ℝ)
    (hc_skew : ∀ u v w, c u v w = -c u w v) :
    IsVariationalGalerkin
      (boxGalerkinDiffusionForm a b m)
      (boxGalerkinConvectionForm a b m c) := by
  refine ⟨boxGalerkinDiffusionForm_self_nonneg a b m, fun x y z ↦ ?_,
    ‖c‖ * ‖boxGalerkinLift a b m‖ ^ 3, by positivity, fun x y ↦ ?_⟩
  · simp only [boxGalerkinConvectionForm_apply]
    exact hc_skew _ _ _
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    rw [boxGalerkinConvectionForm_apply]
    set L := boxGalerkinLift a b m
    calc
      ‖c (L x) (L y) (L z)‖ ≤ ‖c (L x) (L y)‖ * ‖L z‖ := (c (L x) (L y)).le_opNorm (L z)
      _ ≤ (‖c (L x)‖ * ‖L y‖) * ‖L z‖ :=
        mul_le_mul_of_nonneg_right ((c (L x)).le_opNorm (L y)) (norm_nonneg _)
      _ ≤ ((‖c‖ * ‖L x‖) * ‖L y‖) * ‖L z‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (c.le_opNorm (L x)) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ((‖c‖ * (‖L‖ * ‖x‖)) * (‖L‖ * ‖y‖)) * (‖L‖ * ‖z‖) := by
        gcongr
        · exact L.le_opNorm x
        · exact L.le_opNorm y
        · exact L.le_opNorm z
      _ = ‖c‖ * ‖L‖ ^ 3 * ‖x‖ * ‖y‖ * ‖z‖ := by ring

end BoxSpectralGalerkinSpaces

end Papers.arxiv_2609_33033
