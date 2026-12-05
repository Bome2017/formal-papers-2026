module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Al-Jarrah, Michele Martino, Marcus
   Yim, Bamdad Hosseini, Amirhossein Taghvaei, "Conditional Sampling via Wasserstein
   Autoencoders and Triangular Transport", arXiv:2604.02644 (v1),
   https://arxiv.org/abs/2604.02644. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02644.TransportProperties

import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Conditional Error Bounds (Proposition 1)

Formalizes Proposition 1 and its supporting
conditional-expectation tower identity from Section 3.1 of Al-Jarrah, Martino, Yim, Hosseini, and
Taghvaei (`arXiv:2604.02644v1`):

* `Papers.arxiv_2604_02644.condDistrib_encoded_eq_bind_ae`: tower disintegration
  `P_{X | Z = z} = ∫_Y P_{X | Y = y} P_{Y | Z = z}(dy)`.
* `Papers.arxiv_2604_02644.latentConditionalOTCost_le_evaluatedConditionalOTCost`: lower bound
  `R_Z(G_bar_X; Phi_Y) ≤ R_Y(G_bar_X; Phi_Y)`.
* `Papers.arxiv_2604_02644.evaluatedConditionalOTCost_le_latent_add_error`: upper bound
  `R_Y(G_bar_X; Phi_Y) ≤ R_Z(G_bar_X; Phi_Y) + E(Phi_Y)`.
* `Papers.arxiv_2604_02644.conditionalRepError_eq_zero_of_hasInvertibleLowDimRep` and
  `evaluatedConditionalOTCost_eq_latent_of_hasInvertibleLowDimRep`: vanishing of the conditional
  representation error `E(Phi_Y) = 0` and equality `R_Y = R_Z` when `Phi_Y` solves Problem 2.

## Source correspondence

* `arXiv:2604.02644v1`, `main-CDC-format.tex`, Section 3.1, Proposition 1 (`L346-386`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2604_02644

section ConditionalErrorBounds

variable {Z U Y X : Type*} [MeasurableSpace Z] [MeasurableSpace U]
  [MeasurableSpace Y] [MeasurableSpace X]

/-- Joint distribution `P_{Z,Y} = (Phi_Y, id) # P_Y` induced by the encoder `Phi_Y : Y → Z`. -/
noncomputable def encodedObservationJointDist (Phi_Y : Y → Z) (P_YX : Measure (Y × X)) :
    Measure (Z × Y) :=
  P_YX.fst.map (fun y : Y ↦ (Phi_Y y, y))

/-- `encodedObservationJointDist` preserves finiteness of the joint measure. -/
instance instIsFiniteMeasureEncodedObservationJointDist (Phi_Y : Y → Z) (P_YX : Measure (Y × X))
    [IsFiniteMeasure P_YX] : IsFiniteMeasure (encodedObservationJointDist Phi_Y P_YX) := by
  dsimp [encodedObservationJointDist]
  infer_instance

/-- First marginal of `encodedObservationJointDist` equals `encodedLatentDist`. -/
lemma fst_encodedObservationJointDist {Phi_Y : Y → Z} (hPhi : Measurable Phi_Y)
    (P_YX : Measure (Y × X)) :
    (encodedObservationJointDist Phi_Y P_YX).fst = encodedLatentDist Phi_Y P_YX := by
  have hm : Measurable fun y : Y ↦ (Phi_Y y, y) := hPhi.prodMk measurable_id
  rw [encodedObservationJointDist, encodedLatentDist_def, Measure.fst,
    Measure.map_map measurable_fst hm]
  rfl

/-- Second marginal of `encodedObservationJointDist` equals `P_YX.fst`. -/
lemma snd_encodedObservationJointDist {Phi_Y : Y → Z} (hPhi : Measurable Phi_Y)
    (P_YX : Measure (Y × X)) :
    (encodedObservationJointDist Phi_Y P_YX).snd = P_YX.fst := by
  have hm : Measurable fun y : Y ↦ (Phi_Y y, y) := hPhi.prodMk measurable_id
  rw [encodedObservationJointDist, Measure.snd, Measure.map_map measurable_snd hm]
  exact Measure.map_id

/-- **Tower disintegration identity (`\label{prop: conditional error bounds}` proof):** for
`P_Z`-almost every `z`, the latent conditional distribution `P_{X | Z = z}` equals the mixture
`(P_{X | Y}) ∘ₘ (P_{Y | Z = z})`. -/
theorem condDistrib_encoded_eq_bind_ae [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace X] [Nonempty X]
    {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {Phi_Y : Y → Z} (hPhi : Measurable Phi_Y) :
    ∀ᵐ z ∂(encodedLatentDist Phi_Y P_YX),
      condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) z =
        (condDistrib Prod.snd Prod.fst P_YX) ∘ₘ
          (condDistrib Prod.snd Prod.fst (encodedObservationJointDist Phi_Y P_YX) z) := by
  set P_ZX : Measure (Z × X) := encodedJointDist Phi_Y P_YX
  set P_ZY : Measure (Z × Y) := encodedObservationJointDist Phi_Y P_YX
  set P_Z : Measure Z := encodedLatentDist Phi_Y P_YX
  have hPZY_fst : P_ZY.fst = P_Z := fst_encodedObservationJointDist hPhi P_YX
  have hPZY_dis : P_Z ⊗ₘ condDistrib Prod.snd Prod.fst P_ZY = P_ZY := by
    rw [← hPZY_fst]
    simpa [Measure.fst] using
      compProd_map_condDistrib (μ := P_ZY) measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hPYX_dis : P_YX.fst ⊗ₘ condDistrib Prod.snd Prod.fst P_YX = P_YX := by
    simpa [Measure.fst] using
      compProd_map_condDistrib (μ := P_YX) measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hPZX_eq : P_Z ⊗ₘ condDistrib Prod.snd Prod.fst P_ZX =
      P_Z ⊗ₘ ((condDistrib Prod.snd Prod.fst P_YX).comp
        (condDistrib Prod.snd Prod.fst P_ZY)) := by
    have hlhs : P_Z ⊗ₘ condDistrib Prod.snd Prod.fst P_ZX = P_ZX := by
      change (encodedLatentDist Phi_Y P_YX) ⊗ₘ condDistrib Prod.snd Prod.fst P_ZX = P_ZX
      rw [← fst_encodedJointDist hPhi P_YX]
      simpa [Measure.fst] using
        compProd_map_condDistrib (μ := P_ZX) measurable_fst.aemeasurable
          measurable_snd.aemeasurable
    rw [hlhs]
    ext s hs
    rw [Measure.compProd_apply hs]
    have hmeas_sec : Measurable fun p : Z × Y ↦
        condDistrib Prod.snd Prod.fst P_YX p.2 (Prod.mk p.1 ⁻¹' s) := by
      have hs' : MeasurableSet ((fun q : (Y × Z) × X ↦ (q.1.2, q.2)) ⁻¹' s) :=
        hs.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have h0 := Kernel.measurable_kernel_prodMk_left
        (κ := (condDistrib Prod.snd Prod.fst P_YX).comap Prod.fst measurable_fst) hs'
      exact h0.comp measurable_swap
    have hcomp_eq : ∫⁻ z, ((condDistrib Prod.snd Prod.fst P_YX).comp
        (condDistrib Prod.snd Prod.fst P_ZY) z) (Prod.mk z ⁻¹' s) ∂P_Z =
        ∫⁻ p : Z × Y, condDistrib Prod.snd Prod.fst P_YX p.2 (Prod.mk p.1 ⁻¹' s) ∂P_ZY := by
      conv_rhs => rw [← hPZY_dis]
      rw [Measure.lintegral_compProd hmeas_sec]
      refine lintegral_congr fun z ↦ ?_
      rw [Kernel.comp_apply' _ _ _ (hs.preimage measurable_prodMk_left)]
    have hm : Measurable fun y : Y ↦ (Phi_Y y, y) := hPhi.prodMk measurable_id
    rw [hcomp_eq]
    change (P_YX.map (Prod.map Phi_Y id)) s =
      ∫⁻ p : Z × Y, condDistrib Prod.snd Prod.fst P_YX p.2 (Prod.mk p.1 ⁻¹' s)
        ∂(P_YX.fst.map fun y : Y ↦ (Phi_Y y, y))
    rw [lintegral_map
        (f := fun p : Z × Y ↦ condDistrib Prod.snd Prod.fst P_YX p.2 (Prod.mk p.1 ⁻¹' s))
        hmeas_sec hm,
      Measure.map_apply (hPhi.prodMap measurable_id) hs]
    conv_lhs => rw [← hPYX_dis]
    rw [Measure.compProd_apply ((hPhi.prodMap measurable_id) hs)]
    rfl
  exact (Kernel.ae_eq_of_compProd_eq hPZX_eq).mono fun z hz ↦ by
    rw [hz, Kernel.comp_apply]

/-- **Proposition 1 (Lower Bound).**
For any measurable encoder `Phi_Y : Y → Z` and generator `G_bar_X : Z × U → X`,
`R_Z(G_bar_X; Phi_Y) ≤ R_Y(G_bar_X; Phi_Y)`. -/
theorem latentConditionalOTCost_le_evaluatedConditionalOTCost [StandardBorelSpace Y] [Nonempty Y]
    [TopologicalSpace X] [PolishSpace X] [BorelSpace X] [Nonempty X]
    {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {P_U : Measure U} [IsProbabilityMeasure P_U]
    {G_bar_X : Z × U → X} (hGbar : Measurable G_bar_X)
    {Phi_Y : Y → Z} (hPhi : Measurable Phi_Y)
    {c_X : X × X → ℝ≥0∞} (hcX : LowerSemicontinuous c_X) :
    latentConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y ≤
      evaluatedConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y := by
  have := isMarkovKernel_compositionalConditionalKernel G_bar_X P_U hGbar
  set P_Z : Measure Z := encodedLatentDist Phi_Y P_YX
  set P_ZY : Measure (Z × Y) := encodedObservationJointDist Phi_Y P_YX
  have hPZY_fst : P_ZY.fst = P_Z := fst_encodedObservationJointDist hPhi P_YX
  have hPZY_dis : P_Z ⊗ₘ condDistrib Prod.snd Prod.fst P_ZY = P_ZY := by
    rw [← hPZY_fst]
    simpa [Measure.fst] using
      compProd_map_condDistrib (μ := P_ZY) measurable_fst.aemeasurable measurable_snd.aemeasurable
  let κ_gen : Kernel Z X := compositionalConditionalKernel G_bar_X P_U
  have hmeas_inner : Measurable fun p : Z × Y ↦
      TauCeti.transportCost c_X (condDistrib Prod.snd Prod.fst P_YX p.2) (κ_gen p.1) := by
    have h1 := MeasureTheory.measurable_transportCost_kernel hcX
      ((condDistrib Prod.snd Prod.fst P_YX).comap Prod.snd measurable_snd)
      (κ_gen.comap Prod.fst measurable_fst)
    simpa [Kernel.comap_apply] using h1
  have hae_tower := condDistrib_encoded_eq_bind_ae (P_YX := P_YX) hPhi
  have hm : Measurable fun y : Y ↦ (Phi_Y y, y) := hPhi.prodMk measurable_id
  calc
    latentConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y
        ≤ ∫⁻ z, ∫⁻ y, TauCeti.transportCost c_X
            (condDistrib Prod.snd Prod.fst P_YX y) (κ_gen z)
            ∂(condDistrib Prod.snd Prod.fst P_ZY z) ∂P_Z := by
          refine lintegral_mono_ae (hae_tower.mono fun z hz ↦ ?_)
          rw [hz]
          have hgen_z : P_U.map (fun u ↦ G_bar_X (z, u)) = κ_gen z := by
            dsimp only [κ_gen]
            rw [compositionalConditionalKernel_apply G_bar_X P_U hGbar,
              compositionalConditionalSampler_def]
          rw [hgen_z]
          exact MeasureTheory.transportCost_bind_left_le
            (condDistrib Prod.snd Prod.fst P_YX) (κ_gen z) hcX
    _ = ∫⁻ p : Z × Y,
          TauCeti.transportCost c_X (condDistrib Prod.snd Prod.fst P_YX p.2) (κ_gen p.1) ∂P_ZY := by
          conv_rhs => rw [← hPZY_dis]
          rw [Measure.lintegral_compProd hmeas_inner]
    _ = evaluatedConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y := by
          change ∫⁻ p : Z × Y,
              TauCeti.transportCost c_X (condDistrib Prod.snd Prod.fst P_YX p.2) (κ_gen p.1)
              ∂(P_YX.fst.map fun y : Y ↦ (Phi_Y y, y)) = _
          rw [lintegral_map
            (f := fun p : Z × Y ↦
              TauCeti.transportCost c_X (condDistrib Prod.snd Prod.fst P_YX p.2) (κ_gen p.1))
            hmeas_inner hm]
          refine lintegral_congr fun y ↦ ?_
          dsimp only [κ_gen]
          rw [compositionalConditionalKernel_apply G_bar_X P_U hGbar,
            compositionalConditionalSampler_def, nonCompositionalConditionalSampler_def]

/-- **Proposition 1 (Upper Bound).**
Under a measurable subadditive cost `c_X`,
`R_Y(G_bar_X; Phi_Y) ≤ R_Z(G_bar_X; Phi_Y) + E(Phi_Y)`. -/
theorem evaluatedConditionalOTCost_le_latent_add_error
    [TopologicalSpace X] [PolishSpace X] [BorelSpace X] [Nonempty X]
    {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {P_U : Measure U} [IsProbabilityMeasure P_U]
    {G_bar_X : Z × U → X} (hGbar : Measurable G_bar_X)
    {Phi_Y : Y → Z} (hPhi : Measurable Phi_Y)
    {c_X : X × X → ℝ≥0∞} (hcX : LowerSemicontinuous c_X)
    (hcX_tri : ∀ x₁ x₂ x₃ : X, c_X (x₁, x₃) ≤ c_X (x₁, x₂) + c_X (x₂, x₃)) :
    evaluatedConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y ≤
      latentConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y +
        conditionalRepError c_X P_YX Phi_Y := by
  have := isMarkovKernel_compositionalConditionalKernel G_bar_X P_U hGbar
  let κ_gen : Kernel Z X := compositionalConditionalKernel G_bar_X P_U
  have hmeas_second : Measurable fun z : Z ↦
      TauCeti.transportCost c_X
        (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) z)
        (P_U.map (fun u ↦ G_bar_X (z, u))) := by
    have h1 := MeasureTheory.measurable_transportCost_kernel hcX
      (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX)) κ_gen
    convert h1 using 1
    funext z
    dsimp only [κ_gen]
    rw [compositionalConditionalKernel_apply G_bar_X P_U hGbar, compositionalConditionalSampler_def]
  have hmeas_err : Measurable fun y : Y ↦
      TauCeti.transportCost c_X
        (condDistrib Prod.snd Prod.fst P_YX y)
        (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y)) := by
    have h1 := MeasureTheory.measurable_transportCost_kernel hcX
      (condDistrib Prod.snd Prod.fst P_YX)
      ((condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX)).comap Phi_Y hPhi)
    simpa [Kernel.comap_apply] using h1
  calc
    evaluatedConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y
        ≤ ∫⁻ y, (TauCeti.transportCost c_X
              (condDistrib Prod.snd Prod.fst P_YX y)
              (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y)) +
            TauCeti.transportCost c_X
              (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y))
              (P_U.map (fun u ↦ G_bar_X (Phi_Y y, u)))) ∂P_YX.fst := by
          refine lintegral_mono fun y ↦ ?_
          have : IsProbabilityMeasure (nonCompositionalConditionalSampler G_bar_X Phi_Y P_U y) :=
            (Measure.isProbabilityMeasure_map_iff
              (hGbar.comp measurable_prodMk_left).aemeasurable).mpr inferInstance
          exact MeasureTheory.transportCost_triangle hcX.measurable hcX_tri _ _ _
    _ = conditionalRepError c_X P_YX Phi_Y +
          ∫⁻ y, TauCeti.transportCost c_X
            (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y))
            (P_U.map (fun u ↦ G_bar_X (Phi_Y y, u))) ∂P_YX.fst :=
          lintegral_add_left hmeas_err _
    _ = latentConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y +
          conditionalRepError c_X P_YX Phi_Y := by
          rw [add_comm, latentConditionalOTCost_def, encodedLatentDist_def,
            lintegral_map hmeas_second hPhi]

/-- Under Assumptions 1 and 2 (`HasInvertibleLowDimRep`), the encoded conditional distribution
`P_{X | Z = Phi_Y(y)}` coincides with `P_{X | Y = y}` for `P_Y`-almost every `y`. -/
theorem condDistrib_encodedJointDist_ae_eq [StandardBorelSpace X] [Nonempty X]
    {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {P_Z : Measure Z} [IsProbabilityMeasure P_Z]
    {P_U : Measure U} [IsProbabilityMeasure P_U]
    {G_Y_dag : Z → Y} {G_X_dag : Y × U → X} {Phi_Y : Y → Z}
    (hrep : HasInvertibleLowDimRep P_YX P_Z P_U G_Y_dag G_X_dag Phi_Y) :
    ∀ᵐ y ∂P_YX.fst,
      condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y) =
        condDistrib Prod.snd Prod.fst P_YX y := by
  obtain ⟨⟨hGY, hGX, hP⟩, hPhi, S_Y, hSY_meas, hSY_prob, hleft, hright⟩ := hrep
  let G_bar_dag : Z × U → X := fun zu ↦ G_X_dag (G_Y_dag zu.1, zu.2)
  have hGbar_meas : Measurable G_bar_dag :=
    hGX.comp ((hGY.comp measurable_fst).prodMk measurable_snd)
  have hPY_eq : P_YX.fst = P_Z.map G_Y_dag := by
    rw [hP]
    exact fst_blockTriangular_pushforward hGY hGX
  have hae_Z : ∀ᵐ z ∂P_Z, G_Y_dag z ∈ S_Y := by
    rw [ae_iff]
    have hmap : P_Z (G_Y_dag ⁻¹' S_Yᶜ) = (P_Z.map G_Y_dag) S_Yᶜ :=
      (Measure.map_apply hGY hSY_meas.compl).symm
    change P_Z (G_Y_dag ⁻¹' S_Yᶜ) = 0
    rw [hmap, ← hPY_eq, prob_compl_eq_one_sub hSY_meas, hSY_prob, tsub_self]
  have hPZX_push : encodedJointDist Phi_Y P_YX =
      (P_Z.prod P_U).map (blockTriangularMap id G_bar_dag) := by
    rw [encodedJointDist_def, hP,
      Measure.map_map (hPhi.prodMap measurable_id) (measurable_blockTriangularMap hGY hGX)]
    refine Measure.map_congr ?_
    have hae_ZU : ∀ᵐ zu : Z × U ∂(P_Z.prod P_U), G_Y_dag zu.1 ∈ S_Y := by
      rw [ae_iff]
      have hpre : {zu : Z × U | ¬ G_Y_dag zu.1 ∈ S_Y} = (G_Y_dag ⁻¹' S_Yᶜ) ×ˢ Set.univ := by
        ext zu
        simp
      rw [hpre, Measure.prod_prod]
      have h0 : P_Z (G_Y_dag ⁻¹' S_Yᶜ) = 0 := ae_iff.mp hae_Z
      rw [h0, zero_mul]
    exact hae_ZU.mono fun zu hzu ↦ by
      simp [blockTriangularMap_def, G_bar_dag, hleft zu.1 hzu]
  have hae_cond_Z : ∀ᵐ z ∂(encodedJointDist Phi_Y P_YX).fst,
      condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) z =
        compositionalConditionalSampler G_bar_dag P_U z := by
    have := isMarkovKernel_compositionalConditionalKernel G_bar_dag P_U hGbar_meas
    have hcomp : (encodedJointDist Phi_Y P_YX).map (fun p : Z × X ↦ (p.1, p.2)) =
        (encodedJointDist Phi_Y P_YX).fst ⊗ₘ compositionalConditionalKernel G_bar_dag P_U := by
      have hid : (fun p : Z × X ↦ (p.1, p.2)) = id := funext fun _ ↦ rfl
      rw [hid, Measure.map_id, hPZX_push, fst_blockTriangular_pushforward measurable_id hGbar_meas]
      exact blockTriangular_pushforward_eq_compProd measurable_id hGbar_meas
    have hae := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      measurable_fst measurable_snd hcomp
    rw [Measure.fst]
    refine hae.mono fun z hz ↦ ?_
    rw [hz, compositionalConditionalKernel_apply G_bar_dag P_U hGbar_meas]
  have hae_cond_PhiY : ∀ᵐ y ∂P_YX.fst,
      condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y) =
        compositionalConditionalSampler G_bar_dag P_U (Phi_Y y) := by
    have hfst : (encodedJointDist Phi_Y P_YX).fst = P_YX.fst.map Phi_Y :=
      fst_encodedJointDist hPhi P_YX
    rw [hfst] at hae_cond_Z
    exact ae_of_ae_map hPhi.aemeasurable hae_cond_Z
  have hae_SY : ∀ᵐ y ∂P_YX.fst, y ∈ S_Y := by
    rw [ae_iff]
    change P_YX.fst S_Yᶜ = 0
    rw [prob_compl_eq_one_sub hSY_meas, hSY_prob, tsub_self]
  have hae_cond_Y : ∀ᵐ y ∂P_YX.fst,
      condDistrib Prod.snd Prod.fst P_YX y = compositionalConditionalSampler G_X_dag P_U y := by
    subst hP
    exact condDistrib_blockTriangular_pushforward_ae hGY hGX
  filter_upwards [hae_cond_PhiY, hae_SY, hae_cond_Y] with y hy1 hyS hy2
  rw [hy1, hy2, compositionalConditionalSampler_def, compositionalConditionalSampler_def]
  simp [G_bar_dag, hright y hyS]

/-- **Proposition 1 (Exactness under Problem 2).**
When `Phi_Y` solves Problem 2 (`HasInvertibleLowDimRep`), the conditional representation error
vanishes (`E(Phi_Y) = 0`) and `R_Y(G_bar_X; Phi_Y) = R_Z(G_bar_X; Phi_Y)`. -/
theorem conditionalRepError_eq_zero_of_hasInvertibleLowDimRep
    [TopologicalSpace X] [PolishSpace X] [BorelSpace X] [Nonempty X]
    {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {P_Z : Measure Z} [IsProbabilityMeasure P_Z]
    {P_U : Measure U} [IsProbabilityMeasure P_U]
    {G_Y_dag : Z → Y} {G_X_dag : Y × U → X} {Phi_Y : Y → Z}
    (hrep : HasInvertibleLowDimRep P_YX P_Z P_U G_Y_dag G_X_dag Phi_Y)
    {c_X : X × X → ℝ≥0∞} (hcX : LowerSemicontinuous c_X)
    (hcX_diag : ∀ x : X, c_X (x, x) = 0) :
    conditionalRepError c_X P_YX Phi_Y = 0 := by
  have hae_eq := condDistrib_encodedJointDist_ae_eq hrep
  have hae_zero : (fun y : Y ↦ TauCeti.transportCost c_X
        (condDistrib Prod.snd Prod.fst P_YX y)
        (condDistrib Prod.snd Prod.fst (encodedJointDist Phi_Y P_YX) (Phi_Y y)))
      =ᵐ[P_YX.fst] 0 := by
    refine hae_eq.mono fun y hy ↦ ?_
    dsimp only
    rw [hy]
    set μ := condDistrib Prod.snd Prod.fst P_YX y
    have hm_diag : Measurable fun x : X ↦ (x, x) := measurable_id.prodMk measurable_id
    have hcoup : TauCeti.IsCoupling (μ.map fun x : X ↦ (x, x)) μ μ := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst hm_diag]
        exact Measure.map_id
      · rw [Measure.snd, Measure.map_map measurable_snd hm_diag]
        exact Measure.map_id
    refine le_antisymm ?_ bot_le
    calc
      TauCeti.transportCost c_X μ μ ≤ ∫⁻ p, c_X p ∂(μ.map fun x : X ↦ (x, x)) :=
        TauCeti.transportCost_le_lintegral hcoup c_X
      _ = ∫⁻ x, c_X (x, x) ∂μ := lintegral_map hcX.measurable hm_diag
      _ = 0 := by simp [hcX_diag]
  rw [conditionalRepError_def, lintegral_congr_ae hae_zero]
  simp

/-- Equality `R_Y(G_bar_X; Phi_Y) = R_Z(G_bar_X; Phi_Y)` when `Phi_Y` solves Problem 2. -/
theorem evaluatedConditionalOTCost_eq_latent_of_hasInvertibleLowDimRep
    [StandardBorelSpace Y] [Nonempty Y]
    [TopologicalSpace X] [PolishSpace X] [BorelSpace X] [Nonempty X]
    {P_YX : Measure (Y × X)} [IsProbabilityMeasure P_YX]
    {P_Z : Measure Z} [IsProbabilityMeasure P_Z]
    {P_U : Measure U} [IsProbabilityMeasure P_U]
    {G_Y_dag : Z → Y} {G_X_dag : Y × U → X} {Phi_Y : Y → Z}
    (hrep : HasInvertibleLowDimRep P_YX P_Z P_U G_Y_dag G_X_dag Phi_Y)
    {G_bar_X : Z × U → X} (hGbar : Measurable G_bar_X)
    {c_X : X × X → ℝ≥0∞} (hcX : LowerSemicontinuous c_X)
    (hcX_diag : ∀ x : X, c_X (x, x) = 0)
    (hcX_tri : ∀ x₁ x₂ x₃ : X, c_X (x₁, x₃) ≤ c_X (x₁, x₂) + c_X (x₂, x₃)) :
    evaluatedConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y =
      latentConditionalOTCost c_X P_YX P_U G_bar_X Phi_Y := by
  have hPhi := hrep.2.1
  have hlow := latentConditionalOTCost_le_evaluatedConditionalOTCost
    (P_YX := P_YX) (P_U := P_U) hGbar hPhi hcX
  have hup := evaluatedConditionalOTCost_le_latent_add_error
    (P_YX := P_YX) (P_U := P_U) hGbar hPhi hcX hcX_tri
  have herr := conditionalRepError_eq_zero_of_hasInvertibleLowDimRep hrep hcX hcX_diag
  rw [herr, add_zero] at hup
  exact le_antisymm hup hlow

end ConditionalErrorBounds

end Papers.arxiv_2604_02644
