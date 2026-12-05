module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae-Hwan Choi, Ildoo Kim, "Well-Posedness
   for Cauchy Problems with Singular Time-Measurable Pseudo-Differential Operators in
   Quasi-decreasing Weighted $\mathrm{L}_2$-Spaces", arXiv:2608.19717 (v1),
   https://arxiv.org/abs/2608.19717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19717.WeightedSpaces

import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Fourier-Weighted Local Mixed-Norm and Potential Spaces for `arXiv:2608.19717v1`

Defines slicewise inverse Bochner–Fourier algebraic and restriction lemmas, the Fourier-weighted
local mixed-norm space `MemFourierWeightedMixedLpLoc`, its Plancherel equivalence with
`MemWeightedMixedLpLoc` for purely temporal weights, the weighted `φ`-potential space
`MemPhiPotentialLoc`, the operator space `MemPsiOneTwoLoc`, and the auxiliary Fourier `L¹` classes
`MemInvFourierLOneLoc` and `MemInvFourierPsiOneLoc`.

## Main declarations

* `Papers.«arxiv-2608.19717».MemFourierWeightedMixedLpLoc`: Fourier-weighted local mixed-norm space
  `ℱₓ⁻¹ L_{p,2,loc}((0, T) × E, W)`.
* `Papers.«arxiv-2608.19717».memFourierWeightedMixedLpLoc_time_weight_iff`: Plancherel equivalence
  `ℱₓ⁻¹ L_{2,loc}(w) ↔ L_{2,loc}(w)` for positive temporal weights `w`.
* `Papers.«arxiv-2608.19717».MemPhiPotentialLoc`: weighted local `φ`-potential space
  `H^φ_{2,loc}((0, T) × E, w)`.
* `Papers.«arxiv-2608.19717».MemPsiOneTwoLoc`: space `H^ψ_{1,2,loc}((0, T) × E)`.
* `Papers.«arxiv-2608.19717».MemInvFourierLOneLoc`,
  `Papers.«arxiv-2608.19717».MemInvFourierPsiOneLoc`: Fourier `L¹_{loc}` and `ℱ⁻¹ H^ψ_{1,loc}`
  regularity classes.

## Source correspondence

* `main.tex` (`arXiv:2608.19717v1`):
  * `\label{weight local space}` (part 2): `MemFourierWeightedMixedLpLoc`,
    `memFourierWeightedMixedLpLoc_time_weight_iff`.
  * `\label{phi space}`: `MemPhiPotentialLoc`.
  * `\eqref{psi space}`: `MemPsiOneTwoLoc`.
  * `\eqref{20260401 01}` context: `MemInvFourierLOneLoc`, `MemInvFourierPsiOneLoc`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_19717

section SliceFourierInv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Product-a.e. equality from slicewise a.e. equality on `E`. -/
theorem ae_prod_eq_of_ae_slice_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α × E → ℂ} (hf : AEStronglyMeasurable f (μ.prod volume))
    (hg : AEStronglyMeasurable g (μ.prod volume))
    (hsec : ∀ᵐ t ∂μ, (fun x : E ↦ f (t, x)) =ᵐ[volume] fun x : E ↦ g (t, x)) :
    f =ᵐ[μ.prod volume] g := by
  have hmk_eq : hf.mk f =ᵐ[μ.prod volume] hg.mk g := by
    refine (Measure.ae_prod_iff_ae_ae
      (hf.stronglyMeasurable_mk.measurableSet_eq_fun hg.stronglyMeasurable_mk)).mpr ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk,
      Measure.ae_ae_of_ae_prod hg.ae_eq_mk, hsec] with t htf htg htsec
    filter_upwards [htf, htg, htsec] with x hxf hxg hxsec
    exact hxf.symm.trans (hxsec.trans hxg)
  exact hf.ae_eq_mk.trans (hmk_eq.trans hg.ae_eq_mk.symm)

/-- Absolute-continuity invariance for `sliceBochnerFourierInv`. -/
theorem sliceBochnerFourierInv_ae_eq_of_ac {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} [SigmaFinite μ₁] [SigmaFinite μ₂] (hac : μ₁ ≪ μ₂)
    {u : α × E → ℂ} (hu_meas : AEStronglyMeasurable u (μ₂.prod volume))
    (hu_mem : ∀ᵐ t ∂μ₂, MemLp (fun x : E ↦ u (t, x)) 2 volume) :
    sliceBochnerFourierInv μ₁ u =ᵐ[μ₁.prod volume] sliceBochnerFourierInv μ₂ u := by
  have hac_prod : μ₁.prod (volume : Measure E) ≪ μ₂.prod (volume : Measure E) := hac.prod .rfl
  refine ae_prod_eq_of_ae_slice_eq (aestronglyMeasurable_sliceBochnerFourierInv μ₁ u)
    ((aestronglyMeasurable_sliceBochnerFourierInv μ₂ u).mono_ac hac_prod) ?_
  filter_upwards [sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm
      (hu_meas.mono_ac hac_prod) (hac.ae_le hu_mem),
    hac.ae_le (sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm hu_meas hu_mem)] with
    _ ht1 ht2
  exact ht1.trans ht2.symm

/-- Congruence of `sliceBochnerFourierInv` under `(μ ⊗ volume)`-a.e. equality. -/
theorem sliceBochnerFourierInv_congr_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {u v : α × E → ℂ} (huv : u =ᵐ[μ.prod volume] v) :
    sliceBochnerFourierInv μ u =ᵐ[μ.prod volume] sliceBochnerFourierInv μ v := by
  let P := fun w : α × E → ℂ ↦
    AEStronglyMeasurable w (μ.prod (volume : Measure E)) ∧
      ∀ᵐ t ∂μ, MemLp (fun x : E ↦ w (t, x)) 2 volume
  have hiff : P u ↔ P v :=
    ⟨fun ⟨hu_m, hu_l2⟩ ↦ ⟨hu_m.congr huv,
      (hu_l2.and (Measure.ae_ae_of_ae_prod huv)).mono fun _ ⟨ht, hteq⟩ ↦ ht.ae_eq hteq⟩,
     fun ⟨hv_m, hv_l2⟩ ↦ ⟨hv_m.congr huv.symm,
      (hv_l2.and (Measure.ae_ae_of_ae_prod huv.symm)).mono fun _ ⟨ht, hteq⟩ ↦ ht.ae_eq hteq⟩⟩
  by_cases hu : P u
  · have hv : P v := hiff.mp hu
    refine ae_prod_eq_of_ae_slice_eq (aestronglyMeasurable_sliceBochnerFourierInv μ u)
      (aestronglyMeasurable_sliceBochnerFourierInv μ v) ?_
    filter_upwards [sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm hu.1 hu.2,
      sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm hv.1 hv.2,
      hu.2, hv.2, Measure.ae_ae_of_ae_prod huv] with t htu htv hmu hmv hteq
    rw [Lp.ext_iff.mpr ((coeFn_sliceToLp_of_memLp hmu).trans
      (EventuallyEq.trans hteq (coeFn_sliceToLp_of_memLp hmv).symm))] at htu
    exact htu.trans htv.symm
  · have hv : ¬ P v := fun h ↦ hu (hiff.mpr h)
    classical
    rw [sliceBochnerFourierInv_def, dite_eq_right_of_eq_false (eq_false fun h ↦ hu h.2),
      sliceBochnerFourierInv_def, dite_eq_right_of_eq_false (eq_false fun h ↦ hv h.2)]

/-- Joint almost-everywhere additivity of `sliceBochnerFourierInv`. -/
theorem sliceBochnerFourierInv_add {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {u v : α × E → ℂ}
    (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume)
    (hv_meas : AEStronglyMeasurable v (μ.prod volume))
    (hv_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ v (t, x)) 2 volume) :
    sliceBochnerFourierInv μ (u + v) =ᵐ[μ.prod volume]
      sliceBochnerFourierInv μ u + sliceBochnerFourierInv μ v := by
  have huv_meas := hu_meas.add hv_meas
  have huv_mem := (hu_mem.and hv_mem).mono fun _ ⟨htu, htv⟩ ↦ htu.add htv
  refine ae_prod_eq_of_ae_slice_eq (aestronglyMeasurable_sliceBochnerFourierInv μ (u + v))
    ((aestronglyMeasurable_sliceBochnerFourierInv μ u).add
      (aestronglyMeasurable_sliceBochnerFourierInv μ v)) ?_
  filter_upwards [sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm huv_meas huv_mem,
    sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm hu_meas hu_mem,
    sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm hv_meas hv_mem,
    hu_mem, hv_mem, huv_mem] with t ht_uv ht_u ht_v hmu hmv hmuv
  have hsl : sliceToLp 2 volume (u + v) t = sliceToLp 2 volume u t + sliceToLp 2 volume v t :=
    Lp.ext_iff.mpr ((coeFn_sliceToLp_of_memLp hmuv).trans
      (((coeFn_sliceToLp_of_memLp hmu).add (coeFn_sliceToLp_of_memLp hmv)).symm.trans
        (Lp.coeFn_add _ _).symm))
  rw [hsl, map_add] at ht_uv
  exact ht_uv.trans ((Lp.coeFn_add _ _).trans (ht_u.symm.add ht_v.symm))

/-- Joint almost-everywhere scalar compatibility of `sliceBochnerFourierInv`. -/
theorem sliceBochnerFourierInv_smul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] (c : ℂ) {u : α × E → ℂ}
    (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume) :
    sliceBochnerFourierInv μ (c • u) =ᵐ[μ.prod volume] c • sliceBochnerFourierInv μ u := by
  have hcu_meas := hu_meas.const_smul c
  have hcu_mem := hu_mem.mono fun _ htu ↦ htu.const_smul c
  refine ae_prod_eq_of_ae_slice_eq (aestronglyMeasurable_sliceBochnerFourierInv μ (c • u))
    ((aestronglyMeasurable_sliceBochnerFourierInv μ u).const_smul c) ?_
  filter_upwards [sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm hcu_meas hcu_mem,
    sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm hu_meas hu_mem,
    hu_mem, hcu_mem] with t ht_cu ht_u hmu hmcu
  have hsl : sliceToLp 2 volume (c • u) t = c • sliceToLp 2 volume u t :=
    Lp.ext_iff.mpr ((coeFn_sliceToLp_of_memLp hmcu).trans
      (((coeFn_sliceToLp_of_memLp hmu).const_smul c).symm.trans (Lp.coeFn_smul c _).symm))
  rw [hsl, map_smul] at ht_cu
  exact ht_cu.trans ((Lp.coeFn_smul c _).trans (ht_u.symm.const_smul c))

/-- Joint almost-everywhere negation compatibility of `sliceBochnerFourierInv`. -/
theorem sliceBochnerFourierInv_neg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {u : α × E → ℂ}
    (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume) :
    sliceBochnerFourierInv μ (-u) =ᵐ[μ.prod volume] -sliceBochnerFourierInv μ u := by
  simpa only [neg_one_smul] using sliceBochnerFourierInv_smul (-1 : ℂ) hu_meas hu_mem

/-- Joint almost-everywhere subtraction compatibility of `sliceBochnerFourierInv`. -/
theorem sliceBochnerFourierInv_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {u v : α × E → ℂ}
    (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume)
    (hv_meas : AEStronglyMeasurable v (μ.prod volume))
    (hv_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ v (t, x)) 2 volume) :
    sliceBochnerFourierInv μ (u - v) =ᵐ[μ.prod volume]
      sliceBochnerFourierInv μ u - sliceBochnerFourierInv μ v := by
  rw [sub_eq_add_neg]
  refine (sliceBochnerFourierInv_add hu_meas hu_mem hv_meas.neg
    (hv_mem.mono fun _ ht ↦ ht.neg)).trans ?_
  filter_upwards [sliceBochnerFourierInv_neg hv_meas hv_mem] with p hp; simp [sub_eq_add_neg, hp]

/-- On `(0, T') × E` (`T' ∈ (0, T)`), `sliceBochnerFourier (volume.restrict (IooENN T)) u` agrees
almost everywhere with `sliceBochnerFourier (volume.restrict (Ioo 0 T')) u`. -/
theorem sliceBochnerFourier_IooENN_ae_eq_Ioo {T : ℝ≥0∞} {T' : ℝ} (hT' : T' ∈ IooENN T)
    {u : ℝ × E → ℂ} (hu_meas : AEStronglyMeasurable u ((volume.restrict (IooENN T)).prod volume))
    (hu_mem : ∀ᵐ t ∂volume.restrict (IooENN T), MemLp (fun x : E ↦ u (t, x)) 2 volume) :
    sliceBochnerFourier (volume.restrict (IooENN T)) u
      =ᵐ[(volume.restrict (Ioo 0 T')).prod volume]
      sliceBochnerFourier (volume.restrict (Ioo 0 T')) u := by
  let μT := volume.restrict (IooENN T)
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  exact (sliceBochnerFourier_ae_eq_of_ac (Measure.absolutelyContinuous_of_le hμ_le)
    hu_meas hu_mem).symm

/-- On `(0, T') × E` (`T' ∈ (0, T)`), `sliceBochnerFourierInv (volume.restrict (IooENN T)) u`
agrees almost everywhere with `sliceBochnerFourierInv (volume.restrict (Ioo 0 T')) u`. -/
theorem sliceBochnerFourierInv_IooENN_ae_eq_Ioo {T : ℝ≥0∞} {T' : ℝ} (hT' : T' ∈ IooENN T)
    {u : ℝ × E → ℂ} (hu_meas : AEStronglyMeasurable u ((volume.restrict (IooENN T)).prod volume))
    (hu_mem : ∀ᵐ t ∂volume.restrict (IooENN T), MemLp (fun x : E ↦ u (t, x)) 2 volume) :
    sliceBochnerFourierInv (volume.restrict (IooENN T)) u
      =ᵐ[(volume.restrict (Ioo 0 T')).prod volume]
      sliceBochnerFourierInv (volume.restrict (Ioo 0 T')) u := by
  let μT := volume.restrict (IooENN T)
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  exact (sliceBochnerFourierInv_ae_eq_of_ac (Measure.absolutelyContinuous_of_le hμ_le)
    hu_meas hu_mem).symm

end SliceFourierInv

section FourierMixedLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Membership in the local Fourier-weighted mixed-norm space
`ℱₓ⁻¹ L_{p,q,loc}((0, T) × E, W(t, ξ) dt dξ)`: on every `(0, T')` (`T' ∈ IooENN T`), `u` is
jointly measurable with `L²(E)` spatial slices and its slicewise Bochner–Fourier transform has
finite `weightedMixedELpNorm q p (volume.restrict (Ioo 0 T')) W`. -/
@[expose]
def MemFourierWeightedMixedLpLoc (T q p : ℝ≥0∞) (W : ℝ × E → ℝ) (u : ℝ × E → ℂ) : Prop :=
  ∀ T' : ℝ, T' ∈ IooENN T →
    let μT' := volume.restrict (Ioo 0 T')
    AEStronglyMeasurable u (μT'.prod volume) ∧
    (∀ᵐ t ∂μT', MemLp (fun x : E ↦ u (t, x)) 2 volume) ∧
    weightedMixedELpNorm q p μT' W (sliceBochnerFourier (volume.restrict (IooENN T)) u) < ⊤

/-- Definitional unfolding of `MemFourierWeightedMixedLpLoc`. -/
theorem memFourierWeightedMixedLpLoc_def (T q p : ℝ≥0∞) (W : ℝ × E → ℝ) (u : ℝ × E → ℂ) :
    MemFourierWeightedMixedLpLoc T q p W u =
      (∀ T' : ℝ, T' ∈ IooENN T →
        let μT' := volume.restrict (Ioo 0 T')
        AEStronglyMeasurable u (μT'.prod volume) ∧
        (∀ᵐ t ∂μT', MemLp (fun x : E ↦ u (t, x)) 2 volume) ∧
        weightedMixedELpNorm q p μT' W
          (sliceBochnerFourier (volume.restrict (IooENN T)) u) < ⊤) := rfl

/-- The zero function belongs to `MemFourierWeightedMixedLpLoc`. -/
theorem memFourierWeightedMixedLpLoc_zero (T q p : ℝ≥0∞) (W : ℝ × E → ℝ) :
    MemFourierWeightedMixedLpLoc T q p W (0 : ℝ × E → ℂ) := fun T' hT' ↦ by
  refine ⟨aestronglyMeasurable_zero, .of_forall fun _ ↦ MemLp.zero, ?_⟩
  have hzero : sliceBochnerFourier (volume.restrict (IooENN T)) (0 : ℝ × E → ℂ)
      =ᵐ[(volume.restrict (Ioo 0 T')).prod volume] (0 : ℝ × E → ℂ) := by
    have hμ_le : (volume.restrict (Ioo 0 T')).prod (volume : Measure E) ≤
        (volume.restrict (IooENN T)).prod volume :=
      Measure.prod_mono (Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl)
        le_rfl
    refine ae_mono hμ_le ?_
    have hz := sliceBochnerFourier_smul (μ := volume.restrict (IooENN T)) (0 : ℂ)
      (u := (0 : ℝ × E → ℂ)) aestronglyMeasurable_zero (.of_forall fun _ ↦ MemLp.zero)
    simp only [zero_smul] at hz
    exact hz
  rw [weightedMixedELpNorm_congr_ae hzero]
  simp

namespace MemFourierWeightedMixedLpLoc

variable {T q p : ℝ≥0∞} {W : ℝ × E → ℝ} {u v : ℝ × E → ℂ}

theorem aestronglyMeasurable_IooENN (hu : MemFourierWeightedMixedLpLoc T q p W u) :
    AEStronglyMeasurable u ((volume.restrict (IooENN T)).prod volume) :=
  Papers.arxiv_2608_19717.aestronglyMeasurable_IooENN fun T' hT' ↦ (hu T' hT').1

theorem ae_memLp_two_IooENN (hu : MemFourierWeightedMixedLpLoc T q p W u) :
    ∀ᵐ t ∂volume.restrict (IooENN T), MemLp (fun x : E ↦ u (t, x)) 2 volume :=
  Papers.arxiv_2608_19717.ae_memLp_two_IooENN fun T' hT' ↦ (hu T' hT').2.1

theorem congr_ae (hu : MemFourierWeightedMixedLpLoc T q p W u)
    (huv : u =ᵐ[(volume.restrict (IooENN T)).prod volume] v) :
    MemFourierWeightedMixedLpLoc T q p W v := fun T' hT' ↦ by
  let μT := volume.restrict (IooENN T)
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  refine ⟨(hu T' hT').1.congr (ae_mono (Measure.prod_mono hμ_le le_rfl) huv),
    ((hu T' hT').2.1.and (ae_mono hμ_le (Measure.ae_ae_of_ae_prod huv))).mono
      fun _ ⟨hm, heq⟩ ↦ hm.ae_eq heq, ?_⟩
  have hF_eq : sliceBochnerFourier μT u =ᵐ[μT'.prod volume] sliceBochnerFourier μT v :=
    ae_mono (Measure.prod_mono hμ_le le_rfl) (sliceBochnerFourier_congr_ae huv)
  rw [← weightedMixedELpNorm_congr_ae hF_eq]
  exact (hu T' hT').2.2

theorem add (hp : 1 ≤ p) (hq : 1 ≤ q) (hq_top : q ≠ ⊤)
    (hW : AEMeasurable W ((volume.restrict (IooENN T)).prod volume))
    (hu : MemFourierWeightedMixedLpLoc T q p W u) (hv : MemFourierWeightedMixedLpLoc T q p W v) :
    MemFourierWeightedMixedLpLoc T q p W (u + v) := fun T' hT' ↦ by
  let μT := volume.restrict (IooENN T)
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  refine ⟨(hu T' hT').1.add (hv T' hT').1,
    ((hu T' hT').2.1.and (hv T' hT').2.1).mono fun _ ⟨h1, h2⟩ ↦ h1.add h2, ?_⟩
  have hF_add := ae_mono (Measure.prod_mono hμ_le le_rfl)
    (sliceBochnerFourier_add hu.aestronglyMeasurable_IooENN hu.ae_memLp_two_IooENN
      hv.aestronglyMeasurable_IooENN hv.ae_memLp_two_IooENN)
  rw [weightedMixedELpNorm_congr_ae hF_add]
  refine (weightedMixedELpNorm_add_le hp hq hq_top
    (hW.mono_measure (Measure.prod_mono hμ_le le_rfl))
    ((aestronglyMeasurable_sliceBochnerFourier μT u).mono_measure
      (Measure.prod_mono hμ_le le_rfl))
    ((aestronglyMeasurable_sliceBochnerFourier μT v).mono_measure
      (Measure.prod_mono hμ_le le_rfl))).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(hu T' hT').2.2, (hv T' hT').2.2⟩)

theorem neg (hu : MemFourierWeightedMixedLpLoc T q p W u) :
    MemFourierWeightedMixedLpLoc T q p W (-u) := fun T' hT' ↦ by
  let μT := volume.restrict (IooENN T)
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  refine ⟨(hu T' hT').1.neg, (hu T' hT').2.1.mono fun _ h ↦ h.neg, ?_⟩
  have hF_neg := ae_mono (Measure.prod_mono hμ_le le_rfl)
    (sliceBochnerFourier_neg hu.aestronglyMeasurable_IooENN hu.ae_memLp_two_IooENN)
  rw [weightedMixedELpNorm_congr_ae hF_neg, weightedMixedELpNorm_neg]
  exact (hu T' hT').2.2

theorem sub (hp : 1 ≤ p) (hq : 1 ≤ q) (hq_top : q ≠ ⊤)
    (hW : AEMeasurable W ((volume.restrict (IooENN T)).prod volume))
    (hu : MemFourierWeightedMixedLpLoc T q p W u) (hv : MemFourierWeightedMixedLpLoc T q p W v) :
    MemFourierWeightedMixedLpLoc T q p W (u - v) :=
  sub_eq_add_neg u v ▸ hu.add hp hq hq_top hW hv.neg

theorem smul (hp : 0 < p) (c : ℂ) (hu : MemFourierWeightedMixedLpLoc T q p W u) :
    MemFourierWeightedMixedLpLoc T q p W (c • u) := fun T' hT' ↦ by
  let μT := volume.restrict (IooENN T)
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  refine ⟨(hu T' hT').1.const_smul c, (hu T' hT').2.1.mono fun _ h ↦ h.const_smul c, ?_⟩
  have hF_smul := ae_mono (Measure.prod_mono hμ_le le_rfl)
    (sliceBochnerFourier_smul c hu.aestronglyMeasurable_IooENN hu.ae_memLp_two_IooENN)
  rw [weightedMixedELpNorm_congr_ae hF_smul, weightedMixedELpNorm_const_smul hp]
  exact ENNReal.mul_lt_top eNorm_lt_top (hu T' hT').2.2

end MemFourierWeightedMixedLpLoc

private lemma lintegral_enorm_sq_eq_eLpNorm_sq {f : E → ℂ} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x : E, ‖f x‖ₑ ^ 2 ∂volume = eLpNorm f 2 volume ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ENNReal.rpow_inv_rpow two_ne_zero]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat]

/-- **Plancherel identification for purely temporal weights**: if `w(t) > 0` a.e. on `(0, T)`,
`u ∈ ℱₓ⁻¹ L_{2,loc}(w)` if and only if `u ∈ L_{2,loc}(w)`. -/
theorem memFourierWeightedMixedLpLoc_time_weight_iff {T : ℝ≥0∞} {w : ℝ → ℝ}
    (hw_meas : AEMeasurable w (volume.restrict (IooENN T)))
    (hw_pos : ∀ᵐ t ∂volume.restrict (IooENN T), 0 < w t) (u : ℝ × E → ℂ) :
    MemFourierWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) u ↔
      MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) u := by
  let μT := volume.restrict (IooENN T)
  constructor
  · intro hu T' hT'
    let μT' := volume.restrict (Ioo 0 T')
    have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    refine ⟨(hu T' hT').1, ?_⟩
    have hpl := ae_mono hμ_le (eLpNorm_sliceBochnerFourier_eq hu.aestronglyMeasurable_IooENN
      hu.ae_memLp_two_IooENN)
    have hsq_eq : weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1) u ^ 2 =
        weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1) (sliceBochnerFourier μT u) ^ 2 := by
      rw [weightedMixedELpNorm_two_two_time_weight_sq (hw_meas.mono_measure hμ_le) (hu T' hT').1,
        weightedMixedELpNorm_two_two_time_weight_sq (hw_meas.mono_measure hμ_le)
          ((aestronglyMeasurable_sliceBochnerFourier μT u).mono_measure
            (Measure.prod_mono hμ_le le_rfl))]
      refine lintegral_congr_ae ?_
      filter_upwards [(hu T' hT').1.prodMk_left,
        ((aestronglyMeasurable_sliceBochnerFourier μT u).mono_measure
          (Measure.prod_mono hμ_le le_rfl)).prodMk_left, hpl] with t htu htf hpe
      rw [lintegral_enorm_sq_eq_eLpNorm_sq htu, lintegral_enorm_sq_eq_eLpNorm_sq htf, hpe]
    have hlt := ENNReal.pow_lt_top (hu T' hT').2.2 (n := 2)
    rw [← hsq_eq] at hlt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop] at hlt
    simp at hlt
  · intro hu T' hT'
    let μT' := volume.restrict (Ioo 0 T')
    have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    have hmem_T := hu.ae_memLp_two_IooENN_of_time_weight two_ne_zero hw_meas hw_pos
    have hpl := ae_mono hμ_le (eLpNorm_sliceBochnerFourier_eq hu.aestronglyMeasurable_IooENN hmem_T)
    refine ⟨(hu T' hT').1, ae_mono hμ_le hmem_T, ?_⟩
    have hsq_eq : weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1)
          (sliceBochnerFourier μT u) ^ 2 =
        weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1) u ^ 2 := by
      rw [weightedMixedELpNorm_two_two_time_weight_sq (hw_meas.mono_measure hμ_le) (hu T' hT').1,
        weightedMixedELpNorm_two_two_time_weight_sq (hw_meas.mono_measure hμ_le)
          ((aestronglyMeasurable_sliceBochnerFourier μT u).mono_measure
            (Measure.prod_mono hμ_le le_rfl))]
      refine lintegral_congr_ae ?_
      filter_upwards [(hu T' hT').1.prodMk_left,
        ((aestronglyMeasurable_sliceBochnerFourier μT u).mono_measure
          (Measure.prod_mono hμ_le le_rfl)).prodMk_left, hpl] with t htu htf hpe
      rw [lintegral_enorm_sq_eq_eLpNorm_sq htu, lintegral_enorm_sq_eq_eLpNorm_sq htf, hpe]
    have hlt := ENNReal.pow_lt_top (hu T' hT').2 (n := 2)
    rw [← hsq_eq] at hlt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop] at hlt
    simp at hlt

end FourierMixedLp

section PotentialAndAuxSpaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Weighted local `φ`-potential space `H^φ_{2,loc}((0, T) × E, w(t) dt dx)`:
`u ∈ MemWeightedMixedLpLoc T 2 2 (fun p ↦ w p.1)` and
`u ∈ MemFourierWeightedMixedLpLoc T 2 2 (fun p ↦ w p.1 * ‖φ p.2‖ ^ 2)`. -/
@[expose]
def MemPhiPotentialLoc (T : ℝ≥0∞) (w : ℝ → ℝ) (φ : E → ℂ) (u : ℝ × E → ℂ) : Prop :=
  MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) u ∧
    MemFourierWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1 * ‖φ p.2‖ ^ 2) u

/-- Definitional unfolding of `MemPhiPotentialLoc`. -/
theorem memPhiPotentialLoc_def (T : ℝ≥0∞) (w : ℝ → ℝ) (φ : E → ℂ) (u : ℝ × E → ℂ) :
    MemPhiPotentialLoc T w φ u =
      (MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) u ∧
        MemFourierWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1 * ‖φ p.2‖ ^ 2) u) := rfl

namespace MemPhiPotentialLoc

variable {T : ℝ≥0∞} {w : ℝ → ℝ} {φ : E → ℂ} {u v : ℝ × E → ℂ}

theorem aestronglyMeasurable_IooENN (hu : MemPhiPotentialLoc T w φ u) :
    AEStronglyMeasurable u ((volume.restrict (IooENN T)).prod volume) :=
  hu.1.aestronglyMeasurable_IooENN

theorem ae_memLp_two_IooENN (hu : MemPhiPotentialLoc T w φ u) :
    ∀ᵐ t ∂volume.restrict (IooENN T), MemLp (fun x : E ↦ u (t, x)) 2 volume :=
  hu.2.ae_memLp_two_IooENN

theorem congr_ae (hu : MemPhiPotentialLoc T w φ u)
    (huv : u =ᵐ[(volume.restrict (IooENN T)).prod volume] v) :
    MemPhiPotentialLoc T w φ v :=
  ⟨hu.1.congr_ae huv, hu.2.congr_ae huv⟩

theorem add (hw : AEMeasurable w (volume.restrict (IooENN T)))
    (hφ : AEStronglyMeasurable φ volume)
    (hu : MemPhiPotentialLoc T w φ u) (hv : MemPhiPotentialLoc T w φ v) :
    MemPhiPotentialLoc T w φ (u + v) :=
  ⟨hu.1.add one_le_two one_le_two ENNReal.ofNat_ne_top hw.comp_fst hv.1,
    hu.2.add one_le_two one_le_two ENNReal.ofNat_ne_top
      (hw.comp_fst.mul (hφ.norm.comp_snd.aemeasurable.pow_const 2)) hv.2⟩

theorem neg (hu : MemPhiPotentialLoc T w φ u) : MemPhiPotentialLoc T w φ (-u) :=
  ⟨hu.1.neg, hu.2.neg⟩

theorem sub (hw : AEMeasurable w (volume.restrict (IooENN T)))
    (hφ : AEStronglyMeasurable φ volume)
    (hu : MemPhiPotentialLoc T w φ u) (hv : MemPhiPotentialLoc T w φ v) :
    MemPhiPotentialLoc T w φ (u - v) :=
  ⟨hu.1.sub one_le_two one_le_two ENNReal.ofNat_ne_top hw.comp_fst hv.1,
    hu.2.sub one_le_two one_le_two ENNReal.ofNat_ne_top
      (hw.comp_fst.mul (hφ.norm.comp_snd.aemeasurable.pow_const 2)) hv.2⟩

theorem smul (c : ℂ) (hu : MemPhiPotentialLoc T w φ u) : MemPhiPotentialLoc T w φ (c • u) :=
  ⟨hu.1.smul zero_lt_two c, hu.2.smul zero_lt_two c⟩

end MemPhiPotentialLoc

/-- The `H^ψ_{1,2,loc}((0, T) × E)` space defined by local `L^1_t L^2_ξ` integrability of
`ψ(s, ξ) ℱ[u(s, ·)](ξ)`, i.e.,
`MemFourierWeightedMixedLpLoc T 2 1 (fun p ↦ ‖ψ p‖ ^ 2) u`. -/
@[expose]
def MemPsiOneTwoLoc (T : ℝ≥0∞) (ψ u : ℝ × E → ℂ) : Prop :=
  MemFourierWeightedMixedLpLoc T 2 1 (fun p : ℝ × E ↦ ‖ψ p‖ ^ 2) u

/-- Definitional unfolding of `MemPsiOneTwoLoc`. -/
theorem memPsiOneTwoLoc_def (T : ℝ≥0∞) (ψ u : ℝ × E → ℂ) :
    MemPsiOneTwoLoc T ψ u =
      MemFourierWeightedMixedLpLoc T 2 1 (fun p : ℝ × E ↦ ‖ψ p‖ ^ 2) u := rfl

namespace MemPsiOneTwoLoc

variable {T : ℝ≥0∞} {ψ u v : ℝ × E → ℂ}

theorem aestronglyMeasurable_IooENN (hu : MemPsiOneTwoLoc T ψ u) :
    AEStronglyMeasurable u ((volume.restrict (IooENN T)).prod volume) :=
  MemFourierWeightedMixedLpLoc.aestronglyMeasurable_IooENN hu

theorem ae_memLp_two_IooENN (hu : MemPsiOneTwoLoc T ψ u) :
    ∀ᵐ t ∂volume.restrict (IooENN T), MemLp (fun x : E ↦ u (t, x)) 2 volume :=
  MemFourierWeightedMixedLpLoc.ae_memLp_two_IooENN hu

theorem congr_ae (hu : MemPsiOneTwoLoc T ψ u)
    (huv : u =ᵐ[(volume.restrict (IooENN T)).prod volume] v) :
    MemPsiOneTwoLoc T ψ v := MemFourierWeightedMixedLpLoc.congr_ae hu huv

theorem add (hψ : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hu : MemPsiOneTwoLoc T ψ u) (hv : MemPsiOneTwoLoc T ψ v) :
    MemPsiOneTwoLoc T ψ (u + v) :=
  MemFourierWeightedMixedLpLoc.add le_rfl one_le_two ENNReal.ofNat_ne_top
    (hψ.norm.aemeasurable.pow_const 2) hu hv

theorem neg (hu : MemPsiOneTwoLoc T ψ u) : MemPsiOneTwoLoc T ψ (-u) :=
  MemFourierWeightedMixedLpLoc.neg hu

theorem sub (hψ : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hu : MemPsiOneTwoLoc T ψ u) (hv : MemPsiOneTwoLoc T ψ v) :
    MemPsiOneTwoLoc T ψ (u - v) :=
  MemFourierWeightedMixedLpLoc.sub le_rfl one_le_two ENNReal.ofNat_ne_top
    (hψ.norm.aemeasurable.pow_const 2) hu hv

theorem smul (c : ℂ) (hu : MemPsiOneTwoLoc T ψ u) : MemPsiOneTwoLoc T ψ (c • u) :=
  MemFourierWeightedMixedLpLoc.smul zero_lt_one c hu

/-- Any `u ∈ H^ψ_{1,2,loc}` has `ψ(t, ·) ℱ[u(t, ·)] ∈ L²(E)` for a.e. `t ∈ (0, T)`. -/
theorem ae_memLp_two_mul_fourier (hu : MemPsiOneTwoLoc T ψ u)
    (hψ : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume)) :
    ∀ᵐ t ∂volume.restrict (IooENN T),
      MemLp (fun ξ : E ↦ ψ (t, ξ) * sliceBochnerFourier (volume.restrict (IooENN T)) u (t, ξ))
        2 volume := by
  let μT := volume.restrict (IooENN T)
  have hm_prod : AEStronglyMeasurable (fun p ↦ ψ p * sliceBochnerFourier μT u p) (μT.prod volume) :=
    hψ.mul (aestronglyMeasurable_sliceBochnerFourier μT u)
  rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with rfl | hT
  · simp [IooENN_zero]
  obtain ⟨Tseq, _, hTseq_bnd, _, hTseq_union⟩ := exists_seq_tendsto_IooENN hT
  have hle : μT ≤ Measure.sum (fun k : ℕ ↦ volume.restrict (Ioo 0 (Tseq k))) := by
    dsimp [μT]; rw [hTseq_union]; exact Measure.restrict_iUnion_le
  refine ae_mono hle (Measure.ae_sum_iff.mpr fun k ↦ ?_)
  have hfin := (hu (Tseq k) ⟨(hTseq_bnd k).1, (hTseq_bnd k).2⟩).2.2
  let μT' := volume.restrict (Ioo 0 (Tseq k))
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN (hTseq_bnd k).2.le) le_rfl
  rw [weightedMixedELpNorm_eq_eLpNorm_rpow two_ne_zero ENNReal.ofNat_ne_top
    ((hψ.norm.aemeasurable.pow_const 2).mono_measure (Measure.prod_mono hμ_le le_rfl))
    ((aestronglyMeasurable_sliceBochnerFourier μT u).mono_measure
      (Measure.prod_mono hμ_le le_rfl))] at hfin
  have hlt := TauCeti.ae_lt_top_of_eLpNorm_ne_top one_ne_zero hfin.ne
  filter_upwards [hlt, (hm_prod.mono_measure (Measure.prod_mono hμ_le le_rfl)).prodMk_left] with
    t ht htm
  rw [memLp_iff, ← eLpNorm_eNorm _ htm]
  have heq : eLpNorm (fun ξ : E ↦ ‖ψ (t, ξ) * sliceBochnerFourier μT u (t, ξ)‖ₑ) 2 volume =
      eLpNorm (fun ξ : E ↦ ENNReal.ofReal (max (‖ψ (t, ξ)‖ ^ 2) 0) ^ (1 / (2 : ℝ≥0∞).toReal) *
        ‖sliceBochnerFourier μT u (t, ξ)‖ₑ) 2 volume := by
    refine eLpNorm_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [max_eq_left (sq_nonneg _), ENNReal.toReal_ofNat, one_div,
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
      ← Real.rpow_natCast ‖ψ (t, ξ)‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one, ofReal_norm, eNorm_mul]
  rwa [heq]

end MemPsiOneTwoLoc

/-- The Fourier `L¹_{loc}((0, T) × E)` class `ℱ⁻¹ L_{1,loc}((0, T) × E)` (for `L²_t,x` functions
whose slicewise Fourier transforms lie in `L¹((0, T') × E)` for all `T' < T`). -/
@[expose]
def MemInvFourierLOneLoc (T : ℝ≥0∞) (f : ℝ × E → ℂ) : Prop :=
  ∀ T' : ℝ, T' ∈ IooENN T →
    let μT' := volume.restrict (Ioo 0 T')
    AEStronglyMeasurable f (μT'.prod volume) ∧
    (∀ᵐ s ∂μT', MemLp (fun x : E ↦ f (s, x)) 2 volume) ∧
    ∫⁻ s in Ioo 0 T',
      ∫⁻ ξ : E, ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ∂volume < ⊤

/-- Definitional unfolding of `MemInvFourierLOneLoc`. -/
theorem memInvFourierLOneLoc_def (T : ℝ≥0∞) (f : ℝ × E → ℂ) :
    MemInvFourierLOneLoc T f =
      (∀ T' : ℝ, T' ∈ IooENN T →
        let μT' := volume.restrict (Ioo 0 T')
        AEStronglyMeasurable f (μT'.prod volume) ∧
        (∀ᵐ s ∂μT', MemLp (fun x : E ↦ f (s, x)) 2 volume) ∧
        ∫⁻ s in Ioo 0 T',
          ∫⁻ ξ : E, ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ∂volume < ⊤) :=
  rfl

/-- The Fourier `L¹_{loc}` class `ℱ⁻¹ H^ψ_{1,loc}((0, T) × E)` of functions `u` satisfying
`∫_0^{T'} ∫_E |ψ(s, ξ)| |ℱ[u(s, ·)](ξ)| dξ ds < ∞` for all `T' < T`. -/
@[expose]
def MemInvFourierPsiOneLoc (T : ℝ≥0∞) (ψ u : ℝ × E → ℂ) : Prop :=
  ∀ T' : ℝ, T' ∈ IooENN T →
    let μT' := volume.restrict (Ioo 0 T')
    AEStronglyMeasurable u (μT'.prod volume) ∧
    (∀ᵐ s ∂μT', MemLp (fun x : E ↦ u (s, x)) 2 volume) ∧
    ∫⁻ s in Ioo 0 T',
      ∫⁻ ξ : E, ‖ψ (s, ξ) * sliceBochnerFourier (volume.restrict (IooENN T)) u (s, ξ)‖ₑ
        ∂volume < ⊤

/-- Definitional unfolding of `MemInvFourierPsiOneLoc`. -/
theorem memInvFourierPsiOneLoc_def (T : ℝ≥0∞) (ψ u : ℝ × E → ℂ) :
    MemInvFourierPsiOneLoc T ψ u =
      (∀ T' : ℝ, T' ∈ IooENN T →
        let μT' := volume.restrict (Ioo 0 T')
        AEStronglyMeasurable u (μT'.prod volume) ∧
        (∀ᵐ s ∂μT', MemLp (fun x : E ↦ u (s, x)) 2 volume) ∧
        ∫⁻ s in Ioo 0 T',
          ∫⁻ ξ : E, ‖ψ (s, ξ) * sliceBochnerFourier (volume.restrict (IooENN T)) u (s, ξ)‖ₑ
            ∂volume < ⊤) := rfl

end PotentialAndAuxSpaces

end Papers.arxiv_2608_19717
