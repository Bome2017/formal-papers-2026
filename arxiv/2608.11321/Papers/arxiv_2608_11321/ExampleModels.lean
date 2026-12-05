module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11321.SpectralMeasure
public import Papers.arxiv_2608_11321.DBSCAN
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Concrete Block Latent-Space Models and Non-Vacuity Witnesses

Explicit constructions of the paper's concrete latent-space and block models for Avrachenkov,
Sibemberg, and Van Werde, *Spectral graph clustering with inhomogeneous latent geometry*
(`arXiv:2608.11321v1`), Section 2 (`main.tex:169-189`) and Section 3/Appendix A, proved under
standard Lean axioms:

* Stochastic block model (`sbmLatentSpace`, `sbmModel`) on singleton `{0} ⊆ ℝ¹`.
* Degree-corrected SBM (`dcsbmLatentSpace`, `dcsbmModel`) on `[c, 1] ⊆ ℝ¹` (`0 < c < 1`).
* Soft geometric block model (`softGeometricLatentSpace`, `softGeometricModel`) on `[0, 1]^d`
  with threshold kernel `K(x, y) = 1{‖x - y‖ ≤ R}`, and Figure 1 instantiation (`fig01Model`,
  `nonvacuity_twoClusterModel`).
* Concrete 3-cluster repaired model (`repairedThreeClusterModel`,
  `nonvacuity_multiClusterModel_repaired`) satisfying `HasNonProportionalRows`, and DBSPEC
  existence on `condExpAdj`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2608_11321

/-! ### 1. Box Measure Helpers and Canonical Latent Domains -/

/-- Closed box `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

lemma unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp]
lemma mem_unitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Closed interval `[c, 1]` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def intervalLatentSet (c : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc c 1}

lemma intervalLatentSet_def (c : ℝ) :
    intervalLatentSet c = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc c 1} := by rfl

@[simp]
lemma mem_intervalLatentSet {c : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ intervalLatentSet c ↔ x 0 ∈ Set.Icc c 1 := by rfl

private abbrev box {d : ℕ} (lo hi : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (lo i) (hi i)}

private lemma box_eq_image {d : ℕ} (lo hi : Fin d → ℝ) :
    box lo hi =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ''
        (Set.univ.pi fun i ↦ Set.Icc (lo i) (hi i)) := by
  ext x
  simp only [box, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies]
  refine ⟨fun hx ↦ ⟨EuclideanSpace.equiv (Fin d) ℝ x, hx,
    (EuclideanSpace.equiv (Fin d) ℝ).symm_apply_apply x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩ i
  exact hy i

private lemma isOpenPosMeasure_volume_euclidean (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩
  have hmp := (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    hU.measurableSet.nullMeasurableSet
  have hopen : IsOpen ((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' U) :=
    hU.preimage (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  have hne : ((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' U).Nonempty :=
    ⟨WithLp.ofLp x, by simpa using hx⟩
  rw [← hmp]
  exact hopen.measure_ne_zero volume hne

private lemma isCompact_box {d : ℕ} (lo hi : Fin d → ℝ) : IsCompact (box lo hi) := by
  rw [box_eq_image]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

private lemma isConnected_box {d : ℕ} {lo hi : Fin d → ℝ} (h : ∀ i, lo i ≤ hi i) :
    IsConnected (box lo hi) := by
  rw [box_eq_image]
  exact (isConnected_univ_pi.mpr fun i ↦ isConnected_Icc (h i)).image _
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.continuousOn

private lemma isClosed_box {d : ℕ} (lo hi : Fin d → ℝ) : IsClosed (box lo hi) := by
  have hpre : box lo hi =
      EuclideanSpace.equiv (Fin d) ℝ ⁻¹' (Set.univ.pi fun i ↦ Set.Icc (lo i) (hi i)) := by
    ext x
    simp only [box, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    rfl
  rw [hpre]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous

private lemma volume_box {d : ℕ} (lo hi : Fin d → ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (box lo hi) =
      ∏ i : Fin d, ENNReal.ofReal (hi i - lo i) := by
  have hpre : box lo hi = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.univ.pi fun i ↦ Set.Icc (lo i) (hi i)) := by
    ext x
    simp only [box, Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.toLp_symm_apply,
      Set.mem_pi, Set.mem_univ, true_implies]
  have hm : MeasurableSet (Set.univ.pi fun i : Fin d ↦ Set.Icc (lo i) (hi i)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    hm.nullMeasurableSet, volume_pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ Real.volume_Icc

private lemma isOpenPosMeasure_comap_box {d : ℕ} {lo hi : Fin d → ℝ} (h : ∀ i, lo i < hi i) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap
      (Subtype.val : box lo hi → EuclideanSpace ℝ (Fin d))).IsOpenPosMeasure := by
  have hS_meas : MeasurableSet (box lo hi) := (isClosed_box lo hi).measurableSet
  have hemb := MeasurableEmbedding.subtype_coe hS_meas
  have hvol := isOpenPosMeasure_volume_euclidean d
  refine ⟨fun U hU hU_ne ↦ ?_⟩
  rcases isOpen_induced_iff.mp hU with ⟨V, hV_open, rfl⟩
  rcases hU_ne with ⟨⟨x₀, hx₀⟩, hx₀V⟩
  let center : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (lo i + hi i) / 2
  have htend : Tendsto (fun t : ℝ ↦ (1 - t) • x₀ + t • center) (nhds (0 : ℝ)) (nhds x₀) := by
    have hcont : Continuous fun t : ℝ ↦ (1 - t) • x₀ + t • center := by fun_prop
    have h0 : (1 - (0 : ℝ)) • x₀ + (0 : ℝ) • center = x₀ := by simp
    simpa [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.mp (htend (hV_open.mem_nhds hx₀V))
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let y : EuclideanSpace ℝ (Fin d) := (1 - t) • x₀ + t • center
  have hyV : y ∈ V := hδball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))
  let intS : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Ioo (lo i) (hi i)}
  have hintS_open : IsOpen intS := by
    have heq : intS =
        EuclideanSpace.equiv (Fin d) ℝ ⁻¹' (Set.univ.pi fun i ↦ Set.Ioo (lo i) (hi i)) := by
      ext x
      simp only [intS, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
        true_implies]
      rfl
    rw [heq]
    exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
      (EuclideanSpace.equiv (Fin d) ℝ).continuous
  have hy_intS : y ∈ intS := fun i ↦ by
    have hxi := hx₀ i
    have hci : lo i < center i ∧ center i < hi i := by
      change lo i < (lo i + hi i) / 2 ∧ (lo i + hi i) / 2 < hi i
      constructor <;> linarith [h i]
    have hyi : y i = (1 - t) * x₀ i + t * center i := by simp [y]
    rw [hyi]; constructor <;> nlinarith [hxi.1, hxi.2, hci.1, hci.2]
  have hinter_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (V ∩ intS) := by
    let _ := hvol
    exact (hV_open.inter hintS_open).measure_pos volume ⟨y, hyV, hy_intS⟩
  have hsub : V ∩ intS ⊆ Subtype.val '' (Subtype.val ⁻¹' V : Set (box lo hi)) := by
    intro z ⟨hzV, hzint⟩
    exact ⟨⟨z, fun i ↦ Set.Ioo_subset_Icc_self (hzint i)⟩, hzV, rfl⟩
  rw [Measure.comap_apply Subtype.val Subtype.coe_injective
    (fun _ hs ↦ hemb.measurableSet_image.mpr hs) volume hU.measurableSet]
  exact ne_of_gt (lt_of_lt_of_le hinter_pos (measure_mono hsub))

private lemma intervalLatentSet_eq_box (c : ℝ) :
    intervalLatentSet c = box (fun _ : Fin 1 ↦ c) (fun _ : Fin 1 ↦ 1) := by
  ext x
  simp only [mem_intervalLatentSet, box, Set.mem_ofPred_eq]
  exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩

/-! ### 2. Concrete Models and Standing Non-Vacuity Witnesses -/

/-- The stochastic block model (`main.tex:169-170`) on a singleton latent space `{0} ⊆ ℝ¹`. -/
noncomputable def sbmLatentSpace : LatentSpaceModel 1 where
  hd := le_rfl
  X := {(0 : EuclideanSpace ℝ (Fin 1))}
  hX_compact := isCompact_singleton
  hX_connected := isConnected_singleton
  μ := Measure.dirac ⟨(0 : EuclideanSpace ℝ (Fin 1)), Set.mem_singleton _⟩
  hμ_prob := Measure.dirac.isProbabilityMeasure
  hμ_openPos := ⟨fun U _ ⟨x, hx⟩ ↦ by
    have hU : U = Set.univ := Set.eq_univ_of_forall fun y ↦ by
      have hxy : x = y := Subtype.ext
        ((Set.mem_singleton_iff.mp x.2).trans (Set.mem_singleton_iff.mp y.2).symm)
      exact hxy ▸ hx
    simp [hU]⟩
  K _ _ := 1
  hK_meas := measurable_const
  hK_mem _ _ := ⟨zero_le_one, le_rfl⟩
  hK_symm _ _ := rfl
  hK_cont x := by simp only [sub_self, sq, mul_zero, integral_zero]; exact tendsto_const_nhds
  hK_pos _ := by simp

@[simp]
lemma sbmLatentSpace_X : sbmLatentSpace.X = {(0 : EuclideanSpace ℝ (Fin 1))} := by rfl

@[simp]
lemma sbmLatentSpace_K (x y : sbmLatentSpace.X) : sbmLatentSpace.K x y = 1 := by rfl

@[simp]
lemma sbmLatentSpace_μ_map :
    sbmLatentSpace.μ.map Subtype.val = Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) := by
  change Measure.map Subtype.val
    (Measure.dirac (⟨(0 : EuclideanSpace ℝ (Fin 1)), Set.mem_singleton _⟩ : sbmLatentSpace.X)) = _
  simp [Measure.map_dirac]

/-- Two-cluster stochastic block model (`main.tex:169-170`) with parameters `a, b ∈ [0, 1]`. -/
noncomputable def sbmModel (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hab_pos : 0 < a + b) (hab_ne : a - b ≠ 0) : TwoClusterModel 1 where
  toLatentSpaceModel := sbmLatentSpace
  a := a
  b := b
  ha := ha
  hb := hb
  hab_pos := hab_pos
  hab_ne := hab_ne

@[simp]
lemma sbmModel_a (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hab_pos : 0 < a + b) (hab_ne : a - b ≠ 0) :
    (sbmModel a b ha hb hab_pos hab_ne).a = a := by rfl

@[simp]
lemma sbmModel_b (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hab_pos : 0 < a + b) (hab_ne : a - b ≠ 0) :
    (sbmModel a b ha hb hab_pos hab_ne).b = b := by rfl

@[simp]
lemma sbmModel_toLatentSpaceModel (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab_pos : 0 < a + b) (hab_ne : a - b ≠ 0) :
    (sbmModel a b ha hb hab_pos hab_ne).toLatentSpaceModel = sbmLatentSpace := by rfl

/-- Normalized Lebesgue measure on `intervalLatentSet c = [c, 1] ⊆ ℝ¹` for `c < 1`. -/
noncomputable def intervalNormMeasure (c : ℝ) : Measure (intervalLatentSet c) :=
  (ENNReal.ofReal (1 - c))⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin 1))).comap Subtype.val

lemma intervalNormMeasure_def (c : ℝ) :
    intervalNormMeasure c =
      (ENNReal.ofReal (1 - c))⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin 1))).comap Subtype.val := by rfl

private lemma isProbabilityMeasure_intervalNormMeasure {c : ℝ} (hc1 : c < 1) :
    IsProbabilityMeasure (intervalNormMeasure c) := by
  refine ⟨?_⟩
  have heq := intervalLatentSet_eq_box c
  have hS_meas : MeasurableSet (intervalLatentSet c) := by
    rw [heq]; exact (isClosed_box (fun _ ↦ c) (fun _ ↦ 1)).measurableSet
  have hemb := MeasurableEmbedding.subtype_coe hS_meas
  rw [intervalNormMeasure_def, smul_apply, smul_eq_mul,
    Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ hs ↦ hemb.measurableSet_image.mpr hs) volume MeasurableSet.univ,
    Subtype.coe_image_univ, heq, volume_box]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hc1)).ne' ENNReal.ofReal_ne_top

private lemma isOpenPosMeasure_intervalNormMeasure {c : ℝ} (hc1 : c < 1) :
    (intervalNormMeasure c).IsOpenPosMeasure := by
  have hc0 : (ENNReal.ofReal (1 - c))⁻¹ ≠ 0 := by simp [ENNReal.ofReal_ne_top]
  have heq := intervalLatentSet_eq_box c
  have hop := isOpenPosMeasure_comap_box (lo := fun _ : Fin 1 ↦ c) (hi := fun _ : Fin 1 ↦ 1)
    (fun _ ↦ hc1)
  have hhop : ((volume : Measure (EuclideanSpace ℝ (Fin 1))).comap
      (Subtype.val : intervalLatentSet c → EuclideanSpace ℝ (Fin 1))).IsOpenPosMeasure := by
    refine ⟨fun U hU hUne ↦ ?_⟩
    let e : intervalLatentSet c ≃ₜ box (fun _ : Fin 1 ↦ c) (fun _ : Fin 1 ↦ 1) :=
      Homeomorph.setCongr heq
    have hne := hop.open_pos (e '' U) (e.isOpen_image.mpr hU) (hUne.image e)
    have himg : (Subtype.val '' (e '' U)) = Subtype.val '' U := by
      ext z
      constructor
      · rintro ⟨w, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨e a, ⟨a, ha, rfl⟩, rfl⟩
    have hmeas1 : MeasurableSet (intervalLatentSet c) := by
      rw [heq]; exact (isClosed_box (fun _ ↦ c) (fun _ ↦ 1)).measurableSet
    have hmeas2 : MeasurableSet (box (fun _ : Fin 1 ↦ c) (fun _ : Fin 1 ↦ 1)) :=
      (isClosed_box (fun _ ↦ c) (fun _ ↦ 1)).measurableSet
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hmeas2).measurableSet_image.mpr hs)
      volume (e.isOpen_image.mpr hU).measurableSet] at hne
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hmeas1).measurableSet_image.mpr hs)
      volume hU.measurableSet, ← himg]
    exact hne
  refine ⟨fun U hU hUne ↦ ?_⟩
  rw [intervalNormMeasure_def, smul_apply, smul_eq_mul]
  exact mul_ne_zero hc0 (hhop.open_pos U hU hUne)

/-- Degree-corrected SBM latent space (`main.tex:171`) on `[c, 1] ⊆ ℝ¹` with `0 < c < 1` and
kernel `K(x, y) = x₀ y₀`. -/
noncomputable def dcsbmLatentSpace (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) : LatentSpaceModel 1 where
  hd := le_rfl
  X := intervalLatentSet c
  hX_compact := by rw [intervalLatentSet_eq_box]; exact isCompact_box _ _
  hX_connected := by rw [intervalLatentSet_eq_box]; exact isConnected_box fun _ ↦ hc1.le
  μ := intervalNormMeasure c
  hμ_prob := isProbabilityMeasure_intervalNormMeasure hc1
  hμ_openPos := isOpenPosMeasure_intervalNormMeasure hc1
  K x y := x.1 0 * y.1 0
  hK_meas := by
    have hc1' : Continuous fun p : intervalLatentSet c × intervalLatentSet c ↦
        p.1.1 0 * p.2.1 0 :=
      (((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
        (continuous_subtype_val.comp continuous_fst)).mul
      (((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
        (continuous_subtype_val.comp continuous_snd))
    exact hc1'.measurable
  hK_mem x y := by
    have hx := mem_intervalLatentSet.mp x.2
    have hy := mem_intervalLatentSet.mp y.2
    exact ⟨mul_nonneg (le_trans hc0.le hx.1) (le_trans hc0.le hy.1),
      by nlinarith [hx.1, hx.2, hy.1, hy.2, hc0]⟩
  hK_symm _ _ := mul_comm _ _
  hK_cont x := by
    have : IsProbabilityMeasure (intervalNormMeasure c) :=
      isProbabilityMeasure_intervalNormMeasure hc1
    have hcont_y : Continuous fun y : intervalLatentSet c ↦ y.1 0 :=
      ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
        continuous_subtype_val
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (F := fun (x' y : intervalLatentSet c) ↦ (x.1 0 * y.1 0 - x'.1 0 * y.1 0) ^ 2)
        (f := fun _ ↦ (0 : ℝ))
        (Filter.Eventually.of_forall fun x' : intervalLatentSet c ↦
          (((continuous_const (y := x.1 0)).mul hcont_y).sub
            ((continuous_const (y := x'.1 0)).mul hcont_y)).pow 2
            |>.measurable.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x' : intervalLatentSet c ↦
          Filter.Eventually.of_forall fun y : intervalLatentSet c ↦ by
            have hx := mem_intervalLatentSet.mp x.2
            have hx' := mem_intervalLatentSet.mp x'.2
            have hy := mem_intervalLatentSet.mp y.2
            have h1 : x.1 0 * y.1 0 ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg (le_trans hc0.le hx.1) (le_trans hc0.le hy.1),
                by nlinarith [hx.1, hx.2, hy.1, hy.2, hc0]⟩
            have h2 : x'.1 0 * y.1 0 ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg (le_trans hc0.le hx'.1) (le_trans hc0.le hy.1),
                by nlinarith [hx'.1, hx'.2, hy.1, hy.2, hc0]⟩
            dsimp only
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            nlinarith [h1.1, h1.2, h2.1, h2.2])
        (integrable_const 1)
        (Filter.Eventually.of_forall fun y : intervalLatentSet c ↦ by
          have hcont_x : Continuous fun x' : intervalLatentSet c ↦
              (x.1 0 * y.1 0 - x'.1 0 * y.1 0) ^ 2 :=
            (continuous_const.sub (hcont_y.mul continuous_const)).pow 2
          simpa using (hcont_x.continuousAt (x := x)).tendsto)
  hK_pos x := by
    have : IsProbabilityMeasure (intervalNormMeasure c) :=
      isProbabilityMeasure_intervalNormMeasure hc1
    have : CompactSpace (intervalLatentSet c) :=
      isCompact_iff_compactSpace.mp (by rw [intervalLatentSet_eq_box]; exact isCompact_box _ _)
    have hle : ∀ y : intervalLatentSet c, c ^ 2 ≤ x.1 0 * y.1 0 := fun y ↦ by
      have hx := (mem_intervalLatentSet.mp x.2).1
      have hy := (mem_intervalLatentSet.mp y.2).1
      nlinarith [hc0.le]
    have hint : Integrable (fun y : intervalLatentSet c ↦ x.1 0 * y.1 0)
        (intervalNormMeasure c) :=
      (Continuous.integrable_of_hasCompactSupport
        (continuous_const.mul
          (((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous).comp
            continuous_subtype_val))
        (HasCompactSupport.of_compactSpace _))
    have hmono := integral_mono (integrable_const _) hint hle
    have hc2 : 0 < ∫ _ : intervalLatentSet c, c ^ 2 ∂(intervalNormMeasure c) := by
      simp [sq_pos_of_pos hc0]
    exact lt_of_lt_of_le hc2 hmono

/-- Degree-corrected two-cluster SBM (`main.tex:171`) on `[c, 1]` with `0 < c < 1`. -/
noncomputable def dcsbmModel (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (a b : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hab_pos : 0 < a + b) (hab_ne : a - b ≠ 0) : TwoClusterModel 1 where
  toLatentSpaceModel := dcsbmLatentSpace c hc0 hc1
  a := a
  b := b
  ha := ha
  hb := hb
  hab_pos := hab_pos
  hab_ne := hab_ne

@[simp]
lemma dcsbmLatentSpace_X (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    (dcsbmLatentSpace c hc0 hc1).X = intervalLatentSet c := by rfl

@[simp]
lemma dcsbmLatentSpace_K (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1)
    (x y : (dcsbmLatentSpace c hc0 hc1).X) :
    (dcsbmLatentSpace c hc0 hc1).K x y = x.1 0 * y.1 0 := by rfl

@[simp]
lemma dcsbmModel_a (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (a b : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hab_pos : 0 < a + b) (hab_ne : a - b ≠ 0) :
    (dcsbmModel c hc0 hc1 a b ha hb hab_pos hab_ne).a = a := by rfl

@[simp]
lemma dcsbmModel_b (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (a b : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hab_pos : 0 < a + b) (hab_ne : a - b ≠ 0) :
    (dcsbmModel c hc0 hc1 a b ha hb hab_pos hab_ne).b = b := by rfl

/-- Lebesgue probability measure on the unit cube `unitCube d = [0, 1]^d`. -/
noncomputable def unitCubeMeasure (d : ℕ) : Measure (unitCube d) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val

lemma unitCubeMeasure_def (d : ℕ) :
    unitCubeMeasure d = (volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val := by rfl

private lemma isProbabilityMeasure_unitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure d) := by
  refine ⟨?_⟩
  have hmeas : MeasurableSet (unitCube d) :=
    (isClosed_box (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)).measurableSet
  have hemb := MeasurableEmbedding.subtype_coe hmeas
  rw [unitCubeMeasure_def, Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ hs ↦ hemb.measurableSet_image.mpr hs) volume MeasurableSet.univ,
    Subtype.coe_image_univ, unitCube_def, volume_box]
  simp

private lemma isOpenPosMeasure_unitCubeMeasure (d : ℕ) :
    (unitCubeMeasure d).IsOpenPosMeasure :=
  isOpenPosMeasure_comap_box (lo := fun _ : Fin d ↦ (0 : ℝ)) (hi := fun _ ↦ 1)
    (fun _ ↦ zero_lt_one)

/-- Soft geometric latent space (`example: Geometric`, `main.tex:173-180`) on `[0, 1]^d` with
threshold kernel `K(x, y) = 1{‖x - y‖ ≤ R}` for `d ≥ 1` and `R > 0`. -/
noncomputable def softGeometricLatentSpace (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R) :
    LatentSpaceModel d where
  hd := hd
  X := unitCube d
  hX_compact := isCompact_box _ _
  hX_connected := isConnected_box fun _ ↦ zero_le_one
  μ := unitCubeMeasure d
  hμ_prob := isProbabilityMeasure_unitCubeMeasure d
  hμ_openPos := isOpenPosMeasure_unitCubeMeasure d
  K x y := if dist x y ≤ R then 1 else 0
  hK_meas := Measurable.ite
    (isClosed_le continuous_dist continuous_const).measurableSet measurable_const measurable_const
  hK_mem x y := by split_ifs <;> norm_num
  hK_symm x y := by simp only [dist_comm]
  hK_cont x := by
    have : IsProbabilityMeasure (unitCubeMeasure d) := isProbabilityMeasure_unitCubeMeasure d
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      ⟨⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun h0 ↦ by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) h0
        simp at h⟩⟩
    have hae_ne : ∀ᵐ y : unitCube d ∂(unitCubeMeasure d), dist x y ≠ R := by
      have hsub : {y : unitCube d | ¬ dist x y ≠ R} =
          Subtype.val ⁻¹' Metric.sphere (x : EuclideanSpace ℝ (Fin d)) R := by
        ext y
        change ¬ dist x.1 y.1 ≠ R ↔ dist y.1 x.1 = R
        rw [not_not, dist_comm]
      rw [ae_iff, hsub]
      have hemb := MeasurableEmbedding.subtype_coe
        (isClosed_box (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)).measurableSet
      have hmeas_sp : MeasurableSet
          (Subtype.val ⁻¹' Metric.sphere (x : EuclideanSpace ℝ (Fin d)) R : Set (unitCube d)) :=
        (Metric.isClosed_sphere.preimage continuous_subtype_val).measurableSet
      rw [unitCubeMeasure_def]
      refine le_antisymm ?_ zero_le
      calc ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val)
              (Subtype.val ⁻¹' Metric.sphere (x : EuclideanSpace ℝ (Fin d)) R)
          = volume (Subtype.val ''
              (Subtype.val ⁻¹' Metric.sphere (x : EuclideanSpace ℝ (Fin d)) R)) :=
            Measure.comap_apply Subtype.val Subtype.coe_injective
              (fun _ hs ↦ hemb.measurableSet_image.mpr hs) volume hmeas_sp
        _ ≤ volume (Metric.sphere (x : EuclideanSpace ℝ (Fin d)) R) :=
            measure_mono (Set.image_preimage_subset _ _)
        _ = 0 := Measure.addHaar_sphere volume (x : EuclideanSpace ℝ (Fin d)) R
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (F := fun (x' y : unitCube d) ↦
          ((if dist x y ≤ R then (1 : ℝ) else 0) -
            if dist x' y ≤ R then (1 : ℝ) else 0) ^ 2)
        (f := fun _ ↦ (0 : ℝ))
        (Filter.Eventually.of_forall fun x' : unitCube d ↦ by
          have hm (z : unitCube d) :
              Measurable fun y : unitCube d ↦ if dist z y ≤ R then (1 : ℝ) else 0 :=
            Measurable.ite (isClosed_le (continuous_const.dist continuous_id)
              continuous_const).measurableSet measurable_const measurable_const
          exact (((hm x).sub (hm x')).pow_const 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x' : unitCube d ↦
          Filter.Eventually.of_forall fun y : unitCube d ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            split_ifs <;> norm_num)
        (integrable_const 1)
        (by
          filter_upwards [hae_ne] with y hy
          rcases lt_or_gt_of_ne hy with hlt | hgt
          · have hev : ∀ᶠ x' : unitCube d in nhds x, dist x' y < R :=
              (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds hlt
            refine tendsto_const_nhds.congr' (hev.mono fun x' hx' ↦ ?_)
            simp [hlt.le, hx'.le]
          · have hev : ∀ᶠ x' : unitCube d in nhds x, R < dist x' y :=
              (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hgt
            refine tendsto_const_nhds.congr' (hev.mono fun x' hx' ↦ ?_)
            simp [not_le.mpr hgt, not_le.mpr hx'])
  hK_pos x := by
    have : IsProbabilityMeasure (unitCubeMeasure d) := isProbabilityMeasure_unitCubeMeasure d
    have hpos_op : (unitCubeMeasure d).IsOpenPosMeasure := isOpenPosMeasure_unitCubeMeasure d
    let U : Set (unitCube d) := Metric.ball x R
    have hU_open : IsOpen U := Metric.isOpen_ball
    have hU_pos : 0 < (unitCubeMeasure d).real U := ENNReal.toReal_pos
      (hpos_op.open_pos U hU_open ⟨x, Metric.mem_ball_self hR⟩) (measure_ne_top _ _)
    have hle : (fun y : unitCube d ↦ U.indicator (fun _ ↦ (1 : ℝ)) y) ≤
        (fun y : unitCube d ↦ if dist x y ≤ R then (1 : ℝ) else 0) := by
      intro y
      by_cases hy : y ∈ U
      · simp [U, hy, (Metric.mem_ball'.mp hy).le]
      · simp only [U, Set.indicator_of_notMem hy]; split_ifs <;> norm_num
    have hint_K : Integrable (fun y : unitCube d ↦ if dist x y ≤ R then (1 : ℝ) else 0)
        (unitCubeMeasure d) :=
      Integrable.of_bound
        ((Measurable.ite (isClosed_le (continuous_const.dist continuous_id)
          continuous_const).measurableSet measurable_const measurable_const).aestronglyMeasurable)
        1 (Filter.Eventually.of_forall fun y ↦ by split_ifs <;> norm_num)
    have hmono := integral_mono ((integrable_const 1).indicator hU_open.measurableSet) hint_K hle
    rw [integral_indicator_const (1 : ℝ) hU_open.measurableSet, smul_eq_mul, mul_one] at hmono
    exact lt_of_lt_of_le hU_pos hmono

@[simp]
lemma softGeometricLatentSpace_X (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R) :
    (softGeometricLatentSpace d hd R hR).X = unitCube d := by rfl

@[simp]
lemma softGeometricLatentSpace_K (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (x y : (softGeometricLatentSpace d hd R hR).X) :
    (softGeometricLatentSpace d hd R hR).K x y = if dist x y ≤ R then 1 else 0 := by rfl

@[simp]
lemma softGeometricLatentSpace_μ_map (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R) :
    (softGeometricLatentSpace d hd R hR).μ.map Subtype.val =
      (unitCubeMeasure d).map Subtype.val := by rfl

/-- Soft geometric block model (`example: Geometric`, `main.tex:173-180`) on `[0, 1]^d`. -/
noncomputable def softGeometricModel (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hab_pos : 0 < a + b) (hab_ne : a - b ≠ 0) : TwoClusterModel d where
  toLatentSpaceModel := softGeometricLatentSpace d hd R hR
  a := a
  b := b
  ha := ha
  hb := hb
  hab_pos := hab_pos
  hab_ne := hab_ne

@[simp]
lemma softGeometricModel_a (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R) (a b : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hab_pos : 0 < a + b) (hab_ne : a - b ≠ 0) :
    (softGeometricModel d hd R hR a b ha hb hab_pos hab_ne).a = a := by rfl

@[simp]
lemma softGeometricModel_b (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R) (a b : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hab_pos : 0 < a + b) (hab_ne : a - b ≠ 0) :
    (softGeometricModel d hd R hR a b ha hb hab_pos hab_ne).b = b := by rfl

@[simp]
lemma softGeometricModel_toLatentSpaceModel (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R) (a b : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hab_pos : 0 < a + b) (hab_ne : a - b ≠ 0) :
    (softGeometricModel d hd R hR a b ha hb hab_pos hab_ne).toLatentSpaceModel =
      softGeometricLatentSpace d hd R hR := by rfl

/-- Figure 1 instantiation (`fig:01`, `main.tex:185`): `d = 2`, `R = 1/(2π)`, `a = 3/4`,
`b = 1/5`. -/
noncomputable def fig01Model : TwoClusterModel 2 :=
  softGeometricModel 2 (by omega) (1 / (2 * Real.pi)) (by positivity) (3 / 4) (1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem nonvacuity_twoClusterModel : Nonempty (TwoClusterModel 2) := ⟨fig01Model⟩

/-- Concrete repaired 3-cluster model satisfying `HasNonProportionalRows` on `[0, 1]^2`. -/
noncomputable def repairedThreeClusterModel : MultiClusterModel 2 3 where
  toLatentSpaceModel :=
    softGeometricLatentSpace 2 (by omega) (1 / (2 * Real.pi)) (by positivity)
  hk := by omega
  P := !![(3 / 4 : ℝ), 1 / 5, 1 / 10; 1 / 5, 3 / 4, 1 / 5; 1 / 10, 1 / 5, 3 / 4]
  hP_symm := by ext i j; fin_cases i <;> fin_cases j <;> simp
  hP_mem i j := by fin_cases i <;> fin_cases j <;> norm_num
  q := ![1 / 3, 1 / 3, 1 / 3]
  hq_pos i := by fin_cases i <;> norm_num
  hq_sum := by simp [Fin.sum_univ_three]; norm_num

@[simp]
lemma repairedThreeClusterModel_P :
    repairedThreeClusterModel.P =
      !![(3 / 4 : ℝ), 1 / 5, 1 / 10; 1 / 5, 3 / 4, 1 / 5; 1 / 10, 1 / 5, 3 / 4] := by rfl

theorem repairedThreeClusterModel_hasNonProportionalRows :
    HasNonProportionalRows repairedThreeClusterModel.P := by
  rw [hasNonProportionalRows_iff]
  intro s t hst c hc heq
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  simp only [Pi.smul_apply, smul_eq_mul, repairedThreeClusterModel_P] at h0 h1 h2
  fin_cases s <;> fin_cases t <;> simp at hst h0 h1 h2 <;> nlinarith

theorem nonvacuity_multiClusterModel_repaired :
    ∃ M : MultiClusterModel 2 3, HasNonProportionalRows M.P :=
  ⟨repairedThreeClusterModel, repairedThreeClusterModel_hasNonProportionalRows⟩

theorem exists_isDBSPECOutput_condExpAdj {d k n : ℕ} (M : MultiClusterModel d k) (ρ : ℝ)
    (z : Fin n → M.X × Fin k) (Λ : Set ℝ) {ε : ℝ} (hε : 0 ≤ ε) (minPts : ℝ) :
    ∃ P : DBSCANPartition (Fin n),
      IsDBSPECOutput (condExpAdj M ρ z) (condExpAdj_isSymm M ρ z) Λ ε minPts P :=
  exists_isDBSPECOutput _ _ Λ ε minPts hε

end Papers.arxiv_2608_11321
