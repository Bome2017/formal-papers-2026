module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Zhou, "Spectrality of convolution and
   product measures: a block decomposition approach", arXiv:2610.33987,
   https://arxiv.org/abs/2610.33987. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_33987/README.md.
-/

public import Papers.arxiv_2610_33987.ConvolutionApps
public import Papers.arxiv_2610_33987.ProductMeasures

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Converse Failure Remark for Unit-Cube Convolutions

Formalizes the remark following Theorem 2.8 (lines 777–784) of Ting Zhou, *Spectrality of
convolution and product measures: a block decomposition approach* (`arXiv:2610.33987`): for every
$d \ge 1$, the unit-cube probability measure $\nu = L_{[0,1]^d}$ is spectral, whereas
$L_{[0,1]^d} * \nu = \tau^{\times d}$ (with $\tau = L_{[0,1]} * L_{[0,1]}$) is not spectral.

## Main declarations

* `Papers.arxiv_2610_33987.rem_thm2_8_converse_fails`: for every $d \ge 1$,
  $L_{[0,1]^d}$ is spectral while $L_{[0,1]^d} * L_{[0,1]^d}$ is not spectral.

## Source correspondence

* Source: `Spectrality_of_convolution_and_product_measures_a_block_decomposition_approach.tex`
  * Remark after Theorem 2.8 (lines 777–784): `rem_thm2_8_converse_fails`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped Convolution ENNReal InnerProductSpace RealInnerProductSpace ComplexConjugate Pointwise

namespace Papers.arxiv_2610_33987

section RemarkTheorem28

private noncomputable def coordIsoEquiv {n₁ n₂ : ℕ} (σ : Fin n₁ ≃ Fin n₂) :
    EuclideanSpace ℝ (Fin n₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n₂) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ x (σ.symm j))
      invFun := fun y ↦ WithLp.toLp 2 (fun i ↦ y (σ i))
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext j; simp
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun c x ↦ by ext j; simp }
  norm_map' := fun x ↦ by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl

@[simp] private lemma coordIsoEquiv_apply {n₁ n₂ : ℕ} (σ : Fin n₁ ≃ Fin n₂)
    (x : EuclideanSpace ℝ (Fin n₁)) (j : Fin n₂) :
    coordIsoEquiv σ x j = x (σ.symm j) := rfl

private lemma isSpectralMeasure_of_linearIsometryEquiv_map {d₁ d₂ : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d₁))) [IsProbabilityMeasure μ]
    (e : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (h : IsSpectralMeasure (μ.map e)) : IsSpectralMeasure μ := by
  have : IsProbabilityMeasure (μ.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr inferInstance
  obtain ⟨Λ, hΛ⟩ := h
  refine ⟨e ⁻¹' Λ, (lem2_2_ii μ (e ⁻¹' Λ)).mpr fun ξ ↦ ?_⟩
  have h1 := ((lem2_2_ii (μ.map e) Λ).mp hΛ) (e ξ)
  let e_set : (e ⁻¹' Λ : Set (EuclideanSpace ℝ (Fin d₁))) ≃ Λ :=
    ⟨fun x ↦ ⟨e x.1, x.2⟩, fun y ↦ ⟨e.symm y.1, by simp [y.2]⟩,
     fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
     fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩
  rw [spectralSum_def] at h1
  rw [spectralSum_def, ← h1, ← Equiv.tsum_eq e_set]
  refine tsum_congr fun x ↦ ?_
  dsimp only [e_set]
  change ‖fourierMeasure μ (ξ + x.1)‖ ^ 2 = ‖fourierMeasure (μ.map e) (e ξ + e x.1)‖ ^ 2
  have harg : e ξ + e x.1 = e (ξ + x.1) := (map_add e ξ x.1).symm
  rw [harg]
  conv_rhs =>
    rw [fourierMeasure_def,
      integral_map e.continuous.measurable.aemeasurable (measurable_expChar _).aestronglyMeasurable]
  rw [fourierMeasure_def]
  congr 3; ext y
  simp only [expChar_def, LinearIsometryEquiv.inner_map_map]

private lemma mem_support_restrict_unitCube_one (x : EuclideanSpace ℝ (Fin 1))
    (hx : x ∈ unitCubeIcc 1) :
    x ∈ ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1)).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V, hVU, hVopen, hVx⟩ := mem_nhds_iff.mp hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVopen x hVx
  have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1 := by
    rw [unitCubeIcc_def] at hx; exact hx 0
  let r : ℝ := min (ε / 2) (1 / 4)
  have hr : 0 < r := lt_min (half_pos hε) (by norm_num)
  let z : EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 (fun _ ↦ if x 0 ≤ 1 / 2 then x 0 + r else x 0 - r)
  have hz_dist : dist z x ≤ r := by
    rw [EuclideanSpace.dist_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.dist_eq, Real.sqrt_sq (abs_nonneg _)]
    dsimp only [z]
    split_ifs <;> simp [abs_of_pos hr]
  have hball_sub : Metric.ball z r ⊆ U ∩ unitCubeIcc 1 := by
    intro y hy
    rw [Metric.mem_ball] at hy
    have hyx : dist y x < ε := by
      have hle : r + r ≤ ε := by linarith [min_le_left (ε / 2) (1 / 4)]
      linarith [dist_triangle y z x]
    have hy0 : |y 0 - z 0| < r := by
      rw [EuclideanSpace.dist_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Real.dist_eq, Real.sqrt_sq (abs_nonneg _)] at hy
      exact hy
    refine ⟨hVU (hball hyx), ?_⟩
    rw [unitCubeIcc_def]
    intro i
    fin_cases i
    change y 0 ∈ Icc 0 1
    rw [abs_lt] at hy0
    have hr4 : r ≤ 1 / 4 := min_le_right _ _
    dsimp only [z] at hy0
    split_ifs at hy0 with hx_half
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  rw [Measure.restrict_apply' (measurableSet_unitCubeIcc 1)]
  exact (Metric.measure_ball_pos volume z hr).trans_le (measure_mono hball_sub)

private lemma not_isSpectralMeasure_unitCube_one_conv_self :
    ¬ IsSpectralMeasure
      (((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1)) ∗
        ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1))) := by
  intro hspec
  obtain ⟨_, a, ha⟩ := (cor2_7 (volume.restrict (unitCubeIcc 1))).1.mp hspec
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitCubeIcc 1 := by
    rw [unitCubeIcc_def]; intro i; simp
  let half : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  have hhalf : half ∈ unitCubeIcc 1 := by
    rw [unitCubeIcc_def]; intro i; simp [half]; norm_num
  have h0a : -a + (0 : EuclideanSpace ℝ (Fin 1)) ∈ zLattice 1 :=
    Set.mem_vadd_set_iff_neg_vadd_mem.mp (ha (mem_support_restrict_unitCube_one 0 h0))
  have hha : -a + half ∈ zLattice 1 :=
    Set.mem_vadd_set_iff_neg_vadd_mem.mp (ha (mem_support_restrict_unitCube_one half hhalf))
  have hdiff : half ∈ zLattice 1 := by
    have heq : half = (-a + half) - (-a + 0) := by abel
    rw [heq]; exact (zLattice 1).sub_mem hha h0a
  obtain ⟨k, hk⟩ := hdiff
  have hk0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hk
  simp only [zLatticeVec_apply, half] at hk0
  have : (2 * k 0 : ℤ) = 1 := by exact_mod_cast (by linarith : 2 * (k 0 : ℝ) = 1)
  omega

private lemma fourierZeroSet_unitCube_one_conv_self :
    fourierZeroSet
        (((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1)) ∗
          ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1))) ∪ {0} =
      (zLattice 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
  let μ₁ := (volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1)
  have hzero : fourierZeroSet (μ₁ ∗ μ₁) = fourierZeroSet μ₁ := by
    ext ξ
    rw [mem_fourierZeroSet_iff, mem_fourierZeroSet_iff, fourierMeasure_conv, mul_self_eq_zero]
  rw [hzero]
  dsimp only [μ₁]
  ext ξ
  simp only [Set.mem_union, mem_fourierZeroSet_iff, Set.mem_singleton_iff, zLattice_def]
  rw [← volume_restrict_unitCubeIco_eq 1, unitCubeIco_def,
    fourierMeasure_restrict_pi_Ico (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ zero_le_one),
    Fin.prod_univ_one]
  by_cases hξ0 : ξ = 0
  · subst hξ0
    simp only [or_true, true_iff]
    exact ⟨0, by ext i; simp⟩
  · have hξ0' : ξ 0 ≠ 0 := fun h ↦ hξ0 (by ext i; fin_cases i; exact h)
    simp only [hξ0, or_false]
    have h1 : (∫ t in (0 : ℝ)..1, Complex.exp (-↑(2 * Real.pi * ξ 0 * t) * Complex.I)) = 0 ↔
        ∃ k : ℤ, k ≠ 0 ∧ ξ 0 = (k : ℝ) := by
      have hcongr_int :
          (fun t : ℝ ↦ Complex.exp (-↑(2 * Real.pi * ξ 0 * t) * Complex.I)) =
            fun t : ℝ ↦ Complex.exp (-2 * (Real.pi : ℂ) * (ξ 0 : ℂ) * Complex.I * (t : ℂ)) := by
        ext t; congr 1; push_cast; ring
      rw [hcongr_int]
      have hint := integral_exp_mul_complex (a := (0 : ℝ)) (b := 1)
        (c := -2 * (Real.pi : ℂ) * (ξ 0 : ℂ) * Complex.I) (by
          simp [Real.pi_ne_zero, hξ0', Complex.I_ne_zero])
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one,
        mul_one] at hint
      rw [hint, div_eq_zero_iff]
      refine ⟨fun h ↦ ?_, ?_⟩
      · rcases h with hnum | hden
        · rw [sub_eq_zero, Complex.exp_eq_one_iff] at hnum
          obtain ⟨m, hm⟩ := hnum
          have hreal : -(ξ 0) = (m : ℝ) := by
            have him := congrArg Complex.im hm
            norm_num at him
            have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
            exact mul_left_cancel₀ hpi (by linarith)
          refine ⟨-m, ?_, by push_cast; linarith⟩
          intro hm0
          apply hξ0'
          have hm0' : m = 0 := neg_eq_zero.mp hm0
          subst hm0'
          simp only [Int.cast_zero, neg_eq_zero] at hreal
          exact hreal
        · exfalso; simp [Real.pi_ne_zero, hξ0', Complex.I_ne_zero] at hden
      · rintro ⟨k, _, hk⟩
        left
        rw [hk, sub_eq_zero]
        have harg : -2 * (Real.pi : ℂ) * ((k : ℝ) : ℂ) * Complex.I =
            ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, _, hk⟩; refine ⟨fun _ ↦ k, ?_⟩; ext i; fin_cases i; simp [zLatticeVec_apply, hk]
    · rintro ⟨k, hk⟩
      have hk0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hk
      simp only [zLatticeVec_apply] at hk0
      exact ⟨k 0, fun h0 ↦ hξ0' (by rw [← hk0, h0, Int.cast_zero]), hk0.symm⟩

private lemma fourierMeasure_unitCube_succ_eq (k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (1 + (k + 1)))) :
    fourierMeasure ((volume : Measure (EuclideanSpace ℝ (Fin (1 + (k + 1))))).restrict
      (unitCubeIcc (1 + (k + 1)))) ξ =
    fourierMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1))
      ((prodEuclideanEquiv 1 (k + 1)).symm ξ).1 *
    fourierMeasure ((volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).restrict
      (unitCubeIcc (k + 1)))
      ((prodEuclideanEquiv 1 (k + 1)).symm ξ).2 := by
  have h1 : ∀ (d : ℕ) (η : EuclideanSpace ℝ (Fin d)),
      fourierMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIcc d)) η =
      ∏ j : Fin d,
        ∫ t in (0 : ℝ)..1, Complex.exp (-↑(2 * Real.pi * η j * t) * Complex.I) := fun d η ↦ by
    rw [← volume_restrict_unitCubeIco_eq d, unitCubeIco_def,
      fourierMeasure_restrict_pi_Ico (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ zero_le_one)]
  rw [h1 (1 + (k + 1)), h1 1, h1 (k + 1), Fin.prod_univ_add, Fin.prod_univ_one]
  congr 1
  · rw [Fin.prod_univ_one]
    congr 1
    have h0 : ξ (Fin.castAdd (k + 1) 0) = ((prodEuclideanEquiv 1 (k + 1)).symm ξ).1 0 := by
      have hsymm := (prodEuclideanEquiv 1 (k + 1)).apply_symm_apply ξ
      have h0' := congrArg (fun x : EuclideanSpace ℝ (Fin (1 + (k + 1))) ↦
        x (Fin.castAdd (k + 1) 0)) hsymm
      rw [prodEuclideanEquiv_apply_castAdd] at h0'
      exact h0'.symm
    rw [h0]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : ξ (Fin.natAdd 1 j) = ((prodEuclideanEquiv 1 (k + 1)).symm ξ).2 j := by
      have hsymm := (prodEuclideanEquiv 1 (k + 1)).apply_symm_apply ξ
      have hj' := congrArg (fun x : EuclideanSpace ℝ (Fin (1 + (k + 1))) ↦
        x (Fin.natAdd 1 j)) hsymm
      rw [prodEuclideanEquiv_apply_natAdd] at hj'
      exact hj'.symm
    rw [hj]

/-- **Remark after Theorem 2.8 (lines 777–784)**: For every positive integer $d = k + 1 \ge 1$,
the unit-cube probability measure $L_{[0,1]^d}$ is spectral, whereas its self-convolution
$L_{[0,1]^d} * L_{[0,1]^d}$ is not spectral. -/
theorem rem_thm2_8_converse_fails (k : ℕ) :
    IsSpectralMeasure
        ((volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).restrict (unitCubeIcc (k + 1))) ∧
      ¬ IsSpectralMeasure
        (((volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).restrict (unitCubeIcc (k + 1))) ∗
          ((volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).restrict
            (unitCubeIcc (k + 1)))) := by
  refine ⟨⟨_, isSpectralPair_restrict_unitCube (k + 1)⟩, ?_⟩
  induction k with
  | zero => exact not_isSpectralMeasure_unitCube_one_conv_self
  | succ k ih =>
    intro hspec
    let τ := ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1)) ∗
      ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1))
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).restrict (unitCubeIcc (k + 1))
    let μ' := (volume : Measure (EuclideanSpace ℝ (Fin (k + 2)))).restrict (unitCubeIcc (k + 2))
    let σ : Fin (1 + (k + 1)) ≃ Fin (k + 2) := finCongr (by omega)
    let e := coordIsoEquiv σ
    have hprod_eq :
        ((τ.prod (μ ∗ μ)).map (prodEuclideanEquiv 1 (k + 1))).map e = μ' ∗ μ' := by
      have : IsProbabilityMeasure
          (((τ.prod (μ ∗ μ)).map (prodEuclideanEquiv 1 (k + 1))).map e) :=
        (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr
          ((Measure.isProbabilityMeasure_map_iff
            (prodEuclideanEquiv 1 (k + 1)).continuous.measurable.aemeasurable).mpr inferInstance)
      apply Measure.ext_of_fourierMeasure
      ext ξ_tot
      obtain ⟨ξ, rfl⟩ := e.surjective ξ_tot
      have he_four : fourierMeasure
          (((τ.prod (μ ∗ μ)).map (prodEuclideanEquiv 1 (k + 1))).map e) (e ξ) =
          fourierMeasure ((τ.prod (μ ∗ μ)).map (prodEuclideanEquiv 1 (k + 1))) ξ := by
        rw [fourierMeasure_def,
          integral_map e.continuous.measurable.aemeasurable
            (measurable_expChar _).aestronglyMeasurable,
          fourierMeasure_def]
        congr 1; ext x; simp [expChar_def, LinearIsometryEquiv.inner_map_map]
      obtain ⟨⟨ξ₁, ξ₂⟩, hξ⟩ := (prodEuclideanEquiv 1 (k + 1)).surjective ξ
      subst hξ
      rw [he_four, fourierMeasure_map_prodEuclideanEquiv_prod,
        fourierMeasure_conv, fourierMeasure_conv, fourierMeasure_conv]
      have hμ'_eq : fourierMeasure μ' (e (prodEuclideanEquiv 1 (k + 1) (ξ₁, ξ₂))) =
          fourierMeasure
            ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1)) ξ₁ *
          fourierMeasure μ ξ₂ := by
        have hmap : μ' =
            ((volume : Measure (EuclideanSpace ℝ (Fin (1 + (k + 1))))).restrict
              (unitCubeIcc (1 + (k + 1)))).map e := by
          apply Measure.ext_of_fourierMeasure
          ext η_tot
          obtain ⟨η, rfl⟩ := e.surjective η_tot
          rw [fourierMeasure_def, fourierMeasure_def,
            integral_map e.continuous.measurable.aemeasurable
              (measurable_expChar _).aestronglyMeasurable]
          have hcongr : (fun x ↦ expChar (e η) (e x)) = expChar η := by
            ext x; simp [expChar_def, LinearIsometryEquiv.inner_map_map]
          dsimp only [μ']
          rw [hcongr]
          conv_rhs =>
            rw [← fourierMeasure_def,
              ← volume_restrict_unitCubeIco_eq (1 + (k + 1)), unitCubeIco_def,
              fourierMeasure_restrict_pi_Ico (fun _ : Fin (1 + (k + 1)) ↦ (0 : ℝ)) (fun _ ↦ 1)
                (fun _ ↦ zero_le_one)]
          rw [← fourierMeasure_def, ← volume_restrict_unitCubeIco_eq (k + 2), unitCubeIco_def,
            fourierMeasure_restrict_pi_Ico (fun _ : Fin (k + 2) ↦ (0 : ℝ)) (fun _ ↦ 1)
              (fun _ ↦ zero_le_one)]
          refine (Fintype.prod_equiv σ _ _ fun i ↦ ?_).symm
          have hcoord : e η (σ i) = η i := by simp [e]
          rw [hcoord]
        rw [hmap, fourierMeasure_def,
          integral_map e.continuous.measurable.aemeasurable
            (measurable_expChar _).aestronglyMeasurable]
        have hcongr : (fun x ↦ expChar (e (prodEuclideanEquiv 1 (k + 1) (ξ₁, ξ₂))) (e x)) =
            expChar (prodEuclideanEquiv 1 (k + 1) (ξ₁, ξ₂)) := by
          ext x; simp [expChar_def, LinearIsometryEquiv.inner_map_map]
        rw [hcongr, ← fourierMeasure_def, fourierMeasure_unitCube_succ_eq]
        simp [μ]
      rw [hμ'_eq]
      ring
    rw [← hprod_eq] at hspec
    have hprod_spec : IsSpectralMeasure ((τ.prod (μ ∗ μ)).map (prodEuclideanEquiv 1 (k + 1))) :=
      isSpectralMeasure_of_linearIsometryEquiv_map _ e hspec
    have hτ_spec : IsSpectralMeasure τ :=
      ⟨_, ((thm2_10 τ (μ ∗ μ) (zLattice 1)
        fourierZeroSet_unitCube_one_conv_self).1.mp hprod_spec).1⟩
    exact not_isSpectralMeasure_unitCube_one_conv_self hτ_spec

end RemarkTheorem28

end Papers.arxiv_2610_33987
