module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "The
   Liouville property for entire local minimizers from the space $BV_{\mathrm{loc}}(\R^2,\R^N)$
   of variational integrals with linear growth", arXiv:2610.14321,
   https://arxiv.org/abs/2610.14321. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.14321/README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2610_14321.Functional

import PaperLib.Analysis.BoundedDeformation.Operations
import PaperLib.Analysis.BoundedVariation.TruncationLebesgue
import Papers.arxiv_2610_14321.MeasureHelpers
import TauCeti.Analysis.BoundedVariation.LebesgueDecomposition
import TauCeti.Analysis.BoundedVariation.PolarDecomposition
import TauCeti.Analysis.BoundedVariation.Space
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Scalar `BV` / `TauCeti` Stampacchia Bridge and Vector-Measure Helpers

This module connects the `Matrix (Fin 2) (Fin 1) ℝ`-valued `acGrad` density of a scalar
`MemBVVec Ω u` to `TauCeti`'s scalar `acDerivativeDensity`, imports `TauCeti`'s Stampacchia
level-set and band-truncation identities (`ae_acGrad_fin_one_eq_zero_of_eq`,
`acGrad_fin_one_max_min_const_ae`), and collects finite-sum and density-variation helpers for the
proof of Theorem 3.1 of Bildhauer–Fuchs (`arXiv:2610.14321`).

## Main declarations

* `Papers.«arxiv-2610.14321».ae_acGrad_fin_one_eq_zero_of_eq`: Stampacchia vanishing of
  `acGrad Ω u` on level sets `u x 0 = t`.
* `Papers.«arxiv-2610.14321».acGrad_fin_one_max_min_const_ae`: `acGrad` of a scalar band
  truncation `max (min (u x 0) t₂) t₁ - t₁`.
* `Papers.«arxiv-2610.14321».variation_withDensityᵥ_smul_polar_le`: total variation bound for
  `[0, 1]`-weighted polar vector measures.

## Source correspondence

Read against `main.tex`: Section `3`, Theorem `3.1` (lines
180–198).
-/

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2610_14321

section ScalarAcBridge

private noncomputable def colZeroCLM :
    Matrix (Fin 2) (Fin 1) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ M j 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma integrable_testFun_signed {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (σ : SignedMeasure Ω) (φ : 𝓓(Ω, ℝ)) : σ.Integrable (fun x : Ω ↦ φ x) := by
  obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  exact Integrable.of_bound
    (φ.continuous.comp continuous_subtype_val).stronglyMeasurable.aestronglyMeasurable
    C (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hC x.1)

private lemma abs_matrix_entry_le_norm_local {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin m) (k : Fin n) : |M j k| ≤ ‖M‖ := by
  have hnonneg : 0 ≤ ∑ i : Fin m, ∑ j' : Fin n, |M i j'| ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : (M j k) ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.norm_eq_abs, Real.rpow_two]
    refine le_trans ?_ (Real.sq_sqrt hnonneg).ge
    simp only [sq_abs]
    exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  exact (abs_le_of_sq_le_sq' (by simpa only [sq_abs] using hsq) (norm_nonneg M)).2

private lemma integrable_coe_volumeΩ_local {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → E}
    (hg : IntegrableOn g Ω volume) :
    Integrable (fun x : Ω ↦ g x.1) (MeasureTheory.volumeΩ Ω) := by
  have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
    MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  rw [IntegrableOn, ← MeasureTheory.map_subtype_val_volumeΩ Ω] at hg
  exact hincl.integrable_map_iff.1 hg

private lemma acGrad_fin_one_ae_eq_acDerivativeDensity
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : MeasureTheory.MemBVVec Ω u) :
    ∀ᵐ x : Ω ∂MeasureTheory.volumeΩ Ω, ∀ j : Fin 2,
      acGrad Ω u x.1 j 0 =
        TauCeti.acDerivativeDensity volume Ω (fun y ↦ u y 0)
          (Measure.comap Subtype.val volume) x j := by
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ u y 0
  have hu₀ : TauCeti.MemBV volume Ω u₀ := (memBVVec_fin_one_iff_memBV Ω u).1 hu
  let μΩ : Measure Ω := MeasureTheory.volumeΩ Ω
  let g : Ω → EuclideanSpace ℝ (Fin 2) := fun x ↦ colZeroCLM (acGrad Ω u x.1)
  let τ : Ω → EuclideanSpace ℝ (Fin 2) := fun x ↦ colZeroCLM (singularPolar Ω u x)
  have hg_int : Integrable g μΩ :=
    colZeroCLM.integrable_comp (integrable_coe_volumeΩ_local (integrableOn_acGrad Ω u))
  have hτ_int : Integrable τ (singularGradVar Ω u) :=
    colZeroCLM.integrable_comp (integrable_singularPolar Ω u)
  have hfin : ∀ K, IsCompact K → K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ U : Opens (EuclideanSpace ℝ (Fin 2)),
        K ⊆ (U : Set (EuclideanSpace ℝ (Fin 2))) ∧
        TauCeti.totalVariationOn volume U u₀ ≠ ⊤ :=
    fun _ _ hK ↦ ⟨Ω, hK, hu₀.totalVariationOn_lt_top.ne⟩
  have hibp : ∀ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2)),
      ∫ x, TestFunction.divergenceCLM φ x * u₀ x =
        -(∫ x : Ω, ⟪φ x, g x⟫_ℝ ∂μΩ) -
          ∫ x : Ω, ⟪φ x, τ x⟫_ℝ ∂(singularGradVar Ω u) := by
    intro φ
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let φj : Fin 2 → 𝓓(Ω, ℝ) := fun j ↦
      TestFunction.postcompCLM (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) φ
    let ψj : Fin 2 → TestFunction Ω ℝ 1 := fun j ↦
      ⟨φj j, (φj j).contDiff.of_le (by simp), (φj j).hasCompactSupport, (φj j).tsupport_subset⟩
    have hφj_apply : ∀ j x, φj j x = φ x j := fun j x ↦ by
      simp [φj, EuclideanSpace.inner_single_left]
    have hdiv_eq : ∀ x, TestFunction.divergenceCLM φ x =
        ∑ j : Fin 2, lineDeriv ℝ (⇑(ψj j)) x (EuclideanSpace.single j 1) := by
      intro x
      rw [TestFunction.divergenceCLM_apply_eq_sum b.toBasis φ x]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hbj : b.toBasis j = EuclideanSpace.single j (1 : ℝ) :=
        EuclideanSpace.basisFun_apply (Fin 2) ℝ j
      rw [hbj]
      congr 1
      ext y
      exact (hφj_apply j y).symm
    obtain ⟨hu_int, hu_dist⟩ := MeasureTheory.hasDistributionalDeriv_def.1 hu.hasDistributionalDeriv
    have hint_j : ∀ j : Fin 2,
        Integrable (fun x ↦ u x 0 * lineDeriv ℝ (⇑(ψj j)) x (EuclideanSpace.single j 1))
          volume := by
      intro j
      have hsupp : Function.support
          (fun x ↦ u x 0 * lineDeriv ℝ (⇑(ψj j)) x (EuclideanSpace.single j 1)) ⊆ Ω := by
        intro x hx
        by_contra hnot
        have hzero : lineDeriv ℝ (⇑(ψj j)) x (EuclideanSpace.single j 1) = 0 :=
          TauCeti.lineDeriv_of_notMem_tsupport (v := EuclideanSpace.single j 1) fun hm ↦
            hnot ((ψj j).tsupport_subset hm)
        exact hx (by simp [hzero])
      refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
      have hline : ∀ x, lineDeriv ℝ (⇑(ψj j)) x (EuclideanSpace.single j 1) =
          fderiv ℝ (⇑(ψj j)) x (EuclideanSpace.single j 1) :=
        fun x ↦ ((ψj j).contDiff.differentiable one_ne_zero x).lineDeriv_eq_fderiv
      simp_rw [hline]
      have hcont : Continuous (fun x ↦ fderiv ℝ (⇑(ψj j)) x (EuclideanSpace.single j 1)) :=
        ((ψj j).contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
      obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support
        (((ψj j).hasCompactSupport.fderiv ℝ).comp_left
          (g := fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
            L (EuclideanSpace.single j (1 : ℝ)))
          (zero_apply (EuclideanSpace.single j (1 : ℝ))))
      have hu0_int : IntegrableOn u₀ Ω volume :=
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).integrable_comp
          hu_int
      exact (hu0_int.bdd_mul hcont.aestronglyMeasurable (ae_of_all _ hC)).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hlhs : ∫ x, TestFunction.divergenceCLM φ x * u₀ x =
        ∑ j : Fin 2, ∫ x in Ω, u x 0 * lineDeriv ℝ (⇑(ψj j)) x (EuclideanSpace.single j 1) := by
      have hpt : (fun x ↦ TestFunction.divergenceCLM φ x * u₀ x) =
          fun x ↦ ∑ j : Fin 2, u x 0 * lineDeriv ℝ (⇑(ψj j)) x (EuclideanSpace.single j 1) := by
        ext x
        rw [hdiv_eq x, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hpt, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      have hzero : lineDeriv ℝ (⇑(ψj j)) x (EuclideanSpace.single j 1) = 0 :=
        TauCeti.lineDeriv_of_notMem_tsupport (v := EuclideanSpace.single j 1) fun hm ↦
          hx ((ψj j).tsupport_subset hm)
      simp [hzero]
    have hac_int_vol : Integrable (fun x : Ω ↦ acGrad Ω u x.1) μΩ :=
      integrable_coe_volumeΩ_local (integrableOn_acGrad Ω u)
    have hpol_int_var : Integrable (singularPolar Ω u) (singularGradVar Ω u) :=
      integrable_singularPolar Ω u
    have hterm : ∀ j : Fin 2,
        ∫ x in Ω, u x 0 * lineDeriv ℝ (⇑(ψj j)) x (EuclideanSpace.single j 1) =
          -((∫ x : Ω, φ x.1 j * acGrad Ω u x.1 j 0 ∂μΩ) +
            ∫ x : Ω, φ x.1 j * singularPolar Ω u x j 0 ∂(singularGradVar Ω u)) := by
      intro j
      rw [hu_dist (ψj j) 0 j]
      congr 1
      have hgm_entry : (MeasureTheory.distributionalDeriv Ω u).matrixEntry 0 j =
          μΩ.withDensityᵥ (fun x : Ω ↦ acGrad Ω u x.1 j 0) +
            (singularGradVar Ω u).withDensityᵥ (fun x : Ω ↦ singularPolar Ω u x j 0) := by
        have h1 : (MeasureTheory.distributionalDeriv Ω u).matrixEntry 0 j =
            (gradMeasure Ω u).matrixEntry j 0 := by
          rw [gradMeasure_def, VectorMeasure.matrixEntry_matrixTranspose]
        rw [h1, gradMeasure_eq_add Ω u, VectorMeasure.matrixEntry_add,
          singularGrad_eq_withDensityᵥ Ω u]
        congr 1
        · exact VectorMeasure.matrixEntry_withDensityᵥ hac_int_vol j 0
        · exact VectorMeasure.matrixEntry_withDensityᵥ hpol_int_var j 0
      have hac_j : Integrable (fun x : Ω ↦ acGrad Ω u x.1 j 0) μΩ :=
        hac_int_vol.norm.mono'
          ((measurable_acGrad Ω u).comp measurable_subtype_coe).eval_matrix.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs]; exact abs_matrix_entry_le_norm_local _ j 0)
      have hpol_j : Integrable (fun x : Ω ↦ singularPolar Ω u x j 0) (singularGradVar Ω u) :=
        hpol_int_var.norm.mono'
          (measurable_singularPolar Ω u).eval_matrix.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs]; exact abs_matrix_entry_le_norm_local _ j 0)
      have hi1 : (μΩ.withDensityᵥ (fun x : Ω ↦ acGrad Ω u x.1 j 0)).Integrable
          (fun x : Ω ↦ ψj j x) :=
        integrable_testFun_signed (μΩ.withDensityᵥ (fun x : Ω ↦ acGrad Ω u x.1 j 0)) (φj j)
      have hi2 : ((singularGradVar Ω u).withDensityᵥ
          (fun x : Ω ↦ singularPolar Ω u x j 0)).Integrable (fun x : Ω ↦ ψj j x) :=
        integrable_testFun_signed _ (φj j)
      rw [hgm_entry, VectorMeasure.integral_add_vectorMeasure hi1 hi2,
        VectorMeasure.integral_mul_withDensityᵥ hac_j,
        VectorMeasure.integral_mul_withDensityᵥ hpol_j]
      simp [ψj, hφj_apply j]
    have hinner_g : (∫ x : Ω, ⟪φ x, g x⟫_ℝ ∂μΩ) =
        ∑ j : Fin 2, ∫ x : Ω, φ x.1 j * acGrad Ω u x.1 j 0 ∂μΩ := by
      have hpt : (fun x : Ω ↦ ⟪φ x, g x⟫_ℝ) =
          fun x : Ω ↦ ∑ j : Fin 2, φ x.1 j * acGrad Ω u x.1 j 0 := by
        ext x
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcol : (g x).ofLp j = acGrad Ω u x.1 j 0 := rfl
        rw [RCLike.inner_apply, conj_trivial, hcol, mul_comm]
      have hint_g : ∀ j : Fin 2,
          Integrable (fun x : Ω ↦ φ x.1 j * acGrad Ω u x.1 j 0) μΩ := fun j ↦ by
        obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
        have hac_j : Integrable (fun x : Ω ↦ acGrad Ω u x.1 j 0) μΩ :=
          hac_int_vol.norm.mono'
            ((measurable_acGrad Ω u).comp measurable_subtype_coe).eval_matrix.aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs]; exact abs_matrix_entry_le_norm_local _ j 0)
        refine (hac_j.norm.const_mul C).mono' ?_ (ae_of_all _ fun x ↦ ?_)
        · exact (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp
            (φ.continuous.comp continuous_subtype_val)).aestronglyMeasurable).mul
            hac_j.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((PiLp.norm_apply_le (φ x.1) j).trans (hC x.1)) (abs_nonneg _)
      rw [hpt, integral_finsetSum Finset.univ fun j _ ↦ hint_g j]
    have hinner_tau : (∫ x : Ω, ⟪φ x, τ x⟫_ℝ ∂(singularGradVar Ω u)) =
        ∑ j : Fin 2, ∫ x : Ω, φ x.1 j * singularPolar Ω u x j 0 ∂(singularGradVar Ω u) := by
      have hpt : (fun x : Ω ↦ ⟪φ x, τ x⟫_ℝ) =
          fun x : Ω ↦ ∑ j : Fin 2, φ x.1 j * singularPolar Ω u x j 0 := by
        ext x
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcol : (τ x).ofLp j = singularPolar Ω u x j 0 := rfl
        rw [RCLike.inner_apply, conj_trivial, hcol, mul_comm]
      have hint_tau : ∀ j : Fin 2,
          Integrable (fun x : Ω ↦ φ x.1 j * singularPolar Ω u x j 0) (singularGradVar Ω u) :=
        fun j ↦ by
        obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
        have hpol_j : Integrable (fun x : Ω ↦ singularPolar Ω u x j 0) (singularGradVar Ω u) :=
          hpol_int_var.norm.mono'
            (measurable_singularPolar Ω u).eval_matrix.aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs]; exact abs_matrix_entry_le_norm_local _ j 0)
        refine (hpol_j.norm.const_mul C).mono' ?_ (ae_of_all _ fun x ↦ ?_)
        · exact (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp
            (φ.continuous.comp continuous_subtype_val)).aestronglyMeasurable).mul
            hpol_j.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((PiLp.norm_apply_le (φ x.1) j).trans (hC x.1)) (abs_nonneg _)
      rw [hpt, integral_finsetSum Finset.univ fun j _ ↦ hint_tau j]
    rw [hlhs]
    simp_rw [hterm]
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, hinner_g, hinner_tau]
    ring
  have hae := TauCeti.ae_eq_acDerivativeDensity hu₀.integrableOn.locallyIntegrableOn hfin μΩ
    hg_int.locallyIntegrable hτ_int.locallyIntegrable (mutuallySingular_singularGradVar Ω u) hibp
  filter_upwards [hae] with x hx j
  have hxj := congrFun (congrArg WithLp.ofLp hx) j
  dsimp only [μΩ, u₀] at hxj
  rw [MeasureTheory.volumeΩ_def] at hxj
  exact hxj

private lemma coe_ae_to_restrict {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → Prop}
    (hcoe : ∀ᵐ x : Ω ∂MeasureTheory.volumeΩ Ω, P x.1) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), P x := by
  have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
    MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  have hmap : ∀ᵐ x ∂(MeasureTheory.volumeΩ Ω).map Subtype.val, ∀ hx : x ∈ Ω, P x := by
    rw [hincl.ae_map_iff]
    filter_upwards [hcoe] with x hx _
    exact hx
  rw [MeasureTheory.map_subtype_val_volumeΩ Ω, ae_restrict_iff' Ω.isOpen.measurableSet] at hmap
  filter_upwards [hmap] with x hx hmem
  exact hx hmem hmem

private lemma matrixTranspose_add_eq {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ₁ μ₂ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) :
    (μ₁ + μ₂).matrixTranspose = μ₁.matrixTranspose + μ₂.matrixTranspose := by
  refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
  rw [VectorMeasure.matrixEntry_matrixTranspose, VectorMeasure.matrixEntry_add,
    VectorMeasure.matrixEntry_add, VectorMeasure.matrixEntry_matrixTranspose,
    VectorMeasure.matrixEntry_matrixTranspose]

end ScalarAcBridge

public section

/-- **Stampacchia level-set vanishing**: for `N = 1` and `u ∈ BV(Ω; ℝ¹)`, `acGrad Ω u = 0` almost
everywhere on `{x ∈ Ω | u x 0 = t}`. -/
theorem ae_acGrad_fin_one_eq_zero_of_eq
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : MeasureTheory.MemBVVec Ω u) (t : ℝ) :
    ∀ᵐ x ∂volume.restrict Ω, u x 0 = t → acGrad Ω u x = 0 := by
  have hu₀ : TauCeti.MemBV volume Ω (fun y ↦ u y 0) := (memBVVec_fin_one_iff_memBV Ω u).1 hu
  have hfin : ∀ K, IsCompact K → K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ U : Opens (EuclideanSpace ℝ (Fin 2)),
        K ⊆ (U : Set (EuclideanSpace ℝ (Fin 2))) ∧
        TauCeti.totalVariationOn volume U (fun y ↦ u y 0) ≠ ⊤ :=
    fun _ _ hK ↦ ⟨Ω, hK, hu₀.totalVariationOn_lt_top.ne⟩
  have hstamp := TauCeti.ae_acDerivativeDensity_eq_zero_of_eq
    hu₀.integrableOn.locallyIntegrableOn hfin t
  rw [← MeasureTheory.volumeΩ_def] at hstamp
  have hbridge := acGrad_fin_one_ae_eq_acDerivativeDensity Ω hu
  refine coe_ae_to_restrict ?_
  filter_upwards [hstamp, hbridge] with x hst hbr hxt
  have hst' := hst hxt
  rw [MeasureTheory.volumeΩ_def] at hst'
  ext j k
  obtain rfl : k = 0 := Fin.eq_zero k
  rw [hbr j, hst']
  simp

/-- **Band truncation identity**: for `N = 1`, `u ∈ BV(Ω; ℝ¹)`, and bounded `Ω`, the absolutely
continuous gradient of `x ↦ single 0 (max (min (u x 0) t₂) t₁ - t₁)` equals `acGrad Ω u` on
`{t₁ < u x 0 ≤ t₂}` and `0` elsewhere `volume`-almost everywhere on `Ω`. -/
theorem acGrad_fin_one_max_min_const_ae
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : MeasureTheory.MemBVVec Ω u) (t₁ t₂ : ℝ) :
    ∀ᵐ x ∂volume.restrict Ω,
      acGrad Ω (fun y ↦ EuclideanSpace.single (0 : Fin 1)
        (max (min (u y 0) t₂) t₁ - t₁)) x =
        if t₁ < u x 0 ∧ u x 0 ≤ t₂ then acGrad Ω u x else 0 := by
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ EuclideanSpace.single 0 (max (min (u y 0) t₂) t₁ - t₁)
  have hu₀ : TauCeti.MemBV volume Ω (fun y ↦ u y 0) := (memBVVec_fin_one_iff_memBV Ω u).1 hu
  have hv₀ : TauCeti.MemBV volume Ω (fun y ↦ v y 0) := by
    have hmin : TauCeti.MemBV volume Ω (fun y ↦ min (u y 0) t₂) :=
      hu₀.min_const hΩ.measure_lt_top.ne t₂
    have hband : TauCeti.MemBV volume Ω (fun y ↦ max (min (u y 0) t₂) t₁) :=
      hmin.max_const hΩ.measure_lt_top.ne t₁
    have hsub := hband.sub (TauCeti.memBV_iff.2 ⟨integrableOn_const hΩ.measure_lt_top.ne, by simp⟩)
    exact (TauCeti.memBV_congr_ae (ae_of_all _ fun y ↦ by simp [v])).1 hsub
  have hv_bv : MeasureTheory.MemBVVec Ω v := (memBVVec_fin_one_iff_memBV Ω v).2 hv₀
  have hfin : ∀ K, IsCompact K → K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ U : Opens (EuclideanSpace ℝ (Fin 2)),
        K ⊆ (U : Set (EuclideanSpace ℝ (Fin 2))) ∧
        TauCeti.totalVariationOn volume U (fun y ↦ u y 0) ≠ ⊤ :=
    fun _ _ hK ↦ ⟨Ω, hK, hu₀.totalVariationOn_lt_top.ne⟩
  have hv_eq : (fun y ↦ v y 0) = fun y ↦ max (min (u y 0) t₂) t₁ - t₁ := by
    ext y; simp [v]
  have hsub := TauCeti.acDerivativeDensity_sub_const (μ := volume) (Ω := Ω)
    (u := fun y ↦ max (min (u y 0) t₂) t₁) t₁ (Measure.comap Subtype.val volume)
  have hband := TauCeti.acDerivativeDensity_max_min_const_ae
    hu₀.integrableOn.locallyIntegrableOn hfin t₁ t₂
  rw [← MeasureTheory.volumeΩ_def] at hsub hband
  have hbr_u := acGrad_fin_one_ae_eq_acDerivativeDensity Ω hu
  have hbr_v := acGrad_fin_one_ae_eq_acDerivativeDensity Ω hv_bv
  refine coe_ae_to_restrict ?_
  filter_upwards [hbr_v, hsub, hband, hbr_u] with x hbv hst hbd hbu
  ext j k
  obtain rfl : k = 0 := Fin.eq_zero k
  have hst' := congrFun (congrArg WithLp.ofLp hst) j
  have hbd' := congrFun (congrArg WithLp.ofLp hbd) j
  change acGrad Ω v x.1 j 0 = (if t₁ < u x.1 0 ∧ u x.1 0 ≤ t₂ then acGrad Ω u x.1 else 0) j 0
  rw [hbv j]
  simp only [hv_eq, MeasureTheory.volumeΩ_def] at *
  rw [hst', hbd']
  by_cases hx : t₁ < u x.1 0 ∧ u x.1 0 ≤ t₂
  · simp [hx, hbu j]
  · simp [hx]

/-- `gradMeasure Ω 0 = 0`. -/
theorem gradMeasure_zero {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    gradMeasure Ω (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) = 0 := by
  rw [gradMeasure_def, MeasureTheory.distributionalDeriv_zero]
  ext s
  by_cases hs : MeasurableSet s
  · simp [VectorMeasure.matrixTranspose_apply]
  · simp [VectorMeasure.not_measurable _ hs]

/-- Linearity of `MemBVVec` and `gradMeasure` under finite sums. -/
theorem hasDistributionalDeriv_finsetSum {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) {ι : Type*} (s : Finset ι)
    (u : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    (hu : ∀ i ∈ s, MeasureTheory.MemBVVec Ω (u i)) :
    MeasureTheory.MemBVVec Ω (∑ i ∈ s, u i) ∧
      gradMeasure Ω (∑ i ∈ s, u i) = ∑ i ∈ s, gradMeasure Ω (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨MeasureTheory.MemBVVec.zero Ω, gradMeasure_zero Ω⟩
  | insert a s ha ih =>
      obtain ⟨ih_bv, ih_gm⟩ := ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
      have ha_bv := hu a (Finset.mem_insert_self a s)
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_insert ha]
        exact ha_bv.add ih_bv
      · rw [Finset.sum_insert ha, Finset.sum_insert ha, gradMeasure_def,
          MeasureTheory.distributionalDeriv_add ha_bv ih_bv, matrixTranspose_add_eq,
          ← gradMeasure_def, ← gradMeasure_def, ih_gm]

/-- Total variation of a `[0, 1]`-weighted polar vector measure is bounded by `singularGradVar`. -/
theorem variation_withDensityᵥ_smul_polar_le
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
    {h : Ω → ℝ} (hh_meas : AEStronglyMeasurable h (singularGradVar Ω w))
    (hh_bounds : ∀ x : Ω, 0 ≤ h x ∧ h x ≤ 1) :
    ((singularGradVar Ω w).withDensityᵥ (fun x ↦ h x • singularPolar Ω w x)).variation ≤
      singularGradVar Ω w := by
  have hpol := integrable_singularPolar Ω w
  have hhpol : Integrable (fun x ↦ h x • singularPolar Ω w x) (singularGradVar Ω w) := by
    refine (hpol.norm.const_mul 1).mono' (hh_meas.smul hpol.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [one_mul, norm_smul, Real.norm_of_nonneg (hh_bounds x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hh_bounds x).2
  rw [Measure.variation_withDensityᵥ hhpol]
  have hle : (singularGradVar Ω w).withDensity (fun x ↦ ‖h x • singularPolar Ω w x‖ₑ) ≤
      (singularGradVar Ω w).withDensity 1 := by
    refine withDensity_mono ?_
    filter_upwards [ae_norm_singularPolar_eq_one Ω w] with x hnorm
    simp_rw [eNorm_smul, ← ofReal_norm]
    rw [hnorm, ENNReal.ofReal_one, mul_one, Real.norm_of_nonneg (hh_bounds x).1]
    exact ENNReal.ofReal_le_one.2 (hh_bounds x).2
  simpa only [withDensity_one] using hle

end

end Papers.arxiv_2610_14321

end
