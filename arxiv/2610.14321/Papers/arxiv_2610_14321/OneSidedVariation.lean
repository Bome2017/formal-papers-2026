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

public import Papers.arxiv_2610_14321.DyadicTruncation
public import Papers.arxiv_2610_14321.FirstVariation
public import Papers.arxiv_2610_14321.Functional
public import Papers.arxiv_2610_14321.Integrand
public import Papers.arxiv_2610_14321.MeasureHelpers

import PaperLib.Analysis.BoundedDeformation.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Papers.arxiv_2610_14321.ScalarBVBridge
import Papers.arxiv_2610_14321.SmoothEulerLagrange
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# First-Order Dyadic-Band Variation for One-Sided Scalar Minimizers

This module implements the variational perturbation step of Theorem 3.1 of Bildhauer–Fuchs
(`arXiv:2610.14321`): for a radial admissible integrand `f(p) = g ‖p‖`, an entire local
minimizer `u ∈ BV_loc(ℝ², ℝ¹)` satisfying `1 ≤ u x 0`, a truncation height `2^m`, and a cutoff
`φ = (radialCutoff R)^2` supported in `Ω = B_{2R}`, the piecewise-linear competitor
`v_ε = (1 + ε C_m φ) + ∑_{k=1}^m (1 - ε w_k φ) bandFn u k + tailFn u m` satisfies
`singularGradVar Ω v_ε ≤ singularGradVar Ω u`, yielding the first-variation inequality
`0 ≤ ∫_Ω Df(∇ᵃu)(G) dx`.

## Main declarations

* `Papers.«arxiv-2610.14321».one_sided_firstVariation_nonneg`: integrability of the dyadic
  perturbation gradient `G` and nonnegativity of `∫_Ω Df(∇ᵃu)(G) dx`.

## Source correspondence

Read against `main.tex`: Section `3`, Theorem `3.1`, equation
`(3.1)` and the passage to the limit `ε → 0⁺` (lines 180–196).
-/

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2610_14321

section PrivateHelpers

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

private lemma abs_matrix_entry_le_norm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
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

private lemma integrable_coe_volumeΩ {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → E}
    (hg : IntegrableOn g Ω volume) :
    Integrable (fun x : Ω ↦ g x.1) (MeasureTheory.volumeΩ Ω) := by
  have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
    MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  rw [IntegrableOn, ← MeasureTheory.map_subtype_val_volumeΩ Ω] at hg
  exact hincl.integrable_map_iff.1 hg

private lemma integrable_finset_sum_vec {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {ν : Measure α} (s : Finset ι) (F : ι → α → E)
    (hF : ∀ i ∈ s, Integrable (F i) ν) :
    Integrable (∑ i ∈ s, F i) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma matrixTranspose_add_eq {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ₁ μ₂ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) :
    (μ₁ + μ₂).matrixTranspose = μ₁.matrixTranspose + μ₂.matrixTranspose := by
  refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
  rw [VectorMeasure.matrixEntry_matrixTranspose, VectorMeasure.matrixEntry_add,
    VectorMeasure.matrixEntry_add, VectorMeasure.matrixEntry_matrixTranspose,
    VectorMeasure.matrixEntry_matrixTranspose]

private lemma matrixEntry_finsetSum {α : Type*} [MeasurableSpace α] {N n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) (j : Fin N) (k : Fin n) :
    (∑ i ∈ s, f i).matrixEntry j k = ∑ i ∈ s, (f i).matrixEntry j k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, VectorMeasure.matrixEntry_add, ih]

private lemma withDensityᵥ_finsetSum {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure α) (s : Finset ι) (F : ι → α → E)
    (hF : ∀ i ∈ s, Integrable (F i) ν) :
    (∑ i ∈ s, ν.withDensityᵥ (F i)) = ν.withDensityᵥ (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [withDensityᵥ_zero]
  | insert a s ha ih =>
      have hFa : Integrable (F a) ν := hF a (Finset.mem_insert_self a s)
      have hFs : Integrable (∑ i ∈ s, F i) ν :=
        integrable_finset_sum_vec s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
        withDensityᵥ_add hFa hFs]

private lemma mutuallySingular_finsetSum_signed {α : Type*} [MeasurableSpace α]
    {ι : Type*} (t : Finset ι) (σ : ι → SignedMeasure α) (ν : Measure α)
    (hσ : ∀ i ∈ t, σ i ⟂ᵥ ν.toENNRealVectorMeasure) :
    (∑ i ∈ t, σ i) ⟂ᵥ ν.toENNRealVectorMeasure := by
  classical
  rw [SignedMeasure.mutuallySingular_ennreal_iff, SignedMeasure.totalVariation_eq_variation,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
  have hsum : (∑ i ∈ t, (σ i).variation) ⟂ₘ ν := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        have ha_sing := hσ a (Finset.mem_insert_self a t)
        rw [SignedMeasure.mutuallySingular_ennreal_iff, SignedMeasure.totalVariation_eq_variation,
          VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at ha_sing
        exact ha_sing.add_left (ih fun i hi ↦ hσ i (Finset.mem_insert_of_mem hi))
  exact hsum.mono (VectorMeasure.variation_finsetSum_le t σ) le_rfl

private lemma mutuallySingular_add_signed {α : Type*} [MeasurableSpace α]
    {σ₁ σ₂ : SignedMeasure α} {ν : Measure α}
    (h1 : σ₁ ⟂ᵥ ν.toENNRealVectorMeasure) (h2 : σ₂ ⟂ᵥ ν.toENNRealVectorMeasure) :
    (σ₁ + σ₂) ⟂ᵥ ν.toENNRealVectorMeasure := by
  rw [SignedMeasure.mutuallySingular_ennreal_iff, SignedMeasure.totalVariation_eq_variation,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at h1 h2 ⊢
  exact (h1.add_left h2).mono VectorMeasure.variation_add_le le_rfl

end PrivateHelpers

public section

/-- First-order dyadic-band variation inequality on `Ω = Metric.ball 0 (2 * R)` for an entire
local minimizer `u ∈ BV_loc(ℝ², ℝ¹)` satisfying `1 ≤ u x 0` and a radial admissible integrand
`f(p) = g ‖p‖`. -/
theorem one_sided_firstVariation_nonneg
    {f : Matrix (Fin 2) (Fin 1) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {g : ℝ → ℝ} (hrad : ∀ p, f p = g ‖p‖)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : IsEntireLocalMinimizer f u) (hu_meas : Measurable u) (hu_ge : ∀ x, 1 ≤ u x 0)
    (m : ℕ) (R : ℝ) (hR : 0 < R) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (radialCutoff R x) ^ 2
    let G : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun x ↦
      outerProd (scalarGrad φ x) (EuclideanSpace.single 0 (bandMassSum m)) +
        ∑ k ∈ Finset.Icc 1 m, (-dyadicWeight k) •
          (φ x • acGrad Ω (bandFn u k) x + outerProd (scalarGrad φ x) (bandFn u k x))
    IntegrableOn G Ω volume ∧ 0 ≤ ∫ x in Ω, fderiv ℝ f (acGrad Ω u x) (G x) := by
  intro Ω φ G
  let η := radialCutoff R
  have hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := Metric.isBounded_ball
  have hη_cd : ContDiff ℝ 2 η := (contDiff_radialCutoff R).of_le (by simp)
  have hφ_cd : ContDiff ℝ 2 φ := by simpa only [φ, sq] using hη_cd.mul hη_cd
  have hφ_supp : HasCompactSupport φ :=
    (hasCompactSupport_radialCutoff hR).comp_left (g := fun t : ℝ ↦ t ^ 2) (zero_pow two_ne_zero)
  have hφ_sub : tsupport φ ⊆ Ω := by
    have heq : φ = η * η := by ext x; simp [φ, sq, η]
    rw [heq]
    exact (tsupport_mul_subset_left (f := η) (g := η)).trans (tsupport_radialCutoff_subset hR)
  have hφ_01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x ↦
    ⟨sq_nonneg (η x), by nlinarith [radialCutoff_nonneg R x, radialCutoff_le_one R x]⟩
  let Cm : ℝ := bandMassSum m
  have hsc_cont : Continuous (scalarGrad φ) := by
    have heq : scalarGrad φ = fun x ↦
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦
          fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) := by
      ext x j
      exact (hφ_cd.differentiable two_ne_zero x).lineDeriv_eq_fderiv
    rw [heq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun j ↦ (hφ_cd.continuous_fderiv two_ne_zero).clm_apply continuous_const)
  obtain ⟨Cφ, hCφ⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_supp
  obtain ⟨Cfd, hCfd⟩ :=
    (hφ_cd.continuous_fderiv two_ne_zero).bounded_above_of_compact_support
      (hφ_supp.fderiv (𝕜 := ℝ))
  have hG_int : IntegrableOn G Ω volume := by
    have h0 : IntegrableOn
        (fun x ↦ outerProd (scalarGrad φ x) (EuclideanSpace.single (0 : Fin 1) Cm)) Ω volume :=
      ((continuous_outerProd.comp
        (hsc_cont.prodMk continuous_const)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * R))).mono_set Metric.ball_subset_closedBall
    have hsum_int : IntegrableOn (fun x ↦ ∑ k ∈ Finset.Icc 1 m, (-dyadicWeight k) •
        (φ x • acGrad Ω (bandFn u k) x + outerProd (scalarGrad φ x) (bandFn u k x)))
        Ω volume := by
      refine (integrable_finset_sum_vec (Finset.Icc 1 m)
        (fun k x ↦ (-dyadicWeight k) •
          (φ x • acGrad Ω (bandFn u k) x + outerProd (scalarGrad φ x) (bandFn u k x)))
        fun k _ ↦ Integrable.smul (-dyadicWeight k) ?_).congr
        (ae_of_all _ fun x ↦ by simp only [Finset.sum_apply])
      have hac_k : IntegrableOn (fun x ↦ φ x • acGrad Ω (bandFn u k) x) Ω volume := by
        refine ((integrableOn_acGrad Ω (bandFn u k)).norm.const_mul Cφ).mono'
          (hφ_cd.continuous.aestronglyMeasurable.smul
            (measurable_acGrad Ω (bandFn u k)).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hCφ x) (norm_nonneg _)
      have hout_k : IntegrableOn
          (fun x ↦ outerProd (scalarGrad φ x) (bandFn u k x)) Ω volume := by
        have hbk_int := (memBVLoc_bandFn hu.memBVLoc k Ω hΩ).integrableOn
        refine (hbk_int.norm.const_mul (2 * Cfd)).mono'
          (continuous_outerProd.comp_aestronglyMeasurable
            (hsc_cont.aestronglyMeasurable.prodMk hbk_int.aestronglyMeasurable))
          (ae_of_all _ fun x ↦ ?_)
        have hd : DifferentiableAt ℝ φ x := (hφ_cd.differentiable two_ne_zero) x
        calc ‖outerProd (scalarGrad φ x) (bandFn u k x)‖
            ≤ Real.sqrt 2 * ‖scalarGrad φ x‖ * ‖bandFn u k x‖ := norm_outerProd_le _ _
          _ ≤ Real.sqrt 2 * (Real.sqrt 2 * ‖fderiv ℝ φ x‖) * ‖bandFn u k x‖ := by
              gcongr; exact norm_scalarGrad_le hd
          _ ≤ Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖bandFn u k x‖ := by
              gcongr; exact hCfd x
          _ = 2 * Cfd * ‖bandFn u k x‖ := by
              calc Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖bandFn u k x‖
                  = (Real.sqrt 2 * Real.sqrt 2) * Cfd * ‖bandFn u k x‖ := by ring
                _ = 2 * Cfd * ‖bandFn u k x‖ := by rw [Real.mul_self_sqrt (by norm_num)]
      exact hac_k.add hout_k
    exact h0.add hsum_int
  have hnonneg : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ (∫ x in Ω, f (acGrad Ω u x + ε • G x) - f (acGrad Ω u x)) / ε := by
    intro ε ⟨hε_pos, hε_lt⟩
    let f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ EuclideanSpace.single 0 (1 + ε * Cm * φ x)
    let g_fn : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun k x ↦
      bandFn u k x + (-ε * dyadicWeight k) • (φ x • bandFn u k x)
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      f₀ + (∑ k ∈ Finset.Icc 1 m, g_fn k) + tailFn u m
    have hf₀_cd : ContDiff ℝ 2 f₀ := by
      have hsc : ContDiff ℝ 2 (fun x ↦ 1 + ε * Cm * φ x) :=
        contDiff_const.add (contDiff_const.mul hφ_cd)
      have hsingle : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
          (WithLp.equiv 2 (Fin 1 → ℝ)).symm ∘ fun r : ℝ ↦ fun _ : Fin 1 ↦ r := by
        ext r j; fin_cases j; simp
      rw [show f₀ = (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) ∘
          (fun x ↦ 1 + ε * Cm * φ x) from rfl, hsingle]
      exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.contDiff.comp
        (contDiff_pi.2 fun _ ↦ contDiff_id)).comp hsc
    have hv_outside : ∀ x ∉ tsupport φ, u x = v x := by
      intro x hx
      have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hu_eq := congrFun (u_eq_one_add_band_sum_add_tail hu_ge m) x
      rw [hu_eq]
      simp only [v, f₀, g_fn, hφ0, mul_zero, add_zero, zero_smul, smul_zero, Pi.add_apply,
        Finset.sum_apply]
    have hv_bv : MemBVLoc v := by
      intro Ω' hΩ'
      have hf₀_bv := memBVLoc_of_contDiff hf₀_cd Ω' hΩ'
      have hg_bv : ∀ k ∈ Finset.Icc 1 m, MeasureTheory.MemBVVec Ω' (g_fn k) := fun k _ ↦ by
        have hbk := memBVLoc_bandFn hu.memBVLoc k Ω' hΩ'
        have hprod :=
          (hasDistributionalDeriv_smul_cutoff (hφ_cd.of_le (by simp)) hφ_supp hbk).memBVVec
        exact hbk.add (hprod.smul (-ε * dyadicWeight k))
      have hsum_bv := (hasDistributionalDeriv_finsetSum Ω' (Finset.Icc 1 m) g_fn hg_bv).1
      exact (hf₀_bv.add hsum_bv).add (memBVLoc_tailFn hu.memBVLoc m Ω' hΩ')
    have hmin : relaxedEnergy f Ω u ≤ relaxedEnergy f Ω v :=
      ((isEntireLocalMinimizer_iff_isBounded u).1 hu).2 Ω hΩ v hv_bv (tsupport φ)
        hφ_supp.isCompact hφ_sub hv_outside
    have hf₀_gm : gradMeasure Ω f₀ =
        (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ gradMatrix f₀ x.1) :=
      gradMeasure_of_contDiff hf₀_cd hΩ
    have hg_gm : ∀ k ∈ Finset.Icc 1 m,
        gradMeasure Ω (g_fn k) =
          (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦
            acGrad Ω (bandFn u k) x.1 + (-ε * dyadicWeight k) •
              (φ x.1 • acGrad Ω (bandFn u k) x.1 +
                outerProd (scalarGrad φ x.1) (bandFn u k x.1))) +
            (singularGradVar Ω (bandFn u k)).withDensityᵥ
              (fun x : Ω ↦ (1 - ε * dyadicWeight k * φ x.1) •
                singularPolar Ω (bandFn u k) x) := by
      intro k _
      have hbk := memBVLoc_bandFn hu.memBVLoc k Ω hΩ
      have hlin := gradMeasure_linear_smul_cutoff Ω (hφ_cd.of_le (by simp)) hφ_supp
        (v := g_fn k) hbk hbk 1 (-ε * dyadicWeight k) (fun x ↦ by simp only [g_fn, one_smul])
      have hpol := integrable_singularPolar Ω (bandFn u k)
      have hw_int : Integrable (fun x : Ω ↦
          ((-ε * dyadicWeight k) * φ x.1) • singularPolar Ω (bandFn u k) x)
          (singularGradVar Ω (bandFn u k)) := by
        refine (hpol.norm.const_mul (ε * dyadicWeight k * Cφ)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
        · exact ((continuous_const.mul (hφ_cd.continuous.comp
            continuous_subtype_val)).aestronglyMeasurable).smul hpol.aestronglyMeasurable
        · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
            abs_of_nonneg hε_pos.le, abs_of_nonneg (dyadicWeight_pos k).le]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hCφ x.1)
              (mul_nonneg hε_pos.le (dyadicWeight_pos k).le)) (norm_nonneg _)
      rw [hlin]
      congr 1
      · congr 1
        funext x
        simp only [one_smul]
      · simp_rw [one_smul]
        rw [← withDensityᵥ_add hpol hw_int]
        congr 1
        funext x
        ext j r
        simp only [Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
    let F_ac : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun x ↦
      gradMatrix f₀ x + ∑ k ∈ Finset.Icc 1 m,
        (acGrad Ω (bandFn u k) x + (-ε * dyadicWeight k) •
          (φ x • acGrad Ω (bandFn u k) x +
            outerProd (scalarGrad φ x) (bandFn u k x))) +
        acGrad Ω (tailFn u m) x
    let S_vm : VectorMeasure Ω (Matrix (Fin 2) (Fin 1) ℝ) :=
      (∑ k ∈ Finset.Icc 1 m, (singularGradVar Ω (bandFn u k)).withDensityᵥ
          (fun x : Ω ↦ (1 - ε * dyadicWeight k * φ x.1) • singularPolar Ω (bandFn u k) x)) +
        (singularGradVar Ω (tailFn u m)).withDensityᵥ (singularPolar Ω (tailFn u m))
    have hgm_v : gradMeasure Ω v =
        (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ F_ac x.1) + S_vm := by
      have hf₀_bv := memBVLoc_of_contDiff hf₀_cd Ω hΩ
      have hg_bv : ∀ k ∈ Finset.Icc 1 m, MeasureTheory.MemBVVec Ω (g_fn k) := fun k _ ↦ by
        have hbk := memBVLoc_bandFn hu.memBVLoc k Ω hΩ
        have hprod :=
          (hasDistributionalDeriv_smul_cutoff (hφ_cd.of_le (by simp)) hφ_supp hbk).memBVVec
        exact hbk.add (hprod.smul (-ε * dyadicWeight k))
      have ⟨hsum_bv, hsum_gm⟩ := hasDistributionalDeriv_finsetSum Ω (Finset.Icc 1 m) g_fn hg_bv
      have htail_bv := memBVLoc_tailFn hu.memBVLoc m Ω hΩ
      have h1 := MeasureTheory.distributionalDeriv_add (hf₀_bv.add hsum_bv) htail_bv
      have h2 := MeasureTheory.distributionalDeriv_add hf₀_bv hsum_bv
      have hgm_sum : gradMeasure Ω v =
          gradMeasure Ω f₀ + (∑ k ∈ Finset.Icc 1 m, gradMeasure Ω (g_fn k)) +
            gradMeasure Ω (tailFn u m) := by
        rw [gradMeasure_def, show v = (f₀ + ∑ k ∈ Finset.Icc 1 m, g_fn k) + tailFn u m from rfl,
          h1, h2, matrixTranspose_add_eq, matrixTranspose_add_eq,
          ← gradMeasure_def, ← gradMeasure_def, ← gradMeasure_def, hsum_gm]
      have hf₀_int : Integrable (fun x : Ω ↦ gradMatrix f₀ x.1) (MeasureTheory.volumeΩ Ω) :=
        integrable_coe_volumeΩ
          (((continuous_gradMatrix hf₀_cd).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 (2 * R))).mono_set Metric.ball_subset_closedBall)
      have hgk_int : ∀ k ∈ Finset.Icc 1 m, Integrable (fun x : Ω ↦
          acGrad Ω (bandFn u k) x.1 + (-ε * dyadicWeight k) •
            (φ x.1 • acGrad Ω (bandFn u k) x.1 +
              outerProd (scalarGrad φ x.1) (bandFn u k x.1)))
          (MeasureTheory.volumeΩ Ω) := fun k _ ↦ by
        refine integrable_coe_volumeΩ (g := fun x ↦
          acGrad Ω (bandFn u k) x + (-ε * dyadicWeight k) •
            (φ x • acGrad Ω (bandFn u k) x +
              outerProd (scalarGrad φ x) (bandFn u k x))) ?_
        have h1 := integrableOn_acGrad Ω (bandFn u k)
        have hac_k : IntegrableOn (fun x ↦ φ x • acGrad Ω (bandFn u k) x) Ω volume := by
          refine (h1.norm.const_mul Cφ).mono'
            (hφ_cd.continuous.aestronglyMeasurable.smul
              (measurable_acGrad Ω (bandFn u k)).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hCφ x) (norm_nonneg _)
        have hout_k : IntegrableOn
            (fun x ↦ outerProd (scalarGrad φ x) (bandFn u k x)) Ω volume := by
          have hbk_int := (memBVLoc_bandFn hu.memBVLoc k Ω hΩ).integrableOn
          refine (hbk_int.norm.const_mul (2 * Cfd)).mono'
            (continuous_outerProd.comp_aestronglyMeasurable
              (hsc_cont.aestronglyMeasurable.prodMk hbk_int.aestronglyMeasurable))
            (ae_of_all _ fun x ↦ ?_)
          have hd : DifferentiableAt ℝ φ x := (hφ_cd.differentiable two_ne_zero) x
          calc ‖outerProd (scalarGrad φ x) (bandFn u k x)‖
              ≤ Real.sqrt 2 * ‖scalarGrad φ x‖ * ‖bandFn u k x‖ := norm_outerProd_le _ _
            _ ≤ Real.sqrt 2 * (Real.sqrt 2 * ‖fderiv ℝ φ x‖) * ‖bandFn u k x‖ := by
                gcongr; exact norm_scalarGrad_le hd
            _ ≤ Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖bandFn u k x‖ := by
                gcongr; exact hCfd x
            _ = 2 * Cfd * ‖bandFn u k x‖ := by
                calc Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖bandFn u k x‖
                    = (Real.sqrt 2 * Real.sqrt 2) * Cfd * ‖bandFn u k x‖ := by ring
                  _ = 2 * Cfd * ‖bandFn u k x‖ := by rw [Real.mul_self_sqrt (by norm_num)]
        exact h1.add ((hac_k.add hout_k).smul (-ε * dyadicWeight k))
      have htail_int : Integrable (fun x : Ω ↦ acGrad Ω (tailFn u m) x.1)
          (MeasureTheory.volumeΩ Ω) :=
        integrable_coe_volumeΩ (integrableOn_acGrad Ω (tailFn u m))
      have hgm_sum_ac :
          (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ gradMatrix f₀ x.1) +
            (∑ k ∈ Finset.Icc 1 m, (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦
              acGrad Ω (bandFn u k) x.1 + (-ε * dyadicWeight k) •
                (φ x.1 • acGrad Ω (bandFn u k) x.1 +
                  outerProd (scalarGrad φ x.1) (bandFn u k x.1)))) +
            (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ acGrad Ω (tailFn u m) x.1) =
          (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ F_ac x.1) := by
        rw [withDensityᵥ_finsetSum (MeasureTheory.volumeΩ Ω) (Finset.Icc 1 m) _ hgk_int,
          ← withDensityᵥ_add hf₀_int (integrable_finset_sum_vec _ _ hgk_int),
          ← withDensityᵥ_add (hf₀_int.add (integrable_finset_sum_vec _ _ hgk_int)) htail_int]
        congr 1
        ext x j r; simp [F_ac]
      rw [hgm_sum, hf₀_gm, Finset.sum_congr rfl hg_gm, Finset.sum_add_distrib,
        gradMeasure_eq_add Ω (tailFn u m), singularGrad_eq_withDensityᵥ Ω (tailFn u m),
        ← hgm_sum_ac]
      dsimp only [S_vm]
      abel
    have hF_ac_int : Integrable (fun x : Ω ↦ F_ac x.1) (MeasureTheory.volumeΩ Ω) := by
      have hf₀_int : Integrable (fun x : Ω ↦ gradMatrix f₀ x.1) (MeasureTheory.volumeΩ Ω) :=
        integrable_coe_volumeΩ
          (((continuous_gradMatrix hf₀_cd).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 (2 * R))).mono_set Metric.ball_subset_closedBall)
      have hgk_int : ∀ k ∈ Finset.Icc 1 m, Integrable (fun x : Ω ↦
          acGrad Ω (bandFn u k) x.1 + (-ε * dyadicWeight k) •
            (φ x.1 • acGrad Ω (bandFn u k) x.1 +
              outerProd (scalarGrad φ x.1) (bandFn u k x.1)))
          (MeasureTheory.volumeΩ Ω) := fun k _ ↦ by
        refine integrable_coe_volumeΩ (g := fun x ↦
          acGrad Ω (bandFn u k) x + (-ε * dyadicWeight k) •
            (φ x • acGrad Ω (bandFn u k) x +
              outerProd (scalarGrad φ x) (bandFn u k x))) ?_
        have h1 := integrableOn_acGrad Ω (bandFn u k)
        have hac_k : IntegrableOn (fun x ↦ φ x • acGrad Ω (bandFn u k) x) Ω volume := by
          refine (h1.norm.const_mul Cφ).mono'
            (hφ_cd.continuous.aestronglyMeasurable.smul
              (measurable_acGrad Ω (bandFn u k)).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hCφ x) (norm_nonneg _)
        have hout_k : IntegrableOn
            (fun x ↦ outerProd (scalarGrad φ x) (bandFn u k x)) Ω volume := by
          have hbk_int := (memBVLoc_bandFn hu.memBVLoc k Ω hΩ).integrableOn
          refine (hbk_int.norm.const_mul (2 * Cfd)).mono'
            (continuous_outerProd.comp_aestronglyMeasurable
              (hsc_cont.aestronglyMeasurable.prodMk hbk_int.aestronglyMeasurable))
            (ae_of_all _ fun x ↦ ?_)
          have hd : DifferentiableAt ℝ φ x := (hφ_cd.differentiable two_ne_zero) x
          calc ‖outerProd (scalarGrad φ x) (bandFn u k x)‖
              ≤ Real.sqrt 2 * ‖scalarGrad φ x‖ * ‖bandFn u k x‖ := norm_outerProd_le _ _
            _ ≤ Real.sqrt 2 * (Real.sqrt 2 * ‖fderiv ℝ φ x‖) * ‖bandFn u k x‖ := by
                gcongr; exact norm_scalarGrad_le hd
            _ ≤ Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖bandFn u k x‖ := by
                gcongr; exact hCfd x
            _ = 2 * Cfd * ‖bandFn u k x‖ := by
                calc Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖bandFn u k x‖
                    = (Real.sqrt 2 * Real.sqrt 2) * Cfd * ‖bandFn u k x‖ := by ring
                  _ = 2 * Cfd * ‖bandFn u k x‖ := by rw [Real.mul_self_sqrt (by norm_num)]
        exact h1.add ((hac_k.add hout_k).smul (-ε * dyadicWeight k))
      have hcomb := (hf₀_int.add (integrable_finset_sum_vec _ _ hgk_int)).add
        (integrable_coe_volumeΩ (integrableOn_acGrad Ω (tailFn u m)))
      exact hcomb.congr (ae_of_all _ fun x ↦ by simp [F_ac])
    have hS_sing : ∀ j : Fin 2, S_vm.matrixEntry j 0 ⟂ᵥ
        (MeasureTheory.volumeΩ Ω).toENNRealVectorMeasure := by
      intro j
      have hentry : S_vm.matrixEntry j 0 =
          (∑ k ∈ Finset.Icc 1 m, ((singularGradVar Ω (bandFn u k)).withDensityᵥ
            (fun x : Ω ↦ (1 - ε * dyadicWeight k * φ x.1) •
              singularPolar Ω (bandFn u k) x)).matrixEntry j 0) +
          ((singularGradVar Ω (tailFn u m)).withDensityᵥ
            (singularPolar Ω (tailFn u m))).matrixEntry j 0 := by
        rw [VectorMeasure.matrixEntry_add, matrixEntry_finsetSum]
      rw [hentry]
      refine mutuallySingular_add_signed
        (mutuallySingular_finsetSum_signed (Finset.Icc 1 m) _ _ fun k _ ↦ ?_) ?_
      · have hpol := integrable_singularPolar Ω (bandFn u k)
        have hws : Integrable (fun x : Ω ↦ (1 - ε * dyadicWeight k * φ x.1) •
            singularPolar Ω (bandFn u k) x) (singularGradVar Ω (bandFn u k)) := by
          refine (hpol.norm.const_mul (1 + ε * dyadicWeight k * Cφ)).mono' ?_
            (ae_of_all _ fun x ↦ ?_)
          · exact ((continuous_const.sub (continuous_const.mul (hφ_cd.continuous.comp
              continuous_subtype_val))).aestronglyMeasurable).smul hpol.aestronglyMeasurable
          · rw [norm_smul, Real.norm_eq_abs]
            have hle : |1 - ε * dyadicWeight k * φ x.1| ≤ 1 + ε * dyadicWeight k * Cφ := by
              have h1 : |ε * dyadicWeight k * φ x.1| ≤ ε * dyadicWeight k * Cφ := by
                rw [abs_mul, abs_mul, abs_of_nonneg hε_pos.le,
                  abs_of_nonneg (dyadicWeight_pos k).le]
                exact mul_le_mul_of_nonneg_left (hCφ x.1)
                  (mul_nonneg hε_pos.le (dyadicWeight_pos k).le)
              exact (abs_sub_le 1 0 _).trans
                (by simp only [sub_zero, zero_sub, abs_neg, abs_one]; linarith [h1])
            exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        have hme :
            ((singularGradVar Ω (bandFn u k)).withDensityᵥ (fun x : Ω ↦
              (1 - ε * dyadicWeight k * φ x.1) • singularPolar Ω (bandFn u k) x)).matrixEntry
              j 0 =
            (singularGradVar Ω (bandFn u k)).withDensityᵥ (fun x : Ω ↦
              ((1 - ε * dyadicWeight k * φ x.1) • singularPolar Ω (bandFn u k) x) j 0) :=
          VectorMeasure.matrixEntry_withDensityᵥ hws j 0
        rw [hme, SignedMeasure.mutuallySingular_ennreal_iff,
          SignedMeasure.totalVariation_eq_variation,
          VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
        have hj_int : Integrable (fun x : Ω ↦ ((1 - ε * dyadicWeight k * φ x.1) •
            singularPolar Ω (bandFn u k) x) j 0) (singularGradVar Ω (bandFn u k)) := by
          refine hws.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
          · exact (((continuous_const.sub (continuous_const.mul (hφ_cd.continuous.comp
              continuous_subtype_val))).measurable.smul
              (measurable_singularPolar Ω (bandFn u k))).eval_matrix).aestronglyMeasurable
          · rw [Real.norm_eq_abs]; exact abs_matrix_entry_le_norm _ j 0
        rw [Measure.variation_withDensityᵥ hj_int]
        exact (mutuallySingular_singularGradVar Ω (bandFn u k)).mono_ac
          (withDensity_absolutelyContinuous _ _) Measure.AbsolutelyContinuous.rfl
      · have hpol := integrable_singularPolar Ω (tailFn u m)
        have hme :
            ((singularGradVar Ω (tailFn u m)).withDensityᵥ
              (singularPolar Ω (tailFn u m))).matrixEntry j 0 =
            (singularGradVar Ω (tailFn u m)).withDensityᵥ
              (fun x : Ω ↦ singularPolar Ω (tailFn u m) x j 0) :=
          VectorMeasure.matrixEntry_withDensityᵥ hpol j 0
        rw [hme, SignedMeasure.mutuallySingular_ennreal_iff,
          SignedMeasure.totalVariation_eq_variation,
          VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
        have hj_int : Integrable (fun x : Ω ↦ singularPolar Ω (tailFn u m) x j 0)
            (singularGradVar Ω (tailFn u m)) := by
          refine hpol.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
          · exact (measurable_singularPolar Ω (tailFn u m)).eval_matrix.aestronglyMeasurable
          · rw [Real.norm_eq_abs]; exact abs_matrix_entry_le_norm _ j 0
        rw [Measure.variation_withDensityᵥ hj_int]
        exact (mutuallySingular_singularGradVar Ω (tailFn u m)).mono_ac
          (withDensity_absolutelyContinuous _ _) Measure.AbsolutelyContinuous.rfl
    have hac_v_ae : ∀ᵐ x : Ω ∂MeasureTheory.volumeΩ Ω, acGrad Ω v x.1 = F_ac x.1 := by
      have hentry : ∀ j : Fin 2, ∀ᵐ x : Ω ∂MeasureTheory.volumeΩ Ω,
          acGrad Ω v x.1 j 0 = F_ac x.1 j 0 := fun j ↦ by
        have hj_int : Integrable (fun x : Ω ↦ F_ac x.1 j 0) (MeasureTheory.volumeΩ Ω) := by
          refine hF_ac_int.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
          · have hf₀_m : Measurable (fun x : Ω ↦ gradMatrix f₀ x.1) :=
              (continuous_gradMatrix hf₀_cd).measurable.comp measurable_subtype_coe
            have hg_m : Measurable (fun x : Ω ↦ ∑ k ∈ Finset.Icc 1 m,
                (acGrad Ω (bandFn u k) x.1 + (-ε * dyadicWeight k) •
                  (φ x.1 • acGrad Ω (bandFn u k) x.1 +
                    outerProd (scalarGrad φ x.1) (bandFn u k x.1)))) := by
              refine Finset.measurable_fun_sum (Finset.Icc 1 m) fun k _ ↦ ?_
              have hbk_m : Measurable (fun x : Ω ↦ bandFn u k x.1) := by
                have hm0 : Measurable (fun y ↦ u y 0) :=
                  (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp hu_meas
                have hmv : Measurable (fun y ↦ bandVal k (u y 0)) := by
                  simp_rw [bandVal_def]
                  exact ((hm0.min measurable_const).max measurable_const).sub measurable_const
                have hsingle : Continuous (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) := by
                  have hs : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
                      (WithLp.equiv 2 (Fin 1 → ℝ)).symm ∘ fun r : ℝ ↦ fun _ : Fin 1 ↦ r := by
                    ext r i; fin_cases i; simp
                  rw [hs]
                  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
                    (continuous_pi fun _ ↦ continuous_id)
                simp_rw [bandFn_def]
                exact (hsingle.measurable.comp hmv).comp measurable_subtype_coe
              have hterm_m := ((hφ_cd.continuous.comp continuous_subtype_val).measurable.smul
                ((measurable_acGrad Ω (bandFn u k)).comp measurable_subtype_coe)).add
                (continuous_outerProd.measurable.comp
                  ((hsc_cont.measurable.comp measurable_subtype_coe).prodMk hbk_m))
              exact ((measurable_acGrad Ω (bandFn u k)).comp measurable_subtype_coe).add
                (hterm_m.const_smul (-ε * dyadicWeight k))
            have htl_m : Measurable (fun x : Ω ↦ acGrad Ω (tailFn u m) x.1) :=
              (measurable_acGrad Ω (tailFn u m)).comp measurable_subtype_coe
            exact ((hf₀_m.add hg_m).add htl_m).eval_matrix.aestronglyMeasurable
          · rw [Real.norm_eq_abs]; exact abs_matrix_entry_le_norm _ j 0
        have hsum_e : (gradMeasure Ω v).matrixEntry j 0 =
            S_vm.matrixEntry j 0 +
              (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ F_ac x.1 j 0) := by
          rw [hgm_v, VectorMeasure.matrixEntry_add, add_comm]
          congr 1
          exact VectorMeasure.matrixEntry_withDensityᵥ hF_ac_int j 0
        filter_upwards [SignedMeasure.eq_rnDeriv _ _ hj_int (hS_sing j) hsum_e] with x hx
        rw [acGrad_coe_apply]
        exact hx.symm
      filter_upwards [eventually_all.2 hentry] with x hx
      ext j k
      obtain rfl : k = 0 := Fin.eq_zero k
      exact hx j
    have hsing_v_eq : singularGrad Ω v = S_vm := by
      refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
      obtain rfl : k = 0 := Fin.eq_zero k
      rw [matrixEntry_singularGrad]
      have hsum_e : (gradMeasure Ω v).matrixEntry j 0 =
          S_vm.matrixEntry j 0 +
            (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ F_ac x.1 j 0) := by
        rw [hgm_v, VectorMeasure.matrixEntry_add, add_comm]
        congr 1
        exact VectorMeasure.matrixEntry_withDensityᵥ hF_ac_int j 0
      exact (SignedMeasure.eq_singularPart _ _ (hS_sing j) hsum_e).symm
    have hsing_var_le : singularGradVar Ω v Set.univ ≤ singularGradVar Ω u Set.univ := by
      have hv_le : singularGradVar Ω v ≤
          (∑ k ∈ Finset.Icc 1 m, singularGradVar Ω (bandFn u k)) +
            singularGradVar Ω (tailFn u m) := by
        rw [singularGradVar_def, hsing_v_eq]
        refine VectorMeasure.variation_add_le.trans ?_
        refine add_le_add ?_ ?_
        · refine (VectorMeasure.variation_finsetSum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
          refine variation_withDensityᵥ_smul_polar_le (bandFn u k) ?_ fun x ↦ ?_
          · exact (continuous_const.sub (continuous_const.mul
              (hφ_cd.continuous.comp continuous_subtype_val))).aestronglyMeasurable
          · have hw_half := dyadicWeight_le_half hk1
            have hw_pos := (dyadicWeight_pos k).le
            have h01 := hφ_01 x.1
            have hεw : ε * dyadicWeight k ≤ 1 := by nlinarith
            have hprod : ε * dyadicWeight k * φ x.1 ≤ 1 := by nlinarith
            have hprod_nn : 0 ≤ ε * dyadicWeight k * φ x.1 :=
              mul_nonneg (mul_nonneg hε_pos.le hw_pos) h01.1
            exact ⟨by linarith, by linarith⟩
        · have htl := variation_withDensityᵥ_smul_polar_le (Ω := Ω) (tailFn u m) (h := fun _ ↦ 1)
            aestronglyMeasurable_const fun _ ↦ ⟨zero_le_one, le_rfl⟩
          simpa only [one_smul] using htl
      rw [← singularGradVar_band_sum_add_tail Ω hΩ hu.memBVLoc hu_ge m]
      exact hv_le Set.univ
    obtain ⟨c_inf, hc_inf_pos, hrec_rad⟩ :=
      recessionIntegrand_radial_pos (N := 1) le_rfl ⟨g, hrad⟩
    have hrec_eq : ∀ w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1),
        (∫ x : Ω, recessionIntegrand f (singularPolar Ω w x) ∂(singularGradVar Ω w)) =
          c_inf * (singularGradVar Ω w).real Set.univ := fun w ↦ by
      have hae : (fun x : Ω ↦ recessionIntegrand f (singularPolar Ω w x)) =ᵐ[singularGradVar Ω w]
          fun _ ↦ c_inf := by
        filter_upwards [ae_norm_singularPolar_eq_one Ω w] with x hx
        rw [hrec_rad, hx, mul_one]
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_comm]
    have hsing_energy_le :
        (∫ x : Ω, recessionIntegrand f (singularPolar Ω v x) ∂(singularGradVar Ω v)) ≤
          ∫ x : Ω, recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u) := by
      rw [hrec_eq v, hrec_eq u]
      refine mul_le_mul_of_nonneg_left ?_ hc_inf_pos.le
      exact ENNReal.toReal_mono (measure_ne_top (singularGradVar Ω u) Set.univ) hsing_var_le
    have hac_v_eq : (∫ x in Ω, f (acGrad Ω v x)) = ∫ x in Ω, f (acGrad Ω u x + ε • G x) := by
      have hf₀_gm_pt : ∀ x : EuclideanSpace ℝ (Fin 2),
          gradMatrix f₀ x = ε • outerProd (scalarGrad φ x) (EuclideanSpace.single 0 Cm) := by
        intro x
        ext j k
        obtain rfl : k = 0 := Fin.eq_zero k
        have hcomp : (fun y ↦ f₀ y 0) = fun y ↦ 1 + ε * Cm * φ y := by
          ext y; simp [f₀]
        have hd_φ : DifferentiableAt ℝ φ x := (hφ_cd.differentiable two_ne_zero) x
        have hderiv : fderiv ℝ f₀ x (EuclideanSpace.single j (1 : ℝ)) 0 =
            fderiv ℝ (fun y ↦ 1 + ε * Cm * φ y) x (EuclideanSpace.single j (1 : ℝ)) := by
          let P : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
          have hproj : P ∘ f₀ = fun y ↦ 1 + ε * Cm * φ y := hcomp
          have hdf₀ := (hf₀_cd.differentiable two_ne_zero) x
          have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
            L (EuclideanSpace.single j (1 : ℝ)))
            (fderiv_comp x P.differentiableAt hdf₀)
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv, hproj] at h1
          exact h1.symm
        have hlin : HasFDerivAt (fun y ↦ 1 + ε * Cm * φ y) ((ε * Cm) • fderiv ℝ φ x) x :=
          (hd_φ.hasFDerivAt.const_mul (ε * Cm)).const_add 1
        rw [gradMatrix_apply, hderiv, hlin.fderiv, smul_apply, smul_eq_mul,
          Matrix.smul_apply, smul_eq_mul, outerProd_apply, scalarGrad_apply,
          hd_φ.lineDeriv_eq_fderiv, PiLp.single_apply]
        simp only [Fin.isValue, ↓reduceIte]
        ring
      have hac_band := acGrad_eq_band_sum_add_tail Ω hΩ hu.memBVLoc hu_ge m
      have hac_v_res := coe_ae_to_restrict (P := fun x ↦ acGrad Ω v x = F_ac x) hac_v_ae
      refine integral_congr_ae ?_
      filter_upwards [hac_v_res, hac_band] with x hvx hband
      congr 1
      rw [hvx]
      change gradMatrix f₀ x + ∑ k ∈ Finset.Icc 1 m, (acGrad Ω (bandFn u k) x +
          (-ε * dyadicWeight k) • (φ x • acGrad Ω (bandFn u k) x +
            outerProd (scalarGrad φ x) (bandFn u k x))) +
          acGrad Ω (tailFn u m) x =
        acGrad Ω u x + ε • G x
      have hsplit :
          gradMatrix f₀ x + ∑ k ∈ Finset.Icc 1 m, (acGrad Ω (bandFn u k) x +
            (-ε * dyadicWeight k) • (φ x • acGrad Ω (bandFn u k) x +
              outerProd (scalarGrad φ x) (bandFn u k x))) +
            acGrad Ω (tailFn u m) x =
          ((∑ k ∈ Finset.Icc 1 m, acGrad Ω (bandFn u k) x) + acGrad Ω (tailFn u m) x) +
            ε • (outerProd (scalarGrad φ x) (EuclideanSpace.single 0 Cm) +
              ∑ k ∈ Finset.Icc 1 m, (-dyadicWeight k) • (φ x • acGrad Ω (bandFn u k) x +
                outerProd (scalarGrad φ x) (bandFn u k x))) := by
        rw [hf₀_gm_pt x, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
        simp only [smul_smul, mul_neg, neg_mul]
        abel
      rw [hsplit]
      congr 1
      simpa using hband
    rw [relaxedEnergy_def, relaxedEnergy_def, hac_v_eq] at hmin
    have h0 : 0 ≤ (∫ x in Ω, f (acGrad Ω u x + ε • G x)) - ∫ x in Ω, f (acGrad Ω u x) := by
      linarith
    have hint1 : IntegrableOn (fun x ↦ f (acGrad Ω u x + ε • G x)) Ω volume := by
      obtain ⟨_, _, _, _, A, _, B, _, hgr⟩ := hf.linearGrowth
      have hintF : IntegrableOn (fun x ↦ acGrad Ω u x + ε • G x) Ω volume :=
        (integrableOn_acGrad Ω u).add (hG_int.smul ε)
      refine ((hintF.norm.const_mul A).add
        (integrableOn_const (C := B) (hs := hΩ.measure_lt_top.ne))).mono'
        (hf.contDiff.continuous.comp_aestronglyMeasurable hintF.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg _)]
      exact (hgr _).2
    rw [← integral_sub hint1 (integrableOn_comp_acGrad (f := f) hΩ u)] at h0
    exact div_nonneg h0 hε_pos.le
  refine ⟨hG_int, ?_⟩
  have htend := tendsto_quotient_integral_ac (f := f) (Ω := Ω) (u := u) G hG_int
  exact ge_of_tendsto htend (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) hnonneg)

end

end Papers.arxiv_2610_14321

end
