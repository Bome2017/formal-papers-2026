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

public import Papers.arxiv_2610_14321.Caccioppoli
public import Papers.arxiv_2610_14321.FirstVariation
public import Papers.arxiv_2610_14321.Functional
public import Papers.arxiv_2610_14321.Integrand
public import Papers.arxiv_2610_14321.Liouville
public import Papers.arxiv_2610_14321.MeasureHelpers
public import Papers.arxiv_2610_14321.SmoothEulerLagrange

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Uniqueness up to Constants for Entire Local Minimizers in `BV_loc(ℝ², ℝᴺ)`

This module proves the uniqueness theorems of Section 2 of Bildhauer–Fuchs (`arXiv:2610.14321`):

* Equations `(2.8)` and `(2.11)` (`firstVariation_diff_eq_zero`, `firstVariation_smooth_diff_le`)
  pairing an entire local minimizer `u₁ ∈ BV_loc(ℝ², ℝᴺ)` with a smooth entire local minimizer
  `u₂ ∈ C²(ℝ², ℝᴺ)`.
* **Theorem 2.1 and Remark 2.2 (generalized)** (`uniqueness_of_isEntireLocalMinimizer`):
  for every admissible integrand `f`, if `u₁, u₂ ∈ BV_loc(ℝ², ℝᴺ)` are entire local minimizers
  with `u₁ - u₂ ∈ L^∞(ℝ², ℝᴺ)` and at least one `uᵢ ∈ C²(ℝ², ℝᴺ)`, then `u₁ - u₂` is almost
  everywhere constant.
  (See `AffineMinimizers.lean` for **Remark 2.3** on scalar affine minimizers.)

## Main declarations

* `Papers.«arxiv-2610.14321».firstVariation_diff_eq_zero`,
  `Papers.«arxiv-2610.14321».firstVariation_smooth_diff_le`: Equations `(2.8)` and `(2.11)`.
* `Papers.«arxiv-2610.14321».uniqueness_of_isEntireLocalMinimizer`:
  generalized **Theorem 2.1** and **Remark 2.2**.

## Source correspondence

Read against `main.tex`:
* Theorem `2.1` and Equations `(2.7)`–`(2.14)` (lines 154–180):
  `firstVariation_diff_eq_zero`, `firstVariation_smooth_diff_le`,
  `uniqueness_of_isEntireLocalMinimizer`.
* Remark `2.2` and Equation `(2.15)` (line 180): generalized by
  `uniqueness_of_isEntireLocalMinimizer` without requiring evenness or radial symmetry.

-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2610_14321

section UniquenessTheorems

private lemma abs_matrix_entry_le_norm' {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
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

private lemma integrable_finset_sum_univ_of_forall' {α E ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [Fintype ι]
    (f : ι → α → E) (hf : ∀ i : ι, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i : ι, f i x) μ := by
  classical
  have hgen : ∀ s : Finset ι, Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a).add ih
  exact hgen Finset.univ

private lemma integral_finset_sum_univ' {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (f : ι → α → E) (hf : ∀ i : ι, Integrable (f i) μ) :
    (∫ x, ∑ i : ι, f i x ∂μ) = ∑ i : ι, ∫ x, f i x ∂μ := by
  classical
  have hsub : ∀ s : Finset ι, Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a).add ih
  have hgen : ∀ s : Finset ι, (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [integral_add (hf a) (hsub s), ih]
  exact hgen Finset.univ

private lemma integrableOn_acGrad_perturbation' {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_supp : HasCompactSupport η)
    {u w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hw_int : IntegrableOn w Ω volume) :
    IntegrableOn (fun x ↦ η x • acGrad Ω u x + outerProd (scalarGrad η x) (w x)) Ω volume := by
  obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hη_supp
  obtain ⟨Cfd, hCfd⟩ :=
    (hη.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hη_supp.fderiv (𝕜 := ℝ))
  have hac : IntegrableOn (fun x ↦ η x • acGrad Ω u x) Ω volume := by
    refine ((integrableOn_acGrad Ω u).norm.const_mul Cη).mono'
      (hη.continuous.aestronglyMeasurable.smul (measurable_acGrad Ω u).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hCη x) (norm_nonneg _)
  have hsc_cont : Continuous (scalarGrad η) := by
    have heq : scalarGrad η = fun x ↦
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦
          fderiv ℝ η x (EuclideanSpace.single j (1 : ℝ)) := by
      ext x j
      exact (hη.differentiable one_ne_zero x).lineDeriv_eq_fderiv
    rw [heq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun j ↦ (hη.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hout : IntegrableOn (fun x ↦ outerProd (scalarGrad η x) (w x)) Ω volume := by
    refine (hw_int.norm.const_mul (2 * Cfd)).mono'
      (continuous_outerProd.comp_aestronglyMeasurable
        (hsc_cont.aestronglyMeasurable.prodMk hw_int.aestronglyMeasurable))
      (ae_of_all _ fun x ↦ ?_)
    have hd : DifferentiableAt ℝ η x := (hη.differentiable one_ne_zero) x
    calc ‖outerProd (scalarGrad η x) (w x)‖
        ≤ Real.sqrt 2 * ‖scalarGrad η x‖ * ‖w x‖ := norm_outerProd_le _ _
      _ ≤ Real.sqrt 2 * (Real.sqrt 2 * ‖fderiv ℝ η x‖) * ‖w x‖ := by
          gcongr; exact norm_scalarGrad_le hd
      _ ≤ Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖w x‖ := by
          gcongr; exact hCfd x
      _ = 2 * Cfd * ‖w x‖ := by
          calc Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖w x‖
              = (Real.sqrt 2 * Real.sqrt 2) * Cfd * ‖w x‖ := by ring
            _ = 2 * Cfd * ‖w x‖ := by rw [Real.mul_self_sqrt (by norm_num)]
  exact hac.add hout

private lemma continuous_fderiv_apply {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f] :
    Continuous (fun pq : Matrix (Fin 2) (Fin N) ℝ × Matrix (Fin 2) (Fin N) ℝ ↦
      fderiv ℝ f pq.1 pq.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨p₀, q₀⟩
  exact ((hf.contDiff.continuous_fderiv two_ne_zero).continuousAt.comp
    continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt

/-- **Equation `(2.8)` of Bildhauer–Fuchs (`arXiv:2610.14321`)**: First variation identity along
`u₂ - u₁` for an entire local minimizer `u₁` and a smooth comparison map `u₂ ∈ C²(ℝ², ℝᴺ)`. -/
theorem firstVariation_diff_eq_zero {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {u₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu₁ : IsEntireLocalMinimizer f u₁)
    {u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu₂_cd : ContDiff ℝ 2 u₂)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη_cd : ContDiff ℝ 2 η)
    (hη_supp : HasCompactSupport η) (hη_sub : tsupport η ⊆ Ω) :
    -(∫ x in Ω, fderiv ℝ f (acGrad Ω u₁ x)
        (η x • (gradMatrix u₂ x - acGrad Ω u₁ x) +
          outerProd (scalarGrad η x) (u₂ x - u₁ x))) +
      ∫ x : Ω, η x.1 * recessionIntegrand f (singularPolar Ω u₁ x)
        ∂(singularGradVar Ω u₁) = 0 := by
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) := fun x ↦ η x • u₂ x
  have hψ_cd : ContDiff ℝ 2 ψ := hη_cd.smul hu₂_cd
  have hψ_supp : HasCompactSupport ψ := hη_supp.smul_right
  have hψ_sub : tsupport ψ ⊆ Ω := (tsupport_smul_subset_left η u₂).trans hη_sub
  have hel := eulerLagrange_nonSmooth_test hu₁ hΩ hψ_cd hψ_supp hψ_sub
  have hfv := firstVariation_eq_zero hu₁ hΩ (hη_cd.of_le (by simp)) hη_supp hη_sub
  have hdiff_pt : ∀ x,
      fderiv ℝ f (acGrad Ω u₁ x)
        (η x • (gradMatrix u₂ x - acGrad Ω u₁ x) +
          outerProd (scalarGrad η x) (u₂ x - u₁ x)) =
      fderiv ℝ f (acGrad Ω u₁ x) (gradMatrix ψ x) -
        fderiv ℝ f (acGrad Ω u₁ x)
          (η x • acGrad Ω u₁ x + outerProd (scalarGrad η x) (u₁ x)) := by
    intro x
    have hmat : η x • (gradMatrix u₂ x - acGrad Ω u₁ x) +
          outerProd (scalarGrad η x) (u₂ x - u₁ x) =
        gradMatrix ψ x - (η x • acGrad Ω u₁ x + outerProd (scalarGrad η x) (u₁ x)) := by
      ext j k
      have hgm := gradMatrix_smul_cutoff (hη_cd.of_le (by simp)) hu₂_cd x
      have hjk := congrFun (congrFun hgm j) k
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, outerProd_apply,
        PiLp.sub_apply, smul_eq_mul] at hjk ⊢
      linarith
    rw [hmat, map_sub]
  obtain ⟨A_fd, _, hfd⟩ := hf.norm_fderiv_le
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 R :=
    hR.trans Metric.ball_subset_closedBall
  have hcont_fd := continuous_fderiv_apply (f := f)
  have hint1 : IntegrableOn
      (fun x ↦ fderiv ℝ f (acGrad Ω u₁ x) (gradMatrix ψ x)) Ω volume := by
    have hgm_int : IntegrableOn (gradMatrix ψ) Ω volume :=
      ((continuous_gradMatrix hψ_cd).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set hsub
    refine (hgm_int.norm.const_mul A_fd).mono'
      (hcont_fd.comp_aestronglyMeasurable
        ((measurable_acGrad Ω u₁).aestronglyMeasurable.prodMk
          (continuous_gradMatrix hψ_cd).aestronglyMeasurable))
      (ae_of_all _ fun x ↦ ?_)
    calc |fderiv ℝ f (acGrad Ω u₁ x) (gradMatrix ψ x)|
          = ‖fderiv ℝ f (acGrad Ω u₁ x) (gradMatrix ψ x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ f (acGrad Ω u₁ x)‖ * ‖gradMatrix ψ x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ A_fd * ‖gradMatrix ψ x‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
  obtain ⟨hu₁_int, _⟩ :=
    MeasureTheory.hasDistributionalDeriv_def.1 (hu₁.memBVLoc Ω hΩ).hasDistributionalDeriv
  have hint2 : IntegrableOn
      (fun x ↦ fderiv ℝ f (acGrad Ω u₁ x)
        (η x • acGrad Ω u₁ x + outerProd (scalarGrad η x) (u₁ x))) Ω volume := by
    have hG := integrableOn_acGrad_perturbation' (hη_cd.of_le (by simp)) hη_supp
      (u := u₁) (w := u₁) hu₁_int
    refine (hG.norm.const_mul A_fd).mono'
      (hcont_fd.comp_aestronglyMeasurable
        ((measurable_acGrad Ω u₁).aestronglyMeasurable.prodMk hG.aestronglyMeasurable))
      (ae_of_all _ fun x ↦ ?_)
    calc |fderiv ℝ f (acGrad Ω u₁ x) _|
          = ‖fderiv ℝ f (acGrad Ω u₁ x) _‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ f (acGrad Ω u₁ x)‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ A_fd * ‖_‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
  have hint_eq :
      (∫ x in Ω, fderiv ℝ f (acGrad Ω u₁ x)
        (η x • (gradMatrix u₂ x - acGrad Ω u₁ x) +
          outerProd (scalarGrad η x) (u₂ x - u₁ x))) =
      (∫ x in Ω, fderiv ℝ f (acGrad Ω u₁ x) (gradMatrix ψ x)) -
        ∫ x in Ω, fderiv ℝ f (acGrad Ω u₁ x)
          (η x • acGrad Ω u₁ x + outerProd (scalarGrad η x) (u₁ x)) := by
    rw [← integral_sub hint1 hint2]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ hdiff_pt x
  rw [hint_eq, hel, zero_sub, neg_neg]
  exact hfv

/-- **Equation `(2.11)` of Bildhauer–Fuchs (`arXiv:2610.14321`)**: Upper variational inequality for
a `C²` entire local minimizer `u₂` tested against `u₁ ∈ BV_loc(ℝ², ℝᴺ)` with nonnegative cutoff
`η ≥ 0`. -/
theorem firstVariation_smooth_diff_le {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {u₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu₁ : MemBVLoc u₁)
    {u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu₂_cd : ContDiff ℝ 2 u₂) (hu₂_min : IsEntireLocalMinimizer f u₂)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη_cd : ContDiff ℝ 2 η)
    (hη_supp : HasCompactSupport η) (hη_sub : tsupport η ⊆ Ω)
    (hη_nonneg : ∀ x, 0 ≤ η x) :
    (∫ x in Ω, fderiv ℝ f (gradMatrix u₂ x)
      (η x • (gradMatrix u₂ x - acGrad Ω u₁ x) +
        outerProd (scalarGrad η x) (u₂ x - u₁ x))) ≤
      ∫ x : Ω, η x.1 * recessionIntegrand f (singularPolar Ω u₁ x)
        ∂(singularGradVar Ω u₁) := by
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) := fun x ↦ η x • u₂ x
  have hψ_cd : ContDiff ℝ 2 ψ := hη_cd.smul hu₂_cd
  have hψ_supp : HasCompactSupport ψ := hη_supp.smul_right
  have hψ_sub : tsupport ψ ⊆ Ω := (tsupport_smul_subset_left η u₂).trans hη_sub
  have hel := eulerLagrange_contDiff hu₂_cd hu₂_min hΩ hψ_cd hψ_supp hψ_sub
  have hgg := bv_gauss_green_gradMatrix hu₁ hu₂_cd hu₂_min hΩ
    (hη_cd.of_le (by simp)) hη_supp hη_sub
  obtain ⟨A_fd, _, hfd⟩ := hf.norm_fderiv_le
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 R :=
    hR.trans Metric.ball_subset_closedBall
  have hcont_fd := continuous_fderiv_apply (f := f)
  have hint_el : IntegrableOn
      (fun x ↦ fderiv ℝ f (gradMatrix u₂ x) (gradMatrix ψ x)) Ω volume := by
    have hgm_int : IntegrableOn (gradMatrix ψ) Ω volume :=
      ((continuous_gradMatrix hψ_cd).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set hsub
    refine (hgm_int.norm.const_mul A_fd).mono'
      (hcont_fd.comp_aestronglyMeasurable
        ((continuous_gradMatrix hu₂_cd).aestronglyMeasurable.prodMk
          (continuous_gradMatrix hψ_cd).aestronglyMeasurable))
      (ae_of_all _ fun x ↦ ?_)
    calc |fderiv ℝ f (gradMatrix u₂ x) (gradMatrix ψ x)|
          = ‖fderiv ℝ f (gradMatrix u₂ x) (gradMatrix ψ x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ f (gradMatrix u₂ x)‖ * ‖gradMatrix ψ x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ A_fd * ‖gradMatrix ψ x‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
  obtain ⟨hu₁_int, _⟩ :=
    MeasureTheory.hasDistributionalDeriv_def.1
      (hu₁ Ω hΩ : MeasureTheory.MemBVVec Ω u₁).hasDistributionalDeriv
  have hint_gg : IntegrableOn
      (fun x ↦ fderiv ℝ f (gradMatrix u₂ x)
        (η x • acGrad Ω u₁ x + outerProd (scalarGrad η x) (u₁ x))) Ω volume := by
    have hG := integrableOn_acGrad_perturbation' (hη_cd.of_le (by simp)) hη_supp
      (u := u₁) (w := u₁) hu₁_int
    refine (hG.norm.const_mul A_fd).mono'
      (hcont_fd.comp_aestronglyMeasurable
        ((continuous_gradMatrix hu₂_cd).aestronglyMeasurable.prodMk hG.aestronglyMeasurable))
      (ae_of_all _ fun x ↦ ?_)
    calc |fderiv ℝ f (gradMatrix u₂ x) _|
          = ‖fderiv ℝ f (gradMatrix u₂ x) _‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ f (gradMatrix u₂ x)‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ A_fd * ‖_‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
  have hdiff_eq :
      (∫ x in Ω, fderiv ℝ f (gradMatrix u₂ x)
        (η x • (gradMatrix u₂ x - acGrad Ω u₁ x) +
          outerProd (scalarGrad η x) (u₂ x - u₁ x))) =
      ∫ x : Ω, η x.1 * fderiv ℝ f (gradMatrix u₂ x.1) (singularPolar Ω u₁ x)
        ∂(singularGradVar Ω u₁) := by
    have hsub_int :
        (∫ x in Ω, fderiv ℝ f (gradMatrix u₂ x)
          (η x • (gradMatrix u₂ x - acGrad Ω u₁ x) +
            outerProd (scalarGrad η x) (u₂ x - u₁ x))) =
        (∫ x in Ω, fderiv ℝ f (gradMatrix u₂ x) (gradMatrix ψ x)) -
          ∫ x in Ω, fderiv ℝ f (gradMatrix u₂ x)
            (η x • acGrad Ω u₁ x + outerProd (scalarGrad η x) (u₁ x)) := by
      rw [← integral_sub hint_el hint_gg]
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
      have hmat : η x • (gradMatrix u₂ x - acGrad Ω u₁ x) +
            outerProd (scalarGrad η x) (u₂ x - u₁ x) =
          gradMatrix ψ x - (η x • acGrad Ω u₁ x + outerProd (scalarGrad η x) (u₁ x)) := by
        ext j k
        have hgm := gradMatrix_smul_cutoff (hη_cd.of_le (by simp)) hu₂_cd x
        have hjk := congrFun (congrFun hgm j) k
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, outerProd_apply,
          PiLp.sub_apply, smul_eq_mul] at hjk ⊢
        linarith
      rw [hmat, map_sub]
    have hgg_split :
        (∫ x in Ω, fderiv ℝ f (gradMatrix u₂ x)
          (η x • acGrad Ω u₁ x + outerProd (scalarGrad η x) (u₁ x))) =
        (∫ x in Ω, fderiv ℝ f (gradMatrix u₂ x) (outerProd (scalarGrad η x) (u₁ x))) +
          ∫ x in Ω, η x * fderiv ℝ f (gradMatrix u₂ x) (acGrad Ω u₁ x) := by
      obtain ⟨Cη, hCη⟩ := hη_cd.continuous.bounded_above_of_compact_support hη_supp
      obtain ⟨Cfd, hCfd⟩ :=
        (hη_cd.continuous_fderiv two_ne_zero).bounded_above_of_compact_support (hη_supp.fderiv ℝ)
      have hsc_cont : Continuous (scalarGrad η) := by
        have heq : scalarGrad η = fun x ↦
            (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦
              fderiv ℝ η x (EuclideanSpace.single j (1 : ℝ)) := by
          ext x j
          exact (hη_cd.differentiable two_ne_zero x).lineDeriv_eq_fderiv
        rw [heq]
        exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
          (continuous_pi fun j ↦ (hη_cd.continuous_fderiv two_ne_zero).clm_apply continuous_const)
      have hint_a : IntegrableOn
          (fun x ↦ fderiv ℝ f (gradMatrix u₂ x) (outerProd (scalarGrad η x) (u₁ x))) Ω volume := by
        have hout : IntegrableOn (fun x ↦ outerProd (scalarGrad η x) (u₁ x)) Ω volume := by
          refine (hu₁_int.norm.const_mul (2 * Cfd)).mono'
            (continuous_outerProd.comp_aestronglyMeasurable
              (hsc_cont.aestronglyMeasurable.prodMk hu₁_int.aestronglyMeasurable))
            (ae_of_all _ fun x ↦ ?_)
          have hd : DifferentiableAt ℝ η x := (hη_cd.differentiable two_ne_zero) x
          calc ‖outerProd (scalarGrad η x) (u₁ x)‖
              ≤ Real.sqrt 2 * ‖scalarGrad η x‖ * ‖u₁ x‖ := norm_outerProd_le _ _
            _ ≤ Real.sqrt 2 * (Real.sqrt 2 * ‖fderiv ℝ η x‖) * ‖u₁ x‖ := by
                gcongr; exact norm_scalarGrad_le hd
            _ ≤ Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖u₁ x‖ := by
                gcongr; exact hCfd x
            _ = 2 * Cfd * ‖u₁ x‖ := by
                calc Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖u₁ x‖
                    = (Real.sqrt 2 * Real.sqrt 2) * Cfd * ‖u₁ x‖ := by ring
                  _ = 2 * Cfd * ‖u₁ x‖ := by rw [Real.mul_self_sqrt (by norm_num)]
        refine (hout.norm.const_mul A_fd).mono'
          (hcont_fd.comp_aestronglyMeasurable
            ((continuous_gradMatrix hu₂_cd).aestronglyMeasurable.prodMk
              hout.aestronglyMeasurable))
          (ae_of_all _ fun x ↦ ?_)
        calc |fderiv ℝ f (gradMatrix u₂ x) _|
              = ‖fderiv ℝ f (gradMatrix u₂ x) _‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ f (gradMatrix u₂ x)‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ A_fd * ‖_‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
      have hint_b : IntegrableOn
          (fun x ↦ η x * fderiv ℝ f (gradMatrix u₂ x) (acGrad Ω u₁ x)) Ω volume := by
        have hac_fd : IntegrableOn
            (fun x ↦ fderiv ℝ f (gradMatrix u₂ x) (acGrad Ω u₁ x)) Ω volume := by
          refine ((integrableOn_acGrad Ω u₁).norm.const_mul A_fd).mono'
            (hcont_fd.comp_aestronglyMeasurable
              ((continuous_gradMatrix hu₂_cd).aestronglyMeasurable.prodMk
                (measurable_acGrad Ω u₁).aestronglyMeasurable))
            (ae_of_all _ fun x ↦ ?_)
          calc |fderiv ℝ f (gradMatrix u₂ x) _|
                = ‖fderiv ℝ f (gradMatrix u₂ x) _‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ f (gradMatrix u₂ x)‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ A_fd * ‖_‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
        exact hac_fd.bdd_mul hη_cd.continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ hCη x)
      rw [← integral_add hint_a hint_b]
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
      rw [map_add, map_smul, smul_eq_mul, add_comm]
    rw [hsub_int, hel, zero_sub, hgg_split]
    linarith
  rw [hdiff_eq]
  obtain ⟨Cη, hCη⟩ := hη_cd.continuous.bounded_above_of_compact_support hη_supp
  have hint_lhs : Integrable
      (fun x : Ω ↦ η x.1 * fderiv ℝ f (gradMatrix u₂ x.1) (singularPolar Ω u₁ x))
      (singularGradVar Ω u₁) := by
    have hpol_fd : Integrable
        (fun x : Ω ↦ fderiv ℝ f (gradMatrix u₂ x.1) (singularPolar Ω u₁ x))
        (singularGradVar Ω u₁) := by
      refine ((integrable_singularPolar Ω u₁).norm.const_mul A_fd).mono'
        (hcont_fd.comp_aestronglyMeasurable
          (((continuous_gradMatrix hu₂_cd).comp continuous_subtype_val).aestronglyMeasurable.prodMk
            (measurable_singularPolar Ω u₁).aestronglyMeasurable))
        (ae_of_all _ fun x ↦ ?_)
      calc |fderiv ℝ f (gradMatrix u₂ x.1) (singularPolar Ω u₁ x)|
            = ‖fderiv ℝ f (gradMatrix u₂ x.1) (singularPolar Ω u₁ x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ f (gradMatrix u₂ x.1)‖ * ‖singularPolar Ω u₁ x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ A_fd * ‖singularPolar Ω u₁ x‖ :=
              mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
    refine (hpol_fd.bdd_mul
      (hη_cd.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (ae_of_all _ fun x ↦ hCη x.1)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.comp_apply]
  have hint_rhs : Integrable
      (fun x : Ω ↦ η x.1 * recessionIntegrand f (singularPolar Ω u₁ x))
      (singularGradVar Ω u₁) :=
    (integrable_comp_singularPolar (f := f) Ω u₁).bdd_mul
      (hη_cd.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (ae_of_all _ fun x ↦ hCη x.1)
  refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hη_nonneg x.1)
  by_cases hp : singularPolar Ω u₁ x = 0
  · simp [hp]
  · exact (fderiv_lt_recessionIntegrand (gradMatrix u₂ x.1) hp).le

/-- **Theorem 2.1 and Remark 2.2 of Bildhauer–Fuchs (`arXiv:2610.14321`, generalized)**: If `f`
satisfies `(1.2)`–`(1.4)`, and `u₁, u₂ ∈ BV_loc(ℝ², ℝᴺ)` are entire local minimizers with
`u₁ - u₂ ∈ L^∞(ℝ², ℝᴺ)` and at least one `uᵢ ∈ C²(ℝ², ℝᴺ)`, then `u₁ - u₂` is almost everywhere
constant. -/
theorem uniqueness_of_isEntireLocalMinimizer {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu₁ : IsEntireLocalMinimizer f u₁) (hu₂ : IsEntireLocalMinimizer f u₂)
    {Mw : ℝ} (hdiff_bdd : ∀ᵐ x ∂volume, ‖u₁ x - u₂ x‖ ≤ Mw)
    (hsmooth : ContDiff ℝ 2 u₁ ∨ ContDiff ℝ 2 u₂) :
    ∃ c : EuclideanSpace ℝ (Fin N), (fun x ↦ u₁ x - u₂ x) =ᵐ[volume] fun _ ↦ c := by
  suffices hmain : ∀ (v₁ v₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)),
      IsEntireLocalMinimizer f v₁ → IsEntireLocalMinimizer f v₂ →
      ContDiff ℝ 2 v₂ → (∀ᵐ x ∂volume, ‖v₂ x - v₁ x‖ ≤ Mw) →
      ∃ c : EuclideanSpace ℝ (Fin N), (fun x ↦ v₁ x - v₂ x) =ᵐ[volume] fun _ ↦ c by
    rcases hsmooth with hu₁_cd | hu₂_cd
    · obtain ⟨c, hc⟩ := hmain u₂ u₁ hu₂ hu₁ hu₁_cd hdiff_bdd
      refine ⟨-c, ?_⟩
      filter_upwards [hc] with x hx
      have hneg : u₁ x - u₂ x = -(u₂ x - u₁ x) := (neg_sub _ _).symm
      rw [hneg, hx]
    · refine hmain u₁ u₂ hu₁ hu₂ hu₂_cd ?_
      filter_upwards [hdiff_bdd] with x hx
      rwa [norm_sub_rev]
  intro v₁ v₂ hv₁ hv₂ hv₂_cd hw_bdd
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) := fun x ↦ v₂ x - v₁ x
  let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin N) ℝ := globalAcGrad v₁
  let P : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin N) ℝ :=
    fun x ↦ gradMatrix v₂ x - globalAcGrad v₁ x
  have hP_meas : Measurable P :=
    (continuous_gradMatrix hv₂_cd).measurable.sub (measurable_globalAcGrad v₁)
  have hw_meas : AEStronglyMeasurable w volume :=
    hv₂_cd.continuous.aestronglyMeasurable.sub
      (locallyIntegrable_of_memBVLoc hv₁.memBVLoc).aestronglyMeasurable
  obtain ⟨A_fd, _, hfd⟩ := hf.norm_fderiv_le
  have hcont_fd := continuous_fderiv_apply (f := f)
  have hcacc : ∀ R : ℝ, 0 < R →
      let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
        ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
      let η := radialCutoff R
      IntegrableOn (fun x ↦ hessianAvgForm f (A x) (P x) (P x)) Ω volume ∧
      (∫ x in Ω, (η x) ^ 2 * hessianAvgForm f (A x) (P x) (P x)) + (0 : ℝ) ≤
        -2 * ∫ x in Ω, η x * hessianAvgBilin f (A x) (P x) (P x)
          (outerProd (scalarGrad η x) (w x)) := by
    intro R hR
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
    let η := radialCutoff R
    have hA_ae : A =ᵐ[volume.restrict Ω] acGrad Ω v₁ :=
      globalAcGrad_ae_eq_acGrad Metric.isBounded_ball hv₁.memBVLoc
    have hP_ae : P =ᵐ[volume.restrict Ω] fun x ↦ gradMatrix v₂ x - acGrad Ω v₁ x := by
      filter_upwards [hA_ae] with x hx
      change gradMatrix v₂ x - A x = gradMatrix v₂ x - acGrad Ω v₁ x
      rw [hx]
    have hgm_int : IntegrableOn (gradMatrix v₂) Ω volume :=
      ((continuous_gradMatrix hv₂_cd).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * R))).mono_set Metric.ball_subset_closedBall
    have hdiff_int : IntegrableOn (fun x ↦ gradMatrix v₂ x - acGrad Ω v₁ x) Ω volume :=
      hgm_int.sub (integrableOn_acGrad Ω v₁)
    have hint_ac : IntegrableOn (fun x ↦ hessianAvgForm f (A x) (P x) (P x)) Ω volume := by
      have hint_u : IntegrableOn
          (fun x ↦ (fderiv ℝ f (gradMatrix v₂ x) - fderiv ℝ f (acGrad Ω v₁ x))
            (gradMatrix v₂ x - acGrad Ω v₁ x)) Ω volume := by
        refine (hdiff_int.norm.const_mul (2 * A_fd)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
        · exact (hcont_fd.comp_aestronglyMeasurable
            ((continuous_gradMatrix hv₂_cd).aestronglyMeasurable.prodMk
              hdiff_int.aestronglyMeasurable)).sub
            (hcont_fd.comp_aestronglyMeasurable
              ((measurable_acGrad Ω v₁).aestronglyMeasurable.prodMk
                hdiff_int.aestronglyMeasurable))
        · simp only [sub_apply, Real.norm_eq_abs]
          have h1 : ‖fderiv ℝ f (gradMatrix v₂ x) (gradMatrix v₂ x - acGrad Ω v₁ x)‖ ≤
              A_fd * ‖gradMatrix v₂ x - acGrad Ω v₁ x‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _))
          have h2 : ‖fderiv ℝ f (acGrad Ω v₁ x) (gradMatrix v₂ x - acGrad Ω v₁ x)‖ ≤
              A_fd * ‖gradMatrix v₂ x - acGrad Ω v₁ x‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _))
          exact (abs_sub _ _).trans (by
            linarith [Real.norm_eq_abs
              (fderiv ℝ f (gradMatrix v₂ x) (gradMatrix v₂ x - acGrad Ω v₁ x)),
              Real.norm_eq_abs
                (fderiv ℝ f (acGrad Ω v₁ x) (gradMatrix v₂ x - acGrad Ω v₁ x))])
      refine hint_u.congr_fun_ae ?_
      filter_upwards [hA_ae, hP_ae] with x hxA hxP
      have hsum : acGrad Ω v₁ x + (gradMatrix v₂ x - acGrad Ω v₁ x) = gradMatrix v₂ x :=
        add_sub_cancel _ _
      rw [hxA, hxP]
      conv_lhs =>
        arg 1
        arg 1
        rw [← hsum]
      rw [hessianAvgForm_def, ← hessianAvgBilin_def]
      exact fderiv_sub_eq_hessianAvgBilin (f := f) _ _ _
    refine ⟨hint_ac, ?_⟩
    have hη1_cd : ContDiff ℝ 2 (radialCutoff R) := (contDiff_radialCutoff R).of_le (by simp)
    have hη2_cd : ContDiff ℝ 2 (fun x ↦ η x ^ 2) := by
      simpa only [sq] using hη1_cd.mul hη1_cd
    have hη2_supp : HasCompactSupport (fun x ↦ η x ^ 2) :=
      (hasCompactSupport_radialCutoff hR).mul_left
    have hη2_sub : tsupport (fun x ↦ η x ^ 2) ⊆ Ω := by
      have heq : (fun x ↦ η x ^ 2) = η * η := by ext x; simp [sq]
      rw [heq]
      exact (tsupport_mul_subset_left (f := η) (g := η)).trans (tsupport_radialCutoff_subset hR)
    have h28 := firstVariation_diff_eq_zero hv₁ hv₂_cd (Ω := Ω) Metric.isBounded_ball
      hη2_cd hη2_supp hη2_sub
    have h211 := firstVariation_smooth_diff_le hv₁.memBVLoc hv₂_cd hv₂ (Ω := Ω)
      Metric.isBounded_ball hη2_cd hη2_supp hη2_sub fun x ↦ sq_nonneg _
    have hgrad_η2 : ∀ x, scalarGrad (fun y ↦ η y ^ 2) x = (2 * η x) • scalarGrad η x :=
      scalarGrad_sq (hη1_cd.of_le (by simp))
    obtain ⟨Cη, hCη⟩ := hη1_cd.continuous.bounded_above_of_compact_support
      (hasCompactSupport_radialCutoff hR)
    obtain ⟨Cfd, hCfd⟩ :=
      (hη1_cd.continuous_fderiv two_ne_zero).bounded_above_of_compact_support
        ((hasCompactSupport_radialCutoff hR).fderiv (𝕜 := ℝ))
    obtain ⟨hv₁_int, _⟩ :=
      MeasureTheory.hasDistributionalDeriv_def.1
        (hv₁.memBVLoc Ω Metric.isBounded_ball).hasDistributionalDeriv
    have hv₂_int : IntegrableOn v₂ Ω volume :=
      (hv₂_cd.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * R))).mono_set Metric.ball_subset_closedBall
    have hw_int : IntegrableOn w Ω volume := hv₂_int.sub hv₁_int
    have hsc_cont : Continuous (scalarGrad η) := by
      have heq : scalarGrad η = fun x ↦
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦
            fderiv ℝ η x (EuclideanSpace.single j (1 : ℝ)) := by
        ext x j
        exact (hη1_cd.differentiable two_ne_zero x).lineDeriv_eq_fderiv
      rw [heq]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun j ↦
          (hη1_cd.continuous_fderiv two_ne_zero).clm_apply continuous_const)
    have hout_int : IntegrableOn (fun x ↦ outerProd (scalarGrad η x) (w x)) Ω volume := by
      refine (hw_int.norm.const_mul (2 * Cfd)).mono'
        (continuous_outerProd.comp_aestronglyMeasurable
          (hsc_cont.aestronglyMeasurable.prodMk hw_int.aestronglyMeasurable))
        (ae_of_all _ fun x ↦ ?_)
      have hd : DifferentiableAt ℝ η x := (hη1_cd.differentiable two_ne_zero) x
      calc ‖outerProd (scalarGrad η x) (w x)‖
          ≤ Real.sqrt 2 * ‖scalarGrad η x‖ * ‖w x‖ := norm_outerProd_le _ _
        _ ≤ Real.sqrt 2 * (Real.sqrt 2 * ‖fderiv ℝ η x‖) * ‖w x‖ := by
            gcongr; exact norm_scalarGrad_le hd
        _ ≤ Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖w x‖ := by
            gcongr; exact hCfd x
        _ = 2 * Cfd * ‖w x‖ := by
            calc Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖w x‖
                = (Real.sqrt 2 * Real.sqrt 2) * Cfd * ‖w x‖ := by ring
              _ = 2 * Cfd * ‖w x‖ := by rw [Real.mul_self_sqrt (by norm_num)]
    have hsplit_28 :
        (∫ x in Ω, fderiv ℝ f (acGrad Ω v₁ x)
          ((η x ^ 2) • (gradMatrix v₂ x - acGrad Ω v₁ x) +
            outerProd (scalarGrad (fun y ↦ η y ^ 2) x) (w x))) =
        (∫ x in Ω, (η x) ^ 2 * fderiv ℝ f (gradMatrix v₂ x) (gradMatrix v₂ x - acGrad Ω v₁ x)) -
          (∫ x in Ω, (η x) ^ 2 * hessianAvgForm f (A x) (P x) (P x)) +
          2 * ∫ x in Ω, η x * fderiv ℝ f (acGrad Ω v₁ x) (outerProd (scalarGrad η x) (w x)) := by
      have hint_a1 : IntegrableOn
          (fun x ↦ (η x) ^ 2 * fderiv ℝ f (acGrad Ω v₁ x) (gradMatrix v₂ x - acGrad Ω v₁ x))
          Ω volume := by
        have h1 : IntegrableOn
            (fun x ↦ fderiv ℝ f (acGrad Ω v₁ x) (gradMatrix v₂ x - acGrad Ω v₁ x)) Ω volume := by
          refine (hdiff_int.norm.const_mul A_fd).mono'
            (hcont_fd.comp_aestronglyMeasurable
              ((measurable_acGrad Ω v₁).aestronglyMeasurable.prodMk hdiff_int.aestronglyMeasurable))
            (ae_of_all _ fun x ↦ ?_)
          calc |fderiv ℝ f (acGrad Ω v₁ x) _|
                = ‖fderiv ℝ f (acGrad Ω v₁ x) _‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ f (acGrad Ω v₁ x)‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ A_fd * ‖_‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
        exact h1.bdd_mul (c := Cη ^ 2)
          ((contDiff_radialCutoff R).continuous.pow 2).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hCη x) 2)
      have hint_a2 : IntegrableOn
          (fun x ↦ 2 * (η x * fderiv ℝ f (acGrad Ω v₁ x) (outerProd (scalarGrad η x) (w x))))
          Ω volume := by
        have h1 : IntegrableOn
            (fun x ↦ fderiv ℝ f (acGrad Ω v₁ x) (outerProd (scalarGrad η x) (w x))) Ω volume := by
          refine (hout_int.norm.const_mul A_fd).mono'
            (hcont_fd.comp_aestronglyMeasurable
              ((measurable_acGrad Ω v₁).aestronglyMeasurable.prodMk hout_int.aestronglyMeasurable))
            (ae_of_all _ fun x ↦ ?_)
          calc |fderiv ℝ f (acGrad Ω v₁ x) _|
                = ‖fderiv ℝ f (acGrad Ω v₁ x) _‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ f (acGrad Ω v₁ x)‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ A_fd * ‖_‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
        exact (h1.bdd_mul (contDiff_radialCutoff R).continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ hCη x)).const_mul 2
      have hcongr1 :
          (∫ x in Ω, fderiv ℝ f (acGrad Ω v₁ x)
            ((η x ^ 2) • (gradMatrix v₂ x - acGrad Ω v₁ x) +
              outerProd (scalarGrad (fun y ↦ η y ^ 2) x) (w x))) =
          (∫ x in Ω, (η x) ^ 2 * fderiv ℝ f (acGrad Ω v₁ x) (gradMatrix v₂ x - acGrad Ω v₁ x)) +
            2 * ∫ x in Ω, η x * fderiv ℝ f (acGrad Ω v₁ x) (outerProd (scalarGrad η x) (w x)) := by
        rw [← integral_const_mul, ← integral_add hint_a1 hint_a2]
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
        rw [hgrad_η2 x, outerProd_smul_left, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring
      have hcongr2 :
          (∫ x in Ω, (η x) ^ 2 * fderiv ℝ f (gradMatrix v₂ x) (gradMatrix v₂ x - acGrad Ω v₁ x)) -
            (∫ x in Ω, (η x) ^ 2 * hessianAvgForm f (A x) (P x) (P x)) =
          ∫ x in Ω, (η x) ^ 2 * fderiv ℝ f (acGrad Ω v₁ x) (gradMatrix v₂ x - acGrad Ω v₁ x) := by
        have hint_v2 : IntegrableOn
            (fun x ↦ (η x) ^ 2 * fderiv ℝ f (gradMatrix v₂ x) (gradMatrix v₂ x - acGrad Ω v₁ x))
            Ω volume := by
          have h1 : IntegrableOn
              (fun x ↦ fderiv ℝ f (gradMatrix v₂ x) (gradMatrix v₂ x - acGrad Ω v₁ x))
              Ω volume := by
            refine (hdiff_int.norm.const_mul A_fd).mono'
              (hcont_fd.comp_aestronglyMeasurable
                ((continuous_gradMatrix hv₂_cd).aestronglyMeasurable.prodMk
                  hdiff_int.aestronglyMeasurable))
              (ae_of_all _ fun x ↦ ?_)
            calc |fderiv ℝ f (gradMatrix v₂ x) _|
                  = ‖fderiv ℝ f (gradMatrix v₂ x) _‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖fderiv ℝ f (gradMatrix v₂ x)‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ A_fd * ‖_‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
          exact h1.bdd_mul (c := Cη ^ 2)
            ((contDiff_radialCutoff R).continuous.pow 2).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (hCη x) 2)
        have hint_hs : IntegrableOn
            (fun x ↦ (η x) ^ 2 * hessianAvgForm f (A x) (P x) (P x)) Ω volume :=
          hint_ac.bdd_mul (c := Cη ^ 2)
            ((contDiff_radialCutoff R).continuous.pow 2).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (hCη x) 2)
        rw [← integral_sub hint_v2 hint_hs]
        refine integral_congr_ae ?_
        filter_upwards [hA_ae, hP_ae] with x hxA hxP
        rw [hxA, hxP, hessianAvgForm_def, ← hessianAvgBilin_def, ← fderiv_sub_eq_hessianAvgBilin]
        simp only [add_sub_cancel]
        ring
      rw [hcongr1, hcongr2]
    have hsplit_211 :
        (∫ x in Ω, fderiv ℝ f (gradMatrix v₂ x)
          ((η x ^ 2) • (gradMatrix v₂ x - acGrad Ω v₁ x) +
            outerProd (scalarGrad (fun y ↦ η y ^ 2) x) (w x))) =
        (∫ x in Ω, (η x) ^ 2 * fderiv ℝ f (gradMatrix v₂ x) (gradMatrix v₂ x - acGrad Ω v₁ x)) +
          (2 * ∫ x in Ω, η x * hessianAvgBilin f (A x) (P x) (P x)
              (outerProd (scalarGrad η x) (w x))) +
          2 * ∫ x in Ω, η x * fderiv ℝ f (acGrad Ω v₁ x) (outerProd (scalarGrad η x) (w x)) := by
      have hint_b1 : IntegrableOn
          (fun x ↦ (η x) ^ 2 * fderiv ℝ f (gradMatrix v₂ x) (gradMatrix v₂ x - acGrad Ω v₁ x))
          Ω volume := by
        have h1 : IntegrableOn
            (fun x ↦ fderiv ℝ f (gradMatrix v₂ x) (gradMatrix v₂ x - acGrad Ω v₁ x)) Ω volume := by
          refine (hdiff_int.norm.const_mul A_fd).mono'
            (hcont_fd.comp_aestronglyMeasurable
              ((continuous_gradMatrix hv₂_cd).aestronglyMeasurable.prodMk
                hdiff_int.aestronglyMeasurable))
            (ae_of_all _ fun x ↦ ?_)
          calc |fderiv ℝ f (gradMatrix v₂ x) _|
                = ‖fderiv ℝ f (gradMatrix v₂ x) _‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ f (gradMatrix v₂ x)‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ A_fd * ‖_‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
        exact h1.bdd_mul (c := Cη ^ 2)
          ((contDiff_radialCutoff R).continuous.pow 2).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hCη x) 2)
      have hint_b2 : IntegrableOn
          (fun x ↦ 2 * (η x * fderiv ℝ f (gradMatrix v₂ x) (outerProd (scalarGrad η x) (w x))))
          Ω volume := by
        have h1 : IntegrableOn
            (fun x ↦ fderiv ℝ f (gradMatrix v₂ x) (outerProd (scalarGrad η x) (w x))) Ω volume := by
          refine (hout_int.norm.const_mul A_fd).mono'
            (hcont_fd.comp_aestronglyMeasurable
              ((continuous_gradMatrix hv₂_cd).aestronglyMeasurable.prodMk
                hout_int.aestronglyMeasurable))
            (ae_of_all _ fun x ↦ ?_)
          calc |fderiv ℝ f (gradMatrix v₂ x) _|
                = ‖fderiv ℝ f (gradMatrix v₂ x) _‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ f (gradMatrix v₂ x)‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ A_fd * ‖_‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
        exact (h1.bdd_mul (contDiff_radialCutoff R).continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ hCη x)).const_mul 2
      have hcongr1 :
          (∫ x in Ω, fderiv ℝ f (gradMatrix v₂ x)
            ((η x ^ 2) • (gradMatrix v₂ x - acGrad Ω v₁ x) +
              outerProd (scalarGrad (fun y ↦ η y ^ 2) x) (w x))) =
          (∫ x in Ω, (η x) ^ 2 * fderiv ℝ f (gradMatrix v₂ x) (gradMatrix v₂ x - acGrad Ω v₁ x)) +
            2 * ∫ x in Ω, η x * fderiv ℝ f (gradMatrix v₂ x)
              (outerProd (scalarGrad η x) (w x)) := by
        rw [← integral_const_mul, ← integral_add hint_b1 hint_b2]
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
        rw [hgrad_η2 x, outerProd_smul_left, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring
      have hint_ac_cross : IntegrableOn
          (fun x ↦ η x * fderiv ℝ f (acGrad Ω v₁ x) (outerProd (scalarGrad η x) (w x)))
          Ω volume := by
        have h1 : IntegrableOn
            (fun x ↦ fderiv ℝ f (acGrad Ω v₁ x) (outerProd (scalarGrad η x) (w x))) Ω volume := by
          refine (hout_int.norm.const_mul A_fd).mono'
            (hcont_fd.comp_aestronglyMeasurable
              ((measurable_acGrad Ω v₁).aestronglyMeasurable.prodMk hout_int.aestronglyMeasurable))
            (ae_of_all _ fun x ↦ ?_)
          calc |fderiv ℝ f (acGrad Ω v₁ x) _|
                = ‖fderiv ℝ f (acGrad Ω v₁ x) _‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ f (acGrad Ω v₁ x)‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ A_fd * ‖_‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
        exact h1.bdd_mul (contDiff_radialCutoff R).continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ hCη x)
      have hint_v2_cross : IntegrableOn
          (fun x ↦ η x * fderiv ℝ f (gradMatrix v₂ x) (outerProd (scalarGrad η x) (w x)))
          Ω volume := by
        have h1 : IntegrableOn
            (fun x ↦ fderiv ℝ f (gradMatrix v₂ x) (outerProd (scalarGrad η x) (w x))) Ω volume := by
          refine (hout_int.norm.const_mul A_fd).mono'
            (hcont_fd.comp_aestronglyMeasurable
              ((continuous_gradMatrix hv₂_cd).aestronglyMeasurable.prodMk
                hout_int.aestronglyMeasurable))
            (ae_of_all _ fun x ↦ ?_)
          calc |fderiv ℝ f (gradMatrix v₂ x) _|
                = ‖fderiv ℝ f (gradMatrix v₂ x) _‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ f (gradMatrix v₂ x)‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ A_fd * ‖_‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
        exact h1.bdd_mul (contDiff_radialCutoff R).continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ hCη x)
      have hcongr_cross :
          (∫ x in Ω, η x * hessianAvgBilin f (A x) (P x) (P x) (outerProd (scalarGrad η x) (w x))) =
          (∫ x in Ω, η x * fderiv ℝ f (gradMatrix v₂ x) (outerProd (scalarGrad η x) (w x))) -
            ∫ x in Ω, η x * fderiv ℝ f (acGrad Ω v₁ x) (outerProd (scalarGrad η x) (w x)) := by
        rw [← integral_sub hint_v2_cross hint_ac_cross]
        refine integral_congr_ae ?_
        filter_upwards [hA_ae, hP_ae] with x hxA hxP
        rw [hxA, hxP, ← fderiv_sub_eq_hessianAvgBilin]
        simp only [add_sub_cancel]
        ring
      rw [hcongr1, hcongr_cross]
      ring
    change -(∫ x in Ω, fderiv ℝ f (acGrad Ω v₁ x)
        ((η x ^ 2) • (gradMatrix v₂ x - acGrad Ω v₁ x) +
          outerProd (scalarGrad (fun y ↦ η y ^ 2) x) (w x))) +
      ∫ x : Ω, (η x.1 ^ 2) * recessionIntegrand f (singularPolar Ω v₁ x)
        ∂(singularGradVar Ω v₁) = 0 at h28
    change (∫ x in Ω, fderiv ℝ f (gradMatrix v₂ x)
        ((η x ^ 2) • (gradMatrix v₂ x - acGrad Ω v₁ x) +
          outerProd (scalarGrad (fun y ↦ η y ^ 2) x) (w x))) ≤
      ∫ x : Ω, (η x.1 ^ 2) * recessionIntegrand f (singularPolar Ω v₁ x)
        ∂(singularGradVar Ω v₁) at h211
    rw [hsplit_28] at h28
    rw [hsplit_211] at h211
    change (∫ x in Ω, η x ^ 2 * hessianAvgForm f (A x) (P x) (P x)) + 0 ≤
      -2 * ∫ x in Ω, η x * hessianAvgBilin f (A x) (P x) (P x)
        (outerProd (scalarGrad η x) (w x))
    linarith
  obtain ⟨hP0, _⟩ := ae_eq_zero_of_caccioppoli_ball (f := f)
    (measurable_globalAcGrad v₁) hP_meas hw_meas hw_bdd (fun _ ↦ 0) (fun _ _ ↦ le_rfl) hcacc
  have hac_eq : globalAcGrad v₁ =ᵐ[volume] gradMatrix v₂ := by
    filter_upwards [hP0] with x hx
    dsimp only [P, Pi.zero_apply] at hx
    exact (sub_eq_zero.1 hx).symm
  have hsing_zero : ∀ (Ω : Opens (EuclideanSpace ℝ (Fin 2))),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) → singularGradVar Ω v₁ = 0 := by
    intro Ω hΩ
    obtain ⟨R₁, hR₁⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
    let R₀ := max R₁ 1
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hΩB : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R₀ :=
      hR₁.trans (Metric.ball_subset_ball (le_max_left _ _))
    let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 (2 * R₀), Metric.isOpen_ball⟩
    let η := radialCutoff R₀
    have hη0_cd : ContDiff ℝ 2 (radialCutoff R₀) := (contDiff_radialCutoff R₀).of_le (by simp)
    have hac_B : acGrad B v₁ =ᵐ[volume.restrict B] gradMatrix v₂ :=
      (globalAcGrad_ae_eq_acGrad Metric.isBounded_ball hv₁.memBVLoc).symm.trans
        (ae_restrict_of_ae hac_eq)
    have hfv1 := firstVariation_eq_zero hv₁ (Ω := B) Metric.isBounded_ball
      (hη0_cd.of_le (by simp))
      (hasCompactSupport_radialCutoff hR₀_pos) (tsupport_radialCutoff_subset hR₀_pos)
    have hgg2 := bv_gauss_green_gradMatrix hv₁.memBVLoc hv₂_cd hv₂ (Ω := B)
      Metric.isBounded_ball (hη0_cd.of_le (by simp))
      (hasCompactSupport_radialCutoff hR₀_pos) (tsupport_radialCutoff_subset hR₀_pos)
    obtain ⟨Cη, hCη⟩ := hη0_cd.continuous.bounded_above_of_compact_support
      (hasCompactSupport_radialCutoff hR₀_pos)
    obtain ⟨Cfd, hCfd⟩ :=
      (hη0_cd.continuous_fderiv two_ne_zero).bounded_above_of_compact_support
        ((hasCompactSupport_radialCutoff hR₀_pos).fderiv (𝕜 := ℝ))
    have hcongr_fv :
        (∫ x in B, fderiv ℝ f (acGrad B v₁ x)
          (η x • acGrad B v₁ x + outerProd (scalarGrad η x) (v₁ x))) =
        (∫ x in B, η x * fderiv ℝ f (gradMatrix v₂ x) (gradMatrix v₂ x)) +
          ∫ x in B, fderiv ℝ f (gradMatrix v₂ x) (outerProd (scalarGrad η x) (v₁ x)) := by
      obtain ⟨hv₁_int, _⟩ :=
        MeasureTheory.hasDistributionalDeriv_def.1
          (hv₁.memBVLoc B Metric.isBounded_ball).hasDistributionalDeriv
      have hgm_int : IntegrableOn (gradMatrix v₂) B volume :=
        ((continuous_gradMatrix hv₂_cd).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 (2 * R₀))).mono_set Metric.ball_subset_closedBall
      have hint1 : IntegrableOn
          (fun x ↦ η x * fderiv ℝ f (gradMatrix v₂ x) (gradMatrix v₂ x)) B volume := by
        have h1 : IntegrableOn
            (fun x ↦ fderiv ℝ f (gradMatrix v₂ x) (gradMatrix v₂ x)) B volume := by
          refine (hgm_int.norm.const_mul A_fd).mono'
            (hcont_fd.comp_aestronglyMeasurable
              ((continuous_gradMatrix hv₂_cd).aestronglyMeasurable.prodMk
                hgm_int.aestronglyMeasurable))
            (ae_of_all _ fun x ↦ ?_)
          calc |fderiv ℝ f (gradMatrix v₂ x) _|
                = ‖fderiv ℝ f (gradMatrix v₂ x) _‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ f (gradMatrix v₂ x)‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ A_fd * ‖_‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
        exact h1.bdd_mul hη0_cd.continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ hCη x)
      have hsc_cont : Continuous (scalarGrad η) := by
        have heq : scalarGrad η = fun x ↦
            (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦
              fderiv ℝ η x (EuclideanSpace.single j (1 : ℝ)) := by
          ext x j
          exact (hη0_cd.differentiable two_ne_zero x).lineDeriv_eq_fderiv
        rw [heq]
        exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
          (continuous_pi fun j ↦
            (hη0_cd.continuous_fderiv two_ne_zero).clm_apply continuous_const)
      have hint2 : IntegrableOn
          (fun x ↦ fderiv ℝ f (gradMatrix v₂ x) (outerProd (scalarGrad η x) (v₁ x))) B volume := by
        have hout : IntegrableOn (fun x ↦ outerProd (scalarGrad η x) (v₁ x)) B volume := by
          refine (hv₁_int.norm.const_mul (2 * Cfd)).mono'
            (continuous_outerProd.comp_aestronglyMeasurable
              (hsc_cont.aestronglyMeasurable.prodMk hv₁_int.aestronglyMeasurable))
            (ae_of_all _ fun x ↦ ?_)
          have hd : DifferentiableAt ℝ η x := (hη0_cd.differentiable two_ne_zero) x
          calc ‖outerProd (scalarGrad η x) (v₁ x)‖
              ≤ Real.sqrt 2 * ‖scalarGrad η x‖ * ‖v₁ x‖ := norm_outerProd_le _ _
            _ ≤ Real.sqrt 2 * (Real.sqrt 2 * ‖fderiv ℝ η x‖) * ‖v₁ x‖ := by
                gcongr; exact norm_scalarGrad_le hd
            _ ≤ Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖v₁ x‖ := by
                gcongr; exact hCfd x
            _ = 2 * Cfd * ‖v₁ x‖ := by
                calc Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖v₁ x‖
                    = (Real.sqrt 2 * Real.sqrt 2) * Cfd * ‖v₁ x‖ := by ring
                  _ = 2 * Cfd * ‖v₁ x‖ := by rw [Real.mul_self_sqrt (by norm_num)]
        refine (hout.norm.const_mul A_fd).mono'
          (hcont_fd.comp_aestronglyMeasurable
            ((continuous_gradMatrix hv₂_cd).aestronglyMeasurable.prodMk
              hout.aestronglyMeasurable))
          (ae_of_all _ fun x ↦ ?_)
        calc |fderiv ℝ f (gradMatrix v₂ x) _|
              = ‖fderiv ℝ f (gradMatrix v₂ x) _‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ f (gradMatrix v₂ x)‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ A_fd * ‖_‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
      rw [← integral_add hint1 hint2]
      refine integral_congr_ae ?_
      filter_upwards [hac_B] with x hx
      rw [hx, map_add, map_smul, smul_eq_mul]
    have hcongr_gg :
        (∫ x in B, η x * fderiv ℝ f (gradMatrix v₂ x) (acGrad B v₁ x)) =
        ∫ x in B, η x * fderiv ℝ f (gradMatrix v₂ x) (gradMatrix v₂ x) := by
      refine integral_congr_ae ?_
      filter_upwards [hac_B] with x hx
      rw [hx]
    rw [hcongr_fv] at hfv1
    rw [hcongr_gg] at hgg2
    have hint_r : Integrable
        (fun x : B ↦ η x.1 * recessionIntegrand f (singularPolar B v₁ x))
        (singularGradVar B v₁) :=
      (integrable_comp_singularPolar (f := f) B v₁).bdd_mul
        (hη0_cd.continuous.comp continuous_subtype_val).aestronglyMeasurable
        (ae_of_all _ fun x ↦ hCη x.1)
    have hint_l : Integrable
        (fun x : B ↦ η x.1 * fderiv ℝ f (gradMatrix v₂ x.1) (singularPolar B v₁ x))
        (singularGradVar B v₁) := by
      have hpol_fd : Integrable
          (fun x : B ↦ fderiv ℝ f (gradMatrix v₂ x.1) (singularPolar B v₁ x))
          (singularGradVar B v₁) := by
        refine ((integrable_singularPolar B v₁).norm.const_mul A_fd).mono'
          (hcont_fd.comp_aestronglyMeasurable
            (((continuous_gradMatrix hv₂_cd).comp
              continuous_subtype_val).aestronglyMeasurable.prodMk
              (measurable_singularPolar B v₁).aestronglyMeasurable))
          (ae_of_all _ fun x ↦ ?_)
        calc |fderiv ℝ f (gradMatrix v₂ x.1) _|
              = ‖fderiv ℝ f (gradMatrix v₂ x.1) _‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ f (gradMatrix v₂ x.1)‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ A_fd * ‖_‖ := mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)
      refine (hpol_fd.bdd_mul
        (hη0_cd.continuous.comp continuous_subtype_val).aestronglyMeasurable
        (ae_of_all _ fun x ↦ hCη x.1)).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [Function.comp_apply]
    have h215 :
        (∫ x : B, η x.1 * (recessionIntegrand f (singularPolar B v₁ x) -
          fderiv ℝ f (gradMatrix v₂ x.1) (singularPolar B v₁ x)) ∂(singularGradVar B v₁)) = 0 := by
      have hsub_int := integral_sub hint_r hint_l
      have hfn_eq : (fun x : B ↦ η x.1 * (recessionIntegrand f (singularPolar B v₁ x) -
          fderiv ℝ f (gradMatrix v₂ x.1) (singularPolar B v₁ x))) =
          (fun x : B ↦ η x.1 * recessionIntegrand f (singularPolar B v₁ x) -
            η x.1 * fderiv ℝ f (gradMatrix v₂ x.1) (singularPolar B v₁ x)) := by
        ext x; ring
      rw [hfn_eq, hsub_int]
      linarith
    have hae_gap :
        (fun x : B ↦ η x.1 * (recessionIntegrand f (singularPolar B v₁ x) -
          fderiv ℝ f (gradMatrix v₂ x.1) (singularPolar B v₁ x))) =ᵐ[singularGradVar B v₁] 0 := by
      have hfn_eq : (fun x : B ↦ η x.1 * (recessionIntegrand f (singularPolar B v₁ x) -
          fderiv ℝ f (gradMatrix v₂ x.1) (singularPolar B v₁ x))) =
          (fun x : B ↦ η x.1 * recessionIntegrand f (singularPolar B v₁ x) -
            η x.1 * fderiv ℝ f (gradMatrix v₂ x.1) (singularPolar B v₁ x)) := by
        ext x; ring
      rw [hfn_eq] at h215 ⊢
      refine (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ ?_) (hint_r.sub hint_l)).1 h215
      dsimp only [Pi.sub_apply]
      rw [← mul_sub]
      refine mul_nonneg (radialCutoff_nonneg R₀ x.1) (sub_nonneg.2 ?_)
      by_cases hp : singularPolar B v₁ x = 0
      · simp [hp]
      · exact (fderiv_lt_recessionIntegrand (gradMatrix v₂ x.1) hp).le
    have hB_sing0 : singularGradVar B v₁ {x : B | x.1 ∈ Metric.ball 0 R₀} = 0 := by
      have hae_null : ∀ᵐ x : B ∂singularGradVar B v₁, x.1 ∉ Metric.ball 0 R₀ := by
        filter_upwards [hae_gap, ae_norm_singularPolar_eq_one B v₁] with x hx0 hnorm hx_in
        have hp_ne : singularPolar B v₁ x ≠ 0 :=
          fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
        have hlt := fderiv_lt_recessionIntegrand (f := f) (gradMatrix v₂ x.1) hp_ne
        have hη1 : η x.1 = 1 := radialCutoff_eq_one_of_mem_ball hR₀_pos hx_in
        dsimp only [Pi.zero_apply] at hx0
        rw [hη1, one_mul] at hx0
        linarith
      rw [ae_iff] at hae_null
      simpa only [not_not] using hae_null
    have hΩ_sub_B : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ B :=
      hΩB.trans (Metric.ball_subset_ball (by linarith))
    have hvar_restrict :=
      singularGradVar_eq_comap_of_le hΩ_sub_B (hv₁.memBVLoc B Metric.isBounded_ball)
    ext s hs
    have h1 := congrArg (fun m : Measure Ω ↦ m s) hvar_restrict
    rw [Measure.comap_apply (Set.inclusion hΩ_sub_B) (Set.inclusion_injective hΩ_sub_B)
      (fun t ht ↦ (measurableEmbedding_opens_inclusion hΩ_sub_B).measurableSet_image.2 ht)
      _ hs] at h1
    rw [h1, FunLike.coe_zero, Pi.zero_apply]
    refine measure_mono_null ?_ hB_sing0
    rintro x ⟨y, hy, rfl⟩
    exact hΩB y.2
  have hgm_sub_zero : ∀ (Ω : Opens (EuclideanSpace ℝ (Fin 2))),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      gradMeasure Ω (fun x ↦ v₁ x - v₂ x) = 0 := by
    intro Ω hΩ
    have hgm_eq : gradMeasure Ω v₁ = gradMeasure Ω v₂ := by
      have hs0 : singularGrad Ω v₁ = 0 := by
        ext s hs
        rw [singularGrad_eq_withDensityᵥ, withDensityᵥ_apply (integrable_singularPolar Ω v₁) hs,
          hsing_zero Ω hΩ, Measure.restrict_zero, integral_zero_measure, zero_apply]
      rw [gradMeasure_eq_add Ω v₁, hs0, add_zero, gradMeasure_of_contDiff hv₂_cd hΩ]
      have hac_Ω : acGrad Ω v₁ =ᵐ[volume.restrict Ω] gradMatrix v₂ :=
        (globalAcGrad_ae_eq_acGrad hΩ hv₁.memBVLoc).symm.trans (ae_restrict_of_ae hac_eq)
      have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
        MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
      rw [← MeasureTheory.map_subtype_val_volumeΩ Ω, Filter.EventuallyEq] at hac_Ω
      have hac_Ω_coe := hincl.ae_map_iff.1 hac_Ω
      have hac_int : Integrable (fun x : Ω ↦ acGrad Ω v₁ x.1) (MeasureTheory.volumeΩ Ω) := by
        have h1 := integrableOn_acGrad Ω v₁
        rw [IntegrableOn, ← MeasureTheory.map_subtype_val_volumeΩ Ω] at h1
        exact hincl.integrable_map_iff.1 h1
      have hgm_int : Integrable (fun x : Ω ↦ gradMatrix v₂ x.1) (MeasureTheory.volumeΩ Ω) := by
        obtain ⟨R₂, hR₂⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
        have h1 : IntegrableOn (gradMatrix v₂) Ω volume :=
          ((continuous_gradMatrix hv₂_cd).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 R₂)).mono_set (hR₂.trans Metric.ball_subset_closedBall)
        rw [IntegrableOn, ← MeasureTheory.map_subtype_val_volumeΩ Ω] at h1
        exact hincl.integrable_map_iff.1 h1
      refine VectorMeasure.ext fun s hs ↦ ?_
      rw [withDensityᵥ_apply hac_int hs, withDensityᵥ_apply hgm_int hs]
      exact setIntegral_congr_ae hs (hac_Ω_coe.mono fun x hx _ ↦ hx)
    have hsub_fn : (fun x ↦ v₁ x - v₂ x) = v₁ - v₂ := rfl
    rw [gradMeasure_def, hsub_fn, MeasureTheory.distributionalDeriv_eq
      ((hv₁.memBVLoc Ω hΩ).hasDistributionalDeriv.sub
        (hasDistributionalDeriv_of_contDiff hv₂_cd hΩ))]
    refine VectorMeasure.ext fun s hs ↦ ?_
    rw [VectorMeasure.matrixTranspose_apply, sub_apply, Matrix.transpose_sub]
    have h1 : ((MeasureTheory.distributionalDeriv Ω v₁) s)ᵀ = gradMeasure Ω v₁ s := by
      rw [gradMeasure_def, VectorMeasure.matrixTranspose_apply]
    have h2 : (((MeasureTheory.volumeΩ Ω).withDensityᵥ
        (fun x : Ω ↦ gradMatrix v₂ x.1)).matrixTranspose s)ᵀ = gradMeasure Ω v₂ s := by
      rw [← gradMeasure_of_contDiff hv₂_cd hΩ, VectorMeasure.matrixTranspose_apply,
        Matrix.transpose_transpose]
    rw [h1, h2, hgm_eq, sub_self, zero_apply]
  refine ae_eq_const_of_acGrad_eq_zero_of_singularGradVar_eq_zero
    (hv₁.memBVLoc.sub (memBVLoc_of_contDiff hv₂_cd)) ?_ ?_
  · intro R hR
    dsimp only
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    have hgm_sub := hgm_sub_zero Ω Metric.isBounded_ball
    have h0_eq : (0 : SignedMeasure (↥Ω)) =
        0 + (MeasureTheory.volumeΩ Ω).withDensityᵥ 0 := by
      ext s hs; simp
    have hall : ∀ᵐ x : Ω ∂MeasureTheory.volumeΩ Ω,
        ∀ (j : Fin 2) (k : Fin N), acGrad Ω (fun y ↦ v₁ y - v₂ y) x.1 j k = 0 := by
      rw [eventually_all]; intro j; rw [eventually_all]; intro k
      have h1 := SignedMeasure.eq_rnDeriv (0 : SignedMeasure (↥Ω)) (0 : ↥Ω → ℝ)
        (integrable_zero _ _ _) VectorMeasure.MutuallySingular.zero_left h0_eq
      filter_upwards [h1] with x hx
      simp only [acGrad_coe_apply, hgm_sub, VectorMeasure.matrixEntry_zero]
      exact hx.symm
    have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
      MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
    rw [← MeasureTheory.map_subtype_val_volumeΩ Ω, Filter.EventuallyEq]
    refine hincl.ae_map_iff.2 ?_
    filter_upwards [hall] with x hx
    ext j k; exact hx j k
  · intro R hR
    dsimp only
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    have hgm_sub := hgm_sub_zero Ω Metric.isBounded_ball
    rw [singularGradVar_def, singularGrad_def, hgm_sub]
    have hs0 : matrixSingularPart (0 : VectorMeasure Ω (Matrix (Fin 2) (Fin N) ℝ))
        (MeasureTheory.volumeΩ Ω) = 0 := by
      refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
      rw [matrixEntry_matrixSingularPart, VectorMeasure.matrixEntry_zero]
      exact SignedMeasure.singularPart_zero (MeasureTheory.volumeΩ Ω)
    rw [hs0, VectorMeasure.variation_zero]

end UniquenessTheorems

end Papers.arxiv_2610_14321

end
