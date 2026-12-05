module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Felipe Quintino, "Exact
   finite-sample bias, variance, and MSE of normalized scale-invariant inequality indices under
   Gamma mixture models", arXiv:2610.05621, https://arxiv.org/abs/2610.05621. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2610_05621.GammaDirichlet

import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Population Representation, Finite-Sample Expectation, and Bias

Dirichlet mixture representation of the population NSII $I(g)$, finite-sample expectation and bias
of the $U$-statistic estimator $\widehat{I(g)}$, covariance--Jensen decomposition of the bias, and
exact unbiasedness in the single-Gamma special case (`arXiv:2610.05621`, Sections 2.2--2.3 and
2.5).

## Main declarations

- `nsii_eq_dirichlet_mixture`: Dirichlet mixture formula for the population NSII $I(g)$
  (`prop:Ig`).
- `integral_nsiiEstimator_eq`, `nsiiEstimatorBias_eq`: exact finite-sample expectation and bias
  formulas (`thm:Expectation`, `cor:Bias`).
- `nsiiEstimatorBias_cov_decomposition`, `jensen_inv_sum_alpha_ge`: covariance decomposition of the
  finite-sample bias and Jensen's inequality showing nonnegativity of the leading term
  (Section 2.3 Remark).
- `integral_nsiiEstimator_gamma_eq`, `nsiiEstimatorBias_gamma_eq_zero`,
  `integral_nsiiEstimator_singleGamma_eq`, `nsiiEstimatorBias_singleGamma_eq_zero`: exact
  finite-sample unbiasedness when the Gamma mixture degenerates to a single Gamma component
  (`cor:gamma`).

## Source correspondence

Source: `NPRI_paper.tex` (`arXiv:2610.05621`).

- Proposition `\label{prop:Ig}` and Equation `\label{eq:Ig-Dir}` (lines 729--911):
  `nsii_eq_dirichlet_mixture`.
- Theorem `\label{thm:Expectation}` (lines 935--1119): `integral_nsiiEstimator_eq`.
- Corollary `\label{cor:Bias}` (lines 1336--1377): `nsiiEstimatorBias_eq`.
- Remark on bias decomposition (lines 1380--1426): `nsiiEstimatorBias_cov_decomposition`,
  `jensen_inv_sum_alpha_ge`.
- Corollary `\label{cor:gamma}` (lines 1433--1471): `integral_nsiiEstimator_gamma_eq`,
  `nsiiEstimatorBias_gamma_eq_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_05621

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Population Representation (`prop:Ig`) -/

/-- **Proposition (`prop:Ig`)**: For any NSII generator $g$ and Gamma mixture
parameters $(\pi, \alpha, \lambda)$,
$I(g) = \frac{1}{m C_g \sum_{r=1}^\ell \pi_r \alpha_r} \sum_{j_1,\ldots,j_m=1}^\ell
\left(\prod_{i=1}^m \pi_{j_i}\right)\left(\sum_{i=1}^m \alpha_{j_i}\right)
\mathbb{E}_{\mathrm{Dir}(\alpha_{j_1},\ldots,\alpha_{j_m})}[g(V_1,\ldots,V_m)]$. -/
theorem nsii_eq_dirichlet_mixture {m ℓ : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g)
    {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) :
    nsii g (gammaMixtureMeasure π α lam) =
      (1 / ((m : ℝ) * nsiiConst g * ∑ r : Fin ℓ, (π.weights r : ℝ) * α r)) *
        ∑ j : Fin m → Fin ℓ,
          (∏ i : Fin m, (π.weights (j i) : ℝ)) * (∑ i : Fin m, α (j i)) *
            dirichletExpectation (α ∘ j) g := by
  let P := canonicalLatentSampleMeasure m π α lam
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_canonicalLatentSampleMeasure m hθ
  have hYX := isLatentGammaMixtureSample_canonical m hθ
  let Y : Fin m → (Fin m → Fin ℓ × ℝ) → Fin ℓ := fun i ω ↦ (ω i).1
  let X : Fin m → (Fin m → Fin ℓ × ℝ) → ℝ := fun i ω ↦ (ω i).2
  have hX := hYX.isGammaMixtureSample
  have _ : IsProbabilityMeasure (gammaMixtureMeasure π α lam) :=
    isProbabilityMeasure_gammaMixtureMeasure hθ
  have hi₀ : Nonempty (Fin m) := ⟨⟨0, hg.m_pos⟩⟩
  have h_nsii : nsii g (gammaMixtureMeasure π α lam) =
      (∫ ω, g (fun i ↦ X i ω) ∂P) /
        ((m : ℝ) * nsiiConst g * ∫ t, t ∂gammaMixtureMeasure π α lam) := by
    rw [nsii_eq_of_iid g hg.measurable hX.measurable_X hX.indep_X hX.hasLaw_X ⟨0, hg.m_pos⟩]
    congr 2
    rw [← (hX.hasLaw_X ⟨0, hg.m_pos⟩).map_eq]
    change ∫ ω, id (X ⟨0, hg.m_pos⟩ ω) ∂P = ∫ t, id t ∂P.map (X ⟨0, hg.m_pos⟩)
    exact (integral_map (hX.measurable_X ⟨0, hg.m_pos⟩).aemeasurable
      aestronglyMeasurable_id).symm
  have hX_pi_int : Integrable (fun ω ↦ g (fun i : Fin m ↦ X i ω)) P := by
    have hpi := (hX.hasLaw_pi hθ)
    have hint_g := hg.integrable_pi (ae_pos_gammaMixtureMeasure π α lam)
      (integrable_id_gammaMixtureMeasure hθ)
    rw [← hpi.map_eq] at hint_g
    exact (integrable_map_measure hg.measurable.aestronglyMeasurable
      hpi.aemeasurable).mp hint_g
  have h_total := integral_latentGammaMixture_eq_sum hθ hYX hX_pi_int
  have h_cond_eval : ∀ j : Fin m → Fin ℓ,
      ∫ ω, g (fun i ↦ X i ω) ∂(P[| {ω | ∀ i : Fin m, Y i ω = j i}]) =
        ((∑ i : Fin m, α (j i)) / lam) * dirichletExpectation (α ∘ j) g := by
    intro j
    obtain ⟨hQ_prob, _, _, _, hrep⟩ := gammaDirichlet_mixture_rep hg.m_pos hθ hYX j
    have hA_pos : 0 < ∑ i : Fin m, α (j i) :=
      Finset.sum_pos (fun i _ ↦ hθ.alpha_pos (j i)) Finset.univ_nonempty
    have : IsProbabilityMeasure (gammaMeasure (∑ i : Fin m, α (j i)) lam) :=
      isProbabilityMeasure_gammaMeasure hA_pos hθ.lam_pos
    have : IsProbabilityMeasure (dirichletMeasure (α ∘ j)) :=
      isProbabilityMeasure_dirichletMeasure fun i ↦ hθ.alpha_pos (j i)
    have hmeas_mul :
        Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ fun i : Fin m ↦ p.1 * p.2 i) :=
      Measurable.of_eval fun i ↦ measurable_fst.mul
        (((continuous_apply i).comp
          (EuclideanSpace.equiv (Fin m) ℝ).continuous).measurable.comp measurable_snd)
    have h_ae_t : ∀ᵐ t ∂gammaMeasure (∑ i : Fin m, α (j i)) lam, 0 < t :=
      ae_pos_gammaMeasure _ _
    have h_ae_v : ∀ᵐ v ∂dirichletMeasure (α ∘ j), v.ofLp ∈ posOrthant m :=
      ae_posOrthant_dirichletMeasure _
    have h_ae_hom :
        (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ g (fun i : Fin m ↦ p.1 * p.2 i)) =ᵐ[
          (gammaMeasure (∑ i : Fin m, α (j i)) lam).prod (dirichletMeasure (α ∘ j))]
          fun p ↦ p.1 * g p.2.ofLp := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h_ae_t,
        Measure.quasiMeasurePreserving_snd.ae h_ae_v] with p ht hv
      exact hg.homog_on ht hv
    have hint_t : Integrable id (gammaMeasure (∑ i : Fin m, α (j i)) lam) :=
      TauCeti.Probability.integrable_pow_gammaMeasure hA_pos hθ.lam_pos 1 |>.congr
        (by filter_upwards with t; simp)
    have hint_v : Integrable (fun v : EuclideanSpace ℝ (Fin m) ↦ g v.ofLp)
        (dirichletMeasure (α ∘ j)) :=
      hg.integrable_dirichletMeasure fun i ↦ hθ.alpha_pos (j i)
    have hint_prod : Integrable
        (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ g (fun i : Fin m ↦ p.1 * p.2 i))
        ((gammaMeasure (∑ i : Fin m, α (j i)) lam).prod (dirichletMeasure (α ∘ j))) :=
      (hint_t.mul_prod hint_v).congr h_ae_hom.symm
    have hmap_int : AEStronglyMeasurable g
        (((gammaMeasure (∑ i : Fin m, α (j i)) lam).prod (dirichletMeasure (α ∘ j))).map
          (fun p i ↦ p.1 * p.2 i)) :=
      ((integrable_map_measure hg.measurable.aestronglyMeasurable
        hmeas_mul.aemeasurable).mpr hint_prod).1
    have hmap_eq : (P[| {ω | ∀ i : Fin m, Y i ω = j i}]).map (fun ω i ↦ X i ω) =
        ((gammaMeasure (∑ i : Fin m, α (j i)) lam).prod (dirichletMeasure (α ∘ j))).map
          (fun p i ↦ p.1 * p.2 i) := hrep.map_eq
    have hmeas_Xpi : Measurable (fun ω (i : Fin m) ↦ X i ω) :=
      measurable_pi_iff.mpr hYX.measurable_X
    calc
      ∫ ω, g (fun i ↦ X i ω) ∂(P[| {ω | ∀ i : Fin m, Y i ω = j i}])
        = ∫ x, g x ∂((P[| {ω | ∀ i : Fin m, Y i ω = j i}]).map (fun ω i ↦ X i ω)) :=
            (integral_map hmeas_Xpi.aemeasurable (hmap_eq ▸ hmap_int)).symm
      _ = ∫ x, g x ∂(((gammaMeasure (∑ i : Fin m, α (j i)) lam).prod
            (dirichletMeasure (α ∘ j))).map (fun p i ↦ p.1 * p.2 i)) := by rw [hmap_eq]
      _ = ∫ p, g (fun i ↦ p.1 * p.2 i) ∂((gammaMeasure (∑ i : Fin m, α (j i)) lam).prod
            (dirichletMeasure (α ∘ j))) :=
            integral_map hmeas_mul.aemeasurable hmap_int
      _ = ∫ p, p.1 * g p.2.ofLp ∂((gammaMeasure (∑ i : Fin m, α (j i)) lam).prod
            (dirichletMeasure (α ∘ j))) := integral_congr_ae h_ae_hom
      _ = (∫ t, t ∂gammaMeasure (∑ i : Fin m, α (j i)) lam) *
            (∫ v : EuclideanSpace ℝ (Fin m), g v.ofLp ∂dirichletMeasure (α ∘ j)) :=
            integral_prod_mul (fun t : ℝ ↦ t) (fun v : EuclideanSpace ℝ (Fin m) ↦ g v.ofLp)
      _ = ((∑ i : Fin m, α (j i)) / lam) * dirichletExpectation (α ∘ j) g := by
            rw [TauCeti.Probability.integral_id_gammaMeasure hA_pos hθ.lam_pos,
              dirichletExpectation_def]
  have hnum : ∫ ω, g (fun i ↦ X i ω) ∂P =
      lam⁻¹ * ∑ j : Fin m → Fin ℓ, (∏ i : Fin m, (π.weights (j i) : ℝ)) *
        (∑ i : Fin m, α (j i)) * dirichletExpectation (α ∘ j) g := by
    rw [h_total, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h_cond_eval j]
    ring
  rw [h_nsii, hnum, integral_id_gammaMixtureMeasure hθ]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hg.m_pos
  have hC_pos : 0 < nsiiConst g := hg.nsiiConst_pos
  have hwa_pos : 0 < ∑ r : Fin ℓ, (π.weights r : ℝ) * α r := hθ.weighted_alpha_pos
  have hlam_pos : 0 < lam := hθ.lam_pos
  field_simp [hm_pos.ne', hC_pos.ne', hwa_pos.ne', hlam_pos.ne']

/-! ### 2. Expectation and Finite-Sample Bias (`thm:Expectation`, `cor:Bias`) -/

/-- **Theorem (`thm:Expectation`)**: For any i.i.d. sample $X_1, \ldots, X_n$ ($n \ge m$) from
$\mathrm{GM}(\boldsymbol{\theta})$ and NSII generator $g$,
$\mathbb{E}[\widehat{I(g)}] = \frac{n}{m C_g} \sum_{j_1,\ldots,j_n=1}^\ell
\left(\prod_{i=1}^n \pi_{j_i}\right)
\frac{\sum_{i=1}^m \alpha_{j_i}}{\sum_{i=1}^n \alpha_{j_i}}
\mathbb{E}_{\mathrm{Dir}(\alpha_{j_1},\ldots,\alpha_{j_m})}[g(V_1,\ldots,V_m)]$. -/
theorem integral_nsiiEstimator_eq {m n ℓ : ℕ} (hmn : m ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX : IsGammaMixtureSample P π α lam X) :
    ∫ ω, nsiiEstimator g (fun i ↦ X i ω) ∂P =
      ((n : ℝ) / ((m : ℝ) * nsiiConst g)) *
        ∑ j : Fin n → Fin ℓ, (∏ i : Fin n, (π.weights (j i) : ℝ)) *
          ((∑ i : Fin m, α (j (Fin.castLE hmn i))) / (∑ i : Fin n, α (j i))) *
            dirichletExpectation (fun i : Fin m ↦ α (j (Fin.castLE hmn i))) g := by
  have hn : 1 ≤ n := hg.m_pos.trans hmn
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : Nonempty (Fin m) := ⟨⟨0, hg.m_pos⟩⟩
  have _ : IsProbabilityMeasure (gammaMixtureMeasure π α lam) :=
    isProbabilityMeasure_gammaMixtureMeasure hθ
  have hP_law := hX.hasLaw_pi hθ
  let P₀ := canonicalLatentSampleMeasure n π α lam
  have _ : IsProbabilityMeasure P₀ := isProbabilityMeasure_canonicalLatentSampleMeasure n hθ
  have hYX₀ := isLatentGammaMixtureSample_canonical n hθ
  let Y₀ : Fin n → (Fin n → Fin ℓ × ℝ) → Fin ℓ := fun i ω ↦ (ω i).1
  let X₀ : Fin n → (Fin n → Fin ℓ × ℝ) → ℝ := fun i ω ↦ (ω i).2
  have hX₀_law := hYX₀.isGammaMixtureSample.hasLaw_pi hθ
  have hmeas_est : Measurable (nsiiEstimator (n := n) g) := measurable_nsiiEstimator hg.measurable
  have htransfer : ∫ ω, nsiiEstimator g (fun i ↦ X i ω) ∂P =
      ∫ ω, nsiiEstimator g (fun i ↦ X₀ i ω) ∂P₀ := by
    calc
      ∫ ω, nsiiEstimator g (fun i ↦ X i ω) ∂P
        = ∫ x, nsiiEstimator g x ∂(P.map fun ω i ↦ X i ω) :=
            (integral_map hP_law.aemeasurable hmeas_est.aestronglyMeasurable).symm
      _ = ∫ x, nsiiEstimator g x ∂(P₀.map fun ω i ↦ X₀ i ω) := by
            rw [hP_law.map_eq, hX₀_law.map_eq]
      _ = ∫ ω, nsiiEstimator g (fun i ↦ X₀ i ω) ∂P₀ :=
            integral_map hX₀_law.aemeasurable hmeas_est.aestronglyMeasurable
  rw [htransfer]
  have hX₀_pos : ∀ᵐ ω ∂P₀, (fun i : Fin n ↦ X₀ i ω) ∈ posOrthant n := by
    have h_ae : ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ gammaMixtureMeasure π α lam),
        x ∈ posOrthant n := by
      simp_rw [mem_posOrthant_iff, ae_all_iff]
      intro i
      exact (measurePreserving_eval _ i).quasiMeasurePreserving.ae
        (ae_pos_gammaMixtureMeasure π α lam)
    rw [← hX₀_law.map_eq] at h_ae
    exact (ae_map_iff (p := fun x : Fin n → ℝ ↦ x ∈ posOrthant n)
      hX₀_law.aemeasurable (measurableSet_posOrthant n)).mp h_ae
  have h_est_ae : (fun ω ↦ nsiiEstimator g (fun i : Fin n ↦ X₀ i ω)) =ᵐ[P₀]
      fun ω ↦ ((n : ℝ) / ((m : ℝ) * nsiiConst g)) *
        uStat g (dirichletNormalize (fun i : Fin n ↦ X₀ i ω)).ofLp := by
    filter_upwards [hX₀_pos] with ω hω
    exact nsiiEstimator_eq_uStat_dirichletNormalize hn hg hω
  have h_est_int : Integrable (fun ω ↦ nsiiEstimator g (fun i : Fin n ↦ X₀ i ω)) P₀ := by
    refine (integrable_const (1 : ℝ)).mono'
      (hmeas_est.comp (measurable_pi_iff.mpr hYX₀.measurable_X)).aestronglyMeasurable ?_
    filter_upwards [hX₀_pos] with ω hω
    have hmem := nsiiEstimator_mem_Icc hmn hg hω
    rw [Real.norm_of_nonneg hmem.1]
    exact hmem.2
  have h_term_int : ∀ e : Fin m ↪o Fin n, Integrable (fun ω ↦
      g (fun i : Fin m ↦ (dirichletNormalize (fun r : Fin n ↦ X₀ r ω)).ofLp (e i))) P₀ := by
    intro e
    have hmeas_g : Measurable (fun ω ↦
        g (fun i : Fin m ↦ (dirichletNormalize (fun r : Fin n ↦ X₀ r ω)).ofLp (e i))) :=
      hg.measurable.comp (Measurable.of_eval fun i ↦
        ((continuous_apply (e i)).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous).measurable.comp
          (measurable_dirichletNormalize.comp (measurable_pi_iff.mpr hYX₀.measurable_X)))
    refine (integrable_const ((m : ℝ) * nsiiConst g)).mono' hmeas_g.aestronglyMeasurable ?_
    filter_upwards [hX₀_pos] with ω hω
    have hω' := mem_posOrthant_iff.mp hω
    have hpos_dn : (fun i : Fin m ↦ (dirichletNormalize (fun r : Fin n ↦ X₀ r ω)).ofLp (e i)) ∈
        posOrthant m := mem_posOrthant_iff.mpr fun i ↦ by
      rw [dirichletNormalize_apply]
      exact div_pos (hω' (e i)) (sum_pos_of_mem_posOrthant hn hω)
    rw [Real.norm_of_nonneg (hg.nonneg_on hpos_dn)]
    have hle := hg.le_nsiiConst_mul_sum hpos_dn
    refine hle.trans ?_
    have hsum_dn : ∑ i : Fin m, (dirichletNormalize (fun r : Fin n ↦ X₀ r ω)).ofLp (e i) ≤ 1 := by
      have hS_pos : 0 < ∑ r : Fin n, X₀ r ω := sum_pos_of_mem_posOrthant hn hω
      have hsum_all : ∑ r : Fin n, (dirichletNormalize (fun r ↦ X₀ r ω)).ofLp r = 1 :=
        sum_dirichletNormalize hS_pos.ne'
      rw [← hsum_all]
      have hnonneg : ∀ r : Fin n, 0 ≤ (dirichletNormalize (fun k ↦ X₀ k ω)).ofLp r := fun r ↦ by
        rw [dirichletNormalize_apply]
        exact div_nonneg (hω' r).le hS_pos.le
      calc
        ∑ i : Fin m, (dirichletNormalize (fun r ↦ X₀ r ω)).ofLp (e i)
          = ∑ r ∈ Finset.univ.image e, (dirichletNormalize (fun k ↦ X₀ k ω)).ofLp r := by
              rw [Finset.sum_image fun _ _ _ _ h ↦ e.injective h]
        _ ≤ ∑ r : Fin n, (dirichletNormalize (fun k ↦ X₀ k ω)).ofLp r :=
              Finset.sum_le_univ_sum_of_nonneg hnonneg
    have hle1 : nsiiConst g * ∑ i : Fin m, (dirichletNormalize (fun r ↦ X₀ r ω)).ofLp (e i) ≤
        nsiiConst g * 1 := mul_le_mul_of_nonneg_left hsum_dn hg.nsiiConst_pos.le
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.m_pos
    nlinarith [hg.nsiiConst_pos]
  have h_ustat_sum :
      ∫ ω, uStat g (dirichletNormalize (fun r : Fin n ↦ X₀ r ω)).ofLp ∂P₀ =
        (n.choose m : ℝ)⁻¹ * ∑ e : Fin m ↪o Fin n,
          ∫ ω, g (fun i : Fin m ↦ (dirichletNormalize (fun r : Fin n ↦ X₀ r ω)).ofLp (e i))
            ∂P₀ := by
    simp_rw [uStat_eq_sum_orderEmbedding, integral_const_mul, Function.comp_def]
    rw [integral_finsetSum _ fun e _ ↦ h_term_int e]
  have h_exch : ∀ e : Fin m ↪o Fin n,
      ∫ ω, g (fun i : Fin m ↦ (dirichletNormalize (fun r : Fin n ↦ X₀ r ω)).ofLp (e i)) ∂P₀ =
        ∫ ω, g (fun i : Fin m ↦
          (dirichletNormalize (fun r : Fin n ↦ X₀ r ω)).ofLp (Fin.castLE hmn i)) ∂P₀ := by
    intro e
    have hperm : ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin m, σ (Fin.castLE hmn i) = e i := by
      have hcard : (Finset.univ.image (Fin.castLE hmn)).card = (Finset.univ.image e).card := by
        rw [Finset.card_image_of_injective _ (Fin.castLE_injective hmn),
          Finset.card_image_of_injective _ e.injective]
      let τ := Finset.equivOfCardEq (show (Finset.univ.image (Fin.castLE hmn))ᶜ.card =
          (Finset.univ.image e)ᶜ.card by
        simp [Finset.card_compl, hcard])
      let f : Fin n → Fin n := fun x ↦
        if hx : x ∈ Finset.univ.image (Fin.castLE hmn) then
          e (Classical.choose (Finset.mem_image.mp hx))
        else
          (τ ⟨x, Finset.mem_compl.mpr hx⟩).1
      have hf_inj : Function.Injective f := by
        intro x₁ x₂ hx
        by_cases h₁ : x₁ ∈ Finset.univ.image (Fin.castLE hmn) <;>
          by_cases h₂ : x₂ ∈ Finset.univ.image (Fin.castLE hmn)
        · simp only [f, dite_eq_left h₁, dite_eq_left h₂] at hx
          have hc₁ := (Classical.choose_spec (Finset.mem_image.mp h₁)).2
          have hc₂ := (Classical.choose_spec (Finset.mem_image.mp h₂)).2
          rw [← hc₁, ← hc₂, e.injective hx]
        · exfalso
          simp only [f, dite_eq_left h₁, dite_eq_right h₂] at hx
          have hmem := Finset.mem_compl.mp (τ ⟨x₂, Finset.mem_compl.mpr h₂⟩).2
          exact hmem (hx ▸ Finset.mem_image_of_mem e (Finset.mem_univ _))
        · exfalso
          simp only [f, dite_eq_right h₁, dite_eq_left h₂] at hx
          have hmem := Finset.mem_compl.mp (τ ⟨x₁, Finset.mem_compl.mpr h₁⟩).2
          exact hmem (hx.symm ▸ Finset.mem_image_of_mem e (Finset.mem_univ _))
        · simp only [f, dite_eq_right h₁, dite_eq_right h₂] at hx
          exact congrArg Subtype.val (τ.injective (Subtype.ext hx))
      refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf_inj, rfl⟩), fun i ↦ ?_⟩
      change f (Fin.castLE hmn i) = e i
      have hi : Fin.castLE hmn i ∈ Finset.univ.image (Fin.castLE hmn) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i)
      simp only [f, dite_eq_left hi]
      exact congrArg e (Fin.castLE_injective hmn (Classical.choose_spec (Finset.mem_image.mp hi)).2)
    obtain ⟨σ, hσ⟩ := hperm
    let φ : (Fin n → ℝ) → ℝ :=
      fun x ↦ g (fun i : Fin m ↦ (dirichletNormalize x).ofLp (Fin.castLE hmn i))
    have hφ_meas : Measurable φ :=
      hg.measurable.comp (Measurable.of_eval fun i ↦
        ((continuous_apply (Fin.castLE hmn i)).comp
          (EuclideanSpace.equiv (Fin n) ℝ).continuous).measurable.comp
            measurable_dirichletNormalize)
    have h_lhs_eq : (fun ω ↦
        g (fun i : Fin m ↦ (dirichletNormalize (fun r : Fin n ↦ X₀ r ω)).ofLp (e i))) =
        fun ω ↦ φ (fun r : Fin n ↦ X₀ (σ r) ω) := by
      funext ω
      refine congrArg g (funext fun i ↦ ?_)
      rw [← hσ i, dirichletNormalize_apply, dirichletNormalize_apply]
      congr 1
      exact (Fintype.sum_equiv σ (fun r ↦ X₀ (σ r) ω) (fun r ↦ X₀ r ω) fun _ ↦ rfl).symm
    have hmap_σ : P₀.map (fun ω r ↦ X₀ (σ r) ω) = P₀.map (fun ω r ↦ X₀ r ω) := by
      have hcomp : (fun ω r ↦ X₀ (σ r) ω) = (fun x r ↦ x (σ r)) ∘ (fun ω r ↦ X₀ r ω) := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (σ r))
        (measurable_pi_iff.mpr hYX₀.measurable_X), hX₀_law.map_eq]
      symm
      refine Measure.pi_eq (μ := fun _ : Fin n ↦ gammaMixtureMeasure π α lam) fun s hs ↦ ?_
      rw [Measure.map_apply (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (σ r))
        (MeasurableSet.univ_pi hs)]
      have hpre : (fun x : Fin n → ℝ ↦ fun r ↦ x (σ r)) ⁻¹' Set.pi univ s =
          Set.pi univ (fun r ↦ s (σ.symm r)) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
        exact ⟨fun h r ↦ by simpa using h (σ.symm r), fun h r ↦ by simpa using h (σ r)⟩
      rw [hpre, Measure.pi_pi]
      exact Fintype.prod_equiv σ.symm (fun r ↦ gammaMixtureMeasure π α lam (s (σ.symm r)))
        (fun r ↦ gammaMixtureMeasure π α lam (s r)) fun _ ↦ rfl
    have hmeas_Xσ : Measurable (fun ω (r : Fin n) ↦ X₀ (σ r) ω) :=
      measurable_pi_iff.mpr fun r ↦ hYX₀.measurable_X (σ r)
    rw [h_lhs_eq]
    calc
      ∫ ω, φ (fun r ↦ X₀ (σ r) ω) ∂P₀
        = ∫ x, φ x ∂(P₀.map fun ω r ↦ X₀ (σ r) ω) :=
            (integral_map hmeas_Xσ.aemeasurable hφ_meas.aestronglyMeasurable).symm
      _ = ∫ x, φ x ∂(P₀.map fun ω r ↦ X₀ r ω) := by rw [hmap_σ]
      _ = ∫ ω, φ (fun r ↦ X₀ r ω) ∂P₀ :=
            integral_map hX₀_law.aemeasurable hφ_meas.aestronglyMeasurable
  have hchoose_pos : (n.choose m : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos hmn)).ne'
  have hcard_emb : (Finset.univ : Finset (Fin m ↪o Fin n)).card = n.choose m := by
    rw [Finset.card_univ, ProbabilityTheory.card_orderEmbedding_fin m n]
  have h_ustat_red :
      ∫ ω, uStat g (dirichletNormalize (fun r : Fin n ↦ X₀ r ω)).ofLp ∂P₀ =
        ∫ ω, g (fun i : Fin m ↦
          (dirichletNormalize (fun r : Fin n ↦ X₀ r ω)).ofLp (Fin.castLE hmn i)) ∂P₀ := by
    rw [h_ustat_sum]
    simp_rw [h_exch]
    rw [Finset.sum_const, hcard_emb, nsmul_eq_mul, inv_mul_cancel_left₀ hchoose_pos]
  rw [integral_congr_ae h_est_ae, integral_const_mul, h_ustat_red]
  have hcast_int : Integrable (fun ω ↦
      g (fun i : Fin m ↦ (dirichletNormalize (fun r : Fin n ↦ X₀ r ω)).ofLp (Fin.castLE hmn i)))
      P₀ :=
    h_term_int (Fin.castLEOrderEmb hmn)
  rw [integral_latentGammaMixture_eq_sum hθ hYX₀
    (φ := fun x ↦ g (fun i : Fin m ↦ (dirichletNormalize x).ofLp (Fin.castLE hmn i)))
    hcast_int]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨hdir_law, _⟩ := gammaDirichlet_mixture_rep_sample hn hθ hYX₀ j
  have hQ_prob : IsProbabilityMeasure (P₀[| {ω | ∀ i : Fin n, Y₀ i ω = j i}]) :=
    (gammaDirichlet_mixture_rep hn hθ hYX₀ j).1
  have hmeas_gcast : Measurable (fun u : EuclideanSpace ℝ (Fin n) ↦
      g (fun i : Fin m ↦ u.ofLp (Fin.castLE hmn i))) :=
    hg.measurable.comp (Measurable.of_eval fun i ↦
      ((continuous_apply (Fin.castLE hmn i)).comp
        (EuclideanSpace.equiv (Fin n) ℝ).continuous).measurable)
  have h_to_dir :
      ∫ ω, g (fun i : Fin m ↦
          (dirichletNormalize (fun r : Fin n ↦ X₀ r ω)).ofLp (Fin.castLE hmn i))
          ∂(P₀[| {ω | ∀ i : Fin n, Y₀ i ω = j i}]) =
        ∫ u : EuclideanSpace ℝ (Fin n), g (fun i : Fin m ↦ u.ofLp (Fin.castLE hmn i))
          ∂dirichletMeasure (α ∘ j) := by
    rw [← hdir_law.map_eq, integral_map hdir_law.aemeasurable hmeas_gcast.aestronglyMeasurable]
  rw [h_to_dir]
  have hαj : ∀ i : Fin n, 0 < α (j i) := fun i ↦ hθ.alpha_pos (j i)
  have hsub := dirichlet_subvector_integral_pow (p := 1) hg.m_pos
    ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩ hαj hg.measurable
    (fun c hc x hx ↦ by simpa using hg.homog_on hc hx)
    (hg.integrable_dirichletMeasure fun i ↦ hαj (Fin.castLE hmn i))
  simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, add_zero] at hsub
  have hsub' :
      ∫ u : EuclideanSpace ℝ (Fin n), g (fun i : Fin m ↦ u.ofLp (Fin.castLE hmn i))
          ∂dirichletMeasure (α ∘ j) =
        ((∑ i : Fin m, α (j (Fin.castLE hmn i))) / ∑ i : Fin n, α (j i)) *
          dirichletExpectation (fun i : Fin m ↦ α (j (Fin.castLE hmn i))) g := hsub
  rw [hsub']
  change (∏ i : Fin n, (π.weights (j i) : ℝ)) *
      (((∑ i : Fin m, α (j (Fin.castLE hmn i))) / ∑ i : Fin n, α (j i)) *
        dirichletExpectation (fun i : Fin m ↦ α (j (Fin.castLE hmn i))) g) = _
  ring

/-- **Corollary (`cor:Bias`)**: Exact finite-sample bias of $\widehat{I(g)}$ under
$\mathrm{GM}(\boldsymbol{\theta})$ for $n \ge m$:
$\mathrm{Bias}(\widehat{I(g)}, I(g)) = \frac{1}{m C_g}
\sum_{j_1,\ldots,j_m=1}^\ell \left(\prod_{i=1}^m \pi_{j_i}\right)
\left(\sum_{i=1}^m \alpha_{j_i}\right)
\mathbb{E}_{\mathrm{Dir}(\alpha_{j_1},\ldots,\alpha_{j_m})}[g(V_1,\ldots,V_m)]
\sum_{j_{m+1},\ldots,j_n=1}^\ell \left(\prod_{i=m+1}^n \pi_{j_i}\right)
\left(\frac{n}{\sum_{i=1}^n \alpha_{j_i}} - \frac{1}{\sum_{r=1}^\ell \pi_r \alpha_r}\right)$. -/
theorem nsiiEstimatorBias_eq {m n ℓ : ℕ} (hmn : m ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX : IsGammaMixtureSample P π α lam X) :
    nsiiEstimatorBias P g (gammaMixtureMeasure π α lam) X =
      (1 / ((m : ℝ) * nsiiConst g)) *
        ∑ j₁ : Fin m → Fin ℓ, (∏ i : Fin m, (π.weights (j₁ i) : ℝ)) *
          (∑ i : Fin m, α (j₁ i)) * dirichletExpectation (α ∘ j₁) g *
            ∑ j₂ : Fin (n - m) → Fin ℓ, (∏ i : Fin (n - m), (π.weights (j₂ i) : ℝ)) *
              ((n : ℝ) / ((∑ i : Fin m, α (j₁ i)) + ∑ i : Fin (n - m), α (j₂ i)) -
                1 / ∑ r : Fin ℓ, (π.weights r : ℝ) * α r) := by
  rw [nsiiEstimatorBias_def, integral_nsiiEstimator_eq hmn hg hθ hX,
    nsii_eq_dirichlet_mixture hg hθ]
  have hsplit_E :
      ((n : ℝ) / ((m : ℝ) * nsiiConst g)) *
          ∑ j : Fin n → Fin ℓ, (∏ i : Fin n, (π.weights (j i) : ℝ)) *
            ((∑ i : Fin m, α (j (Fin.castLE hmn i))) / (∑ i : Fin n, α (j i))) *
              dirichletExpectation (fun i : Fin m ↦ α (j (Fin.castLE hmn i))) g =
        (1 / ((m : ℝ) * nsiiConst g)) *
          ∑ j₁ : Fin m → Fin ℓ, (∏ i : Fin m, (π.weights (j₁ i) : ℝ)) *
            (∑ i : Fin m, α (j₁ i)) * dirichletExpectation (α ∘ j₁) g *
              ∑ j₂ : Fin (n - m) → Fin ℓ, (∏ i : Fin (n - m), (π.weights (j₂ i) : ℝ)) *
                ((n : ℝ) / ((∑ i : Fin m, α (j₁ i)) + ∑ i : Fin (n - m), α (j₂ i))) := by
    rw [show ((n : ℝ) / ((m : ℝ) * nsiiConst g)) =
        (1 / ((m : ℝ) * nsiiConst g)) * (n : ℝ) by ring, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (finProdEquivFun hmn (Fin ℓ))
      (fun p ↦ (n : ℝ) * ((∏ i : Fin n, (π.weights (finProdEquivFun hmn (Fin ℓ) p i) : ℝ)) *
        ((∑ i : Fin m, α (finProdEquivFun hmn (Fin ℓ) p (Fin.castLE hmn i))) /
          (∑ i : Fin n, α (finProdEquivFun hmn (Fin ℓ) p i))) *
        dirichletExpectation (fun i : Fin m ↦
          α (finProdEquivFun hmn (Fin ℓ) p (Fin.castLE hmn i))) g))
      (fun j ↦ (n : ℝ) * ((∏ i : Fin n, (π.weights (j i) : ℝ)) *
        ((∑ i : Fin m, α (j (Fin.castLE hmn i))) / (∑ i : Fin n, α (j i))) *
        dirichletExpectation (fun i : Fin m ↦ α (j (Fin.castLE hmn i))) g))
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [finProdEquivFun_prod hmn (fun r ↦ (π.weights r : ℝ)) (j₁, j₂),
      finProdEquivFun_sum hmn α (j₁, j₂)]
    simp_rw [finProdEquivFun_apply_castLE]
    have hcomp : (fun i : Fin m ↦ α (j₁ i)) = α ∘ j₁ := rfl
    rw [hcomp]
    ring
  have hsum_pi_j2 :
      ∑ j₂ : Fin (n - m) → Fin ℓ, (∏ i : Fin (n - m), (π.weights (j₂ i) : ℝ)) = 1 := by
    rw [← Fintype.prod_sum (fun _ : Fin (n - m) ↦ fun r : Fin ℓ ↦ (π.weights r : ℝ))]
    simp [sum_pi_weights_real]
  rw [hsplit_E]
  have hsplit_I :
      (1 / ((m : ℝ) * nsiiConst g * ∑ r : Fin ℓ, (π.weights r : ℝ) * α r)) *
          ∑ j₁ : Fin m → Fin ℓ, (∏ i : Fin m, (π.weights (j₁ i) : ℝ)) *
            (∑ i : Fin m, α (j₁ i)) * dirichletExpectation (α ∘ j₁) g =
        (1 / ((m : ℝ) * nsiiConst g)) *
          ∑ j₁ : Fin m → Fin ℓ, (∏ i : Fin m, (π.weights (j₁ i) : ℝ)) *
            (∑ i : Fin m, α (j₁ i)) * dirichletExpectation (α ∘ j₁) g *
              ∑ j₂ : Fin (n - m) → Fin ℓ, (∏ i : Fin (n - m), (π.weights (j₂ i) : ℝ)) *
                (1 / ∑ r : Fin ℓ, (π.weights r : ℝ) * α r) := by
    have hinner :
        ∑ j₂ : Fin (n - m) → Fin ℓ, (∏ i : Fin (n - m), (π.weights (j₂ i) : ℝ)) *
          (1 / ∑ r : Fin ℓ, (π.weights r : ℝ) * α r) =
            1 / ∑ r : Fin ℓ, (π.weights r : ℝ) * α r := by
      rw [← Finset.sum_mul, hsum_pi_j2, one_mul]
    rw [hinner, ← Finset.sum_mul]
    ring
  rw [hsplit_I, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  ring

/-! ### 3. Bias Covariance--Jensen Decomposition and Single-Gamma Unbiasedness (`cor:gamma`) -/

/-- Jensen's inequality in the bias decomposition remark (`NPRI_paper.tex:1407--1424`): for any
i.i.d. latent sequence $Y_1, \ldots, Y_n$ ($n \ge 1$) with law `categoricalMeasure π`,
$n \mathbb{E}[(\sum_{i=1}^n \alpha_{Y_i})^{-1}] - (\sum_{r=1}^\ell \pi_r \alpha_r)^{-1} \ge 0$. -/
theorem jensen_inv_sum_alpha_ge {n ℓ : ℕ} (hn : 1 ≤ n) {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Fin n → Ω → Fin ℓ}
    (hY_meas : ∀ i, Measurable (Y i)) (hY_ind : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) (categoricalMeasure π) P) :
    0 ≤ (n : ℝ) * ∫ ω, (∑ i : Fin n, α (Y i ω))⁻¹ ∂P -
      (∑ r : Fin ℓ, (π.weights r : ℝ) * α r)⁻¹ := by
  rw [integral_iid_categorical hY_meas hY_ind hY_law (fun j ↦ (∑ i : Fin n, α (j i))⁻¹)]
  let w : (Fin n → Fin ℓ) → ℝ := fun j ↦ ∏ i : Fin n, (π.weights (j i) : ℝ)
  let z : (Fin n → Fin ℓ) → ℝ := fun j ↦ ∑ i : Fin n, α (j i)
  have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin n → Fin ℓ)), 0 ≤ w j := fun j _ ↦
    Finset.prod_nonneg fun i _ ↦ NNReal.coe_nonneg _
  have hw_sum : ∑ j : Fin n → Fin ℓ, w j = 1 := by
    rw [← Fintype.prod_sum (fun _ : Fin n ↦ fun r : Fin ℓ ↦ (π.weights r : ℝ))]
    simp [sum_pi_weights_real]
  have hz_pos : ∀ j ∈ (Finset.univ : Finset (Fin n → Fin ℓ)), 0 < z j := fun j _ ↦
    Finset.sum_pos (fun i _ ↦ hθ.alpha_pos (j i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hjensen :=
    Real.zpow_arith_mean_le_arith_mean_zpow Finset.univ w z hw_nonneg hw_sum hz_pos (-1)
  simp only [zpow_neg_one] at hjensen
  have hmean_z : ∑ j : Fin n → Fin ℓ, w j * z j =
      (n : ℝ) * ∑ r : Fin ℓ, (π.weights r : ℝ) * α r := by
    have hsplit : ∀ j : Fin n → Fin ℓ, w j * z j =
        ∑ i : Fin n, (∏ k : Fin n, (π.weights (j k) : ℝ)) * α (j i) := fun j ↦
      Finset.mul_sum _ _ _
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin n,
        ∑ j : Fin n → Fin ℓ, (∏ k : Fin n, (π.weights (j k) : ℝ)) * α (j i) =
          ∑ r : Fin ℓ, (π.weights r : ℝ) * α r := fun i ↦ by
      let f : Fin n → Fin ℓ → ℝ := fun k r ↦
        if k = i then (π.weights r : ℝ) * α r else (π.weights r : ℝ)
      have hprod_eq : ∀ j : Fin n → Fin ℓ,
          (∏ k : Fin n, (π.weights (j k) : ℝ)) * α (j i) = ∏ k : Fin n, f k (j k) := by
        intro j
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (π.weights (j k) : ℝ)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun k ↦ f k (j k)) (Finset.mem_univ i)]
        have hself : f i (j i) = (π.weights (j i) : ℝ) * α (j i) := by simp [f]
        have hrest : ∏ k ∈ Finset.univ.erase i, f k (j k) =
            ∏ k ∈ Finset.univ.erase i, (π.weights (j k) : ℝ) :=
          Finset.prod_congr rfl fun k hk ↦ by simp [f, Finset.ne_of_mem_erase hk]
        rw [hself, hrest]
        ring
      simp_rw [hprod_eq]
      rw [← Fintype.prod_sum f]
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ∑ r : Fin ℓ, f k r) (Finset.mem_univ i)]
      have hsum_i : ∑ r : Fin ℓ, f i r = ∑ r : Fin ℓ, (π.weights r : ℝ) * α r := by
        simp [f]
      have hsum_ne : ∏ k ∈ Finset.univ.erase i, ∑ r : Fin ℓ, f k r = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          simp [f, Finset.ne_of_mem_erase hk, sum_pi_weights_real]
      rw [hsum_i, hsum_ne, mul_one]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hmean_z] at hjensen
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hwa_pos : 0 < ∑ r : Fin ℓ, (π.weights r : ℝ) * α r := hθ.weighted_alpha_pos
  have hmul := mul_le_mul_of_nonneg_left hjensen hn_pos.le
  have hcancel : (n : ℝ) * ((n : ℝ) * ∑ r : Fin ℓ, (π.weights r : ℝ) * α r)⁻¹ =
      (∑ r : Fin ℓ, (π.weights r : ℝ) * α r)⁻¹ := by
    field_simp [hn_pos.ne', hwa_pos.ne']
  linarith

/-- **Remark (Bias covariance--Jensen decomposition, `NPRI_paper.tex:1380--1426`)**: Under any
i.i.d. latent Gamma mixture sample $(Y_i, X_i)_{i=1}^n$ ($n \ge m$),
$\mathrm{Bias}(\widehat{I(g)}, I(g)) = \frac{1}{m C_g} \left\{
\mathbb{E}[A_Y] \left(n\mathbb{E}[B_Y] - \frac{1}{\sum_{r=1}^\ell \pi_r \alpha_r}\right)
+ n \mathrm{Cov}(A_Y, B_Y) \right\}$,
where $A_Y = (\sum_{i=1}^m \alpha_{Y_i}) \mathbb{E}_{\mathrm{Dir}(\alpha_{Y_1},\ldots,\alpha_{Y_m})}
[g(V_1,\ldots,V_m)] \ge 0$ and $B_Y = (\sum_{i=1}^n \alpha_{Y_i})^{-1}$. -/
theorem nsiiEstimatorBias_cov_decomposition {m n ℓ : ℕ} (hmn : m ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Fin n → Ω → Fin ℓ} {X : Fin n → Ω → ℝ}
    (hYX : IsLatentGammaMixtureSample P π α lam Y X) :
    let A : Ω → ℝ := fun ω ↦ (∑ i : Fin m, α (Y (Fin.castLE hmn i) ω)) *
      dirichletExpectation (fun i : Fin m ↦ α (Y (Fin.castLE hmn i) ω)) g
    let B : Ω → ℝ := fun ω ↦ (∑ i : Fin n, α (Y i ω))⁻¹
    nsiiEstimatorBias P g (gammaMixtureMeasure π α lam) X =
      (1 / ((m : ℝ) * nsiiConst g)) *
        ((∫ ω, A ω ∂P) *
            ((n : ℝ) * ∫ ω, B ω ∂P - 1 / ∑ r : Fin ℓ, (π.weights r : ℝ) * α r) +
          (n : ℝ) * cov[A, B; P]) ∧
      (∀ ω, 0 ≤ A ω) ∧
      0 ≤ (n : ℝ) * ∫ ω, B ω ∂P - 1 / ∑ r : Fin ℓ, (π.weights r : ℝ) * α r := by
  intro A B
  have _ : Nonempty (Fin ℓ) := hθ.nonempty_fin
  have hn : 1 ≤ n := hg.m_pos.trans hmn
  have hA_nonneg : ∀ ω, 0 ≤ A ω := fun ω ↦
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ (hθ.alpha_pos _).le)
      (hg.dirichletExpectation_nonneg _)
  have hY_meas := hYX.measurable_Y
  have hY_ind := hYX.indep_Y
  have hY_law := fun i ↦ hYX.hasLaw_Y hθ i
  have hjensen := jensen_inv_sum_alpha_ge hn hθ hY_meas hY_ind hY_law
  have hA_fin : ∃ C : ℝ, ∀ ω, ‖A ω‖ ≤ C := by
    let φA : (Fin n → Fin ℓ) → ℝ := fun j ↦
      (∑ i : Fin m, α (j (Fin.castLE hmn i))) *
        dirichletExpectation (fun i : Fin m ↦ α (j (Fin.castLE hmn i))) g
    let S := Finset.univ.image (fun j : Fin n → Fin ℓ ↦ ‖φA j‖)
    refine ⟨S.max' (Finset.image_nonempty.mpr Finset.univ_nonempty), fun ω ↦ ?_⟩
    exact Finset.le_max' S ‖φA (fun i ↦ Y i ω)‖
      (Finset.mem_image_of_mem _ (Finset.mem_univ (fun i ↦ Y i ω)))
  have hB_fin : ∃ C : ℝ, ∀ ω, ‖B ω‖ ≤ C := by
    let φB : (Fin n → Fin ℓ) → ℝ := fun j ↦ (∑ i : Fin n, α (j i))⁻¹
    let S := Finset.univ.image (fun j : Fin n → Fin ℓ ↦ ‖φB j‖)
    refine ⟨S.max' (Finset.image_nonempty.mpr Finset.univ_nonempty), fun ω ↦ ?_⟩
    exact Finset.le_max' S ‖φB (fun i ↦ Y i ω)‖
      (Finset.mem_image_of_mem _ (Finset.mem_univ (fun i ↦ Y i ω)))
  have hA_meas : Measurable A := by
    let φA : (Fin n → Fin ℓ) → ℝ := fun j ↦
      (∑ i : Fin m, α (j (Fin.castLE hmn i))) *
        dirichletExpectation (fun i : Fin m ↦ α (j (Fin.castLE hmn i))) g
    exact (measurable_of_finite φA).comp (measurable_pi_iff.mpr hY_meas)
  have hB_meas : Measurable B := by
    let φB : (Fin n → Fin ℓ) → ℝ := fun j ↦ (∑ i : Fin n, α (j i))⁻¹
    exact (measurable_of_finite φB).comp (measurable_pi_iff.mpr hY_meas)
  obtain ⟨CA, hCA⟩ := hA_fin
  obtain ⟨CB, hCB⟩ := hB_fin
  have hA_lp : MemLp A 2 P := MemLp.of_bound hA_meas.aestronglyMeasurable CA
    (Filter.Eventually.of_forall hCA)
  have hB_lp : MemLp B 2 P := MemLp.of_bound hB_meas.aestronglyMeasurable CB
    (Filter.Eventually.of_forall hCB)
  have hcov : cov[A, B; P] = (∫ ω, A ω * B ω ∂P) - (∫ ω, A ω ∂P) * (∫ ω, B ω ∂P) :=
    ProbabilityTheory.covariance_eq_sub hA_lp hB_lp
  have hAB_int : ∫ ω, A ω * B ω ∂P =
      ∑ j : Fin n → Fin ℓ, (∏ i : Fin n, (π.weights (j i) : ℝ)) *
        ((∑ i : Fin m, α (j (Fin.castLE hmn i))) / (∑ i : Fin n, α (j i))) *
          dirichletExpectation (fun i : Fin m ↦ α (j (Fin.castLE hmn i))) g := by
    rw [integral_iid_categorical hY_meas hY_ind hY_law
      (fun j ↦ ((∑ i : Fin m, α (j (Fin.castLE hmn i))) *
        dirichletExpectation (fun i : Fin m ↦ α (j (Fin.castLE hmn i))) g) *
          (∑ i : Fin n, α (j i))⁻¹)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hA_int : ∫ ω, A ω ∂P =
      ∑ j₁ : Fin m → Fin ℓ, (∏ i : Fin m, (π.weights (j₁ i) : ℝ)) *
        (∑ i : Fin m, α (j₁ i)) * dirichletExpectation (α ∘ j₁) g := by
    rw [integral_iid_categorical hY_meas hY_ind hY_law
      (fun j ↦ (∑ i : Fin m, α (j (Fin.castLE hmn i))) *
        dirichletExpectation (fun i : Fin m ↦ α (j (Fin.castLE hmn i))) g)]
    rw [← Fintype.sum_equiv (finProdEquivFun hmn (Fin ℓ))
      (fun p ↦ (∏ i : Fin n, (π.weights (finProdEquivFun hmn (Fin ℓ) p i) : ℝ)) *
        ((∑ i : Fin m, α (finProdEquivFun hmn (Fin ℓ) p (Fin.castLE hmn i))) *
          dirichletExpectation (fun i : Fin m ↦
            α (finProdEquivFun hmn (Fin ℓ) p (Fin.castLE hmn i))) g))
      (fun j ↦ (∏ i : Fin n, (π.weights (j i) : ℝ)) *
        ((∑ i : Fin m, α (j (Fin.castLE hmn i))) *
          dirichletExpectation (fun i : Fin m ↦ α (j (Fin.castLE hmn i))) g))
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    have hterm : ∀ j₂ : Fin (n - m) → Fin ℓ,
        (∏ i : Fin n, (π.weights (finProdEquivFun hmn (Fin ℓ) (j₁, j₂) i) : ℝ)) *
          ((∑ i : Fin m, α (finProdEquivFun hmn (Fin ℓ) (j₁, j₂) (Fin.castLE hmn i))) *
            dirichletExpectation (fun i : Fin m ↦
              α (finProdEquivFun hmn (Fin ℓ) (j₁, j₂) (Fin.castLE hmn i))) g) =
          (∏ i : Fin (n - m), (π.weights (j₂ i) : ℝ)) *
            ((∏ i : Fin m, (π.weights (j₁ i) : ℝ)) * (∑ i : Fin m, α (j₁ i)) *
              dirichletExpectation (α ∘ j₁) g) := fun j₂ ↦ by
      rw [finProdEquivFun_prod hmn (fun r ↦ (π.weights r : ℝ)) (j₁, j₂)]
      simp_rw [finProdEquivFun_apply_castLE]
      have hcomp : (fun i : Fin m ↦ α (j₁ i)) = α ∘ j₁ := rfl
      rw [hcomp]
      ring
    simp_rw [hterm, ← Finset.sum_mul]
    have hsum2 : ∑ j₂ : Fin (n - m) → Fin ℓ, (∏ i : Fin (n - m), (π.weights (j₂ i) : ℝ)) = 1 := by
      rw [← Fintype.prod_sum (fun _ : Fin (n - m) ↦ fun r : Fin ℓ ↦ (π.weights r : ℝ))]
      simp [sum_pi_weights_real]
    rw [hsum2, one_mul]
  refine ⟨?_, hA_nonneg, by simpa only [one_div] using hjensen⟩
  rw [nsiiEstimatorBias_def, integral_nsiiEstimator_eq hmn hg hθ hYX.isGammaMixtureSample,
    nsii_eq_dirichlet_mixture hg hθ, hcov, ← hAB_int, ← hA_int]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hg.m_pos
  have hC_pos : 0 < nsiiConst g := hg.nsiiConst_pos
  have hS_pos : 0 < ∑ r : Fin ℓ, (π.weights r : ℝ) * α r := hθ.weighted_alpha_pos
  field_simp [hm_pos.ne', hC_pos.ne', hS_pos.ne']
  ring

/-- **Corollary (`cor:gamma`, Exact unbiasedness for Gamma populations)**: when the finite Gamma
mixture reduces to a single Gamma component ($\ell = 1$), the estimator $\widehat{I(g)}$ is
exactly unbiased for every $n \ge m$: $\mathbb{E}[\widehat{I(g)}] = I(g)$. -/
theorem integral_nsiiEstimator_gamma_eq {m n : ℕ} (hmn : m ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin 1)} {α : Fin 1 → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX : IsGammaMixtureSample P π α lam X) :
    ∫ ω, nsiiEstimator g (fun i ↦ X i ω) ∂P = nsii g (gammaMixtureMeasure π α lam) := by
  have hbias := nsiiEstimatorBias_eq hmn hg hθ hX
  have hzero : ∀ (j₁ : Fin m → Fin 1) (j₂ : Fin (n - m) → Fin 1),
      (n : ℝ) / ((∑ i : Fin m, α (j₁ i)) + ∑ i : Fin (n - m), α (j₂ i)) -
        1 / ∑ r : Fin 1, (π.weights r : ℝ) * α r = 0 := fun j₁ j₂ ↦ by
    have hsum1 : ∑ i : Fin m, α (j₁ i) = (m : ℝ) * α 0 := by
      simp [Fin.eq_zero]
    have hsum2 : ∑ i : Fin (n - m), α (j₂ i) = ((n - m : ℕ) : ℝ) * α 0 := by
      simp [Fin.eq_zero]
    have hsum3 : ∑ r : Fin 1, (π.weights r : ℝ) * α r = α 0 := by
      rw [Fin.sum_univ_one, π.weights_apply_eq_one 0, NNReal.coe_one, one_mul]
    rw [hsum1, hsum2, hsum3]
    have hmn_real : (m : ℝ) + ((n - m : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' hmn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hg.m_pos.trans hmn)
    have hα0 : α 0 ≠ 0 := (hθ.alpha_pos 0).ne'
    calc
      (n : ℝ) / ((m : ℝ) * α 0 + ((n - m : ℕ) : ℝ) * α 0) - 1 / α 0
        = (n : ℝ) / (((m : ℝ) + ((n - m : ℕ) : ℝ)) * α 0) - 1 / α 0 := by ring
      _ = (n : ℝ) / ((n : ℝ) * α 0) - 1 / α 0 := by rw [hmn_real]
      _ = 0 := by field_simp [hn_pos.ne', hα0]; ring
  simp only [hzero, mul_zero, Finset.sum_const_zero] at hbias
  rw [nsiiEstimatorBias_def] at hbias
  linarith

/-- **Corollary (`cor:gamma`)**: vanishing finite-sample bias $\mathrm{Bias}(\widehat{I(g)}, I(g))
= 0$ for $\ell = 1$. -/
theorem nsiiEstimatorBias_gamma_eq_zero {m n : ℕ} (hmn : m ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin 1)} {α : Fin 1 → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ}
    (hX : IsGammaMixtureSample P π α lam X) :
    nsiiEstimatorBias P g (gammaMixtureMeasure π α lam) X = 0 := by
  rw [nsiiEstimatorBias_def, integral_nsiiEstimator_gamma_eq hmn hg hθ hX, sub_self]

/-- Single-Gamma specialization of `cor:gamma` stated directly on `gammaMeasure a lam`
($a, \lambda > 0$). -/
theorem integral_nsiiEstimator_singleGamma_eq {m n : ℕ} (hmn : m ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (gammaMeasure a lam) P) :
    ∫ ω, nsiiEstimator g (fun i ↦ X i ω) ∂P = nsii g (gammaMeasure a lam) := by
  let π : StdSimplex ℝ≥0 (Fin 1) := Convexity.StdSimplex.single 0
  let α : Fin 1 → ℝ := fun _ ↦ a
  have hθ : IsGammaMixtureParams π α lam :=
    ⟨fun r ↦ by rw [π.weights_apply_eq_one r]; exact zero_lt_one, fun _ ↦ ha, hlam⟩
  have hgm : gammaMixtureMeasure π α lam = gammaMeasure a lam :=
    gammaMixtureMeasure_fin_one π α lam
  have hX : IsGammaMixtureSample P π α lam X :=
    ⟨hX_meas, hX_ind, fun i ↦ by rw [hgm]; exact hX_law i⟩
  simpa [hgm] using integral_nsiiEstimator_gamma_eq hmn hg hθ hX

/-- Vanishing finite-sample bias $\mathrm{Bias}(\widehat{I(g)}, I(g)) = 0$ stated directly on
`gammaMeasure a lam` ($a, \lambda > 0$). -/
theorem nsiiEstimatorBias_singleGamma_eq_zero {m n : ℕ} (hmn : m ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (gammaMeasure a lam) P) :
    nsiiEstimatorBias P g (gammaMeasure a lam) X = 0 := by
  rw [nsiiEstimatorBias_def,
    integral_nsiiEstimator_singleGamma_eq hmn hg ha hlam hX_meas hX_ind hX_law, sub_self]

end Papers.arxiv_2610_05621
